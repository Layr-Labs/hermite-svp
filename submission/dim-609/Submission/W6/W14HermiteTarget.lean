import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 609` Hermite Multiplier (`gamma = 2220865 / 10000 = 222.086500`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x3 -> 170x5 -> 171x2 -> 172x19` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `181296549` (`gamma_exact = 222.084558 <= 222.086500`).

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
def W14_GAMMA_NUM : Nat := 2220865
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 5 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 19 W14_EPS_172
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
[0, 1535739904, 3066428032, 4592064384, 6112648960, 7628181760, 9138662784, 10644092032, 12144469504, 13639795200,
  15130069120, 16615291264, 18095461632, 19570580224, 21040647040, 22505662080, 23965625344, 25420536832, 26870396544, 28315204480,
  29754960640, 31189665024, 32619317632, 34043918464, 35463467520, 36877964800, 38287410304, 39691804032, 41091145984, 42485436160,
  43874674560, 45258861184, 46637996032, 48012079104, 49381110400, 50745089920, 52104017664, 53457893632, 54806717824, 56150490240,
  57489210880, 58822879744, 60151496832, 61475062144, 62793575680, 64107037440, 65415447424, 66718805632, 68017112064, 69310366720,
  70598569600, 71881720704, 73159820032, 74432867584, 75700863360, 76963807360, 78221699584, 79474540032, 80722328704, 81965065600,
  83202750720, 84435384064, 85662965632, 86885495424, 88102973440, 89315399680, 90522774144, 91725096832, 92922367744, 94114586880,
  95301754240, 96483869824, 97660933632, 98832945664, 99999905920, 101161814400, 102318671104, 103470476032, 104617229184, 105758930560,
  106895580160, 108027177984, 109153724032, 110275218304, 111391660800, 112503051520, 113609390464, 114710677632, 115806913024, 116898096640,
  117984228480, 119065308544, 120141336832, 121212313344, 122278238080, 123339111040, 124394932224, 125445701632, 126491419264, 127532085120,
  128567699200, 129598261504, 130623772032, 131644230784, 132659637760, 133669992960, 134675296384, 135675548032, 136670747904, 137660896000,
  138645992320, 139626036864, 140601029632, 141570970624, 142535859840, 143495697280, 144450482944, 145400216832, 146344898944, 147284529280,
  148219107840, 149148634624, 150073109632, 150992532864, 151906904320, 152816224000, 153720491904, 154619708032, 155513872384, 156402984960,
  157287045760, 158166054784, 159040012032, 159908917504, 160772771200, 161631573120, 162485323264, 163334021632, 164177668224, 165016263040,
  165849806080, 166678297344, 167501736832, 168320124544, 169133460480, 169941744640, 170744977024, 171543157632, 172336286464, 173124363520,
  173907388800, 174685362304, 175458284032, 176226153984, 176988972160, 177746738560, 178499453184, 179247116032, 179989727104, 180727286400,
  181459793920, 182187249664, 182909653632, 183627005824, 184339306240, 185046554880, 185748751744, 186445896832, 187137990144, 187825031680,
  188507021440, 189183959424, 189855845632, 190522680064, 191184462720, 191841193600, 192492872704, 193139500032, 193781075584, 194417599360,
  195049071360, 195675491584, 196296860032, 196913176704, 197524441600, 198130654720, 198731816064, 199327925632, 199918983424, 200504989440,
  201085943680, 201661846144, 202232696832, 202798495744, 203359242880, 203914938240, 204465581824, 205011173632, 205551713664, 206087201920,
  206617638400, 207143023104, 207663356032, 208178637184, 208688866560, 209194044160, 209694169984, 210189244032, 210679266304, 211164236800,
  211644155520, 212119022464, 212588837632, 213053601024, 213513312640, 213967972480, 214417580544, 214862136832, 215301641344, 215736094080,
  216165495040, 216589844224, 217009141632, 217423387264, 217832581120, 218236723200, 218635813504, 219029852032, 219418838784, 219802773760,
  220181656960, 220555488384, 220924268032, 221287995904, 221646672000, 222000296320, 222348868864, 222692389632, 223030858624, 223364275840,
  223692641280, 224015954944, 224334216832, 224647426944, 224955585280, 225258691840, 225556746624, 225849749632, 226137700864, 226420600320,
  226698448000, 226971243904, 227238988032, 227501680384, 227759320960, 228011909760, 228259446784, 228501932032, 228739365504, 228971747200,
  229199077120, 229421355264, 229638581632, 229850756224, 230057879040, 230259950080, 230456969344, 230648936832, 230835852544, 231017716480,
  231194528640, 231366289024, 231532997632, 231694654464, 231851259520, 232002812800, 232149314304, 232290764032, 232427161984, 232558508160,
  232684802560, 232806045184, 232922236032, 233033375104, 233139462400, 233240497920, 233336481664, 233427413632, 233513293824, 233594122240,
  233669898880, 233740623744, 233806296832, 233866918144, 233922487680, 233973005440, 234018471424, 234058885632, 234094248064, 234124558720,
  234149817600, 234170024704, 234185180032, 234195283584, 234200335360, 234200335360, 234195283584, 234185180032, 234170024704, 234149817600,
  234124558720, 234094248064, 234058885632, 234018471424, 233973005440, 233922487680, 233866918144, 233806296832, 233740623744, 233669898880,
  233594122240, 233513293824, 233427413632, 233336481664, 233240497920, 233139462400, 233033375104, 232922236032, 232806045184, 232684802560,
  232558508160, 232427161984, 232290764032, 232149314304, 232002812800, 231851259520, 231694654464, 231532997632, 231366289024, 231194528640,
  231017716480, 230835852544, 230648936832, 230456969344, 230259950080, 230057879040, 229850756224, 229638581632, 229421355264, 229199077120,
  228971747200, 228739365504, 228501932032, 228259446784, 228011909760, 227759320960, 227501680384, 227238988032, 226971243904, 226698448000,
  226420600320, 226137700864, 225849749632, 225556746624, 225258691840, 224955585280, 224647426944, 224334216832, 224015954944, 223692641280,
  223364275840, 223030858624, 222692389632, 222348868864, 222000296320, 221646672000, 221287995904, 220924268032, 220555488384, 220181656960,
  219802773760, 219418838784, 219029852032, 218635813504, 218236723200, 217832581120, 217423387264, 217009141632, 216589844224, 216165495040,
  215736094080, 215301641344, 214862136832, 214417580544, 213967972480, 213513312640, 213053601024, 212588837632, 212119022464, 211644155520,
  211164236800, 210679266304, 210189244032, 209694169984, 209194044160, 208688866560, 208178637184, 207663356032, 207143023104, 206617638400,
  206087201920, 205551713664, 205011173632, 204465581824, 203914938240, 203359242880, 202798495744, 202232696832, 201661846144, 201085943680,
  200504989440, 199918983424, 199327925632, 198731816064, 198130654720, 197524441600, 196913176704, 196296860032, 195675491584, 195049071360,
  194417599360, 193781075584, 193139500032, 192492872704, 191841193600, 191184462720, 190522680064, 189855845632, 189183959424, 188507021440,
  187825031680, 187137990144, 186445896832, 185748751744, 185046554880, 184339306240, 183627005824, 182909653632, 182187249664, 181459793920,
  180727286400, 179989727104, 179247116032, 178499453184, 177746738560, 176988972160, 176226153984, 175458284032, 174685362304, 173907388800,
  173124363520, 172336286464, 171543157632, 170744977024, 169941744640, 169133460480, 168320124544, 167501736832, 166678297344, 165849806080,
  165016263040, 164177668224, 163334021632, 162485323264, 161631573120, 160772771200, 159908917504, 159040012032, 158166054784, 157287045760,
  156402984960, 155513872384, 154619708032, 153720491904, 152816224000, 151906904320, 150992532864, 150073109632, 149148634624, 148219107840,
  147284529280, 146344898944, 145400216832, 144450482944, 143495697280, 142535859840, 141570970624, 140601029632, 139626036864, 138645992320,
  137660896000, 136670747904, 135675548032, 134675296384, 133669992960, 132659637760, 131644230784, 130623772032, 129598261504, 128567699200,
  127532085120, 126491419264, 125445701632, 124394932224, 123339111040, 122278238080, 121212313344, 120141336832, 119065308544, 117984228480,
  116898096640, 115806913024, 114710677632, 113609390464, 112503051520, 111391660800, 110275218304, 109153724032, 108027177984, 106895580160,
  105758930560, 104617229184, 103470476032, 102318671104, 101161814400, 99999905920, 98832945664, 97660933632, 96483869824, 95301754240,
  94114586880, 92922367744, 91725096832, 90522774144, 89315399680, 88102973440, 86885495424, 85662965632, 84435384064, 83202750720,
  81965065600, 80722328704, 79474540032, 78221699584, 76963807360, 75700863360, 74432867584, 73159820032, 71881720704, 70598569600,
  69310366720, 68017112064, 66718805632, 65415447424, 64107037440, 62793575680, 61475062144, 60151496832, 58822879744, 57489210880,
  56150490240, 54806717824, 53457893632, 52104017664, 50745089920, 49381110400, 48012079104, 46637996032, 45258861184, 43874674560,
  42485436160, 41091145984, 39691804032, 38287410304, 36877964800, 35463467520, 34043918464, 32619317632, 31189665024, 29754960640,
  28315204480, 26870396544, 25420536832, 23965625344, 22505662080, 21040647040, 19570580224, 18095461632, 16615291264, 15130069120,
  13639795200, 12144469504, 10644092032, 9138662784, 7628181760, 6112648960, 4592064384, 3066428032, 1535739904, 0]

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
[0, 219667156, 438614776, 656842858, 874351398, 1091140394, 1307209842, 1522559739, 1737190082, 1951100868,
  2164292094, 2376763758, 2588515857, 2799548389, 3009861351, 3219454741, 3428328558, 3636482799, 3843917463, 4050632549,
  4256628055, 4461903980, 4666460324, 4870297086, 5073414265, 5275811862, 5477489877, 5678448310, 5878687161, 6078206432,
  6277006124, 6475086238, 6672446776, 6869087740, 7065009132, 7260210955, 7454693211, 7648455904, 7841499037, 8033822614,
  8225426639, 8416311116, 8606476049, 8795921443, 8984647304, 9172653636, 9359940445, 9546507737, 9732355518, 9917483794,
  10101892572, 10285581858, 10468551660, 10650801984, 10832332838, 11013144229, 11193236165, 11372608653, 11551261701, 11729195317,
  11906409510, 12082904287, 12258679656, 12433735625, 12608072203, 12781689397, 12954587216, 13126765667, 13298224758, 13468964497,
  13638984891, 13808285947, 13976867672, 14144730073, 14311873156, 14478296926, 14644001389, 14808986550, 14973252414, 15136798984,
  15299626263, 15461734254, 15623122958, 15783792376, 15943742508, 16102973353, 16261484909, 16419277173, 16576350141, 16732703806,
  16888338162, 17043253200, 17197448909, 17350925278, 17503682293, 17655719938, 17807038198, 17957637055, 18107516490, 18256676484,
  18405117016, 18552838066, 18699839612, 18846121632, 18991684104, 19136527006, 19280650315, 19424054009, 19566738065, 19708702462,
  19849947177, 19990472189, 20130277476, 20269363018, 20407728795, 20545374788, 20682300978, 20818507348, 20953993880, 21088760558,
  21222807368, 21356134295, 21488741326, 21620628450, 21751795655, 21882242933, 22011970275, 22140977674, 22269265124, 22396832621,
  22523680161, 22649807744, 22775215368, 22899903035, 23023870748, 23147118510, 23269646327, 23391454206, 23512542156, 23632910187,
  23752558311, 23871486541, 23989694891, 24107183378, 24223952019, 24340000834, 24455329843, 24569939067, 24683828531, 24796998258,
  24909448275, 25021178608, 25132189286, 25242480338, 25352051795, 25460903688, 25569036050, 25676448915, 25783142317, 25889116291,
  25994370874, 26098906102, 26202722013, 26305818644, 26408196035, 26509854224, 26610793251, 26711013156, 26810513978, 26909295757,
  27007358533, 27104702346, 27201327236, 27297233242, 27392420402, 27486888756, 27580638341, 27673669194, 27765981351, 27857574848,
  27948449719, 28038605996, 28128043711, 28216762894, 28304763574, 28392045777, 28478609527, 28564454847, 28649581757, 28733990275,
  28817680416, 28900652192, 28982905612, 29064440682, 29145257405, 29225355780, 29304735802, 29383397462, 29461340746, 29538565637,
  29615072112, 29690860143, 29765929698, 29840280737, 29913913216, 29986827083, 30059022281, 30130498745, 30201256403, 30271295175,
  30340614973, 30409215699, 30477097247, 30544259502, 30610702337, 30676425615, 30741429186, 30805712890, 30869276552, 30932119983,
  30994242979, 31055645320, 31116326768, 31176287102, 31235526120, 31294043638, 31351839488, 31408913516, 31465265587, 31520895584,
  31575803402, 31629988950, 31683452152, 31736192945, 31788211282, 31839507127, 31890080457, 31939931263, 31989059547, 32037465323,
  32085148615, 32132109460, 32178347904, 32223864004, 32268657827, 32312729448, 32356078952, 32398706433, 32440611993, 32481795742,
  32522257798, 32561998285, 32601017335, 32639315086, 32676891683, 32713747276, 32749882022, 32785296081, 32819989619, 32853962806,
  32887215816, 32919748828, 32951562022, 32982655589, 33013029730, 33042684649, 33071620551, 33099837641, 33127336125, 33154116209,
  33180178099, 33205522001, 33230148124, 33254056675, 33277247861, 33299721886, 33321478950, 33342519251, 33362842983, 33382450338,
  33401341503, 33419516662, 33436975992, 33453719667, 33469747855, 33485060717, 33499658411, 33513541086, 33526708888, 33539161956,
  33550900421, 33561924406, 33572234024, 33581829380, 33590710568, 33598877674, 33606330772, 33613069925, 33619095184, 33624406589,
  33629004168, 33632887935, 33636057891, 33638514024, 33640256308, 33641284701, 33641599144, 33641199564, 33640085869, 33638257950,
  33635715680, 33632458913, 33628487484, 33623801206, 33618399872, 33612283253, 33605451097, 33597903129, 33589639049, 33580658531,
  33570961224, 33560546747, 33549414692, 33537564622, 33524996068, 33511708531, 33497701476, 33482974334, 33467526499, 33451357326,
  33434466131, 33416852186, 33398514721, 33379452918, 33359665912, 33339152787, 33317912571, 33295944236, 33273246692, 33249818786,
  33225659295, 33200766924, 33175140298, 33148777957, 33121678351, 33093839828, 33065260627, 33035938867, 33005872530, 32975059448,
  32943497276, 32911183459, 32878120121, 32844309429, 32809753431, 32774454013, 32738413108, 32701632613, 32664115106, 32625861805,
  32586874537, 32547155091, 32506705219, 32465526636, 32423621019, 32380990008, 32337635206, 32293558133, 32248760317, 32203243248,
  32157008378, 32110057122, 32062390857, 32014010874, 31964918473, 31915114918, 31864601432, 31813379201, 31761449322, 31708812903,
  31655471013, 31601424682, 31546674901, 31491222619, 31435068748, 31378214158, 31320659625, 31262405939, 31203453849, 31143804062,
  31083457244, 31022414018, 30960675642, 30898243889, 30835119123, 30771301781, 30706792138, 30641590427, 30575696953, 30509111857,
  30441835234, 30373867864, 30305209743, 30235860819, 30165820993, 30095090115, 30023667988, 29951554365, 29878749078, 29805251777,
  29731062059, 29656179467, 29580603629, 29504333980, 29427369897, 29349710845, 29271356087, 29192305269, 29112557679, 29032112394,
  28950968429, 28869124734, 28786580195, 28703333791, 28619384273, 28534730321, 28449370544, 28363303478, 28276527758, 28189041768,
  28100843812, 28011932115, 27922305081, 27831960903, 27740897286, 27649112263, 27556603678, 27463369108, 27369406347, 27274712742,
  27179285934, 27083123010, 26986221242, 26888577701, 26790189322, 26691052939, 26591165226, 26490522684, 26389121698, 26286958498,
  26184029154, 26080329584, 25975855490, 25870602575, 25764566149, 25657741314, 25550122951, 25441705706, 25332483972, 25222451880,
  25111603270, 24999931680, 24887430319, 24774092129, 24659909554, 24544874620, 24428978898, 24312213460, 24194568825, 24076034906,
  23956600933, 23836255409, 23714985916, 23592779048, 23469620254, 23345493637, 23220381711, 23094265035, 22967121765, 22838926990,
  22709651014, 22579899389, 22449680039, 22318979583, 22187779038, 22056086345, 21923898623, 21791306568, 21658135880, 21524466844,
  21390296448, 21255621640, 21120439325, 20984746364, 20848539576, 20711815734, 20574565663, 20436791951, 20298491230, 20159660082,
  20020295040, 19880392585, 19739942954, 19598948720, 19457406202, 19315311674, 19172661328, 19029444841, 18885664774, 18741317162,
  18596397949, 18450903027, 18304828221, 18158169287, 18010921910, 17863074775, 17714630355, 17565584112, 17415931427, 17265667601,
  17114787851, 16963375084, 16811497679, 16658974296, 16505814548, 16351998156, 16197519620, 16042388727, 15886584389, 15730100812,
  15573027113, 15415262100, 15256799592, 15097633313, 14937756826, 14777163574, 14615846881, 14453817044, 14291049901, 14127538330,
  13963275014, 13798270509, 13632499135, 13465953101, 13298643116, 13130542242, 12961699672, 12792068547, 12621620611, 12450346859,
  12278238013, 12105284577, 11931497661, 11756846354, 11581320375, 11404909182, 11227601896, 11049409827, 10870298962, 10690257445,
  10509273087, 10327367630, 10144511923, 9960640584, 9775794162, 9589946183, 9403059533, 9215160071, 9026187637, 8836177655,
  8645055730, 8452843063, 8259510862, 8065038304, 7869409480, 7672600116, 7474584734, 7275344438, 7074855593, 6873093699,
  6670035032, 6465647281, 6259926410, 6052817088, 5844287486, 5634304046, 5422831034, 5209830255, 4995261929, 4779082502,
  4561246547, 4341704727, 4120415594, 3897307286, 3672318003, 3445380717, 3216421907, 2985360883, 2752109219, 2516568354,
  2278632728, 2038171246, 1795042944, 1549085718, 1300109983, 1047893219, 792163764, 532589841, 268750983, 0]

private def eVec130 : List Nat :=
[0, 7172424, 14327776, 21465897, 28586629, 35689816, 42775299, 49842925, 56892538, 63923985,
  70937112, 77931768, 84907802, 91865063, 98803401, 105722669, 112622719, 119503404, 126364578, 133206096,
  140027814, 146829590, 153611280, 160372744, 167113841, 173834431, 180534376, 187213539, 193871781, 200508969,
  207124965, 213719637, 220292851, 226844476, 233374379, 239882430, 246368500, 252832461, 259274184, 265693543,
  272090412, 278464666, 284816183, 291144837, 297450508, 303733074, 309992416, 316228413, 322440947, 328629902,
  334795161, 340936608, 347054128, 353147608, 359216935, 365261998, 371282686, 377278888, 383250496, 389197401,
  395119498, 401016678, 406888838, 412735873, 418557680, 424354156, 430125200, 435870711, 441590589, 447284737,
  452953056, 458595449, 464211821, 469802077, 475366122, 480903864, 486415211, 491900071, 497358354, 502789971,
  508194833, 513572853, 518923944, 524248021, 529544999, 534814795, 540057324, 545272506, 550460259, 555620504,
  560753161, 565858151, 570935398, 575984825, 581006357, 585999918, 590965436, 595902837, 600812050, 605693003,
  610545628, 615369854, 620165614, 624932841, 629671468, 634381432, 639062666, 643715109, 648338697, 652933370,
  657499067, 662035729, 666543298, 671021715, 675470926, 679890874, 684281504, 688642764, 692974600, 697276962,
  701549799, 705793061, 710006699, 714190666, 718344916, 722469402, 726564080, 730628906, 734663838, 738668834,
  742643853, 746588855, 750503801, 754388654, 758243376, 762067932, 765862287, 769626406, 773360257, 777063807,
  780737025, 784379882, 787992347, 791574393, 795125992, 798647117, 802137744, 805597847, 809027404, 812426391,
  815794786, 819132569, 822439719, 825716219, 828962048, 832177192, 835361632, 838515354, 841638343, 844730585,
  847792068, 850822780, 853822710, 856791848, 859730184, 862637710, 865514419, 868360305, 871175360, 873959581,
  876712962, 879435502, 882127197, 884788046, 887418048, 890017204, 892585513, 895122978, 897629601, 900105386,
  902550336, 904964456, 907347752, 909700231, 912021900, 914312766, 916572839, 918802127, 921000642, 923168394,
  925305395, 927411657, 929487194, 931532019, 933546149, 935529596, 937482379, 939404514, 941296017, 943156909,
  944987207, 946786931, 948556101, 950294739, 952002866, 953680504, 955327677, 956944407, 958530720, 960086641,
  961612194, 963107406, 964572304, 966006916, 967411269, 968785392, 970129314, 971443066, 972726678, 973980181,
  975203607, 976396988, 977560356, 978693747, 979797194, 980870736, 981914409, 982928253, 983912308, 984866616,
  985791217, 986686157, 987551480, 988387232, 989193458, 989970208, 990717530, 991435473, 992124088, 992783428,
  993413544, 994014491, 994586323, 995129095, 995642863, 996127685, 996583619, 997010723, 997409056, 997778680,
  998119655, 998432043, 998715908, 998971311, 999198317, 999396992, 999567400, 999709608, 999823682, 999909690,
  999967700, 999997780, 1000000000, 999974430, 999921139, 999840200, 999731683, 999595661, 999432206, 999241392,
  999023291, 998777978, 998505528, 998206016, 997879516, 997526105, 997145860, 996738857, 996305173, 995844886,
  995358074, 994844814, 994305187, 993739270, 993147144, 992528887, 991884580, 991214304, 990518139, 989796166,
  989048466, 988275120, 987476211, 986651821, 985802032, 984926926, 984026586, 983101096, 982150538, 981174995,
  980174553, 979149293, 978099301, 977024661, 975925456, 974801771, 973653692, 972481302, 971284687, 970063932,
  968819122, 967550342, 966257678, 964941216, 963601040, 962237237, 960849892, 959439092, 958004922, 956547469,
  955066817, 953563055, 952036267, 950486540, 948913960, 947318614, 945700588, 944059967, 942396840, 940711291,
  939003407, 937273275, 935520981, 933746611, 931950251, 930131989, 928291910, 926430100, 924546645, 922641633,
  920715148, 918767277, 916798107, 914807722, 912796209, 910763654, 908710142, 906635759, 904540591, 902424723,
  900288241, 898131230, 895953848, 893756252, 891538596, 889301036, 887043725, 884766814, 882470455, 880154796,
  877819987, 875466174, 873093504, 870702122, 868292172, 865863797, 863417138, 860952335, 858469530, 855968859,
  853450461, 850914472, 848361027, 845790261, 843202306, 840597295, 837975359, 835336629, 832681233, 830009299,
  827320956, 824616329, 821895543, 819158723, 816405991, 813637472, 810853285, 808053551, 805238391, 802407922,
  799562262, 796701529, 793825838, 790935304, 788030042, 785110165, 782175784, 779227012, 776263960, 773286737,
  770295452, 767290214, 764271130, 761238305, 758191847, 755131860, 752058447, 748971713, 745871760, 742758689,
  739632601, 736493596, 733341774, 730177234, 727000073, 723810388, 720608275, 717393831, 714167150, 710928326,
  707677453, 704414623, 701139928, 697853460, 694555308, 691245564, 687924316, 684591653, 681247662, 677892430,
  674526045, 671148591, 667760155, 664360820, 660950670, 657529788, 654098258, 650656161, 647203578, 643740589,
  640267276, 636783717, 633289991, 629786177, 626272352, 622748592, 619214975, 615671576, 612118471, 608555734,
  604983439, 601401660, 597810470, 594209940, 590600144, 586981152, 583353035, 579715862, 576069705, 572414632,
  568750711, 565078011, 561396599, 557706542, 554007907, 550300759, 546585164, 542861188, 539128893, 535388346,
  531639608, 527882744, 524117815, 520344883, 516564011, 512775259, 508978688, 505174357, 501362327, 497542658,
  493715407, 489888156, 486060905, 482233654, 478406403, 474579152, 470751901, 466924650, 463097399, 459270148,
  455442897, 451615646, 447788395, 443961144, 440133893, 436306642, 432479391, 428652140, 424824889, 420997638,
  417170387, 413343136, 409515885, 405688634, 401861383, 398034132, 394206881, 390379630, 386552379, 382725128,
  378897877, 375070626, 371243375, 367416124, 363588873, 359761622, 355934371, 352107120, 348279869, 344452618,
  340625367, 336798116, 332970865, 329143614, 325316363, 321489112, 317661861, 313834610, 310007359, 306180108,
  302352857, 298525606, 294698355, 290871104, 287043853, 283216602, 279389351, 275562100, 271734849, 267907598,
  264080347, 260253096, 256425845, 252598594, 248771343, 244944092, 241116841, 237289590, 233462339, 229635088,
  225807837, 221980586, 218153335, 214326084, 210498833, 206671582, 202844331, 199017080, 195189829, 191362578,
  187535327, 183708076, 179880825, 176053574, 172226323, 168399072, 164571821, 160744570, 156917319, 153090068,
  149262817, 145435566, 141608315, 137781064, 133953813, 130126562, 126299311, 122472060, 118644809, 114817558,
  110990307, 107163056, 103335804, 99508552, 95681300, 91854048, 88026796, 84199544, 80372292, 76545040,
  72717788, 68890536, 65063284, 61236032, 57408780, 53581528, 49754276, 45927024, 42099772, 38272520,
  34445268, 30618016, 26790764, 22963512, 19136260, 15309008, 11481756, 7654504, 3827252, 0]

private def u130 : List Nat :=
[0, 219667157, 438614777, 656842859, 874351400, 1091140396, 1307209844, 1522559742, 1737190085, 1951100871,
  2164292098, 2376763762, 2588515861, 2799548394, 3009861356, 3219454746, 3428328563, 3636482805, 3843917469, 4050632555,
  4256628062, 4461903987, 4666460331, 4870297094, 5073414273, 5275811870, 5477489885, 5678448319, 5878687170, 6078206441,
  6277006134, 6475086248, 6672446786, 6869087750, 7065009143, 7260210966, 7454693222, 7648455916, 7841499049, 8033822626,
  8225426651, 8416311129, 8606476062, 8795921456, 8984647318, 9172653650, 9359940459, 9546507751, 9732355533, 9917483809,
  10101892587, 10285581874, 10468551676, 10650802000, 10832332854, 11013144246, 11193236182, 11372608670, 11551261718, 11729195335,
  11906409528, 12082904305, 12258679674, 12433735644, 12608072222, 12781689416, 12954587235, 13126765687, 13298224778, 13468964517,
  13638984911, 13808285968, 13976867693, 14144730094, 14311873177, 14478296948, 14644001411, 14808986572, 14973252436, 15136799007,
  15299626286, 15461734277, 15623122981, 15783792400, 15943742532, 16102973377, 16261484933, 16419277197, 16576350166, 16732703831,
  16888338187, 17043253225, 17197448935, 17350925304, 17503682319, 17655719964, 17807038225, 17957637082, 18107516517, 18256676511,
  18405117043, 18552838094, 18699839640, 18846121660, 18991684132, 19136527034, 19280650344, 19424054038, 19566738094, 19708702491,
  19849947206, 19990472219, 20130277506, 20269363048, 20407728825, 20545374818, 20682301009, 20818507379, 20953993911, 21088760589,
  21222807399, 21356134327, 21488741358, 21620628482, 21751795687, 21882242965, 22011970307, 22140977707, 22269265157, 22396832654,
  22523680194, 22649807777, 22775215402, 22899903069, 23023870782, 23147118544, 23269646361, 23391454240, 23512542191, 23632910222,
  23752558346, 23871486576, 23989694926, 24107183413, 24223952054, 24340000870, 24455329879, 24569939103, 24683828567, 24796998294,
  24909448311, 25021178645, 25132189323, 25242480375, 25352051832, 25460903725, 25569036087, 25676448952, 25783142355, 25889116329,
  25994370912, 26098906140, 26202722051, 26305818682, 26408196073, 26509854262, 26610793290, 26711013195, 26810514017, 26909295796,
  27007358572, 27104702385, 27201327275, 27297233281, 27392420442, 27486888796, 27580638381, 27673669234, 27765981391, 27857574888,
  27948449759, 28038606036, 28128043751, 28216762935, 28304763615, 28392045818, 28478609568, 28564454888, 28649581798, 28733990316,
  28817680457, 28900652233, 28982905653, 29064440723, 29145257447, 29225355822, 29304735844, 29383397504, 29461340788, 29538565679,
  29615072154, 29690860185, 29765929740, 29840280779, 29913913258, 29986827125, 30059022324, 30130498788, 30201256446, 30271295218,
  30340615016, 30409215742, 30477097290, 30544259545, 30610702380, 30676425658, 30741429229, 30805712933, 30869276595, 30932120026,
  30994243022, 31055645363, 31116326812, 31176287146, 31235526164, 31294043682, 31351839532, 31408913560, 31465265631, 31520895628,
  31575803446, 31629988994, 31683452196, 31736192989, 31788211326, 31839507171, 31890080501, 31939931307, 31989059591, 32037465367,
  32085148659, 32132109504, 32178347948, 32223864048, 32268657871, 32312729492, 32356078996, 32398706477, 32440612037, 32481795786,
  32522257842, 32561998329, 32601017379, 32639315130, 32676891727, 32713747320, 32749882066, 32785296125, 32819989663, 32853962850,
  32887215860, 32919748872, 32951562066, 32982655633, 33013029774, 33042684693, 33071620595, 33099837685, 33127336169, 33154116253,
  33180178143, 33205522045, 33230148168, 33254056719, 33277247905, 33299721930, 33321478994, 33342519295, 33362843027, 33382450382,
  33401341547, 33419516706, 33436976036, 33453719711, 33469747899, 33485060761, 33499658455, 33513541130, 33526708932, 33539162000,
  33550900465, 33561924450, 33572234068, 33581829424, 33590710612, 33598877718, 33606330816, 33613069969, 33619095228, 33624406633,
  33629004212, 33632887979, 33636057935, 33638514067, 33640256351, 33641284744, 33641599187, 33641199607, 33640085912, 33638257993,
  33635715723, 33632458956, 33628487527, 33623801249, 33618399915, 33612283296, 33605451140, 33597903172, 33589639092, 33580658574,
  33570961267, 33560546789, 33549414734, 33537564664, 33524996110, 33511708573, 33497701518, 33482974376, 33467526541, 33451357368,
  33434466173, 33416852228, 33398514763, 33379452960, 33359665954, 33339152828, 33317912612, 33295944277, 33273246733, 33249818827,
  33225659336, 33200766965, 33175140339, 33148777998, 33121678392, 33093839869, 33065260667, 33035938907, 33005872570, 32975059488,
  32943497316, 32911183499, 32878120161, 32844309469, 32809753471, 32774454053, 32738413148, 32701632652, 32664115145, 32625861844,
  32586874576, 32547155130, 32506705258, 32465526675, 32423621058, 32380990047, 32337635244, 32293558171, 32248760355, 32203243286,
  32157008416, 32110057160, 32062390895, 32014010912, 31964918511, 31915114955, 31864601469, 31813379238, 31761449359, 31708812940,
  31655471050, 31601424719, 31546674938, 31491222656, 31435068784, 31378214194, 31320659661, 31262405975, 31203453885, 31143804098,
  31083457280, 31022414054, 30960675677, 30898243924, 30835119158, 30771301816, 30706792173, 30641590462, 30575696988, 30509111892,
  30441835268, 30373867898, 30305209777, 30235860853, 30165821027, 30095090149, 30023668022, 29951554398, 29878749111, 29805251810,
  29731062092, 29656179500, 29580603662, 29504334013, 29427369929, 29349710877, 29271356119, 29192305301, 29112557711, 29032112426,
  28950968461, 28869124765, 28786580226, 28703333822, 28619384304, 28534730352, 28449370575, 28363303509, 28276527788, 28189041798,
  28100843842, 28011932145, 27922305111, 27831960933, 27740897316, 27649112292, 27556603707, 27463369137, 27369406376, 27274712771,
  27179285963, 27083123039, 26986221270, 26888577729, 26790189350, 26691052967, 26591165254, 26490522712, 26389121725, 26286958525,
  26184029181, 26080329611, 25975855517, 25870602602, 25764566175, 25657741340, 25550122977, 25441705732, 25332483998, 25222451906,
  25111603296, 24999931705, 24887430344, 24774092154, 24659909579, 24544874645, 24428978923, 24312213484, 24194568849, 24076034930,
  23956600957, 23836255433, 23714985940, 23592779071, 23469620277, 23345493660, 23220381734, 23094265058, 22967121788, 22838927012,
  22709651036, 22579899411, 22449680061, 22318979605, 22187779060, 22056086366, 21923898644, 21791306589, 21658135901, 21524466865,
  21390296469, 21255621660, 21120439345, 20984746384, 20848539596, 20711815754, 20574565683, 20436791970, 20298491249, 20159660101,
  20020295059, 19880392604, 19739942973, 19598948738, 19457406220, 19315311692, 19172661346, 19029444859, 18885664792, 18741317179,
  18596397966, 18450903044, 18304828238, 18158169304, 18010921926, 17863074791, 17714630371, 17565584128, 17415931443, 17265667617,
  17114787866, 16963375099, 16811497694, 16658974311, 16505814563, 16351998171, 16197519634, 16042388741, 15886584403, 15730100826,
  15573027127, 15415262114, 15256799605, 15097633326, 14937756839, 14777163587, 14615846894, 14453817057, 14291049913, 14127538342,
  13963275026, 13798270521, 13632499147, 13465953113, 13298643127, 13130542253, 12961699683, 12792068558, 12621620622, 12450346870,
  12278238023, 12105284587, 11931497671, 11756846364, 11581320385, 11404909192, 11227601905, 11049409836, 10870298971, 10690257454,
  10509273096, 10327367639, 10144511931, 9960640592, 9775794170, 9589946191, 9403059541, 9215160079, 9026187644, 8836177662,
  8645055737, 8452843070, 8259510869, 8065038311, 7869409486, 7672600122, 7474584740, 7275344444, 7074855599, 6873093705,
  6670035037, 6465647286, 6259926415, 6052817093, 5844287491, 5634304051, 5422831038, 5209830259, 4995261933, 4779082506,
  4561246551, 4341704731, 4120415597, 3897307289, 3672318006, 3445380720, 3216421910, 2985360886, 2752109221, 2516568356,
  2278632730, 2038171248, 1795042946, 1549085720, 1300109984, 1047893220, 792163765, 532589842, 268750984, 0]

private def c169_out : List Nat :=
[0, 198118788, 395601484, 592447799, 788657443, 984230129, 1179165571, 1373463483, 1567123581, 1760145583,
  1952529207, 2144274173, 2335380202, 2525847017, 2715674341, 2904861899, 3093409418, 3281316625, 3468583249, 3655209021,
  3841193673, 4026536938, 4211238551, 4395298248, 4578715766, 4761490845, 4943623225, 5125112647, 5305958855, 5486161593,
  5665720608, 5844635646, 6022906456, 6200532788, 6377514394, 6553851026, 6729542438, 6904588385, 7078988623, 7252742910,
  7425851005, 7598312667, 7770127658, 7941295740, 8111816677, 8281690233, 8450916173, 8619494264, 8787424273, 8954705969,
  9121339121, 9287323499, 9452658874, 9617345017, 9781381701, 9944768700, 10107505787, 10269592736, 10431029322, 10591815321,
  10751950508, 10911434660, 11070267553, 11228448963, 11385978668, 11542856444, 11699082069, 11854655319, 12009575972, 12163843804,
  12317458592, 12470420112, 12622728139, 12774382449, 12925382817, 13075729016, 13225420820, 13374458001, 13522840330, 13670567578,
  13817639513, 13964055903, 14109816514, 14254921111, 14399369457, 14543161313, 14686296438, 14828774588, 14970595518, 15111758980,
  15252264723, 15392112494, 15531302036, 15669833089, 15807705389, 15944918669, 16081472657, 16217367078, 16352601651, 16487176091,
  16621090108, 16754343404, 16886935677, 17018866618, 17150135909, 17280743226, 17410688257, 17539970706, 17668590293, 17796546750,
  17923839823, 18050469268, 18176434854, 18301736362, 18426373585, 18550346326, 18673654401, 18796297635, 18918275865, 19039588939,
  19160236714, 19280219059, 19399535851, 19518186978, 19636172338, 19753491838, 19870145394, 19986132931, 20101454383, 20216109693,
  20330098813, 20443421705, 20556078338, 20668068688, 20779392741, 20890050489, 21000041931, 21109367075, 21218025935, 21326018532,
  21433344893, 21540005053, 21645999053, 21751326940, 21855988767, 21959984594, 22063314486, 22165978514, 22267976754, 22369309288,
  22469976202, 22569977590, 22669313549, 22767984180, 22865989588, 22963329884, 23060005181, 23156015598, 23251361256, 23346042282,
  23440058805, 23533410957, 23626098874, 23718122695, 23809482562, 23900178619, 23990211013, 24079579893, 24168285411, 24256327721,
  24343706978, 24430423339, 24516476963, 24601868010, 24686596642, 24770663021, 24854067311, 24936809675, 25018890279, 25100309288,
  25181066868, 25261163184, 25340598401, 25419372685, 25497486201, 25574939116, 25651731602, 25727863830, 25803335969, 25878148187,
  25952300650, 26025793522, 26098626963, 26170801133, 26242316191, 26313172293, 26383369593, 26452908240, 26521788380, 26590010155,
  26657573704, 26724479161, 26790726657, 26856316318, 26921248264, 26985522612, 27049139474, 27112098955, 27174401157, 27236046174,
  27297034097, 27357365012, 27417038997, 27476056124, 27534416458, 27592120056, 27649166968, 27705557237, 27761290897, 27816367974,
  27870788486, 27924552441, 27977659838, 28030110668, 28081904911, 28133042538, 28183523510, 28233347776, 28282515274, 28331025931,
  28378879662, 28426076369, 28472615942, 28518498259, 28563723182, 28608290561, 28652200230, 28695452010, 28738045705, 28779981103,
  28821257976, 28861876079, 28901835149, 28941134904, 28979775043, 29017755246, 29055075172, 29091734459, 29127732722, 29163069554,
  29197744523, 29231757172, 29265107017, 29297793547, 29329816223, 29361174474, 29391867698, 29421895261, 29451256492, 29479950685,
  29507977093, 29535334929, 29562023360, 29588041508, 29613388444, 29638063184, 29662064687, 29685391847, 29708043491, 29730018367,
  29751315140, 29771932379, 29791868544, 29811121960, 29829694363, 29847587832, 29864804594, 29881346305, 29897214601, 29912411071,
  29926937309, 29940794890, 29953985367, 29966510274, 29978371098, 29989569331, 30000106445, 30009983892, 30019203103, 30027765462,
  30035672306, 30042925006, 30049524965, 30055473458, 30060771711, 30065421041, 30069422716, 30072778012, 30075488325, 30077554831,
  30078978658, 30079760941, 30079902853, 30079405487, 30078269916, 30076497192, 30074088345, 30071044385, 30067366331, 30063055180,
  30058111879, 30052537352, 30046332534, 30039498338, 30032035718, 30023945544, 30015228569, 30005885587, 29995917371, 29985325226,
  29974109418, 29962270686, 29949809748, 29936727298, 29923024009, 29908700531, 29893757491, 29878195493, 29862015084, 29845216822,
  29827801242, 29809768857, 29791120154, 29771855599, 29751975595, 29731480559, 29710370884, 29688646937, 29666309063, 29643357541,
  29619792665, 29595614704, 29570823901, 29545420473, 29519404611, 29492776480, 29465536218, 29437683896, 29409219598, 29380143382,
  29350455277, 29320155285, 29289243380, 29257720025, 29225586086, 29192841351, 29159485666, 29125518757, 29090940320, 29055750110,
  29019947759, 28983532867, 28946505564, 28908865379, 28870611809, 28831744315, 28792262324, 28752165228, 28711452382, 28670123207,
  28628176983, 28585612953, 28542430320, 28498628356, 28454206184, 28409162886, 28363497613, 28317209362, 28270297426, 28222760826,
  28174598421, 28125809023, 28076391396, 28026344256, 27975666391, 27924356415, 27872412887, 27819834314, 27766619147, 27712765912,
  27658272943, 27603138514, 27547360836, 27490938260, 27433868974, 27376150790, 27317781772, 27258759839, 27199082702, 27138748240,
  27077753987, 27016097702, 26953776716, 26890788502, 26827130377, 26762799550, 26697793153, 26632108190, 26565741533, 26498689960,
  26430950128, 26362518568, 26293391692, 26223565741, 26153036954, 26081801265, 26009854442, 25937192081, 25863809592, 25789702184,
  25714864860, 25639292393, 25562979319, 25485919913, 25408108238, 25329537965, 25250202438, 25170094641, 25089207164, 25007532162,
  24925061311, 24841785751, 24757696049, 24672782047, 24587032812, 24500436510, 24412980250, 24324649892, 24235429760, 24145302285,
  24054247473, 23962241236, 23869845458, 23777119978, 23684092042, 23590667229, 23496843736, 23402615474, 23307984868, 23212950059,
  23117509167, 23021660291, 22925397124, 22828722117, 22731633309, 22634128719, 22536206345, 22437859641, 22339081978, 22239880398,
  22140262028, 22040206257, 21939706226, 21838778482, 21737416134, 21635621721, 21533416932, 21430765992, 21327661757, 21224106719,
  21120108305, 21015654310, 20910742304, 20805369819, 20699534377, 20593233458, 20486469617, 20379240304, 20271537766, 20163359347,
  20054707635, 19945579942, 19835984187, 19725906989, 19615329360, 19504259240, 19392693744, 19280723566, 19168174402, 19055126535,
  18941576950, 18827522592, 18712960362, 18597887119, 18482299678, 18366194810, 18249563336, 18132407841, 18014724953, 17896511251,
  17777763265, 17658477471, 17538644103, 17418265731, 17297338669, 17175859188, 17053823475, 16931221205, 16808054933, 16684320690,
  16560014417, 16435132001, 16309669262, 16183621952, 16056985751, 15929749340, 15801915187, 15673478749, 15544435402, 15414780441,
  15284509079, 15153704217, 15022434228, 14890517768, 14757964443, 14624753968, 14490880838, 14356354833, 14221154859, 14085275115,
  13948804713, 13811642452, 13673782145, 13535217509, 13395942099, 13255949352, 13115232583, 12973802081, 12831633676, 12688720238,
  12545054442, 12400646833, 12255471723, 12109521312, 11962806299, 11815299736, 11667050805, 11518012637, 11368156965, 11217474773,
  11065956771, 10913593450, 10760395908, 10606333221, 10451395094, 10295570972, 10138849961, 9981243357, 9822717130, 9663259408,
  9502857985, 9341534586, 9179260043, 9015968953, 8851701845, 8686432226, 8520122959, 8352799881, 8184402808, 8014967139,
  7844418452, 7672777921, 7500016725, 7326114011, 7151053837, 6974811895, 6797362671, 6618687230, 6438761898, 6257562131,
  6075064158, 5891235620, 5706072426, 5519519190, 5331544021, 5142113295, 4951191206, 4758739482, 4564718257, 4369083884,
  4171790835, 3972789659, 3772038783, 3569466203, 3365009963, 3158602855, 2950171153, 2739633931, 2526902488, 2311877937,
  2094454328, 1874500088, 1651873655, 1426412160, 1197924993, 966188202, 730927977, 491808958, 248403517, 0]

private def c170_out : List Nat :=
[0, 185073857, 369543534, 553409002, 736670231, 919327194, 1101379864, 1282828214, 1463672220, 1643911858,
  1823547105, 2002577939, 2181004338, 2358826282, 2536043751, 2712656727, 2888665193, 3064069131, 3238868525, 3413063361,
  3586653624, 3759639300, 3932020376, 4103796840, 4274968681, 4445535888, 4615498451, 4784856360, 4953609607, 5121758182,
  5289302078, 5456241288, 5622575804, 5788305620, 5953430730, 6117951127, 6281866806, 6445177762, 6607883989, 6769985483,
  6931482238, 7092374250, 7252661514, 7412344026, 7571421780, 7729894772, 7887762997, 8045026449, 8201685124, 8357739015,
  8513188116, 8668032421, 8822271922, 8975906612, 9128936483, 9281361526, 9433181732, 9584397090, 9735007590, 9885013219,
  10034413964, 10183209811, 10331400745, 10478986750, 10625967807, 10772343898, 10918115002, 11063281097, 11207842160, 11351798164,
  11495149083, 11637894888, 11780035547, 11921571027, 12062501293, 12202826307, 12342546029, 12481660416, 12620169422, 12758073000,
  12895371098, 13032063661, 13168150632, 13303631951, 13438507553, 13572777369, 13706441328, 13839499354, 13971951366, 14103797280,
  14235037006, 14365670449, 14495697510, 14625118084, 14753932061, 14882139324, 15009739749, 15136733207, 15263119561, 15388898667,
  15514070372, 15638634514, 15762590923, 15885939438, 16008679907, 16130812190, 16252336159, 16373251695, 16493558687, 16613257033,
  16732346639, 16850827420, 16968699298, 17085962203, 17202616073, 17318660853, 17434096496, 17548922962, 17663140218, 17776748238,
  17889747002, 18002136497, 18113916717, 18225087662, 18335649337, 18445601754, 18554944931, 18663678891, 18771803664, 18879319286,
  18986225797, 19092523243, 19198211674, 19303291145, 19407761717, 19511623454, 19614876424, 19717520700, 19819556360, 19920983484,
  20021802157, 20122012468, 20221614508, 20320608373, 20418994162, 20516771978, 20613941925, 20710504112, 20806458648, 20901805650,
  20996545234, 21090677517, 21184202620, 21277120665, 21369431777, 21461136083, 21552233710, 21642724788, 21732609448, 21821887822,
  21910560044, 21998626248, 22086086569, 22172941144, 22259190109, 22344833601, 22429871758, 22514304717, 22598132616, 22681355592,
  22763973782, 22845987324, 22927396353, 23008201006, 23088401417, 23167997721, 23246990051, 23325378538, 23403163313, 23480344504,
  23556922239, 23632896643, 23708267840, 23783035954, 23857201113, 23930763441, 24003723061, 24076080092, 24147834649, 24218986844,
  24289536786, 24359484579, 24428830327, 24497574129, 24565716080, 24633256270, 24700194785, 24766531705, 24832267105, 24897401056,
  24961933622, 25025864863, 25089194832, 25151923576, 25214051137, 25275577550, 25336502844, 25396827041, 25456550157, 25515672203,
  25574193181, 25632113085, 25689431902, 25746149611, 25802266182, 25857781576, 25912695747, 25967008637, 26020720181, 26073830303,
  26126338917, 26178245928, 26229551229, 26280254704, 26330356226, 26379855655, 26428752840, 26477047617, 26524739810, 26571829230,
  26618315674, 26664198927, 26709478758, 26754154922, 26798227160, 26841695196, 26884558739, 26926817481, 26968471097, 27009519245,
  27049961563, 27089797671, 27129027170, 27167649640, 27205664642, 27243071713, 27279870368, 27316060099, 27351640374, 27386610633,
  27420970292, 27454718738, 27487855328, 27520379391, 27552290222, 27583587084, 27614269204, 27644335772, 27673785939, 27702618815,
  27730833465, 27758428906, 27785404107, 27811757982, 27837489387, 27862597115, 27887079889, 27910936358, 27934165085, 27956764538,
  27978733078, 28000068932, 28020773542, 28040848329, 28060295058, 28079115645, 28097311438, 28114883768, 28131833920, 28148163188,
  28163872847, 28178964153, 28193438343, 28207296610, 28220540155, 28233170159, 28245187786, 28256594181, 28267390443, 28277577625,
  28287156818, 28296129145, 28304495604, 28312257145, 28319414811, 28325969597, 28331922508, 28337274671, 28342026995, 28346180342,
  28349735584, 28352693631, 28355055316, 28356821452, 28357992835, 28358570239, 28358554420, 28357946145, 28356746161, 28354955165,
  28352573834, 28349602856, 28346042901, 28341894679, 28337158819, 28331835834, 28325926280, 28319430694, 28312350142, 28304684660,
  28296434755, 28287600914, 28278183602, 28268183264, 28257600323, 28246435182, 28234688222, 28222359768, 28209450158, 28195959708,
  28181888712, 28167237442, 28152006148, 28136195022, 28119804268, 28102834067, 28085284579, 28067155940, 28048448224, 28029161519,
  28009295890, 27988851378, 27967827999, 27946225744, 27924044579, 27901284447, 27877945222, 27854026794, 27829529028, 27804451761,
  27778794804, 27752557942, 27725741447, 27698345994, 27670371185, 27641816681, 27612682027, 27582966738, 27552670389, 27521792433,
  27490332293, 27458289919, 27425664666, 27392455857, 27358662781, 27324284694, 27289320818, 27253770339, 27217632510, 27180906445,
  27143591222, 27105685881, 27067189529, 27028101128, 26988419601, 26948143938, 26907272979, 26865805858, 26823741440, 26781078429,
  26737815484, 26693951218, 26649484196, 26604413056, 26558736263, 26512452229, 26465559315, 26418055827, 26369940147, 26321210467,
  26271864919, 26221901574, 26171318644, 26120114177, 26068285851, 26015831594, 25962749190, 25909036219, 25854690427, 25799709218,
  25744090221, 25687830641, 25630927823, 25573378958, 25515181132, 25456331354, 25396826507, 25336663343, 25275838522, 25214348583,
  25152189942, 25089358896, 25025851573, 24961664101, 24896792304, 24831231843, 24764978206, 24698026699, 24630372429, 24562010297,
  24492934978, 24423140911, 24352622275, 24281373041, 24209386790, 24136656777, 24063175902, 23988936672, 23913931162, 23838150973,
  23761587173, 23684230259, 23606070011, 23527095435, 23447294645, 23366654702, 23285161428, 23202799116, 23119550179, 23035394618,
  22950308366, 22864834313, 22778970719, 22692777423, 22606281671, 22519389042, 22432097733, 22344401655, 22256303233, 22167800608,
  22078891900, 21989575208, 21899844225, 21809701402, 21719144778, 21628172372, 21536782182, 21444967662, 21352722183, 21260052787,
  21166966601, 21073443014, 20979475167, 20885079607, 20790249443, 20694987214, 20599314610, 20503195854, 20406623803, 20309600949,
  20212134719, 20114212908, 20015833086, 19916992785, 19817689527, 19717920792, 19617689135, 19516992006, 19415821652, 19314175417,
  19212055889, 19109460380, 19006396809, 18902851795, 18798806350, 18694268414, 18589235102, 18483797108, 18377780128, 18271264445,
  18164247044, 18056724870, 17948694824, 17840153765, 17731098508, 17621525824, 17511426535, 17400803224, 17289652520, 17177971002,
  17065755200, 16953001590, 16839700407, 16725854219, 16611459341, 16496512044, 16381008515, 16264938429, 16148304341, 16031102282,
  15913328193, 15794977961, 15676047406, 15556532280, 15436428263, 15315724036, 15194422067, 15072517813, 14950006650, 14826883873,
  14703144695, 14578872018, 14454134213, 14328749937, 14202728796, 14076050505, 13948709559, 13820715738, 13692047948, 13562700389,
  13432762171, 13302132094, 13170803971, 13038771519, 12906028293, 12772567730, 12638383145, 12503484827, 12367848606, 12231467352,
  12094333740, 11956458315, 11817815389, 11678397162, 11538214333, 11397239954, 11255523207, 11113017223, 10969693735, 10825543727,
  10680557909, 10534726772, 10388061414, 10240530911, 10092124968, 9942833030, 9792644203, 9641569783, 9489575740, 9336650202,
  9182780963, 9027989748, 8872247389, 8715488483, 8557753560, 8399016125, 8239239042, 8078448148, 7916583259, 7753679774,
  7589663271, 7424554924, 7258325912, 7090955382, 6922427392, 6752717634, 6581800594, 6409657338, 6236264190, 6061596607,
  5885630818, 5708334464, 5529703454, 5349682402, 5168239417, 4985340875, 4800950970, 4615031430, 4427542390, 4238440202,
  4047679337, 3855210345, 3660991653, 3464951257, 3267027201, 3067152277, 2865252759, 2661247721, 2455048462, 2246556096,
  2035664671, 1822242615, 1606148367, 1387219056, 1165264073, 940059466, 711331425, 478744590, 241871333, 0]

private def c171_out : List Nat :=
[0, 183464826, 366331026, 548598589, 730267504, 911337761, 1091809351, 1271682265, 1450956496, 1629632037,
  1807708882, 1985187026, 2162066464, 2338347192, 2514029206, 2689112504, 2863597085, 3037482947, 3210770089, 3383458511,
  3555548214, 3727039198, 3897931466, 4068225019, 4237919860, 4407015992, 4575513419, 4743412144, 4910712171, 5077413505,
  5243516151, 5409020113, 5573925397, 5738232008, 5901939951, 6065049232, 6227559857, 6389471831, 6550785160, 6711499849,
  6871615903, 7031133328, 7190052129, 7348372311, 7506093879, 7663216836, 7819741186, 7975666933, 8130994080, 8285722628,
  8439852580, 8593383936, 8746316696, 8898650860, 9050386427, 9201523394, 9352061758, 9502001515, 9651342659, 9800085183,
  9948229079, 10095774339, 10242720951, 10389068903, 10534818182, 10679968772, 10824520656, 10968473815, 11111828227, 11254583870,
  11396740719, 11538298747, 11679257923, 11819618216, 11959379591, 12098542011, 12237105436, 12375069822, 12512435124, 12649201292,
  12785368274, 12920936014, 13055904452, 13190273525, 13324043165, 13457213301, 13589783857, 13721754752, 13853125901, 13983897214,
  14114068595, 14243639944, 14372611153, 14500982110, 14628752696, 14755922785, 14882492243, 15008460930, 15133828697, 15258595386,
  15382760830, 15506324872, 15629287362, 15751648163, 15873407149, 15994564203, 16115119215, 16235072085, 16354422719, 16473171032,
  16591316947, 16708860394, 16825801310, 16942139640, 17057875335, 17173008354, 17287538663, 17401466233, 17514791043, 17627513077,
  17739632326, 17851148787, 17962062462, 18072373359, 18182081493, 18291186883, 18399689554, 18507589538, 18614886871, 18721581593,
  18827673749, 18933163390, 19038050569, 19142335345, 19246017781, 19349097944, 19451575904, 19553451735, 19654725516, 19755397328,
  19855467255, 19954935386, 20053801812, 20152066628, 20249729932, 20346791822, 20443252402, 20539111778, 20634370058, 20729027351,
  20823083769, 20916539426, 21009394436, 21101648917, 21193302988, 21284356769, 21374810381, 21464663946, 21553917588, 21642571431,
  21730625601, 21818080223, 21904935424, 21991191330, 22076848069, 22161905767, 22246364551, 22330224547, 22413485882, 22496148682,
  22578213072, 22659679176, 22740547118, 22820817021, 22900489007, 22979563196, 23058039707, 23135918657, 23213200161, 23289884333,
  23365971285, 23441461129, 23516353982, 23590649956, 23664349161, 23737451703, 23809957686, 23881867211, 23953180373, 24023897265,
  24094017978, 24163542599, 24232471211, 24300803891, 24368540713, 24435681745, 24502227049, 24568176684, 24633530702, 24698289151,
  24762452071, 24826019497, 24888991459, 24951367980, 25013149076, 25074334757, 25134925027, 25194919884, 25254319319, 25313123314,
  25371331844, 25428944875, 25485962365, 25542384265, 25598210515, 25653441046, 25708075781, 25762114633, 25815557504, 25868404288,
  25920654866, 25972309111, 26023366884, 26073828034, 26123692399, 26172959804, 26221630062, 26269702973, 26317178324, 26364055889,
  26410335427, 26456016682, 26501099385, 26545583250, 26589467976, 26632753245, 26675438723, 26717524057, 26759008877, 26799892794,
  26840175399, 26879856264, 26918934940, 26957410957, 26995283822, 27032553019, 27069218007, 27105278220, 27140733066, 27175581925,
  27209824148, 27243459057, 27276485941, 27308904058, 27340712629, 27371910839, 27402497835, 27432472722, 27461834561, 27490582367,
  27518715105, 27546231687, 27573130968, 27599411739, 27625072724, 27650112572, 27674529847, 27698323021, 27721490457, 27744030389,
  27765944228, 27787233368, 27807899184, 27827943393, 27847367862, 27866173894, 27884362774, 27901935744, 27918894053, 27935238932,
  27950971593, 27966093230, 27980604994, 27994508044, 28007803519, 28020492540, 28032576211, 28044055591, 28054931693, 28065205566,
  28074878294, 28083950835, 28092424101, 28100299096, 28107576776, 28114258108, 28120344179, 28125835861, 28130733979, 28135039369,
  28138752903, 28141875379, 28144407574, 28146350248, 28147704141, 28148469974, 28148648479, 28148240368, 28147246304, 28145666931,
  28143502905, 28140754860, 28137423475, 28133509346, 28129012954, 28123934824, 28118275461, 28112035897, 28105216140, 28097816666,
  28089837931, 28081280371, 28072144401, 28062430415, 28052138786, 28041269867, 28029823953, 28017801355, 28005202361, 27992027237,
  27978276228, 27963949557, 27949047388, 27933569899, 27917517246, 27900889562, 27883686957, 27865909480, 27847557194, 27828630140,
  27809128333, 27789051766, 27768400405, 27747174194, 27725373051, 27702996827, 27680045390, 27656518582, 27632416219, 27607738089,
  27582483955, 27556654066, 27530249068, 27503268544, 27475712136, 27447579368, 27418869735, 27389582793, 27359717977, 27329274691,
  27298252863, 27266651831, 27234470900, 27201709343, 27168366398, 27134441270, 27099933130, 27064841213, 27029164618, 26992902407,
  26956053605, 26918617304, 26880592452, 26841977956, 26802772794, 26762975791, 26722586066, 26681602470, 26640023696, 26597848390,
  26555075153, 26511702539, 26467729174, 26423153512, 26377973956, 26332188856, 26285796508, 26238795284, 26191183367, 26142958882,
  26094119891, 26044664597, 25994591041, 25943896895, 25892580080, 25840638374, 25788069352, 25734870754, 25681039981, 25626574656,
  25571471981, 25515729298, 25459343797, 25402312561, 25344632597, 25286300789, 25227313888, 25167668554, 25107361328, 25046388629,
  24984746756, 24922431841, 24859440015, 24795767108, 24731408788, 24666360550, 24600617708, 24534175379, 24467028474, 24399171681,
  24330599451, 24261305979, 24191285250, 24120530864, 24049036096, 23976793867, 23903796709, 23830036723, 23755505539, 23680194257,
  23604093408, 23527192812, 23449481518, 23370947688, 23291578438, 23211359650, 23130275687, 23048309043, 22965439812, 22881644045,
  22797462208, 22712892570, 22627933391, 22542644510, 22457053173, 22371064959, 22284678065, 22197886402, 22110692395, 22023094185,
  21935089892, 21846677615, 21757851047, 21668612639, 21578960430, 21488892439, 21398406664, 21307496559, 21216155495, 21124390514,
  21032208743, 20939589571, 20846526139, 20753034995, 20659109246, 20564751432, 20469983243, 20374768903, 20279101267, 20182982828,
  20086421013, 19989403618, 19891928212, 19793992326, 19695593483, 19596729163, 19497401921, 19397609208, 19297343270, 19196601451,
  19095386338, 18993695244, 18891536088, 18788895489, 18685754459, 18582120938, 18477992041, 18373458462, 18268345897, 18162734629,
  18056621644, 17950003885, 17842878255, 17735241612, 17627090771, 17518422502, 17409227628, 17299508732, 17189262443, 17078485340,
  16967173953, 16855324758, 16742927990, 16629986217, 16516495754, 16402452872, 16287853758, 16172688087, 16056958414, 15940660770,
  15823791096, 15706345279, 15588319139, 15469708428, 15350508826, 15230709014, 15110311460, 14989311621, 14867704873, 14745486511,
  14622651748, 14499283486, 14375450096, 14250970235, 14125853509, 14000079634, 13873643103, 13746553697, 13618790322, 13490347178,
  13361313375, 13231587713, 13101164006, 12970035969, 12838197158, 12705641010, 12572360840, 12438366937, 12303635131, 12168158292,
  12031929095, 11894958086, 11757219575, 11618705763, 11479427349, 11339357385, 11198545053, 11056943484, 10914524411, 10771278818,
  10627197415, 10482270693, 10336509750, 10189883662, 10042382134, 9893994611, 9744710199, 9594540194, 9443450566, 9291429443,
  9138464620, 8984577821, 8829739877, 8673885387, 8517054879, 8359221859, 8200349192, 8040462713, 7879502239, 7717503169,
  7554391081, 7390187149, 7224862552, 7058396437, 6890772862, 6721967519, 6551954894, 6380716053, 6208227320, 6034464152,
  5859402778, 5683010839, 5505284245, 5326167608, 5145629038, 4963634911, 4780149421, 4595134296, 4408549671, 4220351898,
  4030495449, 3838930872, 3645616595, 3450480614, 3253460973, 3054490464, 2853495361, 2650394738, 2445099894, 2237511943,
  2027524933, 1815007292, 1599817459, 1381792563, 1160741996, 936441804, 708618178, 476935759, 240966918, 0]

private def c172_m0 : List Nat :=
[0, 181304997, 362018072, 542139243, 721668526, 900605940, 1078951504, 1256705236, 1433867156, 1610437285,
  1786415643, 1961802251, 2136597130, 2310800303, 2484411792, 2657431620, 2829859810, 3001696386, 3172941371, 3343594790,
  3513656667, 3683127026, 3852005893, 4020293292, 4187989248, 4355093787, 4521606934, 4687528715, 4852859155, 5017598279,
  5181746113, 5345302681, 5508268009, 5670642122, 5832425044, 5993616799, 6154217412, 6314226906, 6473645305, 6632472632,
  6790708909, 6948354157, 7105408399, 7261871654, 7417743943, 7573025285, 7727715699, 7881815202, 8035323810, 8188241540,
  8340568406, 8492304421, 8643449598, 8794003948, 8943967481, 9093340206, 9242122130, 9390313258, 9537913595, 9684923143,
  9831341902, 9977169871, 10122407048, 10267053427, 10411109001, 10554573761, 10697447695, 10839730789, 10981423027, 11122524390,
  11263034856, 11402954401, 11542282997, 11681020615, 11819167220, 11956722776, 12093687242, 12230060574, 12365842725, 12501033643,
  12635633273, 12769641555, 12903058424, 13035883812, 13168117645, 13299759844, 13430810325, 13561268998, 13691135768, 13820410533,
  13949093185, 14077183609, 14204681683, 14331587277, 14457900254, 14583620466, 14708747758, 14833281983, 14957223002, 15080570685,
  15203324911, 15325485569, 15447052559, 15568025788, 15688405172, 15808190633, 15927382102, 16045979516, 16163982820, 16281391965,
  16398206909, 16514427617, 16630054060, 16745086216, 16859524068, 16973367606, 17086616826, 17199271729, 17311332322, 17422798617,
  17533670632, 17643948389, 17753631917, 17862721248, 17971216421, 18079117480, 18186424472, 18293137450, 18399256470, 18504781592,
  18609712881, 18714050404, 18817794234, 18920944446, 19023501119, 19125464335, 19226834179, 19327610740, 19427794109, 19527384380,
  19626381651, 19724786021, 19822597593, 19919816471, 20016442761, 20112476575, 20207918023, 20302767218, 20397024274, 20490689307,
  20583762434, 20676243773, 20768133445, 20859431571, 20950138273, 21040253673, 21129777895, 21218711064, 21307053303, 21394804738,
  21481965493, 21568535694, 21654515465, 21739904932, 21824704219, 21908913449, 21992532747, 22075562234, 22158002033, 22239852264,
  22321113048, 22401784502, 22481866744, 22561359890, 22640264053, 22718579346, 22796305878, 22873443758, 22949993091, 23025953984,
  23101326547, 23176110886, 23250307104, 23323915301, 23396935573, 23469368013, 23541212710, 23612469749, 23683139213, 23753221182,
  23822715730, 23891622926, 23959942836, 24027675518, 24094821028, 24161379414, 24227350720, 24292734984, 24357532237, 24421742506,
  24485365811, 24548402165, 24610851574, 24672714039, 24733989555, 24794678110, 24854779684, 24914294249, 24973221770, 25031562203,
  25089315496, 25146481588, 25203060410, 25259051883, 25314455919, 25369272420, 25423501278, 25477142376, 25530195585, 25582660766,
  25634537770, 25685826436, 25736526590, 25786638047, 25836160609, 25885094066, 25933438194, 25981192756, 26028357500, 26074932160,
  26120916456, 26166310091, 26211112754, 26255324117, 26298943835, 26341971545, 26384406867, 26426249401, 26467498729, 26508154413,
  26548215994, 26587682992, 26626554904, 26664831205, 26702511344, 26739594747, 26776080812, 26811968911, 26847258386, 26881948551,
  26916038687, 26949528043, 26982415834, 27014701237, 27046383392, 27077461397, 27107934307, 27137801132, 27167060831, 27195712312,
  27223754424, 27251185956, 27278005627, 27304212084, 27329803891, 27354779518, 27379137329, 27402875558, 27425995574, 27448498726,
  27470386346, 27491659748, 27512320586, 27532370663, 27551811222, 27570643489, 27588868648, 27606487889, 27623502385, 27639913290,
  27655721742, 27670928835, 27685535671, 27699543334, 27712952890, 27725765388, 27737981831, 27749603180, 27760630430, 27771064611,
  27780906629, 27790157344, 27798817707, 27806888623, 27814371007, 27821265895, 27827574109, 27833296424, 27838433626, 27842986539,
  27846955911, 27850342472, 27853146933, 27855369987, 27857012307, 27858074579, 27858557469, 27858461594, 27857787553, 27856535955,
  27854707390, 27852302492, 27849321812, 27845765789, 27841634904, 27836929619, 27831650921, 27825798778, 27819373624, 27812375874,
  27804805922, 27796664142, 27787950888, 27778666492, 27768811267, 27758385470, 27747389372, 27735823222, 27723687248, 27710981657,
  27697706634, 27683862306, 27669448814, 27654466277, 27638914792, 27622794433, 27606105213, 27588847161, 27571020281, 27552624555,
  27533659941, 27514126372, 27494023757, 27473351981, 27452110863, 27430300238, 27407919916, 27384969680, 27361449288, 27337358471,
  27312697444, 27287466817, 27261666144, 27235295036, 27208352989, 27180839470, 27152754006, 27124096003, 27094864838, 27065060409,
  27034682027, 27003728970, 26972200485, 26940095784, 26907414047, 26874154420, 26840316113, 26805898200, 26770899719, 26735319671,
  26699157125, 26662411005, 26625080197, 26587163654, 26548660180, 26509568871, 26469888557, 26429617908, 26388755552, 26347300069,
  26305249994, 26262603932, 26219360320, 26175517541, 26131073928, 26086027759, 26040377389, 25994120985, 25947256654, 25899782443,
  25851696539, 25802996967, 25753681386, 25703747702, 25653193681, 25602016884, 25550215038, 25497785533, 25444725980, 25391033571,
  25336705637, 25281739358, 25226131808, 25169879986, 25112980767, 25055430896, 24997227027, 24938365695, 24878843314, 24818656178,
  24757800417, 24696272159, 24634067231, 24571181301, 24507609866, 24443348240, 24378391543, 24312734691, 24246372376, 24179299056,
  24111508934, 24042996004, 23973753878, 23903775843, 23833054836, 23761583406, 23689353674, 23616357292, 23542585385, 23468028514,
  23392676529, 23316518518, 23239542683, 23161736189, 23083084971, 23003573456, 22923184210, 22841897416, 22759689233, 22677096686,
  22594118069, 22510751651, 22426995692, 22342910031, 22258521914, 22173736920, 22088553246, 22002964803, 21916974016, 21830579026,
  21743777953, 21656568896, 21568945548, 21480910360, 21392461371, 21303596600, 21214314045, 21124607160, 21034469316, 20943907555,
  20852929004, 20761513052, 20669652840, 20577364915, 20484642386, 20391487792, 20297922822, 20203911701, 20109447285, 20014532066,
  19919173471, 19823359295, 19727087108, 19630354442, 19533158819, 19435497719, 19337373697, 19238784203, 19139721484, 19040182884,
  18940170991, 18839683117, 18738727181, 18637289802, 18535351992, 18432921691, 18329996014, 18226665655, 18122756310, 18018348262,
  17913438496, 17808023957, 17702101546, 17595668122, 17488720500, 17381255451, 17273263796, 17164748120, 17055705051, 16946131168,
  16836023001, 16725377026, 16614183477, 16502444924, 16390157681, 16277318019, 16163922125, 16049959674, 15935433221, 15820338797,
  15704672343, 15588429746, 15471606826, 15354199335, 15236202953, 15117606361, 14998412027, 14878615408, 14758211880, 14637196738,
  14515565195, 14393400152, 14270769982, 14147493341, 14023579835, 13899009179, 13773775868, 13647889682, 13521329526, 13394089601,
  13266259017, 13137736575, 13008516087, 12878591270, 12747955679, 12616602751, 12484525801, 12351735118, 12218206532, 12083932913,
  11948906935, 11813139145, 11676603854, 11539293262, 11401218068, 11262351324, 11122742212, 10982343863, 10841128010, 10699085636,
  10556207453, 10412483951, 10267926228, 10122503360, 9976205052, 9829020749, 9680939557, 9531972772, 9382086364, 9231268461,
  9079506857, 8926823277, 8773188553, 8618537282, 8462909993, 8306280193, 8148610745, 7989927486, 7830170232, 7669374382,
  7507465514, 7344464802, 7180343425, 7015080530, 6848660174, 6681058051, 6512248646, 6342213024, 6170927510, 5998367562,
  5824509408, 5649320688, 5472797313, 5294883896, 5115548546, 4934757639, 4752475369, 4568663464, 4383282058, 4196287504,
  4007634274, 3817272917, 3625161860, 3431229099, 3235412678, 3037645389, 2837853506, 2635956103, 2431864479, 2225479747,
  2016695957, 1805381536, 1591394922, 1374573246, 1154725898, 931628926, 705008520, 474529320, 239763698, 0]

private def c172_out : List Nat :=
[0, 181297369, 362002840, 542116431, 721638160, 900568044, 1078906103, 1256652355, 1433806821, 1610369520,
  1786340474, 1961719703, 2136507230, 2310703076, 2484307264, 2657319817, 2829740758, 3001570111, 3172807900, 3343454149,
  3513508883, 3682972126, 3851843904, 4020124241, 4187813163, 4354910695, 4521416862, 4687331690, 4852655205, 5017387432,
  5181528396, 5345078123, 5508036638, 5670403965, 5832180130, 5993365157, 6153959070, 6313961893, 6473373649, 6632194362,
  6790424053, 6948062745, 7105110459, 7261567216, 7417433036, 7572707939, 7727391943, 7881485065, 8034987322, 8187898730,
  8340219304, 8491949058, 8643088004, 8793636153, 8943593515, 9092960099, 9241735912, 9389920960, 9537515247, 9684518775,
  9830931545, 9976753556, 10121984805, 10266625288, 10410674996, 10554133921, 10697002052, 10839279374, 10980965871, 11122061524,
  11262566312, 11402480210, 11541803191, 11680535224, 11818676276, 11956226311, 12093185288, 12229553163, 12365329888, 12500515412,
  12635109680, 12769112632, 12902524203, 13035344325, 13167572924, 13299209921, 13430255233, 13560708769, 13690570434, 13819840127,
  13948517739, 14076603156, 14204096256, 14330996909, 14457304977, 14583020313, 14708142762, 14832672176, 14956608417, 15079951355,
  15202700869, 15324856848, 15446419191, 15567387807, 15687762611, 15807543525, 15926730480, 16045323414, 16163322270, 16280727001,
  16397537564, 16513753924, 16629376052, 16744403926, 16858837530, 16972676853, 17085921891, 17198572645, 17310629123, 17422091336,
  17532959302, 17643233044, 17752912590, 17861997973, 17970489231, 18078386408, 18185689552, 18292398715, 18398513953, 18504035327,
  18608962901, 18713296743, 18817036925, 18920183522, 19022736614, 19124696282, 19226062611, 19326835690, 19427015611, 19526602467,
  19625596356, 19723997378, 19821805635, 19919021232, 20015644274, 20111674873, 20207113139, 20301959185, 20396213125, 20489875075,
  20582945152, 20675423475, 20767310164, 20858605340, 20949309125, 21039421641, 21128943012, 21217873362, 21306212816, 21393961498,
  21481119534, 21567687048, 21653664165, 21739051010, 21823847708, 21908054382, 21991671156, 22074698153, 22157135494, 22238983300,
  22320241690, 22400910784, 22480990698, 22560481548, 22639383448, 22717696509, 22795420842, 22872556555, 22949103754, 23025062545,
  23100433038, 23175215339, 23249409551, 23323015774, 23396034104, 23468464634, 23540307453, 23611562645, 23682230294, 23752310479,
  23821803275, 23890708751, 23959026972, 24026757997, 24093901880, 24160458671, 24226428414, 24291811146, 24356606898, 24420815697,
  24484437563, 24547472509, 24609920542, 24671781662, 24733055863, 24793743134, 24853843454, 24913356796, 24972283125, 25030622396,
  25088374558, 25145539550, 25202117302, 25258107736, 25313510763, 25368326285, 25422554195, 25476194374, 25529246694, 25581711016,
  25633587192, 25684875059, 25735574444, 25785685162, 25835207015, 25884139792, 25932483270, 25980237211, 26027401363, 26073975461,
  26119959224, 26165352356, 26210154545, 26254365463, 26297984765, 26341012088, 26383447052, 26425289257, 26466538285, 26507193697,
  26547255035, 26586721818, 26625593544, 26663869687, 26701549697, 26738632999, 26775118992, 26811007047, 26846296506, 26880986683,
  26915076859, 26948566283, 26981454170, 27013739697, 27045422003, 27076500187, 27106973304, 27136840363, 27166100324, 27194752094,
  27222794522, 27250226397, 27277046439, 27303253294, 27328845525, 27353821603, 27378179892, 27401918627, 27425039175, 27447542886,
  27469431091, 27490705104, 27511366579, 27531417319, 27550858567, 27569691549, 27587917448, 27605537454, 27622552740, 27638964461,
  27654773753, 27669981711, 27684589436, 27698598013, 27712008507, 27724821967, 27737039397, 27748661756, 27759690040, 27770125279,
  27779968378, 27789220197, 27797881687, 27805953753, 27813437310, 27820333394, 27826642827, 27832366383, 27837504848, 27842059046,
  27846029726, 27849417617, 27852223430, 27854447857, 27856091573, 27857155262, 27857639590, 27857545174, 27856872613, 27855622516,
  27853795473, 27851392118, 27848413002, 27844858563, 27840729282, 27836025622, 27830748569, 27824898091, 27818474622, 27811478577,
  27803910349, 27795770313, 27787058822, 27777776209, 27767922786, 27757498810, 27746504552, 27734940261, 27722806165, 27710102471,
  27696829363, 27682986968, 27668575428, 27653594861, 27638045364, 27621927011, 27605239815, 27587983805, 27570158985, 27551765337,
  27532802818, 27513271361, 27493170876, 27472501247, 27451262293, 27429453849, 27407075725, 27384127704, 27360609544, 27336520975,
  27311862212, 27286633866, 27260835491, 27234466697, 27207526980, 27180015807, 27151932705, 27123277080, 27094048309, 27064246289,
  27033870332, 27002919715, 26971393685, 26939291455, 26906612205, 26873355079, 26839519288, 26805103906, 26770107971, 26734530484,
  26698370514, 26661626985, 26624298782, 26586384859, 26547884019, 26508795358, 26469117706, 26428849734, 26387990068, 26346537290,
  26304489933, 26261846603, 26218605736, 26174765716, 26130324876, 26085281494, 26039633924, 25993380333, 25946518828, 25899047457,
  25850964405, 25802267699, 25752954996, 25703024203, 25652473086, 25601299206, 25549500290, 25497073727, 25444017128, 25390327686,
  25336002731, 25281039443, 25225434897, 25169186091, 25112289900, 25054743069, 24996542252, 24937683984, 24878164678, 24817980630,
  24757127968, 24695602820, 24633401014, 24570518218, 24506949928, 24442691458, 24377737928, 24312084255, 24245725130, 24178655011,
  24110868100, 24042358393, 23973119500, 23903144710, 23832426958, 23760958794, 23688732338, 23615739243, 23541970633, 23467417069,
  23392068402, 23315913719, 23238941223, 23161138077, 23082490218, 23002982072, 22922596206, 22841312801, 22759108017, 22676518869,
  22593543651, 22510180632, 22426428072, 22342345810, 22257961092, 22173179497, 22087999221, 22002414177, 21916426789, 21830035198,
  21743237524, 21656031866, 21568411917, 21480380128, 21391934538, 21303073166, 21213794010, 21124090524, 21033956079, 20943397717,
  20852422565, 20761010012, 20669153199, 20576868673, 20484149543, 20390998348, 20297436777, 20203429055, 20108968038, 20014056218,
  19918701022, 19822890245, 19726621457, 19629892190, 19532699966, 19435042265, 19336921642, 19238335547, 19139276227, 19039741026,
  18939732532, 18839248056, 18738295519, 18636861538, 18534927127, 18432500224, 18329577946, 18226250986, 18122345040, 18017940391,
  17913034024, 17807622884, 17701703872, 17595273847, 17488329624, 17380867974, 17272879718, 17164367441, 17055327771, 16945757287,
  16835652519, 16725009943, 16613819793, 16502084639, 16389800795, 16276964532, 16163572037, 16049612985, 15935089931, 15819998906,
  15704335850, 15588096651, 15471277130, 15353873038, 15235880055, 15117286862, 14998095927, 14878302707, 14757902578, 14636890835,
  14515262691, 14393101047, 14270474276, 14147201034, 14023290927, 13898723670, 13773493757, 13647610970, 13521054213, 13393817687,
  13265990502, 13137471459, 13008254370, 12878332952, 12747700760, 12616351231, 12484277680, 12351490396, 12217965209, 12083694988,
  11948672409, 11812908018, 11676376126, 11539068933, 11400997138, 11262133793, 11122528080, 10982133130, 10840920676, 10698881701,
  10556006916, 10412286813, 10267732489, 10122313020, 9976018111, 9828837207, 9680759414, 9531796027, 9381913018, 9231098514,
  9079340309, 8926660128, 8773028802, 8618380930, 8462757040, 8306130639, 8148464590, 7989784730, 7830030875, 7669238424,
  7507332955, 7344335642, 7180217664, 7014958168, 6848541211, 6680942486, 6512136480, 6342104257, 6170822142, 5998265593,
  5824410838, 5649225517, 5472705541, 5294795523, 5115463572, 4934676064, 4752397193, 4568588687, 4383210680, 4196219525,
  4007569694, 3817211736, 3625104078, 3431174716, 3235361694, 3037597804, 2837809320, 2635915316, 2431827091, 2225445758,
  2016665367, 1805354345, 1591371130, 1374552853, 1154708904, 931615331, 704998324, 474522523, 239760300, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 609 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 479 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 102748371 103544870 1000000 tailC_130_1024 479 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 331044028719 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    331044028719 * 796499 ^ 100 ≤ 44 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 44 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 609, (runPrimalTours 609 130 1024 100 (gsInitList180 609)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 609) (b := 130) (epsP := 1024) (s_sub_b := 479) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 102748371) (bp := 103544870) (p := 796499) (q := 1000000)
    (D := 1000000000) (A := 331044028719) (B := 44) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 609 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 440) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 609 170 44000 5 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 439) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 609 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 438) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 609 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 437) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 609 172 44000 5 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 437) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 609 172 44000 19 c171_out = c172_out := by
  have ha0 : runPrimalTours 609 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 609 172 44000 19 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 609 172 44000 t c171_out) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 609 172 44000 14 5 c171_out).trans
        ((congrArg (runPrimalTours 609 172 44000 5) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 609 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 609 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 181296549 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 609 W14_D_FIN W14_EPS_172 (runCone 609 w14OuterCone c172_out) = 181296549 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 181296549 D24 (2220865 * 2220865) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 609 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 609 609 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 609 609 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 609, (gsSchedUQ24_180 609 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 609 w14OuterStages = (runPrimalTours 609 172 W14_EPS_172 19 (runPrimalTours 609 171 W14_EPS_172 2 (runPrimalTours 609 170 W14_EPS_172 5 (runPrimalTours 609 169 W14_EPS_172 3 (runPrimalTours 609 130 W14_EPS_PRE 100 (gsInitList180 609)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 609 w14OuterStages = (runPrimalTours 609 172 44000 19 (runPrimalTours 609 171 44000 2 (runPrimalTours 609 170 44000 5 (runPrimalTours 609 169 44000 3 (runPrimalTours 609 130 1024 100 (gsInitList180 609)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 609, (runPrimalTours 609 169 44000 3 (runPrimalTours 609 130 1024 100 (gsInitList180 609))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 609, (runPrimalTours 609 170 44000 5 (runPrimalTours 609 169 44000 3 (runPrimalTours 609 130 1024 100 (gsInitList180 609)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr
  have h3 : ∀ r ≤ 609, (runPrimalTours 609 171 44000 2 (runPrimalTours 609 170 44000 5 (runPrimalTours 609 169 44000 3 (runPrimalTours 609 130 1024 100 (gsInitList180 609))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 609 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 609) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 609) (le_refl 609)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 609) (le_refl 609)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 181296549 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 609 W14_D_FIN W14_EPS_172
            (runCone 609 w14OuterCone (gsSchedUQ24_180 609 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 609 W14_D_FIN W14_EPS_172 (runCone 609 w14OuterCone c172_out) := hmono_n
      _ = 181296549 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((181296549 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2220865 * 2220865 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
