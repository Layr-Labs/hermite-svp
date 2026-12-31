import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 576` Hermite Multiplier (`gamma = 1664445 / 10000 = 166.444500`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x2 -> 170x4 -> 171x3 -> 172x21` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `171619561` (`gamma_exact = 166.444428 <= 166.444500`).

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
def W14_GAMMA_NUM : Nat := 1664445
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 2 W14_EPS_172
  , .primal 170 4 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 21 W14_EPS_172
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
[0, 1452385600, 2899719424, 4342001472, 5779231744, 7211410240, 8638536960, 10060611904, 11477635072, 12889606464,
  14296526080, 15698393920, 17095209984, 18486974272, 19873686784, 21255347520, 22631956480, 24003513664, 25370019072, 26731472704,
  28087874560, 29439224640, 30785522944, 32126769472, 33462964224, 34794107200, 36120198400, 37441237824, 38757225472, 40068161344,
  41374045440, 42674877760, 43970658304, 45261387072, 46547064064, 47827689280, 49103262720, 50373784384, 51639254272, 52899672384,
  54155038720, 55405353280, 56650616064, 57890827072, 59125986304, 60356093760, 61581149440, 62801153344, 64016105472, 65226005824,
  66430854400, 67630651200, 68825396224, 70015089472, 71199730944, 72379320640, 73553858560, 74723344704, 75887779072, 77047161664,
  78201492480, 79350771520, 80494998784, 81634174272, 82768297984, 83897369920, 85021390080, 86140358464, 87254275072, 88363139904,
  89466952960, 90565714240, 91659423744, 92748081472, 93831687424, 94910241600, 95983744000, 97052194624, 98115593472, 99173940544,
  100227235840, 101275479360, 102318671104, 103356811072, 104389899264, 105417935680, 106440920320, 107458853184, 108471734272, 109479563584,
  110482341120, 111480066880, 112472740864, 113460363072, 114442933504, 115420452160, 116392919040, 117360334144, 118322697472, 119280009024,
  120232268800, 121179476800, 122121633024, 123058737472, 123990790144, 124917791040, 125839740160, 126756637504, 127668483072, 128575276864,
  129477018880, 130373709120, 131265347584, 132151934272, 133033469184, 133909952320, 134781383680, 135647763264, 136509091072, 137365367104,
  138216591360, 139062763840, 139903884544, 140739953472, 141570970624, 142396936000, 143217849600, 144033711424, 144844521472, 145650279744,
  146450986240, 147246640960, 148037243904, 148822795072, 149603294464, 150378742080, 151149137920, 151914481984, 152674774272, 153430014784,
  154180203520, 154925340480, 155665425664, 156400459072, 157130440704, 157855370560, 158575248640, 159290074944, 159999849472, 160704572224,
  161404243200, 162098862400, 162788429824, 163472945472, 164152409344, 164826821440, 165496181760, 166160490304, 166819747072, 167473952064,
  168123105280, 168767206720, 169406256384, 170040254272, 170669200384, 171293094720, 171911937280, 172525728064, 173134467072, 173738154304,
  174336789760, 174930373440, 175518905344, 176102385472, 176680813824, 177254190400, 177822515200, 178385788224, 178944009472, 179497178944,
  180045296640, 180588362560, 181126376704, 181659339072, 182187249664, 182710108480, 183227915520, 183740670784, 184248374272, 184751025984,
  185248625920, 185741174080, 186228670464, 186711115072, 187188507904, 187660848960, 188128138240, 188590375744, 189047561472, 189499695424,
  189946777600, 190388808000, 190825786624, 191257713472, 191684588544, 192106411840, 192523183360, 192934903104, 193341571072, 193743187264,
  194139751680, 194531264320, 194917725184, 195299134272, 195675491584, 196046797120, 196413050880, 196774252864, 197130403072, 197481501504,
  197827548160, 198168543040, 198504486144, 198835377472, 199161217024, 199482004800, 199797740800, 200108425024, 200414057472, 200714638144,
  201010167040, 201300644160, 201586069504, 201866443072, 202141764864, 202412034880, 202677253120, 202937419584, 203192534272, 203442597184,
  203687608320, 203927567680, 204162475264, 204392331072, 204617135104, 204836887360, 205051587840, 205261236544, 205465833472, 205665378624,
  205859872000, 206049313600, 206233703424, 206413041472, 206587327744, 206756562240, 206920744960, 207079875904, 207233955072, 207382982464,
  207526958080, 207665881920, 207799753984, 207928574272, 208052342784, 208171059520, 208284724480, 208393337664, 208496899072, 208595408704,
  208688866560, 208777272640, 208860626944, 208938929472, 209012180224, 209080379200, 209143526400, 209201621824, 209254665472, 209302657344,
  209345597440, 209383485760, 209416322304, 209444107072, 209466840064, 209484521280, 209497150720, 209504728384, 209507254272, 209504728384,
  209497150720, 209484521280, 209466840064, 209444107072, 209416322304, 209383485760, 209345597440, 209302657344, 209254665472, 209201621824,
  209143526400, 209080379200, 209012180224, 208938929472, 208860626944, 208777272640, 208688866560, 208595408704, 208496899072, 208393337664,
  208284724480, 208171059520, 208052342784, 207928574272, 207799753984, 207665881920, 207526958080, 207382982464, 207233955072, 207079875904,
  206920744960, 206756562240, 206587327744, 206413041472, 206233703424, 206049313600, 205859872000, 205665378624, 205465833472, 205261236544,
  205051587840, 204836887360, 204617135104, 204392331072, 204162475264, 203927567680, 203687608320, 203442597184, 203192534272, 202937419584,
  202677253120, 202412034880, 202141764864, 201866443072, 201586069504, 201300644160, 201010167040, 200714638144, 200414057472, 200108425024,
  199797740800, 199482004800, 199161217024, 198835377472, 198504486144, 198168543040, 197827548160, 197481501504, 197130403072, 196774252864,
  196413050880, 196046797120, 195675491584, 195299134272, 194917725184, 194531264320, 194139751680, 193743187264, 193341571072, 192934903104,
  192523183360, 192106411840, 191684588544, 191257713472, 190825786624, 190388808000, 189946777600, 189499695424, 189047561472, 188590375744,
  188128138240, 187660848960, 187188507904, 186711115072, 186228670464, 185741174080, 185248625920, 184751025984, 184248374272, 183740670784,
  183227915520, 182710108480, 182187249664, 181659339072, 181126376704, 180588362560, 180045296640, 179497178944, 178944009472, 178385788224,
  177822515200, 177254190400, 176680813824, 176102385472, 175518905344, 174930373440, 174336789760, 173738154304, 173134467072, 172525728064,
  171911937280, 171293094720, 170669200384, 170040254272, 169406256384, 168767206720, 168123105280, 167473952064, 166819747072, 166160490304,
  165496181760, 164826821440, 164152409344, 163472945472, 162788429824, 162098862400, 161404243200, 160704572224, 159999849472, 159290074944,
  158575248640, 157855370560, 157130440704, 156400459072, 155665425664, 154925340480, 154180203520, 153430014784, 152674774272, 151914481984,
  151149137920, 150378742080, 149603294464, 148822795072, 148037243904, 147246640960, 146450986240, 145650279744, 144844521472, 144033711424,
  143217849600, 142396936000, 141570970624, 140739953472, 139903884544, 139062763840, 138216591360, 137365367104, 136509091072, 135647763264,
  134781383680, 133909952320, 133033469184, 132151934272, 131265347584, 130373709120, 129477018880, 128575276864, 127668483072, 126756637504,
  125839740160, 124917791040, 123990790144, 123058737472, 122121633024, 121179476800, 120232268800, 119280009024, 118322697472, 117360334144,
  116392919040, 115420452160, 114442933504, 113460363072, 112472740864, 111480066880, 110482341120, 109479563584, 108471734272, 107458853184,
  106440920320, 105417935680, 104389899264, 103356811072, 102318671104, 101275479360, 100227235840, 99173940544, 98115593472, 97052194624,
  95983744000, 94910241600, 93831687424, 92748081472, 91659423744, 90565714240, 89466952960, 88363139904, 87254275072, 86140358464,
  85021390080, 83897369920, 82768297984, 81634174272, 80494998784, 79350771520, 78201492480, 77047161664, 75887779072, 74723344704,
  73553858560, 72379320640, 71199730944, 70015089472, 68825396224, 67630651200, 66430854400, 65226005824, 64016105472, 62801153344,
  61581149440, 60356093760, 59125986304, 57890827072, 56650616064, 55405353280, 54155038720, 52899672384, 51639254272, 50373784384,
  49103262720, 47827689280, 46547064064, 45261387072, 43970658304, 42674877760, 41374045440, 40068161344, 38757225472, 37441237824,
  36120198400, 34794107200, 33462964224, 32126769472, 30785522944, 29439224640, 28087874560, 26731472704, 25370019072, 24003513664,
  22631956480, 21255347520, 19873686784, 18486974272, 17095209984, 15698393920, 14296526080, 12889606464, 11477635072, 10060611904,
  8638536960, 7211410240, 5779231744, 4342001472, 2899719424, 1452385600, 0]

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
[0, 207846892, 414974214, 621381970, 827070163, 1032038796, 1236287873, 1439817397, 1642627373, 1844717806,
  2046088700, 2246740060, 2446671892, 2645884201, 2844376993, 3042150273, 3239204049, 3435538326, 3631153112, 3826048413,
  4020224237, 4213680590, 4406417480, 4598434915, 4789732902, 4980311450, 5170170566, 5359310258, 5547730534, 5735431403,
  5922412872, 6108674949, 6294217643, 6479040961, 6663144912, 6846529503, 7029194741, 7211140634, 7392367190, 7572874415,
  7752662315, 7931730897, 8110080167, 8287710130, 8464620791, 8640812154, 8816284223, 8991037001, 9165070491, 9338384695,
  9510979613, 9682855245, 9854011590, 10024448646, 10194166410, 10363164877, 10531444042, 10699003897, 10865844434, 11031965643,
  11197367511, 11362050025, 11526013170, 11689256929, 11851781285, 12013586219, 12174671712, 12335037744, 12494684293, 12653611338,
  12811818858, 12969306830, 13126075231, 13282124040, 13437453233, 13592062789, 13745952685, 13899122899, 14051573410, 14203304197,
  14354315239, 14504606516, 14654178009, 14803029699, 14951161568, 15098573600, 15245265778, 15391238087, 15536490513, 15681023044,
  15824835667, 15967928372, 16110301149, 16251953990, 16392886888, 16533099837, 16672592833, 16811365873, 16949418955, 17086752079,
  17223365246, 17359258458, 17494431720, 17628885037, 17762618416, 17895631866, 18027925397, 18159499020, 18290352749, 18420486599,
  18549900585, 18678594726, 18806569040, 18933823548, 19060358272, 19186173235, 19311268462, 19435643978, 19559299811, 19682235988,
  19804452540, 19925949496, 20046726889, 20166784751, 20286123115, 20404742016, 20522641490, 20639821572, 20756282299, 20872023709,
  20987045840, 21101348730, 21214932419, 21327796946, 21439942350, 21551368671, 21662075950, 21772064226, 21881333539, 21989883928,
  22097715433, 22204828093, 22311221946, 22416897030, 22521853382, 22626091039, 22729610035, 22832410405, 22934492182, 23035855397,
  23136500080, 23236426259, 23335633961, 23434123211, 23531894031, 23628946441, 23725280459, 23820896100, 23915793376, 24009972296,
  24103432866, 24196175089, 24288198963, 24379504484, 24470091643, 24559960427, 24649110818, 24737542793, 24825256324, 24912251378,
  24998527917, 25084085895, 25168925262, 25253045960, 25336447924, 25419131082, 25501095354, 25582340651, 25662866877, 25742673925,
  25821761679, 25900130013, 25977778790, 26054707861, 26130917064, 26206406225, 26281175156, 26355223652, 26428551493, 26501158440,
  26573044274, 26644208792, 26714651810, 26784373159, 26853372687, 26921650257, 26989205753, 27056039070, 27122150117, 27187538818,
  27252205111, 27316148947, 27379370291, 27441869121, 27503645427, 27564699211, 27625030486, 27684639278, 27743525622, 27801689566,
  27859131166, 27915850488, 27971847608, 28027122612, 28081675593, 28135506653, 28188615902, 28241003457, 28292669443, 28343613992,
  28393837243, 28443339339, 28492120432, 28540180677, 28587520236, 28634139273, 28680037959, 28725216469, 28769674980, 28813413674,
  28856432740, 28898732381, 28940312799, 28981174200, 29021316789, 29060740772, 29099446355, 29137433745, 29174703146, 29211254768,
  29247088819, 29282205505, 29316605029, 29350287592, 29383253392, 29415502624, 29447035479, 29477852144, 29507952802, 29537337631,
  29566006805, 29593960492, 29621198854, 29647722047, 29673530222, 29698623524, 29723002092, 29746666057, 29769615542, 29791850660,
  29813371515, 29834178203, 29854270809, 29873649406, 29892314058, 29910264816, 29927501721, 29944024799, 29959834066, 29974929521,
  29989311153, 30002978937, 30015932829, 30028172772, 30039698692, 30050510496, 30060608077, 30069991306, 30078660039, 30086614109,
  30093853330, 30100377495, 30106186376, 30111279720, 30115657252, 30119318672, 30122263654, 30124491846, 30126002869, 30126796314,
  30126871743, 30126228689, 30124866651, 30122785096, 30119983454, 30116461119, 30112217446, 30107251750, 30101563305, 30095151340,
  30088015037, 30080153531, 30071565905, 30062251188, 30052208352, 30041436308, 30029933901, 30017699910, 30004733038, 29991031911,
  29976595070, 29961420963, 29945507939, 29928854238, 29911457977, 29893317140, 29874429557, 29854792884, 29834404567, 29813266728,
  29791381535, 29768751036, 29745377118, 29721261713, 29696406717, 29670814709, 29644486907, 29617425138, 29589631191, 29561106819,
  29531853735, 29501873618, 29471168107, 29439738805, 29407587232, 29374714915, 29341123345, 29306813975, 29271788219, 29236047454,
  29199592970, 29162426069, 29124548013, 29085960027, 29046663296, 29006658917, 28965947998, 28924531608, 28882410777, 28839586495,
  28796059713, 28751831341, 28706902250, 28661273216, 28614945029, 28567918438, 28520194150, 28471772831, 28422655105, 28372842229,
  28322335976, 28271136710, 28219244867, 28166660724, 28113384513, 28059416539, 28004756943, 27949405820, 27893363950, 27836631329,
  27779207905, 27721093578, 27662288200, 27602791573, 27542603449, 27481723662, 27420151861, 27357887642, 27294930550, 27231280212,
  27166936062, 27101897478, 27036163926, 26969734668, 26902609350, 26834787260, 26766267475, 26697049009, 26627130814, 26556511774,
  26485190870, 26413166851, 26340438398, 26267004120, 26192862554, 26118012334, 26042451843, 25966179387, 25889193189, 25811491655,
  25733072977, 25653934859, 25574075335, 25493492250, 25412183180, 25330145918, 25247377813, 25163876505, 25079639081, 24994662812,
  24908944771, 24822481891, 24735271008, 24647308794, 24558591752, 24469116266, 24378878565, 24287874721, 24196100651, 24103552057,
  24010224641, 23916113714, 23821214378, 23725521515, 23629029770, 23531733536, 23433626944, 23334703834, 23234957744, 23134381883,
  23032969193, 22930712117, 22827602682, 22723632460, 22618792522, 22513073387, 22406464967, 22298956494, 22190536469, 22081192476,
  21970911107, 21859677812, 21747476695, 21634290269, 21520099093, 21404881322, 21288612047, 21171261570, 21053435445, 20935141594,
  20816366638, 20697091592, 20577324399, 20457062177, 20336395622, 20215150433, 20093406897, 19971162001, 19848412693, 19725155877,
  19601388416, 19477107127, 19352308785, 19226984214, 19101136002, 18974760780, 18847855132, 18720415590, 18592438634, 18463914503,
  18334845769, 18205228750, 18075059722, 17944334875, 17813043888, 17681189320, 17548767207, 17415773493, 17282204071, 17148054764,
  17013321330, 16877999452, 16742077816, 16605558896, 16468438153, 16330710968, 16192372641, 16053418391, 15913931124, 15773979218,
  15633381335, 15492147087, 15350256195, 15207703158, 15064497764, 14920618925, 14776060848, 14630912649, 14485073136, 14338536128,
  14191295349, 14043344361, 13894676609, 13745285415, 13595181077, 13444339433, 13292753361, 13140415545, 12987336539, 12833490664,
  12678870130, 12523485645, 12367310271, 12210393200, 12052687574, 11894165138, 11734816886, 11574633540, 11413605604, 11251744188,
  11089018381, 10925417901, 10760932208, 10595550421, 10429283852, 10262098486, 10093982468, 9924923609, 9754943651, 9584013444,
  9412067605, 9239146682, 9065224203, 8890263053, 8714289091, 8537242157, 8359157675, 8179961250, 7999674082, 7818267380,
  7635720322, 7452016997, 7267133132, 7081043250, 6893728453, 6705165107, 6515328713, 6324195546, 6131733295, 5937937924,
  5742754102, 5546150000, 5348092059, 5148544546, 4947469267, 4744826441, 4540572513, 4334662058, 4127045737, 3917682104,
  3706499295, 3493435511, 3278423725, 3061390414, 2842254889, 2620928724, 2397313359, 2171303232, 1942767250, 1711564447,
  1477532721, 1240482486, 1000191221, 756387266, 508738842, 256825484, 0]

private def eVec130 : List Nat :=
[0, 7720486, 15420379, 23099492, 30757640, 38394640, 46010308, 53604463, 61176925, 68727515,
  76256054, 83762366, 91246275, 98707606, 106146187, 113561844, 120954407, 128323707, 135669573, 142991840,
  150290340, 157564908, 164815381, 172041595, 179243390, 186420605, 193573080, 200700658, 207803181, 214880495,
  221932444, 228958876, 235959638, 242934579, 249883550, 256806403, 263702990, 270573164, 277416782, 284233699,
  291023773, 297786862, 304522827, 311231528, 317912828, 324566589, 331192678, 337790959, 344361300, 350903568,
  357417634, 363903367, 370360640, 376789326, 383189298, 389560432, 395902605, 402215693, 408499577, 414754136,
  420979251, 427174805, 433340681, 439476765, 445582942, 451659099, 457705125, 463720910, 469706344, 475661319,
  481585730, 487479471, 493342436, 499174525, 504975634, 510745665, 516484516, 522192092, 527868294, 533513028,
  539126200, 544707717, 550257488, 555775421, 561261429, 566715424, 572137320, 577527030, 582884472, 588209563,
  593502221, 598762367, 603989922, 609184808, 614346950, 619476272, 624572701, 629636165, 634666593, 639663914,
  644628060, 649558965, 654456561, 659320785, 664151573, 668948863, 673712594, 678442705, 683139140, 687801840,
  692430750, 697025815, 701586981, 706114196, 710607410, 715066573, 719491635, 723882551, 728239273, 732561756,
  736849958, 741103836, 745323348, 749508454, 753659115, 757775294, 761856954, 765904061, 769916578, 773894474,
  777837717, 781746277, 785620122, 789459226, 793263560, 797033099, 800767818, 804467693, 808132700, 811762819,
  815358029, 818918310, 822443644, 825934014, 829389403, 832809797, 836195181, 839545543, 842860870, 846141152,
  849386379, 852596541, 855771632, 858911645, 862016573, 865086412, 868121159, 871120811, 874085365, 877014822,
  879909182, 882768446, 885592616, 888381695, 891135687, 893854599, 896538434, 899187202, 901800908, 904379563,
  906923176, 909431758, 911905320, 914343874, 916747434, 919116015, 921449630, 923748297, 926012032, 928240852,
  930434777, 932593825, 934718016, 936807373, 938861915, 940881667, 942866652, 944816893, 946732416, 948613247,
  950459413, 952270944, 954047869, 955790222, 957498036, 959171347, 960810191, 962414607, 963984634, 965520314,
  967021690, 968488805, 969921705, 971320436, 972685046, 974015586, 975312104, 976574654, 977803287, 978998059,
  980159024, 981286239, 982379762, 983439652, 984465967, 985458770, 986418122, 987344086, 988236726, 989096107,
  989922295, 990715357, 991475361, 992202376, 992896470, 993557716, 994186184, 994781946, 995345076, 995875647,
  996373734, 996839413, 997272759, 997673850, 998042764, 998379579, 998684373, 998957227, 999198222, 999407437,
  999584956, 999730860, 999845233, 999928158, 999979718, 1000000000, 999989088, 999947067, 999874025, 999770048,
  999635224, 999469639, 999273384, 999046545, 998789214, 998501478, 998183429, 997835157, 997456752, 997048306,
  996609911, 996141659, 995643642, 995115952, 994558684, 993971930, 993355783, 992710339, 992035691, 991331934,
  990599162, 989837472, 989046957, 988227715, 987379840, 986503429, 985598578, 984665383, 983703942, 982714351,
  981696707, 980651108, 979577650, 978476432, 977347551, 976191105, 975007191, 973795909, 972557357, 971291631,
  969998832, 968679057, 967332406, 965958976, 964558867, 963132177, 961679006, 960199452, 958693614, 957161591,
  955603483, 954019388, 952409405, 950773634, 949112174, 947425123, 945712581, 943974648, 942211421, 940423001,
  938609485, 936770974, 934907566, 933019360, 931106455, 929168950, 927206943, 925220534, 923209820, 921174989,
  919116227, 917033716, 914927641, 912798182, 910645520, 908469832, 906271296, 904050087, 901806381, 899540349,
  897252165, 894941997, 892610016, 890256389, 887881282, 885484861, 883067290, 880628731, 878169347, 875689296,
  873188739, 870667832, 868126733, 865565596, 862984576, 860383826, 857763497, 855123741, 852464706, 849786541,
  847089393, 844373408, 841638731, 838885506, 836113875, 833323980, 830515962, 827689959, 824846111, 821984554,
  819105425, 816208859, 813294990, 810363951, 807415875, 804450891, 801469131, 798470724, 795455796, 792424476,
  789376890, 786313163, 783233418, 780137780, 777026370, 773899309, 770756719, 767598718, 764425425, 761236958,
  758033434, 754814967, 751581674, 748333668, 745071062, 741793970, 738502501, 735196767, 731876878, 728542942,
  725195067, 721833361, 718457930, 715068880, 711666315, 708250339, 704821056, 701378568, 697922976, 694454381,
  690972884, 687478583, 683971577, 680451964, 676919841, 673375303, 669818447, 666249367, 662668158, 659074911,
  655469721, 651852679, 648223876, 644583403, 640931349, 637267804, 633592855, 629906592, 626209099, 622500465,
  618780774, 615050113, 611308564, 607556212, 603793141, 600019431, 596235166, 592440427, 588635293, 584819846,
  580994164, 577158326, 573312410, 569456494, 565590655, 561714968, 557829511, 553934357, 550029581, 546115259,
  542191462, 538258264, 534315737, 530363952, 526402983, 522432897, 518453767, 514465662, 510477557, 506489452,
  502501347, 498513242, 494525137, 490537032, 486548927, 482560822, 478572717, 474584612, 470596507, 466608402,
  462620296, 458632190, 454644084, 450655978, 446667872, 442679766, 438691660, 434703554, 430715448, 426727342,
  422739236, 418751130, 414763024, 410774918, 406786812, 402798706, 398810600, 394822494, 390834388, 386846282,
  382858176, 378870070, 374881964, 370893858, 366905752, 362917646, 358929540, 354941434, 350953328, 346965222,
  342977116, 338989010, 335000904, 331012798, 327024692, 323036586, 319048480, 315060374, 311072268, 307084162,
  303096056, 299107950, 295119844, 291131738, 287143632, 283155526, 279167420, 275179314, 271191208, 267203102,
  263214996, 259226890, 255238784, 251250678, 247262572, 243274466, 239286360, 235298254, 231310148, 227322042,
  223333936, 219345830, 215357724, 211369618, 207381512, 203393406, 199405300, 195417194, 191429088, 187440982,
  183452876, 179464770, 175476664, 171488558, 167500452, 163512346, 159524240, 155536134, 151548028, 147559922,
  143571816, 139583710, 135595604, 131607498, 127619392, 123631286, 119643180, 115655074, 111666968, 107678862,
  103690756, 99702650, 95714544, 91726438, 87738332, 83750226, 79762120, 75774014, 71785908, 67797802,
  63809696, 59821590, 55833484, 51845378, 47857272, 43869166, 39881060, 35892954, 31904848, 27916742,
  23928636, 19940530, 15952424, 11964318, 7976212, 3988106, 0]

private def u130 : List Nat :=
[0, 207846893, 414974215, 621381971, 827070164, 1032038797, 1236287874, 1439817398, 1642627374, 1844717807,
  2046088701, 2246740061, 2446671893, 2645884202, 2844376994, 3042150274, 3239204050, 3435538327, 3631153113, 3826048414,
  4020224238, 4213680591, 4406417481, 4598434916, 4789732903, 4980311451, 5170170567, 5359310259, 5547730535, 5735431404,
  5922412873, 6108674950, 6294217644, 6479040962, 6663144913, 6846529504, 7029194742, 7211140635, 7392367191, 7572874416,
  7752662316, 7931730898, 8110080168, 8287710131, 8464620792, 8640812155, 8816284224, 8991037003, 9165070493, 9338384697,
  9510979615, 9682855247, 9854011592, 10024448648, 10194166412, 10363164879, 10531444044, 10699003899, 10865844436, 11031965645,
  11197367513, 11362050027, 11526013172, 11689256931, 11851781287, 12013586221, 12174671714, 12335037746, 12494684295, 12653611340,
  12811818860, 12969306832, 13126075233, 13282124042, 13437453235, 13592062791, 13745952687, 13899122901, 14051573412, 14203304199,
  14354315241, 14504606518, 14654178011, 14803029701, 14951161570, 15098573602, 15245265780, 15391238089, 15536490515, 15681023046,
  15824835669, 15967928374, 16110301151, 16251953992, 16392886890, 16533099839, 16672592835, 16811365875, 16949418957, 17086752081,
  17223365248, 17359258460, 17494431722, 17628885039, 17762618418, 17895631869, 18027925400, 18159499023, 18290352752, 18420486602,
  18549900588, 18678594729, 18806569043, 18933823551, 19060358275, 19186173238, 19311268465, 19435643981, 19559299814, 19682235991,
  19804452543, 19925949499, 20046726892, 20166784754, 20286123118, 20404742019, 20522641493, 20639821575, 20756282302, 20872023712,
  20987045843, 21101348733, 21214932422, 21327796949, 21439942353, 21551368674, 21662075953, 21772064229, 21881333542, 21989883931,
  22097715436, 22204828096, 22311221949, 22416897033, 22521853385, 22626091042, 22729610038, 22832410408, 22934492185, 23035855400,
  23136500083, 23236426262, 23335633964, 23434123214, 23531894034, 23628946444, 23725280462, 23820896103, 23915793379, 24009972299,
  24103432869, 24196175092, 24288198966, 24379504487, 24470091646, 24559960430, 24649110821, 24737542796, 24825256327, 24912251381,
  24998527920, 25084085898, 25168925265, 25253045963, 25336447927, 25419131085, 25501095357, 25582340654, 25662866880, 25742673928,
  25821761682, 25900130016, 25977778793, 26054707864, 26130917067, 26206406228, 26281175159, 26355223655, 26428551496, 26501158443,
  26573044277, 26644208795, 26714651813, 26784373162, 26853372690, 26921650260, 26989205756, 27056039073, 27122150120, 27187538821,
  27252205114, 27316148950, 27379370294, 27441869124, 27503645430, 27564699214, 27625030489, 27684639281, 27743525625, 27801689569,
  27859131169, 27915850491, 27971847611, 28027122615, 28081675596, 28135506656, 28188615905, 28241003460, 28292669446, 28343613995,
  28393837246, 28443339342, 28492120435, 28540180680, 28587520239, 28634139276, 28680037962, 28725216472, 28769674983, 28813413677,
  28856432743, 28898732384, 28940312802, 28981174203, 29021316792, 29060740775, 29099446358, 29137433748, 29174703149, 29211254771,
  29247088822, 29282205508, 29316605032, 29350287595, 29383253395, 29415502627, 29447035482, 29477852147, 29507952805, 29537337634,
  29566006808, 29593960495, 29621198857, 29647722050, 29673530225, 29698623527, 29723002095, 29746666060, 29769615545, 29791850663,
  29813371518, 29834178206, 29854270812, 29873649409, 29892314061, 29910264819, 29927501724, 29944024802, 29959834069, 29974929524,
  29989311156, 30002978940, 30015932832, 30028172775, 30039698695, 30050510499, 30060608080, 30069991309, 30078660042, 30086614112,
  30093853333, 30100377498, 30106186379, 30111279723, 30115657255, 30119318675, 30122263657, 30124491849, 30126002872, 30126796317,
  30126871746, 30126228692, 30124866654, 30122785099, 30119983457, 30116461122, 30112217449, 30107251753, 30101563308, 30095151343,
  30088015040, 30080153534, 30071565908, 30062251191, 30052208355, 30041436311, 30029933904, 30017699913, 30004733041, 29991031914,
  29976595073, 29961420966, 29945507942, 29928854241, 29911457980, 29893317143, 29874429560, 29854792887, 29834404570, 29813266731,
  29791381538, 29768751039, 29745377121, 29721261716, 29696406720, 29670814712, 29644486910, 29617425141, 29589631194, 29561106822,
  29531853738, 29501873621, 29471168110, 29439738808, 29407587235, 29374714918, 29341123348, 29306813978, 29271788222, 29236047457,
  29199592973, 29162426072, 29124548016, 29085960030, 29046663299, 29006658920, 28965948001, 28924531611, 28882410780, 28839586498,
  28796059716, 28751831344, 28706902253, 28661273219, 28614945032, 28567918441, 28520194153, 28471772834, 28422655108, 28372842232,
  28322335979, 28271136713, 28219244870, 28166660727, 28113384516, 28059416542, 28004756946, 27949405823, 27893363953, 27836631332,
  27779207908, 27721093581, 27662288203, 27602791576, 27542603452, 27481723665, 27420151864, 27357887645, 27294930553, 27231280215,
  27166936065, 27101897481, 27036163929, 26969734671, 26902609353, 26834787263, 26766267478, 26697049012, 26627130817, 26556511777,
  26485190873, 26413166854, 26340438401, 26267004123, 26192862557, 26118012337, 26042451846, 25966179390, 25889193192, 25811491658,
  25733072980, 25653934862, 25574075338, 25493492253, 25412183183, 25330145921, 25247377816, 25163876507, 25079639083, 24994662814,
  24908944773, 24822481893, 24735271010, 24647308796, 24558591754, 24469116268, 24378878567, 24287874723, 24196100653, 24103552059,
  24010224643, 23916113716, 23821214380, 23725521517, 23629029772, 23531733538, 23433626946, 23334703836, 23234957746, 23134381885,
  23032969195, 22930712119, 22827602684, 22723632462, 22618792524, 22513073389, 22406464969, 22298956496, 22190536471, 22081192478,
  21970911109, 21859677814, 21747476697, 21634290271, 21520099095, 21404881324, 21288612049, 21171261572, 21053435447, 20935141596,
  20816366640, 20697091594, 20577324401, 20457062179, 20336395624, 20215150435, 20093406899, 19971162003, 19848412695, 19725155879,
  19601388418, 19477107129, 19352308787, 19226984216, 19101136004, 18974760782, 18847855134, 18720415592, 18592438636, 18463914505,
  18334845771, 18205228752, 18075059724, 17944334877, 17813043890, 17681189322, 17548767209, 17415773495, 17282204073, 17148054766,
  17013321332, 16877999454, 16742077818, 16605558898, 16468438155, 16330710970, 16192372643, 16053418393, 15913931126, 15773979220,
  15633381337, 15492147089, 15350256197, 15207703159, 15064497765, 14920618926, 14776060849, 14630912650, 14485073137, 14338536129,
  14191295350, 14043344362, 13894676610, 13745285416, 13595181078, 13444339434, 13292753362, 13140415546, 12987336540, 12833490665,
  12678870131, 12523485646, 12367310272, 12210393201, 12052687575, 11894165139, 11734816887, 11574633541, 11413605605, 11251744189,
  11089018382, 10925417902, 10760932209, 10595550422, 10429283853, 10262098487, 10093982469, 9924923610, 9754943652, 9584013445,
  9412067606, 9239146683, 9065224204, 8890263054, 8714289092, 8537242158, 8359157676, 8179961251, 7999674083, 7818267381,
  7635720323, 7452016998, 7267133133, 7081043251, 6893728454, 6705165108, 6515328714, 6324195547, 6131733296, 5937937925,
  5742754103, 5546150001, 5348092060, 5148544547, 4947469268, 4744826442, 4540572514, 4334662059, 4127045738, 3917682105,
  3706499296, 3493435512, 3278423726, 3061390415, 2842254890, 2620928725, 2397313360, 2171303233, 1942767251, 1711564448,
  1477532722, 1240482487, 1000191222, 756387267, 508738843, 256825485, 0]

private def c169_out : List Nat :=
[0, 191336368, 382028868, 572077169, 761480942, 950239858, 1138353592, 1325821818, 1512644214, 1698820458,
  1884350230, 2069233212, 2253469088, 2437057543, 2619998265, 2802290942, 2983935265, 3164930927, 3345277622, 3524975047,
  3704022900, 3882420881, 4060168692, 4237266038, 4413712624, 4589508158, 4764652351, 4939144914, 5112985561, 5286174008,
  5458709973, 5630593176, 5801823339, 5972400185, 6142323441, 6311592834, 6480208093, 6648168951, 6815475140, 6982126396,
  7148122455, 7313463057, 7478147942, 7642176853, 7805549533, 7968265729, 8130325187, 8291727657, 8452472890, 8612560637,
  8771990652, 8930762691, 9088876510, 9246331867, 9403128521, 9559266233, 9714744764, 9869563878, 10023723339, 10177222912,
  10330062363, 10482241459, 10633759969, 10784617661, 10934814304, 11084349669, 11233223527, 11381435649, 11528985808, 11675873775,
  11822099323, 11967662224, 12112562252, 12256799179, 12400372778, 12543282821, 12685529081, 12827111330, 12968029339, 13108282880,
  13247871722, 13386795634, 13525054385, 13662647742, 13799575471, 13935837337, 14071433103, 14206362530, 14340625378, 14474221405,
  14607150366, 14739412015, 14871006101, 15001932373, 15132190576, 15261780451, 15390701737, 15518954168, 15646537475, 15773451385,
  15899695620, 16025269898, 16150173930, 16274407424, 16397970080, 16520861593, 16643081650, 16764629932, 16885506112, 17005709854,
  17125240812, 17244098631, 17362282967, 17479793486, 17596629866, 17712791794, 17828278968, 17943091096, 18057227897, 18170689099,
  18283474438, 18395583660, 18507016519, 18617772779, 18727852212, 18837254599, 18945979728, 19054027395, 19161397405, 19268089570,
  19374103708, 19479439646, 19584097218, 19688076263, 19791376628, 19893998166, 19995940736, 20097204203, 20197788437, 20297693315,
  20396918718, 20495464533, 20593330651, 20690516969, 20787023388, 20882849813, 20977996154, 21072462324, 21166248240, 21259353822,
  21351778995, 21443523685, 21534587826, 21624971359, 21714674228, 21803696378, 21892037757, 21979698312, 22066677994, 22152976754,
  22238594543, 22323531316, 22407787029, 22491361637, 22574255095, 22656467358, 22737998379, 22818848112, 22899016509, 22978503521,
  23057309097, 23135433185, 23212875730, 23289636677, 23365715966, 23441113537, 23515829325, 23589863265, 23663215288, 23735885322,
  23807873290, 23879179111, 23949802699, 24019743964, 24089002811, 24157579139, 24225472841, 24292683804, 24359211909, 24425057030,
  24490219035, 24554697783, 24618493126, 24681604911, 24744032972, 24805777137, 24866837224, 24927213041, 24986904387, 25045911049,
  25104232804, 25161869418, 25218820645, 25275086226, 25330665890, 25385559352, 25439766314, 25493286462, 25546119468, 25598264988,
  25649722662, 25700492111, 25750572940, 25799964736, 25848667065, 25896679474, 25944001487, 25990632607, 26036572314, 26081820062,
  26126375280, 26170237370, 26213405705, 26255879629, 26297658455, 26338741461, 26379127891, 26418816952, 26457807809, 26496099587,
  26533691364, 26570582170, 26606770982, 26642256722, 26677038249, 26711114354, 26744483755, 26777145086, 26809096887, 26840337591,
  26870865502, 26900682533, 26929790940, 26958193126, 26985890921, 27012886135, 27039180529, 27064775870, 27089673903, 27113876350,
  27137384914, 27160201249, 27182327014, 27203763846, 27224513362, 27244577157, 27263956777, 27282653721, 27300669520, 27318005738,
  27334663808, 27350645114, 27365951130, 27380583280, 27394542995, 27407831825, 27420451100, 27432402100, 27443686112, 27454304458,
  27464258382, 27473549106, 27482177828, 27490145727, 27497453958, 27504103686, 27510096053, 27515432148, 27520113039, 27524139802,
  27527513491, 27530235201, 27532305942, 27533726603, 27534498118, 27534621396, 27534097878, 27532927966, 27531112534, 27528652432,
  27525548488, 27521801507, 27517412270, 27512381535, 27506710036, 27500398448, 27493447458, 27485857729, 27477629900, 27468764585,
  27459262374, 27449123795, 27438349389, 27426939671, 27414895132, 27402216237, 27388903387, 27374956996, 27360377452, 27345165117,
  27329320326, 27312843387, 27295734582, 27277994165, 27259622322, 27240619252, 27220985127, 27200720090, 27179824254, 27158297705,
  27136141018, 27113355169, 27089940057, 27065895636, 27041221741, 27015918176, 26989984804, 26963421363, 26936227559, 26908403627,
  26879949202, 26850863884, 26821147239, 26790798797, 26759818051, 26728204459, 26695957542, 26663076681, 26629561219, 26595410459,
  26560623771, 26525200377, 26489139456, 26452440256, 26415101871, 26377123690, 26338504828, 26299244240, 26259340831, 26218793460,
  26177600936, 26135762139, 26093275775, 26050140495, 26006354897, 25961917521, 25916826984, 25871081709, 25824680059, 25777620333,
  25729900970, 25681520245, 25632476056, 25582766554, 25532389744, 25481343422, 25429625551, 25377233750, 25324165861, 25270419299,
  25215991619, 25160880220, 25105082393, 25048595351, 24991416179, 24933541829, 24874969159, 24815694906, 24755715679, 24695027968,
  24633628093, 24571512370, 24508676809, 24445117257, 24380829384, 24315808675, 24250050416, 24183549684, 24116301327, 24048299954,
  23979539913, 23910015341, 23839719982, 23768647251, 23696790204, 23624141502, 23550693371, 23476437558, 23401365273, 23325467152,
  23248733107, 23171152273, 23092712884, 23013402118, 22933205902, 22852108627, 22770092791, 22687138467, 22603221633, 22518915258,
  22434279181, 22349340647, 22264005236, 22178271145, 22092132285, 22005591082, 21918645676, 21831294186, 21743534712, 21655360947,
  21566775342, 21477775937, 21388360749, 21298527777, 21208270476, 21117582215, 21026470038, 20934941071, 20842974702, 20750564073,
  20657725732, 20564452786, 20470747775, 20376632389, 20282070852, 20187056020, 20091590384, 19995681373, 19899316781, 19802494178,
  19705211095, 19607465055, 19509253539, 19410579100, 19311439190, 19211826055, 19111737039, 19011174730, 18910136439, 18808630087,
  18706642291, 18604154064, 18501173346, 18397697253, 18293816477, 18189356715, 18084398250, 17978938068, 17872973112, 17766500285,
  17659516445, 17552018407, 17444002941, 17335460870, 17226394777, 17116801291, 17006676991, 16896018407, 16784822015, 16673078050,
  16560789080, 16447951420, 16334561341, 16220615031, 16106102163, 15991025293, 15875380452, 15759163581, 15642370567, 15524997230,
  15407039323, 15288492525, 15169345516, 15049600765, 14929253729, 14808299784, 14686734225, 14564552266, 14441836807, 14318656221,
  14194829163, 14070365240, 13945244168, 13819460440, 13693023837, 13565913265, 13438122924, 13309741924, 13180669066, 13050898162,
  12920422929, 12789236922, 12657333578, 12524706211, 12391365112, 12257286109, 12122462073, 11986885679, 11850567473, 11713481765,
  11575620756, 11436995145, 11297577984, 11157418455, 11016469689, 10874703420, 10732110630, 10588682030, 10444408112, 10299299973,
  10153326688, 10006477963, 9858743244, 9710111635, 9560594433, 9410157608, 9258789288, 9106477268, 8953243272, 8799058131,
  8643856444, 8487678739, 8330498522, 8172278658, 8013044982, 7852737311, 7691391044, 7528931759, 7365380630, 7200708836,
  7034895524, 6867924752, 6699772212, 6530412391, 6359826353, 6187990423, 6014880058, 5840471488, 5664732352, 5487658561,
  5309194727, 5129308960, 4947967636, 4765134949, 4580772627, 4394840805, 4207295835, 4018092189, 3827180415, 3634518941,
  3440035764, 3243668926, 3045351220, 2845008920, 2642561100, 2437919059, 2230983911, 2021649704, 1809784867, 1595247837,
  1377875744, 1157477980, 933830591, 706659769, 475630153, 240314115, 0]

private def c170_out : List Nat :=
[0, 176653379, 352697687, 528132878, 702958906, 877175727, 1050783296, 1223781569, 1396170502, 1567950052,
  1739120177, 1909680833, 2079631978, 2248973570, 2417705567, 2585827927, 2753340607, 2920243566, 3086536761, 3252220149,
  3417293689, 3581757337, 3745611049, 3908854783, 4071488494, 4233512137, 4394925667, 4555729038, 4715922203, 4875505114,
  5034477723, 5192839981, 5350591837, 5507733239, 5664264134, 5820184468, 5975494186, 6130193229, 6284281540, 6437759057,
  6590625718, 6742881459, 6894526213, 7045559912, 7195982485, 7345793859, 7494993958, 7643582704, 7791560016, 7938925809,
  8085679997, 8231822489, 8377353191, 8522272005, 8666578830, 8810273561, 8953356089, 9095826299, 9237684073, 9378929288,
  9519561815, 9659581521, 9798988265, 9937781902, 10075962279, 10213529237, 10350482610, 10486822224, 10622547895, 10757659432,
  10892156653, 11026039386, 11159307472, 11291960762, 11423999119, 11555422414, 11686230527, 11816423346, 11946000768, 12074962699,
  12203309053, 12331039752, 12458154726, 12584653913, 12710537258, 12835804713, 12960456239, 13084491803, 13207911378, 13330714946,
  13452902494, 13574474016, 13695429512, 13815768989, 13935492459, 14054599942, 14173091464, 14290967055, 14408226751, 14524870594,
  14640898630, 14756310911, 14871107494, 14985288439, 15098853812, 15211803683, 15324138126, 15435857220, 15546961047, 15657449693,
  15767323248, 15876581806, 15985225465, 16093254325, 16200668490, 16307468066, 16413653165, 16519223900, 16624180386, 16728522740,
  16832251083, 16935365536, 17037866224, 17139753273, 17241026811, 17341686968, 17441733876, 17541167667, 17639988474, 17738196433,
  17835791680, 17932774352, 18029144587, 18124902522, 18220048296, 18314582048, 18408503917, 18501814042, 18594512561, 18686599613,
  18778075336, 18868939867, 18959193344, 19048835902, 19137867676, 19226288800, 19314099406, 19401299625, 19487889586, 19573869417,
  19659239247, 19743999208, 19828149429, 19911690038, 19994621158, 20076942910, 20158655412, 20239758777, 20320253116, 20400138539,
  20479415151, 20558083053, 20636142342, 20713593109, 20790435442, 20866669423, 20942295129, 21017312633, 21091722001, 21165523293,
  21238716566, 21311301868, 21383279242, 21454648725, 21525410347, 21595564134, 21665110104, 21734048268, 21802378630, 21870101185,
  21937215920, 22003722815, 22069621841, 22134912959, 22199596123, 22263671276, 22327138353, 22389997278, 22452247965, 22513890318,
  22574924231, 22635349587, 22695166256, 22754374098, 22812972960, 22870962676, 22928343068, 22985113945, 23041275102, 23096826319,
  23151767364, 23206097987, 23259817925, 23312926897, 23365424608, 23417310744, 23468584974, 23519246950, 23569296303, 23618732645,
  23667555569, 23715764647, 23763359430, 23810339445, 23856704196, 23902453163, 23947585799, 23992101533, 24035999764, 24079279863,
  24121941170, 24163982994, 24205404611, 24246205261, 24286384147, 24325940433, 24364873242, 24403181652, 24440864695, 24477921352,
  24514350551, 24550151161, 24585321988, 24619861770, 24653769169, 24687042761, 24719681029, 24751682347, 24783044957, 24813770335,
  24843859937, 24873315565, 24902139168, 24930332130, 24957895815, 24984831543, 25011140642, 25036824420, 25061884167, 25086321154,
  25110136607, 25133331759, 25155907825, 25177866001, 25199207465, 25219933347, 25240044734, 25259542747, 25278428542, 25296703148,
  25314367546, 25331422811, 25347869968, 25363710053, 25378944224, 25393573420, 25407598533, 25421020465, 25433840156, 25446058469,
  25457676247, 25468694313, 25479113473, 25488934511, 25498158222, 25506785382, 25514816717, 25522252932, 25529094744, 25535342849,
  25540997987, 25546060813, 25550531868, 25554411736, 25557700980, 25560400695, 25562510942, 25564032255, 25564965147, 25565310111,
  25565067617, 25564238115, 25562822033, 25560819778, 25558231700, 25555058163, 25551299508, 25546956055, 25542028101, 25536515921,
  25530419730, 25523739758, 25516476211, 25508629273, 25500199103, 25491185799, 25481589474, 25471410216, 25460648090, 25449303135,
  25437375366, 25424864772, 25411771318, 25398094902, 25383835436, 25368992808, 25353566878, 25337557479, 25320964418, 25303787990,
  25286028890, 25267686743, 25248761232, 25229251924, 25209158354, 25188480119, 25167216694, 25145367522, 25122932574, 25099911227,
  25076302823, 25052106673, 25027322053, 25001948205, 24975984336, 24949429719, 24922283487, 24894544739, 24866212534, 24837285999,
  24807764116, 24777645826, 24746930140, 24715615916, 24683702307, 24651188197, 24618072309, 24584353322, 24550029866, 24515100525,
  24479563956, 24443418641, 24406663012, 24369295447, 24331314269, 24292717879, 24253504487, 24213672242, 24173219233, 24132143689,
  24090443676, 24048116889, 24005161273, 23961574629, 23917354554, 23872498811, 23827004821, 23780870229, 23734092256, 23686668265,
  23638595463, 23589870952, 23540491757, 23490454777, 23439756780, 23388394442, 23336364318, 23283662839, 23230286318, 23176230899,
  23121492725, 23066067635, 23009951306, 22953139241, 22895626760, 22837408986, 22778480835, 22718836997, 22658471924, 22597379812,
  22535554644, 22472990017, 22409679201, 22345615109, 22280790262, 22215196751, 22148826189, 22081669659, 22013717672, 21944960021,
  21875385726, 21804982914, 21733738661, 21661638801, 21588667641, 21514807608, 21440038716, 21364336911, 21288247305, 21211768158,
  21134959309, 21057848004, 20980339821, 20902432958, 20824121326, 20745407351, 20666289173, 20586764911, 20506832666, 20426486129,
  20345727752, 20264555575, 20182967615, 20100961871, 20018531798, 19935670765, 19852385816, 19768684077, 19684544936, 19599961535,
  19514950422, 19429504705, 19343626922, 19257338764, 19170604455, 19083416851, 18995778444, 18907696661, 18819159297, 18730163922,
  18640708068, 18550789257, 18460404969, 18369557758, 18278245076, 18186459169, 18094197381, 18001462300, 17908251237, 17814572113,
  17720411545, 17625750547, 17530597057, 17434948192, 17338894644, 17242262110, 17145130874, 17047497920, 16949360192, 16850714593,
  16751557981, 16651887171, 16551698934, 16450984091, 16349745226, 16247978968, 16145681897, 16042850541, 15939481377, 15835564640,
  15731102898, 15626092466, 15520529615, 15414410533, 15307724893, 15200475251, 15092657639, 14984267996, 14875302210, 14765756101,
  14655625422, 14544905852, 14433586071, 14321668549, 14209148741, 14096022025, 13982283695, 13867928964, 13753040733, 13637687375,
  13521687545, 13405050851, 13287757007, 13169800507, 13051191132, 12931907788, 12811944675, 12691390903, 12570145273, 12448201597,
  12325553592, 12202194813, 12078118697, 11953318558, 11827804687, 11701552912, 11574556104, 11446806938, 11318315960, 11189057481,
  11059023701, 10928225318, 10796635385, 10664303085, 10531181547, 10397242506, 10262476944, 10126875572, 9990428882, 9853147971,
  9715001914, 9575980417, 9436072926, 9295268545, 9153578571, 9010968974, 8867427882, 8722943090, 8577536322, 8431178409,
  8283803950, 8135453473, 7986100485, 7835707849, 7684301402, 7531820959, 7378301920, 7223669863, 7067945962, 6911101397,
  6753115313, 6593971769, 6433646457, 6272113864, 6109355054, 5945346352, 5780063215, 5613481873, 5445569965, 5276323402,
  5105686796, 4933628257, 4760114161, 4585108702, 4408573608, 4230469014, 4050751272, 3869374854, 3686290308, 3501456062,
  3314800113, 3126260503, 2935770026, 2743254954, 2548634363, 2351819551, 2152711631, 1951204652, 1747167043, 1540457241,
  1330912376, 1118341840, 902521679, 683178085, 459975697, 232486887, 0]

private def c171_out : List Nat :=
[0, 173514249, 346430671, 518749266, 690470035, 861592978, 1032118097, 1202045391, 1371374861, 1540106507,
  1708240329, 1875776327, 2042714499, 2209054844, 2374797360, 2539942045, 2704488896, 2868437909, 3031789080, 3194542404,
  3356697875, 3518255486, 3679215229, 3839577095, 3999341074, 4158507156, 4317075328, 4475045576, 4632417885, 4789192239,
  4945368619, 5100947006, 5255927379, 5410309714, 5564093986, 5717280168, 5869868230, 6021858142, 6173249869, 6324043375,
  6474238622, 6623835568, 6772834170, 6921234380, 7069036149, 7216239423, 7362844146, 7508850258, 7654257696, 7799066392,
  7943276276, 8086887272, 8229899300, 8372312277, 8514126114, 8655340717, 8795955987, 8935971820, 9075388106, 9214204729,
  9352421567, 9490038490, 9627055362, 9763472039, 9899288369, 10034504191, 10169119336, 10303133643, 10436546960, 10569359145,
  10701570067, 10833179605, 10964187649, 11094594095, 11224398848, 11353601820, 11482202932, 11610202112, 11737599296, 11864394426,
  11990587453, 12116178333, 12241167030, 12365553515, 12489337764, 12612519761, 12735099495, 12857076962, 12978452164, 13099225107,
  13219395804, 13338964274, 13457930541, 13576294635, 13694056591, 13811216449, 13927774254, 14043730055, 14159083907, 14273835867,
  14387985998, 14501534367, 14614481044, 14726826103, 14838569622, 14949711683, 15060252371, 15170191773, 15279529982, 15388267092,
  15496403202, 15603938412, 15710872824, 15817206544, 15922939683, 16028072350, 16132604658, 16236536722, 16339868658, 16442600584,
  16544732620, 16646264887, 16747197508, 16847530606, 16947264307, 17046398737, 17144934022, 17242870290, 17340207670, 17436946289,
  17533086277, 17628627762, 17723570874, 17817915741, 17911662492, 18004811255, 18097362158, 18189315329, 18280670893, 18371428977,
  18461589704, 18551153198, 18640119581, 18728488973, 18816261493, 18903437258, 18990016384, 19075998983, 19161385169, 19246175060,
  19330368770, 19413966410, 19496968088, 19579373908, 19661183972, 19742398377, 19823017216, 19903040582, 19982468563, 20061301243,
  20139538700, 20217181008, 20294228237, 20370680450, 20446537706, 20521800058, 20596467554, 20670540236, 20744018139, 20816901294,
  20889189724, 20960883446, 21031982470, 21102486801, 21172396438, 21241711372, 21310431585, 21378557053, 21446087742, 21513023611,
  21579364610, 21645110680, 21710261753, 21774817751, 21838778588, 21902144166, 21964914379, 22027089108, 22088668226, 22149651595,
  22210039063, 22269830468, 22329025636, 22387624379, 22445626498, 22503031779, 22559839996, 22616050908, 22671664259, 22726679779,
  22781097183, 22834916169, 22888136419, 22940757599, 22992779355, 23044201318, 23095023097, 23145244284, 23194864450, 23243883146,
  23292299901, 23340114222, 23387325593, 23433933472, 23479937292, 23525336461, 23570130358, 23614318335, 23657899711, 23700873777,
  23743239788, 23784996966, 23826144495, 23866681521, 23906607148, 23945920437, 23984620403, 24022706009, 24060176167, 24097029731,
  24133265492, 24168882172, 24203878419, 24238252798, 24272003779, 24305129724, 24337628866, 24369502613, 24400752354, 24431379460,
  24461385644, 24490772769, 24519542134, 24547695020, 24575232665, 24602156315, 24628467196, 24654166517, 24679255468, 24703735196,
  24727606855, 24750871581, 24773530493, 24795584689, 24817035225, 24837883111, 24858129391, 24877775147, 24896821333, 24915268856,
  24933118717, 24950371869, 24967029275, 24983092019, 24998560969, 25013436947, 25027720785, 25041413352, 25054515442, 25067027830,
  25078951271, 25090286502, 25101034241, 25111195216, 25120770136, 25129759662, 25138164434, 25145985103, 25153222302, 25159876706,
  25165948908, 25171439385, 25176348660, 25180677234, 25184426137, 25187595373, 25190185415, 25192196717, 25193629711, 25194484808,
  25194762400, 25194462858, 25193586530, 25192133710, 25190104704, 25187499798, 25184319256, 25180563319, 25176232208, 25171326083,
  25165845121, 25159789474, 25153159272, 25145954622, 25138175571, 25129822179, 25120894484, 25111392499, 25101316213, 25090665591,
  25079440573, 25067641074, 25055266944, 25042318048, 25028794225, 25014695287, 25000021022, 24984771189, 24968946034, 24952546201,
  24935571271, 24918020882, 24899894557, 24881191789, 24861912130, 24842055013, 24821619840, 24800606537, 24779014438, 24756842847,
  24734091033, 24710758233, 24686843650, 24662346451, 24637265870, 24611601004, 24585350912, 24558514617, 24531091209, 24503079633,
  24474478795, 24445287669, 24415505078, 24385130140, 24354161704, 24322598459, 24290439051, 24257682078, 24224326091, 24190369714,
  24155811400, 24120649549, 24084882509, 24048508574, 24011526115, 23973933312, 23935728287, 23896909102, 23857473956, 23817420890,
  23776747572, 23735451922, 23693531716, 23650984527, 23607808093, 23563999813, 23519557309, 23474477780, 23428758567, 23382396857,
  23335389731, 23287734196, 23239427132, 23190465289, 23140845325, 23090563780, 23039617070, 22988001493, 22935713179, 22882748258,
  22829102557, 22774771742, 22719751307, 22664036564, 22607622628, 22550504410, 22492676594, 22434133631, 22374869713, 22314878824,
  22254154563, 22192690202, 22130478661, 22067512470, 22003783729, 21939284066, 21874004579, 21807935799, 21741067542, 21673388857,
  21604887904, 21535551798, 21465366419, 21394316128, 21322383418, 21249548381, 21175787067, 21101639683, 21027104498, 20952179772,
  20876925344, 20801368460, 20725414699, 20649062258, 20572305048, 20495145494, 20417581737, 20339611897, 20261234073, 20182441958,
  20103238003, 20023620247, 19943586709, 19863135387, 19782259735, 19700953124, 19619222596, 19537075278, 19454490559, 19371461580,
  19288004888, 19204113592, 19119790231, 19035056494, 18949876606, 18864243423, 18778159437, 18691632075, 18604649132, 18517208178,
  18429306745, 18340942355, 18252112488, 18162819699, 18073061438, 17982829952, 17892122585, 17800941925, 17709285284, 17617160581,
  17524554435, 17431447858, 17337848790, 17243754346, 17149255220, 17054177108, 16958600293, 16862521760, 16765938454, 16668847276,
  16571245085, 16473128696, 16374494880, 16275334458, 16175650015, 16075438179, 15974695529, 15873418595, 15771603853, 15669241537,
  15566334217, 15462878207, 15358869778, 15254305117, 15149173899, 15043478679, 14937215488, 14830380267, 14722968903, 14614977216,
  14506400958, 14397235809, 14287470450, 14177107349, 14066141963, 13954569668, 13842385759, 13729585449, 13616251639, 13502452702,
  13388007294, 13272925021, 13157185598, 13040783520, 12923728567, 12805999645, 12687590953, 12568591603, 12448900394, 12328511139,
  12207417555, 12085613197, 11963091502, 11839845785, 11715886335, 11591188982, 11465746596, 11339551852, 11212615295, 11084911237,
  10956431878, 10827187917, 10697152406, 10566374527, 10434807411, 10302422791, 10169211651, 10035164701, 9900272432, 9764545942,
  9627954307, 9490487232, 9352134162, 9212884203, 9072748651, 8931693476, 8789706806, 8646776435, 8502924088, 8358120597,
  8212300559, 8065504503, 7917705936, 7768867721, 7619015695, 7468089674, 7316125057, 7163047422, 7008877943, 6853587799,
  6697156137, 6539567015, 6380796125, 6220817953, 6059613565, 5897159285, 5733430570, 5568403649, 5402046163, 5234354021,
  5065271837, 4894767720, 4722808046, 4549357009, 4374376337, 4197826164, 4019662843, 3839840846, 3658310722, 3475030898,
  3289929370, 3102944182, 2914008126, 2723047476, 2529981306, 2334720915, 2137167417, 1937214860, 1734731672, 1529576291,
  1321585848, 1110569733, 896303994, 678514821, 456866854, 230932465, 0]

private def c172_m0 : List Nat :=
[0, 171623406, 342655664, 513096798, 682946833, 852205791, 1020873696, 1188950570, 1356436435, 1523331312,
  1689635222, 1855348185, 2020470220, 2185001346, 2348941580, 2512290939, 2675049439, 2837217094, 2998793918, 3159779924,
  3320175122, 3479979523, 3639193135, 3797815966, 3955848021, 4113289304, 4270139817, 4426399562, 4582068537, 4737146739,
  4891634163, 5045530802, 5198836646, 5351551684, 5503675902, 5655209284, 5806151811, 5956503461, 6106264210, 6255434031,
  6404012893, 6552000762, 6699397602, 6846203372, 6992418029, 7138041525, 7283073808, 7427514823, 7571364510, 7714622805,
  7857289639, 7999364938, 8140848623, 8281740610, 8422040810, 8561749127, 8700865459, 8839389699, 8977321731, 9114661434,
  9251408677, 9387563323, 9523125226, 9658094229, 9792470185, 9926252956, 10059442411, 10192038430, 10324040901, 10455449724,
  10586264807, 10716486065, 10846113421, 10975146806, 11103586157, 11231431418, 11358682540, 11485339482, 11611402208, 11736870690,
  11861744905, 11986024837, 12109710476, 12232801817, 12355298861, 12477201616, 12598510094, 12719224312, 12839344293, 12958870065,
  13077801661, 13196139119, 13313882484, 13431031802, 13547587126, 13663548513, 13778916022, 13893689719, 14007869671, 14121455950,
  14234448631, 14346847793, 14458653519, 14569865893, 14680485004, 14790510944, 14899943806, 15008783688, 15117030690, 15224684914,
  15331746464, 15438215447, 15544091974, 15649376155, 15754068103, 15858167932, 15961675758, 16064591698, 16166915871, 16268648397,
  16369789397, 16470338993, 16570297307, 16669664463, 16768440585, 16866625798, 16964220226, 17061223994, 17157637228, 17253460052,
  17348692591, 17443334970, 17537387313, 17630849742, 17723722381, 17816005351, 17907698773, 17998802767, 18089317451, 18179242943,
  18268579358, 18357326810, 18445485410, 18533055269, 18620036495, 18706429194, 18792233473, 18877449441, 18962077204, 19046116865,
  19129568524, 19212432278, 19294708219, 19376396436, 19457497014, 19538010036, 19617935581, 19697273724, 19776024535, 19854188078,
  19931764413, 20008753594, 20085155670, 20160970685, 20236198676, 20310839675, 20384893709, 20458360797, 20531240952, 20603534182,
  20675240486, 20746359859, 20816892289, 20886837757, 20956196234, 21024967685, 21093152067, 21160749327, 21227759405, 21294182231,
  21360017726, 21425265801, 21489926359, 21553999293, 21617484484, 21680381804, 21742691114, 21804412265, 21865545095, 21926089432,
  21986045089, 22045411869, 22104189562, 22162377943, 22219976775, 22276985807, 22333404773, 22389233392, 22444471368, 22499118389,
  22553174127, 22606638237, 22659510357, 22711790106, 22763477084, 22814570873, 22865071035, 22914977110, 22964288619, 23013005060,
  23061125906, 23108650608, 23155578590, 23201909251, 23247641963, 23292776068, 23337310878, 23381245676, 23424579711, 23467312197,
  23509442312, 23550969195, 23591891945, 23632209616, 23671921218, 23711025711, 23749522001, 23787408939, 23824685312, 23861349841,
  23897401172, 23932837869, 23967658401, 24001861133, 24035444300, 24068409269, 24100757390, 24132489994, 24163608395, 24194114248,
  24224009355, 24253294960, 24281972288, 24310042522, 24337506853, 24364366454, 24390622480, 24416276067, 24441328310, 24465780310,
  24489633151, 24512887900, 24535545605, 24557607270, 24579073854, 24599946353, 24620225798, 24639913093, 24659009099, 24677514766,
  24695431000, 24712758716, 24729498949, 24745652521, 24761220208, 24776202795, 24790601106, 24804415889, 24817647874, 24830297772,
  24842366275, 24853854058, 24864761805, 24875090183, 24884839809, 24894011280, 24902605207, 24910622180, 24918062832, 24924927714,
  24931217265, 24936931966, 24942072279, 24946639191, 24950632670, 24954053150, 24956901045, 24959176750, 24960880638, 24962013063,
  24962574358, 24962564836, 24961984753, 24960834380, 24959113966, 24956823739, 24953963906, 24950534652, 24946536104, 24941968403,
  24936831668, 24931125996, 24924851460, 24918008074, 24910595866, 24902614841, 24894064980, 24884946241, 24875258557, 24865001838,
  24854175968, 24842780766, 24830816067, 24818281681, 24805177391, 24791502955, 24777258104, 24762443052, 24747058411, 24731103733,
  24714578630, 24697482597, 24679815102, 24661575671, 24642763710, 24623378597, 24603420229, 24582887917, 24561780939, 24540098542,
  24517839939, 24495004309, 24471590797, 24447598614, 24423026833, 24397874493, 24372140596, 24345824209, 24318924257, 24291439625,
  24263369267, 24234711986, 24205466879, 24175632775, 24145208345, 24114192216, 24082582968, 24050379136, 24017579326, 23984181973,
  23950185461, 23915588123, 23880388238, 23844584160, 23808174055, 23771156030, 23733528134, 23695288552, 23656435310, 23616966066,
  23576878727, 23536171058, 23494840621, 23452885143, 23410302013, 23367088842, 23323242823, 23278761286, 23233641411, 23187880273,
  23141474870, 23094422077, 23046718639, 22998361210, 22949346325, 22899670397, 22849329722, 22798320429, 22746638645, 22694280199,
  22641240757, 22587515817, 22533100693, 22477990504, 22422180167, 22365664373, 22308437581, 22250493993, 22191827604, 22132432025,
  22072300544, 22011426097, 21949801233, 21887418073, 21824268269, 21760342947, 21695632667, 21630127279, 21563815871, 21496686646,
  21428726767, 21359922170, 21290257282, 21219714670, 21148274515, 21075912977, 21003167074, 20930035102, 20856515329, 20782606015,
  20708366999, 20633825527, 20558887177, 20483550147, 20407808349, 20331664207, 20255115862, 20178161433, 20100799021, 20023022318,
  19944833774, 19866231430, 19787213303, 19707777392, 19627917152, 19547625953, 19466910837, 19385778931, 19304209624, 19222196057,
  19139754777, 19056878893, 18973570944, 18889852619, 18805688143, 18721070372, 18636001798, 18550489848, 18464522317, 18378096775,
  18291210754, 18203861776, 18116047321, 18027769944, 17939027095, 17849811021, 17760119066, 17669953818, 17579312588, 17488203297,
  17396612562, 17304521397, 17211937740, 17118858708, 17025374993, 16931312292, 16836750889, 16741687768, 16646119874, 16550044108,
  16453457329, 16356356352, 16258737948, 16160592938, 16061923907, 15962727483, 15863000245, 15762738722, 15661939392, 15560592488,
  15458700579, 15356259981, 15253266963, 15149717714, 15045601907, 14940922098, 14835674319, 14729854509, 14623458556, 14516482281,
  14408921435, 14300771698, 14192021751, 14082674062, 13972724088, 13862167205, 13750998708, 13639213810, 13526895412, 13414111887,
  13300681890, 13186615029, 13071891018, 12956504351, 12840464809, 12723751298, 12606358018, 12488374079, 12369698282, 12250324439,
  12130246267, 12009457321, 11887951038, 11765720732, 11642776694, 11519094753, 11394667778, 11269488445, 11143567300, 11016878654,
  10889414707, 10761186158, 10632166058, 10502403591, 10371851887, 10240482679, 10108286950, 9975255411, 9841378554, 9706667476,
  9571091253, 9434639590, 9297301932, 9159067384, 9019947243, 8879907480, 8738936222, 8597021263, 8454184328, 8310396248,
  8165591622, 8019810978, 7873027823, 7725205020, 7576368406, 7426457797, 7275508591, 7123446368, 6970292301, 6816017569,
  6660601318, 6504027607, 6346272128, 6187309368, 6027120391, 5865681522, 5702968219, 5538956710, 5373614635, 5206937905,
  5038871132, 4869382427, 4698438164, 4526002539, 4352037278, 4176502517, 3999354608, 3820548023, 3640033311, 3457768899,
  3273682783, 3087713007, 2899792363, 2709847125, 2517796367, 2323551388, 2127013301, 1928076155, 1726608379, 1522468410,
  1315493378, 1105492675, 892242347, 675468586, 454836031, 229917054, 0]

private def c172_out : List Nat :=
[0, 171619682, 342648230, 513085668, 682932020, 852187309, 1020851558, 1188924790, 1356407026, 1523298288,
  1689598597, 1855307973, 2020426435, 2184954002, 2348890691, 2512236520, 2674991504, 2837155657, 2998728994, 3159711527,
  3320103267, 3479904224, 3639114407, 3797733823, 3955762478, 4113200376, 4270047519, 4426303908, 4581969542, 4737044418,
  4891528532, 5045421876, 5198724440, 5351436214, 5503557183, 5655087331, 5806026640, 5956375087, 6106132649, 6255299298,
  6403875003, 6551859732, 6699253447, 6846056108, 6992267672, 7137888090, 7282917312, 7427355281, 7571201938, 7714457219,
  7857121055, 7999193372, 8140674092, 8281563130, 8421860397, 8561565797, 8700679229, 8839200585, 8977129750, 9114466602,
  9251211011, 9387362839, 9522921940, 9657888158, 9792261346, 9926041365, 10059228086, 10191821387, 10323821156, 10455227294,
  10586039709, 10716258316, 10845883038, 10974913805, 11103350555, 11231193232, 11358441788, 11485096181, 11611156375, 11736622342,
  11861494059, 11985771510, 12109454685, 12232543579, 12355038193, 12476938535, 12598244617, 12718956456, 12839074076, 12958597504,
  13077526773, 13195861922, 13313602994, 13430750037, 13547303103, 13663262249, 13778627535, 13893399025, 14007576788, 14121160895,
  14234151422, 14346548447, 14458352053, 14569562325, 14680179351, 14790203223, 14899634035, 15008471884, 15116716871, 15224369097,
  15331428666, 15437895685, 15543770265, 15649052517, 15753742553, 15857840488, 15961346437, 16064260517, 16166582848, 16268313549,
  16369452741, 16470000546, 16569957087, 16669322487, 16768096870, 16866280361, 16963873085, 17060875167, 17157286731, 17253107903,
  17348338807, 17442979568, 17537030310, 17630491156, 17723362228, 17815643649, 17907335539, 17998438018, 18088951204, 18178875215,
  18268210166, 18356956171, 18445113342, 18532681789, 18619661620, 18706052941, 18791855858, 18877070481, 18961696916, 19045735266,
  19129185632, 19212048109, 19294322790, 19376009764, 19457109115, 19537620927, 19617545280, 19696882247, 19775631898, 19853794298,
  19931369507, 20008357578, 20084758561, 20160572500, 20235799432, 20310439389, 20384492397, 20457958475, 20530837637, 20603129890,
  20674835234, 20745953663, 20816485166, 20886429723, 20955787306, 21024557879, 21092741399, 21160337813, 21227347061, 21293769073,
  21359603771, 21424851066, 21489510860, 21553583045, 21617067504, 21679964108, 21742272718, 21803993185, 21865125347, 21925669031,
  21985624052, 22044990212, 22103767300, 22161955092, 22219553351, 22276561825, 22332980249, 22388808342, 22444045808, 22498692335,
  22552747594, 22606211241, 22659082913, 22711362229, 22763048790, 22814142178, 22864641954, 22914547659, 22963858813, 23012574914,
  23060695435, 23108219827, 23155147515, 23201477897, 23247210345, 23292344201, 23336878778, 23380813358, 23424147189, 23466879486,
  23509009427, 23550536151, 23591458757, 23631776299, 23671487787, 23710592180, 23749088386, 23786975254, 23824251572, 23860916060,
  23896967365, 23932404050, 23967224585, 24001427334, 24035010533, 24067975548, 24100323729, 24132056408, 24163174898, 24193680854,
  24223576078, 24252861813, 24281539286, 24309609679, 24337074182, 24363933969, 24390190194, 24415843994, 24440896463, 24465348702,
  24489201796, 24512456810, 24535114793, 24557176749, 24578643637, 24599516453, 24619796227, 24639483864, 24658580224, 24677086258,
  24695002872, 24712330980, 24729071617, 24745225606, 24760793721, 24775776748, 24790175511, 24803990758, 24817223219, 24829873605,
  24841942608, 24853430903, 24864339174, 24874668087, 24884418259, 24893590288, 24902184784, 24910202337, 24917643580, 24924509065,
  24930799229, 24936514555, 24941655504, 24946223063, 24950217199, 24953638347, 24956486921, 24958763315, 24960467903, 24961601039,
  24962163055, 24962154264, 24961574922, 24960425301, 24958705649, 24956416194, 24953557143, 24950128681, 24946130935, 24941564046,
  24936428133, 24930723292, 24924449597, 24917607062, 24910195715, 24902215560, 24893666579, 24884548729, 24874861944, 24864606133,
  24853781180, 24842386905, 24830423142, 24817889701, 24804786365, 24791112892, 24776869013, 24762054942, 24746671290, 24730717610,
  24714193514, 24697098497, 24679432026, 24661193628, 24642382709, 24622998646, 24603041337, 24582510092, 24561404190, 24539722877,
  24517465365, 24494630835, 24471218431, 24447227364, 24422656708, 24397505501, 24371772744, 24345457506, 24318558710, 24291075242,
  24263006056, 24234349955, 24205106035, 24175273126, 24144849898, 24113834979, 24082226949, 24050024342, 24017225764, 23983829651,
  23949834387, 23915238304, 23880039681, 23844236872, 23807828043, 23770811302, 23733184697, 23694946413, 23656094476, 23616626544,
  23576540524, 23535834181, 23494505077, 23452550938, 23409969154, 23366757336, 23322912676, 23278432505, 23233314003, 23187554244,
  23141150227, 23094098826, 23046396787, 22998040763, 22949027290, 22899352780, 22849013529, 22798005666, 22746325319, 22693968316,
  22640930324, 22587206839, 22532793176, 22477684455, 22421875591, 22365361277, 22308135970, 22250193873, 22191528981, 22132134905,
  22072004933, 22011132001, 21949508658, 21887127025, 21823978753, 21760054968, 21695346231, 21629842392, 21563532538, 21496404872,
  21428446558, 21359643532, 21289980220, 21219439189, 21148000621, 21075640676, 21002896366, 20929765986, 20856247805, 20782340083,
  20708102659, 20633562779, 20558626022, 20483290585, 20407550379, 20331407829, 20254861076, 20177908240, 20100547420, 20022772309,
  19944585358, 19865984606, 19786968072, 19707533754, 19627675106, 19547385499, 19466671975, 19385541661, 19303973946, 19221961971,
  19139522283, 19056647991, 18973341634, 18889624902, 18805462018, 18720845839, 18635778857, 18550268499, 18464302560, 18377878611,
  18290994182, 18203646796, 18115833933, 18027558148, 17938816892, 17849602411, 17759912049, 17669748393, 17579108756, 17488001057,
  17396411915, 17304322342, 17211740278, 17118662838, 17025180716, 16931119608, 16836559797, 16741498269, 16645931967, 16549857793,
  16453272606, 16356173222, 16258556410, 16160412993, 16061745554, 15962550722, 15862825076, 15762565146, 15661767408, 15560422097,
  15458531781, 15356092775, 15253101350, 15149553693, 15045439479, 14940761263, 14835515076, 14729696859, 14623302499, 14516327816,
  14408768562, 14300620417, 14191872062, 14082525965, 13972577583, 13862022292, 13750855387, 13639072081, 13526755276, 13413973343,
  13300544939, 13186479670, 13071757252, 12956372178, 12840334229, 12723622311, 12606230624, 12488248278, 12369574073, 12250201823,
  12130125243, 12009337889, 11887833198, 11765604485, 11642662039, 11518981690, 11394556308, 11269378568, 11143459015, 11016771961,
  10889309606, 10761082649, 10632064142, 10502303267, 10371753155, 10240385539, 10108191403, 9975161457, 9841286192, 9706576706,
  9571002075, 9434552004, 9297215938, 9158982983, 9019864435, 8879826264, 8738856598, 8596943232, 8454107889, 8310321402,
  8165518369, 8019739318, 7872957755, 7725136544, 7576301522, 7426392505, 7275444892, 7123384261, 6970231786, 6815958646,
  6660543988, 6503971870, 6346217984, 6187256816, 6027069432, 5865632156, 5702920445, 5538910528, 5373570046, 5206894909,
  5038829729, 4869342616, 4698399946, 4525965913, 4352002245, 4176469077, 3999322761, 3820517768, 3640004648, 3457741828,
  3273657304, 3087689120, 2899770068, 2709826422, 2517777256, 2323533869, 2126997375, 1928061822, 1726595638, 1522457262,
  1315483823, 1105484713, 892235978, 675463809, 454832846, 229915461, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 576 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 446 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 99978096 100753120 1000000 tailC_130_1024 446 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 299781429080 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    299781429080 * 775024 ^ 100 ≤ 3 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 576, (runPrimalTours 576 130 1024 100 (gsInitList180 576)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 576) (b := 130) (epsP := 1024) (s_sub_b := 446) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 99978096) (bp := 100753120) (p := 775024) (q := 1000000)
    (D := 1000000000) (A := 299781429080) (B := 3) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 576 169 44000 2 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 407) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 576 170 44000 4 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 406) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 576 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 405) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 576 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 404) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 576 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 404) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 576 172 44000 21 c171_out = c172_out := by
  have ha0 : runPrimalTours 576 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 576 172 44000 21 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 576 172 44000 t c171_out) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 576 172 44000 14 7 c171_out).trans
        ((congrArg (runPrimalTours 576 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 576 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 576 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 171619561 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 576 W14_D_FIN W14_EPS_172 (runCone 576 w14OuterCone c172_out) = 171619561 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 171619561 D24 (1664445 * 1664445) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 576 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 576 576 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 576 576 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 576, (gsSchedUQ24_180 576 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 576 w14OuterStages = (runPrimalTours 576 172 W14_EPS_172 21 (runPrimalTours 576 171 W14_EPS_172 3 (runPrimalTours 576 170 W14_EPS_172 4 (runPrimalTours 576 169 W14_EPS_172 2 (runPrimalTours 576 130 W14_EPS_PRE 100 (gsInitList180 576)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 576 w14OuterStages = (runPrimalTours 576 172 44000 21 (runPrimalTours 576 171 44000 3 (runPrimalTours 576 170 44000 4 (runPrimalTours 576 169 44000 2 (runPrimalTours 576 130 1024 100 (gsInitList180 576)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 576, (runPrimalTours 576 169 44000 2 (runPrimalTours 576 130 1024 100 (gsInitList180 576))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h_stage0_le r hr
  have h2 : ∀ r ≤ 576, (runPrimalTours 576 170 44000 4 (runPrimalTours 576 169 44000 2 (runPrimalTours 576 130 1024 100 (gsInitList180 576)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  have h3 : ∀ r ≤ 576, (runPrimalTours 576 171 44000 3 (runPrimalTours 576 170 44000 4 (runPrimalTours 576 169 44000 2 (runPrimalTours 576 130 1024 100 (gsInitList180 576))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 576 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 576) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 576) (le_refl 576)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 576) (le_refl 576)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 171619561 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 576 W14_D_FIN W14_EPS_172
            (runCone 576 w14OuterCone (gsSchedUQ24_180 576 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 576 W14_D_FIN W14_EPS_172 (runCone 576 w14OuterCone c172_out) := hmono_n
      _ = 171619561 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((171619561 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1664445 * 1664445 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
