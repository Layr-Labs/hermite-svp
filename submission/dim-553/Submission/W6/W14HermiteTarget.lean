import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 553` Hermite Multiplier (`gamma = 1362232 / 10000 = 136.223200`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x2 -> 170x4 -> 171x2 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `164896017` (`gamma_exact = 136.221775 <= 136.223200`).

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
def W14_GAMMA_NUM : Nat := 1362232
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 2 W14_EPS_172
  , .primal 170 4 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 23 W14_EPS_172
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
[0, 1394290176, 2783528576, 4167715200, 5546850048, 6920933120, 8289964416, 9653943936, 11012871680, 12366747648,
  13715571840, 15059344256, 16398064896, 17731733760, 19060350848, 20383916160, 21702429696, 23015891456, 24324301440, 25627659648,
  26925966080, 28219220736, 29507423616, 30790574720, 32068674048, 33341721600, 34609717376, 35872661376, 37130553600, 38383394048,
  39631182720, 40873919616, 42111604736, 43344238080, 44571819648, 45794349440, 47011827456, 48224253696, 49431628160, 50633950848,
  51831221760, 53023440896, 54210608256, 55392723840, 56569787648, 57741799680, 58908759936, 60070668416, 61227525120, 62379330048,
  63526083200, 64667784576, 65804434176, 66936032000, 68062578048, 69184072320, 70300514816, 71411905536, 72518244480, 73619531648,
  74715767040, 75806950656, 76893082496, 77974162560, 79050190848, 80121167360, 81187092096, 82247965056, 83303786240, 84354555648,
  85400273280, 86440939136, 87476553216, 88507115520, 89532626048, 90553084800, 91568491776, 92578846976, 93584150400, 94584402048,
  95579601920, 96569750016, 97554846336, 98534890880, 99509883648, 100479824640, 101444713856, 102404551296, 103359336960, 104309070848,
  105253752960, 106193383296, 107127961856, 108057488640, 108981963648, 109901386880, 110815758336, 111725078016, 112629345920, 113528562048,
  114422726400, 115311838976, 116195899776, 117074908800, 117948866048, 118817771520, 119681625216, 120540427136, 121394177280, 122242875648,
  123086522240, 123925117056, 124758660096, 125587151360, 126410590848, 127228978560, 128042314496, 128850598656, 129653831040, 130452011648,
  131245140480, 132033217536, 132816242816, 133594216320, 134367138048, 135135008000, 135897826176, 136655592576, 137408307200, 138155970048,
  138898581120, 139636140416, 140368647936, 141096103680, 141818507648, 142535859840, 143248160256, 143955408896, 144657605760, 145354750848,
  146046844160, 146733885696, 147415875456, 148092813440, 148764699648, 149431534080, 150093316736, 150750047616, 151401726720, 152048354048,
  152689929600, 153326453376, 153957925376, 154584345600, 155205714048, 155822030720, 156433295616, 157039508736, 157640670080, 158236779648,
  158827837440, 159413843456, 159994797696, 160570700160, 161141550848, 161707349760, 162268096896, 162823792256, 163374435840, 163920027648,
  164460567680, 164996055936, 165526492416, 166051877120, 166572210048, 167087491200, 167597720576, 168102898176, 168603024000, 169098098048,
  169588120320, 170073090816, 170553009536, 171027876480, 171497691648, 171962455040, 172422166656, 172876826496, 173326434560, 173770990848,
  174210495360, 174644948096, 175074349056, 175498698240, 175917995648, 176332241280, 176741435136, 177145577216, 177544667520, 177938706048,
  178327692800, 178711627776, 179090510976, 179464342400, 179833122048, 180196849920, 180555526016, 180909150336, 181257722880, 181601243648,
  181939712640, 182273129856, 182601495296, 182924808960, 183243070848, 183556280960, 183864439296, 184167545856, 184465600640, 184758603648,
  185046554880, 185329454336, 185607302016, 185880097920, 186147842048, 186410534400, 186668174976, 186920763776, 187168300800, 187410786048,
  187648219520, 187880601216, 188107931136, 188330209280, 188547435648, 188759610240, 188966733056, 189168804096, 189365823360, 189557790848,
  189744706560, 189926570496, 190103382656, 190275143040, 190441851648, 190603508480, 190760113536, 190911666816, 191058168320, 191199618048,
  191336016000, 191467362176, 191593656576, 191714899200, 191831090048, 191942229120, 192048316416, 192149351936, 192245335680, 192336267648,
  192422147840, 192502976256, 192578752896, 192649477760, 192715150848, 192775772160, 192831341696, 192881859456, 192927325440, 192967739648,
  193003102080, 193033412736, 193058671616, 193078878720, 193094034048, 193104137600, 193109189376, 193109189376, 193104137600, 193094034048,
  193078878720, 193058671616, 193033412736, 193003102080, 192967739648, 192927325440, 192881859456, 192831341696, 192775772160, 192715150848,
  192649477760, 192578752896, 192502976256, 192422147840, 192336267648, 192245335680, 192149351936, 192048316416, 191942229120, 191831090048,
  191714899200, 191593656576, 191467362176, 191336016000, 191199618048, 191058168320, 190911666816, 190760113536, 190603508480, 190441851648,
  190275143040, 190103382656, 189926570496, 189744706560, 189557790848, 189365823360, 189168804096, 188966733056, 188759610240, 188547435648,
  188330209280, 188107931136, 187880601216, 187648219520, 187410786048, 187168300800, 186920763776, 186668174976, 186410534400, 186147842048,
  185880097920, 185607302016, 185329454336, 185046554880, 184758603648, 184465600640, 184167545856, 183864439296, 183556280960, 183243070848,
  182924808960, 182601495296, 182273129856, 181939712640, 181601243648, 181257722880, 180909150336, 180555526016, 180196849920, 179833122048,
  179464342400, 179090510976, 178711627776, 178327692800, 177938706048, 177544667520, 177145577216, 176741435136, 176332241280, 175917995648,
  175498698240, 175074349056, 174644948096, 174210495360, 173770990848, 173326434560, 172876826496, 172422166656, 171962455040, 171497691648,
  171027876480, 170553009536, 170073090816, 169588120320, 169098098048, 168603024000, 168102898176, 167597720576, 167087491200, 166572210048,
  166051877120, 165526492416, 164996055936, 164460567680, 163920027648, 163374435840, 162823792256, 162268096896, 161707349760, 161141550848,
  160570700160, 159994797696, 159413843456, 158827837440, 158236779648, 157640670080, 157039508736, 156433295616, 155822030720, 155205714048,
  154584345600, 153957925376, 153326453376, 152689929600, 152048354048, 151401726720, 150750047616, 150093316736, 149431534080, 148764699648,
  148092813440, 147415875456, 146733885696, 146046844160, 145354750848, 144657605760, 143955408896, 143248160256, 142535859840, 141818507648,
  141096103680, 140368647936, 139636140416, 138898581120, 138155970048, 137408307200, 136655592576, 135897826176, 135135008000, 134367138048,
  133594216320, 132816242816, 132033217536, 131245140480, 130452011648, 129653831040, 128850598656, 128042314496, 127228978560, 126410590848,
  125587151360, 124758660096, 123925117056, 123086522240, 122242875648, 121394177280, 120540427136, 119681625216, 118817771520, 117948866048,
  117074908800, 116195899776, 115311838976, 114422726400, 113528562048, 112629345920, 111725078016, 110815758336, 109901386880, 108981963648,
  108057488640, 107127961856, 106193383296, 105253752960, 104309070848, 103359336960, 102404551296, 101444713856, 100479824640, 99509883648,
  98534890880, 97554846336, 96569750016, 95579601920, 94584402048, 93584150400, 92578846976, 91568491776, 90553084800, 89532626048,
  88507115520, 87476553216, 86440939136, 85400273280, 84354555648, 83303786240, 82247965056, 81187092096, 80121167360, 79050190848,
  77974162560, 76893082496, 75806950656, 74715767040, 73619531648, 72518244480, 71411905536, 70300514816, 69184072320, 68062578048,
  66936032000, 65804434176, 64667784576, 63526083200, 62379330048, 61227525120, 60070668416, 58908759936, 57741799680, 56569787648,
  55392723840, 54210608256, 53023440896, 51831221760, 50633950848, 49431628160, 48224253696, 47011827456, 45794349440, 44571819648,
  43344238080, 42111604736, 40873919616, 39631182720, 38383394048, 37130553600, 35872661376, 34609717376, 33341721600, 32068674048,
  30790574720, 29507423616, 28219220736, 26925966080, 25627659648, 24324301440, 23015891456, 21702429696, 20383916160, 19060350848,
  17731733760, 16398064896, 15059344256, 13715571840, 12366747648, 11012871680, 9653943936, 8289964416, 6920933120, 5546850048,
  4167715200, 2783528576, 1394290176, 0]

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
[0, 199613421, 398507403, 596681953, 794137079, 990872789, 1186889092, 1382185995, 1576763506, 1770621634,
  1963760386, 2156179771, 2347879796, 2538860468, 2729121795, 2918663785, 3107486444, 3295589778, 3482973794, 3669638498,
  3855583895, 4040809990, 4225316787, 4409104290, 4592172502, 4774521426, 4956151063, 5137061415, 5317252481, 5496724260,
  5675476750, 5853509948, 6030823849, 6207418448, 6383293737, 6558449708, 6732886351, 6906603653, 7079601601, 7251880180,
  7423439373, 7594279163, 7764399531, 7933800458, 8102481924, 8270443907, 8437686386, 8604209340, 8770012746, 8935096581,
  9099460824, 9263105451, 9426030441, 9588235771, 9749721419, 9910487364, 10070533585, 10229860061, 10388466772, 10546353699,
  10703520823, 10859968126, 11015695591, 11170703203, 11324990946, 11478558806, 11631406771, 11783534828, 11934942967, 12085631178,
  12235599453, 12384847785, 12533376168, 12681184598, 12828273072, 12974641588, 13120290146, 13265218747, 13409427393, 13552916088,
  13695684838, 13837733651, 13979062534, 14119671499, 14259560556, 14398729719, 14537179003, 14674908423, 14811917998, 14948207746,
  15083777688, 15218627846, 15352758243, 15486168904, 15618859854, 15750831120, 15882082731, 16012614717, 16142427107, 16271519934,
  16399893230, 16527547028, 16654481363, 16780696271, 16906191787, 17030967948, 17155024792, 17278362357, 17400980681, 17522879804,
  17644059765, 17764520603, 17884262358, 18003285070, 18121588780, 18239173527, 18356039350, 18472186289, 18587614383, 18702323670,
  18816314188, 18929585974, 19042139065, 19153973495, 19265089299, 19375486510, 19485165159, 19594125276, 19702366889, 19809890025,
  19916694709, 20022780963, 20128148807, 20232798259, 20336729333, 20439942042, 20542436396, 20644212400, 20745270057, 20845609365,
  20945230320, 21044132913, 21142317131, 21239782955, 21336530363, 21432559328, 21527869816, 21622461789, 21716335201, 21809490002,
  21901926134, 21993643532, 22084642124, 22174921829, 22264482560, 22353324219, 22441446701, 22528849889, 22615533657, 22701497868,
  22786742373, 22871267010, 22955071605, 23038155970, 23120519900, 23202163175, 23283085556, 23363286823, 23442766775, 23521525227,
  23599562010, 23676876972, 23753469976, 23829340906, 23904489657, 23978916138, 24052620273, 24125602000, 24197861270, 24269398048,
  24340212312, 24410304052, 24479673270, 24548319979, 24616244205, 24683445983, 24749925360, 24815682394, 24880717150, 24945029704,
  25008620142, 25071488556, 25133635050, 25195059733, 25255762722, 25315744142, 25375004125, 25433542809, 25491360339, 25548456866,
  25604832545, 25660487537, 25715422008, 25769636128, 25823130072, 25875904017, 25927958145, 25979292645, 26029907720, 26079803572,
  26128980407, 26177438430, 26225177847, 26272198864, 26318501687, 26364086522, 26408953578, 26453103063, 26496535183, 26539250141,
  26581248138, 26622529372, 26663094038, 26702942326, 26742074425, 26780490517, 26818190780, 26855175388, 26891444509, 26926998305,
  26961836932, 26995960540, 27029369275, 27062063277, 27094042676, 27125307595, 27155858147, 27185694436, 27214816558, 27243224597,
  27270918628, 27297898714, 27324164906, 27349717244, 27374555756, 27398680456, 27422091345, 27444788411, 27466771629, 27488040955,
  27508596332, 27528437685, 27547564923, 27565977938, 27583676601, 27600660768, 27616930272, 27632484927, 27647324526, 27661448840,
  27674857618, 27687550584, 27699527438, 27710787854, 27721331480, 27731157936, 27740266815, 27748657678, 27756330058, 27763283454,
  27769517332, 27775031123, 27779824221, 27783895982, 27787245720, 27789872709, 27791776177, 27792955308, 27793409236, 27793137044,
  27792137761, 27790410359, 27787953748, 27784766775, 27780848218, 27776196780, 27770811087, 27764689680, 27757831007, 27750233417,
  27741895149, 27732814322, 27722988919, 27712416770, 27701095531, 27689022648, 27676200243, 27662630484, 27648315419, 27633256935,
  27617456964, 27600917402, 27583640828, 27565628460, 27546882125, 27527403612, 27507194673, 27486257023, 27464592339, 27442202262,
  27419088394, 27395252255, 27370695372, 27345419236, 27319425299, 27292714977, 27265289645, 27237150595, 27208299128, 27178736506,
  27148463953, 27117482655, 27085793709, 27053398223, 27020297267, 26986491870, 26951983022, 26916771674, 26880858736, 26844245079,
  26806931479, 26768918726, 26730207569, 26690798715, 26650692830, 26609890538, 26568393096, 26526202276, 26483318444, 26439742035,
  26395473326, 26350512548, 26304860007, 26258515844, 26211480155, 26163753719, 26115336532, 26066228542, 26016429649, 25965939705,
  25914758512, 25862885822, 25810321469, 25757065102, 25703116317, 25648474658, 25593139754, 25537111038, 25480387888, 25422969770,
  25364855945, 25306046060, 25246539404, 25186335053, 25125432021, 25063829259, 25001525653, 24938520183, 24874811598, 24810398579,
  24745279735, 24679453602, 24612918816, 24545673759, 24477716737, 24409045973, 24339659872, 24269556628, 24198733944, 24127189854,
  24054922203, 23981928567, 23908206739, 23833754067, 23758568193, 23682646202, 23605985367, 23528582760, 23450435314, 23371539865,
  23291893085, 23211491477, 23130331424, 23048409157, 22965720746, 22882262110, 22798028949, 22713016967, 22627221474, 22540637572,
  22453260142, 22365083830, 22276103030, 22186311871, 22095704194, 22004273538, 21912013111, 21818915855, 21724974213, 21630180212,
  21534525424, 21438000920, 21340597219, 21242304233, 21143111193, 21043006602, 20941978042, 20840012107, 20737094246, 20633208562,
  20528337570, 20422461827, 20315559490, 20207605649, 20098570606, 19989059915, 19879081498, 19768621976, 19657662364, 19546210605,
  19434263817, 19321912696, 19208982941, 19095554838, 18981625376, 18867191502, 18752250120, 18636798092, 18520832237, 18404349328,
  18287340191, 18169807413, 18051747625, 17933157411, 17814033303, 17694371781, 17574163084, 17453409784, 17332108199, 17210254604,
  17087845191, 16964869638, 16841330504, 16717223825, 16592545545, 16467291556, 16341457683, 16215039683, 16088033239, 15960427037,
  15832223550, 15703418241, 15574006490, 15443983597, 15313344781, 15182172948, 15050536476, 14918254026, 14785335211, 14651759752,
  14517522149, 14382632189, 14247068784, 14110826140, 13973993375, 13836469295, 13698247720, 13559322374, 13419686820, 13279334502,
  13138258742, 12996469838, 12853943628, 12710672990, 12566650608, 12421887036, 12276356595, 12130051495, 11982982443, 11835122502,
  11686520865, 11537130673, 11386923671, 11235890853, 11084022941, 10931310439, 10777764457, 10623354084, 10468069038, 10311898779,
  10154832426, 9996881291, 9838011359, 9678210775, 9517467350, 9355802826, 9193188053, 9029557648, 8864952159, 8699345114,
  8532699398, 8365040870, 8196309370, 8026540322, 7855659330, 7683687596, 7510596328, 7336364704, 7160976813, 6984408382,
  6806633934, 6627634571, 6447386659, 6265865699, 6083047965, 5898901148, 5713421210, 5526552821, 5338264153, 5148521646,
  4957289567, 4764529721, 4570202329, 4374263835, 4176668814, 3977367927, 3776319728, 3573452353, 3368704003, 3162007651,
  2953289774, 2742469683, 2529458952, 2314159021, 2096464328, 1876243779, 1653356410, 1427640117, 1198905316, 966929485,
  731440964, 492107974, 248510050, 0]

private def eVec130 : List Nat :=
[0, 8152494, 16281355, 24386375, 32467348, 40524066, 48556326, 56563924, 64546659, 72504332,
  80436742, 88343693, 96224989, 104080435, 111909838, 119713007, 127489751, 135239881, 142963210, 150659552,
  158328723, 165970539, 173584818, 181171381, 188730048, 196260642, 203762986, 211236907, 218682231, 226098786,
  233486402, 240844910, 248174142, 255473933, 262744117, 269984532, 277195016, 284375407, 291525548, 298645281,
  305734449, 312792898, 319820475, 326817027, 333782406, 340716461, 347619047, 354490016, 361329225, 368136531,
  374911792, 381654869, 388365625, 395043921, 401689623, 408302597, 414882711, 421429835, 427943840, 434424598,
  440871983, 447285871, 453666138, 460012665, 466325331, 472604018, 478848609, 485058990, 491235046, 497376667,
  503483741, 509556160, 515593816, 521596604, 527564420, 533497161, 539394726, 545257016, 551083932, 556875378,
  562631260, 568351484, 574035958, 579684593, 585297298, 590873988, 596414576, 601918979, 607387113, 612818898,
  618214255, 623573104, 628895369, 634180976, 639429851, 644641921, 649817117, 654955368, 660056608, 665120770,
  670147789, 675137603, 680090149, 685005367, 689883198, 694723584, 699526471, 704291802, 709019526, 713709589,
  718361943, 722976537, 727553324, 732092258, 736593295, 741056391, 745481503, 749868592, 754217618, 758528542,
  762801329, 767035943, 771232350, 775390518, 779510414, 783592010, 787635276, 791640185, 795606711, 799534829,
  803424515, 807275748, 811088506, 814862769, 818598518, 822295737, 825954410, 829574520, 833156056, 836699004,
  840203352, 843669092, 847096213, 850484709, 853834572, 857145798, 860418382, 863652320, 866847611, 870004254,
  873122250, 876201599, 879242304, 882244368, 885207797, 888132595, 891018771, 893866330, 896675283, 899445640,
  902177410, 904870607, 907525243, 910141332, 912718890, 915257931, 917758474, 920220538, 922644143, 925029312,
  927376070, 929684444, 931954463, 934186156, 936379557, 938534700, 940651619, 942730353, 944770941, 946773424,
  948737844, 950664244, 952552672, 954403174, 956215798, 957990595, 959727617, 961426917, 963088548, 964712568,
  966299033, 967848003, 969359536, 970833695, 972270542, 973670140, 975032555, 976357852, 977646100, 978897367,
  980111722, 981289236, 982429982, 983534031, 984601459, 985632340, 986626750, 987584767, 988506467, 989391932,
  990241239, 991054471, 991831708, 992573034, 993278532, 993948286, 994582382, 995180905, 995743941, 996271580,
  996763908, 997221015, 997642990, 998029924, 998381908, 998699034, 998981394, 999229081, 999442190, 999620813,
  999765047, 999874986, 999950727, 999992366, 1000000000, 999973727, 999913646, 999819855, 999692452, 999531538,
  999337213, 999109577, 998848731, 998554777, 998227816, 997867951, 997475283, 997049916, 996591954, 996101499,
  995578656, 995023529, 994436223, 993816842, 993165492, 992482278, 991767306, 991020682, 990242511, 989432902,
  988591959, 987719791, 986816504, 985882206, 984917004, 983921005, 982894319, 981837052, 980749313, 979631210,
  978482853, 977304348, 976095806, 974857334, 973589043, 972291040, 970963435, 969606337, 968219856, 966804100,
  965359180, 963885204, 962382283, 960850525, 959290040, 957700937, 956083327, 954437319, 952763022, 951060546,
  949330001, 947571496, 945785140, 943971044, 942129316, 940260066, 938363506, 936439846, 934489293, 932512056,
  930508340, 928478347, 926422281, 924340341, 922232728, 920099637, 917941266, 915757808, 913549457, 911316405,
  909058840, 906776952, 904470928, 902140954, 899787213, 897409889, 895009163, 892585215, 890138224, 887668366,
  885175818, 882660754, 880123348, 877563772, 874982195, 872378787, 869753717, 867107150, 864439252, 861750187,
  859040119, 856309208, 853557614, 850785498, 847993017, 845180327, 842347584, 839494942, 836622554, 833730573,
  830819148, 827888430, 824938567, 821969706, 818981993, 815975573, 812950591, 809907188, 806845507, 803765689,
  800667872, 797552196, 794418797, 791267811, 788099376, 784913623, 781710687, 778490701, 775253794, 772000097,
  768729739, 765442849, 762139554, 758819979, 755484251, 752132493, 748764828, 745381380, 741982268, 738567615,
  735137539, 731692159, 728231593, 724755958, 721265369, 717759941, 714239790, 710705027, 707155765, 703592117,
  700014192, 696422100, 692815951, 689195852, 685561911, 681914234, 678252927, 674578095, 670889842, 667188271,
  663473484, 659745583, 656004670, 652250843, 648484203, 644704848, 640912876, 637108384, 633291467, 629462223,
  625620745, 621767128, 617901465, 614023849, 610134371, 606233123, 602320196, 598395679, 594459662, 590512232,
  586553478, 582583487, 578602346, 574610139, 570606952, 566592870, 562567977, 558532355, 554486087, 550429255,
  546361940, 542284223, 538196185, 534097903, 529989458, 525881013, 521772568, 517664123, 513555678, 509447233,
  505338788, 501230343, 497121898, 493013453, 488905008, 484796563, 480688118, 476579673, 472471228, 468362783,
  464254338, 460145893, 456037448, 451929003, 447820558, 443712113, 439603668, 435495223, 431386778, 427278333,
  423169888, 419061443, 414952998, 410844553, 406736108, 402627663, 398519218, 394410773, 390302328, 386193883,
  382085438, 377976993, 373868548, 369760103, 365651658, 361543213, 357434768, 353326323, 349217878, 345109433,
  341000988, 336892543, 332784098, 328675653, 324567208, 320458763, 316350318, 312241873, 308133428, 304024983,
  299916538, 295808093, 291699648, 287591203, 283482758, 279374313, 275265868, 271157423, 267048978, 262940533,
  258832088, 254723643, 250615198, 246506753, 242398308, 238289863, 234181418, 230072973, 225964528, 221856083,
  217747638, 213639192, 209530746, 205422300, 201313854, 197205408, 193096962, 188988516, 184880070, 180771624,
  176663178, 172554732, 168446286, 164337840, 160229394, 156120948, 152012502, 147904056, 143795610, 139687164,
  135578718, 131470272, 127361826, 123253380, 119144934, 115036488, 110928042, 106819596, 102711150, 98602704,
  94494258, 90385812, 86277366, 82168920, 78060474, 73952028, 69843582, 65735136, 61626690, 57518244,
  53409798, 49301352, 45192906, 41084460, 36976014, 32867568, 28759122, 24650676, 20542230, 16433784,
  12325338, 8216892, 4108446, 0]

private def u130 : List Nat :=
[0, 199613422, 398507404, 596681954, 794137080, 990872790, 1186889093, 1382185996, 1576763507, 1770621635,
  1963760387, 2156179772, 2347879797, 2538860469, 2729121796, 2918663786, 3107486445, 3295589779, 3482973795, 3669638499,
  3855583896, 4040809991, 4225316788, 4409104291, 4592172503, 4774521427, 4956151064, 5137061416, 5317252482, 5496724261,
  5675476751, 5853509949, 6030823850, 6207418449, 6383293738, 6558449709, 6732886352, 6906603654, 7079601602, 7251880181,
  7423439374, 7594279164, 7764399532, 7933800459, 8102481925, 8270443908, 8437686387, 8604209341, 8770012747, 8935096582,
  9099460825, 9263105452, 9426030442, 9588235772, 9749721420, 9910487365, 10070533586, 10229860062, 10388466773, 10546353700,
  10703520824, 10859968127, 11015695592, 11170703204, 11324990947, 11478558807, 11631406772, 11783534829, 11934942968, 12085631179,
  12235599454, 12384847786, 12533376169, 12681184599, 12828273073, 12974641589, 13120290147, 13265218748, 13409427394, 13552916089,
  13695684839, 13837733652, 13979062535, 14119671500, 14259560557, 14398729720, 14537179004, 14674908424, 14811917999, 14948207747,
  15083777689, 15218627847, 15352758244, 15486168905, 15618859855, 15750831121, 15882082732, 16012614718, 16142427108, 16271519935,
  16399893231, 16527547029, 16654481364, 16780696272, 16906191788, 17030967949, 17155024793, 17278362358, 17400980682, 17522879805,
  17644059766, 17764520604, 17884262359, 18003285071, 18121588781, 18239173528, 18356039351, 18472186290, 18587614384, 18702323671,
  18816314189, 18929585975, 19042139066, 19153973496, 19265089300, 19375486511, 19485165160, 19594125277, 19702366890, 19809890026,
  19916694710, 20022780964, 20128148808, 20232798260, 20336729334, 20439942043, 20542436397, 20644212401, 20745270058, 20845609366,
  20945230321, 21044132914, 21142317132, 21239782956, 21336530364, 21432559329, 21527869817, 21622461790, 21716335202, 21809490003,
  21901926135, 21993643533, 22084642125, 22174921830, 22264482561, 22353324220, 22441446702, 22528849890, 22615533658, 22701497869,
  22786742374, 22871267011, 22955071606, 23038155971, 23120519901, 23202163176, 23283085557, 23363286824, 23442766776, 23521525228,
  23599562011, 23676876973, 23753469977, 23829340907, 23904489658, 23978916139, 24052620274, 24125602001, 24197861271, 24269398049,
  24340212313, 24410304053, 24479673271, 24548319980, 24616244206, 24683445984, 24749925361, 24815682395, 24880717151, 24945029705,
  25008620143, 25071488557, 25133635051, 25195059734, 25255762723, 25315744143, 25375004126, 25433542810, 25491360340, 25548456867,
  25604832546, 25660487538, 25715422009, 25769636129, 25823130073, 25875904018, 25927958146, 25979292646, 26029907721, 26079803573,
  26128980408, 26177438431, 26225177848, 26272198865, 26318501688, 26364086523, 26408953579, 26453103064, 26496535184, 26539250142,
  26581248139, 26622529373, 26663094039, 26702942327, 26742074426, 26780490518, 26818190781, 26855175389, 26891444510, 26926998306,
  26961836933, 26995960541, 27029369276, 27062063278, 27094042677, 27125307596, 27155858148, 27185694437, 27214816559, 27243224598,
  27270918629, 27297898715, 27324164907, 27349717245, 27374555757, 27398680457, 27422091346, 27444788412, 27466771630, 27488040956,
  27508596333, 27528437686, 27547564924, 27565977939, 27583676602, 27600660769, 27616930273, 27632484928, 27647324527, 27661448841,
  27674857619, 27687550585, 27699527439, 27710787855, 27721331481, 27731157937, 27740266816, 27748657679, 27756330059, 27763283455,
  27769517333, 27775031124, 27779824222, 27783895983, 27787245721, 27789872710, 27791776178, 27792955309, 27793409237, 27793137045,
  27792137762, 27790410360, 27787953749, 27784766776, 27780848219, 27776196781, 27770811088, 27764689681, 27757831008, 27750233418,
  27741895150, 27732814323, 27722988920, 27712416771, 27701095532, 27689022649, 27676200244, 27662630485, 27648315420, 27633256936,
  27617456965, 27600917403, 27583640829, 27565628461, 27546882126, 27527403613, 27507194674, 27486257024, 27464592340, 27442202263,
  27419088395, 27395252256, 27370695373, 27345419237, 27319425300, 27292714978, 27265289646, 27237150596, 27208299129, 27178736507,
  27148463954, 27117482656, 27085793710, 27053398224, 27020297268, 26986491871, 26951983023, 26916771675, 26880858737, 26844245080,
  26806931480, 26768918727, 26730207570, 26690798716, 26650692831, 26609890539, 26568393097, 26526202277, 26483318445, 26439742036,
  26395473327, 26350512549, 26304860008, 26258515845, 26211480156, 26163753720, 26115336533, 26066228543, 26016429650, 25965939706,
  25914758513, 25862885823, 25810321470, 25757065103, 25703116318, 25648474659, 25593139755, 25537111039, 25480387889, 25422969771,
  25364855946, 25306046061, 25246539405, 25186335054, 25125432022, 25063829260, 25001525654, 24938520184, 24874811599, 24810398580,
  24745279736, 24679453603, 24612918817, 24545673760, 24477716738, 24409045974, 24339659873, 24269556629, 24198733945, 24127189855,
  24054922204, 23981928568, 23908206740, 23833754068, 23758568194, 23682646203, 23605985368, 23528582761, 23450435315, 23371539866,
  23291893086, 23211491478, 23130331425, 23048409158, 22965720747, 22882262111, 22798028950, 22713016968, 22627221475, 22540637573,
  22453260143, 22365083831, 22276103031, 22186311872, 22095704195, 22004273539, 21912013112, 21818915856, 21724974214, 21630180213,
  21534525425, 21438000921, 21340597220, 21242304234, 21143111194, 21043006603, 20941978043, 20840012108, 20737094247, 20633208563,
  20528337571, 20422461828, 20315559491, 20207605650, 20098570607, 19989059916, 19879081499, 19768621977, 19657662365, 19546210606,
  19434263818, 19321912697, 19208982942, 19095554839, 18981625377, 18867191503, 18752250121, 18636798093, 18520832238, 18404349329,
  18287340192, 18169807414, 18051747626, 17933157412, 17814033304, 17694371782, 17574163085, 17453409785, 17332108200, 17210254605,
  17087845192, 16964869639, 16841330505, 16717223826, 16592545546, 16467291557, 16341457684, 16215039684, 16088033240, 15960427038,
  15832223551, 15703418242, 15574006491, 15443983598, 15313344782, 15182172949, 15050536477, 14918254027, 14785335212, 14651759753,
  14517522150, 14382632190, 14247068785, 14110826141, 13973993376, 13836469296, 13698247721, 13559322375, 13419686821, 13279334503,
  13138258743, 12996469839, 12853943629, 12710672991, 12566650609, 12421887037, 12276356596, 12130051496, 11982982444, 11835122503,
  11686520866, 11537130674, 11386923672, 11235890854, 11084022942, 10931310440, 10777764458, 10623354085, 10468069039, 10311898780,
  10154832427, 9996881292, 9838011360, 9678210776, 9517467351, 9355802827, 9193188054, 9029557649, 8864952160, 8699345115,
  8532699399, 8365040871, 8196309371, 8026540323, 7855659331, 7683687597, 7510596329, 7336364705, 7160976814, 6984408383,
  6806633935, 6627634572, 6447386660, 6265865700, 6083047966, 5898901149, 5713421211, 5526552822, 5338264154, 5148521647,
  4957289568, 4764529722, 4570202330, 4374263836, 4176668815, 3977367928, 3776319729, 3573452354, 3368704004, 3162007652,
  2953289775, 2742469684, 2529458953, 2314159022, 2096464329, 1876243780, 1653356411, 1427640118, 1198905317, 966929486,
  731440965, 492107975, 248510051, 0]

private def c169_out : List Nat :=
[0, 183097982, 365551960, 547361618, 728526643, 909046724, 1088921552, 1268150821, 1446734225, 1624671461,
  1801962228, 1978606227, 2154603161, 2329952736, 2504654658, 2678708636, 2852114380, 3024871604, 3196980022, 3368439350,
  3539249306, 3709409610, 3878919984, 4047780151, 4215989836, 4383548766, 4550456669, 4716713275, 4882318315, 5047271522,
  5211572630, 5375221375, 5538217494, 5700560726, 5862250810, 6023287486, 6183670497, 6343399585, 6502474494, 6660894969,
  6818660756, 6975771602, 7132227253, 7288027458, 7443171965, 7597660523, 7751492882, 7904668791, 8057188001, 8209050261,
  8360255322, 8510802935, 8660692849, 8809924815, 8958498582, 9106413899, 9253670515, 9400268178, 9546206636, 9691485634,
  9836104918, 9980064232, 10123363319, 10266001921, 10407979777, 10549296625, 10689952201, 10829946239, 10969278471, 11107948626,
  11245956431, 11383301609, 11519983881, 11656002964, 11791358571, 11926050413, 12060078195, 12193441618, 12326140379, 12458174169,
  12589542674, 12720245575, 12850282545, 12979653252, 13108357356, 13236394508, 13363764353, 13490466525, 13616500648, 13741866358,
  13866563301, 13990591135, 14113949528, 14236638157, 14358656709, 14480004885, 14600682392, 14720688947, 14840024276, 14958688114,
  15076680205, 15194000302, 15310648166, 15426623566, 15541926279, 15656556090, 15770512792, 15883796185, 15996406077, 16108342282,
  16219604620, 16330192920, 16440107015, 16549346746, 16657911959, 16765802506, 16873018245, 16979559039, 17085424756, 17190615269,
  17295130457, 17398970202, 17502134391, 17604622916, 17706435671, 17807572556, 17908033474, 18007818330, 18106927034, 18205359501,
  18303115655, 18400195422, 18496598729, 18592325507, 18687375686, 18781749198, 18875445978, 18968465959, 19060809079, 19152475277,
  19243464490, 19333776657, 19423411715, 19512369601, 19600650252, 19688253602, 19775179586, 19861428137, 19946999185, 20031892660,
  20116108489, 20199646596, 20282506904, 20364689333, 20446193800, 20527020221, 20607168507, 20686638565, 20765430298, 20843543604,
  20920978377, 20997734506, 21073811874, 21149210358, 21223929830, 21297970155, 21371331191, 21444012790, 21516014796, 21587337046,
  21657979370, 21727941589, 21797223514, 21865824948, 21933745684, 22000985505, 22067544184, 22133421483, 22198617152, 22263130930,
  22326962544, 22390111708, 22452578122, 22514361473, 22575461433, 22635877659, 22695609792, 22754657457, 22813020262, 22870697797,
  22927689634, 22983995326, 23039614405, 23094546381, 23148790743, 23202346956, 23255214461, 23307392672, 23358880978, 23409678738,
  23459785282, 23509199908, 23557921882, 23605950434, 23653284756, 23699924001, 23745867279, 23791113656, 23835662148, 23879511719,
  23922661277, 23965109668, 24006855670, 24047897987, 24088235241, 24127865958, 24166788558, 24205001333, 24242506178, 24279305331,
  24315401178, 24350795532, 24385490185, 24419486882, 24452787373, 24485393385, 24517306624, 24548528776, 24579061479, 24608906375,
  24638065086, 24666539211, 24694330330, 24721439973, 24747869622, 24773620793, 24798695034, 24823093762, 24846818346, 24869870244,
  24892250864, 24913961622, 24935004054, 24955379474, 24975089147, 24994134345, 25012516375, 25030236467, 25047295827, 25063695639,
  25079437068, 25094521254, 25108949348, 25122722477, 25135841717, 25148308121, 25160122751, 25171286648, 25181800892, 25191666479,
  25200884286, 25209455231, 25217380212, 25224660655, 25231296949, 25237289954, 25242640508, 25247349426, 25251417499, 25254845496,
  25257634161, 25259784216, 25261296323, 25262171156, 25262409366, 25262011579, 25260978396, 25259310396, 25257008094, 25254072018,
  25250502673, 25246300536, 25241466061, 25235999636, 25229901664, 25223172521, 25215812557, 25207822096, 25199201434, 25189950842,
  25180070562, 25169560768, 25158421649, 25146653365, 25134256047, 25121229799, 25107574694, 25093291297, 25078380573, 25062842409,
  25046676749, 25029883418, 25012462209, 24994412974, 24975735441, 24956429305, 24936494791, 24915931523, 24894739092, 24872917052,
  24850464924, 24827382191, 24803668300, 24779322763, 24754344950, 24728734195, 24702489791, 24675611098, 24648097328, 24619947651,
  24591161306, 24561737376, 24531675241, 24500974007, 24469632619, 24437649974, 24405024921, 24371756259, 24337842861, 24303283422,
  24268076584, 24232220936, 24195715010, 24158557414, 24120746562, 24082280808, 24043158442, 24003377895, 23962937433, 23921834946,
  23880068576, 23837636319, 23794535964, 23750765464, 23706322431, 23661204698, 23615409672, 23568934899, 23521777771, 23473935571,
  23425405503, 23376184645, 23326269941, 23275658241, 23224346273, 23172330640, 23119607824, 23066174136, 23012025885, 22957159074,
  22901569541, 22845252950, 22788204779, 22730420305, 22671894598, 22612622499, 22552598609, 22491817270, 22430272611, 22367958369,
  22304867951, 22240994407, 22176330391, 22110868122, 22044599339, 21977515246, 21909606472, 21840862922, 21771273724, 21700827106,
  21629510239, 21557309043, 21484207903, 21410189310, 21335233329, 21259315933, 21183008996, 21106372357, 21029433262, 20952097290,
  20874362638, 20796223217, 20717681452, 20638735484, 20559383433, 20479623398, 20399449072, 20318862906, 20237862939, 20156447190,
  20074613657, 19992355794, 19909666972, 19826554233, 19743024704, 19659057774, 19574646584, 19489807681, 19404534174, 19318828602,
  19232712655, 19146150556, 19059135162, 18971668965, 18883759392, 18795394238, 18706571074, 18617287430, 18527540829, 18437328751,
  18346653751, 18255513279, 18163899582, 18071810004, 17979247133, 17886208281, 17792701367, 17698713010, 17604224222, 17509242943,
  17413766288, 17317884951, 17221424628, 17124465602, 17027004858, 16929039341, 16830565952, 16731581550, 16632082951, 16532066924,
  16431524292, 16330457638, 16228863591, 16126738730, 16024079585, 15920882632, 15817138106, 15712848575, 15608010354, 15502619714,
  15396672842, 15290159413, 15183081982, 15075436580, 14967219148, 14858425573, 14749051675, 14639093206, 14528545846, 14417398276,
  14305652964, 14193305367, 14080350861, 13966784741, 13852602220, 13737886200, 13622705052, 13506877433, 13390412949, 13273291316,
  13155507027, 13037069863, 12917958730, 12798167828, 12677786267, 12556712847, 12434941381, 12312465586, 12189279017, 12065375111,
  11940747183, 11815405522, 11689325958, 11562501361, 11434924406, 11306605638, 11177519369, 11047657799, 10917031627, 10785613905,
  10653453815, 10520504488, 10386737657, 10252144306, 10116715145, 9980440665, 9843331964, 9705358118, 9566508832, 9426773551,
  9286141381, 9144623618, 9002186232, 8858817351, 8714504769, 8569270211, 8423084509, 8275882260, 8127703994, 7978523216,
  7828302790, 7677068553, 7524760321, 7371413493, 7216953647, 7061401957, 6904729602, 6746915729, 6587944396, 6427791295,
  6266430912, 6103844313, 5940007822, 5774896896, 5608487764, 5440748067, 5271673715, 5101209320, 4929322992, 4755981107,
  4581147859, 4404784976, 4226852593, 4047307062, 3866102854, 3683190519, 3498528484, 3312044745, 3123677346, 2933359079,
  2741016218, 2546567837, 2349925235, 2150989526, 1949654758, 1745789359, 1539251768, 1329879114, 1117480788, 901832838,
  682661454, 459631276, 232314676, 0]

private def c170_out : List Nat :=
[0, 169082114, 337557534, 505426214, 672688105, 839343159, 1005391327, 1170832559, 1335666803, 1499894007,
  1663514117, 1826527079, 1988932836, 2150731330, 2311922502, 2472506291, 2632482634, 2791851467, 2950612723, 3108766333,
  3266312227, 3423250331, 3579580570, 3735302866, 3890417137, 4044923300, 4198821269, 4352110953, 4504792260, 4656865092,
  4808329350, 4959184929, 5109431722, 5259069616, 5408098494, 5556518235, 5704328712, 5851529794, 5998121344, 6144103219,
  6289475270, 6434237342, 6578389272, 6721930891, 6864862021, 7007182476, 7148892061, 7289990591, 7430477890, 7570353795,
  7709618154, 7848270826, 7986311678, 8123740587, 8260557437, 8396762121, 8532354541, 8667334606, 8801702235, 8935457353,
  9068599893, 9201129797, 9333047013, 9464351496, 9595043209, 9725122121, 9854588209, 9983441455, 10111681849, 10239309385,
  10366324066, 10492725899, 10618514899, 10743691087, 10868254488, 10992205133, 11115543058, 11238268305, 11360380921, 11481880956,
  11602768466, 11723043511, 11842706156, 11961756469, 12080194523, 12198020396, 12315234167, 12431835921, 12547825747, 12663203736,
  12777969983, 12892124586, 13005667645, 13118599267, 13230919558, 13342628627, 13453726586, 13564213549, 13674089631, 13783354951,
  13892009630, 14000053789, 14107487552, 14214311044, 14320524391, 14426127721, 14531121162, 14635504845, 14739278900, 14842443458,
  14944998651, 15046944611, 15148281470, 15249009361, 15349128416, 15448638767, 15547540546, 15645833885, 15743518914, 15840595764,
  15937064564, 16032925443, 16128178527, 16222823941, 16316861810, 16410292257, 16503115402, 16595331368, 16686940280, 16777942260,
  16868337429, 16958125904, 17047307798, 17135883223, 17223852285, 17311215088, 17397971734, 17484122322, 17569666946, 17654605695,
  17738938655, 17822665906, 17905787523, 17988303576, 18070214130, 18151519245, 18232218975, 18312313367, 18391802464, 18470686302,
  18548964911, 18626638313, 18703706527, 18780169564, 18856027428, 18931280115, 19005927614, 19079969905, 19153406960, 19226238743,
  19298465209, 19370086304, 19441101963, 19511512115, 19581316676, 19650515553, 19719108643, 19787095832, 19854476997, 19921252000,
  19987420694, 20052982919, 20117938502, 20182287257, 20246028986, 20309163477, 20371690503, 20433609824, 20494921184, 20555624311,
  20615718919, 20675204704, 20734081346, 20792348506, 20850005828, 20907052937, 20963489438, 21019314916, 21074528936, 21129131041,
  21183120752, 21236497566, 21289260955, 21341410365, 21392945217, 21443864904, 21494168789, 21543856206, 21592926456, 21641378807,
  21689212493, 21736426710, 21783020614, 21828993321, 21874343902, 21919071382, 21963174735, 22006652881, 22049504683, 22091728939,
  22133324380, 22174289661, 22214623351, 22254323926, 22293389753, 22331819066, 22369613328, 22406773984, 22443302821, 22479201777,
  22514472223, 22549115510, 22583132946, 22616525847, 22649295508, 22681443207, 22712970202, 22743877708, 22774166946, 22803839118,
  22832895409, 22861336984, 22889164963, 22916380421, 22942984466, 22968978244, 22994362771, 23019139019, 23043308049, 23066870876,
  23089828525, 23112182142, 23133932655, 23155080946, 23175627906, 23195574463, 23214921470, 23233669759, 23251820143, 23269373416,
  23286330352, 23302691736, 23318458334, 23333630860, 23348210010, 23362196490, 23375590986, 23388394227, 23400606860, 23412229414,
  23423262464, 23433706564, 23443562797, 23452831216, 23461512345, 23469606687, 23477114725, 23484036920, 23490373712, 23496125520,
  23501292741, 23505875717, 23509874802, 23513290328, 23516122605, 23518371921, 23520038542, 23521122675, 23521624540, 23521544335,
  23520882234, 23519638388, 23517812886, 23515405832, 23512417306, 23508847364, 23504696036, 23499963329, 23494649224, 23488753678,
  23482276579, 23475217833, 23467577318, 23459354886, 23450550362, 23441163545, 23431194721, 23420644578, 23409512733, 23397798862,
  23385502522, 23372623242, 23359160611, 23345114095, 23330483130, 23315267680, 23299467113, 23283080765, 23266107939, 23248547903,
  23230399892, 23211663106, 23192336810, 23172420131, 23151912159, 23130811946, 23109118613, 23086831134, 23063948443, 23040469544,
  23016393288, 22991718822, 22966445022, 22940570605, 22914094242, 22887014558, 22859330129, 22831039605, 22802141462, 22772634124,
  22742515964, 22711785299, 22680440522, 22648479836, 22615901385, 22582703252, 22548883658, 22514440664, 22479371958, 22443675478,
  22407349021, 22370390177, 22332796702, 22294566011, 22255695744, 22216183115, 22176025480, 22135220042, 22093763896, 22051654062,
  22008887433, 21965460770, 21921370744, 21876613904, 21831186676, 21785085367, 21738306115, 21690845057, 21642698027, 21593860696,
  21544328563, 21494096942, 21443160949, 21391515496, 21339155267, 21286074709, 21232268012, 21177729155, 21122451728, 21066428996,
  21009653868, 20952118860, 20893816056, 20834737066, 20774872966, 20714214263, 20652750745, 20590471427, 20527364432, 20463416829,
  20398614449, 20332941593, 20266380683, 20198911728, 20130510670, 20061721811, 19992543411, 19923035309, 19853224751, 19783017315,
  19712411199, 19641400314, 19569987086, 19498169655, 19425946140, 19353314642, 19280268852, 19206811222, 19132939792, 19058652579,
  18983947582, 18908818256, 18833257970, 18757273768, 18680872776, 18604034382, 18526751728, 18449041362, 18370896391, 18292319355,
  18213331944, 18133898382, 18054011525, 17973673865, 17892892829, 17811656212, 17729961584, 17647806477, 17565188413, 17482104872,
  17398558408, 17314546473, 17230061313, 17145100272, 17059665938, 16973755622, 16887377245, 16800517424, 16713157173, 16625304430,
  16536956312, 16448203511, 16358871724, 16269041235, 16178709028, 16087872047, 15996527195, 15904671330, 15812301267, 15719413777,
  15625999681, 15532061563, 15437596052, 15342599728, 15247069119, 15151000702, 15054384712, 14957223717, 14859514032, 14761251928,
  14662433593, 14563048700, 14463099805, 14362582940, 14261494044, 14159829005, 14057583643, 13954753711, 13851334888, 13747315854,
  13642699078, 13537480017, 13431654048, 13325216465, 13218162481, 13110574997, 13002522386, 12893823303, 12784487356, 12674494259,
  12563838506, 12452529878, 12340547281, 12227884915, 12114631890, 12000687007, 11886044078, 11770696820, 11654638788, 11537863419,
  11420364027, 11302150903, 11183199875, 11063503814, 10943055395, 10821865164, 10699907432, 10577174399, 10453676763, 10329387577,
  10204356024, 10078535233, 9951896939, 9824432124, 9696131499, 9566985556, 9437005392, 9306160082, 9174439332, 9041832588,
  8908328954, 8773939727, 8638630877, 8502390532, 8365206487, 8227100466, 8088043300, 7947969588, 7806919858, 7664867617,
  7521775728, 7377670028, 7232490332, 7086272040, 6938940730, 6790517576, 6640973758, 6490288421, 6338445624, 6185421059,
  6031189213, 5875731150, 5719023195, 5561040805, 5401760210, 5241149049, 5079203233, 4915867374, 4751109582, 4584896233,
  4417191521, 4247957174, 4077153327, 3904736332, 3730660661, 3554876862, 3377343363, 3197988161, 3016749298, 2833559568,
  2648345243, 2461025399, 2271511334, 2079704161, 1885497929, 1688761067, 1489352012, 1287107894, 1081838105, 873318691,
  661275844, 445374203, 225186140, 0]

private def c171_out : List Nat :=
[0, 166963371, 333328406, 499095085, 664263389, 828833295, 992804780, 1156177820, 1318952389, 1481128459,
  1642706002, 1803684986, 1964065378, 2123847143, 2283030245, 2441614645, 2599600301, 2756987170, 2913775206, 3069964360,
  3225554580, 3380545813, 3534938001, 3688731084, 3841924998, 3994519677, 4146515050, 4297911042, 4448707576, 4598904569,
  4748501935, 4897499583, 5045897417, 5193695337, 5340893237, 5487491006, 5633488527, 5778885677, 5923682327, 6067878341,
  6211473576, 6354467881, 6496861098, 6638653060, 6779843590, 6920432520, 7060419693, 7199804962, 7338588191, 7476769255,
  7614348035, 7751324422, 7887698314, 8023469617, 8158638245, 8293204120, 8427167172, 8560527336, 8693284557, 8825438785,
  8956989977, 9087938098, 9218283119, 9348025016, 9477163773, 9605699380, 9733631832, 9860961130, 9987687280, 10113810296,
  10239330196, 10364247005, 10488560752, 10612271471, 10735379201, 10857883985, 10979785872, 11101084913, 11221781166, 11341874691,
  11461365552, 11580253818, 11698539562, 11816222859, 11933303788, 12049782432, 12165658877, 12280933213, 12395605531, 12509675926,
  12623144495, 12736011341, 12848276565, 12959940273, 13071002571, 13181463568, 13291323374, 13400582102, 13509239867, 13617296784,
  13724752969, 13831608541, 13937863620, 14043518325, 14148572778, 14253027101, 14356881416, 14460135845, 14562790512, 14664845539,
  14766301050, 14867157168, 14967414016, 15067071716, 15166130389, 15264590157, 15362451141, 15459713460, 15556377232, 15652442574,
  15747909602, 15842778431, 15937049173, 16030721938, 16123796836, 16216273976, 16308153471, 16399435431, 16490119964, 16580207174,
  16669697162, 16758590025, 16846885857, 16934584748, 17021686787, 17108192059, 17194100644, 17279412618, 17364128052, 17448247012,
  17531769559, 17614695748, 17697025631, 17778759252, 17859896651, 17940437861, 18020382910, 18099731818, 18178484601, 18256641266,
  18334201817, 18411166250, 18487534554, 18563306710, 18638482691, 18713062461, 18787045979, 18860433192, 18933224040, 19005418454,
  19077016354, 19148017652, 19218422250, 19288230040, 19357440903, 19426054709, 19494071320, 19561490583, 19628312336, 19694536403,
  19760162595, 19825190713, 19889620542, 19953451856, 20016684412, 20079317955, 20141352215, 20202786905, 20263621723, 20323856352,
  20383490456, 20442523682, 20500955660, 20558786000, 20616014293, 20672640111, 20728663004, 20784082502, 20838898112, 20893109318,
  20946715578, 20999716326, 21052110970, 21103898890, 21155079437, 21205651932, 21255615666, 21304969895, 21353713841, 21401846689,
  21449367585, 21496275635, 21542569900, 21588249395, 21633313086, 21677759885, 21721588646, 21764798162, 21807387156, 21849354277,
  21890698090, 21931417067, 21971509572, 22010973838, 22049811282, 22088023301, 22125611275, 22162576925, 22198922121, 22234648172,
  22269756366, 22304247949, 22338124175, 22371386278, 22404035475, 22436072965, 22467499901, 22498317446, 22528526744, 22558128920,
  22587125082, 22615516292, 22643303567, 22670487960, 22697070560, 22723052327, 22748434178, 22773217119, 22797402112, 22820990126,
  22843982253, 22866379368, 22888182300, 22909391887, 22930009007, 22950034460, 22969469028, 22988313473, 23006568539, 23024234950,
  23041313442, 23057804731, 23073709483, 23089028346, 23103761977, 23117911016, 23131476145, 23144457962, 23156856952, 23168673644,
  23179908546, 23190562693, 23200636096, 23210129235, 23219042568, 23227376535, 23235131554, 23242308022, 23248906316, 23254926790,
  23260369745, 23265235493, 23269524325, 23273236511, 23276372299, 23278931914, 23280915524, 23282323309, 23283155429, 23283412020,
  23283093194, 23282199003, 23280729514, 23278684769, 23276064788, 23272869565, 23269099070, 23264753249, 23259832023, 23254335246,
  23248262789, 23241614496, 23234390186, 23226589650, 23218212653, 23209259447, 23199730681, 23189625941, 23178944870, 23167686996,
  23155851817, 23143438891, 23130447655, 23116877516, 23102728405, 23087999662, 23072690594, 23056800476, 23040328550, 23023274023,
  23005636068, 22987413923, 22968606689, 22949213431, 22929233176, 22908665019, 22887507909, 22865760757, 22843422542, 22820492091,
  22796968527, 22772850702, 22748137311, 22722827003, 22696918382, 22670410003, 22643300494, 22615588312, 22587271862, 22558349496,
  22528819513, 22498680287, 22467930002, 22436566785, 22404588702, 22371993957, 22338780593, 22304946284, 22270488953, 22235406381,
  22199696145, 22163355986, 22126383307, 22088775734, 22050530471, 22011644861, 21972116096, 21931941262, 21891117368, 21849641298,
  21807509807, 21764719556, 21721267089, 21677148825, 21632361066, 21586899946, 21540761598, 21493941853, 21446436381, 21398240680,
  21349350064, 21299759653, 21249464360, 21198458874, 21146737648, 21094294879, 21041124554, 20987220275, 20932575318, 20877182606,
  20821034673, 20764123621, 20706441082, 20647978157, 20588725381, 20528672573, 20467808785, 20406122181, 20343599878, 20280227759,
  20215990190, 20150869665, 20084846282, 20017896091, 19950559831, 19882835770, 19814722168, 19746278864, 19677533103, 19608390465,
  19538849147, 19468903060, 19398554630, 19327801997, 19256643280, 19185076579, 19113095587, 19040702755, 18967896123, 18894673708,
  18821033509, 18746968981, 18672473493, 18597554089, 18522217895, 18446444299, 18370226443, 18293580875, 18216500702, 18138988464,
  18061065851, 17982697087, 17903875028, 17824602165, 17744885927, 17664714108, 17584084278, 17502993968, 17421440701, 17339421958,
  17256940292, 17173993155, 17090572793, 17006676550, 16922307014, 16837461496, 16752147917, 16666352894, 16580057440, 16493269495,
  16405986175, 16318298172, 16230031183, 16141265491, 16051998082, 15962225899, 15871945845, 15781154778, 15689849513, 15598026820,
  15505677522, 15412804202, 15319403489, 15225471962, 15131006151, 15036002532, 14940451340, 14844355143, 14747710256, 14650512950,
  14552759413, 14454439318, 14355555221, 14256103153, 14156079055, 14055478814, 13954298250, 13852533116, 13750179091, 13647224855,
  13543672877, 13439518614, 13334757442, 13229384656, 13123395470, 13016872784, 12909884971, 12802250686, 12693979536, 12585051237,
  12475460282, 12365216452, 12254298653, 12142701085, 12030512858, 11917632773, 11804054642, 11689772182, 11574778948, 11459068377,
  11342633783, 11225485457, 11107599227, 10988967964, 10869584343, 10749458910, 10628565975, 10506897739, 10384464901, 10261240513,
  10137273757, 10012517764, 9886944267, 9760544250, 9633308423, 9505227278, 9376311912, 9246531400, 9115875448, 8984333502,
  8851894666, 8718570237, 8584326185, 8449150638, 8313031391, 8175990168, 8037997800, 7898988886, 7759003954, 7618016510,
  7475989419, 7332948516, 7188833618, 7043680124, 6897413612, 6750055256, 6601576235, 6451955696, 6301177697, 6149217930,
  5996050882, 5841657617, 5686014460, 5529096868, 5370881071, 5211334708, 5050453690, 4888182629, 4724489635, 4559341084,
  4392701170, 4224531621, 4054792572, 3883440375, 3710429502, 3535710501, 3359241800, 3180951396, 3000777331, 2818652398,
  2634502871, 2448247824, 2259798556, 2069056181, 1875914747, 1680242683, 1481898426, 1280719106, 1076514115, 869059499,
  658081450, 443244607, 224121342, 0]

private def c172_m0 : List Nat :=
[0, 164898468, 329206170, 492923109, 656049285, 818584697, 980529342, 1141883215, 1302646309, 1462818614,
  1622400119, 1781390810, 1939790671, 2097599683, 2254817824, 2411445070, 2567481394, 2722926765, 2877781149, 3032044510,
  3185716808, 3338797998, 3491288033, 3643186862, 3794494429, 3945210674, 4095335533, 4244868936, 4393810811, 4542161078,
  4689919654, 4837086448, 4983661365, 5129644304, 5275035157, 5419833808, 5564040136, 5707654011, 5850675295, 5993103841,
  6134939494, 6276182106, 6416831539, 6556887663, 6696350356, 6835219508, 6973495018, 7111176794, 7248264752, 7384758814,
  7520658910, 7655964978, 7790676963, 7924794816, 8058318495, 8191247964, 8323583195, 8455324165, 8586470859, 8717023266,
  8846981381, 8976345205, 9105114746, 9233290016, 9360871033, 9487857819, 9614250402, 9740048815, 9865253097, 9989863291,
  10113879445, 10237301611, 10360129846, 10482364210, 10604004767, 10725051586, 10845504738, 10965364298, 11084630346, 11203302963,
  11321382235, 11438868250, 11555761100, 11672060878, 11787767682, 11902881613, 12017402772, 12131331263, 12244667193, 12357410673,
  12469561813, 12581120726, 12692087526, 12802462329, 12912245252, 13021436414, 13130035935, 13238043936, 13345460539, 13452285867,
  13558520043, 13664163191, 13769215435, 13873676901, 13977547713, 14080827997, 14183517877, 14285617478, 14387126925, 14488046341,
  14588375850, 14688115575, 14787265637, 14885826157, 14983797255, 15081179049, 15177971656, 15274175192, 15369789771, 15464815505,
  15559252504, 15653100876, 15746360726, 15839032162, 15931115292, 16022610223, 16113517059, 16203835899, 16293566839, 16382709972,
  16471265387, 16559233168, 16646613399, 16733406159, 16819611523, 16905229560, 16990260335, 17074703908, 17158560332, 17241829657,
  17324511927, 17406607179, 17488115445, 17569036751, 17649371117, 17729118556, 17808279075, 17886852674, 17964839347, 18042239083,
  18119051862, 18195277656, 18270916430, 18345968139, 18420432732, 18494310149, 18567600319, 18640303164, 18712418595, 18783946514,
  18854886814, 18925239377, 18995004074, 19064180767, 19132769306, 19200769530, 19268181266, 19335004328, 19401238518, 19466883626,
  19531939427, 19596405685, 19660282148, 19723568550, 19786264610, 19848370033, 19909884506, 19970807702, 20031139275, 20090878863,
  20150026085, 20208580542, 20266541815, 20323909465, 20380683034, 20436862042, 20492445987, 20547434342, 20601826558, 20655622060,
  20708820246, 20761420487, 20813422126, 20864824476, 20915626819, 20965828404, 21015428445, 21064426120, 21112820568, 21160610888,
  21207796134, 21254375316, 21300347393, 21345711273, 21390465805, 21434609778, 21478141912, 21521060852, 21563365163, 21605053314,
  21646123670, 21686574465, 21726407067, 21765622826, 21804223073, 21842209122, 21879582627, 21916345391, 21952498657, 21988043651,
  22022981556, 22057313563, 22091040844, 22124164554, 22156685830, 22188605766, 22219925464, 22250646007, 22280768462, 22310293877,
  22339223256, 22367557559, 22395297782, 22422444954, 22448999981, 22474963723, 22500337130, 22525121108, 22549316572, 22572924558,
  22595945887, 22618381335, 22640231687, 22661497766, 22682180322, 22702280083, 22721797761, 22740734049, 22759089620, 22776865160,
  22794061334, 22810678759, 22826718034, 22842179768, 22857064552, 22871373019, 22885105720, 22898263093, 22910845620, 22922853763,
  22934288509, 22945149825, 22955438145, 22965153884, 22974297436, 22982869175, 22990869455, 22998298608, 23005156947, 23011444729,
  23017162224, 23022309682, 23026887331, 23030895377, 23034334005, 23037203342, 23039503529, 23041234686, 23042396909, 23042990271,
  23043014786, 23042470483, 23041357366, 23039675416, 23037424591, 23034604825, 23031216026, 23027258079, 23022730804, 23017634035,
  23011967582, 23005731228, 22998924731, 22991547822, 22983600715, 22975084021, 22965997293, 22956340143, 22946112067, 22935312531,
  22923941062, 22911997066, 22899479920, 22886389523, 22872725184, 22858486183, 22843671765, 22828281143, 22812313497, 22795767972,
  22778643779, 22760939991, 22742655647, 22723789748, 22704341362, 22684309413, 22663692787, 22642490437, 22620701167, 22598324074,
  22575357986, 22551801574, 22527653466, 22502912242, 22477576436, 22451644654, 22425115332, 22397986854, 22370257552, 22341925705,
  22312989667, 22283447605, 22253297626, 22222537778, 22191166246, 22159181057, 22126579868, 22093360587, 22059520978, 22025058603,
  21989971189, 21954256126, 21917911024, 21880933075, 21843319611, 21805067811, 21766174750, 21726637426, 21686452715, 21645617361,
  21604128018, 21561981221, 21519173384, 21475700802, 21431559603, 21386745916, 21341255568, 21295084227, 21248227389, 21200680370,
  21152438288, 21103496060, 21053848377, 21003489698, 20952414225, 20900615953, 20848088493, 20794825133, 20740818809, 20686062070,
  20630547037, 20574265362, 20517208170, 20459366022, 20400728768, 20341285496, 20281024408, 20219932668, 20157996213, 20095199468,
  20031525000, 19966952992, 19901459602, 19835581848, 19769318024, 19702666399, 19635625233, 19568254365, 19500581041, 19432510840,
  19364041959, 19295168309, 19225892315, 19156212118, 19086125838, 19015631574, 18944723019, 18873402624, 18801668428, 18729518450,
  18656950688, 18583958596, 18510535545, 18436688577, 18362424819, 18287723660, 18212578241, 18137005109, 18060997373, 17984557572,
  17907707396, 17830411068, 17752661445, 17674461019, 17595817217, 17516717834, 17437160441, 17357142568, 17276661738, 17195715431,
  17114306202, 17032431501, 16950083576, 16867259770, 16783962670, 16700189589, 16615948446, 16531225860, 16446002843, 16360287335,
  16274076451, 16187460885, 16100266333, 16012573078, 15924378106, 15835678360, 15746470742, 15656752111, 15566519283, 15475769027,
  15384492166, 15292691283, 15200363007, 15107503917, 15014110543, 14920179361, 14825700606, 14730676846, 14635104396, 14538979527,
  14442298426, 14345050768, 14247239108, 14148859477, 14049907816, 13950380012, 13850271885, 13749579187, 13648297598, 13546415799,
  13443936258, 13340854432, 13237165697, 13132865348, 13027948598, 12922498349, 12816582972, 12710021124, 12602822411, 12494966549,
  12386448031, 12277276638, 12167431276, 12056906145, 11945790355, 11833982706, 11721477011, 11608266987, 11494346189, 11379708054,
  11264345897, 11148270007, 11031456214, 10913897388, 10795586204, 10676533207, 10556712709, 10436116910, 10314756509, 10192604558,
  10069710239, 9946026683, 9821525623, 9696198043, 9570034653, 9443025944, 9315183014, 9186474939, 9056891424, 8926421914,
  8795055515, 8662803523, 8529631908, 8395528798, 8260481988, 8124513201, 7987593270, 7849656793, 7710744298, 7570829291,
  7429874636, 7287906170, 7144863709, 7000782652, 6855588577, 6709302658, 6561896074, 6413347972, 6263642410, 6112755080,
  5960660468, 5807339640, 5652768920, 5496923765, 5339780404, 5181306478, 5021497897, 4860299273, 4697678716, 4533602602,
  4368035125, 4200938013, 4032271401, 3861991641, 3690053204, 3516406640, 3341010376, 3163792408, 2984690780, 2803638284,
  2620561194, 2435378584, 2248001753, 2058331815, 1866262818, 1671663190, 1474391370, 1274284487, 1071151933, 864769754,
  654864141, 441099734, 223048905, 0]

private def c172_out : List Nat :=
[0, 164896040, 329201323, 492915852, 656039628, 818572650, 980514914, 1141866416, 1302627149, 1462797103,
  1622376267, 1781364627, 1939762167, 2097568867, 2254784707, 2411409662, 2567443704, 2722886803, 2877738926, 3032000036,
  3185670093, 3338749053, 3491236868, 3643133487, 3794438854, 3945152910, 4095275590, 4244806826, 4393746543, 4542094664,
  4689851104, 4837015773, 4983588576, 5129569411, 5274958171, 5419754740, 5563958997, 5707570811, 5850590045, 5993016553,
  6134850178, 6276090773, 6416738200, 6556792330, 6696253040, 6835120220, 6973393769, 7111073595, 7248159614, 7384651749,
  7520549930, 7655854094, 7790564186, 7924680157, 8058201965, 8191129575, 8323462958, 8455202092, 8586346961, 8716897554,
  8846853867, 8976215901, 9104983663, 9233157166, 9360736427, 9487721469, 9614112320, 9739909012, 9865111585, 9989720082,
  10113734551, 10237155043, 10359981616, 10482214329, 10603853247, 10724898439, 10845349975, 10965207932, 11084472388, 11203143425,
  11321221129, 11438705588, 11555596893, 11671895138, 11787600421, 11902712842, 12017232503, 12131159508, 12244493964, 12357235982,
  12469385672, 12580943147, 12691908521, 12802281910, 12912063431, 13021253202, 13129851344, 13237857978, 13345273226, 13452097210,
  13558330054, 13663971882, 13769022818, 13873482988, 13977352516, 14080631527, 14183320146, 14285418498, 14386926708, 14487844899,
  14588173195, 14687911718, 14787060590, 14885619932, 14983589863, 15080970502, 15177761967, 15273964372, 15369577832, 15464602458,
  15559038361, 15652885649, 15746144427, 15838814802, 15930896884, 16022390778, 16113296588, 16203614414, 16293344352, 16382486494,
  16471040930, 16559007744, 16646387020, 16733178837, 16819383269, 16905000386, 16990030252, 17074472927, 17158328465, 17241596916,
  17324278323, 17406372723, 17487880149, 17568800627, 17649134176, 17728880809, 17808040534, 17886613350, 17964599252, 18041998228,
  18118810259, 18195035316, 18270673364, 18345724359, 18420188250, 18494064975, 18567354465, 18640056641, 18712171414, 18783698687,
  18854638352, 18924990291, 18994754375, 19063930466, 19132518415, 19200518060, 19267929227, 19334751732, 19400985376, 19466629949,
  19531685226, 19596150971, 19660026932, 19723312843, 19786008424, 19848113378, 19909627393, 19970550142, 20030881279, 20090620441,
  20149767248, 20208321301, 20266282181, 20323649449, 20380422647, 20436601295, 20492184890, 20547172906, 20601564794, 20655359978,
  20708557857, 20761157802, 20813159155, 20864561230, 20915363308, 20965564639, 21015164436, 21064161877, 21112556102, 21160346209,
  21207531253, 21254110243, 21300082139, 21345445848, 21390200220, 21434344042, 21477876035, 21520794845, 21563099036, 21604787078,
  21645857334, 21686308040, 21726140563, 21765356253, 21803956441, 21841942441, 21879315907, 21916078641, 21952231887, 21987776871,
  22022714776, 22057046792, 22090774091, 22123897829, 22156419142, 22188339125, 22219658879, 22250379488, 22280502018, 22310027517,
  22338956989, 22367291394, 22395031727, 22422179019, 22448734175, 22474698054, 22500071608, 22524855741, 22549051369, 22572659527,
  22595681037, 22618116674, 22639967223, 22661233509, 22681916279, 22702016263, 22721534173, 22740470700, 22758826519, 22776602315,
  22793798753, 22810416450, 22826456005, 22841918027, 22856803107, 22871111877, 22884844889, 22898002581, 22910585435, 22922593913,
  22934029001, 22944890666, 22955179344, 22964895448, 22974039373, 22982611492, 22990612159, 22998041707, 23004900448, 23011188639,
  23016906550, 23022054431, 23026632510, 23030640993, 23034080066, 23036949855, 23039250501, 23040982123, 23042144818, 23042738659,
  23042763660, 23042219849, 23041107231, 23039425787, 23037175475, 23034356228, 23030967955, 23027010541, 23022483805, 23017387581,
  23011721680, 23005485884, 22998679951, 22991303612, 22983357082, 22974840971, 22965754833, 22956098279, 22945870804, 22935071876,
  22923701020, 22911757644, 22899241124, 22886151358, 22872487657, 22858249299, 22843435530, 22828045563, 22812078578, 22795533720,
  22778410199, 22760707089, 22742423428, 22723558218, 22704110526, 22684079277, 22663463357, 22642261719, 22620473166, 22598096795,
  22575131434, 22551575755, 22527428385, 22502687904, 22477352846, 22451421818, 22424893255, 22397765541, 22370037009, 22341705937,
  22312770679, 22283229402, 22253080213, 22222321160, 22190950428, 22158966044, 22126365665, 22093147198, 22059308408, 22024846857,
  21989760272, 21954046042, 21917701778, 21880724672, 21843112056, 21804861109, 21765968905, 21726432443, 21686248598, 21645414115,
  21603925647, 21561779730, 21518972777, 21475501083, 21431360777, 21386547987, 21341058541, 21294888106, 21248032179, 21200486074,
  21152244911, 21103303606, 21053656851, 21003299103, 20952224566, 20900427234, 20847900718, 20794638306, 20740632934, 20685877151,
  20630363078, 20574082367, 20517026143, 20459184967, 20400548689, 20341106396, 20280846292, 20219755540, 20157820076, 20095024326,
  20031350857, 19966779851, 19901287468, 19835410720, 19769147903, 19702497285, 19635457126, 19568087265, 19500414948, 19432345753,
  19363877878, 19295005235, 19225730248, 19156051058, 19085965784, 19015472527, 18944564979, 18873245591, 18801512402, 18729363430,
  18656796674, 18583805589, 18510383545, 18436537584, 18362274833, 18287574681, 18212430269, 18136858144, 18060851415, 17984412621,
  17907563451, 17830268130, 17752519514, 17674320095, 17595677300, 17516578924, 17437022537, 17357005671, 17276525848, 17195580548,
  17114172326, 17032298632, 16949951713, 16867128913, 16783832820, 16700060745, 16615820609, 16531099029, 16445877019, 16360162517,
  16273952640, 16187338080, 16100144534, 16012452286, 15924258320, 15835559581, 15746352970, 15656635346, 15566403524, 15475654275,
  15384378420, 15292578544, 15200251275, 15107393192, 15014000824, 14920070649, 14825592900, 14730570147, 14634998704, 14538874841,
  14442194747, 14344948096, 14247137442, 14148758818, 14049808163, 13950281365, 13850174245, 13749482554, 13648201972, 13546321180,
  13443842646, 13340761827, 13237074099, 13132774757, 13027859014, 12922409771, 12816495401, 12709934559, 12602736853, 12494881997,
  12386364485, 12277194098, 12167349742, 12056825617, 11945710833, 11833904191, 11721399503, 11608190486, 11494270695, 11379633567,
  11264272417, 11148197534, 11031384748, 10913826928, 10795516750, 10676464760, 10556645269, 10436050477, 10314691083, 10192540138,
  10069646826, 9945964277, 9821464224, 9696137650, 9569975266, 9442967564, 9315125641, 9186418573, 9056836065, 8926367562,
  8795002169, 8662751183, 8529580575, 8395478472, 8260432668, 8124464888, 7987545963, 7849610492, 7710699003, 7570785003,
  7429831355, 7287863896, 7144822442, 7000742391, 6855549323, 6709264411, 6561858834, 6413311738, 6263607182, 6112720858,
  5960627253, 5807307431, 5652737717, 5496893569, 5339751215, 5181278295, 5021470720, 4860273102, 4697653552, 4533578444,
  4368011974, 4200915868, 4032250262, 3861971508, 3690034078, 3516388521, 3340993264, 3163776303, 2984675682, 2803624193,
  2620548110, 2435366507, 2247990683, 2058321751, 1866253760, 1671655139, 1474384325, 1274278448, 1071146900, 864765727,
  654861121, 441097721, 223047899, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 553 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 423 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 97794771 98552870 1000000 tailC_130_1024 423 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 278884066141 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    278884066141 * 758099 ^ 100 ≤ 1 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 553, (runPrimalTours 553 130 1024 100 (gsInitList180 553)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 553) (b := 130) (epsP := 1024) (s_sub_b := 423) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 97794771) (bp := 98552870) (p := 758099) (q := 1000000)
    (D := 1000000000) (A := 278884066141) (B := 1) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 553 169 44000 2 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 384) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 553 170 44000 4 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 383) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 553 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 382) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 553 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 381) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 553 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 381) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 553 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 553 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 553 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 553 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 553 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 553 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 553 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 553 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 164896017 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 553 W14_D_FIN W14_EPS_172 (runCone 553 w14OuterCone c172_out) = 164896017 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 164896017 D24 (1362232 * 1362232) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 553 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 553 553 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 553 553 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 553, (gsSchedUQ24_180 553 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 553 w14OuterStages = (runPrimalTours 553 172 W14_EPS_172 23 (runPrimalTours 553 171 W14_EPS_172 2 (runPrimalTours 553 170 W14_EPS_172 4 (runPrimalTours 553 169 W14_EPS_172 2 (runPrimalTours 553 130 W14_EPS_PRE 100 (gsInitList180 553)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 553 w14OuterStages = (runPrimalTours 553 172 44000 23 (runPrimalTours 553 171 44000 2 (runPrimalTours 553 170 44000 4 (runPrimalTours 553 169 44000 2 (runPrimalTours 553 130 1024 100 (gsInitList180 553)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 553, (runPrimalTours 553 169 44000 2 (runPrimalTours 553 130 1024 100 (gsInitList180 553))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h_stage0_le r hr
  have h2 : ∀ r ≤ 553, (runPrimalTours 553 170 44000 4 (runPrimalTours 553 169 44000 2 (runPrimalTours 553 130 1024 100 (gsInitList180 553)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  have h3 : ∀ r ≤ 553, (runPrimalTours 553 171 44000 2 (runPrimalTours 553 170 44000 4 (runPrimalTours 553 169 44000 2 (runPrimalTours 553 130 1024 100 (gsInitList180 553))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 553 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 553) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 553) (le_refl 553)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 553) (le_refl 553)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 164896017 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 553 W14_D_FIN W14_EPS_172
            (runCone 553 w14OuterCone (gsSchedUQ24_180 553 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 553 W14_D_FIN W14_EPS_172 (runCone 553 w14OuterCone c172_out) := hmono_n
      _ = 164896017 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((164896017 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1362232 * 1362232 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
