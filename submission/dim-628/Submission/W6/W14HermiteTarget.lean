import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 628` Hermite Multiplier (`gamma = 2623030 / 10000 = 262.303000`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x8 -> 171x2 -> 172x18` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `186881409` (`gamma_exact = 262.302915 <= 262.303000`).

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
def W14_GAMMA_NUM : Nat := 2623030
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 8 W14_EPS_172
  , .primal 171 2 W14_EPS_172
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
[0, 1583731776, 3162411776, 4736040000, 6304616448, 7868141120, 9426614016, 10980035136, 12528404480, 14071722048,
  15609987840, 17143201856, 18671364096, 20194474560, 21712533248, 23225540160, 24733495296, 26236398656, 27734250240, 29227050048,
  30714798080, 32197494336, 33675138816, 35147731520, 36615272448, 38077761600, 39535198976, 40987584576, 42434918400, 43877200448,
  45314430720, 46746609216, 48173735936, 49595810880, 51012834048, 52424805440, 53831725056, 55233592896, 56630408960, 58022173248,
  59408885760, 60790546496, 62167155456, 63538712640, 64905218048, 66266671680, 67623073536, 68974423616, 70320721920, 71661968448,
  72998163200, 74329306176, 75655397376, 76976436800, 78292424448, 79603360320, 80909244416, 82210076736, 83505857280, 84796586048,
  86082263040, 87362888256, 88638461696, 89908983360, 91174453248, 92434871360, 93690237696, 94940552256, 96185815040, 97426026048,
  98661185280, 99891292736, 101116348416, 102336352320, 103551304448, 104761204800, 105966053376, 107165850176, 108360595200, 109550288448,
  110734929920, 111914519616, 113089057536, 114258543680, 115422978048, 116582360640, 117736691456, 118885970496, 120030197760, 121169373248,
  122303496960, 123432568896, 124556589056, 125675557440, 126789474048, 127898338880, 129002151936, 130100913216, 131194622720, 132283280448,
  133366886400, 134445440576, 135518942976, 136587393600, 137650792448, 138709139520, 139762434816, 140810678336, 141853870080, 142892010048,
  143925098240, 144953134656, 145976119296, 146994052160, 148006933248, 149014762560, 150017540096, 151015265856, 152007939840, 152995562048,
  153978132480, 154955651136, 155928118016, 156895533120, 157857896448, 158815208000, 159767467776, 160714675776, 161656832000, 162593936448,
  163525989120, 164452990016, 165374939136, 166291836480, 167203682048, 168110475840, 169012217856, 169908908096, 170800546560, 171687133248,
  172568668160, 173445151296, 174316582656, 175182962240, 176044290048, 176900566080, 177751790336, 178597962816, 179439083520, 180275152448,
  181106169600, 181932134976, 182753048576, 183568910400, 184379720448, 185185478720, 185986185216, 186781839936, 187572442880, 188357994048,
  189138493440, 189913941056, 190684336896, 191449680960, 192209973248, 192965213760, 193715402496, 194460539456, 195200624640, 195935658048,
  196665639680, 197390569536, 198110447616, 198825273920, 199535048448, 200239771200, 200939442176, 201634061376, 202323628800, 203008144448,
  203687608320, 204362020416, 205031380736, 205695689280, 206354946048, 207009151040, 207658304256, 208302405696, 208941455360, 209575453248,
  210204399360, 210828293696, 211447136256, 212060927040, 212669666048, 213273353280, 213871988736, 214465572416, 215054104320, 215637584448,
  216216012800, 216789389376, 217357714176, 217920987200, 218479208448, 219032377920, 219580495616, 220123561536, 220661575680, 221194538048,
  221722448640, 222245307456, 222763114496, 223275869760, 223783573248, 224286224960, 224783824896, 225276373056, 225763869440, 226246314048,
  226723706880, 227196047936, 227663337216, 228125574720, 228582760448, 229034894400, 229481976576, 229924006976, 230360985600, 230792912448,
  231219787520, 231641610816, 232058382336, 232470102080, 232876770048, 233278386240, 233674950656, 234066463296, 234452924160, 234834333248,
  235210690560, 235581996096, 235948249856, 236309451840, 236665602048, 237016700480, 237362747136, 237703742016, 238039685120, 238370576448,
  238696416000, 239017203776, 239332939776, 239643624000, 239949256448, 240249837120, 240545366016, 240835843136, 241121268480, 241401642048,
  241676963840, 241947233856, 242212452096, 242472618560, 242727733248, 242977796160, 243222807296, 243462766656, 243697674240, 243927530048,
  244152334080, 244372086336, 244586786816, 244796435520, 245001032448, 245200577600, 245395070976, 245584512576, 245768902400, 245948240448,
  246122526720, 246291761216, 246455943936, 246615074880, 246769154048, 246918181440, 247062157056, 247201080896, 247334952960, 247463773248,
  247587541760, 247706258496, 247819923456, 247928536640, 248032098048, 248130607680, 248224065536, 248312471616, 248395825920, 248474128448,
  248547379200, 248615578176, 248678725376, 248736820800, 248789864448, 248837856320, 248880796416, 248918684736, 248951521280, 248979306048,
  249002039040, 249019720256, 249032349696, 249039927360, 249042453248, 249039927360, 249032349696, 249019720256, 249002039040, 248979306048,
  248951521280, 248918684736, 248880796416, 248837856320, 248789864448, 248736820800, 248678725376, 248615578176, 248547379200, 248474128448,
  248395825920, 248312471616, 248224065536, 248130607680, 248032098048, 247928536640, 247819923456, 247706258496, 247587541760, 247463773248,
  247334952960, 247201080896, 247062157056, 246918181440, 246769154048, 246615074880, 246455943936, 246291761216, 246122526720, 245948240448,
  245768902400, 245584512576, 245395070976, 245200577600, 245001032448, 244796435520, 244586786816, 244372086336, 244152334080, 243927530048,
  243697674240, 243462766656, 243222807296, 242977796160, 242727733248, 242472618560, 242212452096, 241947233856, 241676963840, 241401642048,
  241121268480, 240835843136, 240545366016, 240249837120, 239949256448, 239643624000, 239332939776, 239017203776, 238696416000, 238370576448,
  238039685120, 237703742016, 237362747136, 237016700480, 236665602048, 236309451840, 235948249856, 235581996096, 235210690560, 234834333248,
  234452924160, 234066463296, 233674950656, 233278386240, 232876770048, 232470102080, 232058382336, 231641610816, 231219787520, 230792912448,
  230360985600, 229924006976, 229481976576, 229034894400, 228582760448, 228125574720, 227663337216, 227196047936, 226723706880, 226246314048,
  225763869440, 225276373056, 224783824896, 224286224960, 223783573248, 223275869760, 222763114496, 222245307456, 221722448640, 221194538048,
  220661575680, 220123561536, 219580495616, 219032377920, 218479208448, 217920987200, 217357714176, 216789389376, 216216012800, 215637584448,
  215054104320, 214465572416, 213871988736, 213273353280, 212669666048, 212060927040, 211447136256, 210828293696, 210204399360, 209575453248,
  208941455360, 208302405696, 207658304256, 207009151040, 206354946048, 205695689280, 205031380736, 204362020416, 203687608320, 203008144448,
  202323628800, 201634061376, 200939442176, 200239771200, 199535048448, 198825273920, 198110447616, 197390569536, 196665639680, 195935658048,
  195200624640, 194460539456, 193715402496, 192965213760, 192209973248, 191449680960, 190684336896, 189913941056, 189138493440, 188357994048,
  187572442880, 186781839936, 185986185216, 185185478720, 184379720448, 183568910400, 182753048576, 181932134976, 181106169600, 180275152448,
  179439083520, 178597962816, 177751790336, 176900566080, 176044290048, 175182962240, 174316582656, 173445151296, 172568668160, 171687133248,
  170800546560, 169908908096, 169012217856, 168110475840, 167203682048, 166291836480, 165374939136, 164452990016, 163525989120, 162593936448,
  161656832000, 160714675776, 159767467776, 158815208000, 157857896448, 156895533120, 155928118016, 154955651136, 153978132480, 152995562048,
  152007939840, 151015265856, 150017540096, 149014762560, 148006933248, 146994052160, 145976119296, 144953134656, 143925098240, 142892010048,
  141853870080, 140810678336, 139762434816, 138709139520, 137650792448, 136587393600, 135518942976, 134445440576, 133366886400, 132283280448,
  131194622720, 130100913216, 129002151936, 127898338880, 126789474048, 125675557440, 124556589056, 123432568896, 122303496960, 121169373248,
  120030197760, 118885970496, 117736691456, 116582360640, 115422978048, 114258543680, 113089057536, 111914519616, 110734929920, 109550288448,
  108360595200, 107165850176, 105966053376, 104761204800, 103551304448, 102336352320, 101116348416, 99891292736, 98661185280, 97426026048,
  96185815040, 94940552256, 93690237696, 92434871360, 91174453248, 89908983360, 88638461696, 87362888256, 86082263040, 84796586048,
  83505857280, 82210076736, 80909244416, 79603360320, 78292424448, 76976436800, 75655397376, 74329306176, 72998163200, 71661968448,
  70320721920, 68974423616, 67623073536, 66266671680, 64905218048, 63538712640, 62167155456, 60790546496, 59408885760, 58022173248,
  56630408960, 55233592896, 53831725056, 52424805440, 51012834048, 49595810880, 48173735936, 46746609216, 45314430720, 43877200448,
  42434918400, 40987584576, 39535198976, 38077761600, 36615272448, 35147731520, 33675138816, 32197494336, 30714798080, 29227050048,
  27734250240, 26236398656, 24733495296, 23225540160, 21712533248, 20194474560, 18671364096, 17143201856, 15609987840, 14071722048,
  12528404480, 10980035136, 9426614016, 7868141120, 6304616448, 4736040000, 3162411776, 1583731776, 0]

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
[0, 226474068, 452228656, 677263761, 901579382, 1125175516, 1348052160, 1570209313, 1791646971, 2012365132,
  2232363793, 2451642951, 2670202602, 2888042744, 3105163374, 3321564488, 3537246084, 3752208158, 3966450706, 4179973726,
  4392777214, 4604861167, 4816225581, 5026870453, 5236795781, 5446001561, 5654487790, 5862254465, 6069301583, 6275629141,
  6481237137, 6686125568, 6890294432, 7093743726, 7296473448, 7498483597, 7699774170, 7900345166, 8100196584, 8299328422,
  8497740679, 8695433355, 8892406449, 9088659961, 9284193890, 9479008237, 9673103002, 9866478185, 10059133788, 10251069812,
  10442286258, 10632783128, 10822560424, 11011618148, 11199956303, 11387574892, 11574473917, 11760653382, 11946113291, 12130853648,
  12314874457, 12498175722, 12680757448, 12862619641, 13043762305, 13224185446, 13403889070, 13582873183, 13761137791, 13938682901,
  14115508519, 14291614653, 14467001309, 14641668495, 14815616218, 14988844486, 15161353306, 15333142686, 15504212635, 15674563160,
  15844194269, 16013105970, 16181298272, 16348771182, 16515524709, 16681558860, 16846873643, 17011469066, 17175345137, 17338501863,
  17500939251, 17662657308, 17823656041, 17983935456, 18143495558, 18302336353, 18460457846, 18617860042, 18774542944, 18930506555,
  19085750878, 19240275914, 19394081664, 19547168128, 19699535306, 19851183195, 20002111791, 20152321091, 20301811088, 20450581776,
  20598633146, 20745965187, 20892577888, 21038471235, 21183645213, 21328099805, 21471834994, 21614850761, 21757147087, 21898723951,
  22039581333, 22179719211, 22319137563, 22457836367, 22595815601, 22733075242, 22869615268, 23005435657, 23140536386, 23274917433,
  23408578777, 23541520396, 23673742270, 23805244380, 23936026705, 24066089227, 24195431929, 24324054793, 24451957804, 24579140946,
  24705604205, 24831347568, 24956371024, 25080674562, 25204258172, 25327121846, 25449265577, 25570689359, 25691393188, 25811377061,
  25930640976, 26049184932, 26167008931, 26284112976, 26400497070, 26516161219, 26631105430, 26745329712, 26858834075, 26971618531,
  27083683093, 27195027775, 27305652594, 27415557567, 27524742714, 27633208055, 27740953612, 27847979408, 27954285467, 28059871816,
  28164738481, 28268885491, 28372312875, 28475020664, 28577008889, 28678277583, 28778826780, 28878656514, 28977766820, 29076157735,
  29173829295, 29270781538, 29367014502, 29462528225, 29557322746, 29651398105, 29744754342, 29837391496, 29929309607, 30020508715,
  30110988860, 30200750082, 30289792420, 30378115913, 30465720599, 30552606516, 30638773701, 30724222190, 30808952019, 30892963222,
  30976255831, 31058829878, 31140685394, 31221822406, 31302240941, 31381941024, 31460922676, 31539185919, 31616730769, 31693557242,
  31769665350, 31845055102, 31919726505, 31993679560, 32066914267, 32139430621, 32211228613, 32282308229, 32352669452, 32422312259,
  32491236623, 32559442510, 32626929881, 32693698692, 32759748892, 32825080422, 32889693219, 32953587209, 33016762313, 33079218443,
  33140955501, 33201973382, 33262271969, 33321851136, 33380710746, 33438850650, 33496270686, 33552970680, 33608950443, 33664209772,
  33718748445, 33772566225, 33825662891, 33878038242, 33929692092, 33980624274, 34030834635, 34080323038, 34129089367, 34177133517,
  34224455397, 34271054931, 34316932057, 34362086726, 34406518903, 34450228566, 34493215704, 34535480320, 34577022428, 34617842052,
  34657939229, 34697314005, 34735966437, 34773896592, 34811104545, 34847590381, 34883354194, 34918396086, 34952716167, 34986314555,
  35019191374, 35051346756, 35082780839, 35113493768, 35143485694, 35172756772, 35201307163, 35229137033, 35256246552, 35282635894,
  35308305238, 35333254764, 35357484663, 35380995136, 35403786387, 35425858621, 35447212043, 35467846859, 35487763275, 35506961497,
  35525441731, 35543204186, 35560249070, 35576576588, 35592186945, 35607080341, 35621256974, 35634717038, 35647460725, 35659488223,
  35670799714, 35681395376, 35691275383, 35700439903, 35708889098, 35716623124, 35723642131, 35729946265, 35735535665, 35740410463,
  35744570780, 35748016731, 35750748419, 35752765940, 35754069378, 35754658808, 35754534293, 35753695884, 35752143621, 35749877532,
  35746897631, 35743203919, 35738796384, 35733675000, 35727839725, 35721290501, 35714027253, 35706049890, 35697358303, 35687952365,
  35677831930, 35666996833, 35655446887, 35643181885, 35630201598, 35616505774, 35602094139, 35586966391, 35571122206, 35554561231,
  35537283086, 35519287364, 35500573626, 35481141405, 35460990200, 35440119477, 35418528667, 35396217164, 35373184323, 35349429460,
  35324951848, 35299750715, 35273825245, 35247174572, 35219797779, 35191693895, 35162861892, 35133300680, 35103009106, 35071985947,
  35040229908, 35007739614, 34974513605, 34940550331, 34905848140, 34870405271, 34834219843, 34797289839, 34759613089, 34721187249,
  34682009764, 34642082758, 34601408398, 34559988732, 34517825646, 34474921074, 34431276911, 34386895736, 34341778767, 34295927831,
  34249344717, 34202031177, 34153988926, 34105219641, 34055724963, 34005506494, 33954565753, 33902904269, 33850523532, 33797424994,
  33743610070, 33689080137, 33633836486, 33577880418, 33521213195, 33463836041, 33405750142, 33346956595, 33287456508, 33227250950,
  33166340951, 33104727502, 33042411553, 32979394014, 32915675756, 32851257555, 32786140201, 32720324443, 32653810988, 32586600502,
  32518693609, 32450091565, 32380796144, 32310807711, 32240126701, 32168753390, 32096688011, 32023930869, 31950482105, 31876341814,
  31801510777, 31725988988, 31649776396, 31572872902, 31495278357, 31416992562, 31338015271, 31258346317, 31177985348, 31096931962,
  31015185702, 30932746197, 30849612880, 30765785129, 30681262410, 30596043984, 30510129498, 30423518241, 30336209289, 30248201656,
  30159494293, 30070086086, 29979976015, 29889162829, 29797645209, 29705421764, 29612491030, 29518851642, 29424501984, 29329440360,
  29233664995, 29137174293, 29039966448, 28942039163, 28843390472, 28744018219, 28643919981, 28543093552, 28441536279, 28339245803,
  28236219211, 28132453775, 28027946566, 27922694519, 27816694468, 27709943087, 27602436877, 27494172223, 27385145355, 27275352343,
  27164789106, 27053451344, 26941334761, 26828434667, 26714746164, 26600264133, 26484983220, 26368897818, 26252002058, 26134289780,
  26015754523, 25896389495, 25776187638, 25655141395, 25533242793, 25410483403, 25286854297, 25162345994, 25036948407, 24910650766,
  24783441574, 24655308413, 24526237877, 24396215415, 24265225130, 24133249536, 24000269192, 23866262254, 23731203811, 23595064167,
  23458448874, 23321365856, 23183801732, 23045737519, 22907181158, 22768129769, 22628674046, 22488639690, 22348106986, 22207072923,
  22065534447, 21923488464, 21780931835, 21637861379, 21494273869, 21350160130, 21205522750, 21060358361, 20914663545, 20768434836,
  20621668713, 20474355415, 20326497513, 20178091327, 20029133131, 19879619117, 19729538963, 19578895228, 19427683948, 19275901067,
  19123542477, 18970604003, 18817081401, 18662970356, 18508259553, 18352951465, 18197041554, 18040525202, 17883397708, 17725654291,
  17567377857, 17408636784, 17249249733, 17089226317, 16928546257, 16767204053, 16605209492, 16442541486, 16279194241, 16115256874,
  15950628193, 15785302017, 15619272070, 15452531915, 15285074996, 15116894635, 14948001130, 14778370319, 14607995080, 14436868096,
  14264999923, 14092364881, 13918955179, 13744781526, 13569816984, 13394110746, 13217615953, 13040304349, 12862166929, 12683194416,
  12503377313, 12322726730, 12141211755, 11958822108, 11775547247, 11591376293, 11406320556, 11220346023, 11033440838, 10845592812,
  10656823687, 10467104312, 10276369305, 10084659215, 9891947568, 9698197250, 9503434121, 9307598019, 9110724370, 8912738777,
  8713662442, 8513466573, 8312130347, 8109637855, 7905964823, 7701085773, 7494981809, 7287629296, 7079003734, 6869081399,
  6657829981, 6445245442, 6231272452, 6015879182, 5799032074, 5580695394, 5360830947, 5139398953, 4916355858, 4691656236,
  4465250748, 4237097947, 4007125971, 3775273020, 3541472066, 3305649588, 3067724896, 2827609564, 2585205031, 2340405737,
  2093080587, 1843088617, 1590267723, 1334428321, 1075347889, 812754767, 546317176, 275614651, 0]

private def eVec130 : List Nat :=
[0, 6889587, 13763775, 20622417, 27465369, 34292488, 41103629, 47898651, 54677412, 61439770,
  68185586, 74914720, 81627033, 88322386, 95000644, 101661668, 108305324, 114931476, 121539990, 128130733,
  134703571, 141258373, 147795007, 154313343, 160813251, 167294603, 173757270, 180201124, 186626040, 193031890,
  199418551, 205785898, 212133808, 218462157, 224770824, 231059687, 237328627, 243577524, 249806259, 256014714,
  262202772, 268370316, 274517232, 280643404, 286748718, 292833061, 298896322, 304938387, 310959147, 316958492,
  322936312, 328892500, 334826947, 340739547, 346630194, 352498783, 358345210, 364169372, 369971165, 375750488,
  381507241, 387241322, 392952632, 398641074, 404306549, 409948960, 415568211, 421164207, 426736854, 432286058,
  437811726, 443313766, 448792088, 454246600, 459677213, 465083838, 470466389, 475824776, 481158916, 486468721,
  491754107, 497014991, 502251290, 507462921, 512649803, 517811856, 522949000, 528061156, 533148246, 538210193,
  543246920, 548258352, 553244414, 558205032, 563140133, 568049644, 572933495, 577791613, 582623930, 587430376,
  592210883, 596965383, 601693810, 606396097, 611072180, 615721994, 620345476, 624942563, 629513193, 634057305,
  638574839, 643065735, 647529935, 651967380, 656378013, 660761778, 665118620, 669448483, 673751315, 678027060,
  682275669, 686497088, 690691267, 694858158, 698997709, 703109874, 707194605, 711251856, 715281581, 719283735,
  723258274, 727205156, 731124337, 735015777, 738879435, 742715270, 746523245, 750303322, 754055462, 757779630,
  761475790, 765143907, 768783948, 772395880, 775979670, 779535287, 783062701, 786561882, 790032802, 793475431,
  796889745, 800275715, 803633316, 806962525, 810263317, 813535669, 816779559, 819994966, 823181869, 826340249,
  829470086, 832571364, 835644063, 838688169, 841703666, 844690538, 847648772, 850578355, 853479274, 856351517,
  859195074, 862009935, 864796090, 867553531, 870282250, 872982241, 875653497, 878296012, 880909783, 883494805,
  886051076, 888578592, 891077352, 893547356, 895988604, 898401095, 900784831, 903139815, 905466049, 907763536,
  910032282, 912272290, 914483567, 916666119, 918819953, 920945076, 923041498, 925109227, 927148273, 929158647,
  931140360, 933093424, 935017851, 936913654, 938780848, 940619446, 942429464, 944210918, 945963825, 947688200,
  949384062, 951051430, 952690321, 954300756, 955882756, 957436339, 958961529, 960458347, 961926815, 963366957,
  964778796, 966162357, 967517665, 968844745, 970143622, 971414325, 972656879, 973871313, 975057655, 976215933,
  977346177, 978448417, 979522682, 980569005, 981587416, 982577948, 983540632, 984475502, 985382591, 986261933,
  987113563, 987937515, 988733825, 989502531, 990243671, 990957284, 991643409, 992302089, 992933366, 993537282,
  994113883, 994663212, 995185317, 995680244, 996148041, 996588756, 997002439, 997389141, 997748913, 998081806,
  998387874, 998667170, 998919749, 999145665, 999344975, 999517735, 999664002, 999783835, 999877291, 999944431,
  999985314, 1000000000, 999988551, 999951029, 999887497, 999798016, 999682651, 999541465, 999374525, 999181893,
  998963637, 998719823, 998450517, 998155786, 997835698, 997490322, 997119726, 996723978, 996303149, 995857308,
  995386526, 994890873, 994370420, 993825239, 993255401, 992660980, 992042047, 991398674, 990730937, 990038907,
  989322659, 988582267, 987817805, 987029348, 986216971, 985380750, 984520759, 983637075, 982729773, 981798930,
  980844622, 979866926, 978865919, 977841678, 976794280, 975723802, 974630323, 973513919, 972374670, 971212652,
  970027946, 968820628, 967590777, 966338473, 965063793, 963766817, 962447624, 961106294, 959742904, 958357535,
  956950266, 955521176, 954070346, 952597854, 951103781, 949588206, 948051208, 946492869, 944913267, 943312483,
  941690596, 940047687, 938383835, 936699121, 934993624, 933267425, 931520604, 929753240, 927965413, 926157204,
  924328693, 922479959, 920611082, 918722142, 916813220, 914884394, 912935745, 910967352, 908979295, 906971654,
  904944508, 902897936, 900832018, 898746834, 896642462, 894518981, 892376472, 890215012, 888034681, 885835557,
  883617720, 881381313, 879126479, 876853360, 874562096, 872252827, 869925692, 867580827, 865218370, 862838456,
  860441218, 858026791, 855595306, 853146895, 850681687, 848199813, 845701400, 843186575, 840655465, 838108195,
  835544890, 832965672, 830370664, 827759987, 825133763, 822492110, 819835147, 817162993, 814475764, 811773575,
  809056542, 806324780, 803578401, 800817518, 798042242, 795252685, 792448955, 789631163, 786799416, 783953821,
  781094486, 778221515, 775335014, 772435087, 769521836, 766595366, 763655776, 760703169, 757737644, 754759300,
  751768237, 748764552, 745748342, 742719704, 739678732, 736625523, 733560170, 730482766, 727393405, 724292178,
  721179176, 718054490, 714918211, 711770426, 708611225, 705440696, 702258925, 699065999, 695862004, 692647025,
  689421147, 686184453, 682937027, 679678950, 676410306, 673131175, 669841638, 666541775, 663231665, 659911388,
  656581021, 653240643, 649890329, 646530157, 643160203, 639780541, 636391246, 632992393, 629584054, 626166304,
  622739214, 619302856, 615857301, 612402621, 608938885, 605466163, 601984524, 598494037, 594994770, 591486790,
  587970164, 584444959, 580911241, 577369076, 573818528, 570259661, 566692541, 563117229, 559533790, 555942286,
  552342779, 548735330, 545120001, 541496851, 537865943, 534227334, 530581084, 526927252, 523265896, 519597075,
  515920845, 512237264, 508546388, 504848274, 501142976, 497430550, 493711052, 489984535, 486251053, 482510661,
  478770269, 475029877, 471289485, 467549093, 463808701, 460068309, 456327917, 452587525, 448847133, 445106741,
  441366349, 437625957, 433885565, 430145173, 426404781, 422664389, 418923997, 415183605, 411443213, 407702821,
  403962429, 400222037, 396481645, 392741253, 389000861, 385260469, 381520077, 377779685, 374039293, 370298901,
  366558509, 362818117, 359077725, 355337333, 351596941, 347856549, 344116156, 340375763, 336635370, 332894977,
  329154584, 325414191, 321673798, 317933405, 314193012, 310452619, 306712226, 302971833, 299231440, 295491047,
  291750654, 288010261, 284269868, 280529475, 276789082, 273048689, 269308296, 265567903, 261827510, 258087117,
  254346724, 250606331, 246865938, 243125545, 239385152, 235644759, 231904366, 228163973, 224423580, 220683187,
  216942794, 213202401, 209462008, 205721615, 201981222, 198240829, 194500436, 190760043, 187019650, 183279257,
  179538864, 175798471, 172058078, 168317685, 164577292, 160836899, 157096506, 153356113, 149615720, 145875327,
  142134934, 138394541, 134654148, 130913755, 127173362, 123432969, 119692576, 115952183, 112211790, 108471397,
  104731004, 100990611, 97250218, 93509825, 89769432, 86029039, 82288646, 78548253, 74807860, 71067467,
  67327074, 63586681, 59846288, 56105895, 52365502, 48625109, 44884716, 41144323, 37403930, 33663537,
  29923144, 26182751, 22442358, 18701965, 14961572, 11221179, 7480786, 3740393, 0]

private def u130 : List Nat :=
[0, 226474069, 452228657, 677263762, 901579383, 1125175517, 1348052161, 1570209314, 1791646972, 2012365133,
  2232363794, 2451642952, 2670202603, 2888042745, 3105163375, 3321564489, 3537246085, 3752208159, 3966450707, 4179973727,
  4392777215, 4604861168, 4816225582, 5026870454, 5236795782, 5446001562, 5654487791, 5862254466, 6069301584, 6275629142,
  6481237138, 6686125569, 6890294433, 7093743727, 7296473449, 7498483598, 7699774171, 7900345167, 8100196585, 8299328423,
  8497740680, 8695433356, 8892406450, 9088659962, 9284193891, 9479008238, 9673103003, 9866478186, 10059133789, 10251069813,
  10442286259, 10632783129, 10822560426, 11011618150, 11199956305, 11387574894, 11574473919, 11760653384, 11946113293, 12130853650,
  12314874459, 12498175724, 12680757450, 12862619643, 13043762307, 13224185448, 13403889072, 13582873185, 13761137793, 13938682903,
  14115508521, 14291614655, 14467001311, 14641668497, 14815616220, 14988844488, 15161353308, 15333142688, 15504212637, 15674563162,
  15844194271, 16013105972, 16181298274, 16348771184, 16515524711, 16681558862, 16846873645, 17011469068, 17175345139, 17338501865,
  17500939253, 17662657310, 17823656043, 17983935458, 18143495560, 18302336355, 18460457848, 18617860044, 18774542946, 18930506557,
  19085750880, 19240275916, 19394081666, 19547168130, 19699535308, 19851183197, 20002111793, 20152321093, 20301811090, 20450581778,
  20598633148, 20745965189, 20892577890, 21038471237, 21183645215, 21328099807, 21471834996, 21614850764, 21757147090, 21898723954,
  22039581336, 22179719214, 22319137566, 22457836370, 22595815604, 22733075245, 22869615271, 23005435660, 23140536389, 23274917436,
  23408578780, 23541520399, 23673742273, 23805244383, 23936026708, 24066089230, 24195431932, 24324054796, 24451957807, 24579140949,
  24705604208, 24831347571, 24956371027, 25080674565, 25204258175, 25327121849, 25449265580, 25570689362, 25691393191, 25811377064,
  25930640979, 26049184935, 26167008934, 26284112979, 26400497073, 26516161222, 26631105433, 26745329715, 26858834078, 26971618534,
  27083683096, 27195027778, 27305652597, 27415557570, 27524742717, 27633208058, 27740953615, 27847979411, 27954285470, 28059871819,
  28164738484, 28268885494, 28372312878, 28475020667, 28577008892, 28678277586, 28778826783, 28878656517, 28977766823, 29076157738,
  29173829298, 29270781541, 29367014505, 29462528228, 29557322749, 29651398108, 29744754345, 29837391499, 29929309610, 30020508718,
  30110988863, 30200750085, 30289792423, 30378115916, 30465720602, 30552606519, 30638773704, 30724222193, 30808952022, 30892963225,
  30976255834, 31058829881, 31140685397, 31221822409, 31302240944, 31381941027, 31460922679, 31539185922, 31616730772, 31693557245,
  31769665353, 31845055105, 31919726508, 31993679563, 32066914270, 32139430624, 32211228616, 32282308232, 32352669455, 32422312262,
  32491236626, 32559442513, 32626929884, 32693698695, 32759748895, 32825080425, 32889693222, 32953587212, 33016762316, 33079218446,
  33140955504, 33201973385, 33262271972, 33321851139, 33380710749, 33438850653, 33496270689, 33552970683, 33608950446, 33664209775,
  33718748448, 33772566228, 33825662894, 33878038245, 33929692095, 33980624277, 34030834638, 34080323041, 34129089370, 34177133520,
  34224455400, 34271054934, 34316932060, 34362086729, 34406518906, 34450228569, 34493215707, 34535480323, 34577022431, 34617842055,
  34657939232, 34697314008, 34735966440, 34773896595, 34811104548, 34847590384, 34883354197, 34918396089, 34952716170, 34986314558,
  35019191377, 35051346759, 35082780842, 35113493771, 35143485697, 35172756775, 35201307166, 35229137036, 35256246555, 35282635897,
  35308305241, 35333254767, 35357484666, 35380995139, 35403786390, 35425858624, 35447212046, 35467846862, 35487763278, 35506961500,
  35525441734, 35543204189, 35560249073, 35576576591, 35592186948, 35607080344, 35621256977, 35634717041, 35647460728, 35659488226,
  35670799717, 35681395379, 35691275386, 35700439906, 35708889101, 35716623127, 35723642134, 35729946268, 35735535668, 35740410466,
  35744570783, 35748016734, 35750748422, 35752765943, 35754069381, 35754658811, 35754534296, 35753695887, 35752143624, 35749877535,
  35746897634, 35743203922, 35738796387, 35733675003, 35727839728, 35721290504, 35714027256, 35706049893, 35697358306, 35687952368,
  35677831933, 35666996836, 35655446890, 35643181888, 35630201601, 35616505777, 35602094142, 35586966394, 35571122209, 35554561234,
  35537283089, 35519287367, 35500573629, 35481141408, 35460990203, 35440119480, 35418528670, 35396217167, 35373184326, 35349429463,
  35324951851, 35299750718, 35273825248, 35247174575, 35219797782, 35191693898, 35162861895, 35133300683, 35103009109, 35071985950,
  35040229911, 35007739617, 34974513608, 34940550334, 34905848143, 34870405274, 34834219846, 34797289842, 34759613092, 34721187252,
  34682009767, 34642082761, 34601408401, 34559988735, 34517825649, 34474921077, 34431276914, 34386895739, 34341778770, 34295927834,
  34249344720, 34202031180, 34153988929, 34105219644, 34055724966, 34005506497, 33954565756, 33902904272, 33850523535, 33797424997,
  33743610073, 33689080140, 33633836489, 33577880421, 33521213198, 33463836044, 33405750145, 33346956598, 33287456511, 33227250953,
  33166340954, 33104727505, 33042411556, 32979394017, 32915675759, 32851257558, 32786140204, 32720324446, 32653810991, 32586600505,
  32518693612, 32450091568, 32380796147, 32310807714, 32240126704, 32168753393, 32096688014, 32023930872, 31950482108, 31876341817,
  31801510780, 31725988991, 31649776399, 31572872905, 31495278360, 31416992565, 31338015274, 31258346320, 31177985351, 31096931965,
  31015185705, 30932746200, 30849612883, 30765785132, 30681262413, 30596043987, 30510129501, 30423518244, 30336209292, 30248201659,
  30159494296, 30070086089, 29979976018, 29889162832, 29797645212, 29705421767, 29612491033, 29518851644, 29424501986, 29329440362,
  29233664997, 29137174295, 29039966450, 28942039165, 28843390474, 28744018221, 28643919983, 28543093554, 28441536281, 28339245805,
  28236219213, 28132453777, 28027946568, 27922694521, 27816694470, 27709943089, 27602436879, 27494172225, 27385145357, 27275352345,
  27164789108, 27053451346, 26941334763, 26828434669, 26714746166, 26600264135, 26484983222, 26368897820, 26252002060, 26134289782,
  26015754525, 25896389497, 25776187640, 25655141397, 25533242795, 25410483405, 25286854299, 25162345996, 25036948409, 24910650768,
  24783441576, 24655308415, 24526237879, 24396215417, 24265225132, 24133249538, 24000269194, 23866262256, 23731203813, 23595064169,
  23458448876, 23321365858, 23183801734, 23045737521, 22907181160, 22768129771, 22628674048, 22488639692, 22348106988, 22207072925,
  22065534449, 21923488466, 21780931837, 21637861381, 21494273871, 21350160132, 21205522752, 21060358363, 20914663547, 20768434838,
  20621668715, 20474355417, 20326497515, 20178091329, 20029133133, 19879619119, 19729538965, 19578895230, 19427683950, 19275901069,
  19123542479, 18970604005, 18817081403, 18662970358, 18508259555, 18352951467, 18197041556, 18040525204, 17883397710, 17725654292,
  17567377858, 17408636785, 17249249734, 17089226318, 16928546258, 16767204054, 16605209493, 16442541487, 16279194242, 16115256875,
  15950628194, 15785302018, 15619272071, 15452531916, 15285074997, 15116894636, 14948001131, 14778370320, 14607995081, 14436868097,
  14264999924, 14092364882, 13918955180, 13744781527, 13569816985, 13394110747, 13217615954, 13040304350, 12862166930, 12683194417,
  12503377314, 12322726731, 12141211756, 11958822109, 11775547248, 11591376294, 11406320557, 11220346024, 11033440839, 10845592813,
  10656823688, 10467104313, 10276369306, 10084659216, 9891947569, 9698197251, 9503434122, 9307598020, 9110724371, 8912738778,
  8713662443, 8513466574, 8312130348, 8109637856, 7905964824, 7701085774, 7494981810, 7287629297, 7079003735, 6869081400,
  6657829982, 6445245443, 6231272453, 6015879183, 5799032075, 5580695395, 5360830948, 5139398954, 4916355859, 4691656237,
  4465250749, 4237097948, 4007125972, 3775273021, 3541472067, 3305649589, 3067724897, 2827609565, 2585205032, 2340405738,
  2093080588, 1843088618, 1590267724, 1334428322, 1075347890, 812754768, 546317177, 275614652, 0]

private def c170_out : List Nat :=
[0, 191078360, 381551762, 571420158, 760683500, 949341742, 1137394838, 1324842744, 1511685417, 1697922814,
  1883554895, 2068581620, 2253002950, 2436818846, 2620029273, 2802634194, 2984633575, 3166027383, 3346815585, 3526998149,
  3706575045, 3885546244, 4063911718, 4241671439, 4418825381, 4595373519, 4771315828, 4946652285, 5121382868, 5295507556,
  5469026328, 5641939164, 5814246046, 5985946956, 6157041877, 6327530794, 6497413691, 6666690555, 6835361371, 7003426128,
  7170884813, 7337737416, 7503983926, 7669624333, 7834658629, 7999086806, 8162908855, 8326124770, 8488734545, 8650738173,
  8812135649, 8972926968, 9133112125, 9292691116, 9451663937, 9610030584, 9767791054, 9924945344, 10081493451, 10237435373,
  10392771106, 10547500648, 10701623997, 10855141149, 11008052102, 11160356853, 11312055399, 11463147737, 11613633863, 11763513773,
  11912787463, 12061454928, 12209516162, 12356971160, 12503819915, 12650062420, 12795698667, 12940728647, 13085152350, 13228969765,
  13372180881, 13514785684, 13656784161, 13798176296, 13938962072, 14079141471, 14218714474, 14357681059, 14496041203, 14633794881,
  14770942066, 14907482729, 15043416840, 15178744366, 15313465271, 15447579517, 15581087064, 15713987869, 15846281886, 15977969066,
  16109049357, 16239522705, 16369389051, 16498648332, 16627300483, 16755345435, 16882783114, 17009613442, 17135836337, 17261451712,
  17386459475, 17510859528, 17634651770, 17757836092, 17880412380, 18002380513, 18123740365, 18244491800, 18364634677, 18484168846,
  18603094148, 18721410415, 18839117488, 18956215219, 19072703469, 19188582114, 19303851036, 19418510128, 19532559291, 19645998433,
  19758827471, 19871046330, 19982654943, 20093653251, 20204041201, 20313818749, 20422985858, 20531542498, 20639488645, 20746824282,
  20853549399, 20959663993, 21065168066, 21170061627, 21274344690, 21378017276, 21481079411, 21583531128, 21685372465, 21786603466,
  21887224179, 21987234658, 22086634961, 22185425150, 22283605293, 22381175462, 22478135732, 22574486183, 22670226899, 22765357968,
  22859879481, 22953791533, 23047094223, 23139787653, 23231871928, 23323347156, 23414213448, 23504470918, 23594119684, 23683159865,
  23771591582, 23859414959, 23946630121, 24033237196, 24119236313, 24204627603, 24289411199, 24373587235, 24457155847, 24540117170,
  24622471343, 24704218503, 24785358790, 24865892343, 24945819303, 25025139810, 25103854005, 25181962028, 25259464020, 25336360121,
  25412650472, 25488335211, 25563414478, 25637888411, 25711757147, 25785020822, 25857679571, 25929733527, 26001182822, 26072027587,
  26142267950, 26211904037, 26280935976, 26349363899, 26417187933, 26484408203, 26551024831, 26617037935, 26682447631, 26747254031,
  26811457242, 26875057371, 26938054520, 27000448788, 27062240267, 27123429046, 27184015209, 27243998834, 27303379994, 27362158757,
  27420335186, 27477909337, 27534881260, 27591251001, 27647018597, 27702184080, 27756747475, 27810708802, 27864068074, 27916825297,
  27968980468, 28020533577, 28071484606, 28121833528, 28171580308, 28220724901, 28269267254, 28317207303, 28364544977, 28411280193,
  28457412858, 28502942869, 28547870112, 28592194464, 28635915787, 28679033933, 28721548742, 28763460041, 28804767643, 28845471349,
  28885570947, 28925066209, 28963956893, 29002242743, 29039923486, 29076998833, 29113468480, 29149332105, 29184589368, 29219239911,
  29253283357, 29286719310, 29319547353, 29351767048, 29383377937, 29414379538, 29444771346, 29474552831, 29503723437, 29532282582,
  29560229656, 29587564020, 29614285004, 29640391907, 29665883995, 29690760498, 29715020609, 29738663482, 29761688229, 29784093918,
  29805879570, 29827044157, 29847586595, 29867505743, 29886800396, 29905469281, 29923511049, 29940924266, 29957707404, 29973858826,
  29989376762, 30004262658, 30018517941, 30032144380, 30045143895, 30057517840, 30069267549, 30080394313, 30090899430, 30100784179,
  30110049820, 30118697595, 30126728702, 30134144346, 30140945713, 30147133970, 30152710267, 30157675707, 30162031348, 30165778284,
  30168917644, 30171450429, 30173377593, 30174700183, 30175419199, 30175535650, 30175050666, 30173965161, 30172280001, 30169996061,
  30167114256, 30163635422, 30159560378, 30154889921, 30149624831, 30143765868, 30137313802, 30130269383, 30122633313, 30114406272,
  30105588953, 30096182028, 30086186212, 30075602136, 30064430318, 30052671318, 30040325676, 30027394462, 30013877715, 29999775946,
  29985089645, 29969819281, 29953965302, 29937528135, 29920508186, 29902905840, 29884721424, 29865955281, 29846607729, 29826679067,
  29806169570, 29785079491, 29763409024, 29741158377, 29718327735, 29694917261, 29670927093, 29646357309, 29621208001, 29595479236,
  29569171059, 29542283488, 29514816518, 29486770119, 29458144235, 29428938744, 29399153539, 29368788488, 29337843431, 29306318183,
  29274212530, 29241526749, 29208261516, 29174416436, 29139991174, 29104985278, 29069398265, 29033229713, 28996479078, 28959145785,
  28921229788, 28882730444, 28843647079, 28803978985, 28763725421, 28722885611, 28681458744, 28639444075, 28596840722, 28553647764,
  28509864245, 28465489274, 28420521816, 28374960796, 28328805207, 28282053891, 28234705985, 28186760356, 28138215711, 28089070712,
  28039323974, 27988974064, 27938019623, 27886459118, 27834290964, 27781513524, 27728125106, 27674124095, 27619508685, 27564277010,
  27508427145, 27451957302, 27394865533, 27337149518, 27278807186, 27219836325, 27160234517, 27099999509, 27039128709, 26977619747,
  26915469830, 26852676305, 26789236367, 26725147103, 26660405523, 26595008514, 26528952829, 26462235130, 26394851959, 26326799733,
  26258074752, 26188673146, 26118591045, 26047824274, 25976368497, 25904219205, 25831371704, 25757821104, 25683562308, 25608589993,
  25532898600, 25456482310, 25379335095, 25301450539, 25222821898, 25143442074, 25063303576, 24982398482, 24900718394, 24818254382,
  24734996945, 24650935864, 24566060147, 24480357910, 24393816217, 24306420890, 24218156225, 24129004636, 24038946126, 23947956630,
  23856579333, 23764812495, 23672715955, 23580316959, 23487521086, 23394326533, 23300727211, 23206725545, 23112319676, 23017507724,
  22922287788, 22826653561, 22730607494, 22634147626, 22537271976, 22439978542, 22342260778, 22244112055, 22145539415, 22046549985,
  21947123154, 21847252063, 21746953259, 21646219851, 21545054378, 21443478529, 21341456529, 21238981234, 21136055136, 21032685662,
  20928860607, 20824577541, 20719833996, 20614627494, 20508955515, 20402820614, 20296220241, 20189146643, 20081597164, 19973574392,
  19865075638, 19756108823, 19646660565, 19536711876, 19426270695, 19315334139, 19203992901, 19092072677, 18979653750, 18866733105,
  18753307687, 18639374397, 18524930094, 18409971593, 18294495665, 18178493131, 18061966576, 17944912628, 17827327866, 17709208820,
  17590551966, 17471347538, 17351598106, 17231299984, 17110449443, 16989042670, 16867069340, 16744532008, 16621426705, 16497749371,
  16373495894, 16248662095, 16123243725, 15997236464, 15870628993, 15743423780, 15615616282, 15487201875, 15358175854, 15228533432,
  15098357510, 14967716461, 14836428941, 14704504556, 14571923021, 14438678830, 14304781765, 14170210730, 14034959926, 13899118463,
  13762585142, 13625353775, 13487418079, 13348771609, 13209407802, 13069319973, 12928518411, 12786978946, 12644694447, 12501657590,
  12357878921, 12213332751, 12068011280, 11921925207, 11775047584, 11627427593, 11479018365, 11329791633, 11179738380, 11028849317,
  10877114936, 10724546334, 10571112587, 10416803400, 10261608218, 10105516147, 9948538483, 9790641196, 9631812414, 9472039931,
  9311345472, 9149699868, 8987037718, 8823399550, 8658758871, 8493078544, 8326384406, 8158616273, 7989809544, 7819889797,
  7648878206, 7476745950, 7303472176, 7129040941, 6953427938, 6776607654, 6598561153, 6419264760, 6238693933, 6056824900,
  5873625301, 5689091047, 5503166751, 5315820522, 5127018736, 4936725587, 4744902803, 4551510518, 4356505085, 4159840976,
  3961468740, 3761346804, 3559403164, 3355575864, 3149797696, 2941994934, 2732086652, 2519984149, 2305588538, 2088793869,
  1869468569, 1647471076, 1422638521, 1194780294, 963672443, 729041158, 490551079, 247774578, 0]

private def c171_out : List Nat :=
[0, 189325079, 378050914, 566177478, 753704743, 940632682, 1126961271, 1312690485, 1497820300, 1682350694,
  1866281644, 2049613130, 2232345132, 2414477631, 2596010609, 2776944048, 2957277932, 3137012245, 3316146973, 3494682101,
  3672617617, 3849953509, 4026689765, 4202826375, 4378363329, 4553300618, 4727638234, 4901376170, 5074514419, 5247052975,
  5418991834, 5590330991, 5761070442, 5931210184, 6100750216, 6269690535, 6438031141, 6605772034, 6772913213, 6939454680,
  7105396437, 7270738485, 7435480827, 7599623466, 7763166406, 7926109650, 8088453203, 8250197070, 8411341255, 8571885764,
  8731830602, 8891175775, 9049921289, 9208067150, 9365613364, 9522559938, 9678906877, 9834654188, 9989801877, 10144349950,
  10298298414, 10451647273, 10604396534, 10756546202, 10908096281, 11059046776, 11209397692, 11359149031, 11508300797, 11656852992,
  11804805618, 11952158676, 12098912167, 12245066089, 12390620442, 12535575222, 12679930427, 12823686051, 12966842089, 13109398534,
  13251355378, 13392712610, 13533470220, 13673628194, 13813186518, 13952145176, 14090504150, 14228263419, 14365422962, 14501982755,
  14637942771, 14773302982, 14908063356, 15042223860, 15175784458, 15308745111, 15441105776, 15572866409, 15704026962, 15834587383,
  15964547617, 16093907605, 16222667286, 16350826592, 16478385454, 16605343796, 16731701540, 16857458601, 16982614890, 17107170313,
  17231124770, 17354478155, 17477230357, 17599381258, 17720930733, 17841878650, 17962224870, 18081969245, 18201111618, 18319651824,
  18437589706, 18554925116, 18671657918, 18787787988, 18903315209, 19018239474, 19132560683, 19246278745, 19359393575, 19471905098,
  19583813245, 19695117954, 19805819172, 19915916852, 20025410954, 20134301445, 20242588298, 20350271493, 20457351016, 20563826859,
  20669699021, 20774967506, 20879632323, 20983693488, 21087151023, 21190004954, 21292255315, 21393902142, 21494945478, 21595385370,
  21695221869, 21794455032, 21893084918, 21991111592, 22088535123, 22185355582, 22281573046, 22377187594, 22472199310, 22566608280,
  22660414594, 22753618346, 22846219632, 22938218550, 23029615203, 23120409694, 23210602133, 23300192628, 23389181291, 23477568236,
  23565353577, 23652537432, 23739119920, 23825101162, 23910481279, 23995260395, 24079438634, 24163016121, 24245992983, 24328369347,
  24410145340, 24491321091, 24571896728, 24651872380, 24731248176, 24810024245, 24888200715, 24965777715, 25042755372, 25119133813,
  25194913165, 25270093554, 25344675105, 25418657941, 25492042184, 25564827955, 25637015374, 25708604557, 25779595621, 25849988679,
  25919783846, 25988981239, 26057580974, 26125583162, 26192987912, 26259795330, 26326005517, 26391618572, 26456634589, 26521053662,
  26584875880, 26648101327, 26710730083, 26772762224, 26834197819, 26895036934, 26955279628, 27014925957, 27073975969, 27132429707,
  27190287208, 27247548504, 27304213620, 27360282574, 27415755378, 27470632039, 27524912556, 27578596922, 27631685122, 27684177132,
  27736072921, 27787372449, 27838075668, 27888182521, 27937692941, 27986606853, 28034924172, 28082644802, 28129768639, 28176295566,
  28222225458, 28267558179, 28312293579, 28356431498, 28399971764, 28442914192, 28485258584, 28527004728, 28568152401, 28608701363,
  28648651362, 28688002129, 28726753381, 28764904819, 28802456128, 28839406975, 28875757009, 28911505862, 28946653148, 28981198459,
  29015141370, 29048481434, 29081218182, 29113351124, 29144879745, 29175803507, 29206121846, 29235834171, 29264939865, 29293438281,
  29321328743, 29348610542, 29375282937, 29401345153, 29426796376, 29451635755, 29475862396, 29499475364, 29522473675, 29544856296,
  29566622142, 29587770068, 29608298869, 29628207270, 29647493922, 29666157391, 29684196151, 29701608568, 29718392876, 29734550491,
  29750082811, 29764991213, 29779277419, 29792943298, 29805990157, 29818419284, 29830231925, 29841429332, 29852012740, 29861983364,
  29871342402, 29880091007, 29888230341, 29895761547, 29902685750, 29909004056, 29914717528, 29919827182, 29924334070, 29928239279,
  29931543771, 29934248460, 29936354353, 29937862410, 29938773600, 29939089014, 29938809527, 29937935967, 29936469171, 29934410017,
  29931759304, 29928517813, 29924686306, 29920265526, 29915256197, 29909659053, 29903474810, 29896704135, 29889347673, 29881406082,
  29872880001, 29863770111, 29854077010, 29843801182, 29832943155, 29821503437, 29809483063, 29796882042, 29783700854, 29769939958,
  29755599792, 29740680773, 29725183298, 29709107743, 29692454462, 29675223755, 29657415934, 29639031289, 29620070090, 29600532584,
  29580418996, 29559729492, 29538464254, 29516623439, 29494207184, 29471215600, 29447648739, 29423506666, 29398789424, 29373497031,
  29347629482, 29321186746, 29294168769, 29266575470, 29238406704, 29209662341, 29180342225, 29150446173, 29119973977, 29088925401,
  29057300697, 29025100513, 28992324434, 28958972104, 28925043049, 28890536767, 28855452816, 28819790632, 28783549622, 28746729717,
  28709330255, 28671350544, 28632789859, 28593647440, 28553922494, 28513614194, 28472721778, 28431244346, 28389180962, 28346530653,
  28303292513, 28259465492, 28215048499, 28170040514, 28124440363, 28078247168, 28031459782, 27984076899, 27936097167, 27887519190,
  27838341522, 27788562792, 27738181456, 27687195918, 27635604530, 27583405590, 27530597472, 27477178361, 27423146382, 27368499601,
  27313236222, 27257354288, 27200851471, 27143725695, 27085974740, 27027596182, 26968587763, 26908946886, 26848671175, 26787757834,
  26726204207, 26664007485, 26601164753, 26537673020, 26473529170, 26408729957, 26343272042, 26277151968, 26210366155, 26142910904,
  26074782349, 26005976622, 25936489554, 25866316815, 25795453902, 25723896130, 25651638617, 25578676277, 25505003798, 25430615633,
  25355505978, 25279668820, 25203097761, 25125786076, 25047726689, 24968912132, 24889334508, 24808985448, 24727856053, 24645936857,
  24563217680, 24479687573, 24395334700, 24310146177, 24224107888, 24137204198, 24049417601, 23960728193, 23871112026, 23781109789,
  23690719752, 23599940173, 23508830892, 23417419155, 23325610541, 23233403247, 23140791184, 23047776777, 22954358167, 22860533474,
  22766300797, 22671653829, 22576595021, 22481122413, 22385234022, 22288927847, 22192197343, 22095035879, 21997450499, 21899448329,
  21801008757, 21702124925, 21602813381, 21503067232, 21402889018, 21302300429, 21201265689, 21099777654, 20997838815, 20895456601,
  20792618806, 20689323000, 20585566714, 20481347471, 20376662752, 20271515110, 20165901997, 20059815659, 19953253440, 19846217928,
  19738706434, 19630726878, 19522265879, 19413304449, 19303850528, 19193901232, 19083547253, 18972614288, 18861182620, 18749249235,
  18636811076, 18523865046, 18410408003, 18296436762, 18181948093, 18066932819, 17951393523, 17835326834, 17718729331, 17601597544,
  17483927949, 17365710781, 17246948608, 17127637745, 17007774463, 16887354950, 16766368879, 16644818806, 16522700762, 16400010688,
  16276744471, 16152897931, 16028466821, 15903446819, 15777826607, 15651608653, 15524788414, 15397361266, 15269322504, 15140667342,
  15011478680, 14881824890, 14751524629, 14620587503, 14488993228, 14356736297, 14223826491, 14090242716, 13955979172, 13821124969,
  13685578908, 13549334801, 13412386364, 13274727154, 13136350606, 12997250036, 12857435733, 12716883527, 12575586288, 12433536691,
  12290745282, 12147186371, 12002852159, 11857753345, 11711862981, 11565230249, 11417808280, 11269568807, 11120502814, 10970601011,
  10819853889, 10668272547, 10515826059, 10362504131, 10208296208, 10053191396, 9897200991, 9740290963, 9582449440, 9423664217,
  9263957018, 9103298674, 8941623784, 8778972876, 8615319456, 8450626389, 8284919510, 8118138636, 7950319166, 7781386678,
  7611362346, 7440217349, 7267930834, 7094486859, 6919861116, 6744028092, 6566968851, 6388659718, 6209076150, 6028194376,
  5845982037, 5662435043, 5477498006, 5291139036, 5103324509, 4914018619, 4723183094, 4530778069, 4336759896, 4141083047,
  3943698070, 3744563393, 3543607013, 3340766972, 3135976063, 2929160560, 2720239537, 2509124293, 2295715942, 2079908532,
  1861570491, 1640560258, 1416714962, 1189843995, 959723403, 726079378, 488576559, 246787318, 0]

private def c172_m0 : List Nat :=
[0, 186894216, 373196290, 558906227, 744024032, 928549711, 1112483271, 1295824719, 1478574063, 1660731312,
  1842296476, 2023269564, 2203650588, 2383439558, 2562636487, 2741241388, 2919254273, 3096675157, 3273504055, 3449740981,
  3625385952, 3800438983, 3974900092, 4148769296, 4322046613, 4494732062, 4666825662, 4838327432, 5009237393, 5179555565,
  5349281969, 5518416626, 5686959559, 5854910790, 6022270342, 6189038237, 6355214500, 6520799154, 6685792223, 6850193732,
  7014003705, 7177222167, 7339849143, 7501884658, 7663328737, 7824181406, 7984442690, 8144112614, 8303191203, 8461678483,
  8619574479, 8776879216, 8933592719, 9089715012, 9245246120, 9400186067, 9554534876, 9708292571, 9861459174, 10014034708,
  10166019195, 10317412656, 10468215112, 10618426583, 10768047087, 10917076644, 11065515270, 11213362983, 11360619798, 11507285730,
  11653360792, 11798844997, 11943738356, 12088040878, 12231752573, 12374873447, 12517403506, 12659342754, 12800691193, 12941448824,
  13081615646, 13221191656, 13360176848, 13498571216, 13636374750, 13773587439, 13910209268, 14046240222, 14181680281, 14316529423,
  14450787625, 14584454858, 14717531093, 14850016295, 14981910428, 15113213452, 15243925322, 15374045991, 15503575408, 15632513517,
  15760860258, 15888615566, 16015779373, 16142351605, 16268332183, 16393721023, 16518518036, 16642723126, 16766336191, 16889357123,
  17011785807, 17133622122, 17254865937, 17375517114, 17495575507, 17615040960, 17733913326, 17852192466, 17969878251, 18086970559,
  18203469278, 18319374309, 18434685560, 18549402945, 18663526388, 18777055819, 18889991175, 19002332401, 19114079448, 19225232274,
  19335790844, 19445755130, 19555125108, 19663900763, 19772082084, 19879669067, 19986661713, 20093060029, 20198864027, 20304073725,
  20408689146, 20512710318, 20616137273, 20718970051, 20821208695, 20922853252, 21023903775, 21124360320, 21224222948, 21323491723,
  21422166713, 21520247990, 21617735629, 21714629709, 21810930313, 21906637525, 22001751434, 22096272132, 22190199713, 22283534274,
  22376275915, 22468424738, 22559980848, 22650944351, 22741315358, 22831093980, 22920280329, 23008874520, 23096876668, 23184286891,
  23271105308, 23357332038, 23442967203, 23528010924, 23612463325, 23696324529, 23779594660, 23862273842, 23944362201, 24025859861,
  24106766948, 24187083586, 24266809901, 24345946017, 24424492058, 24502448147, 24579814407, 24656590960, 24732777927, 24808375427,
  24883383579, 24957802501, 25031632307, 25104873112, 25177525028, 25249588165, 25321062631, 25391948532, 25462245975, 25531955069,
  25601075921, 25669608633, 25737553306, 25804910036, 25871678916, 25937860035, 26003453477, 26068459326, 26132877662, 26196708559,
  26259952086, 26322608309, 26384677286, 26446159073, 26507053718, 26567361265, 26627081752, 26686215211, 26744761668, 26802721143,
  26860093649, 26916879194, 26973077777, 27028689393, 27083714030, 27138151669, 27192002282, 27245265833, 27297942279, 27350031567,
  27401533638, 27452448421, 27502775838, 27552515801, 27601668212, 27650232963, 27698209936, 27745599003, 27792400026, 27838612855,
  27884237329, 27929273274, 27973720506, 28017578826, 28060848024, 28103527876, 28145618145, 28187118580, 28228028915, 28268348869,
  28308078146, 28347216435, 28385763407, 28423718718, 28461082004, 28497852886, 28534030964, 28569615820, 28604607015, 28639004091,
  28672806568, 28706013943, 28738625691, 28770641262, 28802060080, 28832881545, 28863105028, 28892729871, 28921755388, 28950180861,
  28978005538, 29005228634, 29031849327, 29057866756, 29083280020, 29108088174, 29132290227, 29155885139, 29178871817, 29201249112,
  29223015811, 29244170635, 29264712229, 29284639158, 29303949891, 29322642793, 29340716099, 29358171177, 29375009376, 29391232029,
  29406840449, 29421836290, 29436221356, 29449996890, 29463164118, 29475724223, 29487678396, 29499027810, 29509773620, 29519916963,
  29529458933, 29538400632, 29546743144, 29554487536, 29561634856, 29568186108, 29574142253, 29579504285, 29584273236, 29588450011,
  29592035469, 29595030562, 29597436195, 29599253284, 29600482864, 29601125757, 29601182739, 29600654595, 29599542150, 29597846152,
  29595567330, 29592706396, 29589264043, 29585240945, 29580637786, 29575455233, 29569693904, 29563354396, 29556437320, 29548943266,
  29540872867, 29532226675, 29523005128, 29513208708, 29502837877, 29491893621, 29480375909, 29468285175, 29455621834, 29442386280,
  29428578887, 29414200009, 29399249979, 29383729109, 29367637656, 29350975891, 29333744064, 29315942403, 29297571114, 29278630383,
  29259120336, 29239041115, 29218392839, 29197175605, 29175389487, 29153034498, 29130110667, 29106617998, 29082556473, 29057926050,
  29032726662, 29006958219, 28980620605, 28953713640, 28926237159, 28898190971, 28869574860, 28840388583, 28810631872, 28780304942,
  28749408403, 28717941809, 28685904771, 28653296785, 28620117318, 28586365896, 28552041927, 28517144787, 28481674375, 28445630001,
  28409010943, 28371816448, 28334045729, 28295697966, 28256772304, 28217267953, 28177183988, 28136519447, 28095273331, 28053444709,
  28011032505, 27968035604, 27924452960, 27880283377, 27835525952, 27790179513, 27744242732, 27697714236, 27650592605, 27602876374,
  27554564149, 27505654365, 27456145407, 27406035607, 27355323245, 27304006674, 27252084061, 27199553513, 27146413079, 27092660944,
  27038295134, 26983313308, 26927713372, 26871493091, 26814650027, 26757181908, 26699086122, 26640360281, 26581001577, 26521007342,
  26460374754, 26399100889, 26337182745, 26274617198, 26211400992, 26147530781, 26083003101, 26017814364, 25951960867, 25885438738,
  25818244105, 25750372796, 25681820479, 25612582650, 25542654624, 25472031521, 25400708257, 25328679523, 25255939778, 25182483225,
  25108303858, 25033395289, 24957750805, 24881363343, 24804225452, 24726329253, 24647666398, 24568228012, 24488004656, 24406986181,
  24325161674, 24242519338, 24159046336, 24074728605, 23989550571, 23903494801, 23816541477, 23728666759, 23640407676, 23551762524,
  23462729571, 23373307077, 23283554881, 23193500229, 23103048699, 23012198489, 22920943511, 22829286189, 22737224664, 22644757055,
  22551881463, 22458591580, 22364889856, 22270774332, 22176243025, 22081293934, 21985920514, 21890116135, 21793887839, 21697242753,
  21600160266, 21502633519, 21404679059, 21306289995, 21207468865, 21108237360, 21008559704, 20908428753, 20807846999, 20706821869,
  20605341158, 20503402436, 20401003235, 20298141077, 20194813442, 20091022884, 19986766855, 19882037601, 19776832466, 19671154038,
  19564999628, 19458377157, 19351273242, 19243668897, 19135572060, 19026979848, 18917982953, 18808407072, 18698332489, 18587756188,
  18476675114, 18365086168, 18252986209, 18140372052, 18027240468, 17913582278, 17799400067, 17684690463, 17569450045, 17453675342,
  17337362832, 17220502748, 17103097659, 16985143881, 16866637683, 16747575254, 16627946267, 16507753278, 16386992319, 16265659329,
  16143750196, 16021260741, 15898186715, 15774523798, 15650260671, 15525399802, 15399936648, 15273866585, 15147184908, 15019886830,
  14892055252, 14763758547, 14634815370, 14505235329, 14374998138, 14244098291, 14112545569, 13980318878, 13847412418, 13713915299,
  13579726322, 13444839299, 13309247947, 13172945821, 13035926358, 12898182872, 12759725654, 12620530533, 12480590378, 12339897865,
  12198463540, 12056261714, 11913284587, 11769542858, 11625009578, 11479733931, 11333669047, 11186786659, 11039077750, 10890533031,
  10741142994, 10590918736, 10439829333, 10287864490, 10135013652, 9981265924, 9826632603, 9671079660, 9514595222, 9357167083,
  9198816968, 9039515708, 8879197902, 8717904078, 8555607743, 8392271760, 8227921966, 8062498177, 7896035791, 7728460388,
  7559793141, 7390005229, 7219075798, 7046988907, 6873720248, 6699244308, 6523542151, 6346590102, 6168363619, 5988838930,
  5807983675, 5625793765, 5442213812, 5257211927, 5070754484, 4882805679, 4693327238, 4502279297, 4309618208, 4115298443,
  3919270551, 3721492959, 3521893663, 3320410707, 3116976883, 2911518465, 2703954527, 2494196368, 2282145101, 2067694775,
  1850713819, 1631060670, 1408572458, 1183058575, 954295067, 722008126, 485862391, 245430234, 0]

private def c172_out : List Nat :=
[0, 186883462, 373174814, 558874061, 743981209, 928496264, 1112419233, 1295750123, 1478488943, 1660635702,
  1842190409, 2023153074, 2203523709, 2383302325, 2562488934, 2741083549, 2919086184, 3096496852, 3273315569, 3449542350,
  3625177211, 3800220168, 3974671238, 4148530440, 4321797791, 4494473310, 4666557016, 4838048929, 5008949069, 5179257457,
  5348974114, 5518099062, 5686632323, 5854573920, 6021923875, 6188682212, 6354848954, 6520424125, 6685407749, 6849799851,
  7013600456, 7176809589, 7339427274, 7501453537, 7662888404, 7823731899, 7983984049, 8143644878, 8302714412, 8461192677,
  8619079698, 8776375500, 8933080107, 9089193545, 9244715838, 9399647010, 9553987085, 9707736086, 9860894036, 10013460958,
  10165436874, 10316821805, 10467615772, 10617818795, 10767430893, 10916452085, 11064882388, 11212721819, 11359970394, 11506628128,
  11652695034, 11798171125, 11943056412, 12087350905, 12231054612, 12374167541, 12516689698, 12658621086, 12799961708, 12940711565,
  13080870656, 13220438977, 13359416524, 13497803290, 13635599265, 13772804438, 13909418795, 14045442319, 14180874992, 14315716792,
  14449967695, 14583627674, 14716696698, 14849174733, 14981061743, 15112357687, 15243062522, 15373176200, 15502698670, 15631629876,
  15759969758, 15887718252, 16014875289, 16141440796, 16267414693, 16392796897, 16517587318, 16641785861, 16765392423, 16888406897,
  17010829168, 17132659114, 17253896606, 17374541505, 17494593665, 17614052930, 17732919153, 17851192195, 17968871927, 18085958227,
  18202450984, 18318350098, 18433655476, 18548367035, 18662484697, 18776008392, 18888938057, 19001273638, 19113015085, 19224162357,
  19334715418, 19444674240, 19554038800, 19662809082, 19770985076, 19878566777, 19985554186, 20091947311, 20197746164, 20302950762,
  20407561129, 20511577292, 20614999284, 20717827144, 20820060915, 20921700645, 21022746386, 21123198195, 21223056132, 21322320261,
  21420990651, 21519067373, 21616550503, 21713440119, 21809736304, 21905439143, 22000548724, 22095065139, 22188988482, 22282318850,
  22375056344, 22467201065, 22558753118, 22649712609, 22740079649, 22829854349, 22919036821, 23007627180, 23095625541, 23183032022,
  23269846741, 23356069818, 23441701375, 23526741533, 23611190415, 23695048145, 23778314846, 23860990643, 23943075661, 24024570025,
  24105473860, 24185787291, 24265510443, 24344643440, 24423186406, 24501139464, 24578502737, 24655276347, 24731460415, 24807055060,
  24882060401, 24956476555, 25030303638, 25103541763, 25176191042, 25248251586, 25319723502, 25390606897, 25460901877, 25530608551,
  25599727026, 25668257405, 25736199788, 25803554271, 25870320946, 25936499903, 26002091226, 26067094999, 26131511301, 26195340207,
  26258581786, 26321236102, 26383303216, 26444783181, 26505676047, 26565981857, 26625700649, 26684832455, 26743377301, 26801335207,
  26858706185, 26915490243, 26971687381, 27027297594, 27082320869, 27136757187, 27190606520, 27243868833, 27296544082, 27348632214,
  27400133170, 27451046879, 27501373263, 27551112233, 27600263691, 27648827530, 27696803632, 27744191868, 27790992100, 27837204178,
  27882827941, 27927863215, 27972309816, 28016167545, 28059436192, 28102115532, 28144205329, 28185705331, 28226615272, 28266934872,
  28306663834, 28345801847, 28384348582, 28422303695, 28459666822, 28496437583, 28532615579, 28568200392, 28603191582, 28637588692,
  28671391241, 28704598726, 28737210622, 28769226379, 28800645421, 28831467148, 28861690930, 28891316111, 28920342003, 28948767888,
  28976593015, 29003816598, 29030437815, 29056455805, 29081869667, 29106678456, 29130881181, 29154476801, 29177464224, 29199842300,
  29221609816, 29242765493, 29263307977, 29283235832, 29302547527, 29321241427, 29339315767, 29356771914, 29373611218, 29389835010,
  29405444605, 29420441656, 29434827966, 29448604778, 29461773319, 29474334771, 29486290324, 29497641152, 29508388409, 29518533232,
  29528076716, 29537019962, 29545364053, 29553110056, 29560259020, 29566811948, 29572769800, 29578133572, 29582904294, 29587082871,
  29590670162, 29593667119, 29596074647, 29597893661, 29599125197, 29599770076, 29599829074, 29599302976, 29598192606, 29596498713,
  29594222026, 29591363256, 29587923096, 29583902219, 29579301311, 29574121037, 29568362015, 29562024843, 29555110130, 29547618467,
  29539550487, 29530906741, 29521687668, 29511893749, 29501525446, 29490583746, 29479068616, 29466980490, 29454319784, 29441086891,
  29427282185, 29412906020, 29397958729, 29382440623, 29366351960, 29349693011, 29332464025, 29314665230, 29296296832, 29277359016,
  29257851909, 29237775653, 29217130366, 29195916145, 29174133064, 29151781136, 29128860390, 29105370830, 29081312438, 29056685171,
  29031488962, 29005723721, 28979389332, 28952485615, 28925012405, 28896969510, 28868356715, 28839173777, 28809420427, 28779096879,
  28748203744, 28716740576, 28684706986, 28652102469, 28618926493, 28585178584, 28550858148, 28515964562, 28480497725, 28444456947,
  28407841506, 28370650649, 28332883588, 28294539503, 28255617539, 28216116907, 28176036680, 28135375897, 28094133559, 28052308734,
  28009900347, 27966907283, 27923328495, 27879162787, 27834409256, 27789066730, 27743133881, 27696609335, 27649491674, 27601779430,
  27553471211, 27504565452, 27455060537, 27404954798, 27354246514, 27302934040, 27251015541, 27198489126, 27145352842, 27091604874,
  27037243249, 26982265625, 26926669908, 26870453863, 26813615053, 26756151204, 26698059705, 26639338168, 26579983784, 26519993885,
  26459365650, 26398096154, 26336182396, 26273621250, 26210409462, 26146543685, 26082020454, 26016836182, 25950987165, 25884469532,
  25817279411, 25749412629, 25680864854, 25611631583, 25541708130, 25471089615, 25399770953, 25327746837, 25255011724, 25181559818,
  25107385113, 25032481220, 24956841427, 24880458670, 24803325498, 24725434032, 24646775924, 24567342299, 24487123718, 24406110032,
  24324290327, 24241652807, 24158184635, 24073871748, 23988698571, 23902647672, 23815699232, 23727829411, 23639575225, 23550934970,
  23461906914, 23372489317, 23282742018, 23192692262, 23102245629, 23011400316, 22920150234, 22828497809, 22736441181, 22643978469,
  22551107774, 22457822787, 22364125960, 22270015333, 22175488923, 22080544729, 21985176206, 21889376723, 21793153324, 21696513135,
  21599435544, 21501913693, 21403964130, 21305579962, 21206763729, 21107537121, 21007864362, 20907738308, 20807161451, 20706141218,
  20604665404, 20502731579, 20400337274, 20297480013, 20194157275, 20090371614, 19986120482, 19881396125, 19776195887, 19670522356,
  19564372843, 19457755269, 19350656251, 19243056803, 19134964863, 19026377548, 18917385550, 18807814566, 18697744879, 18587173475,
  18476097297, 18364513248, 18252418186, 18139808926, 18026682239, 17913028946, 17798851631, 17684146923, 17568911402, 17453141596,
  17336833982, 17219978795, 17102578603, 16984629721, 16866128420, 16747070888, 16627446798, 16507258706, 16386502643, 16265174550,
  16143270314, 16020785755, 15897716626, 15774058606, 15649800375, 15524944402, 15399486144, 15273420978, 15146744198, 15019451017,
  14891624336, 14763332528, 14634394248, 14504819104, 14374586810, 14243691860, 14112144035, 13979922241, 13847020678, 13713528456,
  13579344376, 13444462250, 13308875795, 13172578566, 13035564000, 12897825411, 12759373090, 12620182865, 12480247607, 12339559991,
  12198130563, 12055933634, 11912961404, 11769224571, 11624696188, 11479425438, 11333365450, 11186487959, 11038783947, 10890244125,
  10740858985, 10590639624, 10439555117, 10287595170, 10134749229, 9981006398, 9826377974, 9670829927, 9514350385, 9356927143,
  9198581925, 9039285562, 8878972653, 8717683726, 8555392287, 8392061201, 8227716304, 8062297411, 7895839922, 7728269415,
  7559607064, 7389824048, 7218899514, 7046817520, 6873553758, 6699082715, 6523385455, 6346438303, 6168216716, 5988696924,
  5807846566, 5625661553, 5442086497, 5257089508, 5070636962, 4882693053, 4693219509, 4502176465, 4309520273, 4115205405,
  3919182409, 3721409713, 3521815314, 3320337254, 3116908327, 2911454805, 2703895764, 2494142501, 2282096131, 2067650702,
  1850674643, 1631026391, 1408543076, 1183034090, 954275479, 721993435, 485852597, 245425337, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 628 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 498 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 104174208 104981760 1000000 tailC_130_1024 498 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 349727187759 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    349727187759 * 807552 ^ 120 ≤ 3 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 628, (runPrimalTours 628 130 1024 120 (gsInitList180 628)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 628) (b := 130) (epsP := 1024) (s_sub_b := 498) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 104174208) (bp := 104981760) (p := 807552) (q := 1000000)
    (D := 1000000000) (A := 349727187759) (B := 3) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 628 170 44000 8 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 458) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 628 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 457) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 628 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 456) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 628 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 456) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 628 172 44000 18 c171_out = c172_out := by
  have ha0 : runPrimalTours 628 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 628 172 44000 18 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 628 172 44000 t c171_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 628 172 44000 14 4 c171_out).trans
        ((congrArg (runPrimalTours 628 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 628 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 628 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 186881409 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 628 W14_D_FIN W14_EPS_172 (runCone 628 w14OuterCone c172_out) = 186881409 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 186881409 D24 (2623030 * 2623030) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 628 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 628 628 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 628 628 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 628, (gsSchedUQ24_180 628 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 628 w14OuterStages = (runPrimalTours 628 172 W14_EPS_172 18 (runPrimalTours 628 171 W14_EPS_172 2 (runPrimalTours 628 170 W14_EPS_172 8 (runPrimalTours 628 130 W14_EPS_PRE 120 (gsInitList180 628))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 628 w14OuterStages = (runPrimalTours 628 172 44000 18 (runPrimalTours 628 171 44000 2 (runPrimalTours 628 170 44000 8 (runPrimalTours 628 130 1024 120 (gsInitList180 628))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 628, (runPrimalTours 628 170 44000 8 (runPrimalTours 628 130 1024 120 (gsInitList180 628))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h_stage0_le r hr
  have h2 : ∀ r ≤ 628, (runPrimalTours 628 171 44000 2 (runPrimalTours 628 170 44000 8 (runPrimalTours 628 130 1024 120 (gsInitList180 628)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 628 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 628) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 628) (le_refl 628)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 628) (le_refl 628)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 186881409 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 628 W14_D_FIN W14_EPS_172
            (runCone 628 w14OuterCone (gsSchedUQ24_180 628 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 628 W14_D_FIN W14_EPS_172 (runCone 628 w14OuterCone c172_out) := hmono_n
      _ = 186881409 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((186881409 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2623030 * 2623030 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
