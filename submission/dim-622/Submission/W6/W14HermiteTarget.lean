import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 622` Hermite Multiplier (`gamma = 2488670 / 10000 = 248.867000`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x5 -> 170x4 -> 171x2 -> 172x18` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `185117067` (`gamma_exact = 248.866973 <= 248.867000`).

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
def W14_GAMMA_NUM : Nat := 2488670
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 5 W14_EPS_172
  , .primal 170 4 W14_EPS_172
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
[0, 1568576448, 3132101120, 4690574016, 6243995136, 7792364480, 9335682048, 10873947840, 12407161856, 13935324096,
  15458434560, 16976493248, 18489500160, 19997455296, 21500358656, 22998210240, 24491010048, 25978758080, 27461454336, 28939098816,
  30411691520, 31879232448, 33341721600, 34799158976, 36251544576, 37698878400, 39141160448, 40578390720, 42010569216, 43437695936,
  44859770880, 46276794048, 47688765440, 49095685056, 50497552896, 51894368960, 53286133248, 54672845760, 56054506496, 57431115456,
  58802672640, 60169178048, 61530631680, 62887033536, 64238383616, 65584681920, 66925928448, 68262123200, 69593266176, 70919357376,
  72240396800, 73556384448, 74867320320, 76173204416, 77474036736, 78769817280, 80060546048, 81346223040, 82626848256, 83902421696,
  85172943360, 86438413248, 87698831360, 88954197696, 90204512256, 91449775040, 92689986048, 93925145280, 95155252736, 96380308416,
  97600312320, 98815264448, 100025164800, 101230013376, 102429810176, 103624555200, 104814248448, 105998889920, 107178479616, 108353017536,
  109522503680, 110686938048, 111846320640, 113000651456, 114149930496, 115294157760, 116433333248, 117567456960, 118696528896, 119820549056,
  120939517440, 122053434048, 123162298880, 124266111936, 125364873216, 126458582720, 127547240448, 128630846400, 129709400576, 130782902976,
  131851353600, 132914752448, 133973099520, 135026394816, 136074638336, 137117830080, 138155970048, 139189058240, 140217094656, 141240079296,
  142258012160, 143270893248, 144278722560, 145281500096, 146279225856, 147271899840, 148259522048, 149242092480, 150219611136, 151192078016,
  152159493120, 153121856448, 154079168000, 155031427776, 155978635776, 156920792000, 157857896448, 158789949120, 159716950016, 160638899136,
  161555796480, 162467642048, 163374435840, 164276177856, 165172868096, 166064506560, 166951093248, 167832628160, 168709111296, 169580542656,
  170446922240, 171308250048, 172164526080, 173015750336, 173861922816, 174703043520, 175539112448, 176370129600, 177196094976, 178017008576,
  178832870400, 179643680448, 180449438720, 181250145216, 182045799936, 182836402880, 183621954048, 184402453440, 185177901056, 185948296896,
  186713640960, 187473933248, 188229173760, 188979362496, 189724499456, 190464584640, 191199618048, 191929599680, 192654529536, 193374407616,
  194089233920, 194799008448, 195503731200, 196203402176, 196898021376, 197587588800, 198272104448, 198951568320, 199625980416, 200295340736,
  200959649280, 201618906048, 202273111040, 202922264256, 203566365696, 204205415360, 204839413248, 205468359360, 206092253696, 206711096256,
  207324887040, 207933626048, 208537313280, 209135948736, 209729532416, 210318064320, 210901544448, 211479972800, 212053349376, 212621674176,
  213184947200, 213743168448, 214296337920, 214844455616, 215387521536, 215925535680, 216458498048, 216986408640, 217509267456, 218027074496,
  218539829760, 219047533248, 219550184960, 220047784896, 220540333056, 221027829440, 221510274048, 221987666880, 222460007936, 222927297216,
  223389534720, 223846720448, 224298854400, 224745936576, 225187966976, 225624945600, 226056872448, 226483747520, 226905570816, 227322342336,
  227734062080, 228140730048, 228542346240, 228938910656, 229330423296, 229716884160, 230098293248, 230474650560, 230845956096, 231212209856,
  231573411840, 231929562048, 232280660480, 232626707136, 232967702016, 233303645120, 233634536448, 233960376000, 234281163776, 234596899776,
  234907584000, 235213216448, 235513797120, 235809326016, 236099803136, 236385228480, 236665602048, 236940923840, 237211193856, 237476412096,
  237736578560, 237991693248, 238241756160, 238486767296, 238726726656, 238961634240, 239191490048, 239416294080, 239636046336, 239850746816,
  240060395520, 240264992448, 240464537600, 240659030976, 240848472576, 241032862400, 241212200448, 241386486720, 241555721216, 241719903936,
  241879034880, 242033114048, 242182141440, 242326117056, 242465040896, 242598912960, 242727733248, 242851501760, 242970218496, 243083883456,
  243192496640, 243296058048, 243394567680, 243488025536, 243576431616, 243659785920, 243738088448, 243811339200, 243879538176, 243942685376,
  244000780800, 244053824448, 244101816320, 244144756416, 244182644736, 244215481280, 244243266048, 244265999040, 244283680256, 244296309696,
  244303887360, 244306413248, 244303887360, 244296309696, 244283680256, 244265999040, 244243266048, 244215481280, 244182644736, 244144756416,
  244101816320, 244053824448, 244000780800, 243942685376, 243879538176, 243811339200, 243738088448, 243659785920, 243576431616, 243488025536,
  243394567680, 243296058048, 243192496640, 243083883456, 242970218496, 242851501760, 242727733248, 242598912960, 242465040896, 242326117056,
  242182141440, 242033114048, 241879034880, 241719903936, 241555721216, 241386486720, 241212200448, 241032862400, 240848472576, 240659030976,
  240464537600, 240264992448, 240060395520, 239850746816, 239636046336, 239416294080, 239191490048, 238961634240, 238726726656, 238486767296,
  238241756160, 237991693248, 237736578560, 237476412096, 237211193856, 236940923840, 236665602048, 236385228480, 236099803136, 235809326016,
  235513797120, 235213216448, 234907584000, 234596899776, 234281163776, 233960376000, 233634536448, 233303645120, 232967702016, 232626707136,
  232280660480, 231929562048, 231573411840, 231212209856, 230845956096, 230474650560, 230098293248, 229716884160, 229330423296, 228938910656,
  228542346240, 228140730048, 227734062080, 227322342336, 226905570816, 226483747520, 226056872448, 225624945600, 225187966976, 224745936576,
  224298854400, 223846720448, 223389534720, 222927297216, 222460007936, 221987666880, 221510274048, 221027829440, 220540333056, 220047784896,
  219550184960, 219047533248, 218539829760, 218027074496, 217509267456, 216986408640, 216458498048, 215925535680, 215387521536, 214844455616,
  214296337920, 213743168448, 213184947200, 212621674176, 212053349376, 211479972800, 210901544448, 210318064320, 209729532416, 209135948736,
  208537313280, 207933626048, 207324887040, 206711096256, 206092253696, 205468359360, 204839413248, 204205415360, 203566365696, 202922264256,
  202273111040, 201618906048, 200959649280, 200295340736, 199625980416, 198951568320, 198272104448, 197587588800, 196898021376, 196203402176,
  195503731200, 194799008448, 194089233920, 193374407616, 192654529536, 191929599680, 191199618048, 190464584640, 189724499456, 188979362496,
  188229173760, 187473933248, 186713640960, 185948296896, 185177901056, 184402453440, 183621954048, 182836402880, 182045799936, 181250145216,
  180449438720, 179643680448, 178832870400, 178017008576, 177196094976, 176370129600, 175539112448, 174703043520, 173861922816, 173015750336,
  172164526080, 171308250048, 170446922240, 169580542656, 168709111296, 167832628160, 166951093248, 166064506560, 165172868096, 164276177856,
  163374435840, 162467642048, 161555796480, 160638899136, 159716950016, 158789949120, 157857896448, 156920792000, 155978635776, 155031427776,
  154079168000, 153121856448, 152159493120, 151192078016, 150219611136, 149242092480, 148259522048, 147271899840, 146279225856, 145281500096,
  144278722560, 143270893248, 142258012160, 141240079296, 140217094656, 139189058240, 138155970048, 137117830080, 136074638336, 135026394816,
  133973099520, 132914752448, 131851353600, 130782902976, 129709400576, 128630846400, 127547240448, 126458582720, 125364873216, 124266111936,
  123162298880, 122053434048, 120939517440, 119820549056, 118696528896, 117567456960, 116433333248, 115294157760, 114149930496, 113000651456,
  111846320640, 110686938048, 109522503680, 108353017536, 107178479616, 105998889920, 104814248448, 103624555200, 102429810176, 101230013376,
  100025164800, 98815264448, 97600312320, 96380308416, 95155252736, 93925145280, 92689986048, 91449775040, 90204512256, 88954197696,
  87698831360, 86438413248, 85172943360, 83902421696, 82626848256, 81346223040, 80060546048, 78769817280, 77474036736, 76173204416,
  74867320320, 73556384448, 72240396800, 70919357376, 69593266176, 68262123200, 66925928448, 65584681920, 64238383616, 62887033536,
  61530631680, 60169178048, 58802672640, 57431115456, 56054506496, 54672845760, 53286133248, 51894368960, 50497552896, 49095685056,
  47688765440, 46276794048, 44859770880, 43437695936, 42010569216, 40578390720, 39141160448, 37698878400, 36251544576, 34799158976,
  33341721600, 31879232448, 30411691520, 28939098816, 27461454336, 25978758080, 24491010048, 22998210240, 21500358656, 19997455296,
  18489500160, 16976493248, 15458434560, 13935324096, 12407161856, 10873947840, 9335682048, 7792364480, 6243995136, 4690574016,
  3132101120, 1568576448, 0]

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
[0, 224324439, 447929384, 670814831, 892980778, 1114427222, 1335154160, 1555161589, 1774449505, 1993017906,
  2210866788, 2427996148, 2644405983, 2860096289, 3075067063, 3289318302, 3502850003, 3715662162, 3927754776, 4139127842,
  4349781357, 4559715318, 4768929722, 4977424567, 5185199849, 5392255566, 5598591716, 5804208297, 6009105306, 6213282741,
  6416740601, 6619478884, 6821497588, 7022796713, 7223376257, 7423236219, 7622376599, 7820797397, 8018498612, 8215480245,
  8411742296, 8607284766, 8802107656, 8996210966, 9189594699, 9382258856, 9574203438, 9765428449, 9955933890, 10145719765,
  10334786077, 10523132829, 10710760025, 10897667668, 11083855763, 11269324315, 11454073328, 11638102807, 11821412758, 12004003186,
  12185874097, 12367025497, 12547457392, 12727169788, 12906162693, 13084436113, 13261990056, 13438824528, 13614939537, 13790335091,
  13965011197, 14138967864, 14312205099, 14484722910, 14656521305, 14827600293, 14997959881, 15167600077, 15336520890, 15504722327,
  15672204397, 15838967107, 16005010464, 16170334476, 16334939151, 16498824495, 16661990514, 16824437215, 16986164604, 17147172686,
  17307461466, 17467030948, 17625881136, 17784012034, 17941423643, 18098115966, 18254089003, 18409342754, 18563877218, 18717692393,
  18870788276, 19023164862, 19174822146, 19325760120, 19475978776, 19625478104, 19774258091, 19922318724, 20069659988, 20216281866,
  20362184341, 20507367394, 20651831006, 20795575157, 20938599825, 21080904989, 21222490628, 21363356719, 21503503239, 21642930167,
  21781637480, 21919625155, 22056893170, 22193441503, 22329270133, 22464379039, 22598768200, 22732437596, 22865387208, 22997617017,
  23129127005, 23259917156, 23389987453, 23519337881, 23647968427, 23775879077, 23903069819, 24029540643, 24155291539, 24280322499,
  24404633516, 24528224584, 24651095699, 24773246858, 24894678059, 25015389302, 25135380588, 25254651919, 25373203300, 25491034736,
  25608146234, 25724537803, 25840209453, 25955161195, 26069393043, 26182905012, 26295697118, 26407769378, 26519121811, 26629754438,
  26739667281, 26848860363, 26957333709, 27065087344, 27172121296, 27278435592, 27384030263, 27488905338, 27593060850, 27696496831,
  27799213314, 27901210334, 28002487927, 28103046128, 28202884974, 28302004503, 28400404753, 28498085762, 28595047570, 28691290216,
  28786813739, 28881618179, 28975703577, 29069069972, 29161717404, 29253645912, 29344855536, 29435346315, 29525118287, 29614171490,
  29702505961, 29790121737, 29877018852, 29963197341, 30048657237, 30133398571, 30217421373, 30300725671, 30383311492, 30465178861,
  30546327800, 30626758329, 30706470466, 30785464226, 30863739621, 30941296660, 31018135349, 31094255691, 31169657684, 31244341324,
  31318306602, 31391553505, 31464082015, 31535892109, 31606983759, 31677356932, 31747011590, 31815947687, 31884165173, 31951663990,
  32018444073, 32084505350, 32149847741, 32214471157, 32278375502, 32341560669, 32404026542, 32465772995, 32526799891, 32587107081,
  32646694404, 32705561684, 32763708734, 32821135349, 32877841309, 32933826375, 32989090328, 33043632965, 33097454102, 33150553570,
  33202931217, 33254586906, 33305520521, 33355731957, 33405221123, 33453987943, 33502032355, 33549354310, 33595953773, 33641830722,
  33686985147, 33731417050, 33775126444, 33818113355, 33860377818, 33901919881, 33942739600, 33982837041, 34022212280, 34060865403,
  34098796503, 34136005682, 34172493050, 34208258724, 34243302829, 34277625497, 34311226867, 34344107083, 34376266295, 34407704659,
  34438422337, 34468419493, 34497696298, 34526252927, 34554089557, 34581206370, 34607603555, 34633281315, 34658239853, 34682479373,
  34706000081, 34728802183, 34750885885, 34772251394, 34792898914, 34812828655, 34832040825, 34850535630, 34868313273, 34885373955,
  34901717874, 34917345225, 34932256199, 34946450983, 34959929760, 34972692708, 34984740001, 34996071807, 35006688288, 35016589600,
  35025775894, 35034247315, 35042004002, 35049046086, 35055373690, 35060986927, 35065885901, 35070070708, 35073541433, 35076298149,
  35078340920, 35079669797, 35080284821, 35080186018, 35079373404, 35077846978, 35075606729, 35072652632, 35068984643, 35064602705,
  35059506744, 35053696667, 35047172367, 35039933715, 35031980567, 35023312756, 35013930096, 35003832381, 34993019381, 34981490844,
  34969246495, 34956286034, 34942609135, 34928215446, 34913104588, 34897276152, 34880729700, 34863464765, 34845480846, 34826777410,
  34807353887, 34787209671, 34766344117, 34744756540, 34722446214, 34699412368, 34675654184, 34651170797, 34625961290, 34600024693,
  34573359976, 34545966051, 34517841764, 34488985892, 34459397139, 34429074131, 34398015409, 34366219421, 34333684516, 34300408934,
  34266390792, 34231628074, 34196118610, 34159860056, 34122849858, 34085090138, 34046583064, 34007330684, 33967334885, 33926597599,
  33885120722, 33842906833, 33799957150, 33756273500, 33711857672, 33666711419, 33620836454, 33574234456, 33526907064, 33478855881,
  33430082427, 33380588229, 33330374778, 33279443527, 33227795890, 33175433244, 33122356879, 33068568097, 33014068160, 32958858293,
  32902939681, 32846313421, 32788980621, 32730942350, 32672199638, 32612753475, 32552604812, 32491754559, 32430203587, 32367952672,
  32305002605, 32241354133, 32177007964, 32111964764, 32046225157, 31979790400, 31912662266, 31844841119, 31776327395, 31707121371,
  31637223279, 31566633424, 31495351947, 31423378943, 31350715192, 31277360690, 31203315385, 31128579177, 31053151918, 30977033410,
  30900223405, 30822721737, 30744528055, 30665641955, 30586062982, 30505790763, 30424824732, 30343164268, 30260808835, 30177757696,
  30094010497, 30009566526, 29924424860, 29838584514, 29752044438, 29664803518, 29576860733, 29488214833, 29398864499, 29308808340,
  29218044893, 29126572792, 29034390420, 28941496083, 28847888004, 28753564589, 28658524030, 28562764031, 28466282626, 28369077660,
  28271146709, 28172487566, 28073097580, 27972974391, 27872115086, 27770516936, 27668177014, 27565092253, 27461259489, 27356675394,
  27251336471, 27145239104, 27038379522, 26930753797, 26822357846, 26713187371, 26603238074, 26492505266, 26380984049, 26268669305,
  26155555679, 26041637564, 25926909091, 25811364100, 25694996129, 25577798387, 25459763816, 25340884859, 25221153543, 25100561440,
  24979099621, 24856758605, 24733528304, 24609397950, 24484356044, 24358390170, 24231486920, 24103631744, 23974808746, 23845000439,
  23714187382, 23582347730, 23449456574, 23315484216, 23181036210, 23046120478, 22910723641, 22774826714, 22638437640, 22501553537,
  22364265101, 22226398031, 22088032614, 21949165837, 21809794648, 21669915951, 21529526609, 21388623439, 21247203216, 21105256764,
  20962786671, 20819789568, 20676262039, 20532200616, 20387601779, 20242455767, 20096765152, 19950526252, 19803735343, 19656388615,
  19508475747, 19359999298, 19210955304, 19061339709, 18911148406, 18760377218, 18609021903, 18457078144, 18304534627, 18151393826,
  17997651202, 17843302136, 17688341928, 17532765797, 17376656649, 17220082862, 17062863098, 16905006969, 16746494196, 16587319278,
  16427492003, 16266991283, 16105811325, 15944041245, 15781579851, 15618420962, 15454558302, 15289985433, 15124695800, 14958682725,
  14791956506, 14624492981, 14456285028, 14287325331, 14117624445, 13947156689, 13775914274, 13603907908, 13431110653, 13257571702,
  13083244195, 12908099878, 12732129745, 12555324518, 12377674701, 12199191404, 12019843716, 11839621355, 11658513781, 11476510113,
  11293621663, 11109814416, 10925076517, 10739395777, 10552793938, 10365241850, 10176674130, 9987131326, 9796586966, 9605003935,
  9412408092, 9218739277, 9024032914, 8828214608, 8631305559, 8433276976, 8234108037, 8033782831, 7832277085, 7629565322,
  7425628644, 7220443417, 7013985142, 6806230094, 6597145962, 6386728710, 6174923007, 5961697024, 5747017202, 5530847808,
  5313150648, 5093885941, 4873010132, 4650477796, 4426239594, 4200254080, 3972449390, 3742763726, 3511130059, 3277474867,
  3041717461, 2803769415, 2563532169, 2320900161, 2075742298, 1827917614, 1577264007, 1323591891, 1066678745, 806252909,
  541982604, 273447365, 0]

private def eVec130 : List Nat :=
[0, 6976547, 13937190, 20881781, 27810170, 34722210, 41617753, 48496652, 55358763, 62203940,
  69032038, 75842916, 82636429, 89412437, 96170798, 102911371, 109634019, 116338601, 123024981, 129693021,
  136342584, 142973536, 149585742, 156179068, 162753381, 169308549, 175844441, 182360925, 188857872, 195335154,
  201792642, 208230208, 214647727, 221045073, 227422121, 233778746, 240114827, 246430240, 252724864, 258998578,
  265251263, 271482799, 277693069, 283881955, 290049341, 296195111, 302319150, 308421345, 314501582, 320559749,
  326595735, 332609429, 338600721, 344569503, 350515667, 356439105, 362339711, 368217380, 374072007, 379903489,
  385711723, 391496606, 397258037, 402995916, 408710144, 414400623, 420067253, 425709939, 431328584, 436923093,
  442493372, 448039327, 453560867, 459057898, 464530330, 469978073, 475401038, 480799136, 486172281, 491520385,
  496843362, 502141128, 507413599, 512660690, 517882321, 523078409, 528248874, 533393636, 538512616, 543605735,
  548672917, 553714085, 558729163, 563718078, 568680753, 573617118, 578527099, 583410625, 588267625, 593098031,
  597901772, 602678781, 607428990, 612152334, 616848746, 621518163, 626160519, 630775752, 635363800, 639924601,
  644458095, 648964222, 653442923, 657894141, 662317817, 666713896, 671082323, 675423042, 679736001, 684021145,
  688278424, 692507787, 696709182, 700882561, 705027876, 709145078, 713234122, 717294961, 721327551, 725331846,
  729307806, 733255386, 737174546, 741065245, 744927444, 748761104, 752566187, 756342657, 760090476, 763809610,
  767500025, 771161687, 774794564, 778398623, 781973835, 785520170, 789037597, 792526090, 795985621, 799416163,
  802817690, 806190179, 809533605, 812847946, 816133178, 819389282, 822616236, 825814021, 828982618, 832122009,
  835232178, 838313108, 841364783, 844387190, 847380314, 850344143, 853278664, 856183866, 859059740, 861906274,
  864723461, 867511292, 870269761, 872998860, 875698585, 878368930, 881009891, 883621465, 886203650, 888756444,
  891279846, 893773856, 896238473, 898673701, 901079541, 903455995, 905803068, 908120763, 910409086, 912668042,
  914897639, 917097883, 919268782, 921410345, 923522581, 925605501, 927659115, 929683435, 931678473, 933644242,
  935580755, 937488027, 939366072, 941214907, 943034547, 944825009, 946586311, 948318470, 950021507, 951695440,
  953340289, 954956076, 956542821, 958100547, 959629275, 961129031, 962599836, 964041715, 965454695, 966838799,
  968194055, 969520489, 970818128, 972087001, 973327136, 974538561, 975721307, 976875404, 978000882, 979097773,
  980166108, 981205919, 982217240, 983200104, 984154544, 985080596, 985978294, 986847675, 987688777, 988501640,
  989286302, 990042805, 990771191, 991471502, 992143784, 992788081, 993404439, 993992905, 994553527, 995086353,
  995591434, 996068820, 996518563, 996940714, 997335327, 997702456, 998042155, 998354481, 998639489, 998897236,
  999127780, 999331180, 999507495, 999656785, 999779110, 999874532, 999943113, 999984914, 1000000000, 999988434,
  999950280, 999885604, 999794471, 999676948, 999533099, 999362994, 999166700, 998944284, 998695817, 998421366,
  998121001, 997794794, 997442813, 997065132, 996661820, 996232950, 995778594, 995298825, 994793716, 994263340,
  993707772, 993127085, 992521354, 991890654, 991235061, 990554649, 989849495, 989119675, 988365265, 987586342,
  986782983, 985955266, 985103267, 984227065, 983326738, 982402363, 981454020, 980481787, 979485744, 978465968,
  977422540, 976355538, 975265043, 974151135, 973013893, 971853397, 970669728, 969462967, 968233193, 966980488,
  965704932, 964406606, 963085592, 961741970, 960375822, 958987229, 957576272, 956143032, 954687593, 953210034,
  951710438, 950188886, 948645461, 947080243, 945493315, 943884759, 942254656, 940603089, 938930140, 937235889,
  935520420, 933783814, 932026154, 930247520, 928447996, 926627662, 924786602, 922924896, 921042626, 919139875,
  917216723, 915273254, 913309547, 911325686, 909321751, 907297824, 905253986, 903190319, 901106903, 899003821,
  896881153, 894738980, 892577383, 890396443, 888196241, 885976925, 883738641, 881481537, 879205756, 876911442,
  874598738, 872267785, 869918724, 867551694, 865166833, 862764278, 860344166, 857906631, 855451807, 852979829,
  850490826, 847984931, 845462274, 842922982, 840367185, 837795009, 835206580, 832602024, 829981464, 827345023,
  824692824, 822024987, 819341634, 816642883, 813928853, 811199661, 808455424, 805696258, 802922277, 800133596,
  797330328, 794512585, 791680477, 788834117, 785973613, 783099073, 780210607, 777308321, 774392322, 771462715,
  768519604, 765563094, 762593287, 759610286, 756614193, 753605108, 750583131, 747548361, 744500896, 741440835,
  738368274, 735283310, 732186037, 729076551, 725954944, 722821312, 719675746, 716518337, 713349178, 710168357,
  706975966, 703772093, 700556827, 697330254, 694092463, 690843539, 687583567, 684312634, 681030823, 677738218,
  674434902, 671120957, 667796465, 664461508, 661116165, 657760517, 654394643, 651018621, 647632530, 644236448,
  640830450, 637414613, 633989013, 630553725, 627108824, 623654383, 620190476, 616717176, 613234555, 609742684,
  606241635, 602731478, 599212284, 595684122, 592147061, 588601169, 585046514, 581483165, 577911186, 574330646,
  570741610, 567144143, 563538310, 559924175, 556301803, 552671256, 549032597, 545385890, 541731196, 538068575,
  534398090, 530719801, 527033767, 523340049, 519638705, 515929795, 512213375, 508489505, 504758241, 501019641,
  497273760, 493520654, 489760380, 485992993, 482225606, 478458219, 474690832, 470923445, 467156058, 463388671,
  459621284, 455853897, 452086510, 448319123, 444551736, 440784349, 437016962, 433249575, 429482188, 425714801,
  421947414, 418180027, 414412640, 410645253, 406877866, 403110479, 399343092, 395575705, 391808318, 388040931,
  384273544, 380506157, 376738770, 372971383, 369203996, 365436609, 361669222, 357901835, 354134448, 350367061,
  346599674, 342832287, 339064900, 335297513, 331530126, 327762739, 323995352, 320227965, 316460578, 312693191,
  308925804, 305158417, 301391030, 297623643, 293856256, 290088869, 286321482, 282554095, 278786708, 275019321,
  271251934, 267484547, 263717160, 259949772, 256182384, 252414996, 248647608, 244880220, 241112832, 237345444,
  233578056, 229810668, 226043280, 222275892, 218508504, 214741116, 210973728, 207206340, 203438952, 199671564,
  195904176, 192136788, 188369400, 184602012, 180834624, 177067236, 173299848, 169532460, 165765072, 161997684,
  158230296, 154462908, 150695520, 146928132, 143160744, 139393356, 135625968, 131858580, 128091192, 124323804,
  120556416, 116789028, 113021640, 109254252, 105486864, 101719476, 97952088, 94184700, 90417312, 86649924,
  82882536, 79115148, 75347760, 71580372, 67812984, 64045596, 60278208, 56510820, 52743432, 48976044,
  45208656, 41441268, 37673880, 33906492, 30139104, 26371716, 22604328, 18836940, 15069552, 11302164,
  7534776, 3767388, 0]

private def u130 : List Nat :=
[0, 224324440, 447929385, 670814832, 892980779, 1114427223, 1335154161, 1555161590, 1774449506, 1993017907,
  2210866789, 2427996149, 2644405984, 2860096290, 3075067064, 3289318303, 3502850004, 3715662163, 3927754777, 4139127843,
  4349781358, 4559715319, 4768929723, 4977424568, 5185199850, 5392255567, 5598591717, 5804208298, 6009105307, 6213282742,
  6416740602, 6619478885, 6821497589, 7022796714, 7223376258, 7423236220, 7622376600, 7820797398, 8018498613, 8215480246,
  8411742297, 8607284767, 8802107657, 8996210967, 9189594700, 9382258857, 9574203439, 9765428450, 9955933891, 10145719766,
  10334786078, 10523132830, 10710760026, 10897667669, 11083855764, 11269324316, 11454073329, 11638102808, 11821412759, 12004003187,
  12185874098, 12367025498, 12547457393, 12727169789, 12906162694, 13084436114, 13261990057, 13438824529, 13614939538, 13790335092,
  13965011198, 14138967865, 14312205100, 14484722911, 14656521306, 14827600294, 14997959882, 15167600078, 15336520891, 15504722328,
  15672204398, 15838967109, 16005010466, 16170334478, 16334939153, 16498824497, 16661990516, 16824437217, 16986164606, 17147172688,
  17307461468, 17467030950, 17625881138, 17784012036, 17941423645, 18098115968, 18254089005, 18409342756, 18563877220, 18717692395,
  18870788278, 19023164864, 19174822148, 19325760122, 19475978778, 19625478106, 19774258093, 19922318726, 20069659990, 20216281868,
  20362184343, 20507367396, 20651831008, 20795575159, 20938599827, 21080904991, 21222490630, 21363356721, 21503503241, 21642930169,
  21781637482, 21919625157, 22056893172, 22193441505, 22329270135, 22464379041, 22598768202, 22732437598, 22865387210, 22997617019,
  23129127007, 23259917158, 23389987455, 23519337883, 23647968429, 23775879079, 23903069821, 24029540645, 24155291541, 24280322501,
  24404633518, 24528224586, 24651095701, 24773246860, 24894678061, 25015389304, 25135380590, 25254651921, 25373203302, 25491034738,
  25608146236, 25724537805, 25840209455, 25955161197, 26069393045, 26182905014, 26295697120, 26407769380, 26519121813, 26629754440,
  26739667283, 26848860365, 26957333711, 27065087346, 27172121298, 27278435594, 27384030265, 27488905340, 27593060852, 27696496833,
  27799213316, 27901210336, 28002487929, 28103046130, 28202884976, 28302004505, 28400404755, 28498085764, 28595047572, 28691290218,
  28786813741, 28881618181, 28975703579, 29069069974, 29161717406, 29253645914, 29344855538, 29435346317, 29525118289, 29614171492,
  29702505963, 29790121739, 29877018854, 29963197343, 30048657239, 30133398573, 30217421375, 30300725673, 30383311494, 30465178863,
  30546327802, 30626758331, 30706470468, 30785464228, 30863739623, 30941296662, 31018135351, 31094255693, 31169657686, 31244341326,
  31318306604, 31391553507, 31464082017, 31535892111, 31606983761, 31677356934, 31747011592, 31815947689, 31884165175, 31951663992,
  32018444075, 32084505352, 32149847743, 32214471159, 32278375504, 32341560671, 32404026544, 32465772997, 32526799893, 32587107083,
  32646694406, 32705561686, 32763708736, 32821135351, 32877841311, 32933826377, 32989090330, 33043632967, 33097454104, 33150553572,
  33202931219, 33254586908, 33305520523, 33355731959, 33405221125, 33453987945, 33502032357, 33549354312, 33595953775, 33641830724,
  33686985149, 33731417052, 33775126446, 33818113357, 33860377820, 33901919883, 33942739602, 33982837043, 34022212282, 34060865405,
  34098796505, 34136005684, 34172493052, 34208258726, 34243302831, 34277625499, 34311226869, 34344107085, 34376266297, 34407704661,
  34438422339, 34468419495, 34497696300, 34526252929, 34554089559, 34581206372, 34607603557, 34633281317, 34658239855, 34682479375,
  34706000083, 34728802185, 34750885887, 34772251396, 34792898916, 34812828657, 34832040827, 34850535632, 34868313275, 34885373957,
  34901717876, 34917345227, 34932256201, 34946450985, 34959929762, 34972692710, 34984740003, 34996071809, 35006688290, 35016589602,
  35025775896, 35034247317, 35042004004, 35049046088, 35055373692, 35060986929, 35065885903, 35070070710, 35073541435, 35076298151,
  35078340922, 35079669799, 35080284823, 35080186020, 35079373406, 35077846980, 35075606731, 35072652634, 35068984645, 35064602707,
  35059506746, 35053696669, 35047172369, 35039933717, 35031980569, 35023312758, 35013930098, 35003832383, 34993019383, 34981490846,
  34969246497, 34956286036, 34942609137, 34928215448, 34913104590, 34897276154, 34880729702, 34863464767, 34845480848, 34826777412,
  34807353889, 34787209673, 34766344119, 34744756542, 34722446216, 34699412370, 34675654186, 34651170799, 34625961292, 34600024695,
  34573359978, 34545966053, 34517841766, 34488985894, 34459397141, 34429074133, 34398015411, 34366219423, 34333684518, 34300408936,
  34266390794, 34231628076, 34196118612, 34159860058, 34122849860, 34085090140, 34046583066, 34007330686, 33967334887, 33926597601,
  33885120724, 33842906835, 33799957152, 33756273502, 33711857674, 33666711421, 33620836456, 33574234458, 33526907066, 33478855883,
  33430082429, 33380588231, 33330374780, 33279443529, 33227795892, 33175433246, 33122356881, 33068568099, 33014068162, 32958858295,
  32902939683, 32846313423, 32788980623, 32730942352, 32672199640, 32612753477, 32552604814, 32491754561, 32430203589, 32367952674,
  32305002607, 32241354135, 32177007966, 32111964766, 32046225159, 31979790402, 31912662268, 31844841121, 31776327397, 31707121373,
  31637223281, 31566633426, 31495351949, 31423378945, 31350715194, 31277360692, 31203315387, 31128579179, 31053151920, 30977033412,
  30900223407, 30822721739, 30744528057, 30665641957, 30586062984, 30505790765, 30424824734, 30343164270, 30260808837, 30177757698,
  30094010499, 30009566528, 29924424862, 29838584516, 29752044440, 29664803520, 29576860735, 29488214835, 29398864501, 29308808342,
  29218044895, 29126572794, 29034390422, 28941496085, 28847888006, 28753564591, 28658524032, 28562764033, 28466282628, 28369077662,
  28271146711, 28172487568, 28073097582, 27972974393, 27872115088, 27770516938, 27668177016, 27565092255, 27461259491, 27356675396,
  27251336473, 27145239106, 27038379524, 26930753799, 26822357848, 26713187373, 26603238076, 26492505268, 26380984051, 26268669307,
  26155555681, 26041637566, 25926909093, 25811364102, 25694996131, 25577798389, 25459763818, 25340884861, 25221153545, 25100561442,
  24979099623, 24856758607, 24733528306, 24609397952, 24484356046, 24358390172, 24231486922, 24103631746, 23974808748, 23845000441,
  23714187383, 23582347731, 23449456575, 23315484217, 23181036211, 23046120479, 22910723642, 22774826715, 22638437641, 22501553538,
  22364265102, 22226398032, 22088032615, 21949165838, 21809794649, 21669915952, 21529526610, 21388623440, 21247203217, 21105256765,
  20962786672, 20819789569, 20676262040, 20532200617, 20387601780, 20242455768, 20096765153, 19950526253, 19803735344, 19656388616,
  19508475748, 19359999299, 19210955305, 19061339710, 18911148407, 18760377219, 18609021904, 18457078145, 18304534628, 18151393827,
  17997651203, 17843302137, 17688341929, 17532765798, 17376656650, 17220082863, 17062863099, 16905006970, 16746494197, 16587319279,
  16427492004, 16266991284, 16105811326, 15944041246, 15781579852, 15618420963, 15454558303, 15289985434, 15124695801, 14958682726,
  14791956507, 14624492982, 14456285029, 14287325332, 14117624446, 13947156690, 13775914275, 13603907909, 13431110654, 13257571703,
  13083244196, 12908099879, 12732129746, 12555324519, 12377674702, 12199191405, 12019843717, 11839621356, 11658513782, 11476510114,
  11293621664, 11109814417, 10925076518, 10739395778, 10552793939, 10365241851, 10176674131, 9987131327, 9796586967, 9605003936,
  9412408093, 9218739278, 9024032915, 8828214609, 8631305560, 8433276977, 8234108038, 8033782832, 7832277086, 7629565323,
  7425628645, 7220443418, 7013985143, 6806230095, 6597145963, 6386728711, 6174923008, 5961697025, 5747017203, 5530847809,
  5313150649, 5093885942, 4873010133, 4650477797, 4426239595, 4200254081, 3972449391, 3742763727, 3511130060, 3277474868,
  3041717462, 2803769416, 2563532170, 2320900162, 2075742299, 1827917615, 1577264008, 1323591892, 1066678746, 806252910,
  541982605, 273447366, 0]

private def c169_out : List Nat :=
[0, 195144307, 389666224, 583565608, 776842317, 969496211, 1161527152, 1352935004, 1543719633, 1733880906,
  1923418692, 2112332862, 2300623289, 2488289847, 2675332412, 2861750863, 3047545079, 3232714942, 3417260336, 3601181145,
  3784477257, 3967148559, 4149194943, 4330616300, 4511412524, 4691583510, 4871129155, 5050049358, 5228344019, 5406013041,
  5583056326, 5759473780, 5935265310, 6110430824, 6284970233, 6458883447, 6632170380, 6804830946, 6976865062, 7148272645,
  7319053613, 7489207887, 7658735388, 7827636040, 7995909767, 8163556494, 8330576147, 8496968655, 8662733947, 8827871953,
  8992382604, 9156265832, 9319521571, 9482149755, 9644150319, 9805523199, 9966268331, 10126385654, 10285875105, 10444736624,
  10602970151, 10760575625, 10917552988, 11073902180, 11229623144, 11384715821, 11539180154, 11693016086, 11846223559, 11998802516,
  12150752900, 12302074655, 12452767723, 12602832047, 12752267570, 12901074234, 13049251982, 13196800755, 13343720494, 13490011139,
  13635672631, 13780704908, 13925107909, 14068881572, 14212025832, 14354540625, 14496425886, 14637681546, 14778307538, 14918303791,
  15057670233, 15196406791, 15334513390, 15471989952, 15608836398, 15745052646, 15880638613, 16015594211, 16149919352, 16283613943,
  16416677890, 16549111094, 16680913453, 16812084863, 16942625215, 17072534396, 17201812289, 17330458773, 17458473722, 17585857005,
  17712608486, 17838728024, 17964215470, 18089070671, 18213293467, 18336883690, 18459841165, 18582165708, 18703857127, 18824915240,
  18945339878, 19065130886, 19184288118, 19302811439, 19420700724, 19537955856, 19654576729, 19770563246, 19885915318, 20000632865,
  20114715817, 20228164111, 20340977693, 20453156518, 20564700548, 20675609753, 20785884110, 20895523605, 21004528231, 21112897987,
  21220632879, 21327732921, 21434198133, 21540028544, 21645224187, 21749785104, 21853711340, 21957002948, 22059659985, 22161682516,
  22263070609, 22363824338, 22463943783, 22563429028, 22662280161, 22760497277, 22858080474, 22955029854, 23051345524, 23147027596,
  23242076185, 23336491409, 23430273391, 23523422257, 23615938139, 23707821170, 23799071485, 23889689223, 23979674525, 24069027535,
  24157748400, 24245837269, 24333294294, 24420119628, 24506313426, 24591875845, 24676807044, 24761107183, 24844776424, 24927814929,
  25010222862, 25092000387, 25173147670, 25253664877, 25333552175, 25412809730, 25491437709, 25569436279, 25646805606, 25723545857,
  25799657199, 25875139797, 25949993815, 26024219417, 26097816767, 26170786025, 26243127352, 26314840907, 26385926850, 26456385344,
  26526216552, 26595420632, 26663997740, 26731948030, 26799271652, 26865968753, 26932039477, 26997483966, 27062302359, 27126494792,
  27190061394, 27253002292, 27315317606, 27377007454, 27438071947, 27498511191, 27558325288, 27617514334, 27676078418, 27734017625,
  27791332034, 27848021716, 27904086737, 27959527157, 28014343030, 28068534404, 28122101317, 28175043801, 28227361878, 28279055565,
  28330124868, 28380569785, 28430390305, 28479586408, 28528158064, 28576105234, 28623427868, 28670125906, 28716199278, 28761647904,
  28806471690, 28850670531, 28894244311, 28937192900, 28979516157, 29021213926, 29062286038, 29102732310, 29142552544, 29181746528,
  29220314034, 29258254817, 29295568617, 29332255156, 29368314139, 29403745251, 29438548160, 29472722514, 29506267940, 29539184045,
  29571470413, 29603126607, 29634152166, 29664546603, 29694309406, 29723440036, 29751937926, 29779802481, 29807033073, 29833629045,
  29859589704, 29884914323, 29909602136, 29933652339, 29957064085, 29979836484, 30001968597, 30023459434, 30044307953, 30064513051,
  30084073563, 30102988253, 30121255808, 30138874832, 30155843831, 30172161202, 30187825209, 30202837413, 30217199720, 30230914186,
  30243982296, 30256405516, 30268185266, 30279322973, 30289820044, 30299677868, 30308897812, 30317481200, 30325429361, 30332743606,
  30339425225, 30345475490, 30350895625, 30355686810, 30359850257, 30363387214, 30366298801, 30368586089, 30370250241, 30371292373,
  30371713609, 30371515194, 30370698156, 30369263472, 30367212130, 30364545155, 30361263494, 30357368074, 30352859802, 30347739565,
  30342008230, 30335666674, 30328715753, 30321156272, 30312989017, 30304214784, 30294834347, 30284848525, 30274258050, 30263063539,
  30251265652, 30238865029, 30225862841, 30212259222, 30198054779, 30183250099, 30167845747, 30151842266, 30135240178, 30118039982,
  30100242155, 30081847118, 30062855303, 30043267122, 30023082962, 30002303188, 29980928142, 29958958107, 29936393378, 29913234228,
  29889480905, 29865133633, 29840192575, 29814657907, 29788529780, 29761808321, 29734493633, 29706585791, 29678084846, 29648990823,
  29619303680, 29589023390, 29558149898, 29526683124, 29494622959, 29461969266, 29428722401, 29394883122, 29360451109, 29325426101,
  29289807718, 29253595550, 29216789247, 29179388337, 29141392316, 29102801211, 29063614449, 29023831424, 28983451496, 28942473992,
  28900898203, 28858723385, 28815948859, 28772573808, 28728597377, 28684018672, 28638836867, 28593050990, 28546660028, 28499663037,
  28452058918, 28403846872, 28355025826, 28305594546, 28255551752, 28204896117, 28153626266, 28101740897, 28049238532, 27996117643,
  27942376646, 27888013904, 27833027856, 27777416748, 27721178767, 27664312039, 27606814828, 27548685237, 27489920993, 27430520076,
  27370480321, 27309799356, 27248474977, 27186504636, 27123886009, 27060616347, 26996693041, 26932113328, 26866874338, 26800973122,
  26734406607, 26667171585, 26599264757, 26530682701, 26461421872, 26391478605, 26320849065, 26249529415, 26177515514, 26104803056,
  26031387561, 25957264365, 25882428604, 25806875208, 25730598878, 25653594077, 25575855008, 25497375662, 25418149641, 25338170217,
  25257430304, 25175922423, 25093638659, 25010570619, 24926709375, 24842045426, 24756568546, 24670267735, 24583131092, 24495145659,
  24406297231, 24316570065, 24225946527, 24134406559, 24041926008, 23949055916, 23855856122, 23762353872, 23668454745, 23574156937,
  23479454361, 23384349441, 23288840318, 23192925112, 23096601922, 22999864441, 22902715120, 22805151998, 22707173094, 22608776406,
  22509955388, 22410703411, 22311027517, 22210934833, 22110404748, 22009430403, 21908028345, 21806191683, 21703922956, 21601243853,
  21498118599, 21394540050, 21290510698, 21186037970, 21081109661, 20975723341, 20869876542, 20763566786, 20656791553, 20549553398,
  20441849771, 20333672919, 20225020186, 20115894160, 20006292152, 19896222083, 19785670570, 19674618627, 19563074192, 19451034382,
  19338589890, 19225566412, 19112044231, 18998020332, 18883491660, 18768455116, 18652907559, 18536845804, 18420266622, 18303160834,
  18185531025, 18067373823, 17948685807, 17829463507, 17709703399, 17589395717, 17468543031, 17347141655, 17225187860, 17102677833,
  16979601249, 16855960663, 16731752106, 16606971518, 16481614787, 16355677734, 16229156110, 16102045595, 15974334870, 15846026403,
  15717115651, 15587597990, 15457468715, 15326723039, 15195443863, 15063699560, 14931308786, 14798281147, 14664596358, 14530248913,
  14395248594, 14259574305, 14123220247, 13986275530, 13848638955, 13710304334, 13571265384, 13431515660, 13291048599, 13149857516,
  13007952700, 12865309981, 12721922228, 12577782117, 12432900194, 12287250770, 12140826045, 11993636718, 11845655841, 11696932596,
  11547420114, 11397090128, 11245933621, 11093941304, 10941103669, 10787431813, 10632894812, 10477482371, 10321183935, 10163988610,
  10005907691, 9846907150, 9686975114, 9526099377, 9364301664, 9201552806, 9037787402, 8873045980, 8707302047, 8540518466,
  8372721074, 8203849687, 8033939704, 7862916703, 7690801858, 7517566348, 7343189320, 7167654831, 6990938574, 6813015036,
  6633865281, 6453465634, 6271791553, 6088819266, 5904516413, 5718878905, 5531851355, 5343401872, 5153496832, 4962100429,
  4769174391, 4574678852, 4378570165, 4180802802, 3981327312, 3780102122, 3577055228, 3372124674, 3165243252, 2956337236,
  2745325700, 2532119943, 2316621078, 2098723155, 1878294601, 1655193854, 1429258045, 1200296564, 968085459, 732350920,
  492757587, 248877832, 0]

private def c170_out : List Nat :=
[0, 188571196, 376539523, 563904949, 750667443, 936826976, 1122383519, 1307337044, 1491687524, 1675434933,
  1858579246, 2041120439, 2223058490, 2404393376, 2585125076, 2765253570, 2944778839, 3123700865, 3302019630, 3479735118,
  3656847314, 3833356203, 4009261771, 4184564005, 4359262893, 4533358424, 4706850587, 4879739373, 5052024773, 5223706779,
  5394785383, 5565260580, 5735132363, 5904400728, 6073065670, 6241127186, 6408585272, 6575439927, 6741691148, 6907338935,
  7072383286, 7236824202, 7400661682, 7563895728, 7726526340, 7888553520, 8049977270, 8210797591, 8371014487, 8530627959,
  8689638011, 8848044645, 9005847864, 9163047671, 9319644070, 9475637063, 9631026653, 9785812844, 9939995637, 10093575035,
  10246551041, 10398923656, 10550692882, 10701858719, 10852421169, 11002380231, 11151735905, 11300488189, 11448637082, 11596182580,
  11743124681, 11889463379, 12035198669, 12180330545, 12324858999, 12468784022, 12612105603, 12754823732, 12896938395, 13038449578,
  13179357265, 13319661438, 13459362077, 13598459161, 13736952667, 13874842569, 14012128839, 14148811448, 14284890363, 14420365549,
  14555236969, 14689504583, 14823168348, 14956228217, 15088684142, 15220536070, 15351783945, 15482427707, 15612467293, 15741902636,
  15870733664, 15998960302, 16126582470, 16253600082, 16380013049, 16505821275, 16631024660, 16755623097, 16879616474, 17003004672,
  17125787566, 17247965022, 17369536900, 17490503051, 17610863318, 17730617534, 17849765542, 17968307193, 18086242351, 18203570892,
  18320292699, 18436407665, 18551915691, 18666816686, 18781110567, 18894797260, 19007876697, 19120348819, 19232213574, 19343470917,
  19454120810, 19564163223, 19673598132, 19782425519, 19890645373, 19998257690, 20105262471, 20211659724, 20317449462, 20422631705,
  20527206477, 20631173810, 20734533741, 20837286312, 20939431570, 21040969566, 21141900356, 21242224002, 21341940569, 21441050126,
  21539552747, 21637448509, 21734737495, 21831419789, 21927495481, 22022964663, 22117827431, 22212083884, 22305734125, 22398778259,
  22491216395, 22583048642, 22674275117, 22764895935, 22854911214, 22944321075, 23033125639, 23121325031, 23208919377, 23295908805,
  23382293443, 23468073423, 23553248875, 23637819933, 23721786730, 23805149401, 23887908082, 23970062908, 24051614015, 24132561539,
  24212905618, 24292646387, 24371783984, 24450318544, 24528250203, 24605579096, 24682305358, 24758429122, 24833950521, 24908869687,
  24983186750, 25056901839, 25130015081, 25202526601, 25274436524, 25345744971, 25416452065, 25486557932, 25556062695, 25624966475,
  25693269388, 25760971548, 25828073065, 25894574046, 25960474593, 26025774807, 26090474786, 26154574623, 26218074406, 26280974218,
  26343274137, 26404974236, 26466074583, 26526575241, 26586476267, 26645777711, 26704479619, 26762582030, 26820084976, 26876988483,
  26933292571, 26988997254, 27044102540, 27098608428, 27152514911, 27205821972, 27258529587, 27310637724, 27362146342, 27413055390,
  27463364809, 27513074530, 27562184475, 27610694556, 27658604673, 27705914718, 27752624571, 27798734102, 27844243168, 27889151615,
  27933459277, 27977165974, 28020271514, 28062775691, 28104678287, 28145979068, 28186677786, 28226774179, 28266267967, 28305158856,
  28343446536, 28381130677, 28418210934, 28454686943, 28490558320, 28525824663, 28560485548, 28594540532, 28627989150, 28660830914,
  28693065312, 28724691808, 28755709840, 28786118820, 28815918131, 28845107127, 28873685133, 28901651441, 28929005311, 28955745966,
  28981872593, 29007384339, 29032280310, 29056559567, 29080221126, 29103263950, 29125686951, 29147488980, 29168668827, 29189225212,
  29209156779, 29228462088, 29247139605, 29265187685, 29282604553, 29299391641, 29315550363, 29331082474, 29345989882, 29360273927,
  29373935931, 29386977171, 29399398933, 29411202483, 29422389068, 29432959918, 29442916218, 29452259160, 29460989919, 29469109649,
  29476619487, 29483520525, 29489813809, 29495500420, 29500581475, 29505057964, 29508930829, 29512201105, 29514869780, 29516937852,
  29518406439, 29519276444, 29519548721, 29519224134, 29518303587, 29516787904, 29514677893, 29511974341, 29508678016, 29504789667,
  29500310053, 29495239915, 29489579942, 29483330805, 29476493185, 29469067744, 29461055186, 29452456133, 29443271091, 29433500611,
  29423145222, 29412205984, 29400682926, 29388576548, 29375887331, 29362615734, 29348762195, 29334327131, 29319310938, 29303713991,
  29287536609, 29270779123, 29253441844, 29235525059, 29217029035, 29197954015, 29178300184, 29158067741, 29137256862, 29115867700,
  29093900385, 29071354985, 29048231583, 29024530237, 29000250983, 28975393831, 28949958767, 28923945751, 28897354719, 28870185541,
  28842438101, 28814112258, 28785207845, 28755724667, 28725662502, 28695021619, 28663802685, 28632005298, 28599629114, 28566673672,
  28533138482, 28499023114, 28464327016, 28429049605, 28393190827, 28356750031, 28319726535, 28282119623, 28243928547, 28205152523,
  28165790732, 28125842423, 28085306704, 28044182649, 28002469292, 27960165737, 27917270940, 27873783819, 27829703360, 27785028398,
  27739758062, 27693891213, 27647426550, 27600362728, 27552698355, 27504431991, 27455562270, 27406087652, 27356006546, 27305317307,
  27254018237, 27202107714, 27149583925, 27096444998, 27042689001, 26988314140, 26933318460, 26877699633, 26821455584, 26764584093,
  26707082736, 26648949254, 26590181048, 26530775742, 26470730537, 26410042774, 26348709641, 26286728219, 26224095513, 26160808403,
  26096863636, 26032257868, 25966987635, 25901049349, 25834439303, 25767153622, 25699188429, 25630539545, 25561202627, 25491173160,
  25420446445, 25349017586, 25276881480, 25204032799, 25130465978, 25056175193, 24981154410, 24905397208, 24828896838, 24751646196,
  24673637786, 24594863680, 24515315475, 24434984236, 24353860456, 24271933912, 24189193607, 24105627650, 24021223101, 23935965777,
  23849839968, 23762828085, 23674910125, 23586062017, 23496826108, 23407200658, 23317245506, 23226987898, 23136333413, 23045280248,
  22953822314, 22861962036, 22769697555, 22677026991, 22583948443, 22490455604, 22396550925, 22302232445, 22207498183, 22112346137,
  22016769761, 21920762426, 21824331174, 21727483132, 21630197689, 21532467986, 21434310570, 21335718550, 21236694465, 21137260005,
  21037379393, 20937045486, 20836260776, 20735032690, 20633349023, 20531207346, 20428605189, 20325540075, 20222009484, 20118015971,
  20013556987, 19908624778, 19803216688, 19697335304, 19590977939, 19484152512, 19376845642, 19269038341, 19160738549, 19051943381,
  18942743531, 18832964695, 18722687156, 18611907900, 18500623870, 18388831968, 18276529053, 18163711941, 18050377401, 17936516256,
  17822131089, 17707218529, 17591775155, 17475797497, 17359282031, 17242218992, 17124610948, 17006454214, 16887745061, 16768479676,
  16648647734, 16528251790, 16407287875, 16285751930, 16163639842, 16040947431, 15917670449, 15793804576, 15669338493, 15544274668,
  15418608558, 15292335539, 15165450906, 15037949872, 14909915339, 14781415678, 14652269546, 14522486549, 14392046403, 14260943601,
  14129187924, 13996758278, 13863648863, 13729948789, 13595556856, 13460466878, 13324672570, 13188167488, 13050945069, 12912998628,
  12774338454, 12634940377, 12494797267, 12353901799, 12212264518, 12069859736, 11926679653, 11782734968, 11637998733, 11492520130,
  11346252290, 11199166946, 11051255082, 10902507408, 10752914415, 10602487201, 10451194842, 10299027043, 10145973249, 9992022566,
  9837186290, 9681430391, 9524742997, 9367111903, 9208558832, 9049054617, 8888533856, 8727037077, 8564537786, 8400998847,
  8236446097, 8070819352, 7904154011, 7736375652, 7567505449, 7397514581, 7226382195, 7054092349, 6880620735, 6705941839,
  6530036727, 6352881723, 6174452284, 5994724639, 5813666429, 5631273564, 5447490656, 5262285815, 5075625417, 4887473656,
  4697792260, 4506541364, 4313677320, 4119154599, 3922923751, 3724943203, 3525140951, 3323455039, 3119818259, 2914156885,
  2706389991, 2496428876, 2284174654, 2069521373, 1852337461, 1632481357, 1409790190, 1184073352, 955106889, 722616992,
  486268302, 245633189, 0]

private def c171_out : List Nat :=
[0, 187188975, 373779733, 559772257, 745166529, 929962534, 1114160257, 1297759683, 1480760799, 1663163593,
  1844968053, 2026174168, 2206781928, 2386791323, 2566202346, 2745014988, 2923229243, 3100845105, 3277862568, 3454281628,
  3630102281, 3805324524, 3979948355, 4153973772, 4327400774, 4500229361, 4672459533, 4844091291, 5015124638, 5185559575,
  5355396105, 5524634232, 5693273960, 5861315294, 6028758239, 6195602801, 6361848986, 6527496800, 6692546251, 6856997346,
  7020850093, 7184104499, 7346760573, 7508818324, 7670277761, 7831138892, 7991401727, 8151066274, 8310132543, 8468600544,
  8626470285, 8783741776, 8940415026, 9096490044, 9251966839, 9406845419, 9561125793, 9714807968, 9867891953, 10020377754,
  10172265378, 10323554832, 10474246120, 10624339248, 10773834220, 10922731040, 11071029710, 11218730232, 11365832606, 11512336833,
  11658242911, 11803550838, 11948260610, 12092372222, 12235885668, 12378800940, 12521118029, 12662836924, 12803957613, 12944480081,
  13084404312, 13223730287, 13362457987, 13500587389, 13638118469, 13775051199, 13911385550, 14047121491, 14182258986, 14316797998,
  14450738486, 14584080407, 14716823714, 14848968357, 14980514283, 15111461434, 15241809749, 15371559164, 15500709608, 15629261009,
  15757213288, 15884566362, 16011320143, 16137474538, 16263029448, 16387984769, 16512340390, 16636096194, 16759252057, 16881807848,
  17003763428, 17125118650, 17245873359, 17366027389, 17485580585, 17604532799, 17722883896, 17840633752, 17957782251, 18074329286,
  18190274758, 18305618575, 18420360653, 18534500917, 18648039298, 18760975735, 18873310174, 18985042568, 19096172877, 19206701068,
  19316627115, 19425950996, 19534672697, 19642792211, 19750309536, 19857224675, 19963537637, 20069248437, 20174357096, 20278863641,
  20382768103, 20486070520, 20588770932, 20690869387, 20792365934, 20893260629, 20993553532, 21093244705, 21192334216, 21290822137,
  21388708542, 21485993510, 21582677123, 21678759466, 21774240628, 21869120702, 21963399782, 22057077966, 22150155354, 22242632049,
  22334508158, 22425783790, 22516459054, 22606534062, 22696008927, 22784883766, 22873158695, 22960833834, 23047909303, 23134385223,
  23220261717, 23305538909, 23390216923, 23474295885, 23557775920, 23640657155, 23722939716, 23804623730, 23885709324, 23966196625,
  24046085759, 24125376853, 24204070032, 24282165421, 24359663145, 24436563328, 24512866092, 24588571558, 24663679847, 24738191077,
  24812105364, 24885422825, 24958143572, 25030267717, 25101795372, 25172726653, 25243061672, 25312800539, 25381943360, 25450490237,
  25518441271, 25585796557, 25652556187, 25718720252, 25784288839, 25849262030, 25913639902, 25977422527, 26040609974, 26103202304,
  26165199575, 26226601839, 26287409142, 26347621525, 26407239022, 26466261662, 26524689467, 26582522452, 26639760627, 26696403996,
  26752452556, 26807906296, 26862765199, 26917029238, 26970698378, 27023772578, 27076251786, 27128135942, 27179424977, 27230118812,
  27280217360, 27329720522, 27378628191, 27426940247, 27474656562, 27521776997, 27568301399, 27614229606, 27659561442, 27704296718,
  27748435235, 27791976778, 27834921119, 27877268017, 27919017216, 27960168444, 28000721415, 28040675827, 28080031362, 28118787683,
  28156944438, 28194501255, 28231457743, 28267813494, 28303568078, 28338721045, 28373271923, 28407220219, 28440565415, 28473306970,
  28505444317, 28536976862, 28567903984, 28598225033, 28627939330, 28657046163, 28685544788, 28713434426, 28740714261, 28767383438,
  28793441060, 28818886189, 28843717837, 28867934969, 28891536496, 28914521271, 28936888085, 28958635660, 28979762643, 29000267598,
  29020148995, 29039405196, 29058034433, 29076038116, 29093417634, 29110174360, 29126310007, 29141826439, 29156724956, 29171006840,
  29184673330, 29197725673, 29210165095, 29221992807, 29233209999, 29243817820, 29253817424, 29263209948, 29271996511, 29280178214,
  29287756112, 29294731216, 29301104572, 29306877262, 29312050241, 29316624417, 29320600791, 29323980318, 29326763961, 29328952805,
  29330547719, 29331549526, 29331959057, 29331777184, 29331004701, 29329642383, 29327690987, 29325151250, 29322023891, 29318309639,
  29314009204, 29309123247, 29303652409, 29297597342, 29290958680, 29283737098, 29275933190, 29267547434, 29258580353, 29249032450,
  29238904754, 29228197271, 29216910474, 29205044818, 29192600735, 29179578639, 29165978921, 29151801952, 29137048081, 29121717603,
  29105810826, 29089328035, 29072269495, 29054635448, 29036426115, 29017641658, 28998282253, 28978348053, 28957839190, 28936755771,
  28915097843, 28892865467, 28870058681, 28846677499, 28822721911, 28798191882, 28773087353, 28747408240, 28721154393, 28694325678,
  28666921934, 28638942975, 28610388588, 28581258533, 28551553057, 28521272805, 28490417357, 28458986353, 28426979316, 28394395739,
  28361235176, 28327497060, 28293180793, 28258286301, 28222812921, 28186759955, 28150126674, 28112912315, 28075116081, 28036737141,
  27997774729, 27958227941, 27918095838, 27877377444, 27836071848, 27794177997, 27751694796, 27708621221, 27664956095, 27620698536,
  27575847393, 27530401357, 27484359073, 27437719141, 27390480112, 27342640611, 27294199090, 27245153950, 27195503540, 27145246154,
  27094380164, 27042903750, 26990815035, 26938112080, 26884793086, 26830856094, 26776298773, 26721119042, 26665314679, 26608883257,
  26551822514, 26494129850, 26435802886, 26376838823, 26317235002, 26256988610, 26196096730, 26134556367, 26072364403, 26009517589,
  25946012583, 25881845924, 25817014030, 25751513198, 25685339560, 25618489245, 25550958081, 25482741735, 25413835701, 25344235291,
  25273935621, 25202931601, 25131217917, 25058789019, 24985639101, 24911762147, 24837151755, 24761801199, 24685703399, 24608850885,
  24531235757, 24452849644, 24373683644, 24293728288, 24212973394, 24131408010, 24049020297, 23965797369, 23881725108, 23796787875,
  23710968162, 23624246064, 23536597629, 23448563124, 23360140818, 23271328971, 23182187422, 23092743417, 23002902535, 22912662973,
  22822018642, 22730971967, 22639521089, 22547664128, 22455399183, 22362719947, 22269628871, 22176123994, 22082203335, 21987864892,
  21893102119, 21797908387, 21702290738, 21606256299, 21509784459, 21412868359, 21315524546, 21217746129, 21119535647, 21020914790,
  20921847781, 20822327477, 20722356370, 20621941887, 20521071823, 20419743748, 20317955194, 20215703683, 20112986695, 20009806785,
  19906161403, 19802042796, 19697448308, 19592380527, 19486836765, 19380824941, 19274331674, 19167337976, 19059851787, 18951870222,
  18843483975, 18734518742, 18625054806, 18515089152, 18404618725, 18293640426, 18182151114, 18070147604, 17957626667, 17844579125,
  17731007561, 17616908604, 17502278833, 17387114778, 17271412915, 17155163479, 17038369038, 16921025907, 16803130357, 16684678575,
  16565660236, 16446077895, 16325927583, 16205205241, 16083906756, 15962027948, 15839564569, 15716512299, 15592859819, 15468609597,
  15343757090, 15218297674, 15092226644, 14965539213, 14838318283, 14710632225, 14582299696, 14453330302, 14323703758, 14193414559,
  14062472485, 13930856442, 13798560629, 13665674158, 13532095828, 13397819452, 13262838747, 13127147268, 12990738452, 12853605614,
  12715759043, 12577174569, 12437845062, 12297763197, 12156939519, 12015348340, 11872981860, 11729850778, 11585928146, 11441263146,
  11295808909, 11149537168, 11002438907, 10854504836, 10705725446, 10556111835, 10405633079, 10254278883, 10102038692, 9948901612,
  9794878939, 9639936643, 9484062852, 9327245360, 9169505892, 9010815280, 8851108121, 8690424945, 8528739257, 8366013921,
  8202274774, 8037461632, 7871609894, 7704645138, 7536588538, 7367411273, 7197092490, 7025616247, 6852958236, 6679092943,
  6504001434, 6327660033, 6150044197, 5971130155, 5790885548, 5609306285, 5426336980, 5241945742, 5056098947, 4868760789,
  4679892996, 4489455703, 4297405262, 4103696144, 3908278899, 3711111954, 3512123305, 3311250996, 3108427819, 2903580048,
  2696626757, 2487479245, 2276038626, 2062198948, 1845828639, 1626786138, 1404908574, 1180005338, 951852478, 720176184,
  484641096, 244819586, 0]

private def c172_m0 : List Nat :=
[0, 185127090, 369662086, 553604997, 736955833, 919714603, 1101881318, 1283455990, 1464438631, 1644829254,
  1824627872, 2003834499, 2182449150, 2360471840, 2537902584, 2714741400, 2890988304, 3066643313, 3241706446, 3416177721,
  3590057158, 3763344776, 3936040595, 4108144635, 4279656918, 4450577466, 4620906300, 4790643443, 4959788917, 5128342746,
  5296304953, 5463675562, 5630454598, 5796642084, 5962238045, 6127242506, 6291655492, 6455477029, 6618707141, 6781345854,
  6943393193, 7104849184, 7265713851, 7425987220, 7585669317, 7744760166, 7903259792, 8061168220, 8218485474, 8375211578,
  8531346556, 8686890431, 8841843226, 8996204964, 9149975666, 9303155354, 9455744048, 9607741768, 9759148534, 9909964364,
  10060189275, 10209823284, 10358866407, 10507318659, 10655180053, 10802450601, 10949130315, 11095219204, 11240717278, 11385624543,
  11529941005, 11673666668, 11816801534, 11959345604, 12101298877, 12242661349, 12383433016, 12523613870, 12663203903, 12802203102,
  12940611454, 13078428942, 13215655547, 13352291248, 13488336020, 13623789836, 13758652666, 13892924476, 14026605229, 14159694884,
  14292193398, 14424100723, 14555416808, 14686141597, 14816275030, 14945817043, 15074767567, 15203126528, 15330893848, 15458069442,
  15584653221, 15710645089, 15836044944, 15960852679, 16085068178, 16208691320, 16331721975, 16454160004, 16576005262, 16697257592,
  16817916847, 16937982889, 17057455587, 17176334821, 17294620479, 17412312461, 17529410675, 17645915036, 17761825467, 17877141898,
  17991864267, 18105992518, 18219526603, 18332466479, 18444812112, 18556563472, 18667720537, 18778283291, 18888251724, 18997625831,
  19106405613, 19214591078, 19322182238, 19429179110, 19535581717, 19641390087, 19746604253, 19851224254, 19955250133, 20058681938,
  20161519721, 20263763538, 20365413450, 20466469522, 20566931821, 20666800419, 20766075392, 20864756818, 20962844780, 21060339363,
  21157240655, 21253548748, 21349263736, 21444385716, 21538914789, 21632851056, 21726194622, 21818945593, 21911104080, 22002670194,
  22093644048, 22184025756, 22273815433, 22363013197, 22451619167, 22539633462, 22627056204, 22713887515, 22800127517, 22885776334,
  22970834090, 23055300910, 23139176918, 23222462239, 23305156999, 23387261322, 23468775334, 23549699159, 23630032920, 23709776742,
  23788930746, 23867495055, 23945469790, 24022855070, 24099651014, 24175857739, 24251475360, 24326503992, 24400943746, 24474794733,
  24548057061, 24620730836, 24692816164, 24764313155, 24835221915, 24905542547, 24975275151, 25044419824, 25112976658, 25180945742,
  25248327161, 25315120999, 25381327335, 25446946243, 25511977793, 25576422050, 25640279073, 25703548916, 25766231629, 25828327256,
  25889835834, 25950757395, 26011091965, 26070839564, 26130000206, 26188573897, 26246560637, 26303960422, 26360773239, 26416999068,
  26472637882, 26527689646, 26582154315, 26636031838, 26689322154, 26742025194, 26794140878, 26845669119, 26896609818, 26946962869,
  26996728153, 27045905541, 27094494896, 27142496068, 27189908895, 27236733204, 27282968810, 27328615515, 27373673109, 27418141367,
  27462020053, 27505308915, 27548007687, 27590116089, 27631633825, 27672560583, 27712896035, 27752639835, 27791791622, 27830351014,
  27868317613, 27905691000, 27942470736, 27978656363, 28014247401, 28049243348, 28083643678, 28117447841, 28150655262, 28183265339,
  28215277444, 28246690920, 28277505079, 28307719204, 28337332543, 28366344311, 28394753686, 28422559807, 28449761772, 28476358637,
  28502349411, 28527733054, 28552508473, 28576674518, 28600229977, 28623173570, 28645503943, 28667219660, 28688319191, 28708800901,
  28728663024, 28747906929, 28766533964, 28784545462, 28801942736, 28818727441, 28834901380, 28850465796, 28865421915, 28879770920,
  28893514002, 28906652334, 28919187070, 28931119348, 28942450262, 28953180914, 28963312388, 28972845750, 28981782049, 28990122289,
  28997867430, 29005018466, 29011576429, 29017542224, 29022916711, 29027700841, 29031895520, 29035501662, 29038520304, 29040952267,
  29042798327, 29044059269, 29044735917, 29044829020, 29044339307, 29043267490, 29041614261, 29039380295, 29036566276, 29033172871,
  29029200697, 29024650352, 29019522445, 29013817568, 29007536353, 29000679352, 28993247004, 28985239790, 28976658172, 28967503137,
  28957774653, 28947473154, 28936599054, 28925152748, 28913134611, 28900544995, 28887384234, 28873652640, 28859350470, 28844477995,
  28829035464, 28813023106, 28796441127, 28779289712, 28761568988, 28743279096, 28724420156, 28704992264, 28684995494, 28664429860,
  28643295390, 28621592089, 28599319938, 28576478895, 28553068893, 28529089842, 28504541627, 28479424066, 28453736995, 28427480223,
  28400653534, 28373256686, 28345289409, 28316751919, 28287644826, 28257967683, 28227720102, 28196901579, 28165511581, 28133549634,
  28101015145, 28067907491, 28034226570, 27999971692, 27965142136, 27929737149, 27893755943, 27857197698, 27820061560, 27782346738,
  27744052307, 27705177305, 27665720734, 27625681662, 27585059013, 27543851673, 27502058595, 27459678583, 27416710733, 27373153875,
  27329006680, 27284267774, 27238935739, 27193009108, 27146486488, 27099366315, 27051646972, 27003326792, 26954404054, 26904877113,
  26854744134, 26804003225, 26752652434, 26700689947, 26648113790, 26594921621, 26541111347, 26486680732, 26431627339, 26375948895,
  26319642789, 26262706633, 26205137618, 26146933076, 26088090186, 26028606023, 25968477585, 25907701748, 25846275257, 25784194765,
  25721456808, 25658057799, 25593994033, 25529261639, 25463856746, 25397775181, 25331012612, 25263564535, 25195426265, 25126592922,
  25057059421, 24986820455, 24915870482, 24844203704, 24771814116, 24698695330, 24624840633, 24550242962, 24474894865, 24398788464,
  24321915411, 24244266831, 24165833285, 24086604623, 24006569932, 23925717416, 23844034238, 23761506335, 23678118132, 23593852197,
  23508688711, 23422603835, 23336134594, 23249279284, 23162036173, 23074403521, 22986441167, 22898176356, 22809514668, 22720454300,
  22630989163, 22541121683, 22450850000, 22360172233, 22269086482, 22177586440, 22085674558, 21993348876, 21900607411, 21807448162,
  21713864584, 21619850046, 21525411592, 21430556348, 21335263702, 21239526796, 21143362178, 21046762955, 20949731667, 20852290004,
  20754402190, 20656061081, 20557269168, 20458033880, 20358343011, 20258194131, 20157584771, 20056512454, 19954974661, 19852973945,
  19750507758, 19647568346, 19544153053, 19440264467, 19335899899, 19231067270, 19125753197, 19019938693, 18913631698, 18806829328,
  18699622275, 18591836236, 18483551494, 18374765035, 18265473802, 18155674698, 18045364581, 17934540266, 17823198523, 17711330175,
  17598937805, 17486018042, 17372567465, 17258582604, 17144059935, 17028989693, 16913374446, 16797210509, 16680494153, 16563221566,
  16445382421, 16326979274, 16208008156, 16088465008, 15968345717, 15847646103, 15726361919, 15604488844, 15482015558, 15358944530,
  15235271217, 15110990995, 14986099159, 14860590923, 14734549187, 14608042324, 14480888989, 14353098789, 14224651440, 14095541435,
  13965778555, 13835341706, 13704225088, 13572517811, 13440118676, 13307021495, 13173219985, 13038707701, 12903478079, 12767524435,
  12630857058, 12493451778, 12355301465, 12216398794, 12076754311, 11936342326, 11795155040, 11653203152, 11510459714, 11366973908,
  11222698865, 11077606318, 10931687251, 10784932374, 10637332179, 10488897763, 10339598201, 10189423199, 10038362203, 9886404317,
  9733560838, 9579797736, 9425103139, 9269464842, 9112904569, 8955393151, 8796865187, 8637361205, 8476854711, 8315308570,
  8152748617, 7989114669, 7824442125, 7658656563, 7491779157, 7323781086, 7154641497, 6984344448, 6812865631, 6640179533,
  6466267218, 6291105011, 6114668369, 5936933522, 5757868109, 5577468041, 5395677930, 5212465886, 5027798285, 4841639321,
  4653950722, 4464692623, 4273821376, 4081291453, 3887053402, 3691065651, 3493256197, 3293563082, 3091919099, 2888250522,
  2682476425, 2474508107, 2264246682, 2051586198, 1836395083, 1618531776, 1397833406, 1174109365, 947135699, 716638600,
  482282707, 243640392, 0]

private def c172_out : List Nat :=
[0, 185118636, 369645204, 553579713, 736922173, 919672594, 1101830986, 1283397362, 1464371734, 1644754114,
  1824544516, 2003742954, 2182349443, 2360363999, 2537786637, 2714617374, 2890856227, 3066503214, 3241558352, 3416021661,
  3589893160, 3763172868, 3935860806, 4107956995, 4279461455, 4450374209, 4620695278, 4790424685, 4959562453, 5128108606,
  5296063167, 5463426159, 5630197608, 5796377537, 5961965971, 6126962936, 6291368456, 6455182557, 6618405264, 6781036602,
  6943076597, 7104525275, 7265382660, 7425648779, 7585323656, 7744407317, 7902899786, 8060801089, 8218111249, 8374830291,
  8530958239, 8686495116, 8841440945, 8995795749, 9149559549, 9302732367, 9455314224, 9607305140, 9758705134, 9909514224,
  10059732428, 10209359763, 10358396245, 10506841888, 10654696706, 10801960712, 10948633917, 11094716331, 11240207962, 11385108818,
  11529418904, 11673138225, 11816266783, 11958804578, 12100751610, 12242107876, 12382873370, 12523048086, 12662632014, 12801625143,
  12940027459, 13077838945, 13215059583, 13351689351, 13487728225, 13623176177, 13758033177, 13892299192, 14025974184, 14159058114,
  14291550937, 14423452606, 14554763070, 14685482273, 14815610155, 14945146652, 15074091695, 15202445211, 15330207120, 15457377339,
  15583955778, 15709942342, 15835336928, 15960139429, 16084349730, 16207967709, 16330993237, 16453426175, 16575266377, 16696513687,
  16817167958, 16937229051, 17056696837, 17175571194, 17293852011, 17411539188, 17528632632, 17645132260, 17761037994, 17876349764,
  17991067508, 18105191170, 18218720701, 18331656060, 18443997211, 18555744126, 18666896782, 18777455163, 18887419259, 18996789065,
  19105564583, 19213745819, 19321332786, 19428325502, 19534723989, 19640528275, 19745738393, 19850354382, 19954376285, 20057804150,
  20160638029, 20262877979, 20364524060, 20465576337, 20566034877, 20665899752, 20765171038, 20863848814, 20961933161, 21059424165,
  21156321915, 21252626501, 21348338018, 21443456564, 21537982238, 21631915142, 21725255381, 21818003061, 21910158293, 22001721188,
  22092691858, 22183070418, 22272856983, 22362051670, 22450654599, 22538665889, 22626085661, 22712914038, 22799151142, 22884797096,
  22969852024, 23054316051, 23138189302, 23221471902, 23304163976, 23386265649, 23467777045, 23548698289, 23629029505, 23708770817,
  23787922347, 23866484216, 23944456546, 24021839456, 24098633065, 24174837490, 24250452846, 24325479247, 24399916806, 24473765632,
  24547025833, 24619697516, 24691780786, 24763275754, 24834182525, 24904501203, 24974231888, 25043374675, 25111929658, 25179896925,
  25247276561, 25314068650, 25380273271, 25445890498, 25510920401, 25575363044, 25639218487, 25702486784, 25765167985, 25827262133,
  25888769266, 25949689415, 26010022607, 26069768862, 26128928192, 26187500605, 26245486100, 26302884673, 26359696311, 26415920994,
  26471558695, 26526609379, 26581073001, 26634949509, 26688238843, 26740940933, 26793055701, 26844583057, 26895522904, 26945875135,
  26995639631, 27044816264, 27093404896, 27141405377, 27188817545, 27235641227, 27281876238, 27327522380, 27372579442, 27417047200,
  27460925418, 27504213843, 27546912210, 27589020238, 27630537631, 27671464077, 27711799248, 27751542799, 27790694367, 27829253572,
  27867220014, 27904593275, 27941372916, 27977558479, 28013149483, 28048145426, 28082545783, 28116350003, 28149557511, 28182167706,
  28214179959, 28245593613, 28276407980, 28306622343, 28336235950, 28365248016, 28393657718, 28421464196, 28448666548, 28475263829,
  28501255048, 28526639165, 28551415088, 28575581666, 28599137686, 28622081870, 28644412863, 28666129229, 28687229438, 28707711854,
  28727574712, 28746819380, 28765447207, 28783459525, 28800857647, 28817643227, 28833818069, 28849383415, 28864340492, 28878690482,
  28892434576, 28905573947, 28918109749, 28930043120, 28941375153, 28952106950, 28962239595, 28971774154, 28980711675, 28989053163,
  28996799577, 29003951912, 29010511200, 29016478345, 29021854206, 29026639735, 29030835837, 29034443427, 29037463541, 29039897000,
  29041744580, 29043007066, 29043685282, 29043779976, 29043291878, 29042221699, 29040570132, 29038337851, 29035525540, 29032133865,
  29028163444, 29023614874, 29018488765, 29012785708, 29006506336, 28999651200, 28992220738, 28984215432, 28975635744, 28966482660,
  28956756148, 28946456643, 28935584559, 28924140290, 28912124210, 28899536672, 28886378009, 28872648534, 28858348503, 28843478187,
  28828037836, 28812027677, 28795447917, 28778298741, 28760580276, 28742292663, 28723436021, 28704010447, 28684016014, 28663452736,
  28642320641, 28620619734, 28598349996, 28575511385, 28552103834, 28528127252, 28503581524, 28478466469, 28452781922, 28426527692,
  28399703563, 28372309292, 28344344610, 28315809732, 28286705269, 28257030774, 28226785858, 28195970017, 28164582718, 28132623487,
  28100091731, 28066986827, 28033308673, 27999056579, 27964229824, 27928827653, 27892849280, 27856293885, 27819160612, 27781448672,
  27743157139, 27704285051, 27664831409, 27624795282, 27584175593, 27542971229, 27501181142, 27458804137, 27415839309, 27372285488,
  27328141345, 27283405507, 27238076554, 27192153020, 27145633512, 27098516465, 27050800263, 27002483239, 26953563671, 26904039914,
  26853910133, 26803172437, 26751824873, 26699865626, 26647292723, 26594103822, 26540296829, 26485869510, 26430819426, 26375144305,
  26318841535, 26261908728, 26204343075, 26146141908, 26087302407, 26027821645, 25967696622, 25906924213, 25845501162, 25783424123,
  25720689632, 25657294101, 25593233826, 25528504936, 25463103558, 25397025521, 25330266492, 25262821967, 25194687261, 25125857494,
  25056327582, 24986092216, 24915145855, 24843482701, 24771096749, 24697981610, 24624130572, 24549536571, 24474192156, 24398089448,
  24321220099, 24243575234, 24165145414, 24085920490, 24005889548, 23925040791, 23843361383, 23760837261, 23677452850, 23593190717,
  23508031045, 23421949992, 23335484575, 23248633088, 23161393800, 23073764971, 22985806440, 22897545453, 22808887589, 22719831045,
  22630369732, 22540506075, 22450238215, 22359564272, 22268482345, 22176986127, 22085078069, 21992756210, 21900018569, 21806863144,
  21713283389, 21619272675, 21524838044, 21429986623, 21334697801, 21238964719, 21142803924, 21046208525, 20949181061, 20851743221,
  20753859230, 20655521944, 20556733855, 20457502390, 20357815344, 20257670287, 20157064751, 20055996258, 19954462288, 19852465396,
  19750003032, 19647067443, 19543655973, 19439771210, 19335410466, 19230581660, 19125271411, 19019460731, 18913157560, 18806359013,
  18699155784, 18591373569, 18483092651, 18374310015, 18265022606, 18155227325, 18044921031, 17934100539, 17822762620, 17710898096,
  17598509550, 17485593611, 17372146858, 17258165821, 17143646976, 17028580557, 16912969134, 16796809021, 16680096489, 16562827725,
  16444992404, 16326593081, 16207625787, 16088086463, 15967970996, 15847275206, 15725994845, 15604125593, 15481656131, 15358588927,
  15234919438, 15110643040, 14985755028, 14860250615, 14734212702, 14607709662, 14480560151, 14352773775, 14224330249, 14095224068,
  13965465012, 13835031987, 13703919192, 13572215739, 13439820427, 13306727069, 13172929382, 13038420921, 12903195123, 12767245303,
  12630581750, 12493180294, 12355033805, 12216134958, 12076494298, 11936086137, 11794902675, 11652954611, 11510214997, 11366733015,
  11222461796, 11077373073, 10931457830, 10784706777, 10637110405, 10488679812, 10339384074, 10189212896, 10038155723, 9886201661,
  9733362006, 9579602728, 9424911955, 9269277481, 9112721031, 8955213437, 8796689296, 8637189137, 8476686467, 8315144149,
  8152588020, 7988957896, 7824289176, 7658507438, 7491633856, 7323639609, 7154503844, 6984210619, 6812735626, 6640053351,
  6466144860, 6290986477, 6114553659, 5936822635, 5757761046, 5577364801, 5395578514, 5212370294, 5027706517, 4841551377,
  4653866602, 4464612326, 4273744903, 4081218803, 3886984576, 3691000649, 3493195018, 3293505727, 3091865568, 2888200815,
  2682430542, 2474466048, 2264208447, 2051551787, 1836364496, 1618505012, 1397810466, 1174090248, 947120406, 716627130,
  482275060, 243636568, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 622 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 492 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 103736253 104540410 1000000 tailC_130_1024 492 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 343773745365 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    343773745365 * 804157 ^ 120 ≤ 2 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 622, (runPrimalTours 622 130 1024 120 (gsInitList180 622)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 622) (b := 130) (epsP := 1024) (s_sub_b := 492) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 103736253) (bp := 104540410) (p := 804157) (q := 1000000)
    (D := 1000000000) (A := 343773745365) (B := 2) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 622 169 44000 5 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 453) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 622 170 44000 4 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 452) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 622 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 451) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 622 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 450) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 622 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 450) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 622 172 44000 18 c171_out = c172_out := by
  have ha0 : runPrimalTours 622 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 622 172 44000 18 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 622 172 44000 t c171_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 622 172 44000 14 4 c171_out).trans
        ((congrArg (runPrimalTours 622 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 622 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 622 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 185117067 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 622 W14_D_FIN W14_EPS_172 (runCone 622 w14OuterCone c172_out) = 185117067 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 185117067 D24 (2488670 * 2488670) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 622 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 622 622 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 622 622 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 622, (gsSchedUQ24_180 622 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 622 w14OuterStages = (runPrimalTours 622 172 W14_EPS_172 18 (runPrimalTours 622 171 W14_EPS_172 2 (runPrimalTours 622 170 W14_EPS_172 4 (runPrimalTours 622 169 W14_EPS_172 5 (runPrimalTours 622 130 W14_EPS_PRE 120 (gsInitList180 622)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 622 w14OuterStages = (runPrimalTours 622 172 44000 18 (runPrimalTours 622 171 44000 2 (runPrimalTours 622 170 44000 4 (runPrimalTours 622 169 44000 5 (runPrimalTours 622 130 1024 120 (gsInitList180 622)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 622, (runPrimalTours 622 169 44000 5 (runPrimalTours 622 130 1024 120 (gsInitList180 622))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  have h2 : ∀ r ≤ 622, (runPrimalTours 622 170 44000 4 (runPrimalTours 622 169 44000 5 (runPrimalTours 622 130 1024 120 (gsInitList180 622)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  have h3 : ∀ r ≤ 622, (runPrimalTours 622 171 44000 2 (runPrimalTours 622 170 44000 4 (runPrimalTours 622 169 44000 5 (runPrimalTours 622 130 1024 120 (gsInitList180 622))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 622 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 622) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 622) (le_refl 622)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 622) (le_refl 622)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 185117067 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 622 W14_D_FIN W14_EPS_172
            (runCone 622 w14OuterCone (gsSchedUQ24_180 622 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 622 W14_D_FIN W14_EPS_172 (runCone 622 w14OuterCone c172_out) := hmono_n
      _ = 185117067 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((185117067 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2488670 * 2488670 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
