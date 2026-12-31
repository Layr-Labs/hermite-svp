import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 625` Hermite Multiplier (`gamma = 2554962 / 10000 = 255.496200`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x1 -> 170x6 -> 171x3 -> 172x18` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `185999170` (`gamma_exact = 255.496121 <= 255.496200`).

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
def W14_GAMMA_NUM : Nat := 2554962
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 6 W14_EPS_172
  , .primal 171 3 W14_EPS_172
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
[0, 1576154112, 3147256448, 4713307008, 6274305792, 7830252800, 9381148032, 10926991488, 12467783168, 14003523072,
  15534211200, 17059847552, 18580432128, 20095964928, 21606445952, 23111875200, 24612252672, 26107578368, 27597852288, 29083074432,
  30563244800, 32038363392, 33508430208, 34973445248, 36433408512, 37888320000, 39338179712, 40782987648, 42222743808, 43657448192,
  45087100800, 46511701632, 47931250688, 49345747968, 50755193472, 52159587200, 53558929152, 54953219328, 56342457728, 57726644352,
  59105779200, 60479862272, 61848893568, 63212873088, 64571800832, 65925676800, 67274500992, 68618273408, 69956994048, 71290662912,
  72619280000, 73942845312, 75261358848, 76574820608, 77883230592, 79186588800, 80484895232, 81778149888, 83066352768, 84349503872,
  85627603200, 86900650752, 88168646528, 89431590528, 90689482752, 91942323200, 93190111872, 94432848768, 95670533888, 96903167232,
  98130748800, 99353278592, 100570756608, 101783182848, 102990557312, 104192880000, 105390150912, 106582370048, 107769537408, 108951652992,
  110128716800, 111300728832, 112467689088, 113629597568, 114786454272, 115938259200, 117085012352, 118226713728, 119363363328, 120494961152,
  121621507200, 122743001472, 123859443968, 124970834688, 126077173632, 127178460800, 128274696192, 129365879808, 130452011648, 131533091712,
  132609120000, 133680096512, 134746021248, 135806894208, 136862715392, 137913484800, 138959202432, 139999868288, 141035482368, 142066044672,
  143091555200, 144112013952, 145127420928, 146137776128, 147143079552, 148143331200, 149138531072, 150128679168, 151113775488, 152093820032,
  153068812800, 154038753792, 155003643008, 155963480448, 156918266112, 157868000000, 158812682112, 159752312448, 160686891008, 161616417792,
  162540892800, 163460316032, 164374687488, 165284007168, 166188275072, 167087491200, 167981655552, 168870768128, 169754828928, 170633837952,
  171507795200, 172376700672, 173240554368, 174099356288, 174953106432, 175801804800, 176645451392, 177484046208, 178317589248, 179146080512,
  179969520000, 180787907712, 181601243648, 182409527808, 183212760192, 184010940800, 184804069632, 185592146688, 186375171968, 187153145472,
  187926067200, 188693937152, 189456755328, 190214521728, 190967236352, 191714899200, 192457510272, 193195069568, 193927577088, 194655032832,
  195377436800, 196094788992, 196807089408, 197514338048, 198216534912, 198913680000, 199605773312, 200292814848, 200974804608, 201651742592,
  202323628800, 202990463232, 203652245888, 204308976768, 204960655872, 205607283200, 206248858752, 206885382528, 207516854528, 208143274752,
  208764643200, 209380959872, 209992224768, 210598437888, 211199599232, 211795708800, 212386766592, 212972772608, 213553726848, 214129629312,
  214700480000, 215266278912, 215827026048, 216382721408, 216933364992, 217478956800, 218019496832, 218554985088, 219085421568, 219610806272,
  220131139200, 220646420352, 221156649728, 221661827328, 222161953152, 222657027200, 223147049472, 223632019968, 224111938688, 224586805632,
  225056620800, 225521384192, 225981095808, 226435755648, 226885363712, 227329920000, 227769424512, 228203877248, 228633278208, 229057627392,
  229476924800, 229891170432, 230300364288, 230704506368, 231103596672, 231497635200, 231886621952, 232270556928, 232649440128, 233023271552,
  233392051200, 233755779072, 234114455168, 234468079488, 234816652032, 235160172800, 235498641792, 235832059008, 236160424448, 236483738112,
  236802000000, 237115210112, 237423368448, 237726475008, 238024529792, 238317532800, 238605484032, 238888383488, 239166231168, 239439027072,
  239706771200, 239969463552, 240227104128, 240479692928, 240727229952, 240969715200, 241207148672, 241439530368, 241666860288, 241889138432,
  242106364800, 242318539392, 242525662208, 242727733248, 242924752512, 243116720000, 243303635712, 243485499648, 243662311808, 243834072192,
  244000780800, 244162437632, 244319042688, 244470595968, 244617097472, 244758547200, 244894945152, 245026291328, 245152585728, 245273828352,
  245390019200, 245501158272, 245607245568, 245708281088, 245804264832, 245895196800, 245981076992, 246061905408, 246137682048, 246208406912,
  246274080000, 246334701312, 246390270848, 246440788608, 246486254592, 246526668800, 246562031232, 246592341888, 246617600768, 246637807872,
  246652963200, 246663066752, 246668118528, 246668118528, 246663066752, 246652963200, 246637807872, 246617600768, 246592341888, 246562031232,
  246526668800, 246486254592, 246440788608, 246390270848, 246334701312, 246274080000, 246208406912, 246137682048, 246061905408, 245981076992,
  245895196800, 245804264832, 245708281088, 245607245568, 245501158272, 245390019200, 245273828352, 245152585728, 245026291328, 244894945152,
  244758547200, 244617097472, 244470595968, 244319042688, 244162437632, 244000780800, 243834072192, 243662311808, 243485499648, 243303635712,
  243116720000, 242924752512, 242727733248, 242525662208, 242318539392, 242106364800, 241889138432, 241666860288, 241439530368, 241207148672,
  240969715200, 240727229952, 240479692928, 240227104128, 239969463552, 239706771200, 239439027072, 239166231168, 238888383488, 238605484032,
  238317532800, 238024529792, 237726475008, 237423368448, 237115210112, 236802000000, 236483738112, 236160424448, 235832059008, 235498641792,
  235160172800, 234816652032, 234468079488, 234114455168, 233755779072, 233392051200, 233023271552, 232649440128, 232270556928, 231886621952,
  231497635200, 231103596672, 230704506368, 230300364288, 229891170432, 229476924800, 229057627392, 228633278208, 228203877248, 227769424512,
  227329920000, 226885363712, 226435755648, 225981095808, 225521384192, 225056620800, 224586805632, 224111938688, 223632019968, 223147049472,
  222657027200, 222161953152, 221661827328, 221156649728, 220646420352, 220131139200, 219610806272, 219085421568, 218554985088, 218019496832,
  217478956800, 216933364992, 216382721408, 215827026048, 215266278912, 214700480000, 214129629312, 213553726848, 212972772608, 212386766592,
  211795708800, 211199599232, 210598437888, 209992224768, 209380959872, 208764643200, 208143274752, 207516854528, 206885382528, 206248858752,
  205607283200, 204960655872, 204308976768, 203652245888, 202990463232, 202323628800, 201651742592, 200974804608, 200292814848, 199605773312,
  198913680000, 198216534912, 197514338048, 196807089408, 196094788992, 195377436800, 194655032832, 193927577088, 193195069568, 192457510272,
  191714899200, 190967236352, 190214521728, 189456755328, 188693937152, 187926067200, 187153145472, 186375171968, 185592146688, 184804069632,
  184010940800, 183212760192, 182409527808, 181601243648, 180787907712, 179969520000, 179146080512, 178317589248, 177484046208, 176645451392,
  175801804800, 174953106432, 174099356288, 173240554368, 172376700672, 171507795200, 170633837952, 169754828928, 168870768128, 167981655552,
  167087491200, 166188275072, 165284007168, 164374687488, 163460316032, 162540892800, 161616417792, 160686891008, 159752312448, 158812682112,
  157868000000, 156918266112, 155963480448, 155003643008, 154038753792, 153068812800, 152093820032, 151113775488, 150128679168, 149138531072,
  148143331200, 147143079552, 146137776128, 145127420928, 144112013952, 143091555200, 142066044672, 141035482368, 139999868288, 138959202432,
  137913484800, 136862715392, 135806894208, 134746021248, 133680096512, 132609120000, 131533091712, 130452011648, 129365879808, 128274696192,
  127178460800, 126077173632, 124970834688, 123859443968, 122743001472, 121621507200, 120494961152, 119363363328, 118226713728, 117085012352,
  115938259200, 114786454272, 113629597568, 112467689088, 111300728832, 110128716800, 108951652992, 107769537408, 106582370048, 105390150912,
  104192880000, 102990557312, 101783182848, 100570756608, 99353278592, 98130748800, 96903167232, 95670533888, 94432848768, 93190111872,
  91942323200, 90689482752, 89431590528, 88168646528, 86900650752, 85627603200, 84349503872, 83066352768, 81778149888, 80484895232,
  79186588800, 77883230592, 76574820608, 75261358848, 73942845312, 72619280000, 71290662912, 69956994048, 68618273408, 67274500992,
  65925676800, 64571800832, 63212873088, 61848893568, 60479862272, 59105779200, 57726644352, 56342457728, 54953219328, 53558929152,
  52159587200, 50755193472, 49345747968, 47931250688, 46511701632, 45087100800, 43657448192, 42222743808, 40782987648, 39338179712,
  37888320000, 36433408512, 34973445248, 33508430208, 32038363392, 30563244800, 29083074432, 27597852288, 26107578368, 24612252672,
  23111875200, 21606445952, 20095964928, 18580432128, 17059847552, 15534211200, 14003523072, 12467783168, 10926991488, 9381148032,
  7830252800, 6274305792, 4713307008, 3147256448, 1576154112, 0]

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
[0, 225399243, 450078999, 674039266, 897280041, 1119801321, 1341603104, 1562685387, 1783048167, 2002691440,
  2221615204, 2439819456, 2657304192, 2874069410, 3090115106, 3305441276, 3520047918, 3733935028, 3947102603, 4159550639,
  4371279133, 4582288083, 4792577485, 5002147336, 5210997633, 5419128373, 5626539553, 5833231171, 6039203224, 6244455710,
  6448988626, 6652801970, 6855895741, 7058269936, 7259924554, 7460859594, 7661075054, 7860570933, 8059347231, 8257403947,
  8454741081, 8651358632, 8847256601, 9042434988, 9236893793, 9430633018, 9623652664, 9815952732, 10007533224, 10198394142,
  10388535488, 10577957265, 10766659476, 10954642123, 11141905210, 11328448741, 11514272720, 11699377151, 11883762038, 12067427386,
  12250373201, 12432599487, 12614106250, 12794893496, 12974961231, 13154309461, 13332938193, 13510847433, 13688037189, 13864507467,
  14040258275, 14215289620, 14389601510, 14563193952, 14736066954, 14908220525, 15079654672, 15250369403, 15420364726, 15589640650,
  15758197182, 15926034331, 16093152104, 16259550509, 16425229554, 16590189247, 16754429595, 16917950605, 17080752284, 17242834639,
  17404197676, 17564841400, 17724765817, 17883970932, 18042456750, 18200223274, 18357270507, 18513598452, 18669207110, 18824096482,
  18978266568, 19131717368, 19284448879, 19436461097, 19587754019, 19738327638, 19888181948, 20037316940, 20185732603, 20333428926,
  20480405895, 20626663495, 20772201709, 20917020520, 21061119909, 21204499857, 21347160343, 21489101347, 21630322847, 21770824821,
  21910607247, 22049670103, 22188013366, 22325637014, 22462541025, 22598725376, 22734190045, 22868935011, 23002960252, 23136265749,
  23268851481, 23400717428, 23531863572, 23662289896, 23791996382, 23920983015, 24049249779, 24176796660, 24303623645, 24429730723,
  24555117883, 24679785115, 24803732411, 24926959764, 25049467168, 25171254619, 25292322114, 25412669651, 25532297229, 25651204850,
  25769392517, 25886860233, 26003608004, 26119635837, 26234943741, 26349531726, 26463399804, 26576547988, 26688976292, 26800684733,
  26911673328, 27021942097, 27131491060, 27240320239, 27348429657, 27455819338, 27562489309, 27668439596, 27773670228, 27878181234,
  27981972645, 28085044493, 28187396810, 28289029629, 28389942985, 28490136913, 28589611450, 28688366632, 28786402497, 28883719083,
  28980316428, 29076194571, 29171353552, 29265793411, 29359514187, 29452515920, 29544798650, 29636362417, 29727207261, 29817333221,
  29906740336, 29995428644, 30083398183, 30170648990, 30257181101, 30342994552, 30428089377, 30512465608, 30596123277, 30679062415,
  30761283049, 30842785206, 30923568911, 31003634186, 31082981051, 31161609523, 31239519618, 31316711348, 31393184722, 31468939747,
  31543976424, 31618294753, 31691894729, 31764776343, 31836939581, 31908384426, 31979110855, 32049118841, 32118408350, 32186979343,
  32254831776, 32321965598, 32388380750, 32454077169, 32519054781, 32583313507, 32646853259, 32709673939, 32771775442, 32833157651,
  32893820440, 32953763672, 33012987198, 33071490856, 33129274472, 33186337857, 33242680808, 33298303103, 33353204505, 33407384793,
  33460843766, 33513581238, 33565597042, 33616891025, 33667463050, 33717313001, 33766440773, 33814846275, 33862529431, 33909490179,
  33955728470, 34001244269, 34046037554, 34090108314, 34133456552, 34176082282, 34217985528, 34259166327, 34299624725, 34339360779,
  34378374556, 34416666131, 34454235589, 34491083024, 34527208538, 34562612241, 34597294251, 34631254692, 34664493696, 34697011401,
  34728807952, 34759883500, 34790238200, 34819872213, 34848785705, 34876978846, 34904451810, 34931204776, 34957237925, 34982551446,
  35007145541, 35031020414, 35054176270, 35076613314, 35098331752, 35119331790, 35139613634, 35159177490, 35178023567, 35196152073,
  35213563213, 35230257192, 35246234210, 35261494465, 35276038151, 35289865460, 35302976580, 35315371693, 35327050977, 35338014606,
  35348262748, 35357795565, 35366613213, 35374715842, 35382103598, 35388776620, 35394735040, 35399978979, 35404508552, 35408323862,
  35411425005, 35413812065, 35415485117, 35416444224, 35416689437, 35416220796, 35415038329, 35413142050, 35410531960, 35407208047,
  35403170285, 35398418632, 35392953030, 35386773404, 35379879663, 35372271698, 35363949382, 35354912569, 35345161094, 35334694770,
  35323513390, 35311616725, 35299004523, 35285676510, 35271632384, 35256871821, 35241394468, 35225199945, 35208287845, 35190657729,
  35172309130, 35153241547, 35133454446, 35112947258, 35091719377, 35069770158, 35047098917, 35023704927, 34999587416, 34974745568,
  34949178517, 34922885346, 34895865084, 34868116703, 34839639113, 34810431161, 34780491624, 34749819207, 34718412535, 34686270148,
  34653390496, 34619771927, 34585412680, 34550310874, 34514464492, 34477871364, 34440529146, 34402435283, 34363591899, 34324001161,
  34283665117, 34242585653, 34200764703, 34158204162, 34114906609, 34070873262, 34026105948, 33980606456, 33934376538, 33887417909,
  33839732246, 33791321190, 33742186343, 33692329224, 33641751362, 33590454247, 33538439331, 33485708029, 33432261718, 33378101689,
  33323229243, 33267645642, 33211352110, 33154349833, 33096639908, 33038223443, 32979101507, 32919275130, 32858745303, 32797512976,
  32735579059, 32672944423, 32609609844, 32545576112, 32480843976, 32415414143, 32349287279, 32282464008, 32214945586, 32146733787,
  32077828976, 32008231588, 31937941899, 31866960142, 31795286622, 31722921480, 31649864811, 31576117396, 31501679229, 31426550260,
  31350730388, 31274219465, 31197017292, 31119123623, 31040538291, 30961260944, 30881291180, 30800628542, 30719272659, 30637222964,
  30554478835, 30471039738, 30386904934, 30302074070, 30216546435, 30130321105, 30043397094, 29955773353, 29867448768, 29778422319,
  29688692755, 29598258757, 29507118934, 29415271822, 29322716056, 29229450020, 29135472018, 29040780275, 28945373195, 28849248972,
  28752405309, 28654840240, 28556551609, 28457536993, 28357794186, 28257320535, 28156113681, 28054170711, 27951488897, 27848065310,
  27743896885, 27638980456, 27533312697, 27426890109, 27319709077, 27211765831, 27103056441, 26993576826, 26883322686, 26772289725,
  26660473253, 26547868372, 26434469963, 26320272672, 26205270892, 26089458754, 25972830098, 25855378463, 25737097057, 25617978822,
  25498016201, 25377201221, 25255525453, 25132979969, 25009555289, 24885241324, 24760027305, 24633901735, 24506852196, 24378865282,
  24249926442, 24120019779, 23989127807, 23857231085, 23724307769, 23590332948, 23455276926, 23319745255, 23183745859, 23047265357,
  22910284766, 22772812027, 22634844260, 22496472159, 22357521425, 22218072343, 22078121902, 21937667048, 21796704687, 21655231680,
  21513244846, 21370740958, 21227710842, 21084157084, 20940076317, 20795465123, 20650320036, 20504637535, 20358407859, 20211633579,
  20064311015, 19916436441, 19768006049, 19619009517, 19469449404, 19319321746, 19168622487, 19017347519, 18865492667, 18713053687,
  18560026264, 18406399083, 18252174617, 18097348328, 17941915598, 17785871726, 17629211931, 17472019119, 17314361668, 17156058239,
  16997118445, 16837522007, 16677263425, 16516352486, 16354768102, 16192504479, 16029650734, 15866105675, 15701863121, 15536916796,
  15371260263, 15204886966, 15037790227, 14869980344, 14701433155, 14532141538, 14362098177, 14191313626, 14019762206, 13847436126,
  13674346095, 13500465175, 13325842559, 13150431388, 12974203406, 12797149608, 12619260717, 12440527236, 12260960275, 12080528922,
  11899222897, 11717031658, 11533944326, 11349972211, 11165081300, 10979259737, 10792495333, 10604809830, 10416174077, 10226522692,
  10035896224, 9844268199, 9651601503, 9457921996, 9263169517, 9067379490, 8870477519, 8672484806, 8473372559, 8273119955,
  8071711085, 7869121675, 7665326247, 7460305905, 7254037014, 7046495074, 6837656361, 6627488565, 6415987648, 6203098280,
  5988788632, 5773025146, 5555772088, 5336991263, 5116642891, 4894683418, 4671067418, 4445745552, 4218676373, 3989788019,
  3759018690, 3526301358, 3291562502, 3054721432, 2815689722, 2574368811, 2330653139, 2084411611, 1835503263, 1583765991,
  1329010211, 1071013401, 809503901, 544149932, 274531029, 0]

private def eVec130 : List Nat :=
[0, 6932821, 13849993, 20751369, 27636802, 34506146, 41359256, 48195987, 55016196, 61819739,
  68606475, 75376262, 82128959, 88864427, 95582526, 102283118, 108966065, 115631231, 122278479, 128907675,
  135518683, 142111370, 148685603, 155241250, 161778180, 168296262, 174795365, 181275363, 187736125, 194177525,
  200599436, 207001733, 213384290, 219746984, 226089690, 232412287, 238714652, 244996665, 251258206, 257499155,
  263719394, 269918805, 276097271, 282254677, 288390907, 294505847, 300599383, 306671402, 312721793, 318750444,
  324757246, 330742089, 336704863, 342645463, 348563779, 354459708, 360333142, 366183978, 372012113, 377817443,
  383599866, 389359281, 395095589, 400808690, 406498484, 412164875, 417807766, 423427060, 429022662, 434594477,
  440142413, 445666377, 451166276, 456642020, 462093518, 467520681, 472923420, 478301648, 483655278, 488984224,
  494288401, 499567724, 504822110, 510051475, 515255740, 520434821, 525588639, 530717116, 535820171, 540897728,
  545949710, 550976040, 555976644, 560951446, 565900375, 570823356, 575720318, 580591190, 585435901, 590254383,
  595046566, 599812383, 604551767, 609264651, 613950971, 618610662, 623243660, 627849901, 632429326, 636981870,
  641507476, 646006082, 650477630, 654922061, 659339320, 663729349, 668092093, 672427497, 676735507, 681016071,
  685269136, 689494651, 693692565, 697862830, 702005396, 706120215, 710207240, 714266426, 718297727, 722301098,
  726276496, 730223879, 734143204, 738034430, 741897518, 745732427, 749539121, 753317560, 757067710, 760789532,
  764482994, 768148061, 771784699, 775392876, 778972561, 782523723, 786046332, 789540360, 793005778, 796442560,
  799850678, 803230107, 806580823, 809902802, 813196021, 816460458, 819696091, 822902900, 826080865, 829229969,
  832350191, 835441516, 838503928, 841537410, 844541948, 847517529, 850464138, 853381765, 856270397, 859130023,
  861960635, 864762223, 867534779, 870278295, 872992764, 875678181, 878334541, 880961840, 883560073, 886129238,
  888669333, 891180357, 893662309, 896115189, 898538999, 900933739, 903299414, 905636025, 907943576, 910222074,
  912471521, 914691926, 916883294, 919045634, 921178953, 923283260, 925358565, 927404878, 929422211, 931410574,
  933369981, 935300444, 937201977, 939074595, 940918312, 942733144, 944519108, 946276220, 948004498, 949703960,
  951374626, 953016514, 954629646, 956214040, 957769720, 959296707, 960795024, 962264693, 963705739, 965118186,
  966502058, 967857382, 969184184, 970482490, 971752327, 972993723, 974206707, 975391308, 976547554, 977675477,
  978775106, 979846472, 980889608, 981904545, 982891316, 983849954, 984780493, 985682967, 986557410, 987403859,
  988222349, 989012920, 989775611, 990510460, 991217511, 991896803, 992548382, 993172290, 993768574, 994337278,
  994878451, 995392139, 995878392, 996337259, 996768791, 997173039, 997550056, 997899893, 998222606, 998518248,
  998786875, 999028542, 999243308, 999431229, 999592363, 999726770, 999834509, 999915640, 999970225, 999998324,
  1000000000, 999975316, 999924335, 999847121, 999743739, 999614254, 999458731, 999277237, 999069838, 998836602,
  998577596, 998292888, 997982548, 997646644, 997285246, 996898423, 996486247, 996048789, 995586119, 995098309,
  994585432, 994047560, 993484765, 992897121, 992284702, 991647581, 990985833, 990299531, 989588752, 988853569,
  988094059, 987310298, 986502360, 985670323, 984814263, 983934256, 983030381, 982102713, 981151331, 980176312,
  979177733, 978155674, 977110213, 976041427, 974949395, 973834197, 972695912, 971534617, 970350393, 969143320,
  967913476, 966660941, 965385796, 964088119, 962767992, 961425494, 960060705, 958673706, 957264578, 955833400,
  954380253, 952905218, 951408375, 949889806, 948349590, 946787810, 945204545, 943599877, 941973886, 940326653,
  938658260, 936968788, 935258316, 933526927, 931774701, 930001719, 928208063, 926393812, 924559049, 922703853,
  920828306, 918932489, 917016482, 915080366, 913124221, 911148129, 909152171, 907136425, 905100974, 903045897,
  900971274, 898877187, 896763715, 894630937, 892478935, 890307788, 888117576, 885908379, 883680342, 881433611,
  879168329, 876884640, 874582684, 872262602, 869924534, 867568618, 865194991, 862803789, 860395149, 857969203,
  855526085, 853065928, 850588861, 848095016, 845584520, 843057504, 840514092, 837954413, 835378590, 832786747,
  830179009, 827555498, 824916334, 822261638, 819591529, 816906127, 814205549, 811489911, 808759330, 806013919,
  803253795, 800479069, 797689853, 794886260, 792068400, 789236383, 786390317, 783530311, 780656472, 777768907,
  774867720, 771953016, 769024901, 766083476, 763128844, 760161108, 757180366, 754186721, 751180270, 748161113,
  745129347, 742085069, 739028375, 735959361, 732878122, 729784752, 726679343, 723561990, 720432782, 717291813,
  714139171, 710974948, 707799231, 704612110, 701413672, 698204004, 694983193, 691751325, 688508483, 685254754,
  681990220, 678714964, 675429070, 672132619, 668825691, 665508369, 662180731, 658842858, 655494827, 652136717,
  648768606, 645390570, 642002685, 638605028, 635197674, 631780698, 628354172, 624918171, 621472768, 618018035,
  614554043, 611080865, 607598570, 604107228, 600606911, 597097685, 593579620, 590052785, 586517245, 582973069,
  579420323, 575859072, 572289383, 568711319, 565124946, 561530327, 557927526, 554316606, 550697628, 547070656,
  543435751, 539792973, 536142384, 532484042, 528818009, 525144343, 521463102, 517774346, 514078132, 510374517,
  506663558, 502945311, 499219834, 495487181, 491747407, 488000568, 484246718, 480492868, 476739018, 472985168,
  469231318, 465477468, 461723618, 457969768, 454215918, 450462068, 446708218, 442954368, 439200518, 435446668,
  431692818, 427938968, 424185118, 420431268, 416677418, 412923568, 409169718, 405415868, 401662018, 397908168,
  394154318, 390400468, 386646618, 382892768, 379138918, 375385068, 371631218, 367877368, 364123518, 360369668,
  356615818, 352861968, 349108118, 345354268, 341600418, 337846568, 334092718, 330338868, 326585018, 322831168,
  319077318, 315323468, 311569618, 307815768, 304061918, 300308068, 296554218, 292800368, 289046518, 285292668,
  281538818, 277784968, 274031118, 270277268, 266523418, 262769568, 259015718, 255261868, 251508017, 247754166,
  244000315, 240246464, 236492613, 232738762, 228984911, 225231060, 221477209, 217723358, 213969507, 210215656,
  206461805, 202707954, 198954103, 195200252, 191446401, 187692550, 183938699, 180184848, 176430997, 172677146,
  168923295, 165169444, 161415593, 157661742, 153907891, 150154040, 146400189, 142646338, 138892487, 135138636,
  131384785, 127630934, 123877083, 120123232, 116369381, 112615530, 108861679, 105107828, 101353977, 97600126,
  93846275, 90092424, 86338573, 82584722, 78830871, 75077020, 71323169, 67569318, 63815467, 60061616,
  56307765, 52553914, 48800063, 45046212, 41292361, 37538510, 33784659, 30030808, 26276957, 22523106,
  18769255, 15015404, 11261553, 7507702, 3753851, 0]

private def u130 : List Nat :=
[0, 225399244, 450079000, 674039267, 897280042, 1119801322, 1341603105, 1562685388, 1783048168, 2002691441,
  2221615205, 2439819457, 2657304193, 2874069411, 3090115107, 3305441277, 3520047919, 3733935029, 3947102604, 4159550640,
  4371279134, 4582288084, 4792577486, 5002147337, 5210997634, 5419128374, 5626539554, 5833231172, 6039203225, 6244455711,
  6448988627, 6652801971, 6855895742, 7058269937, 7259924555, 7460859595, 7661075055, 7860570934, 8059347232, 8257403948,
  8454741082, 8651358633, 8847256602, 9042434989, 9236893794, 9430633019, 9623652665, 9815952733, 10007533225, 10198394143,
  10388535489, 10577957266, 10766659477, 10954642124, 11141905211, 11328448742, 11514272721, 11699377152, 11883762039, 12067427387,
  12250373202, 12432599488, 12614106251, 12794893497, 12974961232, 13154309462, 13332938194, 13510847434, 13688037190, 13864507468,
  14040258276, 14215289621, 14389601511, 14563193953, 14736066955, 14908220526, 15079654673, 15250369404, 15420364727, 15589640651,
  15758197183, 15926034332, 16093152106, 16259550511, 16425229556, 16590189249, 16754429597, 16917950607, 17080752286, 17242834641,
  17404197678, 17564841402, 17724765819, 17883970934, 18042456752, 18200223276, 18357270509, 18513598454, 18669207112, 18824096484,
  18978266570, 19131717370, 19284448881, 19436461099, 19587754021, 19738327640, 19888181950, 20037316942, 20185732605, 20333428928,
  20480405897, 20626663497, 20772201711, 20917020522, 21061119911, 21204499859, 21347160345, 21489101349, 21630322849, 21770824823,
  21910607249, 22049670105, 22188013368, 22325637016, 22462541027, 22598725378, 22734190047, 22868935013, 23002960254, 23136265751,
  23268851483, 23400717430, 23531863574, 23662289898, 23791996384, 23920983017, 24049249781, 24176796662, 24303623647, 24429730725,
  24555117885, 24679785117, 24803732413, 24926959766, 25049467170, 25171254621, 25292322116, 25412669653, 25532297231, 25651204852,
  25769392519, 25886860235, 26003608006, 26119635839, 26234943743, 26349531728, 26463399806, 26576547990, 26688976294, 26800684735,
  26911673330, 27021942099, 27131491062, 27240320241, 27348429659, 27455819340, 27562489311, 27668439598, 27773670230, 27878181236,
  27981972647, 28085044495, 28187396812, 28289029631, 28389942987, 28490136915, 28589611452, 28688366634, 28786402499, 28883719085,
  28980316430, 29076194573, 29171353554, 29265793413, 29359514189, 29452515922, 29544798652, 29636362419, 29727207263, 29817333223,
  29906740338, 29995428646, 30083398185, 30170648992, 30257181103, 30342994554, 30428089379, 30512465610, 30596123279, 30679062417,
  30761283051, 30842785208, 30923568913, 31003634188, 31082981053, 31161609525, 31239519620, 31316711350, 31393184724, 31468939749,
  31543976426, 31618294755, 31691894731, 31764776345, 31836939583, 31908384428, 31979110857, 32049118843, 32118408352, 32186979345,
  32254831778, 32321965600, 32388380752, 32454077171, 32519054783, 32583313509, 32646853261, 32709673941, 32771775444, 32833157653,
  32893820442, 32953763674, 33012987200, 33071490858, 33129274474, 33186337859, 33242680810, 33298303105, 33353204507, 33407384795,
  33460843768, 33513581240, 33565597044, 33616891027, 33667463052, 33717313003, 33766440775, 33814846277, 33862529433, 33909490181,
  33955728472, 34001244271, 34046037556, 34090108316, 34133456554, 34176082284, 34217985530, 34259166329, 34299624727, 34339360781,
  34378374558, 34416666133, 34454235591, 34491083026, 34527208540, 34562612243, 34597294253, 34631254694, 34664493698, 34697011403,
  34728807954, 34759883502, 34790238202, 34819872215, 34848785707, 34876978848, 34904451812, 34931204778, 34957237927, 34982551448,
  35007145543, 35031020416, 35054176272, 35076613316, 35098331754, 35119331792, 35139613636, 35159177492, 35178023569, 35196152075,
  35213563215, 35230257194, 35246234212, 35261494467, 35276038153, 35289865462, 35302976582, 35315371695, 35327050979, 35338014608,
  35348262750, 35357795567, 35366613215, 35374715844, 35382103600, 35388776622, 35394735042, 35399978981, 35404508554, 35408323864,
  35411425007, 35413812067, 35415485119, 35416444226, 35416689439, 35416220798, 35415038331, 35413142052, 35410531962, 35407208049,
  35403170287, 35398418634, 35392953032, 35386773406, 35379879665, 35372271700, 35363949384, 35354912571, 35345161096, 35334694772,
  35323513392, 35311616727, 35299004525, 35285676512, 35271632386, 35256871823, 35241394470, 35225199947, 35208287847, 35190657731,
  35172309132, 35153241549, 35133454448, 35112947260, 35091719379, 35069770160, 35047098919, 35023704929, 34999587418, 34974745570,
  34949178519, 34922885348, 34895865086, 34868116705, 34839639115, 34810431163, 34780491626, 34749819209, 34718412537, 34686270150,
  34653390498, 34619771929, 34585412682, 34550310876, 34514464494, 34477871366, 34440529148, 34402435285, 34363591901, 34324001163,
  34283665119, 34242585655, 34200764705, 34158204164, 34114906611, 34070873264, 34026105950, 33980606458, 33934376540, 33887417911,
  33839732248, 33791321192, 33742186345, 33692329226, 33641751364, 33590454249, 33538439333, 33485708031, 33432261720, 33378101691,
  33323229245, 33267645644, 33211352112, 33154349835, 33096639910, 33038223445, 32979101509, 32919275132, 32858745305, 32797512978,
  32735579061, 32672944425, 32609609846, 32545576114, 32480843978, 32415414145, 32349287281, 32282464010, 32214945588, 32146733789,
  32077828978, 32008231590, 31937941901, 31866960144, 31795286624, 31722921482, 31649864813, 31576117398, 31501679231, 31426550262,
  31350730390, 31274219467, 31197017294, 31119123625, 31040538293, 30961260946, 30881291182, 30800628544, 30719272661, 30637222966,
  30554478837, 30471039740, 30386904936, 30302074072, 30216546437, 30130321107, 30043397096, 29955773355, 29867448770, 29778422321,
  29688692757, 29598258759, 29507118936, 29415271824, 29322716058, 29229450022, 29135472020, 29040780277, 28945373197, 28849248974,
  28752405311, 28654840242, 28556551611, 28457536995, 28357794188, 28257320537, 28156113683, 28054170713, 27951488899, 27848065312,
  27743896887, 27638980458, 27533312699, 27426890111, 27319709079, 27211765833, 27103056443, 26993576828, 26883322688, 26772289727,
  26660473255, 26547868374, 26434469965, 26320272674, 26205270894, 26089458756, 25972830100, 25855378465, 25737097059, 25617978824,
  25498016203, 25377201223, 25255525455, 25132979971, 25009555291, 24885241326, 24760027307, 24633901737, 24506852198, 24378865284,
  24249926444, 24120019781, 23989127808, 23857231086, 23724307770, 23590332949, 23455276927, 23319745256, 23183745860, 23047265358,
  22910284767, 22772812028, 22634844261, 22496472160, 22357521426, 22218072344, 22078121903, 21937667049, 21796704688, 21655231681,
  21513244847, 21370740959, 21227710843, 21084157085, 20940076318, 20795465124, 20650320037, 20504637536, 20358407860, 20211633580,
  20064311016, 19916436442, 19768006050, 19619009518, 19469449405, 19319321747, 19168622488, 19017347520, 18865492668, 18713053688,
  18560026265, 18406399084, 18252174618, 18097348329, 17941915599, 17785871727, 17629211932, 17472019120, 17314361669, 17156058240,
  16997118446, 16837522008, 16677263426, 16516352487, 16354768103, 16192504480, 16029650735, 15866105676, 15701863122, 15536916797,
  15371260264, 15204886967, 15037790228, 14869980345, 14701433156, 14532141539, 14362098178, 14191313627, 14019762207, 13847436127,
  13674346096, 13500465176, 13325842560, 13150431389, 12974203407, 12797149609, 12619260718, 12440527237, 12260960276, 12080528923,
  11899222898, 11717031659, 11533944327, 11349972212, 11165081301, 10979259738, 10792495334, 10604809831, 10416174078, 10226522693,
  10035896225, 9844268200, 9651601504, 9457921997, 9263169518, 9067379491, 8870477520, 8672484807, 8473372560, 8273119956,
  8071711086, 7869121676, 7665326248, 7460305906, 7254037015, 7046495075, 6837656362, 6627488566, 6415987649, 6203098281,
  5988788633, 5773025147, 5555772089, 5336991264, 5116642892, 4894683419, 4671067419, 4445745553, 4218676374, 3989788020,
  3759018691, 3526301359, 3291562503, 3054721433, 2815689723, 2574368812, 2330653140, 2084411612, 1835503264, 1583765992,
  1329010212, 1071013402, 809503902, 544149933, 274531030, 0]

private def c169_out : List Nat :=
[0, 215286241, 429912749, 643879170, 857185153, 1069830348, 1281814408, 1493136988, 1703797745, 1913796339,
  2123132431, 2331805686, 2539815770, 2747162351, 2953845100, 3159863690, 3365217796, 3569907095, 3773931267, 3977289992,
  4179982955, 4382009841, 4583370338, 4784064135, 4984090925, 5183450401, 5382142260, 5580166199, 5777521919, 5974209121,
  6170227509, 6365576789, 6560256669, 6754266858, 6947607068, 7140277012, 7332276405, 7523604965, 7714262409, 7904248459,
  8093562836, 8282205264, 8470175469, 8657473178, 8844098119, 9030050022, 9215328620, 9399933645, 9583864832, 9767121918,
  9949704639, 10131612735, 10312845945, 10493404011, 10673286675, 10852493681, 11031024773, 11208879697, 11386058200, 11562560030,
  11738384935, 11913532664, 12088002967, 12261795595, 12434910300, 12607346833, 12779104946, 12950184392, 13120584924, 13290306295,
  13459348258, 13627710566, 13795392972, 13962395231, 14128717096, 14294358323, 14459318667, 14623597885, 14787195733, 14950111970,
  15112346354, 15273898646, 15434768606, 15594955997, 15754460583, 15913282128, 16071420399, 16228875164, 16385646193, 16541733256,
  16697136125, 16851854575, 17005888382, 17159237324, 17311901180, 17463879732, 17615172763, 17765780058, 17915701405, 18064936593,
  18213485413, 18361347658, 18508523124, 18655011608, 18800812910, 18945926832, 19090353177, 19234091752, 19377142365, 19519504826,
  19661178948, 19802164545, 19942461435, 20082069438, 20220988375, 20359218070, 20496758349, 20633609041, 20769769976, 20905240988,
  21040021911, 21174112583, 21307512844, 21440222535, 21572241500, 21703569585, 21834206638, 21964152509, 22093407051, 22221970117,
  22349841563, 22477021246, 22603509027, 22729304767, 22854408329, 22978819577, 23102538379, 23225564602, 23347898116, 23469538792,
  23590486503, 23710741123, 23830302527, 23949170592, 24067345195, 24184826216, 24301613534, 24417707029, 24533106584, 24647812081,
  24761823403, 24875140433, 24987763056, 25099691157, 25210924620, 25321463331, 25431307176, 25540456040, 25648909808, 25756668366,
  25863731598, 25970099389, 26075771622, 26180748182, 26285028950, 26388613808, 26491502637, 26593695315, 26695191721, 26795991731,
  26896095220, 26995502060, 27094212122, 27192225275, 27289541385, 27386160316, 27482081929, 27577306081, 27671832627, 27765661418,
  27858792302, 27951225123, 28042959720, 28133995928, 28224333577, 28313972492, 28402912492, 28491153392, 28578695000, 28665537116,
  28751679535, 28837122044, 28921864422, 29005906440, 29089247858, 29171888429, 29253827894, 29335065982, 29415602412, 29495436887,
  29574569126, 29652998863, 29730725844, 29807749828, 29884070587, 29959687907, 30034601588, 30108811441, 30182317287, 30255118959,
  30327216302, 30398609172, 30469297436, 30539280970, 30608559661, 30677133407, 30745002114, 30812165697, 30878624082, 30944377203,
  31009425002, 31073767429, 31137404442, 31200336008, 31262562100, 31324082699, 31384897792, 31445007373, 31504411442, 31563110005,
  31621103075, 31678390669, 31734972810, 31790849526, 31846020850, 31900486819, 31954247474, 32007302859, 32059653024, 32111298021,
  32162237909, 32212472757, 32262002637, 32310827622, 32358947786, 32406363205, 32453073956, 32499080116, 32544381762, 32588978976,
  32632871838, 32676060429, 32718544828, 32760325113, 32801401359, 32841773641, 32881442032, 32920406602, 32958667419, 32996224547,
  33033078047, 33069227978, 33104674394, 33139417345, 33173456878, 33206793036, 33239425858, 33271355377, 33302581621, 33333104610,
  33362924359, 33392040876, 33420454162, 33448164210, 33475171004, 33501474520, 33527074727, 33551971584, 33576165039, 33599655031,
  33622441490, 33644524336, 33665903475, 33686578802, 33706550200, 33725817539, 33744380676, 33762239453, 33779393700, 33795843229,
  33811587839, 33826627312, 33840961413, 33854589889, 33867512470, 33879728867, 33891238770, 33902041850, 33912137756, 33921526114,
  33930206528, 33938178579, 33945441822, 33951995787, 33957839974, 33962973857, 33967396878, 33971108448, 33974107946, 33976394715,
  33977968063, 33978827260, 33978971535, 33978400074, 33977112020, 33975106466, 33972382456, 33968938979, 33964774966, 33959889287,
  33954280745, 33947948070, 33940889915, 33933104846, 33924591334, 33915347744, 33905372321, 33894663174, 33883218246, 33871039077,
  33858127244, 33844484236, 33830111419, 33815010200, 33799181960, 33782628609, 33765351013, 33747350509, 33728628408, 33709185994,
  33689024527, 33668145241, 33646549342, 33624238011, 33601212368, 33577473541, 33553022631, 33527860714, 33501988837, 33475408021,
  33448119224, 33420123412, 33391421525, 33362014474, 33331903143, 33301088349, 33269570920, 33237351655, 33204431325, 33170810672,
  33136490408, 33101471217, 33065753753, 33029338598, 32992226346, 32954417562, 32915912778, 32876712496, 32836817188, 32796227812,
  32754945725, 32712971204, 32670304581, 32626946066, 32582895834, 32538154119, 32492721027, 32446596630, 32399781527, 32352275714,
  32304079151, 32255191761, 32205613429, 32155344003, 32104383291, 32052731164, 32000387350, 31947351537, 31893623372, 31839202566,
  31784088679, 31728281229, 31671779799, 31614583816, 31556693001, 31498106799, 31438824492, 31378845312, 31318168441, 31256793011,
  31194718222, 31131943099, 31068466609, 31004287665, 30939405121, 30873817905, 30807524750, 30740524327, 30672815241, 30604396235,
  30535265888, 30465422398, 30394864216, 30323589645, 30251596777, 30178883870, 30105448835, 30031289806, 29956404487, 29880790722,
  29804446197, 29727368488, 29649555092, 29571003376, 29491710573, 29411673820, 29330890132, 29249356395, 29167069374, 29084025662,
  29000221848, 28915654214, 28830318876, 28744211774, 28657328660, 28569665086, 28481216395, 28391977700, 28301943873, 28211109525,
  28119469053, 28027016464, 27933745433, 27839649275, 27744720912, 27648952829, 27552337032, 27454864992, 27356527605, 27257315046,
  27157216713, 27056221108, 26954315679, 26851486633, 26747718649, 26642994535, 26537294712, 26430595888, 26323507523, 26216089456,
  26108368933, 26000251533, 25891735452, 25782814603, 25673491410, 25563764014, 25453630534, 25343089071, 25232133317, 25120765723,
  25008984328, 24896787151, 24784172189, 24671132898, 24557662648, 24443768481, 24329457524, 24214709166, 24099516548, 23983896217,
  23867841282, 23751354282, 23634456906, 23517113379, 23399316557, 23281068932, 23162377931, 23043231349, 22923626756, 22803561684,
  22683033655, 22562040149, 22440583721, 22318661821, 22196266696, 22073395690, 21950051391, 21826231110, 21701942768, 21577172982,
  21451902766, 21326140058, 21199881975, 21073219209, 20945977458, 20818237004, 20689994832, 20561247887, 20431993070, 20302227240,
  20171947212, 20041149757, 19909825696, 19777977614, 19645602139, 19512695850, 19379255276, 19245276895, 19110750940, 18975679981,
  18840060332, 18703888263, 18567159963, 18429865106, 18292006246, 18153579416, 18014580555, 17875005551, 17734850225, 17594110328,
  17452781540, 17310852542, 17168325802, 17025196777, 16881460843, 16737113295, 16592149346, 16446651897, 16300689321, 16154080273,
  16006834361, 15858931299, 15710365581, 15561146988, 15411254426, 15260682095, 15109519105, 14957664257, 14805111363, 14651854140,
  14497886143, 14343200809, 14187791453, 14031668364, 13874807372, 13717201346, 13558842962, 13399742766, 13239875069, 13079232071,
  12917824471, 12755625320, 12592683802, 12428953047, 12264404788, 12099030008, 11932819418, 11765763510, 11597873381, 11429118107,
  11259487393, 11088970684, 10917557086, 10745257894, 10572039080, 10397888771, 10222794761, 10046778775, 9869811644, 9691827967,
  9512868272, 9332906066, 9151904212, 8969888547, 8786798887, 8602670631, 8417429357, 8231096239, 8043642456, 7855047154,
  7665294392, 7474359862, 7282218051, 7088850023, 6894232103, 6698339749, 6501149189, 6302628063, 6102772282, 5901526458,
  5698858702, 5494735388, 5289120712, 5081976400, 4873262588, 4662935628, 4450949992, 4237256229, 4021812766, 3804547599,
  3585398772, 3364299077, 3141174788, 2915944979, 2688520949, 2458803811, 2226687614, 1992040787, 1754721767, 1514567684,
  1271387930, 1024958551, 775005739, 521194133, 263096105, 0]

private def c170_out : List Nat :=
[0, 191332506, 382056569, 572172122, 761679098, 950577433, 1138867062, 1326547923, 1513619955, 1700083098,
  1885937293, 2071182482, 2255818609, 2439845619, 2623263458, 2806072074, 2988271415, 3169861431, 3350842073, 3531213293,
  3710975044, 3890127281, 4068669960, 4246603037, 4423926471, 4600640221, 4776744247, 4952238511, 5127122974, 5301397601,
  5475062356, 5648117205, 5820562114, 5992397051, 6163621985, 6334236886, 6504241724, 6673636471, 6842421100, 7010595584,
  7178159897, 7345114015, 7511457914, 7677191570, 7842314961, 8006828066, 8170730863, 8334023331, 8496705451, 8658777204,
  8820238571, 8981089533, 9141330073, 9300960173, 9459979817, 9618388988, 9776187669, 9933375845, 10089953499, 10245920616,
  10401277180, 10556023176, 10710158588, 10863683401, 11016597599, 11168901166, 11320594086, 11471676343, 11622147920, 11772008801,
  11921258968, 12069898403, 12217927088, 12365345004, 12512152131, 12658348448, 12803933935, 12948908569, 13093272327, 13237025184,
  13380167115, 13522698094, 13664618092, 13805927081, 13946625029, 14086711904, 14226187672, 14365052298, 14503305744, 14640947970,
  14777978934, 14914398593, 15050206900, 15185403807, 15319989263, 15453963214, 15587325603, 15720076371, 15852215455, 15983742790,
  16114658306, 16244961931, 16374653588, 16503733196, 16632200671, 16760055924, 16887298861, 17013929384, 17139947390, 17265352771,
  17390145412, 17514325193, 17637891988, 17760845664, 17883186081, 18004913092, 18126026541, 18246526265, 18366412091, 18485683855,
  18604341404, 18722384596, 18839813301, 18956627399, 19072826778, 19188411335, 19303380976, 19417735615, 19531475174, 19644599584,
  19757108782, 19869002714, 19980281334, 20090944603, 20200992488, 20310424965, 20419242016, 20527443630, 20635029802, 20742000534,
  20848355833, 20954095714, 21059220198, 21163729310, 21267623084, 21370901559, 21473564778, 21575612790, 21677045650, 21777863416,
  21878066153, 21977653930, 22076626819, 22174984898, 22272728248, 22369856955, 22466371109, 22562270804, 22657556137, 22752227208,
  22846284123, 22939726990, 23032555919, 23124771025, 23216372424, 23307360238, 23397734590, 23487495604, 23576643407, 23665178128,
  23753099900, 23840408855, 23927105129, 24013188859, 24098660183, 24183519241, 24267766174, 24351401124, 24434424235, 24516835651,
  24598635516, 24679823976, 24760401177, 24840367264, 24919722384, 24998466683, 25076600307, 25154123402, 25231036113, 25307338586,
  25383030964, 25458113391, 25532586009, 25606448959, 25679702381, 25752346414, 25824381194, 25895806857, 25966623536, 26036831366,
  26106430484, 26175421026, 26243803123, 26311576905, 26378742498, 26445300024, 26511249602, 26576591348, 26641325376, 26705451796,
  26768970713, 26831882229, 26894186440, 26955883437, 27016973307, 27077456131, 27137331986, 27196600941, 27255263062, 27313318407,
  27370767029, 27427608975, 27483844285, 27539472993, 27594495127, 27648910709, 27702719754, 27755922267, 27808518247, 27860507685,
  27911890563, 27962666854, 28012836523, 28062399526, 28111355809, 28159705308, 28207447951, 28254583654, 28301112322, 28347033852,
  28392348129, 28437055025, 28481154402, 28524646109, 28567529982, 28609805845, 28651473507, 28692532766, 28732983404, 28772825189,
  28812057874, 28850681196, 28888694877, 28926098621, 28962892117, 28999075035, 29034647026, 29069607724, 29103956742, 29137693673,
  29170818090, 29203329545, 29235227566, 29266511657, 29297181299, 29327235946, 29356675026, 29385497940, 29413704059, 29441292723,
  29468263242, 29494614891, 29520346911, 29545458506, 29569948839, 29593817033, 29617062167, 29639683272, 29661679329, 29683049266,
  29703791952, 29723906193, 29743390726, 29762244213, 29780465230, 29798052260, 29815003676, 29831317719, 29846995857, 29862039540,
  29876450560, 29890230860, 29903381815, 29915904782, 29927801074, 29939072011, 29949718894, 29959743004, 29969145606, 29977927918,
  29986091166, 29993636558, 30000565282, 30006878509, 30012577363, 30017662922, 30022136301, 30025998649, 30029250988, 30031894292,
  30033929628, 30035358016, 30036180485, 30036398185, 30036012048, 30035022961, 30033431818, 30031239553, 30028447022, 30025055062,
  30021064490, 30016476104, 30011290682, 30005509014, 29999131868, 29992159964, 29984594001, 29976434690, 29967682721, 29958338826,
  29948403656, 29937877745, 29926761671, 29915055992, 29902761795, 29889879137, 29876408545, 29862350526, 29847705567, 29832474133,
  29816656668, 29800253594, 29783265313, 29765692169, 29747534520, 29728792702, 29709467028, 29689557791, 29669065259, 29647989643,
  29626331167, 29604090031, 29581266414, 29557860470, 29533872292, 29509301987, 29484149638, 29458415304, 29432099019, 29405200794,
  29377720612, 29349658433, 29321014150, 29291787670, 29261978876, 29231587623, 29200613739, 29169057026, 29136917774, 29104196673,
  29070893344, 29037007465, 29002538597, 28967486271, 28931850080, 28895629493, 28858823949, 28821433415, 28783457262, 28744894828,
  28705745420, 28666008309, 28625682732, 28584767892, 28543263057, 28501167357, 28458479885, 28415199696, 28371325914, 28326857515,
  28281793437, 28236132686, 28189874115, 28143016874, 28095559843, 28047501740, 27998841239, 27949576968, 27899707505, 27849231504,
  27798147443, 27746453749, 27694148797, 27641230906, 27587698473, 27533549703, 27478782742, 27423395675, 27367386727, 27310753960,
  27253495065, 27195607983, 27137090513, 27077940247, 27018154944, 26957732022, 26896669122, 26834963461, 26772612398, 26709613137,
  26645962777, 26581658338, 26516696717, 26451074678, 26384788892, 26317835912, 26250212165, 26181913961, 26112937440, 26043278742,
  25972933703, 25901897995, 25830167119, 25757736392, 25684600933, 25610755655, 25536195244, 25460914149, 25384906563, 25308166466,
  25230687452, 25152462786, 25073485380, 24993747751, 24913241986, 24831959697, 24749891962, 24667029290, 24583361470, 24498877520,
  24413565564, 24327412674, 24240404682, 24152525891, 24063758726, 23974083197, 23883475248, 23792479498, 23701094207, 23609379214,
  23517361765, 23424947438, 23332134431, 23238916655, 23145296536, 23051272214, 22956841808, 22862003419, 22766750738, 22671086217,
  22575007896, 22478513792, 22381601904, 22284265687, 22186498510, 22088307417, 21989699534, 21890654249, 21791164704, 21691247447,
  21590895586, 21490111659, 21388917357, 21287276904, 21185183156, 21082638605, 20979650678, 20876207170, 20772305651, 20667943653,
  20563118698, 20457828266, 20352074911, 20245856085, 20139164034, 20031996102, 19924354877, 19816237670, 19707652402, 19598585690,
  19489018548, 19378958914, 19268403905, 19157444213, 19045905535, 18933868155, 18821329057, 18708285185, 18594733442, 18480670686,
  18366093732, 18250999351, 18135378364, 18019233355, 17902560953, 17785357738, 17667620238, 17549344930, 17430522049, 17311154163,
  17191237587, 17070768592, 16949743366, 16828151582, 16705995796, 16583272040, 16459976253, 16336104323, 16211652070, 16086615247,
  15960989533, 15834763608, 15707939941, 15580513989, 15452481129, 15323836655, 15194575780, 15064781405, 14934521903, 14803615929,
  14672073091, 14539873103, 14407010459, 14273494940, 14139305452, 14004436195, 13868976279, 13732824505, 13595974685, 13458420536,
  13320155613, 13181173353, 13041467070, 12901047055, 12759889136, 12617986184, 12475330874, 12331933752, 12187769129, 12042829205,
  11897124678, 11750628601, 11603390157, 11455362475, 11306517290, 11156845584, 11006338068, 10854985234, 10702798179, 10549745978,
  10395818337, 10241004702, 10085294177, 9928698059, 9771182318, 9612735082, 9453344146, 9293031234, 9131767177, 8969486574,
  8806229953, 8641970821, 8476672041, 8310359450, 8142972863, 7974547680, 7805009479, 7634379434, 7462628725, 7289736497,
  7115686809, 6940455353, 6764016616, 6586351662, 6407436816, 6227247535, 6045760049, 5862941997, 5678789290, 5493246540,
  5306281857, 5117861617, 4927950014, 4736508776, 4543498038, 4348874152, 4152591590, 3954600900, 3754860510, 3553298417,
  3349852663, 3144456042, 2937034826, 2727508091, 2515787135, 2301773071, 2085359948, 1866416195, 1644800249, 1420349240,
  1192872560, 962146255, 727896517, 489787985, 247393031, 0]

private def c171_out : List Nat :=
[0, 188293744, 375988486, 563084201, 749580867, 935478461, 1120776962, 1305476350, 1489576605, 1673077708,
  1855979642, 2038282389, 2219985934, 2401090261, 2581595355, 2761501204, 2940807794, 3119515114, 3297623152, 3475131899,
  3652041344, 3828351480, 4004062298, 4179173791, 4353685953, 4527598778, 4700912262, 4873626400, 5045741189, 5217256625,
  5388172707, 5558489434, 5728206804, 5897324818, 6065843476, 6233762778, 6401082727, 6567803325, 6733924574, 6899446477,
  7064369038, 7228692261, 7392416150, 7555540710, 7718065945, 7879991861, 8041318464, 8202045759, 8362173752, 8521702449,
  8680631857, 8838961981, 8996692828, 9153824403, 9310356713, 9466289764, 9621623562, 9776358112, 9930493420, 10084029491,
  10236966330, 10389303941, 10541042328, 10692181495, 10842721444, 10992662178, 11142003699, 11290746007, 11438889103, 11586432985,
  11733377653, 11879723103, 12025469332, 12170616336, 12315164108, 12459112641, 12602461927, 12745211956, 12887362716, 13028914195,
  13169866378, 13310219248, 13449972788, 13589126977, 13727681793, 13865637212, 14002993208, 14139749752, 14275906812, 14411464356,
  14546422346, 14680780744, 14814539508, 14947698593, 15080257950, 15212217529, 15343577274, 15474337127, 15604497025, 15734056902,
  15863016688, 15991376308, 16119135683, 16246294730, 16372853359, 16498811476, 16624168981, 16748925770, 16873081731, 16996636746,
  17119590691, 17241943434, 17363694836, 17484844750, 17605393020, 17725339481, 17844683977, 17963426360, 18081566493, 18199104250,
  18316039514, 18432372179, 18548102147, 18663229327, 18777753636, 18891674999, 19004993348, 19117708624, 19229820774, 19341329752,
  19452235520, 19562538045, 19672237303, 19781333275, 19889825949, 19997715318, 20105001383, 20211684149, 20317763628, 20423239837,
  20528112798, 20632382540, 20736049097, 20839112509, 20941572820, 21043430079, 21144684339, 21245335659, 21345384101, 21444829732,
  21543672622, 21641912846, 21739550482, 21836585613, 21933018324, 22028848704, 22124076845, 22218702843, 22312726797, 22406148808,
  22498968982, 22591187425, 22682804246, 22773819559, 22864233479, 22954046123, 23043257608, 23131868055, 23219877586, 23307286324,
  23394094395, 23480301925, 23565909042, 23650915874, 23735322552, 23819129206, 23902335967, 23984942967, 24066950339, 24148358214,
  24229166726, 24309376007, 24388986190, 24467997408, 24546409792, 24624223473, 24701438583, 24778055251, 24854073606, 24929493777,
  25004315890, 25078540071, 25152166444, 25225195131, 25297626253, 25369459928, 25440696273, 25511335406, 25581377447, 25650822513,
  25719670720, 25787922178, 25855576996, 25922635278, 25989097125, 26054962634, 26120231901, 26184905017, 26248982069, 26312463139,
  26375348305, 26437637638, 26499331206, 26560429071, 26620931290, 26680837913, 26740148985, 26798864546, 26856984628, 26914509259,
  26971438458, 27027772239, 27083510610, 27138653573, 27193201122, 27247153242, 27300509912, 27353271102, 27405436773, 27457006879,
  27507981363, 27558360161, 27608143198, 27657330390, 27705921643, 27753916853, 27801315906, 27848118676, 27894325028, 27939934815,
  27984947876, 28029364040, 28073183123, 28116404928, 28159029244, 28201055848, 28242484502, 28283314953, 28323546934, 28363180162,
  28402214339, 28440649149, 28478484260, 28515719323, 28552353969, 28588387812, 28623820446, 28658651445, 28692880363, 28726506731,
  28759530059, 28791949833, 28823765515, 28854976540, 28885582319, 28915582233, 28944975637, 28973761853, 29001940174, 29029509858,
  29056470129, 29082820175, 29108559143, 29133686141, 29158200232, 29182100433, 29205385710, 29228054978, 29250107093, 29271540848,
  29292354968, 29312548104, 29332118822, 29351065596, 29369386790, 29387080639, 29404148555, 29420591929, 29436412137, 29451610894,
  29466190066, 29480150955, 29493494845, 29506222978, 29518336601, 29529836944, 29540725219, 29551002620, 29560670296, 29569729404,
  29578181084, 29586026456, 29593266622, 29599902641, 29605935525, 29611366322, 29616196116, 29620425863, 29624056475, 29627088954,
  29629524256, 29631363347, 29632607314, 29633257028, 29633313313, 29632777003, 29631648971, 29629930013, 29627620906, 29624722409,
  29621235260, 29617160181, 29612497902, 29607249135, 29601414543, 29594994768, 29587990465, 29580402269, 29572230857, 29563476824,
  29554140650, 29544222860, 29533723959, 29522644978, 29510985923, 29498747271, 29485929477, 29472532975, 29458558180, 29444005486,
  29428875265, 29413167868, 29396883591, 29380022743, 29362585612, 29344572464, 29325983543, 29306819070, 29287079210, 29266764140,
  29245874015, 29224408967, 29202369106, 29179754480, 29156565152, 29132801162, 29108462525, 29083549232, 29058061250, 29031998521,
  29005360962, 28978148425, 28950360777, 28921997859, 28893059486, 28863545447, 28833455503, 28802789902, 28771549291, 28739733251,
  28707341424, 28674373334, 28640828475, 28606706402, 28572006550, 28536728322, 28500871646, 28464435859, 28427420266, 28389824138,
  28351646714, 28312887198, 28273544760, 28233618635, 28193107922, 28152011682, 28110328939, 28068058785, 28025200167, 27981751993,
  27937713239, 27893082729, 27847859583, 27802042651, 27755630624, 27708622150, 27661015828, 27612810212, 27564003927, 27514595427,
  27464583114, 27413965338, 27362740395, 27310906656, 27258462304, 27205405462, 27151734193, 27097446699, 27042541021, 26987014830,
  26930866046, 26874092448, 26816691610, 26758661271, 26699998832, 26640701916, 26580767724, 26520193598, 26458976727, 26397114194,
  26334603005, 26271440044, 26207622061, 26143145717, 26078007552, 26012203983, 25945731310, 25878585665, 25810763178, 25742259679,
  25673070835, 25603192141, 25532618910, 25461346259, 25389369099, 25316682117, 25243279764, 25169156235, 25094305514, 25018721201,
  24942396570, 24865324543, 24787497650, 24708907992, 24629547199, 24549406370, 24468476037, 24386746018, 24304205363, 24220842233,
  24136643744, 24051595777, 23965682695, 23878886991, 23791188760, 23702564052, 23613553274, 23524154695, 23434366575, 23344248753,
  23253828475, 23163011320, 23071795485, 22980174881, 22888151933, 22795724782, 22702891548, 22609650330, 22515994821, 22421927472,
  22327446322, 22232549390, 22137234674, 22041495628, 21945325623, 21848731701, 21751720989, 21654272876, 21556380503, 21458060417,
  21359305727, 21260118972, 21160521841, 21060478559, 20959981982, 20859034602, 20757643846, 20655797509, 20553493161, 20450728334,
  20347500550, 20243807289, 20139651106, 20035029451, 19929934571, 19824363810, 19718319756, 19611799721, 19504811624, 19397342084,
  19289372113, 19180909651, 19071951813, 18962589293, 18852647787, 18742207578, 18631265651, 18519818951, 18407864379, 18295398794,
  18182419011, 18068921801, 17954897985, 17840350148, 17725274918, 17609668874, 17493528546, 17376850410, 17259624700, 17141853986,
  17023534582, 16904662759, 16785234704, 16665240092, 16544681478, 16423554893, 16301856278, 16179581520, 16056726439, 15933286787,
  15809258244, 15684629491, 15559402996, 15433574216, 15307138527, 15180091224, 15052427520, 14924230316, 14795567985, 14666259183,
  14536313516, 14405710699, 14274445227, 14142526880, 14009934563, 13876662477, 13742799733, 13608245130, 13472992481, 13337035503,
  13200367751, 13062982662, 12924873551, 12786050707, 12646489960, 12506184180, 12365126041, 12223326090, 12080758638, 11937415885,
  11793308530, 11648409625, 11502768352, 11356337842, 11209089828, 11061015294, 10912104950, 10762349287, 10611759403, 10460304374,
  10307973905, 10154757441, 10000644088, 9845645142, 9689726573, 9532876509, 9375082744, 9216367003, 9056700118, 8896016686,
  8734357236, 8571695275, 8407993666, 8243278246, 8077488831, 7910660820, 7742719791, 7573686918, 7403533380, 7232238324,
  7059785807, 6886151523, 6711309957, 6535242174, 6357924500, 6179332391, 5999442076, 5818221196, 5635665660, 5451720082,
  5266352571, 5079529503, 4891215072, 4701371006, 4509957439, 4316930724, 4122245333, 3925851815, 3727708597, 3527743675,
  3325895093, 3122095643, 2916271599, 2708342035, 2498218250, 2285801357, 2070985406, 1853638824, 1633620049, 1410766212,
  1184886703, 955757570, 723105003, 486593642, 245795859, 0]

private def c172_m0 : List Nat :=
[0, 186010484, 371428848, 556255098, 740489241, 924131286, 1107181241, 1289639116, 1471504921, 1652778667,
  1833460365, 2013550027, 2193047666, 2371953296, 2550266930, 2727988583, 2905118270, 3081656007, 3257601810, 3432955696,
  3607717683, 3781887789, 3955466032, 4128452432, 4300847008, 4472649780, 4643860769, 4814479996, 4984507482, 5153943249,
  5322787320, 5491039718, 5658700465, 5825769586, 5992247104, 6158133043, 6323427427, 6488130281, 6652241630, 6815761499,
  6978689913, 7141026897, 7302772477, 7463926678, 7624489525, 7784461044, 7943841260, 8102630198, 8260827883, 8418434340,
  8575449593, 8731873667, 8887706586, 9042948373, 9197599052, 9351658646, 9505127177, 9658004667, 9810291137, 9961986608,
  10113091100, 10263604632, 10413527223, 10562858890, 10711599650, 10859749518, 11007308509, 11154276637, 11300653914, 11446440351,
  11591635958, 11736240743, 11880254714, 12023677877, 12166510235, 12308751791, 12450402545, 12591462496, 12731931641, 12871809975,
  13011097491, 13149794180, 13287900030, 13425415027, 13562339155, 13698672395, 13834414725, 13969566120, 14104126553, 14238095994,
  14371474410, 14504261763, 14636458013, 14768063116, 14899077025, 15029499688, 15159331049, 15288571048, 15417219622, 15545276701,
  15672742212, 15799616075, 15925898207, 16051588518, 16176686913, 16301193289, 16425107539, 16548429548, 16671159194, 16793296347,
  16914840869, 17035792613, 17156151424, 17275917154, 17395089665, 17513668827, 17631654519, 17749046629, 17865845057, 17982049711,
  18097660507, 18212677367, 18327100222, 18440929009, 18554163672, 18666804163, 18778850440, 18890302467, 19001160216, 19111423665,
  19221092797, 19330167602, 19438648075, 19546534218, 19653826037, 19760523545, 19866626760, 19972135704, 20077050405, 20181370897,
  20285097218, 20388229411, 20490767524, 20592711610, 20694061724, 20794817928, 20894980285, 20994548864, 21093523737, 21191904978,
  21289692667, 21386886886, 21483487720, 21579495258, 21674909591, 21769730813, 21863959022, 21957594318, 22050636803, 22143086581,
  22234943758, 22326208446, 22416880755, 22506960798, 22596448689, 22685344544, 22773648480, 22861360616, 22948481072, 23035009970,
  23120947431, 23206293577, 23291048533, 23375212422, 23458785369, 23541767499, 23624158937, 23705959808, 23787170237, 23867790349,
  23947820268, 24027260118, 24106110023, 24184370105, 24262040486, 24339121287, 24415612628, 24491514628, 24566827403, 24641551069,
  24715685740, 24789231528, 24862188544, 24934556895, 25006336687, 25077528027, 25148131025, 25218145786, 25287572414, 25356411009,
  25424661668, 25492324483, 25559399542, 25625886931, 25691786733, 25757099028, 25821823890, 25885961388, 25949511588, 26012474549,
  26074850325, 26136638966, 26197840515, 26258455010, 26318482483, 26377922960, 26436776461, 26495042999, 26552722581, 26609815207,
  26666320872, 26722239564, 26777571264, 26832315944, 26886473568, 26940044092, 26993027465, 27045423626, 27097232506, 27148454025,
  27199088095, 27249134619, 27298593489, 27347464588, 27395747786, 27443442945, 27490549916, 27537068538, 27582998637, 27628340028,
  27673092513, 27717255882, 27760829910, 27803814361, 27846208983, 27888013511, 27929227664, 27969851146, 28009883645, 28049324833,
  28088174365, 28126431878, 28164096992, 28201169308, 28237648407, 28273533851, 28308825181, 28343521917, 28377623557, 28411129575,
  28444039421, 28476352521, 28508068272, 28539186047, 28569705188, 28599625008, 28628944789, 28657663780, 28685781195, 28713296212,
  28740207970, 28766515568, 28792218062, 28817314460, 28841803722, 28865684756, 28888956411, 28911617475, 28933666669, 28955102639,
  28975923949, 28996129069, 29015716363, 29034684066, 29053033545, 29070766151, 29087883215, 29104386051, 29120276313, 29135555805,
  29150225770, 29164287434, 29177741980, 29190590598, 29202834462, 29214474727, 29225512529, 29235948963, 29245785131, 29255022117,
  29263660987, 29271702790, 29279148530, 29285999167, 29292255696, 29297919148, 29302990428, 29307470396, 29311360003, 29314660155,
  29317371767, 29319495874, 29321033299, 29321984817, 29322351213, 29322133312, 29321331862, 29319947593, 29317981216, 29315433423,
  29312304889, 29308596299, 29304308319, 29299441567, 29293996640, 29287974148, 29281374682, 29274198875, 29266447279, 29258120332,
  29249218516, 29239742293, 29229692650, 29219069554, 29207873440, 29196104722, 29183763795, 29170851033, 29157366789, 29143311397,
  29128685169, 29113488362, 29097721246, 29081384071, 29064477066, 29047000437, 29028954369, 29010338989, 28991154438, 28971400836,
  28951078279, 28930186841, 28908726536, 28886697392, 28864099414, 28840932583, 28817196857, 28792892170, 28768018431, 28742575524,
  28716563269, 28689981501, 28662830030, 28635108639, 28606817086, 28577955102, 28548522901, 28518521095, 28487949236, 28456806937,
  28425093693, 28392808971, 28359952297, 28326523079, 28292520693, 28257945037, 28222795422, 28187071127, 28150771398, 28113895448,
  28076442456, 28038411568, 27999801994, 27960612809, 27920843051, 27880491721, 27839557887, 27798040474, 27755938367, 27713250520,
  27669975737, 27626113114, 27581661480, 27536619506, 27490985820, 27444759002, 27397937586, 27350520179, 27302505216, 27253891081,
  27204676107, 27154858573, 27104436833, 27053409053, 27001773341, 26949527745, 26896670451, 26843199485, 26789112504, 26734407416,
  26679081986, 26623133775, 26566560511, 26509359583, 26451528602, 26393064761, 26333965390, 26274227670, 26213848674, 26152825402,
  26091154729, 26028833399, 25965858067, 25902225268, 25837931415, 25772972803, 25707345562, 25641045819, 25574069402, 25506411979,
  25438069046, 25369035919, 25299307716, 25228879354, 25157745525, 25085900687, 25013339043, 24940054587, 24866040931, 24791291362,
  24715798817, 24639555845, 24562554567, 24484786635, 24406243174, 24326914745, 24246791199, 24165861623, 24084114220, 24001536153,
  23918113359, 23833830264, 23748669435, 23662611054, 23575631280, 23488267142, 23400516934, 23312378925, 23223851375, 23134994123,
  23045834415, 22956277830, 22866322565, 22775962531, 22685200153, 22594033572, 22502460908, 22410480260, 22318085321, 22225278542,
  22132057962, 22038421600, 21944367454, 21849888978, 21754979543, 21659646191, 21563896049, 21467708506, 21371076703, 21274017187,
  21176523067, 21078596882, 20980260321, 20881477609, 20782241602, 20682554792, 20582424606, 20481838839, 20380795061, 20279290804,
  20177323590, 20074890899, 19971995286, 19868634201, 19764799891, 19660489700, 19555706216, 19450446751, 19344719224, 19238510254,
  19131800853, 19024598961, 18916901693, 18808799743, 18700118807, 18590939168, 18481257811, 18371071681, 18260377679, 18149172664,
  18037453451, 17925216811, 17812453566, 17699166299, 17585351639, 17471006165, 17356126407, 17240708841, 17124743702, 17008233558,
  16891174724, 16773563471, 16655395986, 16536661944, 16417363900, 16297497885, 16177059840, 16056045652, 15934451141, 15812272059,
  15689504086, 15566135903, 15442169978, 15317601768, 15192426649, 15066639916, 14940236782, 14813300148, 14685898387, 14557850155,
  14429165058, 14299822811, 14169817909, 14039160132, 13907828386, 13775816870, 13643214696, 13509920663, 13375928584, 13241232176,
  13105824994, 12969700475, 12832851934, 12695289660, 12556989483, 12417944273, 12278146705, 12137607324, 11996300442, 11854218259,
  11711371474, 11567733139, 11423352436, 11278182496, 11132195052, 10985381088, 10837731314, 10689236221, 10539906907, 10389712448,
  10238642549, 10086686655, 9933833872, 9780095496, 9625437497, 9469848003, 9313314808, 9155859637, 8997453322, 8838030460,
  8677631581, 8516230190, 8353789151, 8190334301, 8025805456, 7860238015, 7693557556, 7525785253, 7356892285, 7186857799,
  7015665853, 6843292139, 6669711143, 6494903931, 6318846827, 6141515288, 5962885543, 5782925233, 5601630267, 5418945259,
  5234838318, 5049275820, 4862221959, 4673638463, 4483485467, 4291719323, 4098294502, 3903161554, 3706278906, 3507574554,
  3306986542, 3104447662, 2899884188, 2693215194, 2484351979, 2273195657, 2059640276, 1843554264, 1624796059, 1403202792,
  1178583853, 950715290, 719323293, 484072502, 244535289, 0]

private def c172_out : List Nat :=
[0, 186000963, 371409834, 556226620, 740451329, 924083969, 1107124549, 1289573078, 1471429567, 1652694026,
  1833366468, 2013446904, 2192935348, 2371831813, 2550136313, 2727848863, 2904969478, 3081498174, 3257434968, 3432779877,
  3607532918, 3781694110, 3955263471, 4128241021, 4300626779, 4472420766, 4643623002, 4814233509, 4984252308, 5153679421,
  5322514871, 5490758681, 5658410874, 5825471474, 5991940504, 6157817989, 6323103953, 6487798422, 6651901420, 6815412972,
  6978333103, 7140661839, 7302399205, 7463545227, 7624099930, 7784063340, 7943435482, 8102216381, 8260406062, 8418004550,
  8575011870, 8731428047, 8887253104, 9042487066, 9197129956, 9351181796, 9504642610, 9657512419, 9809791245, 9961479108,
  10112576028, 10263082025, 10412997117, 10562321322, 10711054657, 10859197137, 11006748777, 11153709591, 11300079591, 11445858789,
  11591047195, 11735644817, 11879651662, 12023067736, 12165893043, 12308127586, 12449771365, 12590824380, 12731286627, 12871158101,
  13010438795, 13149128700, 13287227805, 13424736095, 13561653554, 13697980164, 13833715902, 13968860745, 14103414665, 14237377631,
  14370749610, 14503530566, 14635720458, 14767319242, 14898326871, 15028743293, 15158568453, 15287802290, 15416444741, 15544495737,
  15671955204, 15798823063, 15925099230, 16050783616, 16175876125, 16300376656, 16424285100, 16547601343, 16670325263, 16792456729,
  16913995605, 17034941743, 17155294988, 17275055192, 17394222217, 17512795933, 17630776219, 17748162963, 17864956066, 17981155435,
  18096760986, 18211772642, 18326190333, 18440013996, 18553243576, 18665879024, 18777920298, 18889367363, 19000220190, 19110478757,
  19220143048, 19329213052, 19437688765, 19545570188, 19652857328, 19759550198, 19865648815, 19971153202, 20076063386, 20180379401,
  20284101286, 20387229084, 20489762842, 20591702613, 20693048453, 20793800423, 20893958587, 20993523013, 21092493773, 21190870942,
  21288654599, 21385844827, 21482441710, 21578445337, 21673855800, 21768673192, 21862897611, 21956529157, 22049567932, 22142014040,
  22233867588, 22325128687, 22415797447, 22505873981, 22595358403, 22684250829, 22772551376, 22860260163, 22947377310, 23033902938,
  23119837169, 23205180126, 23289931932, 23374092711, 23457662588, 23540641687, 23623030134, 23704828053, 23786035569, 23866652808,
  23946679893, 24026116949, 24104964099, 24183221466, 24260889171, 24337967335, 24414456078, 24490355519, 24565665774, 24640386959,
  24714519188, 24788062573, 24861017224, 24933383249, 25005160754, 25076349846, 25146950634, 25216963224, 25286387719, 25355224220,
  25423472822, 25491133618, 25558206697, 25624692144, 25690590043, 25755900472, 25820623506, 25884759215, 25948307663, 26011268909,
  26073643008, 26135430010, 26196629957, 26257242888, 26317268834, 26376707822, 26435559871, 26493824994, 26551503198, 26608594484,
  26665098846, 26721016272, 26776346742, 26831090229, 26885246697, 26938816102, 26991798392, 27044193507, 27096001377, 27147221923,
  27197855056, 27247900679, 27297358684, 27346228954, 27394511359, 27442205761, 27489312011, 27535829947, 27581759396, 27627100173,
  27671852079, 27716014905, 27759588426, 27802572405, 27844966590, 27886770716, 27927984501, 27968607650, 28008639851, 28048080776,
  28086930080, 28125187400, 28162852355, 28199924547, 28236403556, 28272288944, 28307580253, 28342277002, 28376378689, 28409884788,
  28442794749, 28475107997, 28506823931, 28537941922, 28568461313, 28598381416, 28627701513, 28656420854, 28684538652, 28712054085,
  28738966293, 28765274374, 28790977383, 28816074329, 28840564172, 28864445819, 28887718120, 28910379863, 28932429768, 28953866481,
  28974688566, 28994894493, 29014482626, 29033451200, 29051801583, 29069535124, 29086653154, 29103156988, 29119048279, 29134328831,
  29148999886, 29163062670, 29176518367, 29189368167, 29201613242, 29213254748, 29224293821, 29234731556, 29244569054, 29253807399,
  29262447657, 29270490876, 29277938061, 29284790171, 29291048201, 29296713182, 29301786020, 29306267573, 29310158793, 29313460585,
  29316173865, 29318299667, 29319838814, 29320792081, 29321160253, 29320944154, 29320144532, 29318762117, 29316797621, 29314251735,
  29311125134, 29307418502, 29303132506, 29298267763, 29292824870, 29286804438, 29280207056, 29273033358, 29265283896, 29256959107,
  29248059473, 29238585456, 29228538043, 29217917201, 29206723365, 29194956949, 29182618347, 29169707933, 29156226061, 29142173063,
  29127549252, 29112354885, 29096590232, 29080255543, 29063351046, 29045876947, 29027833431, 29009220625, 28990038670, 28970287686,
  28949967769, 28929078992, 28907621369, 28885594929, 28862999676, 28839835591, 28816102632, 28791800732, 28766929801, 28741489723,
  28715480317, 28688901419, 28661752837, 28634034355, 28605745731, 28576886696, 28547457464, 28517458646, 28486889795, 28455750523,
  28424040325, 28391758668, 28358905079, 28325478965, 28291479702, 28256907188, 28221760733, 28186039616, 28149743083, 28112870348,
  28075420589, 28037392952, 27998786647, 27959600749, 27919834295, 27879486287, 27838555793, 27797041737, 27754943005, 27712258550,
  27668987176, 27625127979, 27580679788, 27535641274, 27490011064, 27443787739, 27396969833, 27349555952, 27301544531, 27252933955,
  27203722556, 27153908613, 27103490480, 27052466323, 27000834250, 26948592308, 26895738684, 26842271403, 26788188123, 26733486751,
  26678165052, 26622220588, 26565651086, 26508453935, 26450626746, 26392166711, 26333071161, 26273337276, 26212962130, 26151942723,
  26090275929, 26027958493, 25964987068, 25901358190, 25837068272, 25772113610, 25706490332, 25640194566, 25573222140, 25505568722,
  25437229808, 25368200712, 25298476555, 25228052252, 25156922495, 25085081742, 25012524196, 24939243851, 24865234319, 24790488887,
  24715000492, 24638761682, 24561764579, 24484000835, 24405461574, 24326137358, 24246018037, 24165092698, 24083349544, 24000775739,
  23917357219, 23833078410, 23747921878, 23661867806, 23574892354, 23487532537, 23399786650, 23311652962, 23223129733, 23134276802,
  23045121415, 22955569151, 22865618207, 22775262494, 22684504437, 22593342177, 22501773834, 22409797507, 22317406889, 22224604431,
  22131388172, 22037756131, 21943706306, 21849232151, 21754327037, 21658998007, 21563252186, 21467068964, 21370441482, 21273386288,
  21175896489, 21077974625, 20979642386, 20880863996, 20781632310, 20681949821, 20581823956, 20481242511, 20380203055, 20278703119,
  20176740226, 20074311856, 19971420564, 19868063801, 19764233813, 19659927944, 19555148782, 19449893638, 19344170432, 19237965783,
  19131260703, 19024063132, 18916370186, 18808272557, 18699595942, 18590420624, 18480743589, 18370561780, 18259872100, 18148671407,
  18036956516, 17924724197, 17811965273, 17698682327, 17584871988, 17470530835, 17355655398, 17240242153, 17124281335, 17007775512,
  16890720999, 16773114067, 16654950904, 16536221183, 16416927460, 16297065766, 16176632042, 16055622175, 15934031985, 15811857225,
  15689093573, 15565729711, 15441768107, 15317204218, 15192033420, 15066251008, 14939852196, 14812919884, 14685522444, 14557478533,
  14428797757, 14299459832, 14169459251, 14038805795, 13907478370, 13775471176, 13642873323, 13509583611, 13375595854, 13240903767,
  13105500907, 12969380709, 12832536489, 12694978536, 12556682680, 12417641791, 12277848544, 12137313485, 11996010924, 11853933062,
  11711090598, 11567456584, 11423080202, 11277914583, 11131931460, 10985121817, 10837476364, 10688985592, 10539660599, 10389470461,
  10238404883, 10086453310, 9933604848, 9779870793, 9625217115, 9469631942, 9313103069, 9155652220, 8997250226, 8837831686,
  8677437128, 8516040058, 8353603341, 8190152812, 8025628288, 7860065168, 7693389030, 7525621048, 7356732401, 7186702236,
  7015514611, 6843145218, 6669568543, 6494765652, 6318712869, 6141385651, 5962760227, 5782804238, 5601513594, 5418832907,
  5234730287, 5049172110, 4862122570, 4673543395, 4483394720, 4291632897, 4098212398, 3903083771, 3706205444, 3507505414,
  3306921723, 3104387164, 2899828011, 2693163338, 2484304444, 2273152443, 2059601383, 1843519692, 1624765809, 1403176863,
  1178562246, 950698004, 719310328, 484063859, 244530968, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 625 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 495 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 103956585 104762450 1000000 tailC_130_1024 495 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 346743406438 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    346743406438 * 805865 ^ 120 ≤ 2 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 625, (runPrimalTours 625 130 1024 120 (gsInitList180 625)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 625) (b := 130) (epsP := 1024) (s_sub_b := 495) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 103956585) (bp := 104762450) (p := 805865) (q := 1000000)
    (D := 1000000000) (A := 346743406438) (B := 2) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 625 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 456) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 625 170 44000 6 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 455) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 625 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 454) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 625 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 453) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 625 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 453) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 625 172 44000 18 c171_out = c172_out := by
  have ha0 : runPrimalTours 625 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 625 172 44000 18 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 625 172 44000 t c171_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 625 172 44000 14 4 c171_out).trans
        ((congrArg (runPrimalTours 625 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 625 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 625 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 185999170 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 625 W14_D_FIN W14_EPS_172 (runCone 625 w14OuterCone c172_out) = 185999170 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 185999170 D24 (2554962 * 2554962) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 625 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 625 625 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 625 625 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 625, (gsSchedUQ24_180 625 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 625 w14OuterStages = (runPrimalTours 625 172 W14_EPS_172 18 (runPrimalTours 625 171 W14_EPS_172 3 (runPrimalTours 625 170 W14_EPS_172 6 (runPrimalTours 625 169 W14_EPS_172 1 (runPrimalTours 625 130 W14_EPS_PRE 120 (gsInitList180 625)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 625 w14OuterStages = (runPrimalTours 625 172 44000 18 (runPrimalTours 625 171 44000 3 (runPrimalTours 625 170 44000 6 (runPrimalTours 625 169 44000 1 (runPrimalTours 625 130 1024 120 (gsInitList180 625)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 625, (runPrimalTours 625 169 44000 1 (runPrimalTours 625 130 1024 120 (gsInitList180 625))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 625, (runPrimalTours 625 170 44000 6 (runPrimalTours 625 169 44000 1 (runPrimalTours 625 130 1024 120 (gsInitList180 625)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h1 r hr
  have h3 : ∀ r ≤ 625, (runPrimalTours 625 171 44000 3 (runPrimalTours 625 170 44000 6 (runPrimalTours 625 169 44000 1 (runPrimalTours 625 130 1024 120 (gsInitList180 625))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 625 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 625) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 625) (le_refl 625)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 625) (le_refl 625)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 185999170 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 625 W14_D_FIN W14_EPS_172
            (runCone 625 w14OuterCone (gsSchedUQ24_180 625 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 625 W14_D_FIN W14_EPS_172 (runCone 625 w14OuterCone c172_out) := hmono_n
      _ = 185999170 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((185999170 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2554962 * 2554962 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
