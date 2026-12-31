import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 649` Hermite Multiplier (`gamma = 3153290 / 10000 = 315.329000`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x3 -> 170x5 -> 171x4 -> 172x16` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `193059316` (`gamma_exact = 315.328823 <= 315.329000`).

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
def W14_GAMMA_NUM : Nat := 3153290
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 5 W14_EPS_172
  , .primal 171 4 W14_EPS_172
  , .primal 172 16 W14_EPS_172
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
[0, 1636775424, 3268499072, 4895170944, 6516791040, 8133359360, 9744875904, 11351340672, 12952753664, 14549114880,
  16140424320, 17726681984, 19307887872, 20884041984, 22455144320, 24021194880, 25582193664, 27138140672, 28689035904, 30234879360,
  31775671040, 33311410944, 34842099072, 36367735424, 37888320000, 39403852800, 40914333824, 42419763072, 43920140544, 45415466240,
  46905740160, 48390962304, 49871132672, 51346251264, 52816318080, 54281333120, 55741296384, 57196207872, 58646067584, 60090875520,
  61530631680, 62965336064, 64394988672, 65819589504, 67239138560, 68653635840, 70063081344, 71467475072, 72866817024, 74261107200,
  75650345600, 77034532224, 78413667072, 79787750144, 81156781440, 82520760960, 83879688704, 85233564672, 86582388864, 87926161280,
  89264881920, 90598550784, 91927167872, 93250733184, 94569246720, 95882708480, 97191118464, 98494476672, 99792783104, 101086037760,
  102374240640, 103657391744, 104935491072, 106208538624, 107476534400, 108739478400, 109997370624, 111250211072, 112497999744, 113740736640,
  114978421760, 116211055104, 117438636672, 118661166464, 119878644480, 121091070720, 122298445184, 123500767872, 124698038784, 125890257920,
  127077425280, 128259540864, 129436604672, 130608616704, 131775576960, 132937485440, 134094342144, 135246147072, 136392900224, 137534601600,
  138671251200, 139802849024, 140929395072, 142050889344, 143167331840, 144278722560, 145385061504, 146486348672, 147582584064, 148673767680,
  149759899520, 150840979584, 151917007872, 152987984384, 154053909120, 155114782080, 156170603264, 157221372672, 158267090304, 159307756160,
  160343370240, 161373932544, 162399443072, 163419901824, 164435308800, 165445664000, 166450967424, 167451219072, 168446418944, 169436567040,
  170421663360, 171401707904, 172376700672, 173346641664, 174311530880, 175271368320, 176226153984, 177175887872, 178120569984, 179060200320,
  179994778880, 180924305664, 181848780672, 182768203904, 183682575360, 184591895040, 185496162944, 186395379072, 187289543424, 188178656000,
  189062716800, 189941725824, 190815683072, 191684588544, 192548442240, 193407244160, 194260994304, 195109692672, 195953339264, 196791934080,
  197625477120, 198453968384, 199277407872, 200095795584, 200909131520, 201717415680, 202520648064, 203318828672, 204111957504, 204900034560,
  205683059840, 206461033344, 207233955072, 208001825024, 208764643200, 209522409600, 210275124224, 211022787072, 211765398144, 212502957440,
  213235464960, 213962920704, 214685324672, 215402676864, 216114977280, 216822225920, 217524422784, 218221567872, 218913661184, 219600702720,
  220282692480, 220959630464, 221631516672, 222298351104, 222960133760, 223616864640, 224268543744, 224915171072, 225556746624, 226193270400,
  226824742400, 227451162624, 228072531072, 228688847744, 229300112640, 229906325760, 230507487104, 231103596672, 231694654464, 232280660480,
  232861614720, 233437517184, 234008367872, 234574166784, 235134913920, 235690609280, 236241252864, 236786844672, 237327384704, 237862872960,
  238393309440, 238918694144, 239439027072, 239954308224, 240464537600, 240969715200, 241469841024, 241964915072, 242454937344, 242939907840,
  243419826560, 243894693504, 244364508672, 244829272064, 245288983680, 245743643520, 246193251584, 246637807872, 247077312384, 247511765120,
  247941166080, 248365515264, 248784812672, 249199058304, 249608252160, 250012394240, 250411484544, 250805523072, 251194509824, 251578444800,
  251957328000, 252331159424, 252699939072, 253063666944, 253422343040, 253775967360, 254124539904, 254468060672, 254806529664, 255139946880,
  255468312320, 255791625984, 256109887872, 256423097984, 256731256320, 257034362880, 257332417664, 257625420672, 257913371904, 258196271360,
  258474119040, 258746914944, 259014659072, 259277351424, 259534992000, 259787580800, 260035117824, 260277603072, 260515036544, 260747418240,
  260974748160, 261197026304, 261414252672, 261626427264, 261833550080, 262035621120, 262232640384, 262424607872, 262611523584, 262793387520,
  262970199680, 263141960064, 263308668672, 263470325504, 263626930560, 263778483840, 263924985344, 264066435072, 264202833024, 264334179200,
  264460473600, 264581716224, 264697907072, 264809046144, 264915133440, 265016168960, 265112152704, 265203084672, 265288964864, 265369793280,
  265445569920, 265516294784, 265581967872, 265642589184, 265698158720, 265748676480, 265794142464, 265834556672, 265869919104, 265900229760,
  265925488640, 265945695744, 265960851072, 265970954624, 265976006400, 265976006400, 265970954624, 265960851072, 265945695744, 265925488640,
  265900229760, 265869919104, 265834556672, 265794142464, 265748676480, 265698158720, 265642589184, 265581967872, 265516294784, 265445569920,
  265369793280, 265288964864, 265203084672, 265112152704, 265016168960, 264915133440, 264809046144, 264697907072, 264581716224, 264460473600,
  264334179200, 264202833024, 264066435072, 263924985344, 263778483840, 263626930560, 263470325504, 263308668672, 263141960064, 262970199680,
  262793387520, 262611523584, 262424607872, 262232640384, 262035621120, 261833550080, 261626427264, 261414252672, 261197026304, 260974748160,
  260747418240, 260515036544, 260277603072, 260035117824, 259787580800, 259534992000, 259277351424, 259014659072, 258746914944, 258474119040,
  258196271360, 257913371904, 257625420672, 257332417664, 257034362880, 256731256320, 256423097984, 256109887872, 255791625984, 255468312320,
  255139946880, 254806529664, 254468060672, 254124539904, 253775967360, 253422343040, 253063666944, 252699939072, 252331159424, 251957328000,
  251578444800, 251194509824, 250805523072, 250411484544, 250012394240, 249608252160, 249199058304, 248784812672, 248365515264, 247941166080,
  247511765120, 247077312384, 246637807872, 246193251584, 245743643520, 245288983680, 244829272064, 244364508672, 243894693504, 243419826560,
  242939907840, 242454937344, 241964915072, 241469841024, 240969715200, 240464537600, 239954308224, 239439027072, 238918694144, 238393309440,
  237862872960, 237327384704, 236786844672, 236241252864, 235690609280, 235134913920, 234574166784, 234008367872, 233437517184, 232861614720,
  232280660480, 231694654464, 231103596672, 230507487104, 229906325760, 229300112640, 228688847744, 228072531072, 227451162624, 226824742400,
  226193270400, 225556746624, 224915171072, 224268543744, 223616864640, 222960133760, 222298351104, 221631516672, 220959630464, 220282692480,
  219600702720, 218913661184, 218221567872, 217524422784, 216822225920, 216114977280, 215402676864, 214685324672, 213962920704, 213235464960,
  212502957440, 211765398144, 211022787072, 210275124224, 209522409600, 208764643200, 208001825024, 207233955072, 206461033344, 205683059840,
  204900034560, 204111957504, 203318828672, 202520648064, 201717415680, 200909131520, 200095795584, 199277407872, 198453968384, 197625477120,
  196791934080, 195953339264, 195109692672, 194260994304, 193407244160, 192548442240, 191684588544, 190815683072, 189941725824, 189062716800,
  188178656000, 187289543424, 186395379072, 185496162944, 184591895040, 183682575360, 182768203904, 181848780672, 180924305664, 179994778880,
  179060200320, 178120569984, 177175887872, 176226153984, 175271368320, 174311530880, 173346641664, 172376700672, 171401707904, 170421663360,
  169436567040, 168446418944, 167451219072, 166450967424, 165445664000, 164435308800, 163419901824, 162399443072, 161373932544, 160343370240,
  159307756160, 158267090304, 157221372672, 156170603264, 155114782080, 154053909120, 152987984384, 151917007872, 150840979584, 149759899520,
  148673767680, 147582584064, 146486348672, 145385061504, 144278722560, 143167331840, 142050889344, 140929395072, 139802849024, 138671251200,
  137534601600, 136392900224, 135246147072, 134094342144, 132937485440, 131775576960, 130608616704, 129436604672, 128259540864, 127077425280,
  125890257920, 124698038784, 123500767872, 122298445184, 121091070720, 119878644480, 118661166464, 117438636672, 116211055104, 114978421760,
  113740736640, 112497999744, 111250211072, 109997370624, 108739478400, 107476534400, 106208538624, 104935491072, 103657391744, 102374240640,
  101086037760, 99792783104, 98494476672, 97191118464, 95882708480, 94569246720, 93250733184, 91927167872, 90598550784, 89264881920,
  87926161280, 86582388864, 85233564672, 83879688704, 82520760960, 81156781440, 79787750144, 78413667072, 77034532224, 75650345600,
  74261107200, 72866817024, 71467475072, 70063081344, 68653635840, 67239138560, 65819589504, 64394988672, 62965336064, 61530631680,
  60090875520, 58646067584, 57196207872, 55741296384, 54281333120, 52816318080, 51346251264, 49871132672, 48390962304, 46905740160,
  45415466240, 43920140544, 42419763072, 40914333824, 39403852800, 37888320000, 36367735424, 34842099072, 33311410944, 31775671040,
  30234879360, 28689035904, 27138140672, 25582193664, 24021194880, 22455144320, 20884041984, 19307887872, 17726681984, 16140424320,
  14549114880, 12952753664, 11351340672, 9744875904, 8133359360, 6516791040, 4895170944, 3268499072, 1636775424, 0]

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
[0, 233998752, 467278030, 699837836, 931678170, 1162799033, 1393200426, 1622882350, 1851844805, 2080087792,
  2307611310, 2534415360, 2760499942, 2985865055, 3210510699, 3434436874, 3657643578, 3880130811, 4101898571, 4322946858,
  4543275670, 4762885005, 4981774861, 5199945237, 5417396131, 5634127540, 5850139462, 6065431895, 6280004836, 6493858282,
  6706992231, 6919406680, 7131101626, 7342077066, 7552332997, 7761869415, 7970686318, 8178783702, 8386161564, 8592819901,
  8798758709, 9003977985, 9208477726, 9412257928, 9615318589, 9817659705, 10019281273, 10220183290, 10420365753, 10619828659,
  10818572005, 11016595789, 11213900008, 11410484660, 11606349742, 11801495253, 11995921190, 12189627552, 12382614337, 12574881543,
  12766429169, 12957257215, 13147365679, 13336754561, 13525423861, 13713373578, 13900603713, 14087114266, 14272905238, 14457976629,
  14642328441, 14825960675, 15008873333, 15191066417, 15372539930, 15553293873, 15733328250, 15912643064, 16091238318, 16269114015,
  16446270160, 16622706757, 16798423810, 16973421325, 17147699306, 17321257758, 17494096688, 17666216100, 17837616001, 18008296398,
  18178257296, 18347498703, 18516020625, 18683823069, 18850906043, 19017269554, 19182913610, 19347838218, 19512043387, 19675529124,
  19838295437, 20000342334, 20161669823, 20322277913, 20482166611, 20641335926, 20799785865, 20957516437, 21114527649, 21270819508,
  21426392022, 21581245199, 21735379045, 21888793566, 22041488769, 22193464660, 22344721244, 22495258526, 22645076510, 22794175200,
  22942554599, 23090214710, 23237155534, 23383377073, 23528879326, 23673662292, 23817725969, 23961070354, 24103695442, 24245601228,
  24386787704, 24527254862, 24667002692, 24806031181, 24944340316, 25081930082, 25218800462, 25354951439, 25490382994, 25625095108,
  25759087761, 25892360931, 26024914597, 26156748737, 26287863330, 26418258352, 26547933782, 26676889596, 26805125773, 26932642290,
  27059439125, 27185516257, 27310873665, 27435511328, 27559429226, 27682627339, 27805105650, 27926864140, 28047902792, 28168221591,
  28287820521, 28406699568, 28524858720, 28642297964, 28759017290, 28875016688, 28990296150, 29104855669, 29218695239, 29331814856,
  29444214517, 29555894220, 29666853965, 29777093753, 29886613586, 29995413468, 30103493405, 30210853405, 30317493475, 30423413626,
  30528613870, 30633094220, 30736854691, 30839895298, 30942216060, 31043816995, 31144698124, 31244859469, 31344301053, 31443022900,
  31541025037, 31638307490, 31734870288, 31830713461, 31925837038, 32020241052, 32113925535, 32206890520, 32299136042, 32390662137,
  32481468840, 32571556188, 32660924219, 32749572971, 32837502482, 32924712792, 33011203939, 33096975964, 33182028906, 33266362805,
  33349977702, 33432873636, 33515050646, 33596508772, 33677248053, 33757268527, 33836570232, 33915153205, 33993017483, 34070163100,
  34146590091, 34222298489, 34297288325, 34371559629, 34445112429, 34517946752, 34590062623, 34661460064, 34732139095, 34802099734,
  34871341995, 34939865891, 35007671432, 35074758623, 35141127467, 35206777962, 35271710104, 35335923884, 35399419289, 35462196300,
  35524254895, 35585595047, 35646216722, 35706119882, 35765304481, 35823770469, 35881517788, 35938546373, 35994856152, 36050447044,
  36105318962, 36159471808, 36212905477, 36265619852, 36317614807, 36368890205, 36419445897, 36469281721, 36518397503, 36566793054,
  36614468171, 36661422633, 36707656201, 36753168655, 36797959794, 36842029433, 36885377403, 36928003552, 36969907743, 37011089860,
  37051549798, 37091287466, 37130302788, 37168595702, 37206166159, 37243014124, 37279139575, 37314542502, 37349222906, 37383180802,
  37416416215, 37448929180, 37480719744, 37511787964, 37542133907, 37571757648, 37600659272, 37628838873, 37656296554, 37683032424,
  37709046600, 37734339207, 37758910377, 37782760248, 37805888965, 37828296679, 37849983545, 37870949724, 37891195382, 37910720689,
  37929525820, 37947610952, 37964976267, 37981621954, 37997548216, 38012755255, 38027243277, 38041012487, 38054063091, 38066395295,
  38078009305, 38088905327, 38099083570, 38108544242, 38117287549, 38125313694, 38132622878, 38139215299, 38145091152, 38150250627,
  38154693913, 38158421192, 38161432642, 38163728437, 38165308745, 38166173728, 38166323542, 38165758337, 38164478259, 38162483448,
  38159774034, 38156350140, 38152211879, 38147359355, 38141792664, 38135511890, 38128517108, 38120808381, 38112385760, 38103249285,
  38093398984, 38082834871, 38071556947, 38059565200, 38046859605, 38033440118, 38019306682, 38004459222, 37988897647, 37972621849,
  37955631699, 37937927053, 37919507744, 37900373586, 37880524372, 37859959873, 37838679838, 37816683991, 37793972032, 37770543635,
  37746398448, 37721536091, 37695956157, 37669658207, 37642641774, 37614906357, 37586451422, 37557276400, 37527380685, 37496763633,
  37465424558, 37433362734, 37400577389, 37367067707, 37332832822, 37297871817, 37262183721, 37225767506, 37188622082, 37150746296,
  37112138926, 37072798675, 37032724169, 36991913948, 36950366462, 36908080059, 36865052978, 36821283338, 36776769122, 36731508160,
  36685498108, 36638736412, 36591225194, 36542966622, 36493962744, 36444215447, 36393726663, 36342498288, 36290532901, 36237831720,
  36184396572, 36130229246, 36075331494, 36019705031, 35963351534, 35906272644, 35848469963, 35789945011, 35730699315, 35670734366,
  35610051616, 35548652480, 35486538335, 35423710472, 35360170192, 35295918757, 35230957391, 35165287280, 35098909521, 35031825222,
  34964035453, 34895541243, 34826343582, 34756443421, 34685841670, 34614539200, 34542536787, 34469835221, 34396435251, 34322337584,
  34247542886, 34172051781, 34095865526, 34018985893, 33941413248, 33863148026, 33784190504, 33704540913, 33624199559, 33543166583,
  33461442080, 33379026831, 33295920831, 33212124028, 33127636322, 33042457565, 32956587559, 32870026056, 32782772890, 32694827710,
  32606190112, 32516859640, 32426835923, 32336118394, 32244706431, 32152599500, 32059796862, 31966298164, 31872102695, 31777209531,
  31681617686, 31585326111, 31488333692, 31390639409, 31292242011, 31193140179, 31093332522, 30992817576, 30891593977, 30789660107,
  30687014272, 30583654695, 30479579781, 30374787724, 30269276227, 30163043324, 30056086860, 29948404411, 29839993770, 29730852285,
  29620977598, 29510366794, 29399017146, 29286925726, 29174089467, 29060505204, 28946169611, 28831079190, 28715230324, 28598619244,
  28481242020, 28363094571, 28244172597, 28124471802, 28003987496, 27882714781, 27760648538, 27637783413, 27514113800, 27389633828,
  27264337338, 27138217869, 27011268629, 26883482560, 26754852105, 26625369291, 26495025690, 26363812373, 26231719859, 26098738060,
  25964856207, 25830062803, 25694345430, 25557690682, 25420084008, 25281509511, 25141949706, 25001385150, 24859794000, 24717151346,
  24573427490, 24429227986, 24284560756, 24139412421, 23993763996, 23847623424, 23700987823, 23553947889, 23406329321, 23258212405,
  23109594130, 22960471442, 22810841247, 22660700406, 22510045738, 22358874016, 22207176066, 22054954474, 21902205873, 21748926845,
  21595113924, 21440763589, 21285866079, 21130423966, 20974433568, 20817891160, 20660792934, 20503128568, 20344900621, 20186105129,
  20026738036, 19866795234, 19706272548, 19545165735, 19383470478, 19221175463, 19058283163, 18894789041, 18730688477, 18565976771,
  18400649142, 18234788496, 18068463211, 17901491948, 17733884320, 17565620048, 17396693632, 17227114859, 17056862641, 16885931184,
  16714409606, 16542196713, 16369286325, 16195672166, 16021347799, 15846306668, 15670542095, 15494064378, 15316849355, 15138889904,
  14960178709, 14780726324, 14600507070, 14419513157, 14237755292, 14055206538, 13871916088, 13687837083, 13502941268, 13317219637,
  13130662912, 12943261597, 12755026802, 12565927615, 12375953756, 12185094683, 11993339517, 11800699569, 11607140824, 11412651427,
  11217219189, 11020865852, 10823562266, 10625243048, 10425948746, 10225652888, 10024318358, 9821971017, 9618550704, 9414092843,
  9208523038, 9001862491, 8794082410, 8585161972, 8375085268, 8163828024, 7951364763, 7737676587, 7522739862, 7306530089,
  7089023542, 6870187912, 6650019161, 6428461959, 6205484478, 5981053158, 5755132266, 5527683607, 5298667402, 5068040095,
  4835756261, 4601766561, 4366029549, 4128473361, 3889036198, 3647651033, 3404244343, 3158735439, 2911035895, 2661047151,
  2408663645, 2153754283, 1896178101, 1635772995, 1372349381, 1105684737, 835507403, 561485600, 283198863, 0]

private def eVec130 : List Nat :=
[0, 6601079, 13188360, 19761713, 26321006, 32866107, 39396887, 45913217, 52414967, 58902009,
  65374215, 71831458, 78273613, 84700552, 91112151, 97508285, 103888830, 110253664, 116602662, 122935704,
  129252668, 135553432, 141837878, 148105885, 154357335, 160592109, 166810090, 173011161, 179195205, 185362108,
  191511754, 197644029, 203758820, 209856012, 215935495, 221997157, 228040885, 234066572, 240074105, 246063377,
  252034280, 257986705, 263920546, 269835697, 275732051, 281609505, 287467954, 293307293, 299127421, 304928236,
  310709635, 316471518, 322213785, 327936336, 333639073, 339321898, 344984713, 350627422, 356249928, 361852137,
  367433954, 372995285, 378536036, 384056116, 389555433, 395033895, 400491413, 405927896, 411343256, 416737404,
  422110252, 427461715, 432791706, 438100139, 443386930, 448651995, 453895250, 459116613, 464316001, 469493335,
  474648533, 479781516, 484892204, 489980519, 495046384, 500089722, 505110456, 510108511, 515083813, 520036286,
  524965859, 529872458, 534756011, 539616447, 544453695, 549267687, 554058352, 558825622, 563569430, 568289709,
  572986392, 577659414, 582308711, 586934217, 591535869, 596113606, 600667364, 605197083, 609702702, 614184160,
  618641400, 623074362, 627482988, 631867222, 636227007, 640562287, 644873008, 649159115, 653420554, 657657273,
  661869219, 666056341, 670218588, 674355910, 678468258, 682555582, 686617835, 690654969, 694666937, 698653695,
  702615195, 706551394, 710462247, 714347711, 718207745, 722042304, 725851350, 729634840, 733392735, 737124996,
  740831584, 744512462, 748167592, 751796939, 755400466, 758978139, 762529923, 766055785, 769555692, 773029612,
  776477513, 779899366, 783295139, 786664804, 790008333, 793325697, 796616870, 799881825, 803120536, 806332979,
  809519130, 812678965, 815812461, 818919597, 822000350, 825054701, 828082630, 831084117, 834059144, 837007694,
  839929749, 842825294, 845694312, 848536788, 851352710, 854142062, 856904833, 859641010, 862350582, 865033538,
  867689869, 870319566, 872922618, 875499020, 878048763, 880571842, 883068250, 885537982, 887981033, 890397401,
  892787082, 895150073, 897486373, 899795980, 902078895, 904335117, 906564648, 908767488, 910943641, 913093108,
  915215894, 917312002, 919381437, 921424205, 923440312, 925429763, 927392568, 929328733, 931238267, 933121178,
  934977478, 936807176, 938610283, 940386810, 942136771, 943860176, 945557041, 947227378, 948871202, 950488529,
  952079373, 953643751, 955181681, 956693178, 958178261, 959636949, 961069260, 962475214, 963854831, 965208132,
  966535137, 967835869, 969110350, 970358602, 971580648, 972776513, 973946220, 975089795, 976207262, 977298648,
  978363978, 979403280, 980416580, 981403907, 982365288, 983300753, 984210330, 985094048, 985951939, 986784032,
  987590359, 988370951, 989125839, 989855056, 990558636, 991236610, 991889012, 992515878, 993117240, 993693134,
  994243595, 994768659, 995268362, 995742741, 996191834, 996615680, 997014318, 997387789, 997736135, 998059398,
  998357621, 998630849, 998879125, 999102497, 999301009, 999474710, 999623647, 999747868, 999847424, 999922364,
  999972739, 999998600, 1000000000, 999976991, 999929626, 999857960, 999762047, 999641942, 999497701, 999329381,
  999137038, 998920730, 998680514, 998416450, 998128596, 997817013, 997481759, 997122895, 996740483, 996334584,
  995905260, 995452573, 994976585, 994477361, 993954963, 993409456, 992840904, 992249371, 991634924, 990997626,
  990337545, 989654746, 988949296, 988221261, 987470709, 986697707, 985902323, 985084624, 984244680, 983382558,
  982498328, 981592058, 980663819, 979713678, 978741707, 977747975, 976732552, 975695510, 974636917, 973556846,
  972455367, 971332552, 970188472, 969023197, 967836801, 966629355, 965400931, 964151600, 962881436, 961590510,
  960278895, 958946664, 957593889, 956220643, 954827000, 953413031, 951978811, 950524412, 949049907, 947555370,
  946040875, 944506494, 942952301, 941378369, 939784773, 938171586, 936538881, 934886731, 933215212, 931524396,
  929814357, 928085169, 926336905, 924569640, 922783446, 920978398, 919154569, 917312034, 915450864, 913571136,
  911672920, 909756293, 907821326, 905868093, 903896669, 901907125, 899899536, 897873975, 895830514, 893769228,
  891690189, 889593470, 887479145, 885347285, 883197964, 881031255, 878847230, 876645962, 874427522, 872191984,
  869939420, 867669902, 865383560, 863080523, 860760921, 858424880, 856072527, 853703988, 851319386, 848918846,
  846502490, 844070440, 841622817, 839159739, 836681327, 834187698, 831678969, 829155257, 826616676, 824063341,
  821495366, 818912863, 816315943, 813704718, 811079298, 808439792, 805786308, 803118955, 800437837, 797743062,
  795034735, 792312959, 789577838, 786829476, 784067972, 781293430, 778505949, 775705628, 772892567, 770066863,
  767228613, 764377915, 761514864, 758639554, 755752081, 752852537, 749941016, 747017610, 744082410, 741135507,
  738176990, 735206950, 732225475, 729232653, 726228571, 723213315, 720186973, 717149628, 714101366, 711042270,
  707972425, 704891912, 701800813, 698699211, 695587186, 692464818, 689332186, 686189370, 683036448, 679873498,
  676700596, 673517820, 670325245, 667122947, 663911000, 660689479, 657458457, 654218008, 650968204, 647709116,
  644440817, 641163378, 637876867, 634581356, 631276914, 627963608, 624641508, 621310681, 617971195, 614623115,
  611266508, 607901439, 604527974, 601146177, 597756113, 594357844, 590951434, 587536946, 584114441, 580683982,
  577245629, 573799444, 570345486, 566883816, 563414492, 559937574, 556453120, 552961187, 549461834, 545955118,
  542441095, 538919821, 535391352, 531855744, 528313051, 524763328, 521206629, 517643008, 514072518, 510495211,
  506911141, 503320358, 499722916, 496118864, 492508255, 488891138, 485267563, 481637580, 478001239, 474358588,
  470709676, 467060764, 463411852, 459762940, 456114028, 452465116, 448816204, 445167292, 441518380, 437869468,
  434220556, 430571644, 426922732, 423273820, 419624908, 415975996, 412327084, 408678172, 405029260, 401380348,
  397731436, 394082524, 390433612, 386784700, 383135788, 379486876, 375837964, 372189052, 368540140, 364891228,
  361242316, 357593404, 353944492, 350295580, 346646668, 342997756, 339348844, 335699932, 332051020, 328402108,
  324753196, 321104284, 317455372, 313806460, 310157548, 306508636, 302859724, 299210812, 295561900, 291912988,
  288264076, 284615164, 280966252, 277317340, 273668428, 270019516, 266370604, 262721692, 259072780, 255423868,
  251774956, 248126044, 244477132, 240828220, 237179308, 233530396, 229881484, 226232572, 222583660, 218934748,
  215285836, 211636924, 207988012, 204339100, 200690188, 197041276, 193392364, 189743452, 186094540, 182445628,
  178796716, 175147804, 171498892, 167849980, 164201068, 160552156, 156903244, 153254332, 149605420, 145956508,
  142307596, 138658684, 135009772, 131360860, 127711948, 124063036, 120414124, 116765212, 113116300, 109467388,
  105818476, 102169564, 98520651, 94871738, 91222825, 87573912, 83924999, 80276086, 76627173, 72978260,
  69329347, 65680434, 62031521, 58382608, 54733695, 51084782, 47435869, 43786956, 40138043, 36489130,
  32840217, 29191304, 25542391, 21893478, 18244565, 14595652, 10946739, 7297826, 3648913, 0]

private def u130 : List Nat :=
[0, 233998753, 467278031, 699837837, 931678171, 1162799034, 1393200427, 1622882351, 1851844806, 2080087793,
  2307611311, 2534415362, 2760499944, 2985865057, 3210510701, 3434436876, 3657643580, 3880130813, 4101898573, 4322946860,
  4543275672, 4762885008, 4981774864, 5199945240, 5417396134, 5634127543, 5850139465, 6065431898, 6280004839, 6493858285,
  6706992234, 6919406683, 7131101630, 7342077070, 7552333001, 7761869419, 7970686322, 8178783706, 8386161568, 8592819905,
  8798758713, 9003977989, 9208477730, 9412257933, 9615318594, 9817659710, 10019281278, 10220183295, 10420365758, 10619828664,
  10818572010, 11016595794, 11213900013, 11410484665, 11606349748, 11801495259, 11995921196, 12189627558, 12382614343, 12574881549,
  12766429175, 12957257221, 13147365685, 13336754567, 13525423867, 13713373584, 13900603720, 14087114273, 14272905245, 14457976636,
  14642328448, 14825960682, 15008873340, 15191066424, 15372539937, 15553293880, 15733328257, 15912643071, 16091238325, 16269114023,
  16446270168, 16622706765, 16798423818, 16973421333, 17147699314, 17321257766, 17494096696, 17666216108, 17837616009, 18008296406,
  18178257304, 18347498711, 18516020634, 18683823078, 18850906052, 19017269563, 19182913619, 19347838227, 19512043396, 19675529133,
  19838295446, 20000342343, 20161669832, 20322277922, 20482166620, 20641335935, 20799785875, 20957516447, 21114527659, 21270819518,
  21426392032, 21581245209, 21735379055, 21888793576, 22041488779, 22193464670, 22344721254, 22495258536, 22645076520, 22794175210,
  22942554609, 23090214720, 23237155545, 23383377084, 23528879337, 23673662303, 23817725980, 23961070365, 24103695453, 24245601239,
  24386787715, 24527254873, 24667002703, 24806031192, 24944340327, 25081930093, 25218800473, 25354951450, 25490383006, 25625095120,
  25759087773, 25892360943, 26024914609, 26156748749, 26287863342, 26418258364, 26547933794, 26676889608, 26805125785, 26932642302,
  27059439137, 27185516269, 27310873677, 27435511340, 27559429238, 27682627351, 27805105662, 27926864152, 28047902805, 28168221604,
  28287820534, 28406699581, 28524858733, 28642297977, 28759017303, 28875016701, 28990296163, 29104855682, 29218695252, 29331814869,
  29444214530, 29555894233, 29666853978, 29777093766, 29886613599, 29995413481, 30103493418, 30210853418, 30317493488, 30423413639,
  30528613884, 30633094234, 30736854705, 30839895312, 30942216074, 31043817009, 31144698138, 31244859483, 31344301067, 31443022914,
  31541025051, 31638307504, 31734870302, 31830713475, 31925837052, 32020241066, 32113925549, 32206890534, 32299136056, 32390662151,
  32481468854, 32571556202, 32660924233, 32749572985, 32837502496, 32924712806, 33011203953, 33096975978, 33182028920, 33266362819,
  33349977717, 33432873651, 33515050661, 33596508787, 33677248068, 33757268542, 33836570247, 33915153220, 33993017498, 34070163115,
  34146590106, 34222298504, 34297288340, 34371559644, 34445112444, 34517946767, 34590062638, 34661460079, 34732139110, 34802099749,
  34871342010, 34939865906, 35007671447, 35074758638, 35141127482, 35206777977, 35271710119, 35335923899, 35399419304, 35462196315,
  35524254910, 35585595062, 35646216737, 35706119897, 35765304496, 35823770484, 35881517803, 35938546388, 35994856167, 36050447059,
  36105318977, 36159471823, 36212905492, 36265619867, 36317614822, 36368890220, 36419445912, 36469281736, 36518397518, 36566793069,
  36614468186, 36661422648, 36707656216, 36753168670, 36797959809, 36842029448, 36885377418, 36928003567, 36969907758, 37011089875,
  37051549813, 37091287481, 37130302803, 37168595717, 37206166174, 37243014139, 37279139590, 37314542517, 37349222921, 37383180817,
  37416416230, 37448929195, 37480719759, 37511787979, 37542133922, 37571757663, 37600659287, 37628838888, 37656296569, 37683032439,
  37709046615, 37734339222, 37758910392, 37782760263, 37805888980, 37828296694, 37849983560, 37870949739, 37891195397, 37910720704,
  37929525835, 37947610967, 37964976282, 37981621969, 37997548231, 38012755270, 38027243292, 38041012502, 38054063106, 38066395310,
  38078009320, 38088905342, 38099083585, 38108544257, 38117287564, 38125313709, 38132622893, 38139215314, 38145091167, 38150250642,
  38154693928, 38158421207, 38161432657, 38163728452, 38165308760, 38166173743, 38166323557, 38165758352, 38164478274, 38162483463,
  38159774049, 38156350155, 38152211894, 38147359370, 38141792679, 38135511905, 38128517123, 38120808396, 38112385775, 38103249300,
  38093398999, 38082834886, 38071556962, 38059565215, 38046859620, 38033440133, 38019306697, 38004459237, 37988897662, 37972621864,
  37955631714, 37937927068, 37919507759, 37900373601, 37880524387, 37859959888, 37838679853, 37816684006, 37793972046, 37770543649,
  37746398462, 37721536105, 37695956171, 37669658221, 37642641788, 37614906371, 37586451436, 37557276414, 37527380699, 37496763647,
  37465424572, 37433362748, 37400577403, 37367067721, 37332832836, 37297871831, 37262183735, 37225767520, 37188622096, 37150746310,
  37112138940, 37072798689, 37032724183, 36991913962, 36950366476, 36908080073, 36865052992, 36821283352, 36776769136, 36731508174,
  36685498122, 36638736426, 36591225207, 36542966635, 36493962757, 36444215460, 36393726676, 36342498301, 36290532914, 36237831733,
  36184396585, 36130229259, 36075331507, 36019705044, 35963351547, 35906272657, 35848469976, 35789945024, 35730699328, 35670734379,
  35610051629, 35548652493, 35486538348, 35423710485, 35360170205, 35295918770, 35230957404, 35165287293, 35098909534, 35031825234,
  34964035465, 34895541255, 34826343594, 34756443433, 34685841682, 34614539212, 34542536799, 34469835233, 34396435263, 34322337596,
  34247542898, 34172051793, 34095865538, 34018985905, 33941413260, 33863148038, 33784190516, 33704540925, 33624199571, 33543166595,
  33461442092, 33379026843, 33295920842, 33212124039, 33127636333, 33042457576, 32956587570, 32870026067, 32782772901, 32694827721,
  32606190123, 32516859651, 32426835934, 32336118405, 32244706442, 32152599511, 32059796873, 31966298175, 31872102706, 31777209542,
  31681617697, 31585326122, 31488333703, 31390639420, 31292242021, 31193140189, 31093332532, 30992817586, 30891593987, 30789660117,
  30687014282, 30583654705, 30479579791, 30374787734, 30269276237, 30163043334, 30056086870, 29948404421, 29839993780, 29730852295,
  29620977608, 29510366804, 29399017156, 29286925736, 29174089476, 29060505213, 28946169620, 28831079199, 28715230333, 28598619253,
  28481242029, 28363094580, 28244172606, 28124471811, 28003987505, 27882714790, 27760648547, 27637783422, 27514113809, 27389633837,
  27264337347, 27138217878, 27011268638, 26883482568, 26754852113, 26625369299, 26495025698, 26363812381, 26231719867, 26098738068,
  25964856215, 25830062811, 25694345438, 25557690690, 25420084016, 25281509519, 25141949714, 25001385158, 24859794008, 24717151354,
  24573427498, 24429227994, 24284560763, 24139412428, 23993764003, 23847623431, 23700987830, 23553947896, 23406329328, 23258212412,
  23109594137, 22960471449, 22810841254, 22660700413, 22510045745, 22358874023, 22207176073, 22054954481, 21902205880, 21748926852,
  21595113930, 21440763595, 21285866085, 21130423972, 20974433574, 20817891166, 20660792940, 20503128574, 20344900627, 20186105135,
  20026738042, 19866795240, 19706272554, 19545165741, 19383470484, 19221175469, 19058283169, 18894789047, 18730688482, 18565976776,
  18400649147, 18234788501, 18068463216, 17901491953, 17733884325, 17565620053, 17396693637, 17227114864, 17056862646, 16885931189,
  16714409611, 16542196718, 16369286330, 16195672171, 16021347804, 15846306673, 15670542099, 15494064382, 15316849359, 15138889908,
  14960178713, 14780726328, 14600507074, 14419513161, 14237755296, 14055206542, 13871916092, 13687837087, 13502941272, 13317219641,
  13130662916, 12943261601, 12755026806, 12565927619, 12375953760, 12185094686, 11993339520, 11800699572, 11607140827, 11412651430,
  11217219192, 11020865855, 10823562269, 10625243051, 10425948749, 10225652891, 10024318361, 9821971020, 9618550707, 9414092846,
  9208523041, 9001862494, 8794082413, 8585161974, 8375085270, 8163828026, 7951364765, 7737676589, 7522739864, 7306530091,
  7089023544, 6870187914, 6650019163, 6428461961, 6205484480, 5981053160, 5755132268, 5527683609, 5298667404, 5068040097,
  4835756263, 4601766562, 4366029550, 4128473362, 3889036199, 3647651034, 3404244344, 3158735440, 2911035896, 2661047152,
  2408663646, 2153754284, 1896178102, 1635772996, 1372349382, 1105684738, 835507404, 561485601, 283198864, 0]

private def c169_out : List Nat :=
[0, 212449925, 424264015, 635441991, 845983572, 1055888479, 1265156432, 1473787153, 1681780363, 1889135784,
  2095853138, 2301932146, 2507372531, 2712174014, 2916336318, 3119859164, 3322742274, 3524985370, 3726588174, 3927550407,
  4127871792, 4327552050, 4526590904, 4724988077, 4922743291, 5119856270, 5316326737, 5512154417, 5707339035, 5901880316,
  6095777987, 6289031774, 6481641404, 6673606606, 6864927109, 7055602643, 7245632939, 7435017728, 7623756743, 7811849717,
  7999296385, 8186096483, 8372249747, 8557755916, 8742614728, 8926825923, 9110389242, 9293304428, 9475571225, 9657189377,
  9838158630, 10018478732, 10198149431, 10377170477, 10555541622, 10733262617, 10910333217, 11086753177, 11262522253, 11437640203,
  11612106786, 11785921764, 11959084898, 12131595952, 12303454690, 12474660879, 12645214286, 12815114681, 12984361834, 13152955516,
  13320895501, 13488181563, 13654813478, 13820791023, 13986113976, 14150782117, 14314795227, 14478153088, 14640855483, 14802902197,
  14964293016, 15125027727, 15285106117, 15444527976, 15603293094, 15761401262, 15918852272, 16075645918, 16231781994, 16387260295,
  16542080617, 16696242756, 16849746510, 17002591678, 17154778058, 17306305450, 17457173655, 17607382473, 17756931705, 17905821153,
  18054050619, 18201619906, 18348528817, 18494777154, 18640364721, 18785291320, 18929556755, 19073160829, 19216103345, 19358384106,
  19500002915, 19640959573, 19781253882, 19920885644, 20059854659, 20198160727, 20335803646, 20472783215, 20609099231, 20744751490,
  20879739786, 21014063913, 21147723662, 21280718824, 21413049187, 21544714537, 21675714659, 21806049335, 21935718345, 22064721466,
  22193058473, 22320729137, 22447733227, 22574070507, 22699740740, 22824743683, 22949079090, 23072746710, 23195746287, 23318077561,
  23439740266, 23560734131, 23681058877, 23800714220, 23919699868, 24038015520, 24155660889, 24272635704, 24388939710, 24504572663,
  24619534333, 24733824502, 24847442963, 24960389522, 25072663995, 25184266211, 25295196009, 25405453240, 25515037766, 25623949458,
  25732188198, 25839753879, 25946646403, 26052865682, 26158411639, 26263284204, 26367483318, 26471008930, 26573860998, 26676039490,
  26777544383, 26878375662, 26978533320, 27078017358, 27176827785, 27274964617, 27372427878, 27469217600, 27565333820, 27660776583,
  27755545941, 27849641953, 27943064683, 28035814202, 28127890587, 28219293921, 28310024293, 28400081799, 28489466538, 28578178614,
  28666218138, 28753585228, 28840280004, 28926302590, 29011653115, 29096331712, 29180338520, 29263673679, 29346337335, 29428329637,
  29509650738, 29590300793, 29670279961, 29749588404, 29828226287, 29906193777, 29983491044, 30060118260, 30136075600, 30211363240,
  30285981359, 30359930137, 30433209755, 30505820395, 30577762242, 30649035481, 30719640299, 30789576882, 30858845417, 30927446092,
  30995379094, 31062644612, 31129242833, 31195173945, 31260438135, 31325035592, 31388966511, 31452231084, 31514829503, 31576761958,
  31638028636, 31698629722, 31758565400, 31817835850, 31876441254, 31934381789, 31991657630, 32048268948, 32104215911, 32159498683,
  32214117423, 32268072288, 32321363429, 32373990993, 32425955123, 32477255956, 32527893624, 32577868255, 32627179971, 32675828887,
  32723815116, 32771138763, 32817799928, 32863798704, 32909135176, 32953809422, 32997821513, 33041171511, 33083859472, 33125885442,
  33167249459, 33207951552, 33247991741, 33287370036, 33326086437, 33364140936, 33401533513, 33438264138, 33474332769, 33509739353,
  33544483824, 33578566105, 33611986105, 33644743721, 33676838836, 33708271319, 33739041024, 33769147791, 33798591443, 33827371789,
  33855488620, 33882941709, 33909730812, 33935855668, 33961315994, 33986111489, 34010241831, 34033706678, 34056505663, 34078638398,
  34100104470, 34120903441, 34141034845, 34160498190, 34179292955, 34197418588, 34214874506, 34231660093, 34247774697, 34263217629,
  34277988161, 34292085524, 34305508904, 34318257440, 34330330221, 34341726282, 34352444599, 34362484085, 34371843584, 34380521862,
  34388517602, 34395829390, 34402455704, 34408394887, 34413648700, 34418219248, 34422108784, 34425318990, 34427851526, 34429708007,
  34430890052, 34431399261, 34431237212, 34430405462, 34428905523, 34426738912, 34423907126, 34420411639, 34416253907, 34411435338,
  34405957292, 34399821163, 34393028379, 34385580237, 34377477986, 34368722965, 34359316466, 34349259787, 34338554347, 34327201345,
  34315201930, 34302557260, 34289268529, 34275336853, 34260763325, 34245549019, 34229694988, 34213202262, 34196071881, 34178304864,
  34159902179, 34140864770, 34121193593, 34100889582, 34079953711, 34058386871, 34036189833, 34013363413, 33989908404, 33965826130,
  33941116878, 33915781406, 33889820451, 33863234727, 33836024926, 33808191717, 33779735746, 33750657637, 33720957954, 33690637275,
  33659696154, 33628135121, 33595954683, 33563155323, 33529737463, 33495701538, 33461047958, 33425777109, 33389889352, 33353384986,
  33316264321, 33278527644, 33240175215, 33201207268, 33161624012, 33121425628, 33080612272, 33039184030, 32997141005, 32954483270,
  32911210872, 32867323828, 32822822128, 32777706253, 32731977084, 32685634425, 32638678138, 32591107965, 32542923618, 32494124867,
  32444711360, 32394682713, 32344039070, 32292779977, 32240904944, 32188413449, 32135304934, 32081578805, 32027234432, 31972271251,
  31916688557, 31860485607, 31803661619, 31746215879, 31688147524, 31629455651, 31570139425, 31510197856, 31449630253, 31388435649,
  31326612917, 31264160884, 31201078327, 31137363976, 31073016632, 31008034922, 30942417420, 30876162645, 30809269060, 30741735206,
  30673559430, 30604740018, 30535275194, 30465163322, 30394402603, 30322990861, 30250926173, 30178206471, 30104829478, 30030793085,
  29956094839, 29880732510, 29804703442, 29728005120, 29650634873, 29572589922, 29493867410, 29414464354, 29334377637, 29253604049,
  29172140258, 29089982807, 29007128120, 28923572448, 28839312042, 28754342847, 28668660643, 28582261037, 28495139448, 28407291098,
  28318711000, 28229393939, 28139334461, 28048526851, 27956965183, 27864643140, 27771554075, 27677690983, 27583046464, 27487612684,
  27391381329, 27294343549, 27196489921, 27097810298, 26998293756, 26897928472, 26796701564, 26694598902, 26591604820, 26487701759,
  26382869734, 26277084667, 26170910059, 26064405749, 25957598983, 25850395340, 25742793017, 25634785925, 25526376489, 25417562850,
  25308343128, 25198715422, 25088673425, 24978219588, 24867351950, 24756068530, 24644367326, 24532241792, 24419685299, 24306704889,
  24193307689, 24079473088, 23965194227, 23850487653, 23735346475, 23619773232, 23503789613, 23387359843, 23270476778, 23153142910,
  23035365666, 22917132841, 22798442005, 22679290690, 22559676418, 22439596669, 22319053998, 22198045855, 22076564487, 21954607238,
  21832176696, 21709270173, 21585895588, 21462039560, 21337683101, 21212834151, 21087489825, 20961740817, 20835412823, 20708586126,
  20581257711, 20453424523, 20325083463, 20196231390, 20066865119, 19936981421, 19806571118, 19675636793, 19544175075, 19412182543,
  19279655727, 19146591103, 19012978906, 18878821704, 18744115812, 18608857501, 18473042958, 18336661858, 18199716756, 18062203683,
  17924118580, 17785457334, 17646215765, 17506389625, 17365974594, 17224959353, 17083346370, 16941131102, 16798308925, 16654875134,
  16510824942, 16366241251, 16221192432, 16075497142, 15929164987, 15782175682, 15634523722, 15486218887, 15337240083, 15187581509,
  15037332277, 14886391186, 14734752049, 14582408583, 14429354343, 14275582766, 14121087167, 13965877835, 13809930600, 13653238332,
  13495793706, 13337607267, 13178653327, 13018924086, 12858430243, 12697144850, 12535117089, 12372300091, 12208665589, 12044204567,
  11878907735, 11712765584, 11545789212, 11377947695, 11209230738, 11039627786, 10869127945, 10697742511, 10525437454, 10352200902,
  10178020649, 10002918420, 9826865047, 9649795127, 9471749190, 9292700741, 9112612644, 8931510736, 8749334833, 8566120334,
  8381792817, 8196373456, 8009833430, 7822151886, 7633312882, 7443292110, 7252064056, 7059609786, 6865905624, 6670927027,
  6474650224, 6277042856, 6078100832, 5877768766, 5676014767, 5472805211, 5268104292, 5061873738, 4854073684, 4644660482,
  4433588603, 4220808597, 4006278891, 3789927481, 3571692411, 3351506473, 3129295941, 2904979889, 2678469616, 2449666236,
  2218463797, 1984730727, 1748325465, 1509085140, 1266819143, 1021303522, 772264467, 519366618, 262182347, 0]

private def c170_out : List Nat :=
[0, 198084313, 395562201, 592433591, 788698411, 984356590, 1179408059, 1373852748, 1567690589, 1760921515,
  1953545459, 2145562356, 2336972141, 2527774751, 2717970124, 2907558198, 3096538913, 3284912209, 3472678028, 3659836313,
  3846387008, 4032330057, 4217665407, 4402393005, 4586512799, 4770024738, 4952928773, 5135224856, 5316912940, 5497992978,
  5678464925, 5858328738, 6037584374, 6216231791, 6394270949, 6571701809, 6748524332, 6924738482, 7100344223, 7275341519,
  7449730338, 7623510646, 7796682412, 7969245606, 8141200198, 8312546160, 8483283465, 8653412087, 8822932000, 8991843181,
  9160145606, 9327839253, 9494924101, 9661400130, 9827267321, 9992525655, 10157175115, 10321215685, 10484647349, 10647470092,
  10809683901, 10971288763, 11132284665, 11292671597, 11452449547, 11611618506, 11770178465, 11928129415, 12085471348, 12242204257,
  12398328136, 12553842978, 12708748777, 12863045529, 13016733228, 13169811871, 13322281453, 13474141970, 13625393419, 13776035797,
  13926069101, 14075493328, 14224308475, 14372514539, 14520111518, 14667099409, 14813478209, 14959247915, 15104408524, 15248960032,
  15392902436, 15536235732, 15678959915, 15821074980, 15962580922, 16103477734, 16243765410, 16383443942, 16522513322, 16660973541,
  16798824589, 16936066454, 17072699125, 17208722588, 17344136828, 17478941830, 17613137576, 17746724047, 17879701223, 18012069082,
  18143827601, 18274976753, 18405516511, 18535446845, 18664767724, 18793479113, 18921580976, 19049073273, 19175955963, 19302229002,
  19427892342, 19552945933, 19677389721, 19801223650, 19924447659, 20047061684, 20169065657, 20290459506, 20411243156, 20531416525,
  20650979529, 20769932077, 20888274074, 21006005420, 21123126009, 21239635728, 21355534459, 21470822076, 21585498448, 21699563434,
  21813016887, 21925858650, 22038088557, 22149706452, 22260712188, 22371105630, 22480886656, 22590055151, 22698611010, 22806554136,
  22913884441, 23020601845, 23126706275, 23232197668, 23337075967, 23441341123, 23544993095, 23648031848, 23750457356, 23852269599,
  23953468563, 24054054241, 24154026634, 24253385748, 24352131594, 24450264191, 24547783563, 24644689740, 24740982759, 24836662663,
  24931729498, 25026183317, 25120024177, 25213252140, 25305867274, 25397869650, 25489259344, 25580036435, 25670201008, 25759753151,
  25848692957, 25937020521, 26024735942, 26111839323, 26198330772, 26284210398, 26369478314, 26454134635, 26538179479, 26621612970,
  26704435231, 26786646388, 26868246570, 26949235907, 27029614531, 27109382577, 27188540181, 27267087481, 27345024615, 27422351724,
  27499068950, 27575176435, 27650674322, 27725562756, 27799841882, 27873511845, 27946572791, 28019024866, 28090868216, 28162102987,
  28232729325, 28302747375, 28372157281, 28440959189, 28509153241, 28576739581, 28643718350, 28710089688, 28775853734, 28841010626,
  28905560500, 28969503490, 29032839728, 29095569347, 29157692484, 29219209273, 29280119844, 29340424325, 29400122840, 29459215511,
  29517702455, 29575583785, 29632859613, 29689530048, 29745595194, 29801055150, 29855910011, 29910159865, 29963804797, 30016844887,
  30069280208, 30121110828, 30172336810, 30222958210, 30272975079, 30322387461, 30371195394, 30419398909, 30466998032, 30513992782,
  30560383170, 30606169200, 30651350868, 30695928162, 30739901061, 30783269536, 30826033548, 30868193050, 30909747985, 30950698287,
  30991043880, 31030784677, 31069920581, 31108451484, 31146377269, 31183697805, 31220412949, 31256522548, 31292026434, 31326924428,
  31361216336, 31394901952, 31427981054, 31460453407, 31492318760, 31523576847, 31554227386, 31584270078, 31613704608, 31642530642,
  31670747828, 31698355795, 31725354153, 31751742491, 31777520378, 31802687362, 31827242967, 31851186694, 31874518019, 31897236393,
  31919341240, 31940831956, 31961707908, 31981968432, 32001612834, 32020640386, 32039050324, 32056841847, 32074014115, 32090566247,
  32106497317, 32121806351, 32136492328, 32150554170, 32163990742, 32176800846, 32188983214, 32200536504, 32211459288, 32221750044,
  32231407141, 32240428816, 32248816525, 32256571706, 32263696141, 32270191761, 32276059930, 32281301994, 32285919254, 32289913020,
  32293284581, 32296035209, 32298166156, 32299678630, 32300573847, 32300853004, 32300517279, 32299567831, 32298005774, 32295832177,
  32293048143, 32289654812, 32285653195, 32281044256, 32275829052, 32270008593, 32263583898, 32256556107, 32248926143, 32240694882,
  32231863209, 32222432048, 32212402245, 32201774628, 32190550005, 32178729164, 32166312874, 32153301915, 32139697046, 32125498978,
  32110708401, 32095326016, 32079352504, 32062788589, 32045634912, 32027891999, 32009560419, 31990640720, 31971133982, 31951040252,
  31930360049, 31909093872, 31887242198, 31864805484, 31841784166, 31818178658, 31793989352, 31769216585, 31743860706, 31717922044,
  31691400904, 31664297569, 31636612301, 31608345301, 31579496786, 31550066949, 31520055960, 31489463965, 31458291049, 31426537312,
  31394202830, 31361287653, 31327791809, 31293715300, 31259058102, 31223820168, 31188001382, 31151601646, 31114620834, 31077058794,
  31038915347, 31000190287, 30960883898, 30920996863, 30880528794, 30839479364, 30797848126, 30755634605, 30712838386, 30669458932,
  30625495675, 30580948574, 30535816995, 30490100269, 30443797695, 30396908538, 30349432029, 30301367364, 30252713805, 30203470475,
  30153636461, 30103210811, 30052192642, 30000580925, 29948374591, 29895572640, 29842173919, 29788177572, 29733582472, 29678387332,
  29622590820, 29566191557, 29509188115, 29451579142, 29393363111, 29334538442, 29275103505, 29215056613, 29154396157, 29093120336,
  29031227291, 28968715101, 28905581985, 28841826000, 28777444831, 28712436414, 28646798541, 28580528800, 28513624944, 28446084385,
  28377904760, 28309083280, 28239617298, 28169504014, 28098740520, 28027323832, 27955250842, 27882518308, 27809122896, 27735061154,
  27660329505, 27584924253, 27508841533, 27432077479, 27354627923, 27276488533, 27197654804, 27118122048, 27037885379, 26956939705,
  26875279708, 26792899833, 26709794267, 26625956986, 26541381578, 26456061305, 26369989073, 26283157396, 26195558355, 26107183558,
  26018024078, 25928070420, 25837312369, 25745738938, 25653338246, 25560097362, 25466002112, 25371036796, 25275183834, 25178423232,
  25080730930, 24982650827, 24884181183, 24785381837, 24686280034, 24586781354, 24486883994, 24386581865, 24285877393, 24184768718,
  24083253959, 23981331216, 23878994182, 23776245308, 23673082634, 23569504177, 23465507936, 23361087366, 23256235836, 23150960390,
  23045268154, 22939138516, 22832564618, 22725563008, 22618126793, 22510258513, 22401979858, 22293255052, 22184076951, 22074448046,
  21964375766, 21853847905, 21742862033, 21631415681, 21519506372, 21407131587, 21294293879, 21180990700, 21067214296, 20952962011,
  20838236433, 20723034873, 20607365252, 20491214187, 20374562691, 20257418704, 20139779342, 20021735297, 19903112266, 19783990532,
  19664367081, 19544238856, 19423602760, 19302455651, 19180794344, 19058615609, 18935910269, 18812680907, 18688924152, 18564636583,
  18439814730, 18314455069, 18188547835, 18062095596, 17935094667, 17807541319, 17679431740, 17550755603, 17421515464, 17291707354,
  17161327214, 17030370931, 16898834325, 16766713149, 16634003082, 16500692804, 16366784784, 16232274479, 16097157265, 15961428437,
  15825083209, 15688204481, 15550860626, 15412870299, 15274243107, 15134958766, 14995011769, 14854411897, 14713138056, 14571184446,
  14428640177, 14285404050, 14141469877, 13996831375, 13851482099, 13705415486, 13558624850, 13411120482, 13262878210, 13113890905,
  12964151242, 12813669767, 12662420790, 12510396512, 12357607632, 12204027202, 12049704404, 11894592369, 11738662830, 11581906771,
  11424314902, 11265877715, 11106606307, 10946469753, 10785457759, 10623559771, 10460764893, 10297084422, 10132484328, 9966952739,
  9800477450, 9633080185, 9464731775, 9295366819, 9125025845, 8953682359, 8781299226, 8607902281, 8433431341, 8257921805,
  8081299251, 7903584853, 7724749790, 7544773209, 7363639168, 7181323359, 6997800269, 6813050962, 6627051763, 6439778129,
  6251206290, 6061303885, 5870066825, 5677439722, 5483390686, 5287886093, 5090890137, 4892364546, 4692269455, 4490561216,
  4287194301, 4082119258, 3875294515, 3666648069, 3456117962, 3243636987, 3029131418, 2812520329, 2593715019, 2372616602,
  2149119126, 1923091019, 1694390720, 1462855358, 1228294325, 990483667, 749149576, 503956691, 254477384, 0]

private def c171_out : List Nat :=
[0, 194944529, 389291575, 583041109, 776193102, 968747525, 1160704351, 1352063551, 1542825099, 1732988970,
  1922555137, 2111523577, 2299894265, 2487667178, 2674842294, 2861419592, 3047399050, 3232780648, 3417564368, 3601750191,
  3785338099, 3968328075, 4150720103, 4332514169, 4513710257, 4694308355, 4874308449, 5053710528, 5232514581, 5410720598,
  5588328569, 5765338485, 5941750339, 6117564125, 6292779836, 6467397467, 6641417013, 6814838471, 6987661838, 7159887112,
  7331514291, 7502543376, 7672974366, 7842807263, 8012042068, 8180678784, 8348717414, 8516157962, 8683000432, 8849244830,
  9014891162, 9179939434, 9344389653, 9508241828, 9671495967, 9834152079, 9996210174, 10157670262, 10318532353, 10478796460,
  10638462594, 10797530767, 10956000992, 11113873282, 11271147650, 11427824111, 11583902678, 11739383366, 11894266190, 12048551164,
  12202238304, 12355327625, 12507819142, 12659712870, 12811008825, 12961707022, 13111807477, 13261310205, 13410215221, 13558522540,
  13706232177, 13853344147, 13999858463, 14145775140, 14291094191, 14435815628, 14579939465, 14723465713, 14866394384, 15008725488,
  15150459035, 15291595034, 15432133493, 15572074420, 15711417821, 15850163702, 15988312066, 16125862917, 16262816257, 16399172085,
  16534930401, 16670091203, 16804654487, 16938620247, 17071988476, 17204759164, 17336932301, 17468507874, 17599485867, 17729866264,
  17859649045, 17988834188, 18117421669, 18245411461, 18372803534, 18499597855, 18625794390, 18751393099, 18876393941, 19000796871,
  19124601840, 19247808796, 19370417682, 19492428439, 19613841002, 19734655302, 19854871266, 19974488816, 20093507868, 20211928335,
  20329750122, 20446973130, 20563597253, 20679622378, 20795048386, 20909875152, 21024102541, 21137730411, 21250758611, 21363186981,
  21475015370, 21586243636, 21696871646, 21806899277, 21916326419, 22025152969, 22133378833, 22241003924, 22348028163, 22454451479,
  22560273808, 22665495094, 22770115288, 22874134348, 22977552238, 23080368929, 23182584400, 23284198635, 23385211624, 23485623364,
  23585433857, 23684643112, 23783251143, 23881257969, 23978663615, 24075468111, 24171671494, 24267273806, 24362275092, 24456675403,
  24550474795, 24643673327, 24736271064, 24828268073, 24919664426, 25010460199, 25100655472, 25190250327, 25279244852, 25367639136,
  25455433272, 25542627356, 25629221489, 25715215773, 25800610312, 25885405214, 25969600588, 26053196550, 26136193213, 26218590694,
  26300389112, 26381588586, 26462189239, 26542191194, 26621594576, 26700399511, 26778606127, 26856214552, 26933224915, 27009637346,
  27085451976, 27160668936, 27235288357, 27309310371, 27382735110, 27455562706, 27527793290, 27599426994, 27670463948, 27740904283,
  27810748128, 27879995612, 27948646862, 28016702005, 28084161167, 28151024472, 28217292042, 28282963997, 28348040457, 28412521538,
  28476407355, 28539698024, 28602393664, 28664494390, 28726000315, 28786911549, 28847228197, 28906950362, 28966078142, 29024611632,
  29082550926, 29139896113, 29196647277, 29252804498, 29308367851, 29363337406, 29417713227, 29471495374, 29524683900, 29577278854,
  29629280279, 29680688211, 29731502680, 29781723710, 29831351318, 29880385516, 29928826308, 29976673693, 30023927662, 30070588198,
  30116655277, 30162128865, 30207008920, 30251295393, 30294988225, 30338087347, 30380592682, 30422504142, 30463821631, 30504545041,
  30544674254, 30584209141, 30623149564, 30661495372, 30699246401, 30736402477, 30772963412, 30808929005, 30844299042, 30879073297,
  30913251527, 30946833476, 30979818874, 31012207434, 31043998853, 31075192813, 31105788978, 31135786995, 31165186492, 31193987078,
  31222188344, 31249789859, 31276791174, 31303191816, 31328991291, 31354189081, 31378784644, 31402777412, 31426166791, 31448952159,
  31471132866, 31492708231, 31513677542, 31534040053, 31553794985, 31572941521, 31591478804, 31609405938, 31626721982, 31643425948,
  31659516800, 31674993447, 31689854740, 31704099470, 31717726357, 31730734047, 31743121103, 31754885994, 31766027080, 31776542592,
  31786433931, 31795702478, 31804349598, 31812376997, 31819786531, 31826579491, 31832757152, 31838320745, 31843271508, 31847610661,
  31851339406, 31854458927, 31856970364, 31858874865, 31860173558, 31860867556, 31860957951, 31860445791, 31859332080, 31857617857,
  31855304197, 31852392046, 31848882307, 31844775973, 31840073992, 31834777320, 31828887035, 31822403999, 31815329028, 31807662947,
  31799406621, 31790560836, 31781126362, 31771103948, 31760494325, 31749298205, 31737516310, 31725149344, 31712197962, 31698662797,
  31684544496, 31669843686, 31654561036, 31638697133, 31622252450, 31605227503, 31587622788, 31569439330, 31550677126, 31531336645,
  31511418335, 31490922623, 31469849916, 31448200599, 31425975037, 31403173575, 31379796500, 31355844115, 31331316699, 31306214511,
  31280537788, 31254286745, 31227461538, 31200062337, 31172089291, 31143542525, 31114422141, 31084728181, 31054460700, 31023619731,
  30992205282, 30960217338, 30927655859, 30894520780, 30860812012, 30826529400, 30791672804, 30756242059, 30720236973, 30683657328,
  30646502879, 30608773868, 30570470935, 30531593656, 30492141665, 30452114480, 30411511589, 30370332541, 30328576764, 30286243656,
  30243333138, 30199844542, 30155777166, 30111130275, 30065903102, 30020094846, 29973704670, 29926731804, 29879175340, 29831034334,
  29782307805, 29732994838, 29683094375, 29632605318, 29581526637, 29529857151, 29477595974, 29424741951, 29371293768, 29317250066,
  29262609440, 29207370438, 29151531680, 29095091614, 29038048637, 28980401094, 28922147275, 28863285547, 28803814086, 28743731012,
  28683034382, 28621722392, 28559793079, 28497244108, 28434073396, 28370278715, 28305857635, 28240807890, 28175126875, 28108812209,
  28041861089, 27974270851, 27906038679, 27837161652, 27767636772, 27697460917, 27626630833, 27555143176, 27482994482, 27410181163,
  27336699515, 27262545664, 27187715737, 27112205558, 27036010791, 26959126926, 26881549272, 26803272941, 26724292840, 26644603652,
  26564199823, 26483075543, 26401224794, 26318641170, 26235317942, 26151248026, 26066423950, 25980837810, 25894481232, 25807345310,
  25719420573, 25630696835, 25541163141, 25450807649, 25359617471, 25267578484, 25174675047, 25080889649, 24986202381, 24890589289,
  24794590127, 24698203164, 24601426660, 24504320454, 24406911792, 24309106253, 24210902034, 24112293046, 24013281714, 23913866179,
  23814044561, 23713814959, 23613171066, 23512115333, 23410645799, 23308760483, 23206457383, 23103729953, 23000571564, 22896989259,
  22792990163, 22688553666, 22583672909, 22478364440, 22372621366, 22266446227, 22159860713, 22052829048, 21945344087, 21837408323,
  21729029183, 21620194463, 21510901732, 21401148521, 21290932353, 21180250708, 21069106141, 20957496103, 20845412840, 20732853696,
  20619821259, 20506312840, 20392336359, 20277878435, 20162920080, 20047469234, 19931523013, 19815172109, 19698242219, 19580813626,
  19462883316, 19344448232, 19225505277, 19106051309, 18986083143, 18865597549, 18744585350, 18623049129, 18500985515, 18378391087,
  18255262375, 18131595855, 18007381762, 17882622664, 17757314876, 17631454669, 17505038231, 17378055235, 17250508237, 17122393268,
  16993706269, 16864443127, 16734599662, 16604171626, 16473154699, 16341537562, 16209322683, 16076505519, 15943081446, 15809045759,
  15674393672, 15539208085, 15403557370, 15267260184, 15130326133, 14992734933, 14854481077, 14715574346, 14575993646, 14435733177,
  14294882049, 14153339062, 14011098030, 13868152668, 13724496532, 13580123059, 13435025564, 13289214336, 13142665205, 12995371041,
  12847324519, 12698536185, 12548980349, 12398649212, 12247553473, 12095666184, 11943036527, 11789617633, 11635381235, 11480318317,
  11324419589, 11167675542, 11010097274, 10851653861, 10692335008, 10532130160, 10371028423, 10209041093, 10046134140, 9882295692,
  9717513544, 9551809420, 9385154151, 9217482336, 9048834503, 8879184158, 8708494166, 8536790362, 8364012563, 8190196168,
  8015266755, 7839245498, 7662103576, 7483820136, 7304379236, 7123756568, 6941926618, 6758870452, 6574564394, 6388983901,
  6202105202, 6013895938, 5824352019, 5633418057, 5441062162, 5247250710, 5051947895, 4855115445, 4656713495, 4456698397,
  4255024623, 4051642721, 3846511119, 3639557814, 3430720848, 3219933014, 3007120586, 2792202638, 2575090469, 2355685193,
  2133880858, 1909545892, 1682538734, 1452696513, 1219828621, 983711104, 744070153, 500570409, 252784243, 0]

private def c172_m0 : List Nat :=
[0, 193071823, 385551554, 577439184, 768734704, 959438107, 1149549387, 1339068536, 1527995549, 1716330420,
  1904073145, 2091223720, 2277782141, 2463748405, 2649122511, 2833904456, 3018094240, 3201691863, 3384697325, 3567110628,
  3748931773, 3930160763, 4110797602, 4290842293, 4470294841, 4649155251, 4827423529, 5005099682, 5182183718, 5358675644,
  5534575469, 5709883203, 5884598856, 6058722438, 6232253961, 6405193437, 6577540879, 6749296300, 6920459715, 7091031137,
  7261010582, 7430398066, 7599193605, 7767397217, 7935008918, 8102028727, 8268456662, 8434292743, 8599536989, 8764189420,
  8928250056, 9091718919, 9254596031, 9416881413, 9578575088, 9739677078, 9900187407, 10060106098, 10219433175, 10378168662,
  10536312584, 10693864965, 10850825830, 11007195204, 11162973112, 11318159579, 11472754631, 11626758293, 11780170590, 11932991548,
  12085221192, 12236859547, 12387906638, 12538362490, 12688227127, 12837500574, 12986182855, 13134273994, 13281774014, 13428682938,
  13575000788, 13720727587, 13865863355, 14010408113, 14154361881, 14297724679, 14440496524, 14582677435, 14724267427, 14865266517,
  15005674719, 15145492047, 15284718514, 15423354130, 15561398906, 15698852849, 15835715968, 15971988267, 16107669751, 16242760422,
  16377260281, 16511169326, 16644487555, 16777214963, 16909351542, 17040897283, 17171852174, 17302216202, 17431989350, 17561171599,
  17689762928, 17817763312, 17945172724, 18071991133, 18198218506, 18323854806, 18448899993, 18573354022, 18697216846, 18820488414,
  18943168670, 19065257554, 19186755002, 19307660945, 19427975309, 19547698016, 19666828981, 19785368115, 19903315322, 20020670501,
  20137433543, 20253604334, 20369182751, 20484168665, 20598561938, 20712362423, 20825569965, 20938184416, 21050205638, 21161633501,
  21272467883, 21382708673, 21492355772, 21601409087, 21709868533, 21817734034, 21925005519, 22031682926, 22137766199, 22243255290,
  22348150157, 22452450765, 22556157085, 22659269094, 22761786777, 22863710123, 22965039127, 23065773791, 23165914122, 23265460132,
  23364411839, 23462769266, 23560532440, 23657701395, 23754276169, 23850256806, 23945643354, 24040435864, 24134634393, 24228239002,
  24321249755, 24413666720, 24505489969, 24596719578, 24687355625, 24777398192, 24866847365, 24955703232, 25043965885, 25131635418,
  25218711928, 25305195516, 25391086283, 25476384334, 25561089775, 25645202717, 25728723272, 25811651551, 25893987669, 25975731742,
  26056883887, 26137444223, 26217412870, 26296789949, 26375575582, 26453769892, 26531373002, 26608385036, 26684806119, 26760636376,
  26835875932, 26910524912, 26984583441, 27058051644, 27130929646, 27203217570, 27274915540, 27346023678, 27416542107, 27486470947,
  27555810318, 27624560339, 27692721127, 27760292797, 27827275464, 27893669239, 27959474233, 28024690553, 28089318306, 28153357599,
  28216808540, 28279671237, 28341945792, 28403632306, 28464730874, 28525241590, 28585164543, 28644499817, 28703247496, 28761407659,
  28818980381, 28875965731, 28932363774, 28988174570, 29043398173, 29098034632, 29152083991, 29205546288, 29258421555, 29310709818,
  29362411097, 29413525405, 29464052749, 29513993129, 29563346540, 29612112971, 29660292401, 29707884803, 29754890142, 29801308373,
  29847139445, 29892383297, 29937039860, 29981109055, 30024590793, 30067484977, 30109791500, 30151510243, 30192641078, 30233183867,
  30273138460, 30312504696, 30351282402, 30389471392, 30427071469, 30464082422, 30500504027, 30536336048, 30571578232, 30606230314,
  30640292014, 30673763035, 30706643066, 30738931779, 30770628828, 30801733852, 30832246469, 30862166281, 30891492869, 30920225794,
  30948364599, 30975908803, 31002857903, 31029211374, 31054968667, 31080129206, 31104692390, 31128657590, 31152024149, 31174791380,
  31196958565, 31218524953, 31239489758, 31259852158, 31279611293, 31298766261, 31317316118, 31335259872, 31352596484, 31369324860,
  31385443851, 31400952245, 31415848762, 31430132048, 31443800667, 31456853089, 31469287679, 31481102671, 31492299433, 31502879315,
  31512843649, 31522193749, 31530931269, 31539058012, 31546575222, 31553484124, 31559785902, 31565481747, 31570572831, 31575060310,
  31578945320, 31582228956, 31584912320, 31586996496, 31588482550, 31589371531, 31589664443, 31589362246, 31588465935, 31586976541,
  31584894970, 31582222081, 31578958826, 31575106110, 31570664848, 31565636076, 31560020616, 31553819244, 31547032745, 31539661943,
  31531707586, 31523170405, 31514051110, 31504350395, 31494068934, 31483207411, 31471766493, 31459746797, 31447148922, 31433973477,
  31420221052, 31405892282, 31390987717, 31375507796, 31359453001, 31342823794, 31325621162, 31307845072, 31289495959, 31270574238,
  31251080303, 31231014528, 31210377266, 31189168851, 31167389595, 31145039756, 31122119604, 31098629388, 31074569337, 31049939657,
  31024740534, 30998972094, 30972634479, 30945727808, 30918252178, 30890207663, 30861594276, 30832412046, 30802660978, 30772341053,
  30741452229, 30709994439, 30677967592, 30645371574, 30612206204, 30578471316, 30544166721, 30509292202, 30473847516, 30437832395,
  30401247054, 30364092103, 30326367096, 30288071644, 30249205243, 30209767360, 30169757522, 30129175136, 30088019578, 30046290747,
  30003987953, 29961110475, 29917657559, 29873628418, 29829022232, 29783838146, 29738075370, 29691732979, 29644810011, 29597305468,
  29549218418, 29500547785, 29451292454, 29401451380, 29351023366, 29300007509, 29248402637, 29196207422, 29143420491, 29090040425,
  29036065758, 28981495096, 28926326875, 28870559479, 28814191241, 28757220439, 28699645428, 28641464374, 28582675385, 28523276508,
  28463265930, 28402641676, 28341401405, 28279543023, 28217064296, 28153962786, 28090236219, 28025881985, 27960897695, 27895280542,
  27829027856, 27762136817, 27694604500, 27626427904, 27557603904, 27488129245, 27418000580, 27347214445, 27275767253, 27203655300,
  27130874714, 27057421624, 26983291857, 26908481081, 26832984793, 26756798307, 26679916743, 26602335017, 26524047822, 26445049615,
  26365334599, 26284896769, 26203729736, 26121826788, 26039180861, 25955784504, 25871629839, 25786708517, 25701011663, 25614529839,
  25527252895, 25439169918, 25350269112, 25260537640, 25169961438, 25078524933, 24986210691, 24892998894, 24798865703, 24704348147,
  24609444522, 24514153096, 24418472129, 24322461460, 24226148334, 24129438331, 24032329648, 23934816196, 23836900401, 23738580403,
  23639854321, 23540720255, 23441171898, 23341211701, 23240837704, 23140047924, 23038840360, 22937208467, 22835145614, 22732658845,
  22629755286, 22526414325, 22422629104, 22318416171, 22213768633, 22108689030, 22003199052, 21897262923, 21790873499, 21684033271,
  21576749668, 21469010484, 21360813289, 21252155614, 21143034982, 21033448874, 20923399843, 20812885341, 20701897614, 20590434006,
  20478497105, 20366084222, 20253203278, 20139840890, 20025978071, 19911622761, 19796772076, 19681516708, 19565682354, 19449349297,
  19332514523, 19215174975, 19097327556, 18978969124, 18860096494, 18740706436, 18620789773, 18500349088, 18379381010, 18257882118,
  18135848942, 18013277958, 17890159401, 17766495839, 17642283587, 17517518916, 17392198014, 17266310554, 17139859092, 17012839659,
  16885248196, 16757080590, 16628332661, 16499000162, 16369078771, 16238557170, 16107437827, 15975716199, 15843387662, 15710447511,
  15576890960, 15442800909, 15308245731, 15173044081, 15037205566, 14900709902, 14763551582, 14625740387, 14487255223, 14348090290,
  14208334698, 14067887248, 13926741752, 13784891926, 13642331327, 13499053390, 13355051431, 13210335739, 13064882144, 12918683516,
  12771732530, 12624039732, 12475579432, 12326343831, 12176343628, 12025551875, 11874017754, 11721694396, 11568553534, 11414586152,
  11259782960, 11104134450, 10947651719, 10790303842, 10632080525, 10472971213, 10312965012, 10152073218, 9990261801, 9827518889,
  9663832277, 9499223689, 9333663956, 9167087677, 8999535380, 8830980571, 8661386115, 8490777847, 8319095584, 8146374725,
  7972540848, 7797615127, 7621568741, 7444380837, 7266035473, 7086508341, 6905773928, 6723813298, 6540602776, 6356117819,
  6170334657, 5983220929, 5794772546, 5604934120, 5413673761, 5220957845, 5026750566, 4831013652, 4633707238, 4434787676,
  4234209438, 4031923072, 3827887006, 3622029237, 3414287807, 3204595509, 2992878617, 2779056205, 2563039572, 2344729832,
  2124021033, 1900781603, 1674869981, 1446123296, 1214350940, 979328959, 740783545, 498379337, 251688707, 0]

private def c172_out : List Nat :=
[0, 193064171, 385536271, 577416291, 768704224, 959400062, 1149503798, 1339015425, 1527934938, 1716262332,
  1903997602, 2091140745, 2277691756, 2463650634, 2649017376, 2833791981, 3017974448, 3201564777, 3384562969, 3566969025,
  3748782947, 3930004738, 4110634401, 4290671940, 4470117360, 4648970667, 4827231866, 5004900965, 5181977971, 5358462892,
  5534355737, 5709656515, 5884365237, 6058481914, 6232006557, 6404939179, 6577279792, 6749028409, 6920185045, 7090749715,
  7260722434, 7430103217, 7598892081, 7767089044, 7934694123, 8101707336, 8268128701, 8433958238, 8599195967, 8763841907,
  8927896080, 9091358506, 9254229208, 9416508207, 9578195526, 9739291187, 9899795214, 10059707631, 10219028461, 10377757729,
  10535895459, 10693441675, 10850396403, 11006759668, 11162531495, 11317711909, 11472300936, 11626298601, 11779704929, 11932519946,
  12084743677, 12236376148, 12387417383, 12537867408, 12687726247, 12836993924, 12985670464, 13133755890, 13281250226, 13428153495,
  13574465719, 13720186920, 13865317120, 14009856339, 14153804597, 14297161914, 14439928308, 14582103797, 14723688397, 14864682124,
  15005084993, 15144897017, 15284118209, 15422748580, 15560788140, 15698236898, 15835094861, 15971362034, 16107038422, 16242124027,
  16376618850, 16510522889, 16643836142, 16776558604, 16908690267, 17040231122, 17171181158, 17301540361, 17431308714, 17560486199,
  17689072794, 17817068475, 17944473214, 18071286981, 18197509742, 18323141460, 18448182096, 18572631605, 18696489940, 18819757049,
  18942432877, 19064517364, 19186010445, 19306912052, 19427222111, 19546940543, 19666067265, 19784602186, 19902545211, 20019896239,
  20136655161, 20252821863, 20368396223, 20483378110, 20597767387, 20711563908, 20824767516, 20937378065, 21049395416, 21160819439,
  21271650012, 21381887025, 21491530377, 21600579976, 21709035738, 21816897586, 21924165449, 22030839265, 22136918979, 22242404542,
  22347295912, 22451593054, 22555295939, 22658404545, 22760918856, 22862838861, 22964164556, 23064895942, 23165033026, 23264575820,
  23363524342, 23461878615, 23559638667, 23656804530, 23753376244, 23849353852, 23944737402, 24039526945, 24133722539, 24227324243,
  24320332122, 24412746245, 24504566683, 24595793511, 24686426808, 24776466657, 24865913142, 24954766353, 25043026380, 25130693318,
  25217767264, 25304248318, 25390136583, 25475432162, 25560135162, 25644245694, 25727763869, 25810689799, 25893023599, 25974765384,
  26055915272, 26136473381, 26216439831, 26295814744, 26374598241, 26452790445, 26530391480, 26607401470, 26683820539, 26759648812,
  26834886414, 26909533470, 26983590106, 27057056445, 27129932613, 27202218733, 27273914929, 27345021324, 27415538039, 27485465195,
  27554802912, 27623551308, 27691710501, 27759280606, 27826261737, 27892654006, 27958457523, 28023672396, 28088298731, 28152336635,
  28215786217, 28278647584, 28340920839, 28402606081, 28463703407, 28524212910, 28584134678, 28643468797, 28702215349, 28760374414,
  28817946067, 28874930377, 28931327409, 28987137222, 29042359871, 29096995405, 29151043867, 29204505296, 29257379723, 29309667174,
  29361367669, 29412481221, 29463007838, 29512947519, 29562300259, 29611066046, 29659244861, 29706836675, 29753841454, 29800259153,
  29846089721, 29891333096, 29935989210, 29980057983, 30023539327, 30066433144, 30108739327, 30150457758, 30191588308, 30232130839,
  30272085201, 30311451233, 30350228762, 30388417602, 30426017555, 30463028412, 30499449947, 30535281924, 30570524092, 30605176184,
  30639237920, 30672709004, 30705589124, 30737877952, 30769575143, 30800680334, 30831193145, 30861113177, 30890440011, 30919173208,
  30947312310, 30974856837, 31001806286, 31028160132, 31053917825, 31079078789, 31103642424, 31127608100, 31150975161, 31173742919,
  31195910656, 31217477621, 31238443028, 31258806056, 31278565843, 31297721488, 31316272046, 31334216527, 31351553890, 31368283042,
  31384402833, 31399912051, 31414809417, 31429093577, 31442763094, 31455816438, 31468251974, 31480067936, 31491265692, 31501846592,
  31511811967, 31521163132, 31529901740, 31538029594, 31545547938, 31552457998, 31558760956, 31564458004, 31569550313, 31574039039,
  31577925319, 31581210247, 31583894925, 31585980437, 31587467849, 31588358209, 31588652522, 31588351747, 31587456880, 31585968951,
  31583888866, 31581217484, 31577955756, 31574104588, 31569664895, 31564637712, 31559023862, 31552824119, 31546039269, 31538670136,
  31530717469, 31522181997, 31513064431, 31503365464, 31493085770, 31482226034, 31470786922, 31458769051, 31446173020, 31432999438,
  31419248895, 31404922025, 31390019379, 31374541395, 31358488555, 31341861322, 31324660681, 31306886601, 31288539516, 31269619840,
  31250127968, 31230064273, 31209429109, 31188222809, 31166445686, 31144097996, 31121180010, 31097691978, 31073634127, 31049006665,
  31023809776, 30998043587, 30971708239, 30944803852, 30917330522, 30889288323, 30860677268, 30831497386, 30801748681, 30771431135,
  30740544706, 30709089327, 30677064907, 30644471331, 30611308418, 30577576003, 30543273895, 30508401878, 30472959710, 30436947122,
  30400364328, 30363211939, 30325489509, 30287196648, 30248332853, 30208897590, 30168890387, 30128310649, 30087157754, 30045431600,
  30003131497, 29960256723, 29916806525, 29872780116, 29828176676, 29782995349, 29737235346, 29690895742, 29643975574, 29596473844,
  29548389620, 29499721826, 29450469348, 29400631139, 29350206003, 29299193037, 29247591069, 29195398771, 29142614769, 29089237645,
  29035265932, 28980698236, 28925532993, 28869768588, 28813403353, 28756435566, 28698863582, 28640685567, 28581899628, 28522503814,
  28462496310, 28401875142, 28340637969, 28278782697, 28216307091, 28153208713, 28089485289, 28025134210, 27960153086, 27894539110,
  27828289612, 27761401773, 27693872666, 27625699291, 27556878523, 27487407106, 27417281694, 27346498823, 27275054905, 27202946236,
  27130168945, 27056719160, 26982592709, 26907785259, 26832292307, 26756109168, 26679230961, 26601652602, 26523368783, 26444373962,
  26364662342, 26284227918, 26203064301, 26121164778, 26038522286, 25955129374, 25870978163, 25786060305, 25700366925, 25613888583,
  25526615131, 25438535655, 25349638359, 25259910406, 25169337733, 25077904765, 24985594070, 24892385829, 24798256202, 24703742210,
  24608842149, 24513554287, 24417876884, 24321869779, 24225560218, 24128853779, 24031748660, 23934238773, 23836326542, 23738010108,
  23639287590, 23540157089, 23440612296, 23340655663, 23240285230, 23139499014, 23038295014, 22936666685, 22834607397, 22732124192,
  22629224197, 22525886801, 22422105145, 22317895776, 22213251803, 22108175764, 22002689350, 21896756785, 21790370925, 21683534262,
  21576254223, 21468518603, 21360324972, 21251670862, 21142553795, 21032971251, 20922925784, 20812414846, 20701430683, 20589970639,
  20478037302, 20365627983, 20252750603, 20139391779, 20025532525, 19911180779, 19796333658, 19681081854, 19565251064, 19448921572,
  19332090362, 19214754379, 19096910524, 18978555656, 18859686590, 18740300097, 18620386998, 18499949878, 18378985365, 18257490038,
  18135460426, 18012893007, 17889778014, 17766118016, 17641909329, 17517148222, 17391830884, 17265946988, 17139499090, 17012483222,
  16884895323, 16756731281, 16627986917, 16498657982, 16368740156, 16238222120, 16107106342, 15975388279, 15843063307, 15710126721,
  15576573734, 15442487247, 15307935633, 15172737547, 15036902597, 14900410497, 14763255741, 14625448110, 14486966510, 14347805141,
  14208053113, 14067609227, 13926467295, 13784621034, 13642063999, 13498789627, 13354791232, 13210079105, 13064629075, 12918434011,
  12771486589, 12623797355, 12475340620, 12326108584, 12176111946, 12025323757, 11873793201, 11721473408, 11568336111, 11414372293,
  11259572665, 11103927719, 10947448552, 10790104240, 10631884488, 10472778741, 10312776104, 10151887874, 9990080022, 9827340674,
  9663657626, 9499052602, 9333496433, 9166923718, 8999374985, 8830823741, 8661232849, 8490628146, 8318949447, 8146232152,
  7972401840, 7797479683, 7621436862, 7444252522, 7265910722, 7086387154, 6905656305, 6723699239, 6540492281, 6356010889,
  6170231291, 5983121127, 5794676308, 5604841446, 5413584652, 5220872300, 5026668586, 4830935236, 4633632386, 4434716388,
  4234141714, 4031858913, 3827826412, 3621972207, 3414234342, 3204545609, 2992832282, 2779013435, 2563000367, 2344694191,
  2123988956, 1900753091, 1674845033, 1446101912, 1214333120, 979314703, 740772853, 498372209, 251685143, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 649 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 519 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 105624039 106442830 1000000 tailC_130_1024 519 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 370953366387 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    370953366387 * 818791 ^ 120 ≤ 15 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 15 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 649, (runPrimalTours 649 130 1024 120 (gsInitList180 649)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 649) (b := 130) (epsP := 1024) (s_sub_b := 519) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 105624039) (bp := 106442830) (p := 818791) (q := 1000000)
    (D := 1000000000) (A := 370953366387) (B := 15) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 649 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 480) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 649 170 44000 5 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 479) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 649 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 478) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 649 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 477) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 649 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 477) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 649 172 44000 16 c171_out = c172_out := by
  have ha0 : runPrimalTours 649 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 649 172 44000 16 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 649 172 44000 t c171_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 649 172 44000 14 2 c171_out).trans
        ((congrArg (runPrimalTours 649 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 649 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 649 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 193059316 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 649 W14_D_FIN W14_EPS_172 (runCone 649 w14OuterCone c172_out) = 193059316 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 193059316 D24 (3153290 * 3153290) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 649 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 649 649 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 649 649 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 649, (gsSchedUQ24_180 649 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 649 w14OuterStages = (runPrimalTours 649 172 W14_EPS_172 16 (runPrimalTours 649 171 W14_EPS_172 4 (runPrimalTours 649 170 W14_EPS_172 5 (runPrimalTours 649 169 W14_EPS_172 3 (runPrimalTours 649 130 W14_EPS_PRE 120 (gsInitList180 649)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 649 w14OuterStages = (runPrimalTours 649 172 44000 16 (runPrimalTours 649 171 44000 4 (runPrimalTours 649 170 44000 5 (runPrimalTours 649 169 44000 3 (runPrimalTours 649 130 1024 120 (gsInitList180 649)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 649, (runPrimalTours 649 169 44000 3 (runPrimalTours 649 130 1024 120 (gsInitList180 649))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 649, (runPrimalTours 649 170 44000 5 (runPrimalTours 649 169 44000 3 (runPrimalTours 649 130 1024 120 (gsInitList180 649)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr
  have h3 : ∀ r ≤ 649, (runPrimalTours 649 171 44000 4 (runPrimalTours 649 170 44000 5 (runPrimalTours 649 169 44000 3 (runPrimalTours 649 130 1024 120 (gsInitList180 649))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 649 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 649) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 649) (le_refl 649)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 649) (le_refl 649)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 193059316 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 649 W14_D_FIN W14_EPS_172
            (runCone 649 w14OuterCone (gsSchedUQ24_180 649 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 649 W14_D_FIN W14_EPS_172 (runCone 649 w14OuterCone c172_out) := hmono_n
      _ = 193059316 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((193059316 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((3153290 * 3153290 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
