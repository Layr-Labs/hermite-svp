import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 508` Hermite Multiplier (`gamma = 920067 / 10000 = 92.006700`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x4 -> 171x3 -> 172x26` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `151728484` (`gamma_exact = 92.006681 <= 92.006700`).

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
def W14_GAMMA_NUM : Nat := 920067
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 4 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 26 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨172, 172, W14_EPS_172⟩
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
[0, 1280625216, 2556198656, 3826720320, 5092190208, 6352608320, 7607974656, 8858289216, 10103552000, 11343763008,
  12578922240, 13809029696, 15034085376, 16254089280, 17469041408, 18678941760, 19883790336, 21083587136, 22278332160, 23468025408,
  24652666880, 25832256576, 27006794496, 28176280640, 29340715008, 30500097600, 31654428416, 32803707456, 33947934720, 35087110208,
  36221233920, 37350305856, 38474326016, 39593294400, 40707211008, 41816075840, 42919888896, 44018650176, 45112359680, 46201017408,
  47284623360, 48363177536, 49436679936, 50505130560, 51568529408, 52626876480, 53680171776, 54728415296, 55771607040, 56809747008,
  57842835200, 58870871616, 59893856256, 60911789120, 61924670208, 62932499520, 63935277056, 64933002816, 65925676800, 66913299008,
  67895869440, 68873388096, 69845854976, 70813270080, 71775633408, 72732944960, 73685204736, 74632412736, 75574568960, 76511673408,
  77443726080, 78370726976, 79292676096, 80209573440, 81121419008, 82028212800, 82929954816, 83826645056, 84718283520, 85604870208,
  86486405120, 87362888256, 88234319616, 89100699200, 89962027008, 90818303040, 91669527296, 92515699776, 93356820480, 94192889408,
  95023906560, 95849871936, 96670785536, 97486647360, 98297457408, 99103215680, 99903922176, 100699576896, 101490179840, 102275731008,
  103056230400, 103831678016, 104602073856, 105367417920, 106127710208, 106882950720, 107633139456, 108378276416, 109118361600, 109853395008,
  110583376640, 111308306496, 112028184576, 112743010880, 113452785408, 114157508160, 114857179136, 115551798336, 116241365760, 116925881408,
  117605345280, 118279757376, 118949117696, 119613426240, 120272683008, 120926888000, 121576041216, 122220142656, 122859192320, 123493190208,
  124122136320, 124746030656, 125364873216, 125978664000, 126587403008, 127191090240, 127789725696, 128383309376, 128971841280, 129555321408,
  130133749760, 130707126336, 131275451136, 131838724160, 132396945408, 132950114880, 133498232576, 134041298496, 134579312640, 135112275008,
  135640185600, 136163044416, 136680851456, 137193606720, 137701310208, 138203961920, 138701561856, 139194110016, 139681606400, 140164051008,
  140641443840, 141113784896, 141581074176, 142043311680, 142500497408, 142952631360, 143399713536, 143841743936, 144278722560, 144710649408,
  145137524480, 145559347776, 145976119296, 146387839040, 146794507008, 147196123200, 147592687616, 147984200256, 148370661120, 148752070208,
  149128427520, 149499733056, 149865986816, 150227188800, 150583339008, 150934437440, 151280484096, 151621478976, 151957422080, 152288313408,
  152614152960, 152934940736, 153250676736, 153561360960, 153866993408, 154167574080, 154463102976, 154753580096, 155039005440, 155319379008,
  155594700800, 155864970816, 156130189056, 156390355520, 156645470208, 156895533120, 157140544256, 157380503616, 157615411200, 157845267008,
  158070071040, 158289823296, 158504523776, 158714172480, 158918769408, 159118314560, 159312807936, 159502249536, 159686639360, 159865977408,
  160040263680, 160209498176, 160373680896, 160532811840, 160686891008, 160835918400, 160979894016, 161118817856, 161252689920, 161381510208,
  161505278720, 161623995456, 161737660416, 161846273600, 161949835008, 162048344640, 162141802496, 162230208576, 162313562880, 162391865408,
  162465116160, 162533315136, 162596462336, 162654557760, 162707601408, 162755593280, 162798533376, 162836421696, 162869258240, 162897043008,
  162919776000, 162937457216, 162950086656, 162957664320, 162960190208, 162957664320, 162950086656, 162937457216, 162919776000, 162897043008,
  162869258240, 162836421696, 162798533376, 162755593280, 162707601408, 162654557760, 162596462336, 162533315136, 162465116160, 162391865408,
  162313562880, 162230208576, 162141802496, 162048344640, 161949835008, 161846273600, 161737660416, 161623995456, 161505278720, 161381510208,
  161252689920, 161118817856, 160979894016, 160835918400, 160686891008, 160532811840, 160373680896, 160209498176, 160040263680, 159865977408,
  159686639360, 159502249536, 159312807936, 159118314560, 158918769408, 158714172480, 158504523776, 158289823296, 158070071040, 157845267008,
  157615411200, 157380503616, 157140544256, 156895533120, 156645470208, 156390355520, 156130189056, 155864970816, 155594700800, 155319379008,
  155039005440, 154753580096, 154463102976, 154167574080, 153866993408, 153561360960, 153250676736, 152934940736, 152614152960, 152288313408,
  151957422080, 151621478976, 151280484096, 150934437440, 150583339008, 150227188800, 149865986816, 149499733056, 149128427520, 148752070208,
  148370661120, 147984200256, 147592687616, 147196123200, 146794507008, 146387839040, 145976119296, 145559347776, 145137524480, 144710649408,
  144278722560, 143841743936, 143399713536, 142952631360, 142500497408, 142043311680, 141581074176, 141113784896, 140641443840, 140164051008,
  139681606400, 139194110016, 138701561856, 138203961920, 137701310208, 137193606720, 136680851456, 136163044416, 135640185600, 135112275008,
  134579312640, 134041298496, 133498232576, 132950114880, 132396945408, 131838724160, 131275451136, 130707126336, 130133749760, 129555321408,
  128971841280, 128383309376, 127789725696, 127191090240, 126587403008, 125978664000, 125364873216, 124746030656, 124122136320, 123493190208,
  122859192320, 122220142656, 121576041216, 120926888000, 120272683008, 119613426240, 118949117696, 118279757376, 117605345280, 116925881408,
  116241365760, 115551798336, 114857179136, 114157508160, 113452785408, 112743010880, 112028184576, 111308306496, 110583376640, 109853395008,
  109118361600, 108378276416, 107633139456, 106882950720, 106127710208, 105367417920, 104602073856, 103831678016, 103056230400, 102275731008,
  101490179840, 100699576896, 99903922176, 99103215680, 98297457408, 97486647360, 96670785536, 95849871936, 95023906560, 94192889408,
  93356820480, 92515699776, 91669527296, 90818303040, 89962027008, 89100699200, 88234319616, 87362888256, 86486405120, 85604870208,
  84718283520, 83826645056, 82929954816, 82028212800, 81121419008, 80209573440, 79292676096, 78370726976, 77443726080, 76511673408,
  75574568960, 74632412736, 73685204736, 72732944960, 71775633408, 70813270080, 69845854976, 68873388096, 67895869440, 66913299008,
  65925676800, 64933002816, 63935277056, 62932499520, 61924670208, 60911789120, 59893856256, 58870871616, 57842835200, 56809747008,
  55771607040, 54728415296, 53680171776, 52626876480, 51568529408, 50505130560, 49436679936, 48363177536, 47284623360, 46201017408,
  45112359680, 44018650176, 42919888896, 41816075840, 40707211008, 39593294400, 38474326016, 37350305856, 36221233920, 35087110208,
  33947934720, 32803707456, 31654428416, 30500097600, 29340715008, 28176280640, 27006794496, 25832256576, 24652666880, 23468025408,
  22278332160, 21083587136, 19883790336, 18678941760, 17469041408, 16254089280, 15034085376, 13809029696, 12578922240, 11343763008,
  10103552000, 8858289216, 7607974656, 6352608320, 5092190208, 3826720320, 2556198656, 1280625216, 0]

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
[0, 183522881, 366326236, 548410043, 729774280, 910418924, 1090343953, 1269549344, 1448035075, 1625801125,
  1802847471, 1979174093, 2154780970, 2329668082, 2503835410, 2677282935, 2850010639, 3022018506, 3193306519, 3363874663,
  3533722925, 3702851291, 3871259749, 4038948289, 4205916901, 4372165577, 4537694310, 4702503095, 4866591926, 5029960801,
  5192609718, 5354538677, 5515747679, 5676236726, 5836005823, 5995054975, 6153384189, 6310993474, 6467882840, 6624052299,
  6779501863, 6934231548, 7088241370, 7241531346, 7394101496, 7545951839, 7697082398, 7847493196, 7997184258, 8146155609,
  8294407277, 8441939290, 8588751677, 8734844469, 8880217697, 9024871394, 9168805594, 9312020331, 9454515640, 9596291557,
  9737348120, 9877685365, 10017303331, 10156202057, 10294381581, 10431841943, 10568583182, 10704605339, 10839908453, 10974492564,
  11108357712, 11241503936, 11373931276, 11505639771, 11636629459, 11766900379, 11896452567, 12025286059, 12153400891, 12280797096,
  12407474708, 12533433758, 12658674276, 12783196291, 12906999829, 13030084914, 13152451569, 13274099814, 13395029667, 13515241143,
  13634734254, 13753509009, 13871565414, 13988903472, 14105523182, 14221424539, 14336607533, 14451072152, 14564818378, 14677846188,
  14790155554, 14901746444, 15012618818, 15122772632, 15232207834, 15340924367, 15448922166, 15556201159, 15662761266, 15768602398,
  15873724459, 15978127342, 16081810932, 16184775102, 16287019714, 16388544620, 16489349659, 16589434656, 16688799422, 16787443753,
  16885367429, 16982570212, 17079051881, 17174812234, 17269851087, 17364168271, 17457763634, 17550637039, 17642788371, 17734217523,
  17824924406, 17914908942, 18004171070, 18092710741, 18180527920, 18267622585, 18353994726, 18439644345, 18524571455, 18608776082,
  18692258262, 18775018041, 18857055476, 18938370633, 19018963589, 19098834428, 19177983244, 19256410139, 19334115223, 19411098613,
  19487360435, 19562900820, 19637719906, 19711817838, 19785194766, 19857850847, 19929786241, 20001001114, 20071495636, 20141269981,
  20210324327, 20278658856, 20346273758, 20413169234, 20479345488, 20544802724, 20609541148, 20673560966, 20736862385, 20799445610,
  20861310846, 20922458303, 20982888189, 21042600710, 21101596069, 21159874468, 21217436104, 21274281171, 21330409861, 21385822361,
  21440518854, 21494499519, 21547764528, 21600314050, 21652148247, 21703267276, 21753671286, 21803360423, 21852334826, 21900594626,
  21948139946, 21994970899, 22041087590, 22086490113, 22131178554, 22175152987, 22218413474, 22260960067, 22302792807, 22343911721,
  22384316823, 22424008114, 22462985582, 22501249201, 22538798928, 22575634706, 22611756461, 22647164101, 22681857517, 22715836582,
  22749101150, 22781651055, 22813486112, 22844606113, 22875010829, 22904700008, 22933673375, 22961930630, 22989471447, 23016295474,
  23042402332, 23067791612, 23092462877, 23116415658, 23139649455, 23162163735, 23183957928, 23205031428, 23225383590, 23245013730,
  23263921120, 23282104990, 23299564522, 23316298851, 23332307061, 23347588180, 23362141179, 23375964970, 23389058399, 23401420243,
  23413049206, 23423943914, 23434102908, 23443524636, 23452207448, 23460149582, 23467349156, 23473804154, 23479512407, 23484471570,
  23488679088, 23492137084, 23494847726, 23496813063, 23498034980, 23498515410, 23498256249, 23497260076, 23495528110, 23493062176,
  23489864065, 23485935528, 23481278280, 23475893998, 23469784322, 23462950855, 23455395117, 23447118636, 23438122901, 23428409366,
  23417979445, 23406834515, 23394975866, 23382404800, 23369122579, 23355130428, 23340429532, 23325020988, 23308905904, 23292085349,
  23274560353, 23256331906, 23237400959, 23217768423, 23197435167, 23176401969, 23154669618, 23132238862, 23109110410, 23085284926,
  23060763035, 23035545994, 23009635576, 22983032145, 22955736137, 22927747829, 22899067453, 22869695314, 22839631553, 22808876265,
  22777430230, 22745293444, 22712465855, 22678947363, 22644737820, 22609837028, 22574244739, 22537960787, 22500984821, 22463316438,
  22424955181, 22385900678, 22346152363, 22305709615, 22264571898, 22222738475, 22180208992, 22136982737, 22093058787, 22048436157,
  22003113797, 21957090593, 21910365524, 21862937341, 21814804723, 21765966280, 21716420549, 21666166164, 21615201509, 21563524888,
  21511134525, 21458028826, 21404205983, 21349663700, 21294400011, 21238412761, 21181699526, 21124258100, 21066085830, 21007180357,
  20947538768, 20887158335, 20826036129, 20764169084, 20701554036, 20638187657, 20574066450, 20509186799, 20443544934, 20377136925,
  20309958690, 20242005931, 20173274350, 20103759259, 20033455758, 19962358730, 19890462820, 19817762421, 19744251664, 19669924389,
  19594774134, 19518794108, 19441977253, 19364316013, 19285802413, 19206428026, 19126183923, 19045060623, 18963048038, 18880135400,
  18796311211, 18711563053, 18625877519, 18539240059, 18451634777, 18363044186, 18273448845, 18182826910, 18091153470, 17998398828,
  17905168538, 17811470522, 17717291401, 17622612191, 17527440833, 17431774446, 17335703726, 17239054372, 17141906671, 17044257610,
  16946104137, 16847443156, 16748271530, 16648586076, 16548383569, 16447654833, 16346402456, 16244623070, 16142313257, 16039469550,
  15936088430, 15832160134, 15727687235, 15622666052, 15517092859, 15410963848, 15304268696, 15197009964, 15089183686, 14980785808,
  14871812221, 14762258750, 14652121151, 14541395108, 14430069308, 14318146223, 14205621315, 14092489965, 13978747473, 13864389058,
  13749497626, 13634141555, 13518139507, 13401501094, 13284206037, 13166248836, 13047639277, 12928356273, 12808394031, 12687841667,
  12566597989, 12444656816, 12322011872, 12198656719, 12074584802, 11949789444, 11824280942, 11698035133, 11571044896, 11443302915,
  11314819745, 11185569705, 11055545006, 10924756356, 10793176817, 10660855582, 10527745792, 10393819191, 10259066774, 10123479263,
  9987047162, 9849781581, 9711651609, 9572646964, 9432757106, 9291971154, 9150300420, 9007710890, 8864190707, 8719727683,
  8574343560, 8428009188, 8280659184, 8132334096, 7983007452, 7832642137, 7681264010, 7528812911, 7375324264, 7220723674,
  7065032342, 6908221476, 6750270253, 6591162763, 6430874733, 6269380686, 6106661725, 5942694215, 5777453656, 5610916324,
  5443049908, 5273850372, 5103262385, 4931254118, 4757792013, 4582840336, 4406360892, 4228313901, 4048655808, 3867341188,
  3684320702, 3499552904, 3312965930, 3124497982, 2934082031, 2741644555, 2547104865, 2350374536, 2151355006, 1949940715,
  1746000568, 1539393600, 1329957709, 1117503309, 901807879, 682599759, 459547171, 232229648, 0]

private def eVec130 : List Nat :=
[0, 9146577, 18261576, 27344732, 36395783, 45414466, 54400525, 63353704, 72273748, 81160406,
  90013429, 98832570, 107617584, 116368229, 125084265, 133765454, 142411560, 151022351, 159597596, 168137065,
  176640534, 185107777, 193538574, 201932706, 210289954, 218610106, 226892949, 235138273, 243345870, 251515535,
  259647066, 267740262, 275794924, 283810858, 291787869, 299725767, 307624363, 315483469, 323302903, 331082481,
  338822026, 346521359, 354180306, 361798693, 369376352, 376913114, 384408813, 391863286, 399276371, 406647911,
  413977749, 421265730, 428511703, 435715517, 442877026, 449996083, 457072547, 464106277, 471097134, 478044981,
  484949685, 491811114, 498629139, 505403631, 512134466, 518821520, 525464673, 532063806, 538618802, 545129546,
  551595928, 558017835, 564395161, 570727799, 577015645, 583258597, 589456557, 595609425, 601717107, 607779510,
  613796540, 619768110, 625694132, 631574519, 637409190, 643198061, 648941055, 654638093, 660289100, 665894002,
  671452728, 676965207, 682431373, 687851159, 693224501, 698551337, 703831607, 709065252, 714252217, 719392445,
  724485885, 729532485, 734532196, 739484970, 744390762, 749249529, 754061227, 758825816, 763543259, 768213517,
  772836556, 777412342, 781940843, 786422029, 790855872, 795242345, 799581423, 803873081, 808117299, 812314056,
  816463333, 820565113, 824619383, 828626130, 832585347, 836497029, 840361173, 844177781, 847946856, 851668403,
  855342432, 858968955, 862547985, 866079539, 869563637, 873000301, 876389555, 879731425, 883025942, 886273136,
  889473041, 892625693, 895731132, 898789396, 901800530, 904764577, 907681586, 910551605, 913374684, 916150878,
  918880240, 921562829, 924198703, 926787922, 929330549, 931826649, 934276287, 936679532, 939036452, 941347120,
  943611608, 945829990, 948002343, 950128744, 952209273, 954244009, 956233036, 958176436, 960074295, 961926699,
  963733736, 965495494, 967212065, 968883540, 970510012, 972091576, 973628325, 975120358, 976567772, 977970666,
  979329140, 980643294, 981913232, 983139056, 984320871, 985458782, 986552895, 987603317, 988610157, 989573524,
  990493528, 991370279, 992203889, 992994471, 993742139, 994447006, 995109187, 995728799, 996305957, 996840778,
  997333382, 997783886, 998192410, 998559073, 998883997, 999167301, 999409109, 999609543, 999768725, 999886779,
  999963829, 1000000000, 999995417, 999950205, 999864490, 999738400, 999572060, 999365599, 999119144, 998832824,
  998506767, 998141102, 997735958, 997291466, 996807755, 996284956, 995723199, 995122616, 994483338, 993805496,
  993089223, 992334650, 991541909, 990711134, 989842457, 988936012, 987991930, 987010346, 985991394, 984935207,
  983841918, 982711663, 981544574, 980340787, 979100436, 977823655, 976510579, 975161342, 973776080, 972354927,
  970898018, 969405628, 967878030, 966315494, 964718291, 963086685, 961420943, 959721325, 957988094, 956221508,
  954421823, 952589293, 950724172, 948826710, 946897156, 944935757, 942942758, 940918401, 938862928, 936776579,
  934659591, 932512199, 930334638, 928127139, 925889933, 923623249, 921327312, 919002349, 916648582, 914266233,
  911855522, 909416666, 906949884, 904455388, 901933393, 899384110, 896807749, 894204519, 891574625, 888918273,
  886235667, 883527008, 880792497, 878032333, 875246713, 872435833, 869599887, 866739068, 863853568, 860943575,
  858009280, 855050867, 852068524, 849062434, 846032780, 842979743, 839903503, 836804239, 833682127, 830537343,
  827370062, 824180457, 820968699, 817734959, 814479407, 811202208, 807903532, 804583541, 801242401, 797880275,
  794497323, 791093705, 787669582, 784225109, 780760445, 777275744, 773771161, 770246848, 766702957, 763139639,
  759557043, 755955318, 752334610, 748695066, 745036830, 741360047, 737664859, 733951407, 730219833, 726470275,
  722702871, 718917760, 715115077, 711294958, 707457536, 703602945, 699731317, 695842782, 691937471, 688015514,
  684077037, 680122168, 676151033, 672163758, 668160466, 664141281, 660106324, 656055718, 651989582, 647908037,
  643811199, 639699189, 635572121, 631430111, 627273276, 623101728, 618915581, 614714947, 610499938, 606270664,
  602027235, 597769760, 593498346, 589213102, 584914133, 580601545, 576275443, 571935931, 567583112, 563217089,
  558851066, 554485043, 550119020, 545752997, 541386974, 537020951, 532654928, 528288904, 523922880, 519556856,
  515190832, 510824808, 506458784, 502092760, 497726736, 493360712, 488994688, 484628664, 480262640, 475896616,
  471530592, 467164568, 462798544, 458432520, 454066496, 449700472, 445334448, 440968424, 436602400, 432236376,
  427870352, 423504328, 419138304, 414772280, 410406256, 406040232, 401674208, 397308184, 392942160, 388576136,
  384210112, 379844088, 375478064, 371112040, 366746016, 362379992, 358013968, 353647944, 349281920, 344915896,
  340549872, 336183848, 331817824, 327451800, 323085776, 318719752, 314353728, 309987704, 305621680, 301255656,
  296889632, 292523608, 288157584, 283791560, 279425536, 275059512, 270693488, 266327464, 261961440, 257595416,
  253229392, 248863368, 244497344, 240131320, 235765296, 231399272, 227033248, 222667224, 218301200, 213935176,
  209569152, 205203128, 200837104, 196471080, 192105056, 187739032, 183373008, 179006984, 174640960, 170274936,
  165908912, 161542888, 157176864, 152810840, 148444816, 144078792, 139712768, 135346744, 130980720, 126614696,
  122248672, 117882648, 113516624, 109150600, 104784576, 100418552, 96052528, 91686504, 87320480, 82954456,
  78588432, 74222408, 69856384, 65490360, 61124336, 56758312, 52392288, 48026264, 43660240, 39294216,
  34928192, 30562168, 26196144, 21830120, 17464096, 13098072, 8732048, 4366024, 0]

private def u130 : List Nat :=
[0, 183522882, 366326237, 548410044, 729774281, 910418925, 1090343954, 1269549345, 1448035076, 1625801126,
  1802847472, 1979174094, 2154780971, 2329668083, 2503835411, 2677282936, 2850010640, 3022018507, 3193306520, 3363874664,
  3533722926, 3702851292, 3871259750, 4038948290, 4205916902, 4372165578, 4537694311, 4702503096, 4866591927, 5029960802,
  5192609719, 5354538678, 5515747680, 5676236727, 5836005824, 5995054976, 6153384190, 6310993475, 6467882841, 6624052300,
  6779501864, 6934231549, 7088241371, 7241531347, 7394101497, 7545951840, 7697082399, 7847493197, 7997184259, 8146155610,
  8294407278, 8441939291, 8588751678, 8734844470, 8880217698, 9024871395, 9168805595, 9312020332, 9454515641, 9596291558,
  9737348121, 9877685366, 10017303332, 10156202058, 10294381582, 10431841944, 10568583183, 10704605340, 10839908454, 10974492565,
  11108357713, 11241503937, 11373931277, 11505639772, 11636629460, 11766900380, 11896452568, 12025286060, 12153400892, 12280797097,
  12407474709, 12533433759, 12658674277, 12783196292, 12906999830, 13030084915, 13152451570, 13274099815, 13395029668, 13515241144,
  13634734255, 13753509010, 13871565415, 13988903473, 14105523183, 14221424540, 14336607534, 14451072153, 14564818379, 14677846189,
  14790155555, 14901746445, 15012618819, 15122772633, 15232207835, 15340924368, 15448922167, 15556201160, 15662761267, 15768602399,
  15873724460, 15978127343, 16081810933, 16184775103, 16287019715, 16388544621, 16489349660, 16589434657, 16688799423, 16787443754,
  16885367430, 16982570213, 17079051882, 17174812235, 17269851088, 17364168272, 17457763635, 17550637040, 17642788372, 17734217524,
  17824924407, 17914908943, 18004171071, 18092710742, 18180527921, 18267622586, 18353994727, 18439644346, 18524571456, 18608776083,
  18692258263, 18775018042, 18857055477, 18938370634, 19018963590, 19098834429, 19177983245, 19256410140, 19334115224, 19411098614,
  19487360436, 19562900821, 19637719907, 19711817839, 19785194767, 19857850848, 19929786242, 20001001115, 20071495637, 20141269982,
  20210324328, 20278658857, 20346273759, 20413169235, 20479345489, 20544802725, 20609541149, 20673560967, 20736862386, 20799445611,
  20861310847, 20922458304, 20982888190, 21042600711, 21101596070, 21159874469, 21217436105, 21274281172, 21330409862, 21385822362,
  21440518855, 21494499520, 21547764529, 21600314051, 21652148248, 21703267277, 21753671287, 21803360424, 21852334827, 21900594627,
  21948139947, 21994970900, 22041087591, 22086490114, 22131178555, 22175152988, 22218413475, 22260960068, 22302792808, 22343911722,
  22384316824, 22424008115, 22462985583, 22501249202, 22538798929, 22575634707, 22611756462, 22647164102, 22681857518, 22715836583,
  22749101151, 22781651056, 22813486113, 22844606114, 22875010830, 22904700009, 22933673376, 22961930631, 22989471448, 23016295475,
  23042402333, 23067791613, 23092462878, 23116415659, 23139649456, 23162163736, 23183957929, 23205031429, 23225383591, 23245013731,
  23263921121, 23282104991, 23299564523, 23316298852, 23332307062, 23347588181, 23362141180, 23375964971, 23389058400, 23401420244,
  23413049207, 23423943915, 23434102909, 23443524637, 23452207449, 23460149583, 23467349157, 23473804155, 23479512408, 23484471571,
  23488679089, 23492137085, 23494847727, 23496813064, 23498034981, 23498515411, 23498256250, 23497260077, 23495528111, 23493062177,
  23489864066, 23485935529, 23481278281, 23475893999, 23469784323, 23462950856, 23455395118, 23447118637, 23438122902, 23428409367,
  23417979446, 23406834516, 23394975867, 23382404801, 23369122580, 23355130429, 23340429533, 23325020989, 23308905905, 23292085350,
  23274560354, 23256331907, 23237400960, 23217768424, 23197435168, 23176401970, 23154669619, 23132238863, 23109110411, 23085284927,
  23060763036, 23035545995, 23009635577, 22983032146, 22955736138, 22927747830, 22899067454, 22869695315, 22839631554, 22808876266,
  22777430231, 22745293445, 22712465856, 22678947364, 22644737821, 22609837029, 22574244740, 22537960788, 22500984822, 22463316439,
  22424955182, 22385900679, 22346152364, 22305709616, 22264571899, 22222738476, 22180208993, 22136982738, 22093058788, 22048436158,
  22003113798, 21957090594, 21910365525, 21862937342, 21814804724, 21765966281, 21716420550, 21666166165, 21615201510, 21563524889,
  21511134526, 21458028827, 21404205984, 21349663701, 21294400012, 21238412762, 21181699527, 21124258101, 21066085831, 21007180358,
  20947538769, 20887158336, 20826036130, 20764169085, 20701554037, 20638187658, 20574066451, 20509186800, 20443544935, 20377136926,
  20309958691, 20242005932, 20173274351, 20103759260, 20033455759, 19962358731, 19890462821, 19817762422, 19744251665, 19669924390,
  19594774135, 19518794109, 19441977254, 19364316014, 19285802414, 19206428027, 19126183924, 19045060624, 18963048039, 18880135401,
  18796311212, 18711563054, 18625877520, 18539240060, 18451634778, 18363044187, 18273448846, 18182826911, 18091153471, 17998398829,
  17905168539, 17811470523, 17717291402, 17622612192, 17527440834, 17431774447, 17335703727, 17239054373, 17141906672, 17044257611,
  16946104138, 16847443157, 16748271531, 16648586077, 16548383570, 16447654834, 16346402457, 16244623071, 16142313258, 16039469551,
  15936088431, 15832160135, 15727687236, 15622666053, 15517092860, 15410963849, 15304268697, 15197009965, 15089183687, 14980785809,
  14871812222, 14762258751, 14652121152, 14541395109, 14430069309, 14318146224, 14205621316, 14092489966, 13978747474, 13864389059,
  13749497627, 13634141556, 13518139508, 13401501095, 13284206038, 13166248837, 13047639278, 12928356274, 12808394032, 12687841668,
  12566597990, 12444656817, 12322011873, 12198656720, 12074584803, 11949789445, 11824280943, 11698035134, 11571044897, 11443302916,
  11314819746, 11185569706, 11055545007, 10924756357, 10793176818, 10660855583, 10527745793, 10393819192, 10259066775, 10123479264,
  9987047163, 9849781582, 9711651610, 9572646965, 9432757107, 9291971155, 9150300421, 9007710891, 8864190708, 8719727684,
  8574343561, 8428009189, 8280659185, 8132334097, 7983007453, 7832642138, 7681264011, 7528812912, 7375324265, 7220723675,
  7065032343, 6908221477, 6750270254, 6591162764, 6430874734, 6269380687, 6106661726, 5942694216, 5777453657, 5610916325,
  5443049909, 5273850373, 5103262386, 4931254119, 4757792014, 4582840337, 4406360893, 4228313902, 4048655809, 3867341189,
  3684320703, 3499552905, 3312965931, 3124497983, 2934082032, 2741644556, 2547104866, 2350374537, 2151355007, 1949940716,
  1746000569, 1539393601, 1329957710, 1117503310, 901807880, 682599760, 459547172, 232229649, 0]

private def c170_out : List Nat :=
[0, 157777856, 314935627, 471473059, 627389911, 782685957, 937360981, 1091414777, 1244847149, 1397657912,
  1549846888, 1701413911, 1852358823, 2002681476, 2152381730, 2301459455, 2449914529, 2597746839, 2744956279, 2891542752,
  3037506169, 3182846449, 3327563517, 3471657308, 3615127762, 3757974827, 3900198459, 4041798621, 4182775282, 4323128419,
  4462858014, 4601964056, 4740446539, 4878305464, 5015540838, 5152152671, 5288140981, 5423505790, 5558247125, 5692365019,
  5825859509, 5958730637, 6090978449, 6222602996, 6353604334, 6483982523, 6613737625, 6742869707, 6871378843, 6999265107,
  7126528576, 7253169331, 7379187456, 7504583038, 7629356167, 7753506935, 7877035438, 7999941772, 8122226037, 8243888335,
  8364928769, 8485347445, 8605144470, 8724319952, 8842874001, 8960806727, 9078118243, 9194808662, 9310878097, 9426326663,
  9541154474, 9655361645, 9768948292, 9881914529, 9994260472, 10105986236, 10217091934, 10327577681, 10437443589, 10546689771,
  10655316337, 10763323398, 10870711064, 10977479452, 11083628674, 11189158842, 11294070065, 11398362448, 11502036095, 11605091106,
  11707527579, 11809345610, 11910545292, 12011126715, 12111089964, 12210435120, 12309162260, 12407271457, 12504762778, 12601636286,
  12697892039, 12793530090, 12888550486, 12982953269, 13076738475, 13169906135, 13262456273, 13354388908, 13445704054, 13536401716,
  13626481894, 13715944579, 13804789755, 13893017398, 13980627476, 14067619948, 14153994765, 14239751869, 14324891193, 14409412660,
  14493316183, 14576601666, 14659269002, 14741318075, 14822748755, 14903560903, 14983754368, 15063328985, 15142284578, 15220620958,
  15298337922, 15375435254, 15451912723, 15527770085, 15603007079, 15677623429, 15751618843, 15824993013, 15897745612, 15969876297,
  16041384704, 16112270452, 16182533139, 16252172344, 16321187623, 16389578511, 16457344518, 16524485132, 16590999814, 16656887999,
  16722149095, 16786782480, 16850787504, 16914163484, 16976909705, 17039025416, 17100509830, 17161362120, 17221581418, 17281166813,
  17340117347, 17398432011, 17456109744, 17513149426, 17569549874, 17625309837, 17680427987, 17734902914, 17788733112, 17841916966,
  17894452731, 17946341938, 17997586099, 18048187068, 18098146850, 18147466882, 18196148583, 18244193326, 18291602491, 18338377439,
  18384519512, 18430030033, 18474910280, 18519161538, 18562785073, 18605782131, 18648153940, 18689901682, 18731026493, 18771529544,
  18811412040, 18850675059, 18889319631, 18927346878, 18964757875, 19001553706, 19037735575, 19073304469, 19108261328, 19142607100,
  19176342772, 19209469252, 19241987430, 19273898175, 19305202338, 19335900748, 19365994245, 19395483650, 19424369732, 19452653242,
  19480334939, 19507415564, 19533895899, 19559776643, 19585058380, 19609741736, 19633827317, 19657316259, 19680208666, 19702505113,
  19724206155, 19745312325, 19765824134, 19785742073, 19805066610, 19823798193, 19841937211, 19859484068, 19876439145, 19892802800,
  19908575370, 19923757168, 19938348448, 19952349478, 19965760502, 19978581741, 19990813393, 20002455593, 20013508491, 20023972212,
  20033846858, 20043132504, 20051829201, 20059936975, 20067455827, 20074385690, 20080726512, 20086478215, 20091640695, 20096213820,
  20100197431, 20103591858, 20106397830, 20108615006, 20110243104, 20111281722, 20111730431, 20111588860, 20110856516, 20109532877,
  20107617946, 20105111131, 20102011808, 20098319319, 20094032972, 20089152041, 20083675765, 20077603447, 20070934253, 20063667311,
  20055801712, 20047336613, 20038271027, 20028603925, 20018334347, 20007461182, 19995983613, 19983900553, 19971210755, 19957912926,
  19944005726, 19929487767, 19914357734, 19898614139, 19882255442, 19865280049, 19847686312, 19829472659, 19810637327, 19791178493,
  19771094274, 19750382925, 19729042540, 19707070840, 19684465797, 19661225240, 19637346791, 19612828239, 19587667031, 19561860839,
  19535406910, 19508302631, 19480545235, 19452131850, 19423059525, 19393325186, 19362925624, 19331857540, 19300117514, 19267702002,
  19234607341, 19200829699, 19166365243, 19131209836, 19095359178, 19058808797, 19021554036, 18983590040, 18944911750, 18905513877,
  18865390898, 18824537031, 18782946282, 18740612270, 18697528286, 18653687267, 18609081757, 18563703867, 18517545233, 18470596959,
  18422849578, 18374292904, 18324915979, 18274706951, 18223652917, 18171739733, 18118951725, 18065271342, 18010678618, 17955149519,
  17899232619, 17842926178, 17786290035, 17729351436, 17672015960, 17614281804, 17556142879, 17497601610, 17438656138, 17379304583,
  17319545044, 17259371214, 17198785544, 17137786073, 17076370820, 17014537783, 16952280416, 16889592090, 16826479847, 16762950814,
  16698984380, 16634573686, 16569735279, 16504462268, 16438757192, 16372641740, 16306080137, 16239065239, 16171599538, 16103690461,
  16035325803, 15966503134, 15897219986, 15827473881, 15757262299, 15686587795, 15615447819, 15543834618, 15471745536, 15399183161,
  15326144805, 15252638387, 15178650526, 15104162234, 15029181451, 14953705292, 14877824451, 14801364624, 14724406094, 14646945846,
  14568980825, 14490507932, 14411524026, 14332025922, 14252010391, 14171468254, 14090402096, 14008808545, 13926684180, 13844025531,
  13760829074, 13677085043, 13592796008, 13507958283, 13422568139, 13336621763, 13250108830, 13163031895, 13075386989, 12987170053,
  12898376974, 12809003572, 12719045599, 12628498735, 12537351661, 12445606845, 12353259744, 12260305734, 12166740110, 12072558085,
  11977842560, 11882661908, 11786834785, 11690370797, 11593249659, 11495465866, 11397029198, 11297918561, 11198128154, 11097747089,
  10996674165, 10894903195, 10792427896, 10689241823, 10585338413, 10480710981, 10375369816, 10269290748, 10162466647, 10054890188,
  9946571916, 9837486143, 9727625069, 9616999393, 9505582167, 9393422573, 9280473742, 9166707407, 9052114552, 8936685887,
  8820411903, 8703303698, 8585330348, 8466481558, 8346746773, 8226115099, 8104597832, 7982160942, 7858792557, 7734480471,
  7609246409, 7483061203, 7355859450, 7227681679, 7098501397, 6968281467, 6837047726, 6704739990, 6571393658, 6436934308,
  6301383114, 6164711255, 6026897878, 5887927041, 5747774436, 5606414549, 5463828446, 5319992451, 5174882021, 5028473385,
  4880734184, 4731660327, 4581196428, 4429310596, 4275969207, 4121136455, 3964774068, 3806842180, 3647297144, 3486093432,
  3323181593, 3158520054, 2992036811, 2823669908, 2653352137, 2481009772, 2306561887, 2129919781, 1950984567, 1769650295,
  1585785392, 1399248296, 1209876138, 1017478308, 821830854, 622659966, 419630284, 212314180, 0]

private def c171_out : List Nat :=
[0, 153354173, 306107784, 458260701, 609812801, 760763968, 911114096, 1060863085, 1210010845, 1358557292,
  1506502350, 1653845951, 1800588033, 1946728542, 2092267432, 2237204661, 2381540197, 2525274011, 2668406083, 2810936398,
  2952864947, 3094191727, 3234916741, 3375039997, 3514561509, 3653481298, 3791799389, 3929515813, 4066630605, 4203143805,
  4339055457, 4474365611, 4609074320, 4743181642, 4876687638, 5009592373, 5141895917, 5273598342, 5404699725, 5535200146,
  5665099688, 5794398437, 5923096484, 6051193920, 6178690840, 6305587342, 6431883528, 6557579501, 6682675365, 6807171228,
  6931067197, 7054363384, 7177059901, 7299156862, 7420654383, 7541552580, 7661851571, 7781551476, 7900652414, 8019154505,
  8137057871, 8254362634, 8371068916, 8487176840, 8602686528, 8717598102, 8831911685, 8945627399, 9058745365, 9171265704,
  9283188537, 9394513983, 9505242161, 9615373188, 9724907180, 9833844252, 9942184517, 10049928087, 10157075071, 10263625576,
  10369579712, 10474937590, 10579699319, 10683865005, 10787434750, 10890408654, 10992786814, 11094569321, 11195756264, 11296347731,
  11396343805, 11495744565, 11594550085, 11692760434, 11790375676, 11887395871, 11983821073, 12079651331, 12174886688, 12269527182,
  12363572844, 12457023700, 12549879769, 12642141064, 12733807592, 12824879353, 12915356342, 13005238546, 13094525943, 13183218505,
  13271316195, 13358818968, 13445726770, 13532039538, 13617757201, 13702879678, 13787406878, 13871338701, 13954675036, 14037415762,
  14119560748, 14201109853, 14282062922, 14362419790, 14442180279, 14521344198, 14599911345, 14677881503, 14755254443, 14832029921,
  14908207678, 14983787442, 15058768924, 15133151820, 15206935809, 15280120553, 15352705698, 15424690870, 15496075676, 15566859706,
  15637042528, 15706623691, 15775602721, 15843979123, 15911752377, 15978921940, 16045487244, 16111447693, 16176802664, 16241551506,
  16305693537, 16369228045, 16432154284, 16494471473, 16556178794, 16617275391, 16677760367, 16737632780, 16796891643, 16855535918,
  16913564514, 16970976284, 17027770016, 17083944431, 17139498176, 17194429813, 17248737810, 17302420529, 17355476200, 17407906233,
  17459712018, 17510894928, 17561456678, 17611399131, 17660723588, 17709431331, 17757523600, 17805001641, 17851866683, 17898119935,
  17943762590, 17988795795, 18033220706, 18077038461, 18120250178, 18162856959, 18204859859, 18246259890, 18287058098, 18327255566,
  18366853248, 18405852054, 18444252986, 18482056997, 18519265052, 18555878237, 18591897420, 18627323425, 18662157085, 18696399270,
  18730050775, 18763112376, 18795584830, 18827468875, 18858765230, 18889474624, 18919597768, 18949135323, 18978087931, 19006456244,
  19034240896, 19061442562, 19088061837, 19114099200, 19139555174, 19164430262, 19188725494, 19212440875, 19235576880, 19258133963,
  19280112558, 19301513078, 19322335914, 19342581438, 19362250001, 19381341896, 19399857432, 19417796895, 19435160550, 19451948639,
  19468161383, 19483798945, 19498861501, 19513349205, 19527262189, 19540600560, 19553364365, 19565553667, 19577168503, 19588208888,
  19598674812, 19608566240, 19617883114, 19626625350, 19634792798, 19642385324, 19649402768, 19655844944, 19661711639, 19667002614,
  19671718116, 19675858790, 19679424217, 19682414037, 19684827773, 19686664919, 19687925029, 19688607535, 19688711841, 19688237873,
  19687184967, 19685552427, 19683339524, 19680545494, 19677169542, 19673210836, 19668668610, 19663541962, 19657829952, 19651531604,
  19644646008, 19637172111, 19629108819, 19620455107, 19611209799, 19601372013, 19590940599, 19579914247, 19568291603, 19556071267,
  19543251790, 19529831798, 19515809743, 19501184026, 19485952997, 19470114950, 19453668256, 19436611097, 19418941595, 19400657812,
  19381757949, 19362240047, 19342101775, 19321341053, 19299955659, 19277943166, 19255301312, 19232027498, 19208119345, 19183574054,
  19158388966, 19132561269, 19106088045, 19078966300, 19051192916, 19022764644, 18993678143, 18963929952, 18933516488, 18902434050,
  18870678769, 18838246775, 18805133896, 18771335799, 18736847978, 18701665746, 18665784218, 18629198306, 18591902695, 18553891835,
  18515159920, 18475700935, 18435508478, 18394575823, 18352895891, 18310461211, 18267263884, 18223295539, 18178547274, 18133009621,
  18086672396, 18039524649, 17991554541, 17942749187, 17893094467, 17842574744, 17791172510, 17738867859, 17685636840, 17632019752,
  17578014863, 17523620433, 17468896301, 17413869712, 17358446246, 17302624100, 17246397185, 17189767927, 17132734466, 17075294921,
  17017447393, 16959185573, 16900511913, 16841424453, 16781921210, 16722000183, 16661654827, 16600878511, 16539678279, 16478061257,
  16416006833, 16353508149, 16290581753, 16227220752, 16163427686, 16099224245, 16034574653, 15969471766, 15903918075, 15837921009,
  15771468362, 15704557704, 15637186566, 15569352472, 15501052901, 15432290407, 15363062442, 15293361252, 15223184181, 15152533817,
  15081407471, 15009813064, 14937737213, 14865160932, 14792092159, 14718528011, 14644559180, 14570011363, 14494964843, 14419416606,
  14343363595, 14266802713, 14189730818, 14112144725, 14034041205, 13955411079, 13876256931, 13796575390, 13716363036, 13635616397,
  13554331950, 13472499930, 13390122905, 13307197190, 13223719056, 13139684691, 13055083768, 12969918843, 12884185947, 12797881021,
  12710999952, 12623538560, 12535492598, 12446857745, 12357622681, 12267789875, 12177354784, 12086312784, 11994659170, 11902389156,
  11809585642, 11716317001, 11622401888, 11527849910, 11432640783, 11336769000, 11240244342, 11143045715, 11045167319, 10946698264,
  10847537351, 10747678392, 10647115104, 10545841042, 10443849643, 10341134221, 10237705067, 10133538009, 10028625918, 9922961469,
  9816555208, 9709381445, 9601432382, 9492718716, 9383213500, 9272965917, 9161929096, 9050074772, 8937393927, 8823877272,
  8709515299, 8594319105, 8478257765, 8361320985, 8243498211, 8124778547, 8005173290, 7884648410, 7763192035, 7640791960,
  7517469909, 7393196713, 7267906971, 7141641211, 7014372939, 6886065020, 6756743290, 6626347564, 6494913242, 6362365902,
  6228726718, 6093966869, 5958065502, 5821006675, 5682766080, 5543318204, 5402644111, 5260720126, 5117521706, 4973025081,
  4827197890, 4680036044, 4531484155, 4381510333, 4230080954, 4077160212, 3922709835, 3766689958, 3609056933, 3449765232,
  3288765403, 3126015874, 2961444642, 2794989749, 2626583989, 2456153634, 2283617760, 2108887664, 1931864461, 1752442199,
  1570489307, 1385864222, 1198404074, 1007918255, 814182811, 616923934, 415806263, 210402170, 0]

private def c172_m0 : List Nat :=
[0, 151729014, 302864303, 453405782, 603353374, 752707010, 901466627, 1049632169, 1197203588, 1344180842,
  1490563895, 1636352719, 1781547292, 1926147597, 2070153624, 2213565368, 2356382831, 2498606019, 2640234946, 2781269628,
  2921710088, 3061556354, 3200808460, 3339466444, 3477530349, 3615000223, 3751876118, 3888158091, 4023846202, 4158940516,
  4293441100, 4427348027, 4560661371, 4693381212, 4825507631, 4957040714, 5087980550, 5218327229, 5348080846, 5477241499,
  5605809287, 5733784312, 5861166679, 5987956493, 6114153867, 6239758910, 6364771735, 6489192457, 6613021191, 6736258054,
  6858903166, 6980956646, 7102418615, 7223289195, 7343568508, 7463256679, 7582353831, 7700860089, 7818775577, 7936100421,
  8052834745, 8168978675, 8284532335, 8399495850, 8513869343, 8627652938, 8740846758, 8853450924, 8965465557, 9076890777,
  9187726702, 9297973450, 9407631136, 9516699874, 9625179775, 9733070950, 9840373507, 9947087552, 10053213191, 10158750534,
  10263699687, 10368060753, 10471833832, 10575019020, 10677616410, 10779626091, 10881048147, 10981882662, 11082129716, 11181789382,
  11280861730, 11379346825, 11477244726, 11574555488, 11671279159, 11767415784, 11862965400, 11957928039, 12052303726, 12146092482,
  12239294320, 12331909247, 12423937262, 12515378361, 12606232531, 12696499753, 12786179999, 12875273233, 12963779411, 13051698482,
  13139030385, 13225775050, 13311932398, 13397502341, 13482484781, 13566879610, 13650686711, 13733905954, 13816537201, 13898580303,
  13980035099, 14060901414, 14141179064, 14220867851, 14299967564, 14378477979, 14456398859, 14533729952, 14610470993, 14686621701,
  14762181779, 14837150916, 14911528784, 14985315037, 15058509313, 15131111232, 15203120393, 15274536379, 15345358751, 15415587050,
  15485220796, 15554259487, 15622702596, 15690549574, 15757799846, 15824452810, 15890507837, 15955964271, 16020821424, 16085078577,
  16148734980, 16211789847, 16274242356, 16336091646, 16397336815, 16457976919, 16518010967, 16577437918, 16636256679, 16694466101,
  16752064971, 16809052009, 16865425862, 16921185093, 16976328172, 17030853463, 17084759202, 17138046755, 17190717472, 17242772685,
  17294213708, 17345042194, 17395259946, 17444868208, 17493868205, 17542261121, 17590048145, 17637230451, 17683809193, 17729785508,
  17775160490, 17819935241, 17864110845, 17907688368, 17950668858, 17993053319, 18034842710, 18076038027, 18116640301, 18156650436,
  18196069293, 18234897822, 18273136928, 18310787527, 18347850654, 18384327131, 18420217733, 18455523245, 18490244491, 18524382220,
  18557937161, 18590910025, 18623301505, 18655112275, 18686343019, 18716994404, 18747067046, 18776561544, 18805478507, 18833818525,
  18861582232, 18888770179, 18915382804, 18941420589, 18966883996, 18991774011, 19016090602, 19039834203, 19063005229, 19085604074,
  19107631112, 19129086696, 19149971159, 19170284813, 19190027915, 19209200736, 19227803525, 19245836510, 19263299898, 19280193873,
  19296518563, 19312274108, 19327460628, 19342078219, 19356126955, 19369606849, 19382517929, 19394860200, 19406633644, 19417838218,
  19428473855, 19438540465, 19448037932, 19456966075, 19465324730, 19473113705, 19480332784, 19486981725, 19493060258, 19498568598,
  19503507356, 19507876085, 19511674397, 19514901787, 19517557721, 19519641727, 19521153211, 19522091550, 19522456641, 19522247796,
  19521464292, 19520105376, 19518170261, 19515658126, 19512568116, 19508899442, 19504651178, 19499822362, 19494411995, 19488419145,
  19481842737, 19474681656, 19466934855, 19458601138, 19449679602, 19440169075, 19430068229, 19419375690, 19408090039, 19396209810,
  19383733609, 19370659872, 19356986983, 19342713274, 19327837024, 19312356587, 19296270129, 19279575758, 19262271522, 19244355606,
  19225826037, 19206680472, 19186916818, 19166532839, 19145526098, 19123894322, 19101634900, 19078745443, 19055223143, 19031065331,
  19006269187, 18980831785, 18954750124, 18928021079, 18900641395, 18872607725, 18843916605, 18814564447, 18784547548, 18753862036,
  18722504038, 18690469383, 18657753738, 18624352600, 18590261283, 18555474907, 18519988388, 18483796418, 18446893454, 18409273700,
  18370931150, 18331859415, 18292051783, 18251501190, 18210200185, 18168140889, 18125314954, 18081713505, 18037327103, 17992145598,
  17946158078, 17899352745, 17851716763, 17803236069, 17753895088, 17703676387, 17652560148, 17600522531, 17548100549, 17495292498,
  17442096646, 17388511253, 17334596158, 17280378606, 17225764177, 17170751068, 17115333190, 17059512969, 17003288545, 16946658037,
  16889619546, 16832166763, 16774302140, 16716023717, 16657329511, 16598217521, 16538681202, 16478713923, 16418322728, 16357514743,
  16296269356, 16234579709, 16172462350, 16109910386, 16046926357, 15983531953, 15919691398, 15855397548, 15790652894, 15725464865,
  15659821255, 15593719634, 15527157533, 15460132476, 15392641942, 15324688485, 15256269557, 15187377404, 15118009370, 15048168043,
  14977850734, 14907065364, 14835798550, 14764031306, 14691771570, 14619016459, 14545856665, 14472117885, 14397880402, 14323141202,
  14247897228, 14172145383, 14095882525, 14019105469, 13941810986, 13863989897, 13785644786, 13706772282, 13627368965, 13547431363,
  13466955953, 13385932970, 13304364982, 13222248304, 13139579207, 13056353879, 12972561993, 12888206105, 12803282246, 12717786357,
  12631714325, 12545061970, 12457825045, 12369999229, 12281573202, 12192549433, 12102923379, 12012690417, 11921845840, 11830384863,
  11738390386, 11645930782, 11552824706, 11459081765, 11364681675, 11269618929, 11173903308, 11077513718, 10980444359, 10882784341,
  10784432465, 10685382543, 10585628292, 10485163267, 10383980905, 10282074520, 10179454403, 10076096382, 9971993328, 9867137916,
  9761540692, 9655175966, 9548035940, 9440131311, 9331435132, 9221996586, 9111768802, 9000723515, 8888851707, 8776144089,
  8662591153, 8548203996, 8432951693, 8316823950, 8199810213, 8081899586, 7963103366, 7843387523, 7722740185, 7601149147,
  7478636133, 7355171974, 7230691269, 7105234546, 6978775311, 6851276429, 6722763736, 6593177047, 6462551762, 6330813459,
  6197983312, 6064032500, 5928940170, 5792690380, 5655258822, 5516619983, 5376754927, 5235639979, 5093250596, 4949563008,
  4804544854, 4658192045, 4510449193, 4361284408, 4210664066, 4058552361, 3904911021, 3749700181, 3592876193, 3434393529,
  3274202737, 3112262245, 2948500050, 2782854194, 2615257471, 2445636153, 2273909316, 2099988257, 1923774091, 1745160866,
  1564017011, 1380200963, 1193549852, 1003873070, 810946663, 614496823, 414188189, 209593133, 0]

private def c172_out : List Nat :=
[0, 151728485, 302863247, 453404202, 603351273, 752704390, 901463490, 1049628518, 1197199425, 1344176170,
  1490558717, 1636347037, 1781541108, 1926140914, 2070146445, 2213557696, 2356374668, 2498597368, 2640225809, 2781260008,
  2921699988, 3061545777, 3200797408, 3339454919, 3477518355, 3614987763, 3751863194, 3888144706, 4023832359, 4158926217,
  4293426348, 4427332824, 4560645721, 4693365117, 4825491094, 4957023738, 5087963137, 5218309382, 5348062568, 5477222792,
  5605790154, 5733764756, 5861146703, 5987936100, 6114133059, 6239737691, 6364750108, 6489170424, 6612998755, 6736235218,
  6858879932, 6980933017, 7102394594, 7223264785, 7343543712, 7463231499, 7582328270, 7700834150, 7818749263, 7936073735,
  8052807690, 8168951253, 8284504549, 8399467703, 8513840838, 8627624078, 8740817546, 8853421363, 8965435650, 9076860526,
  9187696111, 9297942521, 9407599872, 9516668277, 9625147849, 9733038698, 9840340932, 9947054656, 10053179977, 10158717005,
  10263665846, 10368026603, 10471799376, 10574984261, 10677581351, 10779590734, 10881012495, 10981846718, 11082093482, 11181752862,
  11280824927, 11379309741, 11477207364, 11574517851, 11671241250, 11767377605, 11862926954, 11957889329, 12052264756, 12146053254,
  12239254837, 12331869511, 12423897277, 12515338129, 12606192055, 12696459035, 12786139042, 12875232040, 12963737986, 13051656827,
  13138988503, 13225732944, 13311890071, 13397459795, 13482442019, 13566836635, 13650643525, 13733862561, 13816493604, 13898536505,
  13979991102, 14060857221, 14141134678, 14220823274, 14299922799, 14378433029, 14456353727, 14533684641, 14610425505, 14686576039,
  14762135946, 14837104915, 14911482617, 14985268707, 15058462823, 15131064584, 15203073591, 15274489425, 15345311647, 15415539799,
  15485173401, 15554211950, 15622654921, 15690501763, 15757751902, 15824404736, 15890459636, 15955915945, 16020772975, 16085030009,
  16148686295, 16211741048, 16274193445, 16336042626, 16397287689, 16457927689, 16517961635, 16577388488, 16636207154, 16694416482,
  16752015261, 16809002211, 16865375979, 16921135127, 16976278126, 17030803340, 17084709004, 17137996485, 17190667133, 17242722279,
  17294163237, 17344991661, 17395209354, 17444817559, 17493817502, 17542210365, 17589997340, 17637179598, 17683758295, 17729734568,
  17775109510, 17819884223, 17864059791, 17907637280, 17950617739, 17993002171, 18034791536, 18075986829, 18116589081, 18156599197,
  18196018037, 18234846551, 18273085645, 18310736233, 18347799352, 18384275823, 18420166421, 18455471931, 18490193178, 18524330909,
  18557885855, 18590858726, 18623250215, 18655060996, 18686291753, 18716943153, 18747015812, 18776510329, 18805427313, 18833767355,
  18861531088, 18888719063, 18915331718, 18941369535, 18966832975, 18991723026, 19016039654, 19039783295, 19062954362, 19085553250,
  19107580332, 19129035962, 19149920473, 19170234177, 19189977332, 19209150207, 19227753052, 19245786095, 19263249542, 19280143579,
  19296468332, 19312223942, 19327410528, 19342028187, 19356076993, 19369556959, 19382468113, 19394810460, 19406583981, 19417788634,
  19428424352, 19438491044, 19447988595, 19456916824, 19465275566, 19473064630, 19480283799, 19486932832, 19493011459, 19498519894,
  19503458749, 19507827577, 19511625989, 19514853480, 19517509517, 19519593627, 19521105217, 19522043663, 19522408864, 19522200129,
  19521416737, 19520057935, 19518122935, 19515610916, 19512521024, 19508852470, 19504604327, 19499775633, 19494365390, 19488372665,
  19481796383, 19474635430, 19466888759, 19458555173, 19449633769, 19440123376, 19430022665, 19419330262, 19408044749, 19396164659,
  19383688599, 19370615004, 19356942258, 19342668693, 19327792589, 19312312299, 19296225990, 19279531769, 19262227684, 19244311920,
  19225782504, 19206637093, 19186873594, 19166489772, 19145483190, 19123851573, 19101592312, 19078703017, 19055180880, 19031023233,
  19006227254, 18980790019, 18954708526, 18927979650, 18900600136, 18872566637, 18843875689, 18814523705, 18784506980, 18753821644,
  18722463823, 18690429346, 18657713881, 18624312923, 18590221788, 18555435595, 18519949259, 18483757473, 18446854695, 18409235127,
  18370892764, 18331821218, 18292013776, 18251463374, 18210162561, 18168103458, 18125277717, 18081676463, 18037290257, 17992108950,
  17946121628, 17899316494, 17851680712, 17803200219, 17753859440, 17703640942, 17652524907, 17600487495, 17548065718, 17495257872,
  17442062225, 17388477037, 17334562147, 17280344800, 17225730576, 17170717672, 17115299999, 17059479983, 17003255763, 16946625460,
  16889587173, 16832134595, 16774270177, 16715991959, 16657297958, 16598186173, 16538650059, 16478682985, 16418291995, 16357484215,
  16296239033, 16234549591, 16172432437, 16109880678, 16046896854, 15983502655, 15919662305, 15855368660, 15790624211, 15725436387,
  15659792982, 15593691566, 15527129670, 15460104817, 15392614488, 15324661236, 15256242513, 15187350565, 15117982736, 15048141614,
  14977824510, 14907039345, 14835772736, 14764005696, 14691746165, 14618991259, 14545831670, 14472093095, 14397855817, 14323116822,
  14247873053, 14172121413, 14095858760, 14019081909, 13941787630, 13863966746, 13785621840, 13706749541, 13627346428, 13547409031,
  13466933826, 13385911048, 13304343265, 13222226792, 13139557900, 13056332777, 12972541096, 12888185413, 12803261759, 12717766075,
  12631694248, 12545042098, 12457805378, 12369979766, 12281553944, 12192530380, 12102904531, 12012671773, 11921827401, 11830366629,
  11738372357, 11645912958, 11552807087, 11459064351, 11364664466, 11269601925, 11173886509, 11077497124, 10980427970, 10882768157,
  10784416486, 10685366769, 10585612722, 10485147902, 10383965744, 10282059564, 10179439651, 10076081835, 9971978986, 9867123779,
  9761526760, 9655162239, 9548022417, 9440117993, 9331422019, 9221983677, 9111756098, 9000711015, 8888839412, 8776131999,
  8662579268, 8548192316, 8432940218, 8316812680, 8199799147, 8081888725, 7963092710, 7843377072, 7722729939, 7601139106,
  7478626297, 7355162343, 7230681843, 7105225325, 6978766295, 6851267618, 6722755129, 6593168645, 6462543565, 6330805467,
  6197975525, 6064024918, 5928932793, 5792683208, 5655251855, 5516613221, 5376748370, 5235633627, 5093244449, 4949557066,
  4804539117, 4658186513, 4510443866, 4361279286, 4210659149, 4058547649, 3904906514, 3749695879, 3592872096, 3434389637,
  3274199050, 3112258763, 2948496773, 2782851122, 2615254603, 2445633490, 2273906857, 2099986003, 1923772042, 1745159022,
  1564015371, 1380199528, 1193548622, 1003872045, 810945843, 614496208, 414187779, 209592928, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 508 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 378 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 92798988 93518360 1000000 tailC_130_1024 378 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 240125928763 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    240125928763 * 719372 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 508, (runPrimalTours 508 130 1024 80 (gsInitList180 508)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 508) (b := 130) (epsP := 1024) (s_sub_b := 378) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 92798988) (bp := 93518360) (p := 719372) (q := 1000000)
    (D := 1000000000) (A := 240125928763) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 508 170 44000 4 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 338) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 508 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 337) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 508 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 336) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 508 172 44000 12 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 336) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 508 172 44000 26 c171_out = c172_out := by
  have ha0 : runPrimalTours 508 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 508 172 44000 26 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 508 172 44000 t c171_out) (show (26 : Nat) = 14 + 12 from rfl)).trans
      ((runPrimalTours_add 508 172 44000 14 12 c171_out).trans
        ((congrArg (runPrimalTours 508 172 44000 12) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 508 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 508 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 151728484 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 508 W14_D_FIN W14_EPS_172 (runCone 508 w14OuterCone c172_out) = 151728484 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 151728484 D24 (920067 * 920067) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 508 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 508 508 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 508 508 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 508, (gsSchedUQ24_180 508 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 508 w14OuterStages = (runPrimalTours 508 172 W14_EPS_172 26 (runPrimalTours 508 171 W14_EPS_172 3 (runPrimalTours 508 170 W14_EPS_172 4 (runPrimalTours 508 130 W14_EPS_PRE 80 (gsInitList180 508))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 508 w14OuterStages = (runPrimalTours 508 172 44000 26 (runPrimalTours 508 171 44000 3 (runPrimalTours 508 170 44000 4 (runPrimalTours 508 130 1024 80 (gsInitList180 508))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 508, (runPrimalTours 508 170 44000 4 (runPrimalTours 508 130 1024 80 (gsInitList180 508))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h_stage0_le r hr
  have h2 : ∀ r ≤ 508, (runPrimalTours 508 171 44000 3 (runPrimalTours 508 170 44000 4 (runPrimalTours 508 130 1024 80 (gsInitList180 508)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 26 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 508 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 508) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 508) (le_refl 508)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 508) (le_refl 508)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 151728484 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 508 W14_D_FIN W14_EPS_172
            (runCone 508 w14OuterCone (gsSchedUQ24_180 508 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 508 W14_D_FIN W14_EPS_172 (runCone 508 w14OuterCone c172_out) := hmono_n
      _ = 151728484 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((151728484 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((920067 * 920067 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
