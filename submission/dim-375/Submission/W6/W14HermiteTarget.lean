import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 375` Hermite Multiplier (`gamma = 29144965 / 1000000 = 29.144965`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x16` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `113154832` (`gamma_exact = 29.144808 <= 29.144965`).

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
def W14_GAMMA_NUM : Nat := 29144965
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 16 W14_EPS_172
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
[0, 944682112, 1884312448, 2818891008, 3748417792, 4672892800, 5592316032, 6506687488, 7416007168, 8320275072,
  9219491200, 10113655552, 11002768128, 11886828928, 12765837952, 13639795200, 14508700672, 15372554368, 16231356288, 17085106432,
  17933804800, 18777451392, 19616046208, 20449589248, 21278080512, 22101520000, 22919907712, 23733243648, 24541527808, 25344760192,
  26142940800, 26936069632, 27724146688, 28507171968, 29285145472, 30058067200, 30825937152, 31588755328, 32346521728, 33099236352,
  33846899200, 34589510272, 35327069568, 36059577088, 36787032832, 37509436800, 38226788992, 38939089408, 39646338048, 40348534912,
  41045680000, 41737773312, 42424814848, 43106804608, 43783742592, 44455628800, 45122463232, 45784245888, 46440976768, 47092655872,
  47739283200, 48380858752, 49017382528, 49648854528, 50275274752, 50896643200, 51512959872, 52124224768, 52730437888, 53331599232,
  53927708800, 54518766592, 55104772608, 55685726848, 56261629312, 56832480000, 57398278912, 57959026048, 58514721408, 59065364992,
  59610956800, 60151496832, 60686985088, 61217421568, 61742806272, 62263139200, 62778420352, 63288649728, 63793827328, 64293953152,
  64789027200, 65279049472, 65764019968, 66243938688, 66718805632, 67188620800, 67653384192, 68113095808, 68567755648, 69017363712,
  69461920000, 69901424512, 70335877248, 70765278208, 71189627392, 71608924800, 72023170432, 72432364288, 72836506368, 73235596672,
  73629635200, 74018621952, 74402556928, 74781440128, 75155271552, 75524051200, 75887779072, 76246455168, 76600079488, 76948652032,
  77292172800, 77630641792, 77964059008, 78292424448, 78615738112, 78934000000, 79247210112, 79555368448, 79858475008, 80156529792,
  80449532800, 80737484032, 81020383488, 81298231168, 81571027072, 81838771200, 82101463552, 82359104128, 82611692928, 82859229952,
  83101715200, 83339148672, 83571530368, 83798860288, 84021138432, 84238364800, 84450539392, 84657662208, 84859733248, 85056752512,
  85248720000, 85435635712, 85617499648, 85794311808, 85966072192, 86132780800, 86294437632, 86451042688, 86602595968, 86749097472,
  86890547200, 87026945152, 87158291328, 87284585728, 87405828352, 87522019200, 87633158272, 87739245568, 87840281088, 87936264832,
  88027196800, 88113076992, 88193905408, 88269682048, 88340406912, 88406080000, 88466701312, 88522270848, 88572788608, 88618254592,
  88658668800, 88694031232, 88724341888, 88749600768, 88769807872, 88784963200, 88795066752, 88800118528, 88800118528, 88795066752,
  88784963200, 88769807872, 88749600768, 88724341888, 88694031232, 88658668800, 88618254592, 88572788608, 88522270848, 88466701312,
  88406080000, 88340406912, 88269682048, 88193905408, 88113076992, 88027196800, 87936264832, 87840281088, 87739245568, 87633158272,
  87522019200, 87405828352, 87284585728, 87158291328, 87026945152, 86890547200, 86749097472, 86602595968, 86451042688, 86294437632,
  86132780800, 85966072192, 85794311808, 85617499648, 85435635712, 85248720000, 85056752512, 84859733248, 84657662208, 84450539392,
  84238364800, 84021138432, 83798860288, 83571530368, 83339148672, 83101715200, 82859229952, 82611692928, 82359104128, 82101463552,
  81838771200, 81571027072, 81298231168, 81020383488, 80737484032, 80449532800, 80156529792, 79858475008, 79555368448, 79247210112,
  78934000000, 78615738112, 78292424448, 77964059008, 77630641792, 77292172800, 76948652032, 76600079488, 76246455168, 75887779072,
  75524051200, 75155271552, 74781440128, 74402556928, 74018621952, 73629635200, 73235596672, 72836506368, 72432364288, 72023170432,
  71608924800, 71189627392, 70765278208, 70335877248, 69901424512, 69461920000, 69017363712, 68567755648, 68113095808, 67653384192,
  67188620800, 66718805632, 66243938688, 65764019968, 65279049472, 64789027200, 64293953152, 63793827328, 63288649728, 62778420352,
  62263139200, 61742806272, 61217421568, 60686985088, 60151496832, 59610956800, 59065364992, 58514721408, 57959026048, 57398278912,
  56832480000, 56261629312, 55685726848, 55104772608, 54518766592, 53927708800, 53331599232, 52730437888, 52124224768, 51512959872,
  50896643200, 50275274752, 49648854528, 49017382528, 48380858752, 47739283200, 47092655872, 46440976768, 45784245888, 45122463232,
  44455628800, 43783742592, 43106804608, 42424814848, 41737773312, 41045680000, 40348534912, 39646338048, 38939089408, 38226788992,
  37509436800, 36787032832, 36059577088, 35327069568, 34589510272, 33846899200, 33099236352, 32346521728, 31588755328, 30825937152,
  30058067200, 29285145472, 28507171968, 27724146688, 26936069632, 26142940800, 25344760192, 24541527808, 23733243648, 22919907712,
  22101520000, 21278080512, 20449589248, 19616046208, 18777451392, 17933804800, 17085106432, 16231356288, 15372554368, 14508700672,
  13639795200, 12765837952, 11886828928, 11002768128, 10113655552, 9219491200, 8320275072, 7416007168, 6506687488, 5592316032,
  4672892800, 3748417792, 2818891008, 1884312448, 944682112, 0]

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
[0, 136064408, 271406302, 406025672, 539922520, 673096859, 805548715, 937278123, 1068285131, 1198569795,
  1328132181, 1456972365, 1585090433, 1712486478, 1839160602, 1965112915, 2090343534, 2214852584, 2338640197, 2461706511,
  2584051671, 2705675828, 2826579137, 2946761759, 3066223860, 3184965610, 3302987184, 3420288759, 3536870517, 3652732647,
  3767875352, 3882298834, 3996003299, 4108988952, 4221255999, 4332804646, 4443635100, 4553747565, 4663142251, 4771819366,
  4879779116, 4987021704, 5093547331, 5199356195, 5304448491, 5408824410, 5512484139, 5615427861, 5717655754, 5819167992,
  5919964743, 6020046169, 6119412426, 6218063664, 6316000029, 6413221661, 6509728690, 6605521239, 6700599421, 6794963340,
  6888613092, 6981548761, 7073770422, 7165278138, 7256071960, 7346151928, 7435518070, 7524170400, 7612108919, 7699333615,
  7785844463, 7871641419, 7956724426, 8041093409, 8124748277, 8207688922, 8289915215, 8371427012, 8452224146, 8532306431,
  8611673660, 8690325604, 8768262012, 8845482608, 8921987092, 8997775138, 9072846394, 9147200481, 9220836990, 9293755483,
  9365955493, 9437436519, 9508198027, 9578239448, 9647560176, 9716159567, 9784036935, 9851191554, 9917622653, 9983329414,
  10048310972, 10112566410, 10176094757, 10238894985, 10300966005, 10362306662, 10422915735, 10482791927, 10541933864, 10600340087,
  10658009044, 10714939084, 10771128446, 10826575249, 10881277476, 10935232957, 10988439348, 11040894095, 11092599320, 11143557191,
  11193769756, 11243238902, 11291966561, 11339954629, 11387205685, 11433720947, 11479502242, 11524551359, 11568870050, 11612460030,
  11655322977, 11697460530, 11738874292, 11779565783, 11819536530, 11858788024, 11897321717, 11935139025, 11972241323, 12008629903,
  12044306066, 12079271074, 12113526152, 12147072484, 12179911168, 12212043312, 12243469986, 12274192219, 12304211001, 12333527283,
  12362141975, 12390055948, 12417269978, 12443784855, 12469601328, 12494720104, 12519141849, 12542867187, 12565897375, 12588234185,
  12609877983, 12630829204, 12651088125, 12670654977, 12689530066, 12707713533, 12725205474, 12742006668, 12758117111, 12773536751,
  12788265488, 12802303174, 12815649611, 12828304551, 12840267828, 12851539091, 12862117936, 12872003907, 12881196633, 12889695547,
  12897500027, 12904609539, 12911023344, 12916741089, 12921762063, 12926085342, 12929709940, 12932634808, 12934858832, 12936380992,
  12937200037, 12937314648, 12936723434, 12935424931, 12933417775, 12930700348, 12927270956, 12923127822, 12918269351, 12912693737,
  12906398683, 12899382223, 12891642202, 12883176196, 12873981998, 12864056957, 12853398713, 12842004352, 12829871147, 12816996170,
  12803376354, 12789008535, 12773889385, 12758015407, 12741382984, 12723988347, 12705827566, 12686896560, 12667191029, 12646706677,
  12625438814, 12603382542, 12580532742, 12556884061, 12532430891, 12507167362, 12481087315, 12454184289, 12426451492, 12397881866,
  12368467854, 12338201483, 12307074325, 12275077451, 12242201380, 12208436024, 12173770615, 12138193654, 12101692724, 12064254419,
  12025864188, 11986506135, 11946162773, 11904814660, 11862439953, 11819013742, 11774506329, 11729523268, 11684072481, 11638140589,
  11591708607, 11544784478, 11497365320, 11449541829, 11401139704, 11352239231, 11302837399, 11252931155, 11202517403, 11151593005,
  11100154780, 11048199501, 10995717994, 10942712846, 10889180688, 10835118104, 10780521626, 10725387734, 10669706667, 10613480997,
  10556707042, 10499381077, 10441499294, 10383051371, 10324039867, 10264460818, 10204310168, 10143583809, 10082277566, 10020387196,
  9957908382, 9894829810, 9831153954, 9766876275, 9701992154, 9636496891, 9570385705, 9503741502, 9436632660, 9368877840,
  9300486655, 9231438826, 9161728853, 9091366523, 9020330748, 8948615734, 8876310599, 8803314149, 8729620205, 8655222490,
  8580114566, 8504289878, 8427741748, 8350480474, 8272481894, 8193738886, 8114244134, 8034008192, 7953005381, 7871227911,
  7788686490, 7705354179, 7621280172, 7536417610, 7450738238, 7364233050, 7276892768, 7188707896, 7099689544, 7009806801,
  6919049385, 6827406756, 6734868033, 6641444528, 6547102226, 6451829272, 6355613477, 6258476583, 6160389440, 6061286665,
  5961208806, 5860129391, 5758011305, 5654880407, 5550676537, 5445435119, 5339081757, 5231637653, 5123074015, 5013370021,
  4902509760, 4790468959, 4677222141, 4562750408, 4447030126, 4330036796, 4211746693, 4092127506, 3971175199, 3848834441,
  3725073403, 3599858526, 3473154077, 3344921861, 3215122099, 3083711235, 2950643844, 2815870587, 2679350018, 2541010273,
  2400789553, 2258620831, 2114430584, 1968138123, 1819655022, 1668882721, 1515715658, 1360022739, 1201663000, 1040474337,
  876267166, 708818965, 537858074, 363052714, 183982420, 0]

private def eVec130 : List Nat :=
[0, 14104821, 28117586, 42037789, 55864939, 69598558, 83238180, 96783351, 110233632, 123588594,
  136847822, 150010911, 163077470, 176047119, 188919488, 201694220, 214370970, 226949403, 239429194, 251810031,
  264091610, 276273641, 288355840, 300337938, 312219672, 324000791, 335681054, 347260228, 358738092, 370114432,
  381389044, 392561735, 403632318, 414600616, 425466463, 436229699, 446890172, 457447741, 467902271, 478253637,
  488501720, 498646411, 508687608, 518625215, 528459147, 538189322, 547815671, 557338127, 566756633, 576071138,
  585281599, 594387979, 603390246, 612288379, 621082360, 629772178, 638357828, 646839314, 655216642, 663489828,
  671658891, 679723856, 687684757, 695541629, 703294516, 710943467, 718488535, 725929780, 733267265, 740501060,
  747631241, 754657886, 761581080, 768400912, 775117477, 781730873, 788241204, 794648577, 800953105, 807154904,
  813254096, 819250805, 825145160, 830937296, 836627350, 842215462, 847701779, 853086449, 858369624, 863551462,
  868632122, 873611768, 878490566, 883268688, 887946306, 892523599, 897000745, 901377929, 905655337, 909833159,
  913911587, 917890817, 921771047, 925552478, 929235315, 932819763, 936306032, 939694335, 942984884, 946177899,
  949273597, 952272201, 955173935, 957979025, 960687699, 963300190, 965816730, 968237553, 970563397, 972794992,
  974933062, 976978328, 978931503, 980793296, 982564409, 984245540, 985837381, 987340620, 988755937, 990084009,
  991325507, 992481097, 993551440, 994537191, 995439002, 996257517, 996993379, 997647222, 998219677, 998711371,
  999122925, 999454955, 999708072, 999882885, 999979995, 1000000000, 999943493, 999811063, 999603293, 999320764,
  998964050, 998533722, 998030346, 997454484, 996806694, 996087529, 995297538, 994437265, 993507253, 992508036,
  991440147, 990304115, 989100464, 987829713, 986492380, 985088975, 983620009, 982085983, 980487400, 978824756,
  977098544, 975309252, 973457365, 971543366, 969567732, 967530937, 965433452, 963275744, 961058275, 958781505,
  956445891, 954051886, 951599938, 949090493, 946523993, 943900878, 941221582, 938486539, 935696176, 932850919,
  929951191, 926997411, 923989994, 920929353, 917815898, 914650034, 911432165, 908162690, 904842008, 901470511,
  898048591, 894576635, 891055029, 887484154, 883864389, 880196110, 876479691, 872715502, 868903910, 865045280,
  861139974, 857188351, 853190766, 849147575, 845059126, 840925770, 836747850, 832525711, 828259691, 823950129,
  819597359, 815201714, 810763524, 806283116, 801760814, 797196941, 792591817, 787945759, 783259082, 778532098,
  773765118, 768958449, 764112396, 759227262, 754303349, 749340953, 744340372, 739301899, 734225826, 729112441,
  723962031, 718774883, 713551277, 708291495, 702995815, 697664513, 692297863, 686931213, 681564563, 676197913,
  670831263, 665464613, 660097963, 654731313, 649364663, 643998013, 638631363, 633264713, 627898063, 622531413,
  617164763, 611798113, 606431463, 601064813, 595698163, 590331513, 584964863, 579598213, 574231563, 568864913,
  563498263, 558131613, 552764963, 547398313, 542031663, 536665013, 531298363, 525931713, 520565063, 515198413,
  509831763, 504465113, 499098463, 493731813, 488365163, 482998513, 477631863, 472265213, 466898563, 461531913,
  456165263, 450798613, 445431963, 440065313, 434698663, 429332013, 423965363, 418598713, 413232063, 407865413,
  402498763, 397132113, 391765463, 386398813, 381032163, 375665513, 370298863, 364932213, 359565563, 354198913,
  348832263, 343465613, 338098963, 332732313, 327365663, 321999013, 316632363, 311265713, 305899063, 300532413,
  295165763, 289799113, 284432463, 279065813, 273699163, 268332513, 262965863, 257599213, 252232563, 246865913,
  241499263, 236132613, 230765963, 225399313, 220032663, 214666013, 209299363, 203932713, 198566063, 193199413,
  187832763, 182466113, 177099463, 171732813, 166366163, 160999513, 155632863, 150266213, 144899563, 139532913,
  134166263, 128799613, 123432963, 118066313, 112699663, 107333013, 101966363, 96599713, 91233063, 85866413,
  80499763, 75133113, 69766463, 64399812, 59033161, 53666510, 48299859, 42933208, 37566557, 32199906,
  26833255, 21466604, 16099953, 10733302, 5366651, 0]

private def u130 : List Nat :=
[0, 136064409, 271406303, 406025673, 539922521, 673096860, 805548716, 937278124, 1068285132, 1198569796,
  1328132182, 1456972366, 1585090434, 1712486479, 1839160603, 1965112916, 2090343535, 2214852585, 2338640198, 2461706512,
  2584051672, 2705675829, 2826579138, 2946761760, 3066223861, 3184965611, 3302987186, 3420288761, 3536870519, 3652732649,
  3767875354, 3882298836, 3996003301, 4108988954, 4221256001, 4332804648, 4443635102, 4553747567, 4663142253, 4771819368,
  4879779118, 4987021706, 5093547333, 5199356197, 5304448493, 5408824412, 5512484141, 5615427863, 5717655756, 5819167994,
  5919964745, 6020046171, 6119412428, 6218063666, 6316000031, 6413221663, 6509728692, 6605521241, 6700599423, 6794963342,
  6888613095, 6981548764, 7073770425, 7165278141, 7256071963, 7346151931, 7435518073, 7524170403, 7612108922, 7699333618,
  7785844466, 7871641422, 7956724429, 8041093412, 8124748280, 8207688925, 8289915218, 8371427015, 8452224149, 8532306434,
  8611673663, 8690325607, 8768262015, 8845482611, 8921987095, 8997775141, 9072846397, 9147200484, 9220836993, 9293755486,
  9365955496, 9437436522, 9508198030, 9578239451, 9647560179, 9716159570, 9784036938, 9851191557, 9917622656, 9983329417,
  10048310975, 10112566413, 10176094760, 10238894988, 10300966008, 10362306665, 10422915738, 10482791930, 10541933867, 10600340090,
  10658009047, 10714939087, 10771128449, 10826575252, 10881277479, 10935232960, 10988439351, 11040894098, 11092599323, 11143557194,
  11193769759, 11243238905, 11291966564, 11339954632, 11387205688, 11433720950, 11479502245, 11524551362, 11568870053, 11612460033,
  11655322980, 11697460533, 11738874295, 11779565786, 11819536533, 11858788027, 11897321720, 11935139028, 11972241326, 12008629906,
  12044306069, 12079271077, 12113526155, 12147072487, 12179911171, 12212043315, 12243469989, 12274192222, 12304211004, 12333527286,
  12362141978, 12390055951, 12417269981, 12443784858, 12469601331, 12494720107, 12519141852, 12542867190, 12565897378, 12588234188,
  12609877986, 12630829207, 12651088128, 12670654980, 12689530069, 12707713536, 12725205477, 12742006671, 12758117114, 12773536754,
  12788265491, 12802303177, 12815649614, 12828304554, 12840267831, 12851539094, 12862117939, 12872003910, 12881196636, 12889695550,
  12897500030, 12904609542, 12911023347, 12916741092, 12921762066, 12926085345, 12929709943, 12932634811, 12934858835, 12936380995,
  12937200040, 12937314651, 12936723437, 12935424934, 12933417778, 12930700351, 12927270959, 12923127825, 12918269354, 12912693740,
  12906398686, 12899382226, 12891642205, 12883176199, 12873982001, 12864056960, 12853398716, 12842004355, 12829871150, 12816996173,
  12803376357, 12789008538, 12773889388, 12758015410, 12741382987, 12723988350, 12705827569, 12686896563, 12667191032, 12646706680,
  12625438817, 12603382545, 12580532745, 12556884064, 12532430894, 12507167365, 12481087318, 12454184292, 12426451495, 12397881869,
  12368467857, 12338201486, 12307074328, 12275077454, 12242201383, 12208436027, 12173770618, 12138193657, 12101692727, 12064254422,
  12025864191, 11986506138, 11946162776, 11904814663, 11862439956, 11819013745, 11774506332, 11729523271, 11684072484, 11638140592,
  11591708610, 11544784480, 11497365322, 11449541831, 11401139706, 11352239233, 11302837401, 11252931157, 11202517405, 11151593007,
  11100154782, 11048199503, 10995717996, 10942712848, 10889180690, 10835118106, 10780521628, 10725387736, 10669706669, 10613480999,
  10556707044, 10499381079, 10441499296, 10383051373, 10324039869, 10264460820, 10204310170, 10143583811, 10082277568, 10020387198,
  9957908384, 9894829812, 9831153956, 9766876277, 9701992156, 9636496893, 9570385707, 9503741504, 9436632662, 9368877842,
  9300486657, 9231438828, 9161728855, 9091366525, 9020330750, 8948615736, 8876310601, 8803314151, 8729620207, 8655222492,
  8580114568, 8504289880, 8427741750, 8350480476, 8272481896, 8193738888, 8114244136, 8034008194, 7953005383, 7871227913,
  7788686492, 7705354181, 7621280174, 7536417611, 7450738239, 7364233051, 7276892769, 7188707897, 7099689545, 7009806802,
  6919049386, 6827406757, 6734868034, 6641444529, 6547102227, 6451829273, 6355613478, 6258476584, 6160389441, 6061286666,
  5961208807, 5860129392, 5758011306, 5654880408, 5550676538, 5445435120, 5339081758, 5231637654, 5123074016, 5013370022,
  4902509761, 4790468960, 4677222142, 4562750409, 4447030127, 4330036797, 4211746694, 4092127507, 3971175200, 3848834442,
  3725073404, 3599858527, 3473154078, 3344921862, 3215122100, 3083711236, 2950643845, 2815870588, 2679350019, 2541010274,
  2400789554, 2258620832, 2114430585, 1968138124, 1819655023, 1668882722, 1515715659, 1360022740, 1201663001, 1040474338,
  876267167, 708818966, 537858075, 363052715, 183982421, 0]

private def c172_m0 : List Nat :=
[0, 113154842, 225717328, 337687060, 449063619, 559846567, 670035445, 779629772, 888629046, 997032742,
  1104840309, 1212051172, 1318664730, 1424680354, 1530097387, 1634915142, 1739132900, 1842749911, 1945765388, 2048178510,
  2149988415, 2251194202, 2351794926, 2451789596, 2551177172, 2649956561, 2748126613, 2845686116, 2942633790, 3038968281,
  3134688152, 3229791874, 3324277811, 3418144198, 3511392402, 3604023773, 3696039642, 3787441323, 3878230470, 3968408885,
  4057977812, 4146938477, 4235292063, 4323039760, 4410182740, 4496722159, 4582659154, 4667994818, 4752730253, 4836866543,
  4920404754, 5003345934, 5085691088, 5167441175, 5248597190, 5329160164, 5409131001, 5488510562, 5567299797, 5645499612,
  5723110921, 5800134761, 5876571952, 5952423271, 6027689502, 6102371469, 6176469921, 6249985587, 6322919178, 6395271387,
  6467042888, 6538234365, 6608846485, 6678879864, 6748335101, 6817212805, 6885513567, 6953238019, 7020386713, 7086960087,
  7152958623, 7218382783, 7283233553, 7347510901, 7411215261, 7474347047, 7536906654, 7598894455, 7660310804, 7721156034,
  7781430457, 7841134330, 7900267924, 7958831488, 8016825250, 8074249416, 8131104171, 8187389642, 8243105971, 8298253276,
  8352831654, 8406841178, 8460281862, 8513153734, 8565456799, 8617191038, 8668356409, 8718952845, 8768980255, 8818438524,
  8867327471, 8915646930, 8963396711, 9010576598, 9057186348, 9103225692, 9148694845, 9193594417, 9237923962, 9281683091,
  9324871299, 9367488054, 9409532882, 9451005189, 9491904352, 9532230270, 9571982252, 9611159577, 9649761491, 9687787208,
  9725235906, 9762106731, 9798398893, 9834111466, 9869243489, 9903793962, 9937761954, 9971146389, 10003946152, 10036160197,
  10067787328, 10098826640, 10129276963, 10159136968, 10188405282, 10217080485, 10245161111, 10272645767, 10299532888, 10325820858,
  10351508009, 10376592620, 10401073046, 10424947452, 10448213947, 10470870577, 10492915529, 10514346828, 10535162133, 10555359350,
  10574936244, 10593890377, 10612219476, 10629920930, 10646992350, 10663430928, 10679233996, 10694398733, 10708922213, 10722801435,
  10736033274, 10748614475, 10760541691, 10771811458, 10782420189, 10792364179, 10801639557, 10810242451, 10818168689, 10825413938,
  10831973695, 10837843274, 10843017795, 10847492174, 10851261103, 10854319039, 10856660186, 10858278538, 10859167706, 10859320978,
  10858731290, 10857391191, 10855292802, 10852427775, 10848787235, 10844361743, 10839141150, 10833114542, 10826270122, 10818595054,
  10810075275, 10800695210, 10790437426, 10779282105, 10767205407, 10754744344, 10741897211, 10728662278, 10715037804, 10701083627,
  10686826994, 10672173484, 10657121294, 10641664335, 10625805032, 10609541526, 10592871937, 10575794364, 10558302500, 10540398796,
  10522081292, 10503348005, 10484196934, 10464621534, 10444615174, 10424184898, 10403337832, 10382053364, 10360324636, 10338168196,
  10315577151, 10292554041, 10269120556, 10245240920, 10220907989, 10196124254, 10170897144, 10145214453, 10119073751, 10092472569,
  10065408430, 10037878815, 10009886277, 9981428268, 9952497034, 9923089919, 9893209511, 9862853121, 9832028669, 9800722774,
  9768916448, 9736617631, 9703823439, 9670624564, 9636846703, 9602570139, 9567791858, 9532508803, 9496717877, 9460415938,
  9423599801, 9386266236, 9348406066, 9310021874, 9271110289, 9231667890, 9191691207, 9151176716, 9110114652, 9068507583,
  9026351824, 8983643646, 8940379237, 8896548270, 8852153301, 8807190361, 8761655391, 8715544278, 8668852842, 8621576836,
  8573711938, 8525246830, 8476183980, 8426518845, 8376246801, 8325363143, 8273863085, 8221829527, 8169330842, 8116185685,
  8062403663, 8007964492, 7952862665, 7897107963, 7840679292, 7783570852, 7725871753, 7667480796, 7608391793, 7548598460,
  7488094354, 7426872910, 7364927444, 7302268245, 7238871143, 7174729008, 7109834515, 7044198210, 6977794403, 6910615295,
  6842671585, 6773936325, 6704458697, 6634191832, 6563107463, 6491196574, 6418449875, 6344857857, 6270431619, 6195140235,
  6118973411, 6041920592, 5963970884, 5885135583, 5805380659, 5724694240, 5643064121, 5560512026, 5477008786, 5392489000,
  5306993196, 5220494880, 5132956917, 5044405142, 4954779372, 4864115006, 4772337622, 4679468394, 4585478501, 4490347090,
  4394058219, 4296587580, 4197909660, 4098005523, 3996851494, 3894423030, 3790696360, 3685639125, 3579247235, 3471465302,
  3362261436, 3251602013, 3139451227, 3025770806, 2910520885, 2793657816, 2675136071, 2554906198, 2432926625, 2309125349,
  2183440412, 2055804607, 1926144208, 1794378289, 1660418149, 1524164902, 1385512596, 1244329659, 1100474530, 953784338,
  804068475, 651102987, 494614066, 334266351, 169632214, 0]

private def c172_out : List Nat :=
[0, 113154833, 225717311, 337687035, 449063586, 559846526, 670035396, 779629715, 888628982, 997032670,
  1104840230, 1212051086, 1318664637, 1424680254, 1530097280, 1634915027, 1739132778, 1842749781, 1945765251, 2048178366,
  2149988264, 2251194044, 2351794761, 2451789425, 2551176995, 2649956378, 2748126424, 2845685920, 2942633588, 3038968073,
  3134687938, 3229791654, 3324277585, 3418143966, 3511392164, 3604023529, 3696039392, 3787441067, 3878230208, 3968408618,
  4057977540, 4146938200, 4235291780, 4323039472, 4410182447, 4496721861, 4582658851, 4667994510, 4752729940, 4836866225,
  4920404431, 5003345607, 5085690756, 5167440838, 5248596848, 5329159817, 5409130650, 5488510207, 5567299438, 5645499249,
  5723110554, 5800134390, 5876571578, 5952422893, 6027689120, 6102371084, 6176469532, 6249985195, 6322918783, 6395270989,
  6467042487, 6538233961, 6608846078, 6678879454, 6748334688, 6817212389, 6885513148, 6953237597, 7020386289, 7086959661,
  7152958194, 7218382351, 7283233118, 7347510463, 7411214820, 7474346604, 7536906209, 7598894008, 7660310355, 7721155583,
  7781430004, 7841133875, 7900267467, 7958831029, 8016824789, 8074248953, 8131103706, 8187389175, 8243105502, 8298252805,
  8352831181, 8406840703, 8460281385, 8513153256, 8565456319, 8617190557, 8668355926, 8718952361, 8768979770, 8818438037,
  8867326982, 8915646440, 8963396220, 9010576106, 9057185855, 9103225198, 9148694350, 9193593922, 9237923466, 9281682594,
  9324870802, 9367487556, 9409532383, 9451004690, 9491903853, 9532229770, 9571981752, 9611159077, 9649760991, 9687786707,
  9725235405, 9762106230, 9798398392, 9834110965, 9869242988, 9903793461, 9937761453, 9971145888, 10003945651, 10036159696,
  10067786827, 10098826140, 10129276463, 10159136468, 10188404782, 10217079985, 10245160612, 10272645268, 10299532389, 10325820359,
  10351507511, 10376592123, 10401072550, 10424946957, 10448213452, 10470870083, 10492915036, 10514346336, 10535161642, 10555358860,
  10574935755, 10593889889, 10612218989, 10629920444, 10646991865, 10663430445, 10679233514, 10694398252, 10708921733, 10722800956,
  10736032796, 10748613998, 10760541216, 10771810985, 10782419717, 10792363709, 10801639089, 10810241985, 10818168225, 10825413476,
  10831973235, 10837842816, 10843017339, 10847491720, 10851260651, 10854318589, 10856659738, 10858278092, 10859167262, 10859320536,
  10858730850, 10857390753, 10855292366, 10852427341, 10848786803, 10844361313, 10839140722, 10833114116, 10826269699, 10818594634,
  10810074857, 10800694794, 10790437012, 10779281693, 10767204997, 10754743936, 10741896806, 10728661875, 10715037403, 10701083229,
  10686826599, 10672173091, 10657120903, 10641663947, 10625804647, 10609541144, 10592871557, 10575793987, 10558302126, 10540398424,
  10522080922, 10503347637, 10484196568, 10464621170, 10444614813, 10424184539, 10403337475, 10382053010, 10360324285, 10338167847,
  10315576805, 10292553697, 10269120214, 10245240580, 10220907651, 10196123919, 10170896811, 10145214122, 10119073422, 10092472243,
  10065408107, 10037878494, 10009885958, 9981427951, 9952496719, 9923089606, 9893209200, 9862852812, 9832028363, 9800722470,
  9768916147, 9736617332, 9703823142, 9670624269, 9636846410, 9602569849, 9567791570, 9532508518, 9496717594, 9460415657,
  9423599522, 9386265960, 9348405792, 9310021603, 9271110021, 9231667625, 9191690944, 9151176456, 9110114394, 9068507327,
  9026351571, 8983643395, 8940378988, 8896548023, 8852153056, 8807190119, 8761655151, 8715544040, 8668852607, 8621576603,
  8573711708, 8525246603, 8476183756, 8426518624, 8376246583, 8325362928, 8273862872, 8221829316, 8169330633, 8116185478,
  8062403459, 8007964290, 7952862465, 7897107765, 7840679096, 7783570658, 7725871561, 7667480606, 7608391605, 7548598275,
  7488094171, 7426872730, 7364927266, 7302268070, 7238870971, 7174728838, 7109834347, 7044198044, 6977794240, 6910615135,
  6842671428, 6773936170, 6704458545, 6634191683, 6563107317, 6491196430, 6418449733, 6344857718, 6270431482, 6195140101,
  6118973280, 6041920464, 5963970758, 5885135459, 5805380538, 5724694122, 5643064005, 5560511912, 5477008674, 5392488890,
  5306993088, 5220494775, 5132956814, 5044405042, 4954779275, 4864114911, 4772337530, 4679468305, 4585478415, 4490347006,
  4394058137, 4296587500, 4197909582, 4098005447, 3996851420, 3894422959, 3790696292, 3685639059, 3579247171, 3471465240,
  3362261377, 3251601956, 3139451173, 3025770754, 2910520835, 2793657768, 2675136025, 2554906155, 2432926585, 2309125311,
  2183440377, 2055804575, 1926144179, 1794378263, 1660418126, 1524164881, 1385512577, 1244329643, 1100474516, 953784326,
  804068465, 651102979, 494614060, 334266347, 169632212, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 375 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 245 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 69745398 70286060 1000000 tailC_130_1024 245 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 141745698016 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    141745698016 * 540662 ^ 40 ≤ 3 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 375, (runPrimalTours 375 130 1024 40 (gsInitList180 375)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 375) (b := 130) (epsP := 1024) (s_sub_b := 245) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 69745398) (bp := 70286060) (p := 540662) (q := 1000000)
    (D := 1000000000) (A := 141745698016) (B := 3) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 375 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 203) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 375 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 203) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 375 172 44000 16 u130 = c172_out := by
  have ha0 : runPrimalTours 375 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 375 172 44000 16 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 375 172 44000 t u130) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 375 172 44000 14 2 u130).trans
        ((congrArg (runPrimalTours 375 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 375 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 375 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 113154832 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 375 W14_D_FIN W14_EPS_172 (runCone 375 w14OuterCone c172_out) = 113154832 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 113154832 D24 (29144965 * 29144965) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 375 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 375 375 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 375 375 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 375, (gsSchedUQ24_180 375 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 375 w14OuterStages = (runPrimalTours 375 172 W14_EPS_172 16 (runPrimalTours 375 130 W14_EPS_PRE 40 (gsInitList180 375))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 375 w14OuterStages = (runPrimalTours 375 172 44000 16 (runPrimalTours 375 130 1024 40 (gsInitList180 375))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 375 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 375) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 375) (le_refl 375)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 375) (le_refl 375)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 113154832 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 375 W14_D_FIN W14_EPS_172
            (runCone 375 w14OuterCone (gsSchedUQ24_180 375 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 375 W14_D_FIN W14_EPS_172 (runCone 375 w14OuterCone c172_out) := hmono_n
      _ = 113154832 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((113154832 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((29144965 * 29144965 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
