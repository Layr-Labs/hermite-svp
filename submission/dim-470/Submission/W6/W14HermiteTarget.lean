import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 470` Hermite Multiplier (`gamma = 659167 / 10000 = 65.916700`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 171x6 -> 172x21` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `140539080` (`gamma_exact = 65.916644 <= 65.916700`).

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
def W14_GAMMA_NUM : Nat := 659167
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 171 6 W14_EPS_172
  , .primal 172 21 W14_EPS_172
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
[0, 1184641472, 2364231168, 3538769088, 4708255232, 5872689600, 7032072192, 8186403008, 9335682048, 10479909312,
  11619084800, 12753208512, 13882280448, 15006300608, 16125268992, 17239185600, 18348050432, 19451863488, 20550624768, 21644334272,
  22732992000, 23816597952, 24895152128, 25968654528, 27037105152, 28100504000, 29158851072, 30212146368, 31260389888, 32303581632,
  33341721600, 34374809792, 35402846208, 36425830848, 37443763712, 38456644800, 39464474112, 40467251648, 41464977408, 42457651392,
  43445273600, 44427844032, 45405362688, 46377829568, 47345244672, 48307608000, 49264919552, 50217179328, 51164387328, 52106543552,
  53043648000, 53975700672, 54902701568, 55824650688, 56741548032, 57653393600, 58560187392, 59461929408, 60358619648, 61250258112,
  62136844800, 63018379712, 63894862848, 64766294208, 65632673792, 66494001600, 67350277632, 68201501888, 69047674368, 69888795072,
  70724864000, 71555881152, 72381846528, 73202760128, 74018621952, 74829432000, 75635190272, 76435896768, 77231551488, 78022154432,
  78807705600, 79588204992, 80363652608, 81134048448, 81899392512, 82659684800, 83414925312, 84165114048, 84910251008, 85650336192,
  86385369600, 87115351232, 87840281088, 88560159168, 89274985472, 89984760000, 90689482752, 91389153728, 92083772928, 92773340352,
  93457856000, 94137319872, 94811731968, 95481092288, 96145400832, 96804657600, 97458862592, 98108015808, 98752117248, 99391166912,
  100025164800, 100654110912, 101278005248, 101896847808, 102510638592, 103119377600, 103723064832, 104321700288, 104915283968, 105503815872,
  106087296000, 106665724352, 107239100928, 107807425728, 108370698752, 108928920000, 109482089472, 110030207168, 110573273088, 111111287232,
  111644249600, 112172160192, 112695019008, 113212826048, 113725581312, 114233284800, 114735936512, 115233536448, 115726084608, 116213580992,
  116696025600, 117173418432, 117645759488, 118113048768, 118575286272, 119032472000, 119484605952, 119931688128, 120373718528, 120810697152,
  121242624000, 121669499072, 122091322368, 122508093888, 122919813632, 123326481600, 123728097792, 124124662208, 124516174848, 124902635712,
  125284044800, 125660402112, 126031707648, 126397961408, 126759163392, 127115313600, 127466412032, 127812458688, 128153453568, 128489396672,
  128820288000, 129146127552, 129466915328, 129782651328, 130093335552, 130398968000, 130699548672, 130995077568, 131285554688, 131570980032,
  131851353600, 132126675392, 132396945408, 132662163648, 132922330112, 133177444800, 133427507712, 133672518848, 133912478208, 134147385792,
  134377241600, 134602045632, 134821797888, 135036498368, 135246147072, 135450744000, 135650289152, 135844782528, 136034224128, 136218613952,
  136397952000, 136572238272, 136741472768, 136905655488, 137064786432, 137218865600, 137367892992, 137511868608, 137650792448, 137784664512,
  137913484800, 138037253312, 138155970048, 138269635008, 138378248192, 138481809600, 138580319232, 138673777088, 138762183168, 138845537472,
  138923840000, 138997090752, 139065289728, 139128436928, 139186532352, 139239576000, 139287567872, 139330507968, 139368396288, 139401232832,
  139429017600, 139451750592, 139469431808, 139482061248, 139489638912, 139492164800, 139489638912, 139482061248, 139469431808, 139451750592,
  139429017600, 139401232832, 139368396288, 139330507968, 139287567872, 139239576000, 139186532352, 139128436928, 139065289728, 138997090752,
  138923840000, 138845537472, 138762183168, 138673777088, 138580319232, 138481809600, 138378248192, 138269635008, 138155970048, 138037253312,
  137913484800, 137784664512, 137650792448, 137511868608, 137367892992, 137218865600, 137064786432, 136905655488, 136741472768, 136572238272,
  136397952000, 136218613952, 136034224128, 135844782528, 135650289152, 135450744000, 135246147072, 135036498368, 134821797888, 134602045632,
  134377241600, 134147385792, 133912478208, 133672518848, 133427507712, 133177444800, 132922330112, 132662163648, 132396945408, 132126675392,
  131851353600, 131570980032, 131285554688, 130995077568, 130699548672, 130398968000, 130093335552, 129782651328, 129466915328, 129146127552,
  128820288000, 128489396672, 128153453568, 127812458688, 127466412032, 127115313600, 126759163392, 126397961408, 126031707648, 125660402112,
  125284044800, 124902635712, 124516174848, 124124662208, 123728097792, 123326481600, 122919813632, 122508093888, 122091322368, 121669499072,
  121242624000, 120810697152, 120373718528, 119931688128, 119484605952, 119032472000, 118575286272, 118113048768, 117645759488, 117173418432,
  116696025600, 116213580992, 115726084608, 115233536448, 114735936512, 114233284800, 113725581312, 113212826048, 112695019008, 112172160192,
  111644249600, 111111287232, 110573273088, 110030207168, 109482089472, 108928920000, 108370698752, 107807425728, 107239100928, 106665724352,
  106087296000, 105503815872, 104915283968, 104321700288, 103723064832, 103119377600, 102510638592, 101896847808, 101278005248, 100654110912,
  100025164800, 99391166912, 98752117248, 98108015808, 97458862592, 96804657600, 96145400832, 95481092288, 94811731968, 94137319872,
  93457856000, 92773340352, 92083772928, 91389153728, 90689482752, 89984760000, 89274985472, 88560159168, 87840281088, 87115351232,
  86385369600, 85650336192, 84910251008, 84165114048, 83414925312, 82659684800, 81899392512, 81134048448, 80363652608, 79588204992,
  78807705600, 78022154432, 77231551488, 76435896768, 75635190272, 74829432000, 74018621952, 73202760128, 72381846528, 71555881152,
  70724864000, 69888795072, 69047674368, 68201501888, 67350277632, 66494001600, 65632673792, 64766294208, 63894862848, 63018379712,
  62136844800, 61250258112, 60358619648, 59461929408, 58560187392, 57653393600, 56741548032, 55824650688, 54902701568, 53975700672,
  53043648000, 52106543552, 51164387328, 50217179328, 49264919552, 48307608000, 47345244672, 46377829568, 45405362688, 44427844032,
  43445273600, 42457651392, 41464977408, 40467251648, 39464474112, 38456644800, 37443763712, 36425830848, 35402846208, 34374809792,
  33341721600, 32303581632, 31260389888, 30212146368, 29158851072, 28100504000, 27037105152, 25968654528, 24895152128, 23816597952,
  22732992000, 21644334272, 20550624768, 19451863488, 18348050432, 17239185600, 16125268992, 15006300608, 13882280448, 12753208512,
  11619084800, 10479909312, 9335682048, 8186403008, 7032072192, 5872689600, 4708255232, 3538769088, 2364231168, 1184641472,
  0]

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
[0, 169930911, 339141928, 507633066, 675404341, 842455770, 1008787372, 1174399168, 1339291180, 1503463431,
  1666915946, 1829648750, 1991661871, 2152955336, 2313529176, 2473383420, 2632518101, 2790933251, 2948628903, 3105605092,
  3261861854, 3417399224, 3572217239, 3726315937, 3879695356, 4032355534, 4184296511, 4335518326, 4486021018, 4635804627,
  4784869194, 4933214758, 5080841359, 5227749036, 5373937829, 5519407777, 5664158918, 5808191290, 5951504930, 6094099875,
  6235976159, 6377133817, 6517572882, 6657293385, 6796295356, 6934578823, 7072143813, 7208990351, 7345118459, 7480528157,
  7615219463, 7749192392, 7882446956, 8014983164, 8146801022, 8277900533, 8408281695, 8537944504, 8666888951, 8795115023,
  8922622702, 9049411965, 9175482784, 9300835126, 9425468953, 9549384219, 9672580874, 9795058860, 9916818112, 10037858558,
  10158180118, 10277782703, 10396666217, 10514830553, 10632275595, 10749001217, 10865007282, 10980293641, 11094860133, 11208706582,
  11321832801, 11434238585, 11545923714, 11656887949, 11767131071, 11876652877, 11985453183, 12093531820, 12200888636, 12307523494,
  12413436278, 12518626883, 12623095218, 12726841207, 12829864788, 12932165912, 13033744544, 13134600662, 13234734256, 13334145328,
  13432833891, 13530799971, 13628043603, 13724564835, 13820363723, 13915440333, 14009794741, 14103427033, 14196337302, 14288525650,
  14379992187, 14470737030, 14560760304, 14650062141, 14738642680, 14826502065, 14913640446, 15000057979, 15085754826, 15170731152,
  15254987127, 15338522925, 15421338724, 15503434706, 15584811060, 15665467989, 15745405696, 15824624385, 15903124262, 15980905533,
  16057968404, 16134313082, 16209939771, 16284848681, 16359040020, 16432513994, 16505270806, 16577310657, 16648633745, 16719240265,
  16789130408, 16858304361, 16926762307, 16994504424, 17061530886, 17127841861, 17193437511, 17258317992, 17322483455, 17385934045,
  17448669901, 17510691154, 17571997927, 17632590333, 17692468476, 17751632452, 17810082346, 17867818231, 17924840171, 17981148217,
  18036742410, 18091622777, 18145789332, 18199242075, 18251980995, 18304006067, 18355317247, 18405914478, 18455797686, 18504966778,
  18553421647, 18601162164, 18648188185, 18694499543, 18740096052, 18784977506, 18829143675, 18872594307, 18915329127, 18957347835,
  18998650105, 19039235585, 19079103896, 19118254629, 19156687346, 19194401580, 19231396830, 19267672563, 19303228209, 19338063162,
  19372176777, 19405568369, 19438237212, 19470182535, 19501403520, 19531899302, 19561668964, 19590711536, 19619025988, 19646611232,
  19673466114, 19699589411, 19724979827, 19749635988, 19773556435, 19796739616, 19819183880, 19840887467, 19861848494, 19882064945,
  19901534650, 19920255265, 19938224236, 19955443685, 19971915780, 19987642569, 20002625939, 20016867822, 20030370114, 20043135394,
  20055164881, 20066460400, 20077023741, 20086856657, 20095960861, 20104338032, 20111989809, 20118917795, 20125123510, 20130608481,
  20135374199, 20139422117, 20142753649, 20145370172, 20147272976, 20148463363, 20148942595, 20148711897, 20147772454, 20146125363,
  20143771732, 20140712630, 20136949087, 20132482093, 20127312599, 20121441515, 20114869712, 20107597967, 20099627069, 20090957766,
  20081590766, 20071526735, 20060766297, 20049310709, 20037161744, 20024319766, 20010785211, 19996558356, 19981639433, 19966028747,
  19949726439, 19932732604, 19915048022, 19896672689, 19877606553, 19857849514, 19837401424, 19816262085, 19794431249, 19771908750,
  19748694237, 19724787306, 19700187502, 19674894452, 19648907590, 19622226295, 19594850031, 19566778061, 19538010031, 19508545229,
  19478382732, 19447521555, 19415960648, 19383698897, 19350735281, 19317068551, 19282697386, 19247620396, 19211836118, 19175343186,
  19138139984, 19100224816, 19061595906, 19022251660, 18982190270, 18941409440, 18899907204, 18857681407, 18814729625, 18771049651,
  18726638834, 18681494814, 18635614678, 18588995697, 18541634944, 18493529352, 18444675757, 18395070831, 18344711077, 18293592879,
  18241712466, 18189065910, 18135649128, 18081457822, 18026487694, 17970734055, 17914192007, 17856856432, 17798721975, 17739783029,
  17680033725, 17619467903, 17558079101, 17495860528, 17432805126, 17368905339, 17304153192, 17238540258, 17172057608, 17104695761,
  17036444629, 16967293444, 16897230708, 16826244003, 16754319922, 16681443915, 16607600086, 16532770948, 16456937060, 16380076578,
  16302164591, 16223171402, 16143702565, 16063766002, 15983348334, 15902430577, 15821020672, 15739115738, 15656806471, 15573918570,
  15490532322, 15406644714, 15322252694, 15237353166, 15151942993, 15066018992, 14979577938, 14892610655, 14805119731, 14717101797,
  14628553437, 14539471183, 14449851516, 14359684673, 14268973227, 14177713497, 14085901757, 13993534198, 13900600499, 13807103219,
  13713038394, 13618401969, 13523189835, 13427397816, 13331021670, 13234057080, 13136492732, 13038331100, 12939567645, 12840197748,
  12740216709, 12639619747, 12538489768, 12436895150, 12334654555, 12231777595, 12128243991, 12024048242, 11919200136, 11813678585,
  11707477796, 11600686885, 11493204660, 11385024940, 11276141449, 11166547749, 11056237285, 10945203380, 10833456331, 10720971975,
  10607743191, 10493762663, 10379040946, 10263552359, 10147289113, 10030261916, 9912443830, 9793884048, 9674535711, 9554370563,
  9433379599, 9311553541, 9188882893, 9065378765, 8941010246, 8815767054, 8689638649, 8562614150, 8434704869, 8305876792,
  8176118062, 8045416491, 7913793821, 7781220902, 7647632351, 7513068716, 7377503525, 7240899663, 7103282989, 6964593343,
  6824866149, 6684027012, 6542097132, 6399047719, 6254857949, 6109511912, 5962985335, 5815252741, 5666295232, 5516089174,
  5364610068, 5211834189, 5057729226, 4902291143, 4745464609, 4587217795, 4427517143, 4266326918, 4103608927, 3939323389,
  3773426749, 3605873582, 3436614549, 3265608204, 3092782683, 2918076188, 2741421690, 2562745667, 2381967430, 2198998554,
  2013740477, 1826087639, 1635908945, 1443063430, 1247388992, 1048696045, 846762068, 641315401, 432024266, 218468196,
  0]

private def eVec130 : List Nat :=
[0, 10182286, 20323289, 30422688, 40480167, 50495414, 60468117, 70397970, 80284672, 90127921,
  99927422, 109682881, 119394010, 129060521, 138682133, 148258564, 157789541, 167274788, 176714038, 186107023,
  195453481, 204753152, 214005780, 223211112, 232368897, 241478890, 250540848, 259554529, 268519698, 277436121,
  286303567, 295121809, 303890624, 312609791, 321279091, 329898311, 338467240, 346985668, 355453392, 363870209,
  372235920, 380550329, 388813245, 397024476, 405183838, 413291145, 421346219, 429348880, 437298955, 445196272,
  453040663, 460831962, 468570006, 476254635, 483885693, 491463026, 498986482, 506455913, 513871175, 521232124,
  528538621, 535790529, 542987713, 550130043, 557217390, 564249628, 571226634, 578148287, 585014470, 591825068,
  598579968, 605279061, 611922240, 618509400, 625040439, 631515258, 637933760, 644295852, 650601442, 656850440,
  663042759, 669178317, 675257031, 681278822, 687243616, 693151342, 699001934, 704795332, 710531479, 716210322,
  721831813, 727395906, 732902563, 738351746, 743743424, 749077568, 754354153, 759573160, 764734570, 769838370,
  774884551, 779873107, 784804035, 789677335, 794493012, 799251073, 803951529, 808594395, 813179686, 817707425,
  822177634, 826590339, 830945571, 835243362, 839483747, 843666764, 847792454, 851860862, 855872033, 859826018,
  863722866, 867562635, 871345379, 875071158, 878740035, 882352074, 885907341, 889405906, 892847839, 896233215,
  899562109, 902834600, 906050767, 909210692, 912314460, 915362158, 918353873, 921289696, 924169719, 926994037,
  929762744, 932475940, 935133723, 937736195, 940283459, 942775619, 945212782, 947595057, 949922552, 952195378,
  954413650, 956577479, 958686984, 960742279, 962743485, 964690720, 966584106, 968423767, 970209824, 971942405,
  973621634, 975247641, 976820552, 978340500, 979807614, 981222027, 982583873, 983893285, 985150399, 986355352,
  987508281, 988609324, 989658622, 990656313, 991602540, 992497444, 993341169, 994133858, 994875656, 995566708,
  996207161, 996797161, 997336855, 997826394, 998265924, 998655597, 998995563, 999285972, 999526976, 999718728,
  999861380, 999955086, 1000000000, 999996276, 999944069, 999843535, 999694829, 999498108, 999253529, 998961249,
  998621426, 998234218, 997799783, 997318281, 996789870, 996214710, 995592960, 994924782, 994210335, 993449780,
  992643278, 991790991, 990893079, 989949894, 988961785, 987929095, 986852170, 985731348, 984566967, 983359364,
  982108869, 980815813, 979480524, 978103325, 976684541, 975224489, 973723489, 972181855, 970599899, 968977932,
  967316261, 965615192, 963875028, 962096070, 960278616, 958422962, 956529402, 954598227, 952629728, 950624190,
  948581900, 946503139, 944388189, 942237327, 940050830, 937828972, 935572025, 933280259, 930953941, 928593338,
  926198714, 923770329, 921308444, 918813316, 916285202, 913724354, 911131025, 908505464, 905847920, 903158638,
  900437862, 897685836, 894902798, 892088989, 889244644, 886369998, 883465284, 880530735, 877566578, 874573043,
  871550354, 868498737, 865418413, 862309604, 859172529, 856007405, 852814448, 849593871, 846345888, 843070710,
  839768544, 836439600, 833084083, 829702198, 826294146, 822860130, 819400350, 815915003, 812404286, 808868394,
  805307521, 801721859, 798111600, 794476931, 790818040, 787135115, 783428340, 779697899, 775943972, 772166742,
  768366388, 764543086, 760697015, 756828348, 752937260, 749023923, 745088509, 741131187, 737152125, 733151492,
  729129452, 725086171, 721021812, 716936536, 712830506, 708703881, 704556818, 700389476, 696202010, 691994575,
  687767324, 683520411, 679253986, 674968200, 670663201, 666339137, 661996154, 657634400, 653254016, 648855148,
  644437937, 640002525, 635549051, 631077654, 626588472, 622081642, 617557300, 613015580, 608456616, 603880541,
  599287486, 594677583, 590067680, 585457777, 580847874, 576237971, 571628068, 567018165, 562408262, 557798359,
  553188456, 548578553, 543968650, 539358747, 534748844, 530138941, 525529038, 520919135, 516309232, 511699329,
  507089426, 502479523, 497869620, 493259717, 488649814, 484039911, 479430008, 474820105, 470210202, 465600299,
  460990396, 456380493, 451770590, 447160687, 442550784, 437940880, 433330976, 428721072, 424111168, 419501264,
  414891360, 410281456, 405671552, 401061648, 396451744, 391841840, 387231936, 382622032, 378012128, 373402224,
  368792320, 364182416, 359572512, 354962608, 350352704, 345742800, 341132896, 336522992, 331913088, 327303184,
  322693280, 318083376, 313473472, 308863568, 304253664, 299643760, 295033856, 290423952, 285814048, 281204144,
  276594240, 271984336, 267374432, 262764528, 258154624, 253544720, 248934816, 244324912, 239715008, 235105104,
  230495200, 225885296, 221275392, 216665488, 212055584, 207445680, 202835776, 198225872, 193615968, 189006064,
  184396160, 179786256, 175176352, 170566448, 165956544, 161346640, 156736736, 152126832, 147516928, 142907024,
  138297120, 133687216, 129077312, 124467408, 119857504, 115247600, 110637696, 106027792, 101417888, 96807984,
  92198080, 87588176, 82978272, 78368368, 73758464, 69148560, 64538656, 59928752, 55318848, 50708944,
  46099040, 41489136, 36879232, 32269328, 27659424, 23049520, 18439616, 13829712, 9219808, 4609904,
  0]

private def u130 : List Nat :=
[0, 169930912, 339141929, 507633067, 675404342, 842455771, 1008787374, 1174399170, 1339291182, 1503463433,
  1666915948, 1829648753, 1991661874, 2152955339, 2313529179, 2473383423, 2632518104, 2790933255, 2948628907, 3105605096,
  3261861858, 3417399228, 3572217244, 3726315942, 3879695361, 4032355539, 4184296516, 4335518331, 4486021024, 4635804633,
  4784869200, 4933214764, 5080841365, 5227749042, 5373937836, 5519407784, 5664158925, 5808191297, 5951504937, 6094099882,
  6235976167, 6377133825, 6517572890, 6657293393, 6796295364, 6934578831, 7072143822, 7208990360, 7345118468, 7480528166,
  7615219472, 7749192401, 7882446965, 8014983174, 8146801032, 8277900543, 8408281705, 8537944514, 8666888961, 8795115033,
  8922622713, 9049411976, 9175482795, 9300835137, 9425468964, 9549384230, 9672580885, 9795058871, 9916818124, 10037858570,
  10158180130, 10277782715, 10396666229, 10514830565, 10632275607, 10749001229, 10865007295, 10980293654, 11094860146, 11208706595,
  11321832814, 11434238598, 11545923727, 11656887962, 11767131085, 11876652891, 11985453197, 12093531834, 12200888650, 12307523508,
  12413436292, 12518626897, 12623095232, 12726841222, 12829864803, 12932165927, 13033744559, 13134600677, 13234734271, 13334145343,
  13432833906, 13530799986, 13628043618, 13724564851, 13820363739, 13915440349, 14009794757, 14103427049, 14196337318, 14288525666,
  14379992203, 14470737046, 14560760320, 14650062157, 14738642696, 14826502082, 14913640463, 15000057996, 15085754843, 15170731169,
  15254987144, 15338522942, 15421338741, 15503434723, 15584811077, 15665468006, 15745405713, 15824624402, 15903124279, 15980905551,
  16057968422, 16134313100, 16209939789, 16284848699, 16359040038, 16432514012, 16505270824, 16577310675, 16648633763, 16719240283,
  16789130426, 16858304379, 16926762325, 16994504442, 17061530904, 17127841879, 17193437529, 17258318011, 17322483474, 17385934064,
  17448669920, 17510691173, 17571997946, 17632590352, 17692468495, 17751632471, 17810082365, 17867818250, 17924840190, 17981148236,
  18036742429, 18091622796, 18145789351, 18199242094, 18251981014, 18304006086, 18355317266, 18405914497, 18455797705, 18504966797,
  18553421666, 18601162183, 18648188204, 18694499562, 18740096071, 18784977525, 18829143694, 18872594326, 18915329146, 18957347854,
  18998650124, 19039235604, 19079103915, 19118254648, 19156687365, 19194401599, 19231396849, 19267672582, 19303228228, 19338063181,
  19372176796, 19405568388, 19438237231, 19470182554, 19501403539, 19531899321, 19561668983, 19590711555, 19619026007, 19646611251,
  19673466133, 19699589430, 19724979846, 19749636007, 19773556454, 19796739635, 19819183899, 19840887486, 19861848513, 19882064964,
  19901534669, 19920255284, 19938224255, 19955443704, 19971915799, 19987642588, 20002625958, 20016867841, 20030370133, 20043135413,
  20055164900, 20066460419, 20077023760, 20086856676, 20095960880, 20104338051, 20111989828, 20118917814, 20125123529, 20130608500,
  20135374218, 20139422136, 20142753668, 20145370191, 20147272995, 20148463382, 20148942614, 20148711916, 20147772473, 20146125382,
  20143771751, 20140712648, 20136949105, 20132482111, 20127312617, 20121441533, 20114869730, 20107597985, 20099627087, 20090957784,
  20081590784, 20071526753, 20060766315, 20049310727, 20037161762, 20024319784, 20010785229, 19996558374, 19981639451, 19966028765,
  19949726457, 19932732622, 19915048040, 19896672706, 19877606570, 19857849531, 19837401441, 19816262102, 19794431266, 19771908767,
  19748694254, 19724787323, 19700187519, 19674894469, 19648907607, 19622226312, 19594850048, 19566778078, 19538010048, 19508545246,
  19478382748, 19447521571, 19415960664, 19383698913, 19350735297, 19317068567, 19282697402, 19247620412, 19211836134, 19175343202,
  19138140000, 19100224832, 19061595922, 19022251676, 18982190286, 18941409455, 18899907219, 18857681422, 18814729640, 18771049666,
  18726638849, 18681494829, 18635614693, 18588995712, 18541634959, 18493529367, 18444675772, 18395070846, 18344711092, 18293592893,
  18241712480, 18189065924, 18135649142, 18081457836, 18026487708, 17970734069, 17914192021, 17856856446, 17798721989, 17739783043,
  17680033739, 17619467916, 17558079114, 17495860541, 17432805139, 17368905352, 17304153205, 17238540271, 17172057621, 17104695774,
  17036444642, 16967293457, 16897230721, 16826244015, 16754319934, 16681443927, 16607600098, 16532770960, 16456937072, 16380076590,
  16302164603, 16223171414, 16143702577, 16063766014, 15983348346, 15902430588, 15821020683, 15739115749, 15656806482, 15573918581,
  15490532333, 15406644725, 15322252705, 15237353177, 15151943004, 15066019003, 14979577948, 14892610665, 14805119741, 14717101807,
  14628553447, 14539471193, 14449851526, 14359684683, 14268973237, 14177713507, 14085901767, 13993534208, 13900600508, 13807103228,
  13713038403, 13618401978, 13523189844, 13427397825, 13331021679, 13234057089, 13136492741, 13038331109, 12939567654, 12840197756,
  12740216717, 12639619755, 12538489776, 12436895158, 12334654563, 12231777603, 12128243999, 12024048250, 11919200144, 11813678593,
  11707477804, 11600686892, 11493204667, 11385024947, 11276141456, 11166547756, 11056237292, 10945203387, 10833456338, 10720971982,
  10607743198, 10493762670, 10379040952, 10263552365, 10147289119, 10030261922, 9912443836, 9793884054, 9674535717, 9554370569,
  9433379605, 9311553547, 9188882899, 9065378770, 8941010251, 8815767059, 8689638654, 8562614155, 8434704874, 8305876797,
  8176118067, 8045416496, 7913793826, 7781220907, 7647632356, 7513068720, 7377503529, 7240899667, 7103282993, 6964593347,
  6824866153, 6684027016, 6542097136, 6399047723, 6254857953, 6109511916, 5962985338, 5815252744, 5666295235, 5516089177,
  5364610071, 5211834192, 5057729229, 4902291146, 4745464612, 4587217798, 4427517146, 4266326921, 4103608929, 3939323391,
  3773426751, 3605873584, 3436614551, 3265608206, 3092782685, 2918076190, 2741421692, 2562745669, 2381967432, 2198998555,
  2013740478, 1826087640, 1635908946, 1443063431, 1247388993, 1048696046, 846762069, 641315402, 432024267, 218468197,
  0]

private def c171_out : List Nat :=
[0, 141903331, 283206701, 423910190, 564013883, 703517866, 842422229, 980727063, 1118432465, 1255538532,
  1392045363, 1527953059, 1663261723, 1797971461, 1932082380, 2065594589, 2198508197, 2330823316, 2462540059, 2593658539,
  2724178871, 2854101171, 2983425555, 3112152139, 3240281041, 3367812378, 3494746267, 3621082826, 3746822173, 3871964424,
  3996509696, 4120458105, 4243809767, 4366564796, 4488723306, 4610285410, 4731251220, 4851620845, 4971394394, 5090571973,
  5209153688, 5327139641, 5444529937, 5561324683, 5677523983, 5793127939, 5908136649, 6022550208, 6136368708, 6249592238,
  6362220881, 6474254720, 6585693835, 6696538300, 6806788185, 6916443555, 7025504470, 7133970986, 7241843152, 7349121014,
  7455804611, 7561893976, 7667389137, 7772290115, 7876596926, 7980309578, 8083428075, 8185952413, 8287882583, 8389218567,
  8489960342, 8590107874, 8689661123, 8788620040, 8886984567, 8984754639, 9081930179, 9178511103, 9274497318, 9369888719,
  9464685192, 9558886612, 9652492845, 9745503745, 9837919155, 9929738906, 10020962817, 10111590693, 10201622329, 10291057505,
  10379895988, 10468137531, 10555781872, 10642828735, 10729277828, 10815128844, 10900381458, 10985035330, 11069090102, 11152545397,
  11235400819, 11317655955, 11399310370, 11480363609, 11560815196, 11640664632, 11719911395, 11798554938, 11876594690, 11954030052,
  12030860399, 12107085077, 12182703401, 12257714656, 12332118092, 12405912926, 12479098338, 12551673468, 12623637416, 12694989238,
  12765727944, 12835852493, 12905361793, 12974254692, 13042529976, 13110186364, 13177222499, 13243636941, 13309428156, 13374594503,
  13439134209, 13503048682, 13566339310, 13629007463, 13691054853, 13752483342, 13813294228, 13873488791, 13933068269, 13992033905,
  14050386926, 14108128539, 14165259934, 14221782257, 14277696661, 14333004282, 14387706236, 14441803622, 14495297494, 14548188861,
  14600478768, 14652168294, 14703258393, 14753749972, 14803644030, 14852941519, 14901643402, 14949750762, 14997264466, 15044185335,
  15090514200, 15136251930, 15181399318, 15225957138, 15269926144, 15313307073, 15356100642, 15398307578, 15439928590, 15480964336,
  15521415457, 15561282604, 15600566408, 15639267543, 15677386601, 15714924060, 15751880441, 15788256245, 15824052500, 15859269210,
  15893906848, 15927965866, 15961446696, 15994349749, 16026675415, 16058424064, 16089596045, 16120191650, 16150211186, 16179654937,
  16208523166, 16236816114, 16264534000, 16291676986, 16318245246, 16344238932, 16369658174, 16394503078, 16418773690, 16442470070,
  16465592254, 16488140256, 16510114063, 16531513640, 16552338927, 16572589838, 16592266222, 16611367943, 16629894840, 16647846725,
  16665223384, 16682024576, 16698250547, 16713901940, 16728978335, 16743479371, 16757404569, 16770753421, 16783525480, 16795720177,
  16807336914, 16818375616, 16828835618, 16838716221, 16848016696, 16856736278, 16864874169, 16872429537, 16879401614, 16885789497,
  16891592245, 16896808880, 16901438491, 16905480023, 16908932381, 16911794539, 16914065320, 16915743841, 16916828950, 16917319336,
  16917213644, 16916510472, 16915208370, 16913305963, 16910801701, 16907693985, 16903981163, 16899661528, 16894733450, 16889195109,
  16883044627, 16876280065, 16868899622, 16860901337, 16852282879, 16843042167, 16833176977, 16822684882, 16811563618, 16799810585,
  16787423403, 16774399272, 16760735532, 16746429369, 16731477865, 16715878025, 16699626729, 16682720727, 16665156677, 16646931118,
  16628040466, 16608481018, 16588248904, 16567340252, 16545750890, 16523476484, 16500512528, 16476854332, 16452497012, 16427435477,
  16401664412, 16375178266, 16347971233, 16320037295, 16291370051, 16261962773, 16231808380, 16200899402, 16169227938, 16136785616,
  16103563533, 16069552220, 16034741494, 15999120402, 15962677105, 15925398716, 15887271115, 15848278664, 15808403854, 15767626779,
  15725923486, 15683834123, 15641356959, 15598490254, 15555293847, 15511794984, 15467899244, 15423604824, 15378905635, 15333804102,
  15288298366, 15242386547, 15196066744, 15149332650, 15102186716, 15054626981, 15006651464, 14958258163, 14909440532, 14860191942,
  14810519435, 14760430138, 14709903440, 14658932482, 14607533811, 14555700536, 14503435196, 14450759481, 14397637614, 14344062452,
  14290036487, 14235567146, 14180642224, 14125259292, 14069415880, 14013109511, 13956337665, 13899102897, 13841402657, 13783229192,
  13724579846, 13665457207, 13605858587, 13545791905, 13485243780, 13424195224, 13362654177, 13300617754, 13238176649, 13175156558,
  13111637764, 13047617252, 12983091967, 12918058810, 12852514640, 12786456272, 12719880477, 12652778077, 12585151655, 12516997840,
  12448313211, 12379094298, 12309337577, 12239033283, 12168183984, 12096785995, 12024835587, 11952328947, 11879255750, 11805618551,
  11731413381, 11656636181, 11581282838, 11505349172, 11428830935, 11351723807, 11274016469, 11195711389, 11116804024, 11037289750,
  10957163862, 10876421573, 10795145785, 10713404869, 10631017482, 10547993230, 10464311828, 10379967771, 10294970839, 10209299938,
  10122949268, 10036007939, 9948374751, 9860043517, 9771007954, 9681261617, 9590797943, 9499610247, 9407708818, 9315069486,
  9221685121, 9127548398, 9032669862, 8937023825, 8840602487, 8743416547, 8645439057, 8546719199, 8447210104, 8346883505,
  8245730386, 8143741457, 8040907209, 7937238740, 7832705126, 7727296072, 7621001023, 7513809085, 7405731554, 7296734400,
  7186805751, 7075933401, 6964139075, 6851393605, 6737631588, 6622893554, 6507153008, 6390372814, 6272578809, 6153710809,
  6033804213, 5912784599, 5790673141, 5667441018, 5543067377, 5417536276, 5290823407, 5162903256, 5033756889, 4903360630,
  4771689936, 4638721036, 4504421571, 4368787451, 4231763288, 4093317192, 3953415539, 3812022523, 3669099872, 3524607721,
  3378502422, 3230738446, 3081266343, 2930044540, 2777001033, 2622073866, 2465195831, 2306293202, 2145285053, 1982082683,
  1816587206, 1648692670, 1478267503, 1305170144, 1129237722, 950279628, 768071910, 582340758, 392750812, 198874444,
  0]

private def c172_m0 : List Nat :=
[0, 140539191, 280485519, 419839087, 558599998, 696768359, 834344282, 971327876, 1107719255, 1243518532,
  1378725824, 1513341247, 1647364921, 1780796965, 1913637500, 2045886648, 2177544532, 2308611276, 2439087003, 2568971838,
  2698265906, 2826969332, 2955082240, 3082604756, 3209537005, 3335879111, 3461631197, 3586793387, 3711365804, 3835348570,
  3958741805, 4081545629, 4203760161, 4325385517, 4446421814, 4566869164, 4686727680, 4805997473, 4924678650, 5042771317,
  5160275580, 5277191549, 5393519330, 5509259027, 5624410739, 5738974562, 5852950589, 5966338909, 6079139607, 6191352766,
  6302978465, 6414016779, 6524467778, 6634331525, 6743608081, 6852297500, 6960399830, 7067915116, 7174843395, 7281184699,
  7386939054, 7492106480, 7596686990, 7700680591, 7804087283, 7906907060, 8009139911, 8110785816, 8211844747, 8312316668,
  8412201536, 8511499298, 8610209894, 8708333255, 8805869301, 8902817944, 8999179086, 9094952620, 9190138427, 9284736379,
  9378746337, 9472168153, 9565001664, 9657246697, 9748903067, 9839970575, 9930449012, 10020338153, 10109637761, 10198347584,
  10286467357, 10373996799, 10460935614, 10547283490, 10633040098, 10718205094, 10802778115, 10886758780, 10970146690, 11052941427,
  11135142552, 11216749606, 11297762109, 11378179559, 11458001430, 11537227171, 11615856208, 11693887939, 11771321736, 11848156941,
  11924392867, 12000028796, 12075063977, 12149497624, 12223328915, 12296556989, 12369180944, 12441199836, 12512612673, 12583418416,
  12653615971, 12723204188, 12792181855, 12860547693, 12928300348, 12995438382, 13061960267, 13127864366, 13193148914, 13257815279,
  13321864810, 13385298839, 13448118679, 13510325984, 13571922557, 13632909642, 13693288464, 13753060206, 13812226059, 13870787195,
  13928744769, 13986099918, 14042853736, 14099007325, 14154561768, 14209518132, 14263877464, 14317640769, 14370809007, 14423383172,
  14475364296, 14526753283, 14577550993, 14627758377, 14677376340, 14726405797, 14774847784, 14822703122, 14869972587, 14916656964,
  14962757077, 15008273674, 15053207485, 15097559221, 15141329574, 15184519218, 15227128838, 15269159100, 15310610621, 15351484000,
  15391779845, 15431498747, 15470641340, 15509208174, 15547199688, 15584616363, 15621458661, 15657727569, 15693423055, 15728545552,
  15763095475, 15797073219, 15830479157, 15863313642, 15895577008, 15927269566, 15958391574, 15988943302, 16018925000, 16048336895,
  16077179194, 16105452082, 16133155686, 16160290147, 16186855583, 16212852092, 16238279747, 16263138562, 16287428564, 16311149759,
  16334302128, 16356885628, 16378900193, 16400345731, 16421222128, 16441529202, 16461266789, 16480434698, 16499032712, 16517060589,
  16534518059, 16551405338, 16567723036, 16583470706, 16598647960, 16613254293, 16627289172, 16640752123, 16653642554, 16665959840,
  16677703880, 16688873985, 16699469432, 16709489468, 16718933306, 16727800125, 16736089071, 16743799354, 16750930048, 16757480191,
  16763448784, 16768834895, 16773637449, 16777855331, 16781487495, 16784532744, 16786990174, 16788858614, 16790136736, 16790823167,
  16790916487, 16790415230, 16789318002, 16787623239, 16785329325, 16782434592, 16778937318, 16774835859, 16770128380, 16764812989,
  16758887733, 16752350799, 16745200212, 16737433630, 16729048960, 16720043967, 16710416213, 16700163424, 16689282990, 16677772522,
  16665629212, 16652850391, 16639433239, 16625374830, 16610672162, 16595322111, 16579321422, 16562666748, 16545354625, 16527381465,
  16508743564, 16489437051, 16469458054, 16448802401, 16427465758, 16405443623, 16382731310, 16359323939, 16335216425, 16310403461,
  16284879504, 16258638757, 16231675215, 16203982489, 16175553867, 16146382285, 16116460291, 16085780008, 16054333086, 16022110651,
  15989103264, 15955300775, 15920692271, 15885265955, 15849008991, 15811907315, 15773945353, 15735105672, 15695368454, 15654709858,
  15613666898, 15572237868, 15530421037, 15488214665, 15445678591, 15402840061, 15359604654, 15315970567, 15271931711, 15227490511,
  15182645108, 15137393622, 15091734152, 15045660391, 14999174790, 14952275388, 14904960204, 14857227236, 14809069938, 14760481681,
  14711469507, 14662040543, 14612174178, 14561863553, 14511125215, 14459952273, 14408347266, 14356331883, 14303870349, 14250955520,
  14197589888, 14143780880, 14089516291, 14034793691, 13979610612, 13923964576, 13867853063, 13811278628, 13754238721, 13696725589,
  13638736576, 13580274270, 13521335983, 13461929634, 13402041842, 13341653619, 13280772905, 13219396815, 13157616043, 13095256285,
  13032397824, 12969037645, 12905172693, 12840799869, 12775916032, 12710517997, 12644602535, 12578160467, 12511194378, 12443700896,
  12375676600, 12307118020, 12238021632, 12168377670, 12098188704, 12027451048, 11956160973, 11884314666, 11811901802, 11738924936,
  11665380099, 11591263232, 11516570222, 11441296889, 11365438985, 11288992190, 11211945185, 11134300438, 11056053406, 10977199465,
  10897733910, 10817651954, 10737036498, 10655955915, 10574228861, 10491864942, 10408843873, 10325160148, 10240823549, 10155812980,
  10070122642, 9983841645, 9896868790, 9809197889, 9720822659, 9631736655, 9541933314, 9451405951, 9360164855, 9268185856,
  9175461824, 9081985433, 8987767230, 8892781526, 8797020521, 8700494914, 8603177757, 8505118232, 8406269470, 8306603204,
  8206110417, 8104781821, 8002607906, 7899599770, 7795726489, 7690977768, 7585343052, 7478811447, 7371394249, 7263057428,
  7153789112, 7043577095, 6932443102, 6820357965, 6707256281, 6593178579, 6478098366, 6361978505, 6244844833, 6126637166,
  6007390903, 5887031622, 5765580497, 5643008707, 5519295399, 5394424630, 5268372093, 5141112275, 5012626240, 4882890313,
  4751879952, 4619571385, 4485932252, 4350958464, 4214594634, 4076808871, 3937567551, 3796834868, 3654572550, 3510740731,
  3365295764, 3218192121, 3069380351, 2918818881, 2766435707, 2612168873, 2455951171, 2297708875, 2137361059, 1974819022,
  1809983877, 1642749674, 1472984840, 1300547813, 1125275724, 946977963, 765430578, 580359759, 391430146, 198214111,
  0]

private def c172_out : List Nat :=
[0, 140539081, 280485300, 419838759, 558599563, 696767817, 834343633, 971327122, 1107718395, 1243517568,
  1378724756, 1513340076, 1647363647, 1780795589, 1913636023, 2045885071, 2177542855, 2308609499, 2439085127, 2568969864,
  2698263834, 2826967162, 2955079974, 3082602394, 3209534547, 3335876558, 3461628550, 3586790647, 3711362971, 3835345645,
  3958738789, 4081542522, 4203756964, 4325382231, 4446418439, 4566865701, 4686724130, 4805993836, 4924674926, 5042767507,
  5160271685, 5277187570, 5393515268, 5509254882, 5624406512, 5738970254, 5852946200, 5966334440, 6079135058, 6191348138,
  6302973759, 6414011995, 6524462916, 6634326587, 6743603067, 6852292410, 6960394666, 7067909878, 7174838084, 7281179316,
  7386933599, 7492100954, 7596681393, 7700674924, 7804081547, 7906901256, 8009134039, 8110779876, 8211838740, 8312310595,
  8412195397, 8511493095, 8610203627, 8708326924, 8805862907, 8902811488, 8999172569, 9094946042, 9190131789, 9284729682,
  9378739582, 9472161340, 9564994793, 9657239769, 9748896083, 9839963536, 9930441918, 10020331005, 10109630560, 10198340331,
  10286460052, 10373989442, 10460928206, 10547276031, 10633032590, 10718197537, 10802770510, 10886751128, 10970138991, 11052933682,
  11135134761, 11216741770, 11297754229, 11378171635, 11457993463, 11537219162, 11615848157, 11693879847, 11771313604, 11848148769,
  11924384656, 12000020547, 12075055690, 12149489300, 12223320554, 12296548592, 12369172512, 12441191369, 12512604172, 12583409881,
  12653607403, 12723195588, 12792173224, 12860539031, 12928291655, 12995429660, 13061951516, 13127855587, 13193140108, 13257806446,
  13321855950, 13385289953, 13448109768, 13510317049, 13571913598, 13632900660, 13693279459, 13753051179, 13812217010, 13870778125,
  13928735679, 13986090808, 14042844607, 14098998177, 14154552602, 14209508948, 14263868263, 14317631552, 14370799774, 14423373924,
  14475355033, 14526744006, 14577541702, 14627749073, 14677367023, 14726396468, 14774838443, 14822693770, 14869963225, 14916647592,
  14962747696, 15008264284, 15053198086, 15097549814, 15141320160, 15184509797, 15227119411, 15269149667, 15310601183, 15351474557,
  15391770398, 15431489296, 15470631885, 15509198716, 15547190227, 15584606900, 15621449197, 15657718104, 15693413589, 15728536086,
  15763086010, 15797063754, 15830469693, 15863304180, 15895567548, 15927260109, 15958382120, 15988933852, 16018915554, 16048327453,
  16077169757, 16105442650, 16133146259, 16160280726, 16186846169, 16212842685, 16238270347, 16263129169, 16287419179, 16311140382,
  16334292760, 16356876269, 16378890843, 16400336392, 16421212799, 16441519884, 16461257482, 16480425402, 16499023428, 16517051317,
  16534508800, 16551396092, 16567713804, 16583461488, 16598638756, 16613245104, 16627279998, 16640742965, 16653633412, 16665950715,
  16677694772, 16688864894, 16699460359, 16709480413, 16718924269, 16727791107, 16736080072, 16743790374, 16750921087, 16757471250,
  16763439863, 16768825995, 16773628570, 16777846473, 16781478658, 16784523929, 16786981381, 16788849844, 16790127989, 16790814443,
  16790907786, 16790406552, 16789309348, 16787614609, 16785320719, 16782426011, 16778928763, 16774827329, 16770119876, 16764804511,
  16758879282, 16752342375, 16745191815, 16737425261, 16729040619, 16720035654, 16710407928, 16700155168, 16689274763, 16677764324,
  16665621044, 16652842253, 16639425131, 16625366752, 16610664115, 16595314095, 16579313437, 16562658795, 16545346704, 16527373576,
  16508735708, 16489429228, 16469450264, 16448794644, 16427458035, 16405435934, 16382723655, 16359316318, 16335208839, 16310395910,
  16284871988, 16258631277, 16231667771, 16203975081, 16175546495, 16146374949, 16116452992, 16085772745, 16054325860, 16022103462,
  15989096112, 15955293661, 15920685195, 15885258918, 15849001993, 15811900356, 15773938433, 15735098791, 15695361612, 15654703056,
  15613660135, 15572231145, 15530414354, 15488208022, 15445671988, 15402833498, 15359598130, 15315964082, 15271925266, 15227484106,
  15182638743, 15137387296, 15091727866, 15045654145, 14999168583, 14952269221, 14904954076, 14857221147, 14809063889, 14760475672,
  14711463538, 14662034614, 14612168289, 14561857704, 14511119406, 14459946504, 14408341537, 14356326194, 14303864700, 14250949911,
  14197584319, 14143775351, 14089510802, 14034788242, 13979605203, 13923959207, 13867847734, 13811273338, 13754233471, 13696720379,
  13638731406, 13580269140, 13521330892, 13461924583, 13402036830, 13341648647, 13280767972, 13219391922, 13157611189, 13095251470,
  13032393049, 12969032910, 12905167998, 12840795214, 12775911417, 12710513422, 12644598000, 12578155972, 12511189923, 12443696481,
  12375672225, 12307113684, 12238017336, 12168373414, 12098184487, 12027446871, 11956156835, 11884310568, 11811897743, 11738920916,
  11665376119, 11591259291, 11516566320, 11441293027, 11365435163, 11288988408, 11211941443, 11134296736, 11056049744, 10977195843,
  10897730328, 10817648412, 10737032996, 10655952453, 10574225438, 10491861559, 10408840530, 10325156845, 10240820285, 10155809756,
  10070119458, 9983838501, 9896865686, 9809194825, 9720819635, 9631733671, 9541930370, 9451403046, 9360161990, 9268183031,
  9175459038, 9081982687, 8987764524, 8892778860, 8797017895, 8700492328, 8603175210, 8505115725, 8406267003, 8306600777,
  8206108030, 8104779473, 8002605598, 7899597502, 7795724261, 7690975580, 7585340904, 7478809338, 7371392179, 7263055398,
  7153787122, 7043575145, 6932441192, 6820356094, 6707254450, 6593176788, 6478096615, 6361976794, 6244843162, 6126635535,
  6007389311, 5887030070, 5765578985, 5643007235, 5519293966, 5394423237, 5268370740, 5141110962, 5012624967, 4882889080,
  4751878759, 4619570232, 4485931139, 4350957391, 4214593600, 4076807877, 3937566596, 3796833953, 3654571674, 3510739895,
  3365294968, 3218191365, 3069379635, 2918818205, 2766435071, 2612168277, 2455950615, 2297708359, 2137360583, 1974818586,
  1809983481, 1642749317, 1472984523, 1300547536, 1125275486, 946977765, 765430419, 580359640, 391430067, 198214072,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 470 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 340 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 87669432 88349040 1000000 tailC_130_1024 340 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 209586420021 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    209586420021 * 679608 ^ 60 ≤ 19 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 19 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 470, (runPrimalTours 470 130 1024 60 (gsInitList180 470)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 470) (b := 130) (epsP := 1024) (s_sub_b := 340) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 87669432) (bp := 88349040) (p := 679608) (q := 1000000)
    (D := 1000000000) (A := 209586420021) (B := 19) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 470 171 44000 6 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 299) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 470 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 298) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 470 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 298) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 470 172 44000 21 c171_out = c172_out := by
  have ha0 : runPrimalTours 470 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 470 172 44000 21 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 470 172 44000 t c171_out) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 470 172 44000 14 7 c171_out).trans
        ((congrArg (runPrimalTours 470 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 470 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 470 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 140539080 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 470 W14_D_FIN W14_EPS_172 (runCone 470 w14OuterCone c172_out) = 140539080 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 140539080 D24 (659167 * 659167) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 470 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 470 470 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 470 470 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 470, (gsSchedUQ24_180 470 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 470 w14OuterStages = (runPrimalTours 470 172 W14_EPS_172 21 (runPrimalTours 470 171 W14_EPS_172 6 (runPrimalTours 470 130 W14_EPS_PRE 60 (gsInitList180 470)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 470 w14OuterStages = (runPrimalTours 470 172 44000 21 (runPrimalTours 470 171 44000 6 (runPrimalTours 470 130 1024 60 (gsInitList180 470)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 470, (runPrimalTours 470 171 44000 6 (runPrimalTours 470 130 1024 60 (gsInitList180 470))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 470 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 470) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 470) (le_refl 470)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 470) (le_refl 470)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 140539080 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 470 W14_D_FIN W14_EPS_172
            (runCone 470 w14OuterCone (gsSchedUQ24_180 470 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 470 W14_D_FIN W14_EPS_172 (runCone 470 w14OuterCone c172_out) := hmono_n
      _ = 140539080 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((140539080 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((659167 * 659167 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
