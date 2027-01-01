import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 399` Hermite Multiplier (`gamma = 35785691 / 1000000 = 35.785691`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x17` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `120042595` (`gamma_exact = 35.785691 <= 35.785691`).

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
def W14_GAMMA_NUM : Nat := 35785691
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 17 W14_EPS_172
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
[0, 1005303424, 2005555072, 3000754944, 3990903040, 4975999360, 5956043904, 6931036672, 7900977664, 8865866880,
  9825704320, 10780489984, 11730223872, 12674905984, 13614536320, 14549114880, 15478641664, 16403116672, 17322539904, 18236911360,
  19146231040, 20050498944, 20949715072, 21843879424, 22732992000, 23617052800, 24496061824, 25370019072, 26238924544, 27102778240,
  27961580160, 28815330304, 29664028672, 30507675264, 31346270080, 32179813120, 33008304384, 33831743872, 34650131584, 35463467520,
  36271751680, 37074984064, 37873164672, 38666293504, 39454370560, 40237395840, 41015369344, 41788291072, 42556161024, 43318979200,
  44076745600, 44829460224, 45577123072, 46319734144, 47057293440, 47789800960, 48517256704, 49239660672, 49957012864, 50669313280,
  51376561920, 52078758784, 52775903872, 53467997184, 54155038720, 54837028480, 55513966464, 56185852672, 56852687104, 57514469760,
  58171200640, 58822879744, 59469507072, 60111082624, 60747606400, 61379078400, 62005498624, 62626867072, 63243183744, 63854448640,
  64460661760, 65061823104, 65657932672, 66248990464, 66834996480, 67415950720, 67991853184, 68562703872, 69128502784, 69689249920,
  70244945280, 70795588864, 71341180672, 71881720704, 72417208960, 72947645440, 73473030144, 73993363072, 74508644224, 75018873600,
  75524051200, 76024177024, 76519251072, 77009273344, 77494243840, 77974162560, 78449029504, 78918844672, 79383608064, 79843319680,
  80297979520, 80747587584, 81192143872, 81631648384, 82066101120, 82495502080, 82919851264, 83339148672, 83753394304, 84162588160,
  84566730240, 84965820544, 85359859072, 85748845824, 86132780800, 86511664000, 86885495424, 87254275072, 87618002944, 87976679040,
  88330303360, 88678875904, 89022396672, 89360865664, 89694282880, 90022648320, 90345961984, 90664223872, 90977433984, 91285592320,
  91588698880, 91886753664, 92179756672, 92467707904, 92750607360, 93028455040, 93301250944, 93568995072, 93831687424, 94089328000,
  94341916800, 94589453824, 94831939072, 95069372544, 95301754240, 95529084160, 95751362304, 95968588672, 96180763264, 96387886080,
  96589957120, 96786976384, 96978943872, 97165859584, 97347723520, 97524535680, 97696296064, 97863004672, 98024661504, 98181266560,
  98332819840, 98479321344, 98620771072, 98757169024, 98888515200, 99014809600, 99136052224, 99252243072, 99363382144, 99469469440,
  99570504960, 99666488704, 99757420672, 99843300864, 99924129280, 99999905920, 100070630784, 100136303872, 100196925184, 100252494720,
  100303012480, 100348478464, 100388892672, 100424255104, 100454565760, 100479824640, 100500031744, 100515187072, 100525290624, 100530342400,
  100530342400, 100525290624, 100515187072, 100500031744, 100479824640, 100454565760, 100424255104, 100388892672, 100348478464, 100303012480,
  100252494720, 100196925184, 100136303872, 100070630784, 99999905920, 99924129280, 99843300864, 99757420672, 99666488704, 99570504960,
  99469469440, 99363382144, 99252243072, 99136052224, 99014809600, 98888515200, 98757169024, 98620771072, 98479321344, 98332819840,
  98181266560, 98024661504, 97863004672, 97696296064, 97524535680, 97347723520, 97165859584, 96978943872, 96786976384, 96589957120,
  96387886080, 96180763264, 95968588672, 95751362304, 95529084160, 95301754240, 95069372544, 94831939072, 94589453824, 94341916800,
  94089328000, 93831687424, 93568995072, 93301250944, 93028455040, 92750607360, 92467707904, 92179756672, 91886753664, 91588698880,
  91285592320, 90977433984, 90664223872, 90345961984, 90022648320, 89694282880, 89360865664, 89022396672, 88678875904, 88330303360,
  87976679040, 87618002944, 87254275072, 86885495424, 86511664000, 86132780800, 85748845824, 85359859072, 84965820544, 84566730240,
  84162588160, 83753394304, 83339148672, 82919851264, 82495502080, 82066101120, 81631648384, 81192143872, 80747587584, 80297979520,
  79843319680, 79383608064, 78918844672, 78449029504, 77974162560, 77494243840, 77009273344, 76519251072, 76024177024, 75524051200,
  75018873600, 74508644224, 73993363072, 73473030144, 72947645440, 72417208960, 71881720704, 71341180672, 70795588864, 70244945280,
  69689249920, 69128502784, 68562703872, 67991853184, 67415950720, 66834996480, 66248990464, 65657932672, 65061823104, 64460661760,
  63854448640, 63243183744, 62626867072, 62005498624, 61379078400, 60747606400, 60111082624, 59469507072, 58822879744, 58171200640,
  57514469760, 56852687104, 56185852672, 55513966464, 54837028480, 54155038720, 53467997184, 52775903872, 52078758784, 51376561920,
  50669313280, 49957012864, 49239660672, 48517256704, 47789800960, 47057293440, 46319734144, 45577123072, 44829460224, 44076745600,
  43318979200, 42556161024, 41788291072, 41015369344, 40237395840, 39454370560, 38666293504, 37873164672, 37074984064, 36271751680,
  35463467520, 34650131584, 33831743872, 33008304384, 32179813120, 31346270080, 30507675264, 29664028672, 28815330304, 27961580160,
  27102778240, 26238924544, 25370019072, 24496061824, 23617052800, 22732992000, 21843879424, 20949715072, 20050498944, 19146231040,
  18236911360, 17322539904, 16403116672, 15478641664, 14549114880, 13614536320, 12674905984, 11730223872, 10780489984, 9825704320,
  8865866880, 7900977664, 6931036672, 5956043904, 4975999360, 3990903040, 3000754944, 2005555072, 1005303424, 0]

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
[0, 144642368, 288565558, 431769454, 574253930, 716018849, 857064062, 997389407, 1136994710, 1275879783,
  1414044421, 1551488404, 1688211493, 1824213469, 1959494129, 2094053289, 2227890780, 2361006450, 2493400162, 2625071800,
  2756021259, 2886248448, 3015753291, 3144535726, 3272595704, 3399933190, 3526548162, 3652440610, 3777610536, 3902057953,
  4025782887, 4148785373, 4271065459, 4392623201, 4513458665, 4633571927, 4752963073, 4871632196, 4989579398, 5106804789,
  5223308486, 5339090614, 5454151305, 5568490698, 5682108936, 5795006171, 5907182558, 6018638259, 6129373438, 6239388266,
  6348682918, 6457257571, 6565112407, 6672247615, 6778663398, 6884359958, 6989337501, 7093596232, 7197136357, 7299958082,
  7402061614, 7503447157, 7604114921, 7704065114, 7803297942, 7901813608, 7999612313, 8096694255, 8193059629, 8288708626,
  8383641433, 8477858233, 8571359204, 8664144520, 8756214349, 8847568853, 8938208188, 9028132505, 9117341949, 9205836659,
  9293616766, 9380682393, 9467033653, 9552670650, 9637593480, 9721802228, 9805296967, 9888077761, 9970144661, 10051497708,
  10132136928, 10212062337, 10291273934, 10369771708, 10447555634, 10524625668, 10600981753, 10676623815, 10751551761, 10825765484,
  10899264855, 10972049730, 11044119942, 11115475305, 11186115612, 11256040634, 11325250120, 11393743794, 11461521356, 11528582480,
  11594926814, 11660553979, 11725463566, 11789655137, 11853128225, 11915882329, 11977916916, 12039231416, 12099825223, 12159697692,
  12218848138, 12277275835, 12334980012, 12391959851, 12448214487, 12503743003, 12558544428, 12612617734, 12665961832, 12718575567,
  12770457718, 12821606988, 12872022003, 12921701304, 12970643339, 13018846457, 13066308898, 13113028779, 13159004084, 13204232643,
  13248712112, 13292439937, 13335418240, 13377649189, 13419134832, 13459877056, 13499877793, 13539138939, 13577663073, 13615451413,
  13652505786, 13688827981, 13724419750, 13759282808, 13793418833, 13826829464, 13859516304, 13891480873, 13922724698, 13953249270,
  13983056042, 14012146428, 14040521805, 14068183463, 14095132704, 14121370790, 14146898946, 14171718357, 14195830119, 14219235342,
  14241935094, 14263930405, 14285222265, 14305811625, 14325699395, 14344886446, 14363373554, 14381161509, 14398251060, 14414642914,
  14430337737, 14445336153, 14459639419, 14473249308, 14486166184, 14498390483, 14509922482, 14520762412, 14530910580, 14540367126,
  14549132145, 14557206417, 14564589938, 14571282656, 14577284471, 14582595235, 14587214750, 14591142768, 14594379123, 14596923464,
  14598775387, 14599934436, 14600400240, 14600172232, 14599249790, 14597632380, 14595319264, 14592310088, 14588604140, 14584200497,
  14579098173, 14573296120, 14566793222, 14559588460, 14551680583, 14543068272, 14533750136, 14523724712, 14512990634, 14501546285,
  14489389971, 14476519915, 14462934523, 14448631987, 14433610011, 14417866629, 14401399686, 14384206758, 14366285638, 14347633675,
  14328248509, 14308127227, 14287267100, 14265665201, 14243318463, 14220223722, 14196377650, 14171776750, 14146417406, 14120295847,
  14093408145, 14065750217, 14037317765, 14008106491, 13978111706, 13947328512, 13915751791, 13883376188, 13850196096, 13816205646,
  13781398678, 13745768730, 13709309011, 13672012463, 13633871529, 13594878236, 13555024156, 13514300360, 13472697367, 13430205089,
  13386812758, 13342508875, 13297281024, 13251115797, 13203998644, 13155913669, 13106843385, 13056768351, 13005666722, 12953513589,
  12900279254, 12846569271, 12792391562, 12737732748, 12682573844, 12626922793, 12570776713, 12514226300, 12457097253, 12399469859,
  12341341105, 12282707939, 12223567265, 12163915946, 12103750799, 12043068599, 11981860170, 11920128100, 11857869020, 11795079514,
  11731756114, 11667895300, 11603487311, 11538534719, 11473033842, 11406980956, 11340372251, 11273197406, 11205458980, 11137153009,
  11068275437, 10998822156, 10928788991, 10858171699, 10786965963, 10715160469, 10642757691, 10569753090, 10496142047, 10421919862,
  10347081754, 10271710629, 10195874865, 10119393124, 10042275018, 9964500268, 9886063373, 9806974121, 9727211424, 9646769489,
  9565737432, 9484014061, 9401593195, 9318468558, 9234633712, 9150082102, 9064807050, 8978818854, 8892093352, 8804623422,
  8716401748, 8627438884, 8537709151, 8447204759, 8355936416, 8263877184, 8171076255, 8077486771, 7983080477, 7887848367,
  7791781163, 7694869369, 7597124095, 7498514430, 7399030092, 7298660541, 7197394896, 7095244469, 6992175245, 6888175369,
  6783232652, 6677368836, 6570554771, 6462725074, 6353920293, 6244113956, 6133268948, 6021411128, 5908480336, 5794511996,
  5679431713, 5563260687, 5445970127, 5327539211, 5207952028, 5087184305, 4965210565, 4842011910, 4717564706, 4591844454,
  4464827429, 4336481320, 4206802091, 4075734411, 3943246451, 3809304652, 3673873281, 3536914144, 3398387460, 3258249674,
  3116455361, 2972955182, 2827707691, 2680641024, 2531693382, 2380797738, 2227880569, 2072861186, 1915651163, 1756151940,
  1594257955, 1429838115, 1262751454, 1092835869, 919901776, 743726653, 564038840, 380506558, 192709342, 0]

private def eVec130 : List Nat :=
[0, 12874824, 25676365, 38404134, 51057651, 63636441, 76140037, 88567978, 100919807, 113195077,
  125393344, 137514173, 149557135, 161521809, 173407790, 185214679, 196942091, 208589651, 220156993, 231643764,
  243049619, 254374223, 265617253, 276778394, 287857340, 298853797, 309767480, 320598110, 331345420, 342009153,
  352589059, 363084896, 373496433, 383823447, 394065721, 404223050, 414295234, 424282083, 434183415, 443999055,
  453728836, 463372598, 472930189, 482401467, 491786292, 501084536, 510296076, 519420796, 528458587, 537409347,
  546272982, 555049402, 563738525, 572340275, 580854584, 589281388, 597620629, 605872258, 614036229, 622112502,
  630101045, 638001831, 645814836, 653540045, 661177446, 668727035, 676188809, 683562776, 690848943, 698047327,
  705157947, 712180828, 719116000, 725963496, 732723358, 739395627, 745980351, 752477585, 758887384, 765209810,
  771444928, 777592808, 783653524, 789627154, 795513778, 801313484, 807026360, 812652499, 818191999, 823644960,
  829011487, 834291686, 839485670, 844593552, 849615451, 854551487, 859401786, 864166473, 868845682, 873439544,
  877948197, 882371780, 886710436, 890964310, 895133551, 899218309, 903218739, 907134995, 910967238, 914715628,
  918380329, 921961508, 925459333, 928873975, 932205608, 935454407, 938620550, 941704218, 944705591, 947624855,
  950462195, 953217799, 955891859, 958484565, 960996112, 963426696, 965776514, 968045765, 970234651, 972343374,
  974372138, 976321150, 978190616, 979980747, 981691752, 983323843, 984877234, 986352139, 987748776, 989067360,
  990308111, 991471249, 992557371, 993567069, 994500932, 995359541, 996143477, 996853314, 997489622, 998052966,
  998543908, 998963004, 999310808, 999587867, 999794726, 999931925, 1000000000, 999999482, 999930899, 999794775,
  999591629, 999321976, 998986329, 998585195, 998119078, 997588477, 996993889, 996335805, 995614715, 994831103,
  993985450, 993078232, 992109925, 991080997, 989991915, 988843141, 987635135, 986368353, 985043246, 983660264,
  982219850, 980722448, 979168496, 977558428, 975892676, 974171669, 972395831, 970565585, 968681349, 966743537,
  964752564, 962708836, 960612760, 958464739, 956265173, 954014457, 951712986, 949361149, 946959334, 944507926,
  942007306, 939457852, 936859941, 934213945, 931520234, 928779174, 925991131, 923156465, 920275536, 917348698,
  914376306, 911358709, 908296256, 905189291, 902038157, 898843193, 895604737, 892323124, 888998684, 885631748,
  882222643, 878771693, 875279220, 871745543, 868170979, 864555843, 860900446, 857205099, 853470109, 849695781,
  845882417, 842030318, 838139781, 834211102, 830244576, 826240492, 822199139, 818120806, 814005775, 809854329,
  805666748, 801443311, 797184292, 792889967, 788560605, 784196478, 779797852, 775364992, 770898163, 766397625,
  761863637, 757296457, 752696341, 748063541, 743398309, 738700894, 733971545, 729210506, 724418022, 719594334,
  714739682, 709854305, 704938439, 699992318, 695016175, 690010242, 684974746, 679909917, 674815978, 669693155,
  664541670, 659390185, 654238700, 649087215, 643935730, 638784245, 633632760, 628481275, 623329790, 618178305,
  613026820, 607875335, 602723850, 597572365, 592420880, 587269395, 582117910, 576966425, 571814940, 566663455,
  561511970, 556360485, 551209000, 546057515, 540906030, 535754544, 530603058, 525451572, 520300086, 515148600,
  509997114, 504845628, 499694142, 494542656, 489391170, 484239684, 479088198, 473936712, 468785226, 463633740,
  458482254, 453330768, 448179282, 443027796, 437876310, 432724824, 427573338, 422421852, 417270366, 412118880,
  406967394, 401815908, 396664422, 391512936, 386361450, 381209964, 376058478, 370906992, 365755506, 360604020,
  355452534, 350301048, 345149562, 339998076, 334846590, 329695104, 324543618, 319392132, 314240646, 309089160,
  303937674, 298786188, 293634702, 288483216, 283331730, 278180244, 273028758, 267877272, 262725786, 257574300,
  252422814, 247271328, 242119842, 236968356, 231816870, 226665384, 221513898, 216362412, 211210926, 206059440,
  200907954, 195756468, 190604982, 185453496, 180302010, 175150524, 169999038, 164847552, 159696066, 154544580,
  149393094, 144241608, 139090122, 133938636, 128787150, 123635664, 118484178, 113332692, 108181206, 103029720,
  97878234, 92726748, 87575262, 82423776, 77272290, 72120804, 66969318, 61817832, 56666346, 51514860,
  46363374, 41211888, 36060402, 30908916, 25757430, 20605944, 15454458, 10302972, 5151486, 0]

private def u130 : List Nat :=
[0, 144642369, 288565559, 431769455, 574253931, 716018850, 857064063, 997389408, 1136994711, 1275879784,
  1414044422, 1551488405, 1688211494, 1824213470, 1959494130, 2094053290, 2227890781, 2361006451, 2493400163, 2625071801,
  2756021260, 2886248449, 3015753292, 3144535727, 3272595705, 3399933191, 3526548163, 3652440611, 3777610537, 3902057954,
  4025782888, 4148785374, 4271065460, 4392623202, 4513458666, 4633571928, 4752963074, 4871632197, 4989579399, 5106804790,
  5223308487, 5339090615, 5454151306, 5568490699, 5682108937, 5795006172, 5907182559, 6018638260, 6129373439, 6239388267,
  6348682919, 6457257572, 6565112408, 6672247616, 6778663399, 6884359959, 6989337502, 7093596233, 7197136358, 7299958083,
  7402061615, 7503447158, 7604114922, 7704065115, 7803297943, 7901813609, 7999612314, 8096694256, 8193059630, 8288708627,
  8383641434, 8477858234, 8571359205, 8664144521, 8756214350, 8847568854, 8938208189, 9028132506, 9117341950, 9205836660,
  9293616767, 9380682394, 9467033654, 9552670651, 9637593481, 9721802229, 9805296968, 9888077762, 9970144662, 10051497709,
  10132136929, 10212062338, 10291273935, 10369771709, 10447555635, 10524625669, 10600981754, 10676623816, 10751551762, 10825765485,
  10899264856, 10972049731, 11044119943, 11115475306, 11186115613, 11256040635, 11325250121, 11393743795, 11461521357, 11528582481,
  11594926815, 11660553980, 11725463567, 11789655138, 11853128226, 11915882330, 11977916917, 12039231417, 12099825224, 12159697693,
  12218848139, 12277275836, 12334980013, 12391959852, 12448214488, 12503743004, 12558544429, 12612617735, 12665961833, 12718575568,
  12770457719, 12821606989, 12872022004, 12921701305, 12970643340, 13018846458, 13066308899, 13113028780, 13159004085, 13204232644,
  13248712113, 13292439938, 13335418241, 13377649190, 13419134833, 13459877057, 13499877794, 13539138940, 13577663074, 13615451414,
  13652505787, 13688827982, 13724419751, 13759282809, 13793418834, 13826829465, 13859516305, 13891480874, 13922724699, 13953249271,
  13983056043, 14012146429, 14040521806, 14068183464, 14095132705, 14121370791, 14146898947, 14171718358, 14195830120, 14219235343,
  14241935095, 14263930406, 14285222266, 14305811626, 14325699396, 14344886447, 14363373555, 14381161510, 14398251061, 14414642915,
  14430337738, 14445336154, 14459639420, 14473249309, 14486166185, 14498390484, 14509922483, 14520762413, 14530910581, 14540367127,
  14549132146, 14557206418, 14564589939, 14571282657, 14577284472, 14582595236, 14587214751, 14591142769, 14594379124, 14596923465,
  14598775388, 14599934437, 14600400241, 14600172233, 14599249791, 14597632381, 14595319265, 14592310089, 14588604141, 14584200498,
  14579098174, 14573296121, 14566793223, 14559588461, 14551680584, 14543068273, 14533750137, 14523724713, 14512990635, 14501546286,
  14489389972, 14476519916, 14462934524, 14448631988, 14433610012, 14417866630, 14401399687, 14384206759, 14366285639, 14347633676,
  14328248510, 14308127228, 14287267101, 14265665202, 14243318464, 14220223723, 14196377651, 14171776751, 14146417407, 14120295848,
  14093408146, 14065750218, 14037317766, 14008106492, 13978111707, 13947328513, 13915751792, 13883376189, 13850196097, 13816205647,
  13781398679, 13745768731, 13709309012, 13672012464, 13633871530, 13594878237, 13555024157, 13514300361, 13472697368, 13430205090,
  13386812759, 13342508876, 13297281025, 13251115798, 13203998645, 13155913670, 13106843386, 13056768352, 13005666723, 12953513590,
  12900279255, 12846569272, 12792391563, 12737732749, 12682573845, 12626922794, 12570776714, 12514226301, 12457097254, 12399469860,
  12341341106, 12282707940, 12223567266, 12163915947, 12103750800, 12043068600, 11981860171, 11920128101, 11857869021, 11795079515,
  11731756115, 11667895301, 11603487312, 11538534720, 11473033843, 11406980957, 11340372252, 11273197407, 11205458981, 11137153010,
  11068275438, 10998822157, 10928788992, 10858171700, 10786965964, 10715160470, 10642757692, 10569753091, 10496142048, 10421919863,
  10347081755, 10271710630, 10195874866, 10119393125, 10042275019, 9964500269, 9886063374, 9806974122, 9727211425, 9646769490,
  9565737433, 9484014062, 9401593196, 9318468559, 9234633713, 9150082103, 9064807051, 8978818855, 8892093353, 8804623423,
  8716401749, 8627438885, 8537709152, 8447204760, 8355936417, 8263877185, 8171076256, 8077486772, 7983080478, 7887848368,
  7791781164, 7694869370, 7597124096, 7498514431, 7399030093, 7298660542, 7197394897, 7095244470, 6992175246, 6888175370,
  6783232653, 6677368837, 6570554772, 6462725075, 6353920294, 6244113957, 6133268949, 6021411129, 5908480337, 5794511997,
  5679431714, 5563260688, 5445970128, 5327539212, 5207952029, 5087184306, 4965210566, 4842011911, 4717564707, 4591844455,
  4464827430, 4336481321, 4206802092, 4075734412, 3943246452, 3809304653, 3673873282, 3536914145, 3398387461, 3258249675,
  3116455362, 2972955183, 2827707692, 2680641025, 2531693383, 2380797739, 2227880570, 2072861187, 1915651164, 1756151941,
  1594257956, 1429838116, 1262751455, 1092835870, 919901777, 743726654, 564038841, 380506559, 192709343, 0]

private def c172_m0 : List Nat :=
[0, 120042656, 239498076, 358366182, 476646885, 594340087, 711445681, 827963549, 943893562, 1059235581,
  1173989458, 1288155030, 1401732124, 1514720555, 1627120125, 1738930624, 1850151827, 1960783497, 2070825383, 2180277219,
  2289138724, 2397409602, 2505089541, 2612178213, 2718675273, 2824580358, 2929893087, 3034613061, 3138739862, 3242273051,
  3345212170, 3447556738, 3549306253, 3650460189, 3751017996, 3850979099, 3950342896, 4049108759, 4147276030, 4244844022,
  4341812017, 4438179264, 4533944977, 4629108334, 4723668475, 4817624497, 4910975456, 5003720360, 5095858170, 5187387793,
  5278308078, 5368617813, 5458315719, 5547400442, 5635870545, 5723724498, 5810960666, 5897577283, 5983575717, 6068957317,
  6153723415, 6237875324, 6321414699, 6404343342, 6486662497, 6568373389, 6649477201, 6729975124, 6809868330, 6889157974,
  6967845194, 7045931083, 7123416742, 7200303256, 7276591691, 7352283095, 7427378472, 7501878781, 7575785018, 7649098213,
  7721819272, 7793949054, 7865488510, 7936438545, 8006800074, 8076574133, 8145761544, 8214363082, 8282379532, 8349811718,
  8416660388, 8482926272, 8548610081, 8613712507, 8678234225, 8742175919, 8805538255, 8868321850, 8930527302, 8992155221,
  9053206198, 9113680865, 9173579774, 9232903362, 9291652112, 9349826485, 9407427468, 9464455028, 9520909600, 9576791598,
  9632101417, 9686839430, 9741005991, 9794601432, 9847626066, 9900080150, 9951963954, 10003277728, 10054021699, 10104196074,
  10153801038, 10202836718, 10251303255, 10299200768, 10346529353, 10393289085, 10439479976, 10485102055, 10530155327, 10574639773,
  10618555350, 10661901992, 10704679608, 10746888082, 10788527234, 10829596898, 10870096884, 10910026976, 10949386930, 10988176478,
  11026395835, 11064045611, 11101125359, 11137634691, 11173573102, 11208940059, 11243735089, 11277957598, 11311606963, 11344683082,
  11377185266, 11409112792, 11440464907, 11471240824, 11501439723, 11531060748, 11560103110, 11588565883, 11616448105, 11643748777,
  11670466968, 11696601602, 11722151564, 11747115808, 11771493137, 11795282647, 11818483168, 11841093370, 11863111881, 11884537281,
  11905368104, 11925602957, 11945240274, 11964278440, 11982715787, 12000550594, 12017781215, 12034405817, 12050422507, 12065829332,
  12080624479, 12094805973, 12108371472, 12121318883, 12133645971, 12145350298, 12156429590, 12166881238, 12176702852, 12185891623,
  12194444884, 12202359813, 12209633485, 12216262899, 12222244930, 12227576323, 12232253731, 12236273690, 12239632612, 12242326794,
  12244352364, 12245705449, 12246381878, 12246377318, 12245687265, 12244307035, 12242231746, 12239456315, 12235975434, 12231783560,
  12226874896, 12221243437, 12214882794, 12207786255, 12199946756, 12191356846, 12182008646, 12171893808, 12161003456, 12149328152,
  12136857747, 12123581327, 12109487095, 12094562215, 12078792623, 12062162745, 12044655148, 12026250014, 12006923502, 11987212626,
  11967115680, 11946630933, 11925756645, 11904552655, 11883046209, 11861142886, 11838840883, 11816134111, 11793024995, 11769511676,
  11745592274, 11721264888, 11696523211, 11671369694, 11645802376, 11619819276, 11593418392, 11566593178, 11539337005, 11511656915,
  11483560035, 11455025754, 11426047213, 11396640959, 11366800101, 11336527178, 11305843879, 11274714429, 11243131684, 11211098136,
  11178621212, 11145688707, 11112298191, 11078447196, 11044133244, 11009353815, 10974111464, 10938403641, 10902222593, 10865565664,
  10828435442, 10790829238, 10752754973, 10714199265, 10675143126, 10635594495, 10595550489, 10555101801, 10514074127, 10472547750,
  10430519655, 10387986787, 10344946047, 10301394294, 10257328343, 10212744965, 10167634981, 10122000976, 10075839578, 10029147366,
  9981920870, 9934156566, 9885844688, 9836987806, 9787582234, 9737624243, 9687110020, 9636029240, 9584384458, 9532171705,
  9479386921, 9426025994, 9372084745, 9317558925, 9262444214, 9206729293, 9150416630, 9093501682, 9035979825, 8977846354,
  8919096482, 8859813110, 8800064611, 8739669641, 8678637806, 8616948821, 8554597180, 8491592665, 8427914180, 8363555926,
  8298607013, 8232966242, 8166627425, 8099584279, 8031830359, 7963359102, 7894163823, 7824254811, 7753607896, 7682215947,
  7610071640, 7537185521, 7463531901, 7389102980, 7313909457, 7237924384, 7161196943, 7083680265, 7005346083, 6926185380,
  6846188867, 6765347036, 6683670984, 6601129787, 6517713150, 6433410518, 6348210997, 6262125883, 6175121146, 6087184914,
  5998304981, 5908503072, 5817750018, 5725980418, 5633234800, 5539486671, 5444698894, 5348897306, 5252021723, 5154107544,
  5055080347, 4954961306, 4853721600, 4751340376, 4647801691, 4543081238, 4437153504, 4329999553, 4221595710, 4111917433,
  4000940950, 3888633901, 3774992197, 3659960451, 3543506772, 3425597536, 3306196937, 3185266703, 3062766968, 2938654085,
  2812882526, 2685402840, 2556173454, 2425122364, 2292187614, 2157301996, 2020391784, 1881376052, 1740166099, 1596663038,
  1450760919, 1302328169, 1151223226, 997283221, 840317544, 680102243, 516363508, 348765979, 176882028, 0]

private def c172_out : List Nat :=
[0, 120042598, 239497961, 358366010, 476646656, 594339802, 711445341, 827963154, 943893112, 1059235077,
  1173988900, 1288154419, 1401731460, 1514719839, 1627119357, 1738929804, 1850150956, 1960782576, 2070824412, 2180276198,
  2289137654, 2397408483, 2505088374, 2612176998, 2718674010, 2824579048, 2929891731, 3034611660, 3138738416, 3242271560,
  3345210634, 3447555158, 3549304629, 3650458522, 3751016286, 3850977346, 3950341101, 4049106922, 4147274152, 4244842104,
  4341810059, 4438177267, 4533942941, 4629106260, 4723666362, 4817622347, 4910973269, 5003718137, 5095855911, 5187385498,
  5278305748, 5368615449, 5458313321, 5547398010, 5635868079, 5723721999, 5810958134, 5897574719, 5983573121, 6068954690,
  6153720757, 6237872636, 6321411981, 6404340595, 6486659721, 6568370585, 6649474369, 6729972264, 6809865443, 6889155061,
  6967842254, 7045928117, 7123413751, 7200300240, 7276588650, 7352280029, 7427375382, 7501875668, 7575781882, 7649095055,
  7721816092, 7793945852, 7865485287, 7936435301, 8006796810, 8076570849, 8145758240, 8214359758, 8282376189, 8349808356,
  8416657008, 8482922874, 8548606665, 8613709074, 8678230775, 8742172453, 8805534773, 8868318353, 8930523790, 8992151694,
  9053202656, 9113677309, 9173576204, 9232899779, 9291648516, 9349822876, 9407423847, 9464451395, 9520905956, 9576787943,
  9632097751, 9686835753, 9741002303, 9794597734, 9847622358, 9900076432, 9951960227, 10003273992, 10054017955, 10104192322,
  10153797278, 10202832951, 10251299481, 10299196987, 10346525566, 10393285291, 10439476176, 10485098249, 10530151515, 10574635956,
  10618551528, 10661898165, 10704675777, 10746884247, 10788523395, 10829593056, 10870093039, 10910023128, 10949383080, 10988172626,
  11026391981, 11064041756, 11101121503, 11137630834, 11173569245, 11208936202, 11243731232, 11277953741, 11311603107, 11344679227,
  11377181412, 11409108940, 11440461057, 11471236976, 11501435877, 11531056905, 11560099270, 11588562046, 11616444271, 11643744947,
  11670463142, 11696597780, 11722147746, 11747111994, 11771489327, 11795278842, 11818479368, 11841089576, 11863108092, 11884533498,
  11905364327, 11925599186, 11945236510, 11964274683, 11982712037, 12000546852, 12017777481, 12034402091, 12050418789, 12065825623,
  12080620778, 12094802281, 12108367789, 12121315209, 12133642306, 12145346643, 12156425945, 12166877603, 12176699227, 12185888009,
  12194441280, 12202356220, 12209629904, 12216259330, 12222241373, 12227572778, 12232250198, 12236270169, 12239629104, 12242323298,
  12244348880, 12245701978, 12246378420, 12246373873, 12245683834, 12244303617, 12242228342, 12239452925, 12235972058, 12231780198,
  12226871549, 12221240105, 12214879477, 12207782953, 12199943469, 12191353574, 12182005390, 12171890567, 12161000232, 12149324944,
  12136854555, 12123578151, 12109483936, 12094559073, 12078789498, 12062159637, 12044652057, 12026246940, 12006920446, 11987209587,
  11967112659, 11946627930, 11925753660, 11904549688, 11883043260, 11861139954, 11838837968, 11816131214, 11793022116, 11769508815,
  11745589430, 11721262062, 11696520403, 11671366904, 11645799604, 11619816522, 11593415655, 11566590459, 11539334304, 11511654232,
  11483557370, 11455023107, 11426044584, 11396638348, 11366797508, 11336524603, 11305841322, 11274711890, 11243129163, 11211095633,
  11178618727, 11145686240, 11112295742, 11078444765, 11044130831, 11009351420, 10974109087, 10938401282, 10902220252, 10865563341,
  10828433137, 10790826951, 10752752704, 10714197013, 10675140892, 10635592279, 10595548291, 10555099620, 10514071963, 10472545604,
  10430517527, 10387984677, 10344943955, 10301392220, 10257326287, 10212742927, 10167632961, 10121998974, 10075837594, 10029145400,
  9981918921, 9934154635, 9885842775, 9836985911, 9787580357, 9737622383, 9687108178, 9636027416, 9584382651, 9532169916,
  9479385150, 9426024241, 9372083010, 9317557208, 9262442515, 9206727612, 9150414967, 9093500037, 9035978198, 8977844745,
  8919094891, 8859811537, 8800063056, 8739668103, 8678636286, 8616947319, 8554595696, 8491591198, 8427912731, 8363554495,
  8298605600, 8232964847, 8166626048, 8099582920, 8031829018, 7963357779, 7894162518, 7824253524, 7753606627, 7682214696,
  7610070407, 7537184306, 7463530704, 7389101801, 7313908296, 7237923240, 7161195817, 7083679157, 7005344993, 6926184308,
  6846187813, 6765346000, 6683669966, 6601128787, 6517712168, 6433409554, 6348210051, 6262124954, 6175120235, 6087184021,
  5998304106, 5908502215, 5817749179, 5725979597, 5633233997, 5539485886, 5444698127, 5348896557, 5252020992, 5154106831,
  5055079652, 4954960629, 4853720941, 4751339734, 4647801067, 4543080632, 4437152916, 4329998983, 4221595158, 4111916899,
  4000940434, 3888633403, 3774991717, 3659959988, 3543506327, 3425597108, 3306196527, 3185266310, 3062766593, 2938653728,
  2812882187, 2685402519, 2556173151, 2425122079, 2292187347, 2157301747, 2020391553, 1881375839, 1740165904, 1596662861,
  1450760759, 1302328027, 1151223102, 997283114, 840317455, 680102171, 516363454, 348765943, 176882010, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 399 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 269 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 75101607 75683790 1000000 tailC_130_1024 269 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 157739743834 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    157739743834 * 582183 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 399, (runPrimalTours 399 130 1024 60 (gsInitList180 399)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 399) (b := 130) (epsP := 1024) (s_sub_b := 269) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 75101607) (bp := 75683790) (p := 582183) (q := 1000000)
    (D := 1000000000) (A := 157739743834) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 399 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 227) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 399 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 227) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 399 172 44000 17 u130 = c172_out := by
  have ha0 : runPrimalTours 399 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 399 172 44000 17 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 399 172 44000 t u130) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 399 172 44000 14 3 u130).trans
        ((congrArg (runPrimalTours 399 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 399 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 399 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 120042595 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 399 W14_D_FIN W14_EPS_172 (runCone 399 w14OuterCone c172_out) = 120042595 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 120042595 D24 (35785691 * 35785691) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 399 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 399 399 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 399 399 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 399, (gsSchedUQ24_180 399 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 399 w14OuterStages = (runPrimalTours 399 172 W14_EPS_172 17 (runPrimalTours 399 130 W14_EPS_PRE 60 (gsInitList180 399))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 399 w14OuterStages = (runPrimalTours 399 172 44000 17 (runPrimalTours 399 130 1024 60 (gsInitList180 399))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 399 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 399) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 399) (le_refl 399)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 399) (le_refl 399)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 120042595 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 399 W14_D_FIN W14_EPS_172
            (runCone 399 w14OuterCone (gsSchedUQ24_180 399 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 399 W14_D_FIN W14_EPS_172 (runCone 399 w14OuterCone c172_out) := hmono_n
      _ = 120042595 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((120042595 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((35785691 * 35785691 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
