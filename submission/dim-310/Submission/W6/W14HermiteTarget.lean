import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 310` Hermite Multiplier (`gamma = 16362103 / 1000000 = 16.362103`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x10` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `93783516` (`gamma_exact = 16.362082 <= 16.362103`).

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
def W14_GAMMA_NUM : Nat := 16362103
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 10 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  []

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
[0, 780499392, 1555947008, 2326342848, 3091686912, 3851979200, 4607219712, 5357408448, 6102545408, 6842630592,
  7577664000, 8307645632, 9032575488, 9752453568, 10467279872, 11177054400, 11881777152, 12581448128, 13276067328, 13965634752,
  14650150400, 15329614272, 16004026368, 16673386688, 17337695232, 17996952000, 18651156992, 19300310208, 19944411648, 20583461312,
  21217459200, 21846405312, 22470299648, 23089142208, 23702932992, 24311672000, 24915359232, 25513994688, 26107578368, 26696110272,
  27279590400, 27858018752, 28431395328, 28999720128, 29562993152, 30121214400, 30674383872, 31222501568, 31765567488, 32303581632,
  32836544000, 33364454592, 33887313408, 34405120448, 34917875712, 35425579200, 35928230912, 36425830848, 36918379008, 37405875392,
  37888320000, 38365712832, 38838053888, 39305343168, 39767580672, 40224766400, 40676900352, 41123982528, 41566012928, 42002991552,
  42434918400, 42861793472, 43283616768, 43700388288, 44112108032, 44518776000, 44920392192, 45316956608, 45708469248, 46094930112,
  46476339200, 46852696512, 47224002048, 47590255808, 47951457792, 48307608000, 48658706432, 49004753088, 49345747968, 49681691072,
  50012582400, 50338421952, 50659209728, 50974945728, 51285629952, 51591262400, 51891843072, 52187371968, 52477849088, 52763274432,
  53043648000, 53318969792, 53589239808, 53854458048, 54114624512, 54369739200, 54619802112, 54864813248, 55104772608, 55339680192,
  55569536000, 55794340032, 56014092288, 56228792768, 56438441472, 56643038400, 56842583552, 57037076928, 57226518528, 57410908352,
  57590246400, 57764532672, 57933767168, 58097949888, 58257080832, 58411160000, 58560187392, 58704163008, 58843086848, 58976958912,
  59105779200, 59229547712, 59348264448, 59461929408, 59570542592, 59674104000, 59772613632, 59866071488, 59954477568, 60037831872,
  60116134400, 60189385152, 60257584128, 60320731328, 60378826752, 60431870400, 60479862272, 60522802368, 60560690688, 60593527232,
  60621312000, 60644044992, 60661726208, 60674355648, 60681933312, 60684459200, 60681933312, 60674355648, 60661726208, 60644044992,
  60621312000, 60593527232, 60560690688, 60522802368, 60479862272, 60431870400, 60378826752, 60320731328, 60257584128, 60189385152,
  60116134400, 60037831872, 59954477568, 59866071488, 59772613632, 59674104000, 59570542592, 59461929408, 59348264448, 59229547712,
  59105779200, 58976958912, 58843086848, 58704163008, 58560187392, 58411160000, 58257080832, 58097949888, 57933767168, 57764532672,
  57590246400, 57410908352, 57226518528, 57037076928, 56842583552, 56643038400, 56438441472, 56228792768, 56014092288, 55794340032,
  55569536000, 55339680192, 55104772608, 54864813248, 54619802112, 54369739200, 54114624512, 53854458048, 53589239808, 53318969792,
  53043648000, 52763274432, 52477849088, 52187371968, 51891843072, 51591262400, 51285629952, 50974945728, 50659209728, 50338421952,
  50012582400, 49681691072, 49345747968, 49004753088, 48658706432, 48307608000, 47951457792, 47590255808, 47224002048, 46852696512,
  46476339200, 46094930112, 45708469248, 45316956608, 44920392192, 44518776000, 44112108032, 43700388288, 43283616768, 42861793472,
  42434918400, 42002991552, 41566012928, 41123982528, 40676900352, 40224766400, 39767580672, 39305343168, 38838053888, 38365712832,
  37888320000, 37405875392, 36918379008, 36425830848, 35928230912, 35425579200, 34917875712, 34405120448, 33887313408, 33364454592,
  32836544000, 32303581632, 31765567488, 31222501568, 30674383872, 30121214400, 29562993152, 28999720128, 28431395328, 27858018752,
  27279590400, 26696110272, 26107578368, 25513994688, 24915359232, 24311672000, 23702932992, 23089142208, 22470299648, 21846405312,
  21217459200, 20583461312, 19944411648, 19300310208, 18651156992, 17996952000, 17337695232, 16673386688, 16004026368, 15329614272,
  14650150400, 13965634752, 13276067328, 12581448128, 11881777152, 11177054400, 10467279872, 9752453568, 9032575488, 8307645632,
  7577664000, 6842630592, 6102545408, 5357408448, 4607219712, 3851979200, 3091686912, 2326342848, 1555947008, 780499392,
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
[0, 113063407, 225413002, 337048785, 447970745, 558178857, 667673077, 776453348, 884519596, 991871728,
  1098509637, 1204433194, 1309642255, 1414136653, 1517916202, 1620980696, 1723329905, 1824963577, 1925881437, 2026083185,
  2125568495, 2224337015, 2322388366, 2419722139, 2516337896, 2612235170, 2707413460, 2801872233, 2895610919, 2988628912,
  3080925567, 3172500199, 3263352082, 3353480445, 3442884470, 3531563292, 3619515994, 3706741606, 3793239098, 3879007382,
  3964045304, 4048351641, 4131925097, 4214764298, 4296867785, 4378234006, 4458861310, 4538747937, 4617892004, 4696291495,
  4773944240, 4850847896, 4926999907, 5002402396, 5077057531, 5150967360, 5224133770, 5296558693, 5368244025, 5439192345,
  5509404872, 5578883431, 5647629812, 5715645768, 5782933012, 5849493223, 5915328040, 5980439066, 6044827821, 6108495833,
  6171444591, 6233675549, 6295190121, 6355989684, 6416075528, 6475448955, 6534111227, 6592063569, 6649307166, 6705843115,
  6761672524, 6816796462, 6871215959, 6924932005, 6977945551, 7030257508, 7081868745, 7132780040, 7182992182, 7232505919,
  7281321959, 7329440968, 7376863570, 7423591022, 7469625097, 7514966159, 7559614644, 7603570829, 7646834946, 7689407300,
  7731288032, 7772477237, 7812975695, 7852783402, 7891900306, 7930326307, 7968061257, 8005104958, 8041457162, 8077117703,
  8112086230, 8146362339, 8179945575, 8212835565, 8245031743, 8276533488, 8307340264, 8337451334, 8366866344, 8395584582,
  8423605125, 8450926988, 8477549121, 8503470410, 8528689834, 8553206144, 8577018019, 8600124069, 8622522831, 8644212939,
  8665192777, 8685460649, 8705014779, 8723853573, 8741975223, 8759377433, 8776058237, 8792015480, 8807246738, 8821749804,
  8835522027, 8848561047, 8860863951, 8872428010, 8883250297, 8893327745, 8902657190, 8911235304, 8919058590, 8926123432,
  8932426059, 8937962543, 8942728801, 8946720535, 8949933447, 8952362848, 8954003840, 8954851305, 8954899888, 8954143982,
  8952577718, 8950194936, 8946989174, 8942953641, 8938081279, 8932364532, 8925795425, 8918365531, 8910065921, 8900887114,
  8890819022, 8879850877, 8867971181, 8855167516, 8841426475, 8826733508, 8811072719, 8794426621, 8776775773, 8758098331,
  8738369384, 8717559235, 8696273438, 8674519915, 8652285287, 8629550570, 8606323705, 8582601811, 8558475584, 8533770723,
  8508567515, 8482862947, 8456653967, 8429937479, 8402710346, 8374969385, 8346711371, 8317927128, 8288619244, 8258784351,
  8228419031, 8197519817, 8166083190, 8134099387, 8101570981, 8068494291, 8034865591, 8000681072, 7965930413, 7930616173,
  7894734388, 7858281003, 7821251909, 7783642931, 7745449825, 7706668275, 7667286968, 7627308376, 7586727961, 7545541104,
  7503743105, 7461329183, 7418382244, 7374970666, 7330913111, 7286219191, 7240868627, 7194855918, 7148190852, 7100852341,
  7052834592, 7004226721, 6954927536, 6904930856, 6854230405, 6802819745, 6750692321, 6697841456, 6644277447, 6589976131,
  6534930387, 6479132899, 6422594222, 6365288675, 6307208469, 6248364312, 6188729266, 6128352524, 6067187227, 6005205119,
  5942397195, 5878754177, 5814266569, 5748945481, 5682760002, 5615699850, 5547754485, 5478913026, 5409186785, 5338541748,
  5266966058, 5194447527, 5121007897, 5046618018, 4971212507, 4894831912, 4817449761, 4739028939, 4659595305, 4579088699,
  4497544545, 4414888448, 4331141609, 4246275236, 4160268506, 4073105509, 3984761972, 3895212418, 3804437950, 3712414933,
  3619118867, 3524526028, 3428604105, 3331349062, 3232705568, 3132641794, 3031124182, 2928116998, 2823582047, 2717479549,
  2609765949, 2500395822, 2389319829, 2276496524, 2161854043, 2045330588, 1926859130, 1806366147, 1683770950, 1558985114,
  1431910077, 1302440279, 1170444625, 1035782150, 898290752, 757780845, 614029908, 466766281, 315658186, 160285156,
  0]

private def eVec130 : List Nat :=
[0, 18889964, 37600206, 56130155, 74479260, 92646988, 110632827, 128436283, 146056878, 163494155,
  180747673, 197817010, 214701761, 231401538, 247915969, 264244701, 280387393, 296343726, 312113393, 327696104,
  343091583, 358299572, 373319827, 388152117, 402796228, 417251959, 431519124, 445597552, 459487083, 473187572,
  486698890, 500020916, 513153546, 526096688, 538850262, 551414201, 563788449, 575972964, 587967715, 599772681,
  611387857, 622813244, 634048857, 645094723, 655950877, 666617368, 677094252, 687381597, 697479482, 707387996,
  717107235, 726637309, 735978333, 745131763, 754099041, 762881599, 771480859, 779898229, 788135111, 796192890,
  804072947, 811776647, 819305347, 826660393, 833843121, 840854857, 847696916, 854370603, 860877214, 867218033,
  873394335, 879407387, 885258445, 890948753, 896479549, 901852060, 907067503, 912127087, 917032011, 921783463,
  926382625, 930830669, 935128756, 939278040, 943279666, 947134770, 950844478, 954409910, 957832174, 961112373,
  964251599, 967250936, 970111461, 972834241, 975420336, 977870798, 980186669, 982368985, 984418773, 986337053,
  988124837, 989783127, 991312921, 992715207, 993990965, 995141169, 996166785, 997068771, 997848077, 998505649,
  999042421, 999459324, 999757279, 999937202, 1000000000, 999946574, 999777819, 999494621, 999097861, 998588412,
  997967142, 997234910, 996392570, 995440968, 994380946, 993213338, 991938970, 990558665, 989073236, 987483494,
  985790239, 983994269, 982096374, 980097337, 977997937, 975798945, 973501128, 971105246, 968612053, 966022297,
  963336723, 960556066, 957681058, 954712425, 951650886, 948497158, 945251948, 941915961, 938489895, 934974442,
  931370291, 927678123, 923898616, 920032441, 916080266, 912042751, 907920553, 903714324, 899424710, 895052353,
  890597888, 886061948, 881445159, 876748143, 871971517, 867115894, 862181882, 857170082, 852081094, 846915512,
  841673924, 836356916, 830965067, 825498953, 819959146, 814346211, 808660713, 802903208, 797074252, 791174393,
  785204176, 779164144, 773124112, 767084080, 761044048, 755004016, 748963984, 742923952, 736883920, 730843888,
  724803856, 718763824, 712723792, 706683760, 700643728, 694603696, 688563664, 682523632, 676483600, 670443568,
  664403536, 658363504, 652323472, 646283440, 640243408, 634203376, 628163344, 622123312, 616083280, 610043248,
  604003216, 597963184, 591923152, 585883120, 579843088, 573803056, 567763024, 561722992, 555682960, 549642928,
  543602896, 537562864, 531522832, 525482800, 519442768, 513402736, 507362704, 501322672, 495282640, 489242608,
  483202576, 477162544, 471122512, 465082480, 459042448, 453002416, 446962384, 440922352, 434882320, 428842288,
  422802256, 416762224, 410722192, 404682160, 398642128, 392602096, 386562064, 380522032, 374482000, 368441968,
  362401936, 356361904, 350321872, 344281840, 338241808, 332201776, 326161744, 320121712, 314081680, 308041648,
  302001616, 295961584, 289921552, 283881520, 277841488, 271801456, 265761424, 259721392, 253681360, 247641328,
  241601296, 235561264, 229521232, 223481200, 217441168, 211401136, 205361104, 199321072, 193281040, 187241008,
  181200976, 175160944, 169120912, 163080880, 157040848, 151000816, 144960784, 138920752, 132880720, 126840688,
  120800656, 114760624, 108720592, 102680560, 96640528, 90600495, 84560462, 78520429, 72480396, 66440363,
  60400330, 54360297, 48320264, 42280231, 36240198, 30200165, 24160132, 18120099, 12080066, 6040033,
  0]

private def u130 : List Nat :=
[0, 113063408, 225413003, 337048786, 447970746, 558178858, 667673078, 776453349, 884519597, 991871729,
  1098509638, 1204433195, 1309642256, 1414136654, 1517916203, 1620980697, 1723329906, 1824963578, 1925881438, 2026083186,
  2125568496, 2224337016, 2322388367, 2419722140, 2516337897, 2612235171, 2707413461, 2801872234, 2895610920, 2988628913,
  3080925568, 3172500200, 3263352083, 3353480446, 3442884471, 3531563293, 3619515995, 3706741607, 3793239099, 3879007383,
  3964045305, 4048351642, 4131925098, 4214764299, 4296867786, 4378234007, 4458861311, 4538747938, 4617892005, 4696291496,
  4773944241, 4850847897, 4926999908, 5002402397, 5077057532, 5150967361, 5224133771, 5296558694, 5368244026, 5439192346,
  5509404873, 5578883432, 5647629813, 5715645769, 5782933013, 5849493224, 5915328041, 5980439067, 6044827822, 6108495834,
  6171444592, 6233675550, 6295190122, 6355989685, 6416075529, 6475448956, 6534111228, 6592063570, 6649307167, 6705843116,
  6761672525, 6816796463, 6871215960, 6924932006, 6977945552, 7030257509, 7081868746, 7132780041, 7182992183, 7232505920,
  7281321960, 7329440969, 7376863571, 7423591023, 7469625098, 7514966160, 7559614645, 7603570830, 7646834947, 7689407301,
  7731288033, 7772477238, 7812975696, 7852783403, 7891900307, 7930326308, 7968061258, 8005104959, 8041457163, 8077117704,
  8112086231, 8146362340, 8179945576, 8212835566, 8245031744, 8276533489, 8307340265, 8337451335, 8366866345, 8395584583,
  8423605126, 8450926989, 8477549122, 8503470411, 8528689835, 8553206145, 8577018020, 8600124070, 8622522832, 8644212940,
  8665192778, 8685460650, 8705014780, 8723853574, 8741975224, 8759377434, 8776058238, 8792015481, 8807246739, 8821749805,
  8835522028, 8848561048, 8860863952, 8872428011, 8883250298, 8893327746, 8902657191, 8911235305, 8919058591, 8926123433,
  8932426060, 8937962544, 8942728802, 8946720536, 8949933448, 8952362849, 8954003841, 8954851306, 8954899889, 8954143983,
  8952577719, 8950194937, 8946989175, 8942953642, 8938081280, 8932364533, 8925795426, 8918365532, 8910065922, 8900887115,
  8890819023, 8879850878, 8867971182, 8855167517, 8841426476, 8826733509, 8811072720, 8794426622, 8776775774, 8758098332,
  8738369385, 8717559236, 8696273439, 8674519916, 8652285288, 8629550571, 8606323706, 8582601812, 8558475585, 8533770724,
  8508567516, 8482862948, 8456653968, 8429937480, 8402710347, 8374969386, 8346711372, 8317927129, 8288619245, 8258784352,
  8228419032, 8197519818, 8166083191, 8134099388, 8101570982, 8068494292, 8034865592, 8000681073, 7965930414, 7930616174,
  7894734389, 7858281004, 7821251910, 7783642932, 7745449826, 7706668276, 7667286969, 7627308377, 7586727962, 7545541105,
  7503743106, 7461329184, 7418382245, 7374970667, 7330913112, 7286219192, 7240868628, 7194855919, 7148190853, 7100852342,
  7052834593, 7004226722, 6954927537, 6904930857, 6854230406, 6802819746, 6750692322, 6697841457, 6644277448, 6589976132,
  6534930388, 6479132900, 6422594223, 6365288676, 6307208470, 6248364313, 6188729267, 6128352525, 6067187228, 6005205120,
  5942397196, 5878754178, 5814266570, 5748945482, 5682760003, 5615699851, 5547754486, 5478913027, 5409186786, 5338541749,
  5266966059, 5194447528, 5121007898, 5046618019, 4971212508, 4894831913, 4817449762, 4739028940, 4659595306, 4579088700,
  4497544546, 4414888449, 4331141610, 4246275237, 4160268507, 4073105510, 3984761973, 3895212419, 3804437951, 3712414934,
  3619118868, 3524526029, 3428604106, 3331349063, 3232705569, 3132641795, 3031124183, 2928116999, 2823582048, 2717479550,
  2609765950, 2500395823, 2389319830, 2276496525, 2161854044, 2045330589, 1926859131, 1806366148, 1683770951, 1558985115,
  1431910078, 1302440280, 1170444626, 1035782151, 898290753, 757780846, 614029909, 466766282, 315658187, 160285157,
  0]

private def c172_out : List Nat :=
[0, 93783519, 186984252, 279602911, 371640187, 463096755, 553973300, 644270487, 733988934, 823129238,
  911692010, 999677839, 1087087359, 1173921121, 1260179563, 1345863167, 1430972394, 1515508232, 1599470647, 1682860074,
  1765676928, 1847921603, 1929594472, 2010695889, 2091226187, 2171185678, 2250574619, 2329393281, 2407641913, 2485320742,
  2562429976, 2638969799, 2714940338, 2790341735, 2865174108, 2939437554, 3013132146, 3086257898, 3158814838, 3230802971,
  3302222278, 3373072717, 3443354221, 3513066699, 3582210036, 3650784051, 3718788579, 3786223429, 3853088384, 3919383202,
  3985107615, 4050261836, 4114846477, 4178861090, 4242305287, 4305178564, 4367480387, 4429210283, 4490367659, 4550951891,
  4610962877, 4670399928, 4729262322, 4787549305, 4845260090, 4902393857, 4958949751, 5014926982, 5070324624, 5125141715,
  5179377257, 5233030318, 5286099822, 5338584654, 5390483768, 5441795967, 5492520348, 5542655740, 5592200814, 5641154196,
  5689514468, 5737280163, 5784449888, 5831022078, 5876995117, 5922367337, 5967137017, 6011302512, 6054861987, 6097813551,
  6140155251, 6181885272, 6223001641, 6263502015, 6303384301, 6342646264, 6381285466, 6419299634, 6456686157, 6493442646,
  6529566294, 6565054431, 6599904237, 6634112786, 6667677077, 6700593985, 6732860255, 6764472541, 6795427378, 6825721178,
  6855350238, 6884310686, 6912598650, 6940209958, 6967140277, 6993385103, 7018939752, 7043799343, 7067958792, 7091412790,
  7114155796, 7136182012, 7157485433, 7178059671, 7197898013, 7216993395, 7235338366, 7252925047, 7269745090, 7285789620,
  7301049198, 7315513674, 7329172136, 7342012786, 7354022788, 7365188078, 7375493083, 7384920369, 7393450118, 7401058489,
  7408282496, 7415120433, 7421570569, 7427631164, 7433362057, 7438790494, 7443822054, 7448454934, 7452683045, 7456508812,
  7459930376, 7462945857, 7465553354, 7467746560, 7469527926, 7470895491, 7471847274, 7472381273, 7472490942, 7472169652,
  7471424445, 7470262448, 7468663050, 7466619392, 7464148021, 7461242046, 7457904006, 7454155590, 7449961023, 7445313161,
  7440214496, 7434672455, 7428674833, 7422219200, 7415303088, 7407924019, 7400079473, 7391772005, 7382999065, 7373752900,
  7364030854, 7353835515, 7343164195, 7332024813, 7320403988, 7308282732, 7295668985, 7282559862, 7269046057, 7254953266,
  7240361772, 7225268560, 7209670575, 7193564718, 7176947848, 7159816780, 7142168285, 7123993185, 7105294063, 7086067548,
  7066310219, 7046018606, 7025189185, 7003812190, 6981890191, 6959419502, 6936396394, 6912817054, 6888671157, 6863961258,
  6838683388, 6812833488, 6786407445, 6759401079, 6731810142, 6703630314, 6674850276, 6645472496, 6615492431, 6584905457,
  6553706869, 6521891880, 6489543391, 6456729775, 6423269688, 6389172736, 6354418634, 6319001877, 6282932245, 6246188644,
  6208765273, 6170751244, 6132045356, 6092641422, 6052533159, 6011714122, 5970177748, 5927917352, 5884943223, 5841231191,
  5796774126, 5751564703, 5705613467, 5658894730, 5611400692, 5563142052, 5514091862, 5464299304, 5413717509, 5362318210,
  5310092391, 5257030762, 5203123814, 5148382645, 5092776331, 5036294577, 4978926828, 4920662190, 4861511959, 4801442105,
  4740440756, 4678495706, 4615628680, 4551810510, 4486975793, 4421165058, 4354351812, 4286498918, 4217632213, 4147691513,
  4076712217, 4004619903, 3931435745, 3857130922, 3781684581, 3705080780, 3627295211, 3548302360, 3468083293, 3386614334,
  3303870940, 3219829340, 3134457175, 3047750354, 2959653491, 2870134695, 2779160342, 2686694626, 2592699275, 2497134423,
  2399956423, 2301119747, 2200574944, 2098280441, 1994164234, 1888164367, 1780213632, 1670238303, 1558157454, 1443882384,
  1327314207, 1208346971, 1086849104, 962679044, 835673922, 705643128, 572362710, 435558858, 294896212, 149947144,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 310 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 180 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 51787824 52189280 1000000 tailC_130_1024 180 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 102683915138 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    102683915138 * 401456 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 310, (runPrimalTours 310 130 1024 40 (gsInitList180 310)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 310) (b := 130) (epsP := 1024) (s_sub_b := 180) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 51787824) (bp := 52189280) (p := 401456) (q := 1000000)
    (D := 1000000000) (A := 102683915138) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 310 172 44000 10 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 138) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 310 W14_D_FIN W14_EPS_172 (runCone 310 w14OuterCone c172_out) = 93783516 := by
  change gsClosingVal 310 172 44000 c172_out = 93783516
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 93783516 D24 (16362103 * 16362103) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 310 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 310 310 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 310 310 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 310, (gsSchedUQ24_180 310 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 310 w14OuterStages = (runPrimalTours 310 172 W14_EPS_172 10 (runPrimalTours 310 130 W14_EPS_PRE 40 (gsInitList180 310))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 310 w14OuterStages = (runPrimalTours 310 172 44000 10 (runPrimalTours 310 130 1024 40 (gsInitList180 310))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 10 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 310 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 310) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 310) (le_refl 310)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 310) (le_refl 310)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 93783516 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 310 W14_D_FIN W14_EPS_172
            (runCone 310 w14OuterCone (gsSchedUQ24_180 310 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 310 W14_D_FIN W14_EPS_172 (runCone 310 w14OuterCone c172_out) := hmono_n
      _ = 93783516 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((93783516 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((16362103 * 16362103 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
