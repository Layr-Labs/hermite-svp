import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 363` Hermite Multiplier (`gamma = 26252854 / 1000000 = 26.252854`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x14` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `109648301` (`gamma_exact = 26.252836 <= 26.252854`).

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
def W14_GAMMA_NUM : Nat := 26252854
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 14 W14_EPS_172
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
[0, 914371456, 1823691136, 2727959040, 3627175168, 4521339520, 5410452096, 6294512896, 7173521920, 8047479168,
  8916384640, 9780238336, 10639040256, 11492790400, 12341488768, 13185135360, 14023730176, 14857273216, 15685764480, 16509203968,
  17327591680, 18140927616, 18949211776, 19752444160, 20550624768, 21343753600, 22131830656, 22914855936, 23692829440, 24465751168,
  25233621120, 25996439296, 26754205696, 27506920320, 28254583168, 28997194240, 29734753536, 30467261056, 31194716800, 31917120768,
  32634472960, 33346773376, 34054022016, 34756218880, 35453363968, 36145457280, 36832498816, 37514488576, 38191426560, 38863312768,
  39530147200, 40191929856, 40848660736, 41500339840, 42146967168, 42788542720, 43425066496, 44056538496, 44682958720, 45304327168,
  45920643840, 46531908736, 47138121856, 47739283200, 48335392768, 48926450560, 49512456576, 50093410816, 50669313280, 51240163968,
  51805962880, 52366710016, 52922405376, 53473048960, 54018640768, 54559180800, 55094669056, 55625105536, 56150490240, 56670823168,
  57186104320, 57696333696, 58201511296, 58701637120, 59196711168, 59686733440, 60171703936, 60651622656, 61126489600, 61596304768,
  62061068160, 62520779776, 62975439616, 63425047680, 63869603968, 64309108480, 64743561216, 65172962176, 65597311360, 66016608768,
  66430854400, 66840048256, 67244190336, 67643280640, 68037319168, 68426305920, 68810240896, 69189124096, 69562955520, 69931735168,
  70295463040, 70654139136, 71007763456, 71356336000, 71699856768, 72038325760, 72371742976, 72700108416, 73023422080, 73341683968,
  73654894080, 73963052416, 74266158976, 74564213760, 74857216768, 75145168000, 75428067456, 75705915136, 75978711040, 76246455168,
  76509147520, 76766788096, 77019376896, 77266913920, 77509399168, 77746832640, 77979214336, 78206544256, 78428822400, 78646048768,
  78858223360, 79065346176, 79267417216, 79464436480, 79656403968, 79843319680, 80025183616, 80201995776, 80373756160, 80540464768,
  80702121600, 80858726656, 81010279936, 81156781440, 81298231168, 81434629120, 81565975296, 81692269696, 81813512320, 81929703168,
  82040842240, 82146929536, 82247965056, 82343948800, 82434880768, 82520760960, 82601589376, 82677366016, 82748090880, 82813763968,
  82874385280, 82929954816, 82980472576, 83025938560, 83066352768, 83101715200, 83132025856, 83157284736, 83177491840, 83192647168,
  83202750720, 83207802496, 83207802496, 83202750720, 83192647168, 83177491840, 83157284736, 83132025856, 83101715200, 83066352768,
  83025938560, 82980472576, 82929954816, 82874385280, 82813763968, 82748090880, 82677366016, 82601589376, 82520760960, 82434880768,
  82343948800, 82247965056, 82146929536, 82040842240, 81929703168, 81813512320, 81692269696, 81565975296, 81434629120, 81298231168,
  81156781440, 81010279936, 80858726656, 80702121600, 80540464768, 80373756160, 80201995776, 80025183616, 79843319680, 79656403968,
  79464436480, 79267417216, 79065346176, 78858223360, 78646048768, 78428822400, 78206544256, 77979214336, 77746832640, 77509399168,
  77266913920, 77019376896, 76766788096, 76509147520, 76246455168, 75978711040, 75705915136, 75428067456, 75145168000, 74857216768,
  74564213760, 74266158976, 73963052416, 73654894080, 73341683968, 73023422080, 72700108416, 72371742976, 72038325760, 71699856768,
  71356336000, 71007763456, 70654139136, 70295463040, 69931735168, 69562955520, 69189124096, 68810240896, 68426305920, 68037319168,
  67643280640, 67244190336, 66840048256, 66430854400, 66016608768, 65597311360, 65172962176, 64743561216, 64309108480, 63869603968,
  63425047680, 62975439616, 62520779776, 62061068160, 61596304768, 61126489600, 60651622656, 60171703936, 59686733440, 59196711168,
  58701637120, 58201511296, 57696333696, 57186104320, 56670823168, 56150490240, 55625105536, 55094669056, 54559180800, 54018640768,
  53473048960, 52922405376, 52366710016, 51805962880, 51240163968, 50669313280, 50093410816, 49512456576, 48926450560, 48335392768,
  47739283200, 47138121856, 46531908736, 45920643840, 45304327168, 44682958720, 44056538496, 43425066496, 42788542720, 42146967168,
  41500339840, 40848660736, 40191929856, 39530147200, 38863312768, 38191426560, 37514488576, 36832498816, 36145457280, 35453363968,
  34756218880, 34054022016, 33346773376, 32634472960, 31917120768, 31194716800, 30467261056, 29734753536, 28997194240, 28254583168,
  27506920320, 26754205696, 25996439296, 25233621120, 24465751168, 23692829440, 22914855936, 22131830656, 21343753600, 20550624768,
  19752444160, 18949211776, 18140927616, 17327591680, 16509203968, 15685764480, 14857273216, 14023730176, 13185135360, 12341488768,
  11492790400, 10639040256, 9780238336, 8916384640, 8047479168, 7173521920, 6294512896, 5410452096, 4521339520, 3627175168,
  2727959040, 1823691136, 914371456, 0]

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
[0, 131762685, 262803449, 393122402, 522719661, 651595352, 779749605, 907182560, 1033894361, 1159885158,
  1285155107, 1409704370, 1533533112, 1656641503, 1779029717, 1900697932, 2021646330, 2141875101, 2261384446, 2380174569,
  2498245674, 2615597967, 2732231654, 2848146942, 2963344036, 3077823141, 3191584467, 3304628222, 3416954612, 3528563840,
  3639456108, 3749631613, 3859090549, 3967833108, 4075859477, 4183169839, 4289764373, 4395643251, 4500806642, 4605254708,
  4708987606, 4812005485, 4914308491, 5015896763, 5116770432, 5216929621, 5316374443, 5415105002, 5513121394, 5610423704,
  5707012006, 5802886362, 5898046824, 5992493433, 6086226216, 6179245187, 6271550346, 6363141682, 6454019170, 6544182766,
  6633632413, 6722368037, 6810389545, 6897696830, 6984289763, 7070168200, 7155331974, 7239780899, 7323514769, 7406533354,
  7488836402, 7570423638, 7651294762, 7731449448, 7810887344, 7889608071, 7967611220, 8044896353, 8121463003, 8197310669,
  8272438818, 8346846880, 8420534249, 8493500280, 8565744289, 8637265548, 8708063287, 8778136688, 8847484886, 8916106964,
  8984001952, 9051168820, 9117606480, 9183313778, 9248289491, 9312532323, 9376040900, 9438813763, 9500849360, 9562146040,
  9622702043, 9682515486, 9741584353, 9799906474, 9857479506, 9914300893, 9970372758, 10025697269, 10080276474, 10134112260,
  10187206559, 10239561267, 10291178963, 10342060866, 10392208801, 10441624558, 10490309890, 10538266511, 10585496098, 10632000291,
  10677780693, 10722838824, 10767176212, 10810794346, 10853694680, 10895878628, 10937347567, 10978102787, 11018145590, 11057477238,
  11096098956, 11134011929, 11171217254, 11207716039, 11243509353, 11278598226, 11312983648, 11346666570, 11379647903, 11411928516,
  11443509187, 11474390705, 11504573818, 11534059234, 11562847619, 11590939597, 11618336425, 11645039876, 11671050314, 11696368175,
  11720993736, 11744927229, 11768168959, 11790719067, 11812577648, 11833745482, 11854222565, 11874008845, 11893104222, 11911508548,
  11929221625, 11946243205, 11962573122, 11978211025, 11993156511, 12007409123, 12020968489, 12033834043, 12046005164, 12057481316,
  12068261762, 12078346148, 12087733762, 12096423681, 12104414920, 12111706429, 12118297094, 12124185894, 12129371580, 12133852831,
  12137628257, 12140696395, 12143055879, 12144705093, 12145642341, 12145865847, 12145374017, 12144165043, 12142236629, 12139586809,
  12136213428, 12132114062, 12127286504, 12121728103, 12115436499, 12108408779, 12100642215, 12092133878, 12082880702, 12072879523,
  12062127013, 12050619675, 12038353893, 12025325897, 12011531757, 11996967391, 11981628501, 11965510789, 11948609567, 11930919935,
  11912436776, 11893154735, 11873068205, 11852171317, 11830457911, 11807921525, 11784555368, 11760352382, 11735305011, 11709405280,
  11682644762, 11655014528, 11626505097, 11597106381, 11566807612, 11535597292, 11503463003, 11470391338, 11436367747, 11401376334,
  11365399612, 11328418140, 11290410074, 11251350503, 11211209730, 11170593309, 11129509162, 11087943910, 11045878569, 11003321080,
  10960268562, 10916811711, 10872776226, 10828242394, 10783207202, 10737667598, 10691620486, 10645062729, 10597991144, 10550402506,
  10502287639, 10453649131, 10404483614, 10354787670, 10304557832, 10253790581, 10202476154, 10150617124, 10098209810, 10045250486,
  9991735344, 9937654061, 9883009197, 9827796788, 9772012779, 9715653061, 9658713459, 9601189729, 9543077555, 9484365624,
  9425056408, 9365145369, 9304627888, 9243499265, 9181754719, 9119477156, 9056734954, 8993346775, 8929322231, 8864641043,
  8799297710, 8733302020, 8666632885, 8599284512, 8531346017, 8462716208, 8393388904, 8323357829, 8252616545, 8181158497,
  8108977008, 8036082375, 7962450435, 7888074067, 7812945955, 7737076654, 7660440483, 7583029653, 7504854872, 7425889202,
  7346181836, 7265685915, 7184373183, 7102234635, 7019260993, 6935442761, 6850791049, 6765274946, 6678884170, 6591608181,
  6503436098, 6414379233, 6324403572, 6233497258, 6141648103, 6048877849, 5955157346, 5860421211, 5764709992, 5667997217,
  5570245771, 5471481513, 5371644283, 5270769505, 5168782784, 5065705321, 4961508324, 4856170970, 4749677349, 4642003188,
  4533123010, 4423017918, 4311664277, 4199037587, 4085114124, 3969861577, 3853275910, 3735301792, 3615907394, 3495059158,
  3372721350, 3248855775, 3123422653, 2996378429, 2867677678, 2737271061, 2605117132, 2471144027, 2335289948, 2197487866,
  2057664259, 1915738438, 1771621978, 1625216317, 1476415895, 1325089617, 1171096518, 1014274496, 854433965, 691352404,
  524758153, 354319434, 179615780, 0]

private def eVec130 : List Nat :=
[0, 14800234, 29497272, 44090618, 58579788, 72964313, 87243737, 101417617, 115485523, 129447038,
  143301757, 157049289, 170689254, 184221285, 197645026, 210960134, 224166278, 237263136, 250250401, 263127774,
  275894969, 288551710, 301097733, 313532783, 325856615, 338068998, 350169707, 362158529, 374035260, 385799708,
  397451687, 408991024, 420417553, 431731117, 442931571, 454018776, 464992603, 475852931, 486599648, 497232651,
  507751845, 518157143, 528448465, 538625741, 548688908, 558637910, 568472699, 578193236, 587799487, 597291426,
  606669035, 615932302, 625081224, 634115801, 643036044, 651841968, 660533595, 669110954, 677574079, 685923013,
  694157801, 702278498, 710285163, 718177860, 725956661, 733621642, 741172885, 748610478, 755934513, 763145089,
  770242309, 777226282, 784097121, 790854946, 797499878, 804032046, 810451584, 816758629, 822953323, 829035812,
  835006247, 840864784, 846611582, 852246804, 857770619, 863183199, 868484718, 873675357, 878755299, 883724731,
  888583845, 893332833, 897971895, 902501232, 906921048, 911231552, 915432955, 919525473, 923509322, 927384723,
  931151902, 934811084, 938362499, 941806380, 945142963, 948372486, 951495772, 954513638, 957426896, 960236350,
  962942799, 965547034, 968049843, 970452005, 972754295, 974957481, 977062325, 979069583, 980980007, 982794341,
  984513325, 986137691, 987668168, 989105478, 990450337, 991703458, 992865544, 993937297, 994919412, 995812578,
  996617479, 997334794, 997965198, 998509358, 998967937, 999341595, 999630985, 999836754, 999959547, 1000000000,
  999958748, 999836419, 999633637, 999351021, 998989184, 998548737, 998030283, 997434423, 996761753, 996012863,
  995188339, 994288764, 993314714, 992266762, 991145478, 989951424, 988685162, 987347246, 985938227, 984458652,
  982909065, 981290003, 979602002, 977845591, 976021296, 974129641, 972171142, 970146315, 968055669, 965899710,
  963678942, 961393862, 959044966, 956632744, 954157683, 951620267, 949020975, 946360284, 943638665, 940856588,
  938014517, 935112914, 932152236, 929132939, 926055473, 922920286, 919727821, 916478520, 913172818, 909811152,
  906393950, 902921639, 899394645, 895813387, 892178284, 888489748, 884748191, 880954022, 877107644, 873209460,
  869259867, 865259261, 861208036, 857106579, 852955278, 848754515, 844504672, 840206126, 835859252, 831464420,
  827022001, 822532361, 817995861, 813412864, 808783726, 804108803, 799388446, 794623006, 789812828, 784958258,
  780059637, 775117303, 770131593, 765102840, 760031375, 754917528, 749761624, 744563986, 739324936, 734044792,
  728723871, 723362485, 717960947, 712519564, 707038645, 701557726, 696076807, 690595888, 685114969, 679634050,
  674153131, 668672212, 663191293, 657710374, 652229455, 646748536, 641267617, 635786698, 630305779, 624824860,
  619343941, 613863022, 608382103, 602901184, 597420265, 591939346, 586458427, 580977508, 575496589, 570015670,
  564534751, 559053832, 553572913, 548091994, 542611075, 537130156, 531649237, 526168318, 520687399, 515206480,
  509725560, 504244640, 498763720, 493282800, 487801880, 482320960, 476840040, 471359120, 465878200, 460397280,
  454916360, 449435440, 443954520, 438473600, 432992680, 427511760, 422030840, 416549920, 411069000, 405588080,
  400107160, 394626240, 389145320, 383664400, 378183480, 372702560, 367221640, 361740720, 356259800, 350778880,
  345297960, 339817040, 334336120, 328855200, 323374280, 317893360, 312412440, 306931520, 301450600, 295969680,
  290488760, 285007840, 279526920, 274046000, 268565080, 263084160, 257603240, 252122320, 246641400, 241160480,
  235679560, 230198640, 224717720, 219236800, 213755880, 208274960, 202794040, 197313120, 191832200, 186351280,
  180870360, 175389440, 169908520, 164427600, 158946680, 153465760, 147984840, 142503920, 137023000, 131542080,
  126061160, 120580240, 115099320, 109618400, 104137480, 98656560, 93175640, 87694720, 82213800, 76732880,
  71251960, 65771040, 60290120, 54809200, 49328280, 43847360, 38366440, 32885520, 27404600, 21923680,
  16442760, 10961840, 5480920, 0]

private def u130 : List Nat :=
[0, 131762686, 262803450, 393122403, 522719662, 651595353, 779749606, 907182561, 1033894362, 1159885159,
  1285155108, 1409704371, 1533533113, 1656641504, 1779029718, 1900697933, 2021646331, 2141875102, 2261384447, 2380174570,
  2498245675, 2615597968, 2732231655, 2848146943, 2963344037, 3077823142, 3191584468, 3304628223, 3416954613, 3528563841,
  3639456109, 3749631614, 3859090550, 3967833109, 4075859478, 4183169840, 4289764374, 4395643252, 4500806643, 4605254709,
  4708987607, 4812005486, 4914308492, 5015896764, 5116770433, 5216929622, 5316374444, 5415105003, 5513121395, 5610423705,
  5707012007, 5802886363, 5898046825, 5992493434, 6086226217, 6179245188, 6271550347, 6363141683, 6454019171, 6544182767,
  6633632414, 6722368038, 6810389546, 6897696831, 6984289764, 7070168201, 7155331975, 7239780900, 7323514770, 7406533355,
  7488836403, 7570423639, 7651294763, 7731449449, 7810887345, 7889608072, 7967611221, 8044896354, 8121463004, 8197310670,
  8272438819, 8346846881, 8420534250, 8493500281, 8565744290, 8637265549, 8708063288, 8778136689, 8847484887, 8916106965,
  8984001953, 9051168821, 9117606481, 9183313779, 9248289492, 9312532324, 9376040901, 9438813764, 9500849361, 9562146041,
  9622702044, 9682515487, 9741584354, 9799906475, 9857479507, 9914300894, 9970372759, 10025697270, 10080276475, 10134112261,
  10187206560, 10239561268, 10291178964, 10342060867, 10392208802, 10441624559, 10490309891, 10538266512, 10585496099, 10632000292,
  10677780694, 10722838825, 10767176213, 10810794347, 10853694681, 10895878629, 10937347568, 10978102788, 11018145591, 11057477239,
  11096098957, 11134011930, 11171217255, 11207716040, 11243509354, 11278598227, 11312983649, 11346666571, 11379647904, 11411928517,
  11443509188, 11474390706, 11504573819, 11534059235, 11562847620, 11590939598, 11618336426, 11645039877, 11671050315, 11696368176,
  11720993737, 11744927230, 11768168960, 11790719068, 11812577649, 11833745483, 11854222566, 11874008846, 11893104223, 11911508549,
  11929221626, 11946243206, 11962573123, 11978211026, 11993156512, 12007409124, 12020968490, 12033834044, 12046005165, 12057481317,
  12068261763, 12078346149, 12087733763, 12096423682, 12104414921, 12111706430, 12118297095, 12124185895, 12129371581, 12133852832,
  12137628258, 12140696396, 12143055880, 12144705094, 12145642342, 12145865848, 12145374018, 12144165044, 12142236630, 12139586810,
  12136213429, 12132114063, 12127286505, 12121728104, 12115436500, 12108408780, 12100642216, 12092133879, 12082880703, 12072879524,
  12062127014, 12050619676, 12038353894, 12025325898, 12011531758, 11996967392, 11981628502, 11965510790, 11948609568, 11930919936,
  11912436777, 11893154736, 11873068206, 11852171318, 11830457912, 11807921526, 11784555369, 11760352383, 11735305012, 11709405281,
  11682644763, 11655014529, 11626505098, 11597106382, 11566807613, 11535597293, 11503463004, 11470391339, 11436367748, 11401376335,
  11365399613, 11328418141, 11290410075, 11251350504, 11211209731, 11170593310, 11129509163, 11087943911, 11045878570, 11003321081,
  10960268563, 10916811712, 10872776227, 10828242395, 10783207203, 10737667599, 10691620487, 10645062730, 10597991145, 10550402507,
  10502287640, 10453649132, 10404483615, 10354787671, 10304557833, 10253790582, 10202476155, 10150617125, 10098209811, 10045250487,
  9991735345, 9937654062, 9883009198, 9827796789, 9772012780, 9715653062, 9658713460, 9601189730, 9543077556, 9484365625,
  9425056409, 9365145370, 9304627889, 9243499266, 9181754720, 9119477157, 9056734955, 8993346776, 8929322232, 8864641044,
  8799297711, 8733302021, 8666632886, 8599284513, 8531346018, 8462716209, 8393388905, 8323357830, 8252616546, 8181158498,
  8108977009, 8036082376, 7962450436, 7888074068, 7812945956, 7737076655, 7660440484, 7583029654, 7504854873, 7425889203,
  7346181837, 7265685916, 7184373184, 7102234636, 7019260994, 6935442762, 6850791050, 6765274947, 6678884171, 6591608182,
  6503436099, 6414379234, 6324403573, 6233497259, 6141648104, 6048877850, 5955157347, 5860421212, 5764709993, 5667997218,
  5570245772, 5471481514, 5371644284, 5270769506, 5168782785, 5065705322, 4961508325, 4856170971, 4749677350, 4642003189,
  4533123011, 4423017919, 4311664278, 4199037588, 4085114125, 3969861578, 3853275911, 3735301793, 3615907395, 3495059159,
  3372721351, 3248855776, 3123422654, 2996378430, 2867677679, 2737271062, 2605117133, 2471144028, 2335289949, 2197487867,
  2057664260, 1915738439, 1771621979, 1625216318, 1476415896, 1325089618, 1171096519, 1014274497, 854433966, 691352405,
  524758154, 354319435, 179615781, 0]

private def c172_out : List Nat :=
[0, 109648304, 218698017, 327148452, 434998890, 542248580, 648896737, 754942539, 860385124, 965223591,
  1069456995, 1173084346, 1276104603, 1378516673, 1480319405, 1581511588, 1682091942, 1782059114, 1881411666, 1980148069,
  2078266687, 2175765755, 2272646640, 2368910691, 2464559241, 2559593603, 2654015431, 2747826527, 2841028135, 2933621481,
  3025607748, 3116988126, 3207763788, 3297935888, 3387505564, 3476473910, 3564842027, 3652610999, 3739781892, 3826355754,
  3912333589, 3997716358, 4082505055, 4166700710, 4250304229, 4333316472, 4415738389, 4497570886, 4578814878, 4659471400,
  4739541274, 4819025275, 4897924188, 4976238838, 5053969972, 5131118321, 5207684595, 5283669487, 5359073671, 5433897831,
  5508142634, 5581808696, 5654896616, 5727407003, 5799340448, 5870697583, 5941478960, 6011685017, 6081316236, 6150373079,
  6218856532, 6286766563, 6354103606, 6420868076, 6487060366, 6552680851, 6617729884, 6682207798, 6746114905, 6809451462,
  6872217739, 6934413986, 6996040431, 7057097281, 7117584720, 7177502875, 7236851887, 7295631876, 7353842937, 7411485145,
  7468558513, 7525063069, 7580998818, 7636365741, 7691163796, 7745392916, 7799053010, 7852143963, 7904665594, 7956617738,
  8008000204, 8058812775, 8109055210, 8158727239, 8207829076, 8256361333, 8304323562, 8351715375, 8398536268, 8444785707,
  8490463219, 8535568211, 8580100059, 8624058661, 8667443328, 8710253338, 8752487937, 8794146338, 8835227721, 8875731231,
  8915656078, 8955001336, 8993766044, 9031949202, 9069549879, 9106566999, 9142999447, 9178846177, 9214105993, 9248777990,
  9282860998, 9316353688, 9349254687, 9381562575, 9413275886, 9444393227, 9474913033, 9504833688, 9534153525, 9562870822,
  9590983933, 9618491025, 9645390205, 9671679521, 9697357158, 9722421143, 9746869133, 9770699036, 9793908616, 9816495435,
  9838457220, 9859791360, 9880495466, 9900566730, 9920002484, 9938799907, 9956956073, 9974467981, 9991332506, 10007546393,
  10023106295, 10038008748, 10052250165, 10065826841, 10078734906, 10090970486, 10102529410, 10113407345, 10123599788, 10133102054,
  10141909261, 10150016326, 10157417941, 10164108564, 10170082397, 10175333435, 10179855289, 10183641247, 10186684246, 10188976834,
  10190511132, 10191278792, 10191270939, 10190478134, 10188890227, 10186496306, 10183284573, 10179242192, 10174355099, 10168607721,
  10161982624, 10154459990, 10146015978, 10137187602, 10127973156, 10118370909, 10108379121, 10098057631, 10087433685, 10076412862,
  10064993359, 10053169087, 10040942471, 10028311652, 10015274750, 10001829864, 9987970687, 9973699670, 9959014852, 9943914252,
  9928395868, 9912453154, 9896079481, 9879281891, 9862067511, 9844415730, 9826319689, 9807795935, 9788837577, 9769447154,
  9749646355, 9729399405, 9708699160, 9687548112, 9665953688, 9643903683, 9621395667, 9598427172, 9574995720, 9551098791,
  9526738940, 9501913617, 9476615069, 9450840640, 9424592918, 9397869215, 9370677450, 9343004242, 9314830603, 9286164473,
  9257002967, 9227436779, 9197291605, 9166647728, 9135502133, 9103851765, 9071693525, 9039024272, 9005840821, 8972139943,
  8937912460, 8903160955, 8867882057, 8832072345, 8795728349, 8758846545, 8721417168, 8683442786, 8644919714, 8605844223,
  8566212500, 8526014220, 8485251938, 8443921685, 8402019402, 8359540976, 8316482227, 8272838907, 8228606696, 8183774275,
  8138344112, 8092311664, 8045672307, 7998421336, 7950553964, 7902153092, 7853287093, 7803774623, 7753625288, 7702818803,
  7651349663, 7599227648, 7546431664, 7492955910, 7438889498, 7384131227, 7328674910, 7272514264, 7215642844, 7158054087,
  7099741308, 7040714796, 6980950381, 6920440933, 6859179127, 6797175508, 6734404388, 6670857967, 6606546944, 6541444371,
  6475599430, 6408965252, 6341513570, 6273235368, 6204121356, 6134162025, 6063368473, 5991709776, 5919175639, 5845755507,
  5771438486, 5696235872, 5620113635, 5543059903, 5465062470, 5386143061, 5306272508, 5225385408, 5143522291, 5060656662,
  4976751385, 4891832297, 4805839214, 4718807535, 4630662838, 4541426297, 4451069091, 4359570367, 4266914183, 4173076231,
  4078030997, 3981759547, 3884238205, 3785442428, 3685348445, 3583923897, 3481164693, 3377015447, 3271444268, 3164417532,
  3055899433, 2945851699, 2834234465, 2721004083, 2606115024, 2489517838, 2371170952, 2251002362, 2128950112, 2004946994,
  1878919282, 1750786050, 1620458597, 1487838037, 1352818418, 1215268168, 1075045725, 931988220, 785905043, 636572242,
  483716007, 327000978, 165999527, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 363 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 233 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 66823290 67341300 1000000 tailC_130_1024 233 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 134056997001 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    134056997001 * 518010 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 363, (runPrimalTours 363 130 1024 40 (gsInitList180 363)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 363) (b := 130) (epsP := 1024) (s_sub_b := 233) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 66823290) (bp := 67341300) (p := 518010) (q := 1000000)
    (D := 1000000000) (A := 134056997001) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 363 172 44000 14 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 191) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 363 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 363 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 109648301 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 363 W14_D_FIN W14_EPS_172 (runCone 363 w14OuterCone c172_out) = 109648301 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 109648301 D24 (26252854 * 26252854) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 363 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 363 363 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 363 363 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 363, (gsSchedUQ24_180 363 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 363 w14OuterStages = (runPrimalTours 363 172 W14_EPS_172 14 (runPrimalTours 363 130 W14_EPS_PRE 40 (gsInitList180 363))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 363 w14OuterStages = (runPrimalTours 363 172 44000 14 (runPrimalTours 363 130 1024 40 (gsInitList180 363))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 14 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 363 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 363) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 363) (le_refl 363)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 363) (le_refl 363)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 109648301 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 363 W14_D_FIN W14_EPS_172
            (runCone 363 w14OuterCone (gsSchedUQ24_180 363 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 363 W14_D_FIN W14_EPS_172 (runCone 363 w14OuterCone c172_out) := hmono_n
      _ = 109648301 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((109648301 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((26252854 * 26252854 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
