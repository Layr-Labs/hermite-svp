import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 344` Hermite Multiplier (`gamma = 22102972 / 1000000 = 22.102972`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x15` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `103874859` (`gamma_exact = 22.102971 <= 22.102972`).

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
def W14_GAMMA_NUM : Nat := 22102972
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 15 W14_EPS_172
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
[0, 866379584, 1727707392, 2583983424, 3435207680, 4281380160, 5122500864, 5958569792, 6789586944, 7615552320,
  8436465920, 9252327744, 10063137792, 10868896064, 11669602560, 12465257280, 13255860224, 14041411392, 14821910784, 15597358400,
  16367754240, 17133098304, 17893390592, 18648631104, 19398819840, 20143956800, 20884041984, 21619075392, 22349057024, 23073986880,
  23793864960, 24508691264, 25218465792, 25923188544, 26622859520, 27317478720, 28007046144, 28691561792, 29371025664, 30045437760,
  30714798080, 31379106624, 32038363392, 32692568384, 33341721600, 33985823040, 34624872704, 35258870592, 35887816704, 36511711040,
  37130553600, 37744344384, 38353083392, 38956770624, 39555406080, 40148989760, 40737521664, 41321001792, 41899430144, 42472806720,
  43041131520, 43604404544, 44162625792, 44715795264, 45263912960, 45806978880, 46344993024, 46877955392, 47405865984, 47928724800,
  48446531840, 48959287104, 49466990592, 49969642304, 50467242240, 50959790400, 51447286784, 51929731392, 52407124224, 52879465280,
  53346754560, 53808992064, 54266177792, 54718311744, 55165393920, 55607424320, 56044402944, 56476329792, 56903204864, 57325028160,
  57741799680, 58153519424, 58560187392, 58961803584, 59358368000, 59749880640, 60136341504, 60517750592, 60894107904, 61265413440,
  61631667200, 61992869184, 62349019392, 62700117824, 63046164480, 63387159360, 63723102464, 64053993792, 64379833344, 64700621120,
  65016357120, 65327041344, 65632673792, 65933254464, 66228783360, 66519260480, 66804685824, 67085059392, 67360381184, 67630651200,
  67895869440, 68156035904, 68411150592, 68661213504, 68906224640, 69146184000, 69381091584, 69610947392, 69835751424, 70055503680,
  70270204160, 70479852864, 70684449792, 70883994944, 71078488320, 71267929920, 71452319744, 71631657792, 71805944064, 71975178560,
  72139361280, 72298492224, 72452571392, 72601598784, 72745574400, 72884498240, 73018370304, 73147190592, 73270959104, 73389675840,
  73503340800, 73611953984, 73715515392, 73814025024, 73907482880, 73995888960, 74079243264, 74157545792, 74230796544, 74298995520,
  74362142720, 74420238144, 74473281792, 74521273664, 74564213760, 74602102080, 74634938624, 74662723392, 74685456384, 74703137600,
  74715767040, 74723344704, 74725870592, 74723344704, 74715767040, 74703137600, 74685456384, 74662723392, 74634938624, 74602102080,
  74564213760, 74521273664, 74473281792, 74420238144, 74362142720, 74298995520, 74230796544, 74157545792, 74079243264, 73995888960,
  73907482880, 73814025024, 73715515392, 73611953984, 73503340800, 73389675840, 73270959104, 73147190592, 73018370304, 72884498240,
  72745574400, 72601598784, 72452571392, 72298492224, 72139361280, 71975178560, 71805944064, 71631657792, 71452319744, 71267929920,
  71078488320, 70883994944, 70684449792, 70479852864, 70270204160, 70055503680, 69835751424, 69610947392, 69381091584, 69146184000,
  68906224640, 68661213504, 68411150592, 68156035904, 67895869440, 67630651200, 67360381184, 67085059392, 66804685824, 66519260480,
  66228783360, 65933254464, 65632673792, 65327041344, 65016357120, 64700621120, 64379833344, 64053993792, 63723102464, 63387159360,
  63046164480, 62700117824, 62349019392, 61992869184, 61631667200, 61265413440, 60894107904, 60517750592, 60136341504, 59749880640,
  59358368000, 58961803584, 58560187392, 58153519424, 57741799680, 57325028160, 56903204864, 56476329792, 56044402944, 55607424320,
  55165393920, 54718311744, 54266177792, 53808992064, 53346754560, 52879465280, 52407124224, 51929731392, 51447286784, 50959790400,
  50467242240, 49969642304, 49466990592, 48959287104, 48446531840, 47928724800, 47405865984, 46877955392, 46344993024, 45806978880,
  45263912960, 44715795264, 44162625792, 43604404544, 43041131520, 42472806720, 41899430144, 41321001792, 40737521664, 40148989760,
  39555406080, 38956770624, 38353083392, 37744344384, 37130553600, 36511711040, 35887816704, 35258870592, 34624872704, 33985823040,
  33341721600, 32692568384, 32038363392, 31379106624, 30714798080, 30045437760, 29371025664, 28691561792, 28007046144, 27317478720,
  26622859520, 25923188544, 25218465792, 24508691264, 23793864960, 23073986880, 22349057024, 21619075392, 20884041984, 20143956800,
  19398819840, 18648631104, 17893390592, 17133098304, 16367754240, 15597358400, 14821910784, 14041411392, 13255860224, 12465257280,
  11669602560, 10868896064, 10063137792, 9252327744, 8436465920, 7615552320, 6789586944, 5958569792, 5122500864, 4281380160,
  3435207680, 2583983424, 1727707392, 866379584, 0]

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
[0, 124990217, 249261623, 372814422, 495648822, 617765028, 739163245, 859843683, 979806550, 1099052052,
  1217580393, 1335391773, 1452486390, 1568864438, 1684526109, 1799471590, 1913701065, 2027214711, 2140012702, 2252095205,
  2363462383, 2474114393, 2584051384, 2693273502, 2801780886, 2909573667, 3016651968, 3123015902, 3228665574, 3333601078,
  3437822500, 3541329914, 3644123383, 3746202958, 3847568679, 3948220574, 4048158657, 4147382929, 4245893378, 4343689978,
  4440772687, 4537141446, 4632796182, 4727736803, 4821963200, 4915475246, 5008272795, 5100355681, 5191723719, 5282376701,
  5372314398, 5461536558, 5550042906, 5637833142, 5724906940, 5811263948, 5896903787, 5981826048, 6066030294, 6149516056,
  6232282835, 6314330096, 6395657270, 6476263751, 6556148894, 6635312015, 6713752386, 6791469237, 6868461750, 6944729060,
  7020270251, 7095084351, 7169170331, 7242527103, 7315153513, 7387048338, 7458210282, 7528637971, 7598329946, 7667284655,
  7735500448, 7802975563, 7869708119, 7935696098, 8000937332, 8065429476, 8129169975, 8192160952, 8254404575, 8315902893,
  8376657791, 8436671202, 8495945022, 8554481830, 8612282845, 8669349892, 8725684762, 8781289206, 8836164939, 8890313638,
  8943736943, 8996436457, 9048413700, 9099670200, 9150207447, 9200026893, 9249129953, 9297518004, 9345192337, 9392154252,
  9438405012, 9483945842, 9528777927, 9572902364, 9616320261, 9659032687, 9701040672, 9742345206, 9782947240, 9822847685,
  9862047410, 9900547193, 9938347823, 9975450048, 10011854577, 10047562075, 10082573165, 10116889105, 10150511668, 10183441218,
  10215678192, 10247222865, 10278075470, 10308236312, 10337705532, 10366483225, 10394570171, 10421966366, 10448671758, 10474686247,
  10500009685, 10524641874, 10548582567, 10571831596, 10594388611, 10616253209, 10637424933, 10657903411, 10677688077, 10696778310,
  10715173574, 10732873132, 10749876630, 10766183356, 10781792387, 10796702738, 10810913359, 10824423136, 10837231048, 10849335846,
  10860736209, 10871430747, 10881417997, 10890696593, 10899264919, 10907121279, 10914263898, 10920691180, 10926401318, 10931392017,
  10935661309, 10939207040, 10942026786, 10944118341, 10945479052, 10946106560, 10945997952, 10945150500, 10943561275, 10941227211,
  10938145144, 10934311746, 10929723520, 10924376850, 10918267966, 10911392938, 10903747684, 10895327906, 10886129306, 10876147196,
  10865376677, 10853812630, 10841449701, 10828282283, 10814304507, 10799510213, 10783892939, 10767445894, 10750162020, 10732033761,
  10713053142, 10693211736, 10672500614, 10650910295, 10628430691, 10605051034, 10580759826, 10555544649, 10529392096, 10502287618,
  10474215317, 10445157707, 10415095347, 10384006393, 10351865934, 10318644274, 10284946965, 10250781930, 10216135790, 10180989561,
  10145351184, 10109217778, 10072680039, 10035563666, 9997948946, 9959832866, 9921212374, 9882084375, 9842445730, 9802293257,
  9761623731, 9720427976, 9678708580, 9636462175, 9593685343, 9550374617, 9506526478, 9462131163, 9417191245, 9371703043,
  9325662831, 9279066801, 9231904630, 9184178879, 9135885582, 9087020685, 9037580079, 8987559589, 8936954971, 8885761910,
  8833969091, 8781578987, 8728587060, 8674988691, 8620779180, 8565953746, 8510595295, 8454772205, 8398303138, 8341197706,
  8283435630, 8225011410, 8165934832, 8106184809, 8045755548, 7984736165, 7923025468, 7860617276, 7797505313, 7733683141,
  7669144205, 7603881828, 7537906307, 7471193479, 7403736223, 7335527223, 7266577034, 7196859976, 7126368258, 7055112589,
  6983066031, 6910277777, 6836700968, 6762307348, 6687087912, 6611033382, 6534134262, 6456401662, 6377804671, 6298333007,
  6217976130, 6136723159, 6054585406, 5971528857, 5887541655, 5802611612, 5716760470, 5629959079, 5542142056, 5453349949,
  5363556286, 5272723952, 5180878806, 5087960688, 4994005022, 4898937413, 4802779062, 4705501177, 4607082935, 4507508426,
  4406753377, 4304792311, 4201606331, 4097171802, 3991464224, 3884459873, 3776126438, 3666459883, 3555404877, 3442929591,
  3329000467, 3213581771, 3096635308, 2978121298, 2857996187, 2736214548, 2612727043, 2487492226, 2360438233, 2231503266,
  2100620296, 1967715802, 1832709093, 1695511745, 1556025196, 1414143886, 1269736720, 1122662733, 972759823, 819838404,
  663675955, 504000816, 340481209, 172696667, 0]

private def eVec130 : List Nat :=
[0, 16046446, 31968684, 47766217, 63438561, 78985246, 94405817, 109699836, 124866876, 139906526,
  154818387, 169602076, 184257222, 198783466, 213180466, 227447890, 241585418, 255592745, 269469577, 283215633,
  296830643, 310314350, 323666507, 336886881, 349975249, 362931398, 375755129, 388446252, 401004588, 413429968,
  425722235, 437881240, 449906847, 461798929, 473557367, 485182053, 496672890, 508029788, 519252668, 530341460,
  541296101, 552116540, 562802733, 573354644, 583772247, 594055523, 604204463, 614219063, 624099331, 633845280,
  643456932, 652934315, 662277467, 671486431, 680561259, 689502010, 698308748, 706981546, 715520484, 723925647,
  732197129, 740335027, 748339448, 756210503, 763948309, 771552992, 779024681, 786363512, 793569626, 800643171,
  807584299, 814393169, 821069945, 827614796, 834027896, 840309424, 846459565, 852478508, 858366448, 864123584,
  869750119, 875246261, 880612224, 885848225, 890954485, 895931230, 900778691, 905497862, 910089730, 914555274,
  918895466, 923111269, 927203642, 931173533, 935021884, 938749631, 942357701, 945847015, 949218486, 952473021,
  955611519, 958634873, 961543969, 964339685, 967022894, 969594460, 972055244, 974406097, 976647864, 978781385,
  980807492, 982727013, 984540766, 986249565, 987854217, 989355524, 990754281, 992051276, 993247293, 994343108,
  995339491, 996237208, 997037018, 997739673, 998345922, 998856505, 999272159, 999593613, 999821593, 999956818,
  1000000000, 999951848, 999813065, 999584348, 999266388, 998859872, 998365481, 997783892, 997115774, 996361794,
  995522612, 994598883, 993591258, 992500382, 991326896, 990071434, 988734629, 987317104, 985819481, 984242377,
  982586403, 980852165, 979040265, 977151301, 975185866, 973144548, 971027930, 968836593, 966571109, 964232051,
  961819984, 959335469, 956779063, 954151321, 951452790, 948684016, 945845537, 942937892, 939961611, 936917222,
  933805250, 930626215, 927380631, 924069012, 920691865, 917249694, 913743000, 910172278, 906538022, 902840719,
  899080856, 895258912, 891375367, 887430692, 883425360, 879359836, 875234584, 871050062, 866806727, 862505031,
  858145424, 853728350, 849254251, 844723567, 840136732, 835494179, 830796336, 826043629, 821236479, 816375305,
  811460522, 806492544, 801471780, 796398635, 791273512, 786096811, 780868929, 775590260, 770261194, 764882119,
  759453420, 753975478, 748448672, 742873378, 737249969, 731578816, 725907663, 720236510, 714565357, 708894204,
  703223051, 697551898, 691880745, 686209592, 680538439, 674867286, 669196133, 663524980, 657853827, 652182674,
  646511521, 640840368, 635169215, 629498062, 623826909, 618155756, 612484603, 606813450, 601142297, 595471144,
  589799991, 584128838, 578457685, 572786532, 567115379, 561444226, 555773073, 550101920, 544430767, 538759614,
  533088461, 527417308, 521746155, 516075002, 510403849, 504732696, 499061543, 493390390, 487719237, 482048084,
  476376931, 470705778, 465034625, 459363472, 453692319, 448021166, 442350012, 436678858, 431007704, 425336550,
  419665396, 413994242, 408323088, 402651934, 396980780, 391309626, 385638472, 379967318, 374296164, 368625010,
  362953856, 357282702, 351611548, 345940394, 340269240, 334598086, 328926932, 323255778, 317584624, 311913470,
  306242316, 300571162, 294900008, 289228854, 283557700, 277886546, 272215392, 266544238, 260873084, 255201930,
  249530776, 243859622, 238188468, 232517314, 226846160, 221175006, 215503852, 209832698, 204161544, 198490390,
  192819236, 187148082, 181476928, 175805774, 170134620, 164463466, 158792312, 153121158, 147450004, 141778850,
  136107696, 130436542, 124765388, 119094234, 113423080, 107751926, 102080772, 96409618, 90738464, 85067310,
  79396156, 73725002, 68053848, 62382694, 56711540, 51040386, 45369232, 39698078, 34026924, 28355770,
  22684616, 17013462, 11342308, 5671154, 0]

private def u130 : List Nat :=
[0, 124990218, 249261624, 372814423, 495648823, 617765029, 739163246, 859843684, 979806551, 1099052053,
  1217580394, 1335391774, 1452486391, 1568864439, 1684526110, 1799471591, 1913701066, 2027214712, 2140012703, 2252095206,
  2363462384, 2474114394, 2584051385, 2693273503, 2801780887, 2909573668, 3016651969, 3123015903, 3228665575, 3333601079,
  3437822501, 3541329915, 3644123384, 3746202959, 3847568680, 3948220575, 4048158658, 4147382930, 4245893379, 4343689979,
  4440772688, 4537141447, 4632796183, 4727736804, 4821963201, 4915475247, 5008272796, 5100355682, 5191723720, 5282376702,
  5372314399, 5461536559, 5550042907, 5637833143, 5724906941, 5811263949, 5896903788, 5981826049, 6066030295, 6149516057,
  6232282836, 6314330097, 6395657271, 6476263752, 6556148895, 6635312016, 6713752387, 6791469238, 6868461751, 6944729061,
  7020270252, 7095084352, 7169170332, 7242527104, 7315153514, 7387048339, 7458210283, 7528637972, 7598329947, 7667284656,
  7735500449, 7802975564, 7869708120, 7935696099, 8000937333, 8065429477, 8129169976, 8192160953, 8254404576, 8315902894,
  8376657792, 8436671203, 8495945023, 8554481831, 8612282846, 8669349893, 8725684763, 8781289207, 8836164940, 8890313639,
  8943736944, 8996436458, 9048413701, 9099670201, 9150207448, 9200026894, 9249129954, 9297518005, 9345192338, 9392154253,
  9438405013, 9483945843, 9528777928, 9572902365, 9616320262, 9659032688, 9701040673, 9742345207, 9782947241, 9822847686,
  9862047411, 9900547194, 9938347824, 9975450049, 10011854578, 10047562076, 10082573166, 10116889106, 10150511669, 10183441219,
  10215678193, 10247222866, 10278075471, 10308236313, 10337705533, 10366483226, 10394570172, 10421966367, 10448671759, 10474686248,
  10500009686, 10524641875, 10548582568, 10571831597, 10594388612, 10616253210, 10637424934, 10657903412, 10677688078, 10696778311,
  10715173575, 10732873133, 10749876631, 10766183357, 10781792388, 10796702739, 10810913360, 10824423137, 10837231049, 10849335847,
  10860736210, 10871430748, 10881417998, 10890696594, 10899264920, 10907121280, 10914263899, 10920691181, 10926401319, 10931392018,
  10935661310, 10939207041, 10942026787, 10944118342, 10945479053, 10946106561, 10945997953, 10945150501, 10943561276, 10941227212,
  10938145145, 10934311747, 10929723521, 10924376851, 10918267967, 10911392939, 10903747685, 10895327907, 10886129307, 10876147197,
  10865376678, 10853812631, 10841449702, 10828282284, 10814304508, 10799510214, 10783892940, 10767445895, 10750162021, 10732033762,
  10713053143, 10693211737, 10672500615, 10650910296, 10628430692, 10605051035, 10580759827, 10555544650, 10529392097, 10502287619,
  10474215318, 10445157708, 10415095348, 10384006394, 10351865935, 10318644275, 10284946966, 10250781931, 10216135791, 10180989562,
  10145351185, 10109217779, 10072680040, 10035563667, 9997948947, 9959832867, 9921212375, 9882084376, 9842445731, 9802293258,
  9761623732, 9720427977, 9678708581, 9636462176, 9593685344, 9550374618, 9506526479, 9462131164, 9417191246, 9371703044,
  9325662832, 9279066802, 9231904631, 9184178880, 9135885583, 9087020686, 9037580080, 8987559590, 8936954972, 8885761911,
  8833969092, 8781578988, 8728587061, 8674988692, 8620779181, 8565953747, 8510595296, 8454772206, 8398303139, 8341197707,
  8283435631, 8225011411, 8165934833, 8106184810, 8045755549, 7984736166, 7923025469, 7860617277, 7797505314, 7733683142,
  7669144206, 7603881829, 7537906308, 7471193480, 7403736224, 7335527224, 7266577035, 7196859977, 7126368259, 7055112590,
  6983066032, 6910277778, 6836700969, 6762307349, 6687087913, 6611033383, 6534134263, 6456401663, 6377804672, 6298333008,
  6217976131, 6136723160, 6054585407, 5971528858, 5887541656, 5802611613, 5716760471, 5629959080, 5542142057, 5453349950,
  5363556287, 5272723953, 5180878807, 5087960689, 4994005023, 4898937414, 4802779063, 4705501178, 4607082936, 4507508427,
  4406753378, 4304792312, 4201606332, 4097171803, 3991464225, 3884459874, 3776126439, 3666459884, 3555404878, 3442929592,
  3329000468, 3213581772, 3096635309, 2978121299, 2857996188, 2736214549, 2612727044, 2487492227, 2360438234, 2231503267,
  2100620297, 1967715803, 1832709094, 1695511746, 1556025197, 1414143887, 1269736721, 1122662734, 972759824, 819838405,
  663675956, 504000817, 340481210, 172696668, 0]

private def c172_m0 : List Nat :=
[0, 103874860, 207130170, 309767297, 411787591, 513192383, 613982987, 714161057, 813728396, 912686247,
  1011035836, 1108778345, 1205914966, 1302446870, 1398375213, 1493701132, 1588425720, 1682550079, 1776075293, 1869002428,
  1961332533, 2053066611, 2144205622, 2234750561, 2324702459, 2414062221, 2502830706, 2591008866, 2678597606, 2765597840,
  2852010605, 2937836722, 3023076966, 3107732122, 3191803015, 3275290392, 3358194984, 3440517501, 3522258636, 3603419063,
  3683999466, 3764000512, 3843422817, 3922266980, 4000533610, 4078223298, 4155336676, 4231874297, 4307836598, 4383224060,
  4458037146, 4532276842, 4605943116, 4679036402, 4751557115, 4823505649, 4894882377, 4965687653, 5035921810, 5105585160,
  5174677960, 5243200481, 5311152972, 5378535661, 5445348754, 5511592436, 5577266835, 5642372091, 5706908323, 5770875628,
  5834274080, 5897103692, 5959364492, 6021056485, 6082179652, 6142733951, 6202719315, 6262135653, 6320982850, 6379260725,
  6436969112, 6494107822, 6550676637, 6606675315, 6662103588, 6716961669, 6771250170, 6824968643, 6878116700, 6930693837,
  6982699520, 7034133276, 7084994512, 7135282604, 7184997450, 7234138361, 7282704615, 7330695458, 7378110104, 7424947731,
  7471207485, 7516888576, 7561990079, 7606511031, 7650450433, 7693807354, 7736580718, 7778769410, 7820372385, 7861388445,
  7901816687, 7941655939, 7980904873, 8019562116, 8057626249, 8095095805, 8131969391, 8168245442, 8203922342, 8238998423,
  8273471964, 8307341320, 8340604656, 8373260081, 8405305641, 8436739523, 8467559753, 8497763988, 8527350135, 8556315959,
  8584659022, 8612377051, 8639467435, 8665927786, 8691755295, 8716947293, 8741500960, 8765413370, 8788681523, 8811302293,
  8833272425, 8854588572, 8875247270, 8895244932, 8914577853, 8933242162, 8951233987, 8968549156, 8985183336, 9001132024,
  9016390534, 9030953986, 9044817296, 9057975156, 9070422024, 9082152102, 9093159385, 9103437484, 9112979687, 9121778930,
  9129827762, 9137118305, 9143642210, 9149390602, 9154354042, 9158522380, 9161884703, 9164429215, 9166143079, 9167012231,
  9167021098, 9166152246, 9164385857, 9161698090, 9158625959, 9155167758, 9151321756, 9147086213, 9142520968, 9137653267,
  9132388689, 9126725431, 9120657404, 9114187033, 9107312459, 9100031802, 9092343161, 9084240229, 9075725457, 9066796884,
  9057452529, 9047690390, 9037503921, 9026886493, 9015845148, 9004387013, 8992491477, 8980151681, 8967384172, 8954182059,
  8940547881, 8926503327, 8912012622, 8897068622, 8881673819, 8865835640, 8849541880, 8832790109, 8815577859, 8797902652,
  8779761968, 8761158362, 8742089284, 8722546981, 8702528797, 8682037320, 8661069862, 8639634342, 8617717379, 8595299985,
  8572390100, 8548984839, 8525174896, 8500785967, 8475898335, 8450508985, 8424614862, 8398212867, 8371299859, 8343872653,
  8315928020, 8287456781, 8258461521, 8228938868, 8198885401, 8168297650, 8137172091, 8105498958, 8073280821, 8040513994,
  8007194748, 7973319270, 7938877235, 7903871198, 7868297190, 7832151152, 7795428971, 7758126467, 7720239392, 7681763426,
  7642687250, 7603013332, 7562737129, 7521854017, 7480359291, 7438248164, 7395603537, 7352493783, 7308737558, 7264344468,
  7219294228, 7173581333, 7127215563, 7080175824, 7032456315, 6984146148, 6935144122, 6885444050, 6835039649, 6783924474,
  6732091962, 6679535428, 6626265161, 6572256991, 6517503788, 6461998227, 6405750853, 6348735978, 6290945802, 6232391024,
  6173044696, 6112956000, 6052078067, 5990382630, 5927860673, 5864502906, 5800299820, 5735262513, 5669360061, 5602582169,
  5534918282, 5466357506, 5396911137, 5326545145, 5255247658, 5183006470, 5109843306, 5035728998, 4960598143, 4884491270,
  4807381886, 4729232854, 4650070011, 4569833173, 4488557739, 4406169287, 4322688991, 4238088030, 4152345551, 4065445612,
  3977363905, 3888074916, 3797559710, 3705794613, 3612755081, 3518417343, 3422749040, 3325746081, 3227353080, 3127538146,
  3026267655, 2923505801, 2819214312, 2713353322, 2605879184, 2496746370, 2385905429, 2273314788, 2158902443, 2042606438,
  1924359565, 1804088098, 1681711111, 1557139903, 1430275587, 1301012213, 1169218208, 1034752010, 897450750, 757123818,
  613547262, 466447272, 315488488, 160243282, 0]

private def c172_out : List Nat :=
[0, 103874860, 207130169, 309767296, 411787589, 513192381, 613982985, 714161055, 813728393, 912686244,
  1011035832, 1108778341, 1205914961, 1302446865, 1398375208, 1493701126, 1588425714, 1682550073, 1776075287, 1869002422,
  1961332526, 2053066604, 2144205615, 2234750554, 2324702452, 2414062214, 2502830699, 2591008859, 2678597599, 2765597833,
  2852010597, 2937836713, 3023076957, 3107732113, 3191803006, 3275290383, 3358194974, 3440517491, 3522258626, 3603419052,
  3683999455, 3764000501, 3843422806, 3922266969, 4000533599, 4078223287, 4155336665, 4231874285, 4307836586, 4383224048,
  4458037134, 4532276830, 4605943104, 4679036390, 4751557103, 4823505636, 4894882364, 4965687640, 5035921797, 5105585147,
  5174677947, 5243200468, 5311152959, 5378535648, 5445348741, 5511592423, 5577266821, 5642372077, 5706908309, 5770875614,
  5834274065, 5897103676, 5959364476, 6021056469, 6082179636, 6142733934, 6202719298, 6262135636, 6320982832, 6379260707,
  6436969094, 6494107803, 6550676618, 6606675296, 6662103568, 6716961649, 6771250150, 6824968623, 6878116680, 6930693817,
  6982699500, 7034133256, 7084994492, 7135282584, 7184997430, 7234138341, 7282704595, 7330695438, 7378110084, 7424947711,
  7471207465, 7516888556, 7561990059, 7606511011, 7650450413, 7693807334, 7736580698, 7778769390, 7820372365, 7861388425,
  7901816667, 7941655919, 7980904853, 8019562096, 8057626229, 8095095785, 8131969371, 8168245422, 8203922322, 8238998403,
  8273471944, 8307341300, 8340604636, 8373260061, 8405305622, 8436739504, 8467559734, 8497763969, 8527350116, 8556315940,
  8584659003, 8612377032, 8639467417, 8665927768, 8691755277, 8716947275, 8741500942, 8765413353, 8788681506, 8811302276,
  8833272408, 8854588555, 8875247253, 8895244915, 8914577836, 8933242145, 8951233970, 8968549139, 8985183319, 9001132007,
  9016390517, 9030953969, 9044817279, 9057975139, 9070422007, 9082152085, 9093159368, 9103437467, 9112979670, 9121778914,
  9129827746, 9137118289, 9143642194, 9149390586, 9154354026, 9158522364, 9161884688, 9164429200, 9166143064, 9167012216,
  9167021083, 9166152231, 9164385842, 9161698075, 9158625944, 9155167743, 9151321741, 9147086198, 9142520953, 9137653252,
  9132388674, 9126725416, 9120657389, 9114187018, 9107312444, 9100031787, 9092343146, 9084240214, 9075725442, 9066796869,
  9057452514, 9047690375, 9037503906, 9026886478, 9015845133, 9004386998, 8992491462, 8980151666, 8967384157, 8954182044,
  8940547866, 8926503313, 8912012608, 8897068608, 8881673805, 8865835626, 8849541866, 8832790096, 8815577846, 8797902639,
  8779761955, 8761158349, 8742089271, 8722546968, 8702528784, 8682037307, 8661069849, 8639634329, 8617717366, 8595299972,
  8572390087, 8548984826, 8525174883, 8500785954, 8475898322, 8450508972, 8424614849, 8398212854, 8371299846, 8343872641,
  8315928008, 8287456770, 8258461510, 8228938857, 8198885390, 8168297639, 8137172080, 8105498948, 8073280811, 8040513984,
  8007194738, 7973319260, 7938877225, 7903871188, 7868297180, 7832151142, 7795428961, 7758126457, 7720239382, 7681763416,
  7642687240, 7603013322, 7562737119, 7521854007, 7480359281, 7438248154, 7395603528, 7352493774, 7308737549, 7264344459,
  7219294220, 7173581325, 7127215555, 7080175816, 7032456308, 6984146141, 6935144115, 6885444043, 6835039642, 6783924467,
  6732091955, 6679535421, 6626265154, 6572256984, 6517503781, 6461998220, 6405750846, 6348735971, 6290945795, 6232391017,
  6173044689, 6112955993, 6052078060, 5990382623, 5927860666, 5864502899, 5800299813, 5735262506, 5669360054, 5602582162,
  5534918275, 5466357499, 5396911130, 5326545138, 5255247651, 5183006463, 5109843299, 5035728991, 4960598136, 4884491264,
  4807381880, 4729232848, 4650070005, 4569833167, 4488557733, 4406169281, 4322688985, 4238088024, 4152345545, 4065445606,
  3977363899, 3888074910, 3797559705, 3705794608, 3612755076, 3518417338, 3422749035, 3325746077, 3227353076, 3127538142,
  3026267651, 2923505797, 2819214308, 2713353319, 2605879182, 2496746368, 2385905427, 2273314786, 2158902441, 2042606436,
  1924359563, 1804088096, 1681711109, 1557139901, 1430275586, 1301012212, 1169218207, 1034752010, 897450750, 757123818,
  613547262, 466447272, 315488488, 160243282, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 344 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 214 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 61842987 62322390 1000000 tailC_130_1024 214 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 122317771128 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    122317771128 * 479403 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 344, (runPrimalTours 344 130 1024 40 (gsInitList180 344)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 344) (b := 130) (epsP := 1024) (s_sub_b := 214) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 61842987) (bp := 62322390) (p := 479403) (q := 1000000)
    (D := 1000000000) (A := 122317771128) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 344 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 172) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 344 172 44000 1 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 172) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 344 172 44000 15 u130 = c172_out := by
  have ha0 : runPrimalTours 344 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 344 172 44000 15 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 344 172 44000 t u130) (show (15 : Nat) = 14 + 1 from rfl)).trans
      ((runPrimalTours_add 344 172 44000 14 1 u130).trans
        ((congrArg (runPrimalTours 344 172 44000 1) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 344 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 344 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 103874859 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 344 W14_D_FIN W14_EPS_172 (runCone 344 w14OuterCone c172_out) = 103874859 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 103874859 D24 (22102972 * 22102972) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 344 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 344 344 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 344 344 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 344, (gsSchedUQ24_180 344 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 344 w14OuterStages = (runPrimalTours 344 172 W14_EPS_172 15 (runPrimalTours 344 130 W14_EPS_PRE 40 (gsInitList180 344))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 344 w14OuterStages = (runPrimalTours 344 172 44000 15 (runPrimalTours 344 130 1024 40 (gsInitList180 344))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 15 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 344 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 344) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 344) (le_refl 344)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 344) (le_refl 344)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 103874859 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 344 W14_D_FIN W14_EPS_172
            (runCone 344 w14OuterCone (gsSchedUQ24_180 344 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 344 W14_D_FIN W14_EPS_172 (runCone 344 w14OuterCone c172_out) := hmono_n
      _ = 103874859 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((103874859 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((22102972 * 22102972 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
