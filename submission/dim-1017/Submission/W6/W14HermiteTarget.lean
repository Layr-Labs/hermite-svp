import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1017` Hermite Multiplier (`gamma = 84246250 / 10000 = 8424.625000`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x24 -> 171x3` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `303295633` (`gamma_exact = 8424.624912 <= 8424.625000`).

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
def W14_GAMMA_NUM : Nat := 84246250
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 24 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨685, 172, W14_EPS_172⟩
  , ⟨514, 172, W14_EPS_172⟩
  , ⟨343, 172, W14_EPS_172⟩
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
[0, 2566302208, 5127552640, 7683751296, 10234898176, 12780993280, 15322036608, 17858028160, 20388967936, 22914855936,
  25435692160, 27951476608, 30462209280, 32967890176, 35468519296, 37964096640, 40454622208, 42940096000, 45420518016, 47895888256,
  50366206720, 52831473408, 55291688320, 57746851456, 60196962816, 62642022400, 65082030208, 67516986240, 69946890496, 72371742976,
  74791543680, 77206292608, 79615989760, 82020635136, 84420228736, 86814770560, 89204260608, 91588698880, 93968085376, 96342420096,
  98711703040, 101075934208, 103435113600, 105789241216, 108138317056, 110482341120, 112821313408, 115155233920, 117484102656, 119807919616,
  122126684800, 124440398208, 126749059840, 129052669696, 131351227776, 133644734080, 135933188608, 138216591360, 140494942336, 142768241536,
  145036488960, 147299684608, 149557828480, 151810920576, 154058960896, 156301949440, 158539886208, 160772771200, 163000604416, 165223385856,
  167441115520, 169653793408, 171861419520, 174063993856, 176261516416, 178453987200, 180641406208, 182823773440, 185001088896, 187173352576,
  189340564480, 191502724608, 193659832960, 195811889536, 197958894336, 200100847360, 202237748608, 204369598080, 206496395776, 208618141696,
  210734835840, 212846478208, 214953068800, 217054607616, 219151094656, 221242529920, 223328913408, 225410245120, 227486525056, 229557753216,
  231623929600, 233685054208, 235741127040, 237792148096, 239838117376, 241879034880, 243914900608, 245945714560, 247971476736, 249992187136,
  252007845760, 254018452608, 256024007680, 258024510976, 260019962496, 262010362240, 263995710208, 265976006400, 267951250816, 269921443456,
  271886584320, 273846673408, 275801710720, 277751696256, 279696630016, 281636512000, 283571342208, 285501120640, 287425847296, 289345522176,
  291260145280, 293169716608, 295074236160, 296973703936, 298868119936, 300757484160, 302641796608, 304521057280, 306395266176, 308264423296,
  310128528640, 311987582208, 313841584000, 315690534016, 317534432256, 319373278720, 321207073408, 323035816320, 324859507456, 326678146816,
  328491734400, 330300270208, 332103754240, 333902186496, 335695566976, 337483895680, 339267172608, 341045397760, 342818571136, 344586692736,
  346349762560, 348107780608, 349860746880, 351608661376, 353351524096, 355089335040, 356822094208, 358549801600, 360272457216, 361990061056,
  363702613120, 365410113408, 367112561920, 368809958656, 370502303616, 372189596800, 373871838208, 375549027840, 377221165696, 378888251776,
  380550286080, 382207268608, 383859199360, 385506078336, 387147905536, 388784680960, 390416404608, 392043076480, 393664696576, 395281264896,
  396892781440, 398499246208, 400100659200, 401697020416, 403288329856, 404874587520, 406455793408, 408031947520, 409603049856, 411169100416,
  412730099200, 414286046208, 415836941440, 417382784896, 418923576576, 420459316480, 421990004608, 423515640960, 425036225536, 426551758336,
  428062239360, 429567668608, 431068046080, 432563371776, 434053645696, 435538867840, 437019038208, 438494156800, 439964223616, 441429238656,
  442889201920, 444344113408, 445793973120, 447238781056, 448678537216, 450113241600, 451542894208, 452967495040, 454387044096, 455801541376,
  457210986880, 458615380608, 460014722560, 461409012736, 462798251136, 464182437760, 465561572608, 466935655680, 468304686976, 469668666496,
  471027594240, 472381470208, 473730294400, 475074066816, 476412787456, 477746456320, 479075073408, 480398638720, 481717152256, 483030614016,
  484339024000, 485642382208, 486940688640, 488233943296, 489522146176, 490805297280, 492083396608, 493356444160, 494624439936, 495887383936,
  497145276160, 498398116608, 499645905280, 500888642176, 502126327296, 503358960640, 504586542208, 505809072000, 507026550016, 508238976256,
  509446350720, 510648673408, 511845944320, 513038163456, 514225330816, 515407446400, 516584510208, 517756522240, 518923482496, 520085390976,
  521242247680, 522394052608, 523540805760, 524682507136, 525819156736, 526950754560, 528077300608, 529198794880, 530315237376, 531426628096,
  532532967040, 533634254208, 534730489600, 535821673216, 536907805056, 537988885120, 539064913408, 540135889920, 541201814656, 542262687616,
  543318508800, 544369278208, 545414995840, 546455661696, 547491275776, 548521838080, 549547348608, 550567807360, 551583214336, 552593569536,
  553598872960, 554599124608, 555594324480, 556584472576, 557569568896, 558549613440, 559524606208, 560494547200, 561459436416, 562419273856,
  563374059520, 564323793408, 565268475520, 566208105856, 567142684416, 568072211200, 568996686208, 569916109440, 570830480896, 571739800576,
  572644068480, 573543284608, 574437448960, 575326561536, 576210622336, 577089631360, 577963588608, 578832494080, 579696347776, 580555149696,
  581408899840, 582257598208, 583101244800, 583939839616, 584773382656, 585601873920, 586425313408, 587243701120, 588057037056, 588865321216,
  589668553600, 590466734208, 591259863040, 592047940096, 592830965376, 593608938880, 594381860608, 595149730560, 595912548736, 596670315136,
  597423029760, 598170692608, 598913303680, 599650862976, 600383370496, 601110826240, 601833230208, 602550582400, 603262882816, 603970131456,
  604672328320, 605369473408, 606061566720, 606748608256, 607430598016, 608107536000, 608779422208, 609446256640, 610108039296, 610764770176,
  611416449280, 612063076608, 612704652160, 613341175936, 613972647936, 614599068160, 615220436608, 615836753280, 616448018176, 617054231296,
  617655392640, 618251502208, 618842560000, 619428566016, 620009520256, 620585422720, 621156273408, 621722072320, 622282819456, 622838514816,
  623389158400, 623934750208, 624475290240, 625010778496, 625541214976, 626066599680, 626586932608, 627102213760, 627612443136, 628117620736,
  628617746560, 629112820608, 629602842880, 630087813376, 630567732096, 631042599040, 631512414208, 631977177600, 632436889216, 632891549056,
  633341157120, 633785713408, 634225217920, 634659670656, 635089071616, 635513420800, 635932718208, 636346963840, 636756157696, 637160299776,
  637559390080, 637953428608, 638342415360, 638726350336, 639105233536, 639479064960, 639847844608, 640211572480, 640570248576, 640923872896,
  641272445440, 641615966208, 641954435200, 642287852416, 642616217856, 642939531520, 643257793408, 643571003520, 643879161856, 644182268416,
  644480323200, 644773326208, 645061277440, 645344176896, 645622024576, 645894820480, 646162564608, 646425256960, 646682897536, 646935486336,
  647183023360, 647425508608, 647662942080, 647895323776, 648122653696, 648344931840, 648562158208, 648774332800, 648981455616, 649183526656,
  649380545920, 649572513408, 649759429120, 649941293056, 650118105216, 650289865600, 650456574208, 650618231040, 650774836096, 650926389376,
  651072890880, 651214340608, 651350738560, 651482084736, 651608379136, 651729621760, 651845812608, 651956951680, 652063038976, 652164074496,
  652260058240, 652350990208, 652436870400, 652517698816, 652593475456, 652664200320, 652729873408, 652790494720, 652846064256, 652896582016,
  652942048000, 652982462208, 653017824640, 653048135296, 653073394176, 653093601280, 653108756608, 653118860160, 653123911936, 653123911936,
  653118860160, 653108756608, 653093601280, 653073394176, 653048135296, 653017824640, 652982462208, 652942048000, 652896582016, 652846064256,
  652790494720, 652729873408, 652664200320, 652593475456, 652517698816, 652436870400, 652350990208, 652260058240, 652164074496, 652063038976,
  651956951680, 651845812608, 651729621760, 651608379136, 651482084736, 651350738560, 651214340608, 651072890880, 650926389376, 650774836096,
  650618231040, 650456574208, 650289865600, 650118105216, 649941293056, 649759429120, 649572513408, 649380545920, 649183526656, 648981455616,
  648774332800, 648562158208, 648344931840, 648122653696, 647895323776, 647662942080, 647425508608, 647183023360, 646935486336, 646682897536,
  646425256960, 646162564608, 645894820480, 645622024576, 645344176896, 645061277440, 644773326208, 644480323200, 644182268416, 643879161856,
  643571003520, 643257793408, 642939531520, 642616217856, 642287852416, 641954435200, 641615966208, 641272445440, 640923872896, 640570248576,
  640211572480, 639847844608, 639479064960, 639105233536, 638726350336, 638342415360, 637953428608, 637559390080, 637160299776, 636756157696,
  636346963840, 635932718208, 635513420800, 635089071616, 634659670656, 634225217920, 633785713408, 633341157120, 632891549056, 632436889216,
  631977177600, 631512414208, 631042599040, 630567732096, 630087813376, 629602842880, 629112820608, 628617746560, 628117620736, 627612443136,
  627102213760, 626586932608, 626066599680, 625541214976, 625010778496, 624475290240, 623934750208, 623389158400, 622838514816, 622282819456,
  621722072320, 621156273408, 620585422720, 620009520256, 619428566016, 618842560000, 618251502208, 617655392640, 617054231296, 616448018176,
  615836753280, 615220436608, 614599068160, 613972647936, 613341175936, 612704652160, 612063076608, 611416449280, 610764770176, 610108039296,
  609446256640, 608779422208, 608107536000, 607430598016, 606748608256, 606061566720, 605369473408, 604672328320, 603970131456, 603262882816,
  602550582400, 601833230208, 601110826240, 600383370496, 599650862976, 598913303680, 598170692608, 597423029760, 596670315136, 595912548736,
  595149730560, 594381860608, 593608938880, 592830965376, 592047940096, 591259863040, 590466734208, 589668553600, 588865321216, 588057037056,
  587243701120, 586425313408, 585601873920, 584773382656, 583939839616, 583101244800, 582257598208, 581408899840, 580555149696, 579696347776,
  578832494080, 577963588608, 577089631360, 576210622336, 575326561536, 574437448960, 573543284608, 572644068480, 571739800576, 570830480896,
  569916109440, 568996686208, 568072211200, 567142684416, 566208105856, 565268475520, 564323793408, 563374059520, 562419273856, 561459436416,
  560494547200, 559524606208, 558549613440, 557569568896, 556584472576, 555594324480, 554599124608, 553598872960, 552593569536, 551583214336,
  550567807360, 549547348608, 548521838080, 547491275776, 546455661696, 545414995840, 544369278208, 543318508800, 542262687616, 541201814656,
  540135889920, 539064913408, 537988885120, 536907805056, 535821673216, 534730489600, 533634254208, 532532967040, 531426628096, 530315237376,
  529198794880, 528077300608, 526950754560, 525819156736, 524682507136, 523540805760, 522394052608, 521242247680, 520085390976, 518923482496,
  517756522240, 516584510208, 515407446400, 514225330816, 513038163456, 511845944320, 510648673408, 509446350720, 508238976256, 507026550016,
  505809072000, 504586542208, 503358960640, 502126327296, 500888642176, 499645905280, 498398116608, 497145276160, 495887383936, 494624439936,
  493356444160, 492083396608, 490805297280, 489522146176, 488233943296, 486940688640, 485642382208, 484339024000, 483030614016, 481717152256,
  480398638720, 479075073408, 477746456320, 476412787456, 475074066816, 473730294400, 472381470208, 471027594240, 469668666496, 468304686976,
  466935655680, 465561572608, 464182437760, 462798251136, 461409012736, 460014722560, 458615380608, 457210986880, 455801541376, 454387044096,
  452967495040, 451542894208, 450113241600, 448678537216, 447238781056, 445793973120, 444344113408, 442889201920, 441429238656, 439964223616,
  438494156800, 437019038208, 435538867840, 434053645696, 432563371776, 431068046080, 429567668608, 428062239360, 426551758336, 425036225536,
  423515640960, 421990004608, 420459316480, 418923576576, 417382784896, 415836941440, 414286046208, 412730099200, 411169100416, 409603049856,
  408031947520, 406455793408, 404874587520, 403288329856, 401697020416, 400100659200, 398499246208, 396892781440, 395281264896, 393664696576,
  392043076480, 390416404608, 388784680960, 387147905536, 385506078336, 383859199360, 382207268608, 380550286080, 378888251776, 377221165696,
  375549027840, 373871838208, 372189596800, 370502303616, 368809958656, 367112561920, 365410113408, 363702613120, 361990061056, 360272457216,
  358549801600, 356822094208, 355089335040, 353351524096, 351608661376, 349860746880, 348107780608, 346349762560, 344586692736, 342818571136,
  341045397760, 339267172608, 337483895680, 335695566976, 333902186496, 332103754240, 330300270208, 328491734400, 326678146816, 324859507456,
  323035816320, 321207073408, 319373278720, 317534432256, 315690534016, 313841584000, 311987582208, 310128528640, 308264423296, 306395266176,
  304521057280, 302641796608, 300757484160, 298868119936, 296973703936, 295074236160, 293169716608, 291260145280, 289345522176, 287425847296,
  285501120640, 283571342208, 281636512000, 279696630016, 277751696256, 275801710720, 273846673408, 271886584320, 269921443456, 267951250816,
  265976006400, 263995710208, 262010362240, 260019962496, 258024510976, 256024007680, 254018452608, 252007845760, 249992187136, 247971476736,
  245945714560, 243914900608, 241879034880, 239838117376, 237792148096, 235741127040, 233685054208, 231623929600, 229557753216, 227486525056,
  225410245120, 223328913408, 221242529920, 219151094656, 217054607616, 214953068800, 212846478208, 210734835840, 208618141696, 206496395776,
  204369598080, 202237748608, 200100847360, 197958894336, 195811889536, 193659832960, 191502724608, 189340564480, 187173352576, 185001088896,
  182823773440, 180641406208, 178453987200, 176261516416, 174063993856, 171861419520, 169653793408, 167441115520, 165223385856, 163000604416,
  160772771200, 158539886208, 156301949440, 154058960896, 151810920576, 149557828480, 147299684608, 145036488960, 142768241536, 140494942336,
  138216591360, 135933188608, 133644734080, 131351227776, 129052669696, 126749059840, 124440398208, 122126684800, 119807919616, 117484102656,
  115155233920, 112821313408, 110482341120, 108138317056, 105789241216, 103435113600, 101075934208, 98711703040, 96342420096, 93968085376,
  91588698880, 89204260608, 86814770560, 84420228736, 82020635136, 79615989760, 77206292608, 74791543680, 72371742976, 69946890496,
  67516986240, 65082030208, 62642022400, 60196962816, 57746851456, 55291688320, 52831473408, 50366206720, 47895888256, 45420518016,
  42940096000, 40454622208, 37964096640, 35468519296, 32967890176, 30462209280, 27951476608, 25435692160, 22914855936, 20388967936,
  17858028160, 15322036608, 12780993280, 10234898176, 7683751296, 5127552640, 2566302208, 0]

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

private def sStar130 : List Nat :=
[0, 366069601, 731419697, 1096050288, 1459961374, 1823152955, 2185625031, 2547377602, 2908410667, 3268724227,
  3628318282, 3987192832, 4345347877, 4702783417, 5059499452, 5415495982, 5770773006, 6125330525, 6479168539, 6832287048,
  7184686052, 7536365551, 7887325545, 8237566034, 8587087018, 8935888497, 9283970471, 9631332940, 9977975904, 10323899363,
  10669103317, 11013587766, 11357352710, 11700398149, 12042724083, 12384330512, 12725217436, 13065384855, 13404832769, 13743561178,
  14081570082, 14418859481, 14755429375, 15091279764, 15426410648, 15760822027, 16094513901, 16427486271, 16759739136, 17091272496,
  17422086351, 17752180701, 18081555546, 18410210886, 18738146721, 19065363051, 19391859876, 19717637197, 20042695013, 20367033324,
  20690652130, 21013551431, 21335731227, 21657191518, 21977932304, 22297953585, 22617255361, 22935837632, 23253700398, 23570843659,
  23887267415, 24202971666, 24517956412, 24832221653, 25145767389, 25458593620, 25770700346, 26082087567, 26392755282, 26702703492,
  27011932197, 27320441397, 27628231092, 27935301282, 28241651966, 28547283145, 28852194819, 29156386988, 29459859651, 29762612809,
  30064646462, 30365960609, 30666555251, 30966430387, 31265586018, 31564022144, 31861738764, 32158735879, 32455013488, 32750571592,
  33045410190, 33339529283, 33632928870, 33925608952, 34217569528, 34508810599, 34799332164, 35089134224, 35378216778, 35666579827,
  35954223370, 36241147408, 36527351940, 36812836967, 37097602489, 37381648505, 37664975016, 37947582021, 38229469521, 38510637515,
  38791086004, 39070814988, 39349824466, 39628114439, 39905684907, 40182535870, 40458667328, 40734079280, 41008771727, 41282744669,
  41555998106, 41828532038, 42100346465, 42371441387, 42641816804, 42911472717, 43180409125, 43448626028, 43716123426, 43982901320,
  44248959709, 44514298593, 44778917973, 45042817848, 45305998219, 45568459086, 45830200448, 46091222306, 46351524660, 46611107509,
  46869970854, 47128114695, 47385539032, 47642243864, 47898229192, 48153495016, 48408041336, 48661868152, 48914975464, 49167363272,
  49419031576, 49669980376, 49920209672, 50169719464, 50418509751, 50666580534, 50913931813, 51160563588, 51406475859, 51651668626,
  51896141889, 52139895647, 52382929901, 52625244651, 52866839896, 53107715637, 53347871873, 53587308605, 53826025832, 54064023554,
  54301301771, 54537860483, 54773699691, 55008819393, 55243219590, 55476900282, 55709861469, 55942103150, 56173625326, 56404427996,
  56634511161, 56863874820, 57092518973, 57320443620, 57547648761, 57774134396, 57999900525, 58224947147, 58449274263, 58672881872,
  58895769975, 59117938571, 59339387660, 59560117242, 59780127317, 59999417885, 60217988946, 60435840500, 60652972547, 60869385086,
  61085078118, 61300051643, 61514305660, 61727840170, 61940655172, 62152750667, 62364126654, 62574783134, 62784720106, 62993937571,
  63202435528, 63410213978, 63617272920, 63823612355, 64029232283, 64234132704, 64438313617, 64641775023, 64844516923, 65046539316,
  65247842202, 65448425582, 65648289455, 65847433822, 66045858683, 66243564038, 66440549888, 66636816232, 66832363071, 67027190405,
  67221298234, 67414686559, 67607355379, 67799304695, 67990534508, 68181044817, 68370835623, 68559906926, 68748258726, 68935891024,
  69122803820, 69308997114, 69494470906, 69679225197, 69863259986, 70046575275, 70229171063, 70411047350, 70592204137, 70772641424,
  70952359211, 71131357498, 71309636286, 71487195574, 71664035363, 71840155653, 72015556443, 72190237734, 72364199526, 72537441819,
  72709964613, 72881767908, 73052851704, 73223216001, 73392860798, 73561786096, 73729991894, 73897478192, 74064244990, 74230292288,
  74395620086, 74560228383, 74724117179, 74887286474, 75049736267, 75211466558, 75372477347, 75532768633, 75692340416, 75851192695,
  76009325470, 76166738740, 76323432505, 76479406765, 76634661519, 76789196766, 76943012506, 77096108739, 77248485463, 77400142679,
  77551080385, 77701298582, 77850797268, 77999576443, 78147636107, 78294976259, 78441596898, 78587498024, 78732679636, 78877141734,
  79020884318, 79163907387, 79306210940, 79447794977, 79588659498, 79728804502, 79868229989, 80006935958, 80144922410, 80282189343,
  80418736758, 80554564655, 80689673033, 80824061892, 80957731233, 81090681055, 81222911358, 81354422142, 81485213408, 81615285155,
  81744637384, 81873270095, 82001183288, 82128376964, 82254851123, 82380605765, 82505640891, 82629956502, 82753552598, 82876429180,
  82998586249, 83120023806, 83240741851, 83360740386, 83480019411, 83598578927, 83716418936, 83833539438, 83949940435, 84065621928,
  84180583918, 84294826407, 84408349396, 84521152886, 84633236879, 84744601376, 84855246379, 84965171889, 85074377908, 85182864438,
  85290631479, 85397679034, 85504007104, 85609615690, 85714504794, 85818674418, 85922124563, 86024855230, 86126866421, 86228158137,
  86328730379, 86428583149, 86527716447, 86626130274, 86723824631, 86820799519, 86917054938, 87012590888, 87107407370, 87201504384,
  87294881930, 87387540007, 87479478615, 87570697753, 87661197421, 87750977618, 87840038342, 87928379593, 88016001368, 88102903667,
  88189086487, 88274549827, 88359293684, 88443318057, 88526622943, 88609208340, 88691074245, 88772220655, 88852647568, 88932354981,
  89011342891, 89089611295, 89167160189, 89243989571, 89320099438, 89395489786, 89470160612, 89544111912, 89617343684, 89689855924,
  89761648629, 89832721795, 89903075420, 89972709500, 90041624032, 90109819013, 90177294440, 90244050310, 90310086620, 90375403368,
  90440000551, 90503878167, 90567036213, 90629474688, 90691193589, 90752192914, 90812472662, 90872032832, 90930873422, 90988994432,
  91046395860, 91103077706, 91159039970, 91214282651, 91268805750, 91322609267, 91375693203, 91428057558, 91479702334, 91530627532,
  91580833154, 91630319202, 91679085678, 91727132585, 91774459926, 91821067703, 91866955921, 91912124582, 91956573691, 92000303252,
  92043313269, 92085603748, 92127174693, 92168026109, 92208158002, 92247570378, 92286263243, 92324236603, 92361490465, 92398024836,
  92433839722, 92468935130, 92503311068, 92536967543, 92569904563, 92602122135, 92633620267, 92664398968, 92694458245, 92723798106,
  92752418559, 92780319613, 92807501275, 92833963554, 92859706457, 92884729992, 92909034168, 92932618991, 92955484469, 92977630609,
  92999057418, 93019764903, 93039753070, 93059021925, 93077571473, 93095401719, 93112512667, 93128904321, 93144576684, 93159529759,
  93173763547, 93187278049, 93200073266, 93212149196, 93223505837, 93234143185, 93244061237, 93253259987, 93261739427, 93269499549,
  93276540342, 93282861795, 93288463894, 93293346624, 93297509968, 93300953909, 93303678428, 93305683506, 93306969122, 93307535256,
  93307381886, 93306508990, 93304916546, 93302604532, 93299572925, 93295821703, 93291350844, 93286160325, 93280250124, 93273620220,
  93266270592, 93258201219, 93249412081, 93239903158, 93229674433, 93218725887, 93207057503, 93194669266, 93181561160, 93167733171,
  93153185287, 93137917495, 93121929785, 93105222147, 93087794573, 93069647056, 93050779590, 93031192171, 93010884796, 92989857463,
  92968110172, 92945642923, 92922455720, 92898548566, 92873921467, 92848574430, 92822507464, 92795720579, 92768213787, 92739987101,
  92711040536, 92681374107, 92650987833, 92619881732, 92588055825, 92555510134, 92522244682, 92488259493, 92453554594, 92418130011,
  92381985773, 92345121909, 92307538450, 92269235428, 92230212875, 92190470824, 92150009310, 92108828368, 92066928035, 92024308347,
  91980969342, 91936911058, 91892133533, 91846636807, 91800420918, 91753485907, 91705831813, 91657458676, 91608366536, 91558555433,
  91508025407, 91456776497, 91404808742, 91352122180, 91298716849, 91244592786, 91189750028, 91134188609, 91077908564, 91020909925,
  90963192725, 90904756993, 90845602757, 90785730044, 90725138879, 90663829284, 90601801279, 90539054881, 90475590106, 90411406966,
  90346505470, 90280885625, 90214547432, 90147490891, 90079715997, 90011222741, 89942011109, 89872081084, 89801432643, 89730065759,
  89657980398, 89585176521, 89511654084, 89437413036, 89362453319, 89286774868, 89210377610, 89133261466, 89055426348, 88976872158,
  88897598791, 88817606130, 88736894049, 88655462411, 88573311067, 88490439855, 88406848601, 88322537116, 88237505197, 88151752623,
  88065279155, 87978084573, 87890168676, 87801531279, 87712172213, 87622091326, 87531288481, 87439763562, 87347516464, 87254547096,
  87160855382, 87066441260, 86971304681, 86875445610, 86778864025, 86681559916, 86583533284, 86484784144, 86385312521, 86285118450,
  86184201978, 86082563162, 85980202069, 85877118774, 85773313362, 85668785927, 85563536572, 85457565405, 85350872545, 85243458116,
  85135322250, 85026465085, 84916886766, 84806587444, 84695567274, 84583826417, 84471365039, 84358183310, 84244281404, 84129659500,
  84014317779, 83898256430, 83781475656, 83663975659, 83545756645, 83426818819, 83307162387, 83186787555, 83065694529, 82943883515,
  82821354722, 82698108358, 82574144629, 82449463738, 82324065886, 82197951271, 82071120087, 81943572526, 81815308776, 81686329019,
  81556633433, 81426222192, 81295095464, 81163253411, 81030696189, 80897423948, 80763436834, 80628734986, 80493318536, 80357187606,
  80220342309, 80082782749, 79944509022, 79805521212, 79665819394, 79525403631, 79384273974, 79242430463, 79099873126, 78956601977,
  78812617017, 78667918234, 78522505603, 78376379080, 78229538608, 78081984112, 77933715501, 77784732666, 77635035480, 77484623798,
  77333497453, 77181656259, 77029100009, 76875828474, 76721841403, 76567138520, 76411719524, 76255584091, 76098731868, 75941162475,
  75782875505, 75623870519, 75464147050, 75303704597, 75142542626, 74980660568, 74818057817, 74654733729, 74490687618, 74325918758,
  74160426377, 73994209659, 73827267738, 73659599697, 73491204565, 73322081314, 73152228854, 72981646032, 72810331625, 72638284338,
  72465502796, 72291985539, 72117731017, 71942737578, 71767003461, 71590526785, 71413305533, 71235337535, 71056620447, 70877151714,
  70696933460, 70515967852, 70334256938, 70151802604, 69968606784, 69784671373, 69599998950, 69414590733, 69228448549, 69041574187,
  68853969399, 68665635900, 68476575367, 68286789441, 68096279724, 67905047735, 67713095003, 67520423018, 67327033232, 67132927060,
  66938105879, 66742570980, 66546323664, 66349365193, 66151696791, 65953319644, 65754234849, 65554443514, 65353946709, 65152745463,
  64950840766, 64748233569, 64544924782, 64340915276, 64136205827, 63930797225, 63724690219, 63517885516, 63310383782, 63102185641,
  62893292349, 62683705680, 62473425999, 62262453741, 62050789183, 61838432556, 61625384166, 61411644154, 61197212615, 60982090330,
  60766277294, 60549773455, 60332578713, 60114692920, 59896115878, 59676847339, 59456887137, 59236234920, 59014890286, 58792852778,
  58570122025, 58346697460, 58122578461, 57897764494, 57672254820, 57446049086, 57219146581, 56991546381, 56763247500, 56534248889,
  56304549434, 56074148115, 55843043681, 55611234813, 55378720120, 55145498138, 54911567502, 54676926596, 54441573725, 54205507112,
  53968725162, 53731226069, 53493007536, 53254067597, 53014404097, 52774014611, 52532896934, 52291048413, 52048466690, 51805148850,
  51561092166, 51316293709, 51070750414, 50824459115, 50577416486, 50329619029, 50081063127, 49831745011, 49581660751, 49330806266,
  49079177256, 48826769425, 48573578083, 48319598332, 48064825053, 47809252892, 47552876243, 47295689235, 47037685709, 46778859204,
  46519202928, 46258709823, 45997372332, 45735182482, 45472131845, 45208211491, 44943411941, 44677723106, 44411134217, 44143633777,
  43875209368, 43605847584, 43335533874, 43064252341, 42791985500, 42518713908, 42244415722, 41969066032, 41692635140, 41415728599,
  41138354333, 40860498962, 40582143501, 40303295892, 40023953255, 39744206285, 39463880681, 39183056729, 38901731418, 38619901694,
  38337564463, 38054716586, 37771354882, 37487476124, 37203071138, 36918142510, 36632686873, 36346700809, 36060180852, 35773123481,
  35485518935, 35197369786, 34908672352, 34619422908, 34329617646, 34039246244, 33748311261, 33456808733, 33164734604, 32872084766,
  32578855044, 32285041194, 31990638901, 31695636850, 31400037514, 31103836356, 30807028756, 30509610014, 30211575349, 29913007667,
  29613975346, 29314297047, 29013982383, 28713011075, 28411377623, 28109091814, 27806132560, 27502494067, 27198265453, 26893345524,
  26587728100, 26281406905, 25974375502, 25666627335, 25358155726, 25048970973, 24739048914, 24428382427, 24116964196, 23804804775,
  23491878485, 23178177535, 22863712634, 22548456844, 22232459358, 21915673317, 21598070466, 21279641799, 20960378038, 20640269687,
  20319327856, 19997521633, 19674840738, 19351274629, 19026812427, 18701465443, 18375199662, 18048003229, 17719863955, 17390803582,
  17060792960, 16729766706, 16397765368, 16064762474, 15730720908, 15395666531, 15059539182, 14722374285, 14384097444, 14044729861,
  13704242744, 13362615270, 13019831530, 12675867250, 12330696952, 11984301740, 11636657979, 11287741170, 10937527587, 10585984921,
  10233109134, 9878844896, 9523160379, 9166022023, 8807394095, 8447238400, 8085515159, 7722180816, 7357189946, 6990493210,
  6622049162, 6251785938, 5879641739, 5505549537, 5129435811, 4751219871, 4370813291, 3988117511, 3603026969, 3215410571,
  2825127353, 2432015211, 2035884561, 1636512881, 1233628511, 826899672, 415905899, 0]

private def eVec130 : List Nat :=
[0, 3778773, 7554368, 11326751, 15095888, 18861745, 22624287, 26383483, 30139297, 33891696,
  37640646, 41386115, 45128068, 48866473, 52601296, 56332503, 60060062, 63783939, 67504102, 71220517,
  74933151, 78641972, 82346946, 86048042, 89745226, 93438465, 97127728, 100812982, 104494193, 108171331,
  111844363, 115513255, 119177977, 122838497, 126494781, 130146799, 133794518, 137437907, 141076933, 144711566,
  148341773, 151967523, 155588785, 159205527, 162817718, 166425327, 170028321, 173626672, 177220346, 180809314,
  184393544, 187973005, 191547668, 195117500, 198682472, 202242554, 205797713, 209347921, 212893146, 216433359,
  219968530, 223498627, 227023622, 230543484, 234058184, 237567691, 241071976, 244571010, 248064762, 251553203,
  255036304, 258514036, 261986369, 265453273, 268914721, 272370682, 275821128, 279266030, 282705359, 286139087,
  289567184, 292989623, 296406374, 299817410, 303222702, 306622221, 310015940, 313403830, 316785864, 320162013,
  323532250, 326896547, 330254876, 333607209, 336953520, 340293780, 343627962, 346956039, 350277984, 353593769,
  356903368, 360206754, 363503899, 366794777, 370079362, 373357626, 376629543, 379895086, 383154230, 386406948,
  389653213, 392893000, 396126283, 399353035, 402573231, 405786844, 408993850, 412194223, 415387936, 418574966,
  421755285, 424928870, 428095694, 431255733, 434408962, 437555356, 440694890, 443827539, 446953278, 450072084,
  453183930, 456288795, 459386651, 462477477, 465561247, 468637937, 471707524, 474769983, 477825291, 480873424,
  483914358, 486948071, 489974538, 492993736, 496005643, 499010234, 502007487, 504997379, 507979886, 510954987,
  513922658, 516882877, 519835622, 522780869, 525718597, 528648783, 531571405, 534486441, 537393870, 540293668,
  543185815, 546070289, 548947068, 551816131, 554677456, 557531022, 560376807, 563214791, 566044953, 568867271,
  571681725, 574488294, 577286957, 580077694, 582860484, 585635307, 588402143, 591160970, 593911771, 596654523,
  599389208, 602115805, 604834295, 607544658, 610246875, 612940926, 615626791, 618304453, 620973891, 623635086,
  626288020, 628932673, 631569027, 634197063, 636816763, 639428107, 642031079, 644625659, 647211829, 649789571,
  652358867, 654919700, 657472051, 660015902, 662551237, 665078037, 667596286, 670105965, 672607058, 675099548,
  677583417, 680058648, 682525225, 684983132, 687432350, 689872865, 692304659, 694727716, 697142020, 699547554,
  701944303, 704332251, 706711382, 709081680, 711443129, 713795714, 716139420, 718474231, 720800131, 723117107,
  725425142, 727724222, 730014331, 732295456, 734567581, 736830692, 739084775, 741329815, 743565797, 745792708,
  748010534, 750219260, 752418873, 754609359, 756790705, 758962896, 761125920, 763279763, 765424411, 767559852,
  769686073, 771803060, 773910801, 776009283, 778098493, 780178419, 782249048, 784310368, 786362367, 788405032,
  790438352, 792462314, 794476907, 796482119, 798477938, 800464353, 802441352, 804408924, 806367058, 808315742,
  810254966, 812184718, 814104988, 816015765, 817917038, 819808797, 821691032, 823563731, 825426885, 827280484,
  829124517, 830958975, 832783847, 834599125, 836404798, 838200857, 839987292, 841764095, 843531255, 845288765,
  847036614, 848774794, 850503295, 852222111, 853931230, 855630646, 857320350, 859000333, 860670587, 862331105,
  863981877, 865622897, 867254156, 868875646, 870487361, 872089292, 873681432, 875263774, 876836310, 878399035,
  879951939, 881495017, 883028262, 884551667, 886065226, 887568931, 889062778, 890546758, 892020867, 893485097,
  894939444, 896383901, 897818462, 899243122, 900657875, 902062716, 903457639, 904842639, 906217710, 907582848,
  908938048, 910283305, 911618614, 912943970, 914259369, 915564806, 916860278, 918145779, 919421305, 920686853,
  921942418, 923187997, 924423585, 925649180, 926864777, 928070374, 929265966, 930451550, 931627124, 932792683,
  933948226, 935093750, 936229251, 937354726, 938470174, 939575592, 940670977, 941756328, 942831641, 943896916,
  944952149, 945997339, 947032485, 948057584, 949072635, 950077636, 951072587, 952057486, 953032331, 953997121,
  954951856, 955896535, 956831157, 957755721, 958670226, 959574672, 960469059, 961353386, 962227653, 963091860,
  963946007, 964790094, 965624121, 966448089, 967261997, 968065847, 968859639, 969643372, 970417050, 971180671,
  971934237, 972677749, 973411208, 974134616, 974847974, 975551282, 976244544, 976927759, 977600931, 978264060,
  978917149, 979560200, 980193215, 980816195, 981429144, 982032064, 982624956, 983207825, 983780672, 984343500,
  984896311, 985439110, 985971899, 986494681, 987007460, 987510238, 988003019, 988485807, 988958605, 989421417,
  989874247, 990317099, 990749977, 991172884, 991585825, 991988805, 992381827, 992764896, 993138017, 993501195,
  993854433, 994197738, 994531113, 994854564, 995168096, 995471714, 995765424, 996049231, 996323140, 996587158,
  996841289, 997085539, 997319915, 997544422, 997759067, 997963855, 998158792, 998343886, 998519142, 998684567,
  998840168, 998985951, 999121922, 999248090, 999364461, 999471041, 999567838, 999654860, 999732113, 999799605,
  999857343, 999905336, 999943590, 999972113, 999990914, 1000000000, 999999379, 999989060, 999969049, 999939357,
  999899991, 999850959, 999792271, 999723934, 999645958, 999558351, 999461122, 999354280, 999237834, 999111794,
  998976167, 998830965, 998676196, 998511869, 998337994, 998154581, 997961640, 997759179, 997547210, 997325742,
  997094785, 996854349, 996604444, 996345081, 996076270, 995798021, 995510345, 995213253, 994906755, 994590861,
  994265583, 993930932, 993586918, 993233553, 992870848, 992498813, 992117460, 991726801, 991326847, 990917609,
  990499100, 990071330, 989634311, 989188056, 988732576, 988267884, 987793991, 987310909, 986818651, 986317229,
  985806655, 985286943, 984758104, 984220152, 983673098, 983116957, 982551740, 981977461, 981394132, 980801768,
  980200381, 979589985, 978970592, 978342217, 977704874, 977058575, 976403334, 975739165, 975066083, 974384101,
  973693233, 972993494, 972284897, 971567457, 970841188, 970106105, 969362223, 968609555, 967848117, 967077923,
  966298989, 965511328, 964714957, 963909890, 963096142, 962273729, 961442666, 960602968, 959754651, 958897730,
  958032221, 957158140, 956275502, 955384323, 954484619, 953576406, 952659700, 951734517, 950800873, 949858784,
  948908268, 947949339, 946982015, 946006312, 945022247, 944029836, 943029095, 942020042, 941002694, 939977067,
  938943179, 937901045, 936850684, 935792112, 934725347, 933650406, 932567305, 931476064, 930376698, 929269225,
  928153663, 927030030, 925898342, 924758618, 923610876, 922455132, 921291406, 920119715, 918940076, 917752508,
  916557029, 915353657, 914142409, 912923305, 911696362, 910461599, 909219033, 907968684, 906710569, 905444707,
  904171117, 902889816, 901600824, 900304160, 898999841, 897687886, 896368314, 895041144, 893706395, 892364085,
  891014233, 889656858, 888291980, 886919616, 885539786, 884152508, 882757803, 881355689, 879946184, 878529309,
  877105082, 875673523, 874234650, 872788484, 871335045, 869874351, 868406424, 866931282, 865448947, 863959438,
  862462776, 860958982, 859448076, 857930078, 856405010, 854872893, 853333748, 851787595, 850234457, 848674353,
  847107307, 845533338, 843952469, 842364722, 840770118, 839168678, 837560425, 835945381, 834323568, 832695007,
  831059721, 829417732, 827769062, 826113733, 824451768, 822783190, 821108020, 819426281, 817737996, 816043187,
  814341876, 812634087, 810919843, 809199165, 807472076, 805738600, 803998759, 802252576, 800500074, 798741276,
  796976204, 795204882, 793427332, 791643578, 789853642, 788057548, 786255318, 784446976, 782632544, 780812045,
  778985503, 777152941, 775314381, 773469847, 771619362, 769762948, 767900629, 766032428, 764158368, 762278471,
  760392762, 758501262, 756603995, 754700985, 752792253, 750877823, 748957717, 747031960, 745100573, 743163580,
  741221003, 739272865, 737319189, 735359998, 733395315, 731425163, 729449563, 727468540, 725482115, 723490311,
  721493152, 719490659, 717482854, 715469762, 713451404, 711427802, 709398979, 707364958, 705325760, 703281409,
  701231926, 699177333, 697117654, 695052910, 692983122, 690908315, 688828508, 686743725, 684653987, 682559317,
  680459735, 678355265, 676245927, 674131744, 672012738, 669888929, 667760339, 665626991, 663488905, 661346103,
  659198607, 657046437, 654889615, 652728163, 650562101, 648391451, 646216234, 644036471, 641852182, 639663390,
  637470127, 635272430, 633070331, 630863865, 628653066, 626437966, 624218599, 621994997, 619767194, 617535222,
  615299111, 613058896, 610814606, 608566273, 606313929, 604057605, 601797330, 599533135, 597265051, 594993107,
  592717334, 590437759, 588154414, 585867326, 583576525, 581282039, 578983896, 576682125, 574376753, 572067809,
  569755319, 567439311, 565119812, 562796849, 560470449, 558140637, 555807441, 553470886, 551130998, 548787802,
  546441325, 544091591, 541738626, 539382454, 537023099, 534660588, 532294943, 529926188, 527554349, 525179448,
  522801509, 520420555, 518036610, 515649697, 513259838, 510867056, 508471373, 506072813, 503671396, 501267146,
  498860083, 496450230, 494037607, 491622237, 489204140, 486783338, 484359850, 481933699, 479504903, 477073484,
  474639462, 472202857, 469763688, 467321976, 464877740, 462430999, 459981773, 457530080, 455075940, 452619372,
  450160394, 447699025, 445235283, 442769186, 440300753, 437830001, 435356949, 432881614, 430404013, 427924164,
  425442085, 422957792, 420471303, 417982634, 415491802, 412998824, 410503716, 408006495, 405507177, 403005778,
  400502314, 397996801, 395489255, 392979691, 390468125, 387954573, 385439048, 382921568, 380402147, 377880799,
  375357539, 372832383, 370305345, 367776439, 365245680, 362713081, 360178658, 357642424, 355104393, 352564579,
  350022995, 347479656, 344934574, 342387763, 339839237, 337289008, 334737090, 332183496, 329628239, 327072982,
  324517725, 321962468, 319407211, 316851954, 314296697, 311741440, 309186183, 306630926, 304075669, 301520412,
  298965155, 296409898, 293854641, 291299384, 288744127, 286188870, 283633613, 281078356, 278523099, 275967842,
  273412585, 270857328, 268302071, 265746814, 263191557, 260636300, 258081043, 255525786, 252970529, 250415272,
  247860015, 245304758, 242749501, 240194244, 237638987, 235083730, 232528473, 229973216, 227417959, 224862702,
  222307445, 219752188, 217196930, 214641672, 212086414, 209531156, 206975898, 204420640, 201865382, 199310124,
  196754866, 194199608, 191644350, 189089092, 186533834, 183978576, 181423318, 178868060, 176312802, 173757544,
  171202286, 168647028, 166091770, 163536512, 160981254, 158425996, 155870738, 153315480, 150760222, 148204964,
  145649706, 143094448, 140539190, 137983932, 135428674, 132873416, 130318158, 127762900, 125207642, 122652384,
  120097126, 117541868, 114986610, 112431352, 109876094, 107320836, 104765578, 102210320, 99655062, 97099804,
  94544546, 91989288, 89434030, 86878772, 84323514, 81768256, 79212998, 76657740, 74102482, 71547224,
  68991966, 66436708, 63881450, 61326192, 58770934, 56215676, 53660418, 51105160, 48549902, 45994644,
  43439386, 40884128, 38328870, 35773612, 33218354, 30663096, 28107838, 25552580, 22997322, 20442064,
  17886806, 15331548, 12776290, 10221032, 7665774, 5110516, 2555258, 0]

private def u130 : List Nat :=
[0, 366069602, 731419698, 1096050289, 1459961375, 1823152956, 2185625032, 2547377603, 2908410668, 3268724228,
  3628318284, 3987192834, 4345347879, 4702783419, 5059499454, 5415495984, 5770773008, 6125330527, 6479168541, 6832287050,
  7184686055, 7536365554, 7887325548, 8237566037, 8587087021, 8935888500, 9283970474, 9631332943, 9977975907, 10323899366,
  10669103321, 11013587770, 11357352714, 11700398153, 12042724087, 12384330516, 12725217440, 13065384859, 13404832773, 13743561182,
  14081570087, 14418859486, 14755429380, 15091279769, 15426410653, 15760822032, 16094513906, 16427486276, 16759739141, 17091272501,
  17422086356, 17752180707, 18081555552, 18410210892, 18738146727, 19065363057, 19391859882, 19717637203, 20042695019, 20367033330,
  20690652136, 21013551438, 21335731234, 21657191525, 21977932311, 22297953592, 22617255368, 22935837639, 23253700405, 23570843666,
  23887267422, 24202971673, 24517956420, 24832221661, 25145767397, 25458593628, 25770700354, 26082087575, 26392755290, 26702703500,
  27011932205, 27320441405, 27628231101, 27935301291, 28241651975, 28547283154, 28852194828, 29156386997, 29459859660, 29762612818,
  30064646471, 30365960618, 30666555260, 30966430397, 31265586028, 31564022154, 31861738774, 32158735889, 32455013498, 32750571602,
  33045410200, 33339529293, 33632928880, 33925608962, 34217569538, 34508810610, 34799332175, 35089134235, 35378216789, 35666579838,
  35954223381, 36241147419, 36527351951, 36812836978, 37097602500, 37381648516, 37664975028, 37947582033, 38229469533, 38510637527,
  38791086016, 39070815000, 39349824478, 39628114451, 39905684919, 40182535882, 40458667340, 40734079292, 41008771740, 41282744682,
  41555998119, 41828532051, 42100346478, 42371441400, 42641816817, 42911472730, 43180409138, 43448626041, 43716123439, 43982901333,
  44248959723, 44514298607, 44778917987, 45042817862, 45305998233, 45568459100, 45830200462, 46091222320, 46351524674, 46611107523,
  46869970868, 47128114709, 47385539047, 47642243879, 47898229207, 48153495031, 48408041351, 48661868167, 48914975479, 49167363287,
  49419031591, 49669980391, 49920209687, 50169719479, 50418509766, 50666580550, 50913931829, 51160563604, 51406475875, 51651668642,
  51896141905, 52139895663, 52382929917, 52625244667, 52866839912, 53107715653, 53347871889, 53587308621, 53826025849, 54064023571,
  54301301788, 54537860500, 54773699708, 55008819410, 55243219607, 55476900299, 55709861486, 55942103167, 56173625343, 56404428013,
  56634511178, 56863874837, 57092518991, 57320443638, 57547648779, 57774134414, 57999900543, 58224947165, 58449274281, 58672881890,
  58895769993, 59117938589, 59339387678, 59560117260, 59780127335, 59999417903, 60217988965, 60435840519, 60652972566, 60869385105,
  61085078137, 61300051662, 61514305679, 61727840189, 61940655191, 62152750686, 62364126673, 62574783153, 62784720125, 62993937590,
  63202435547, 63410213998, 63617272940, 63823612375, 64029232303, 64234132724, 64438313637, 64641775043, 64844516943, 65046539336,
  65247842222, 65448425602, 65648289475, 65847433842, 66045858703, 66243564058, 66440549908, 66636816253, 66832363092, 67027190426,
  67221298255, 67414686580, 67607355400, 67799304716, 67990534529, 68181044838, 68370835644, 68559906947, 68748258747, 68935891045,
  69122803841, 69308997135, 69494470927, 69679225218, 69863260008, 70046575297, 70229171085, 70411047372, 70592204159, 70772641446,
  70952359233, 71131357520, 71309636308, 71487195596, 71664035385, 71840155675, 72015556465, 72190237756, 72364199548, 72537441841,
  72709964635, 72881767930, 73052851726, 73223216024, 73392860821, 73561786119, 73729991917, 73897478215, 74064245013, 74230292311,
  74395620109, 74560228406, 74724117202, 74887286497, 75049736290, 75211466581, 75372477370, 75532768656, 75692340439, 75851192718,
  76009325493, 76166738763, 76323432528, 76479406789, 76634661543, 76789196790, 76943012530, 77096108763, 77248485487, 77400142703,
  77551080409, 77701298606, 77850797292, 77999576467, 78147636131, 78294976283, 78441596922, 78587498048, 78732679660, 78877141758,
  79020884342, 79163907411, 79306210964, 79447795001, 79588659522, 79728804526, 79868230014, 80006935983, 80144922435, 80282189368,
  80418736783, 80554564680, 80689673058, 80824061917, 80957731258, 81090681080, 81222911383, 81354422167, 81485213433, 81615285180,
  81744637409, 81873270120, 82001183313, 82128376989, 82254851148, 82380605790, 82505640916, 82629956527, 82753552623, 82876429205,
  82998586274, 83120023831, 83240741876, 83360740411, 83480019437, 83598578953, 83716418962, 83833539464, 83949940461, 84065621954,
  84180583944, 84294826433, 84408349422, 84521152912, 84633236905, 84744601402, 84855246405, 84965171915, 85074377934, 85182864464,
  85290631505, 85397679060, 85504007130, 85609615716, 85714504820, 85818674444, 85922124589, 86024855256, 86126866447, 86228158163,
  86328730405, 86428583175, 86527716473, 86626130300, 86723824657, 86820799545, 86917054964, 87012590914, 87107407396, 87201504411,
  87294881957, 87387540034, 87479478642, 87570697780, 87661197448, 87750977645, 87840038369, 87928379620, 88016001395, 88102903694,
  88189086514, 88274549854, 88359293711, 88443318084, 88526622970, 88609208367, 88691074272, 88772220682, 88852647595, 88932355008,
  89011342918, 89089611322, 89167160216, 89243989598, 89320099465, 89395489813, 89470160639, 89544111939, 89617343711, 89689855951,
  89761648656, 89832721822, 89903075447, 89972709527, 90041624059, 90109819040, 90177294467, 90244050337, 90310086647, 90375403395,
  90440000578, 90503878194, 90567036240, 90629474715, 90691193616, 90752192941, 90812472689, 90872032859, 90930873449, 90988994459,
  91046395887, 91103077733, 91159039997, 91214282678, 91268805777, 91322609294, 91375693230, 91428057585, 91479702361, 91530627559,
  91580833181, 91630319229, 91679085705, 91727132612, 91774459953, 91821067730, 91866955948, 91912124609, 91956573718, 92000303279,
  92043313296, 92085603775, 92127174720, 92168026136, 92208158029, 92247570405, 92286263270, 92324236630, 92361490492, 92398024863,
  92433839749, 92468935157, 92503311095, 92536967570, 92569904590, 92602122162, 92633620294, 92664398995, 92694458272, 92723798133,
  92752418586, 92780319640, 92807501302, 92833963581, 92859706484, 92884730019, 92909034195, 92932619018, 92955484496, 92977630636,
  92999057445, 93019764930, 93039753097, 93059021952, 93077571500, 93095401746, 93112512694, 93128904348, 93144576711, 93159529786,
  93173763574, 93187278076, 93200073293, 93212149223, 93223505864, 93234143212, 93244061264, 93253260014, 93261739454, 93269499576,
  93276540369, 93282861822, 93288463921, 93293346651, 93297509995, 93300953936, 93303678455, 93305683533, 93306969149, 93307535283,
  93307381913, 93306509017, 93304916573, 93302604559, 93299572952, 93295821730, 93291350871, 93286160352, 93280250151, 93273620247,
  93266270619, 93258201246, 93249412108, 93239903185, 93229674460, 93218725914, 93207057530, 93194669293, 93181561187, 93167733198,
  93153185314, 93137917522, 93121929812, 93105222174, 93087794600, 93069647083, 93050779617, 93031192198, 93010884823, 92989857490,
  92968110199, 92945642950, 92922455747, 92898548593, 92873921494, 92848574457, 92822507491, 92795720606, 92768213814, 92739987128,
  92711040563, 92681374134, 92650987860, 92619881759, 92588055852, 92555510160, 92522244708, 92488259519, 92453554620, 92418130037,
  92381985799, 92345121935, 92307538476, 92269235454, 92230212901, 92190470850, 92150009336, 92108828394, 92066928061, 92024308373,
  91980969368, 91936911084, 91892133559, 91846636833, 91800420944, 91753485933, 91705831839, 91657458702, 91608366562, 91558555459,
  91508025433, 91456776523, 91404808768, 91352122206, 91298716875, 91244592812, 91189750054, 91134188635, 91077908590, 91020909951,
  90963192751, 90904757019, 90845602782, 90785730069, 90725138904, 90663829309, 90601801304, 90539054906, 90475590131, 90411406991,
  90346505495, 90280885650, 90214547457, 90147490916, 90079716022, 90011222766, 89942011134, 89872081109, 89801432668, 89730065784,
  89657980423, 89585176546, 89511654109, 89437413061, 89362453344, 89286774893, 89210377635, 89133261491, 89055426373, 88976872183,
  88897598816, 88817606155, 88736894073, 88655462435, 88573311091, 88490439879, 88406848625, 88322537140, 88237505221, 88151752647,
  88065279179, 87978084597, 87890168700, 87801531303, 87712172237, 87622091350, 87531288505, 87439763586, 87347516488, 87254547120,
  87160855406, 87066441284, 86971304705, 86875445634, 86778864049, 86681559940, 86583533308, 86484784167, 86385312544, 86285118473,
  86184202001, 86082563185, 85980202092, 85877118797, 85773313385, 85668785950, 85563536595, 85457565428, 85350872568, 85243458139,
  85135322273, 85026465108, 84916886789, 84806587467, 84695567297, 84583826440, 84471365062, 84358183333, 84244281427, 84129659523,
  84014317801, 83898256452, 83781475678, 83663975681, 83545756667, 83426818841, 83307162409, 83186787577, 83065694551, 82943883537,
  82821354744, 82698108380, 82574144651, 82449463760, 82324065908, 82197951293, 82071120109, 81943572548, 81815308798, 81686329041,
  81556633455, 81426222213, 81295095485, 81163253432, 81030696210, 80897423969, 80763436855, 80628735007, 80493318557, 80357187627,
  80220342330, 80082782770, 79944509043, 79805521233, 79665819415, 79525403652, 79384273995, 79242430484, 79099873147, 78956601998,
  78812617038, 78667918254, 78522505623, 78376379100, 78229538628, 78081984132, 77933715521, 77784732686, 77635035500, 77484623818,
  77333497473, 77181656279, 77029100029, 76875828494, 76721841423, 76567138540, 76411719544, 76255584111, 76098731888, 75941162494,
  75782875524, 75623870538, 75464147069, 75303704616, 75142542645, 74980660587, 74818057836, 74654733748, 74490687637, 74325918777,
  74160426396, 73994209678, 73827267757, 73659599716, 73491204584, 73322081333, 73152228873, 72981646050, 72810331643, 72638284356,
  72465502814, 72291985557, 72117731035, 71942737596, 71767003479, 71590526803, 71413305551, 71235337553, 71056620465, 70877151732,
  70696933478, 70515967870, 70334256956, 70151802622, 69968606801, 69784671390, 69599998967, 69414590750, 69228448566, 69041574204,
  68853969416, 68665635917, 68476575384, 68286789458, 68096279741, 67905047752, 67713095020, 67520423035, 67327033249, 67132927077,
  66938105896, 66742570996, 66546323680, 66349365209, 66151696807, 65953319660, 65754234865, 65554443530, 65353946725, 65152745479,
  64950840782, 64748233585, 64544924798, 64340915292, 64136205843, 63930797241, 63724690235, 63517885531, 63310383797, 63102185656,
  62893292364, 62683705695, 62473426014, 62262453756, 62050789198, 61838432571, 61625384181, 61411644169, 61197212630, 60982090345,
  60766277309, 60549773470, 60332578727, 60114692934, 59896115892, 59676847353, 59456887151, 59236234934, 59014890300, 58792852792,
  58570122039, 58346697474, 58122578475, 57897764508, 57672254834, 57446049100, 57219146595, 56991546395, 56763247513, 56534248902,
  56304549447, 56074148128, 55843043694, 55611234826, 55378720133, 55145498151, 54911567515, 54676926609, 54441573738, 54205507125,
  53968725175, 53731226082, 53493007549, 53254067609, 53014404109, 52774014623, 52532896946, 52291048425, 52048466702, 51805148862,
  51561092178, 51316293721, 51070750426, 50824459127, 50577416498, 50329619041, 50081063139, 49831745023, 49581660762, 49330806277,
  49079177267, 48826769436, 48573578094, 48319598343, 48064825064, 47809252903, 47552876254, 47295689246, 47037685720, 46778859215,
  46519202939, 46258709834, 45997372342, 45735182492, 45472131855, 45208211501, 44943411951, 44677723116, 44411134227, 44143633787,
  43875209378, 43605847594, 43335533884, 43064252351, 42791985510, 42518713918, 42244415732, 41969066041, 41692635149, 41415728608,
  41138354342, 40860498971, 40582143510, 40303295901, 40023953264, 39744206294, 39463880690, 39183056738, 38901731427, 38619901703,
  38337564472, 38054716595, 37771354890, 37487476132, 37203071146, 36918142518, 36632686881, 36346700817, 36060180860, 35773123489,
  35485518943, 35197369794, 34908672360, 34619422916, 34329617654, 34039246252, 33748311268, 33456808740, 33164734611, 32872084773,
  32578855051, 32285041201, 31990638908, 31695636857, 31400037521, 31103836363, 30807028763, 30509610021, 30211575356, 29913007674,
  29613975353, 29314297053, 29013982389, 28713011081, 28411377629, 28109091820, 27806132566, 27502494073, 27198265459, 26893345530,
  26587728106, 26281406911, 25974375508, 25666627341, 25358155732, 25048970978, 24739048919, 24428382432, 24116964201, 23804804780,
  23491878490, 23178177540, 22863712639, 22548456849, 22232459363, 21915673322, 21598070471, 21279641804, 20960378043, 20640269692,
  20319327860, 19997521637, 19674840742, 19351274633, 19026812431, 18701465447, 18375199666, 18048003233, 17719863959, 17390803586,
  17060792964, 16729766710, 16397765372, 16064762478, 15730720911, 15395666534, 15059539185, 14722374288, 14384097447, 14044729864,
  13704242747, 13362615273, 13019831533, 12675867253, 12330696955, 11984301743, 11636657982, 11287741173, 10937527590, 10585984923,
  10233109136, 9878844898, 9523160381, 9166022025, 8807394097, 8447238402, 8085515161, 7722180818, 7357189948, 6990493212,
  6622049164, 6251785940, 5879641741, 5505549538, 5129435812, 4751219872, 4370813292, 3988117512, 3603026970, 3215410572,
  2825127354, 2432015212, 2035884562, 1636512882, 1233628512, 826899673, 415905900, 0]

private def c170_m0 : List Nat :=
[0, 313697787, 626788200, 939271155, 1251146569, 1562414358, 1873074440, 2183126732, 2492571151, 2801407615,
  3109636042, 3417256350, 3724268457, 4030672282, 4336467743, 4641654759, 4946233249, 5250203132, 5553564327, 5856316755,
  6158460335, 6459994987, 6760920631, 7061237188, 7360944578, 7660042722, 7958531542, 8256410958, 8553680892, 8850341265,
  9146391999, 9441833017, 9736664240, 10030885591, 10324496992, 10617498367, 10909889638, 11201670729, 11492841563, 11783402063,
  12073352154, 12362691759, 12651420803, 12939539210, 13227046905, 13513943813, 13800229859, 14085904968, 14370969065, 14655422077,
  14939263929, 15222494547, 15505113857, 15787121786, 16068518261, 16349303209, 16629476557, 16909038232, 17187988162, 17466326274,
  17744052497, 18021166759, 18297668988, 18573559113, 18848837063, 19123502766, 19397556153, 19670997152, 19943825694, 20216041708,
  20487645125, 20758635875, 21029013888, 21298779096, 21567931429, 21836470819, 22104397198, 22371710497, 22638410648, 22904497584,
  23169971237, 23434831540, 23699078425, 23962711826, 24225731676, 24488137909, 24749930459, 25011109260, 25271674246, 25531625352,
  25790962513, 26049685664, 26307794740, 26565289677, 26822170411, 27078436878, 27334089014, 27589126756, 27843550041, 28097358806,
  28350552988, 28603132525, 28855097354, 29106447414, 29357182643, 29607302980, 29856808364, 30105698734, 30353974030, 30601634191,
  30848679157, 31095108868, 31340923265, 31586122289, 31830705881, 32074673982, 32318026534, 32560763478, 32802884757, 33044390313,
  33285280089, 33525554028, 33765212073, 34004254168, 34242680256, 34480490281, 34717684188, 34954261922, 35190223427, 35425568649,
  35660297533, 35894410024, 36127906069, 36360785614, 36593048606, 36824694992, 37055724718, 37286137732, 37515933982, 37745113416,
  37973675982, 38201621629, 38428950306, 38655661961, 38881756544, 39107234005, 39332094293, 39556337359, 39779963154, 40002971628,
  40225362732, 40447136417, 40668292635, 40888831338, 41108752478, 41328056007, 41546741878, 41764810043, 41982260456, 42199093071,
  42415307841, 42630904719, 42845883660, 43060244619, 43273987550, 43487112408, 43699619148, 43911507725, 44122778095, 44333430214,
  44543464037, 44752879521, 44961676623, 45169855299, 45377415506, 45584357201, 45790680341, 45996384883, 46201470785, 46405938005,
  46609786501, 46813016231, 47015627154, 47217619228, 47418992411, 47619746663, 47819881943, 48019398209, 48218295422, 48416573540,
  48614232524, 48811272334, 49007692929, 49203494270, 49398676318, 49593239033, 49787182376, 49980506308, 50173210791, 50365295785,
  50556761253, 50747607156, 50937833457, 51127440117, 51316427099, 51504794366, 51692541880, 51879669605, 52066177504, 52252065541,
  52437333679, 52621981882, 52806010115, 52989418342, 53172206527, 53354374636, 53535922634, 53716850486, 53897158158, 54076845616,
  54255912826, 54434359755, 54612186369, 54789392635, 54965978521, 55141943995, 55317289024, 55492013577, 55666117622, 55839601128,
  56012464064, 56184706399, 56356328103, 56527329147, 56697709500, 56867469134, 57036608019, 57205126127, 57373023429, 57540299898,
  57706955505, 57872990224, 58038404028, 58203196890, 58367368784, 58530919684, 58693849565, 58856158401, 59017846168, 59178912841,
  59339358397, 59499182812, 59658386063, 59816968126, 59974928980, 60132268602, 60288986971, 60445084065, 60600559863, 60755414345,
  60909647491, 61063259281, 61216249696, 61368618717, 61520366326, 61671492504, 61821997234, 61971880499, 62121142281, 62269782564,
  62417801332, 62565198570, 62711974262, 62858128393, 63003660949, 63148571916, 63292861280, 63436529028, 63579575147, 63721999625,
  63863802449, 64004983608, 64145543091, 64285480886, 64424796984, 64563491374, 64701564046, 64839014990, 64975844198, 65112051661,
  65247637371, 65382601320, 65516943500, 65650663903, 65783762523, 65916239353, 66048094387, 66179327618, 66309939041, 66439928651,
  66569296442, 66698042409, 66826166548, 66953668854, 67080549323, 67206807951, 67332444735, 67457459671, 67581852756, 67705623987,
  67828773360, 67951300873, 68073206524, 68194490310, 68315152228, 68435192277, 68554610454, 68673406757, 68791581184, 68909133733,
  69026064402, 69142373189, 69258060092, 69373125108, 69487568236, 69601389473, 69714588817, 69827166266, 69939121817, 70050455466,
  70161167211, 70271257048, 70380724974, 70489570985, 70597795076, 70705397243, 70812377480, 70918735782, 71024472143, 71129586556,
  71234079014, 71337949509, 71441198032, 71543824575, 71645829128, 71747211680, 71847972222, 71948110743, 72047627232, 72146521678,
  72244794071, 72342444398, 72439472649, 72535878813, 72631662878, 72726824833, 72821364667, 72915282369, 73008577929, 73101251336,
  73193302581, 73284731653, 73375538543, 73465723242, 73555285741, 73644226033, 73732544109, 73820239963, 73907313587, 73993764976,
  74079594124, 74164801026, 74249385679, 74333348078, 74416688221, 74499406106, 74581501731, 74662975095, 74743826199, 74824055044,
  74903661631, 74982645963, 75061008043, 75138747875, 75215865464, 75292360817, 75368233940, 75443484841, 75518113528, 75592120011,
  75665504300, 75738266407, 75810406344, 75881924124, 75952819762, 76023093272, 76092744671, 76161773975, 76230181203, 76297966374,
  76365129507, 76431670623, 76497589744, 76562886893, 76627562094, 76691615371, 76755046750, 76817856257, 76880043919, 76941609765,
  77002553824, 77062876127, 77122576704, 77181655587, 77240112809, 77297948403, 77355162404, 77411754847, 77467725769, 77523075206,
  77577803195, 77631909776, 77685394987, 77738258869, 77790501462, 77842122807, 77893122947, 77943501925, 77993259784, 78042396568,
  78090912322, 78138807092, 78186080923, 78232733862, 78278765956, 78324177252, 78368967798, 78413137643, 78456686835, 78499615424,
  78541923458, 78583610987, 78624678062, 78665124732, 78704951047, 78744157058, 78782742815, 78820708368, 78858053768, 78894779066,
  78930884311, 78966369554, 79001234845, 79035480234, 79069105770, 79102111502, 79134497479, 79166263750, 79197410362, 79227937362,
  79257844798, 79287132715, 79315801158, 79343850172, 79371279801, 79398090087, 79424281072, 79449852797, 79474805301, 79499138623,
  79522852800, 79545947867, 79568423859, 79590280809, 79611518748, 79632137706, 79652137710, 79671518786, 79690280958, 79708424249,
  79725948678, 79742854262, 79759141017, 79774808956, 79789858088, 79804288422, 79818099962, 79831292709, 79843866662, 79855821817,
  79867158166, 79877875697, 79887974395, 79897454241, 79906315212, 79914557281, 79922180416, 79929184581, 79935569735, 79941335832,
  79946482821, 79951010645, 79954919241, 79958208539, 79960878465, 79962928936, 79964359863, 79965171148, 79965362686, 79964934363,
  79963886054, 79962217646, 79959929033, 79957020121, 79953490829, 79949341084, 79944570821, 79939179984, 79933168525, 79926536403,
  79919283587, 79911410053, 79902915783, 79893800768, 79884065006, 79873708502, 79862731267, 79851133320, 79838914686, 79826075396,
  79812615488, 79798535007, 79783834001, 79768512527, 79752570646, 79736008425, 79718825937, 79701023262, 79682600483, 79663557689,
  79643894973, 79623612434, 79602710174, 79581188300, 79559046924, 79536286161, 79512906129, 79488906952, 79464288757, 79439051674,
  79413195837, 79386721383, 79359628452, 79331917189, 79303587739, 79274640252, 79245074878, 79214891775, 79184091099, 79152673009,
  79120637666, 79087985232, 79054715872, 79020829753, 78986327043, 78951207911, 78915472528, 78879121066, 78842153697, 78804570596,
  78766371937, 78727557895, 78688128645, 78648084364, 78607425228, 78566151412, 78524263093, 78481760447, 78438643649, 78394912875,
  78350568298, 78305610092, 78260038430, 78213853484, 78167055424, 78119644419, 78071620637, 78022984243, 77973735402, 77923874276,
  77873401026, 77822315812, 77770618799, 77718310148, 77665390017, 77611858561, 77557715932, 77502962277, 77447597741, 77391622464,
  77335036586, 77277840241, 77220033559, 77161616665, 77102589680, 77042952719, 76982705892, 76921849305, 76860383056, 76798307240,
  76735621943, 76672327248, 76608423231, 76543909960, 76478787498, 76413055900, 76346715217, 76279765492, 76212206762, 76144039054,
  76075262388, 76005876775, 75935882219, 75865278714, 75794066245, 75722244789, 75649814311, 75576774769, 75503126109, 75428868268,
  75354001171, 75278524734, 75202438861, 75125743444, 75048438363, 74970523487, 74891998670, 74812863754, 74733118568, 74652762928,
  74571796634, 74490219471, 74408031211, 74325231608, 74241820402, 74157797316, 74073162054, 73987914304, 73902053734, 73815579995,
  73728492717, 73640791510, 73552475963, 73463545644, 73374000098, 73283838845, 73193061381, 73101667177, 73009655677, 72917026297,
  72823778423, 72729911412, 72635424588, 72540317242, 72444588629, 72348237968, 72251264437, 72153667174, 72055445272, 71956597777,
  71857123684, 71757021935, 71656291414, 71554930940, 71452939265, 71350315063, 71247056925, 71143163347, 71038632715, 70933463284,
  70827656531, 70721213913, 70614137231, 70506428436, 70398088912, 70289120023, 70179523091, 70069299443, 69958450388, 69846977217,
  69734881201, 69622163566, 69508825547, 69394868358, 69280293196, 69165101239, 69049293619, 68932871422, 68815835770, 68698187820,
  68579928600, 68461059093, 68341580373, 68221493467, 68100799411, 67979499363, 67857594263, 67735085003, 67611972486, 67488257652,
  67363941364, 67239024466, 67113507782, 66987392117, 66860678257, 66733366997, 66605459113, 66476955331, 66347856357, 66218162908,
  66087875681, 65956995416, 65825522769, 65693458281, 65560802537, 65427556100, 65293720065, 65159294494, 65024279921, 64888676860,
  64752485803, 64615707221, 64478341565, 64340389263, 64201850723, 64062726295, 63923016343, 63782721209, 63641841213, 63500376652,
  63358327802, 63215694878, 63072478111, 62928677707, 62784293849, 62639326698, 62493776352, 62347642924, 62200926504, 62053627155,
  61905744917, 61757279806, 61608231812, 61458600899, 61308386965, 61157589924, 61006209663, 60854246043, 60701698897, 60548568033,
  60394853745, 60240556730, 60085676612, 59930213075, 59774165686, 59617533981, 59460317556, 59302515887, 59144128418, 58985155120,
  58825595369, 58665448509, 58504713850, 58343390669, 58181478208, 58018975675, 57855882342, 57692197344, 57527919779, 57363048707,
  57197583255, 57031522405, 56864865099, 56697610348, 56529757010, 56361304239, 56192250919, 56022595773, 55852337480, 55681474671,
  55510005930, 55337929913, 55165245104, 54991949935, 54818042784, 54643521975, 54468385908, 54292632793, 54116260781, 53939267960,
  53761652560, 53583412647, 53404545915, 53225050311, 53044923636, 52864163487, 52682767627, 52500733477, 52318058683, 52134740466,
  51950776189, 51766163059, 51580898179, 51394978574, 51208401143, 51021162655, 50833259785, 50644689089, 50455446998, 50265529825,
  50074933715, 49883654811, 49691688952, 49499031814, 49305678902, 49111625537, 48916866840, 48721397728, 48525212891, 48328306782,
  48130673597, 47932307319, 47733201546, 47533349546, 47332744234, 47131378132, 46929243329, 46726331440, 46522633547, 46318140162,
  46112841078, 45906725315, 45699781001, 45491995211, 45283353780, 45073841015, 44863439343, 44652128778, 44439885266, 44227253954,
  44014233100, 43800882544, 43587229532, 43373179643, 43158731074, 42943877736, 42728622054, 42512962169, 42296896201, 42080422249,
  41863534006, 41646233923, 41428520040, 41210390374, 40991842924, 40772871145, 40553468406, 40333641751, 40113398305, 39892717458,
  39671592351, 39450039532, 39228052108, 39005632619, 38782802755, 38559526740, 38335797430, 38111617316, 37886993827, 37661914757,
  37436377676, 37210380115, 36983919597, 36756993603, 36529604686, 36301750298, 36073422685, 35844619191, 35615342404, 35385589635,
  35155368804, 34924666530, 34693463825, 34461768629, 34229578058, 33996982804, 33763808564, 33530135621, 33295960961, 33061281527,
  32826094222, 32590395904, 32354183388, 32117453444, 31880196895, 31642416324, 31404108360, 31165269582, 30925896520, 30685985650,
  30445527207, 30204523759, 29962971621, 29720867064, 29478206276, 29234978930, 28991187582, 28746828263, 28501896914, 28256389422,
  28010301607, 27763629222, 27516367945, 27268506458, 27020047229, 26770985715, 26521317292, 26271037255, 26020140818, 25768710881,
  25516815816, 25264274280, 25011095879, 24757260329, 24502762123, 24247611042, 23991785992, 23735281173, 23478185695, 23220398359,
  22961912977, 22702723265, 22442822780, 22182204957, 21920863112, 21658807534, 21396014053, 21132475539, 20868184667, 20603151983,
  20337351797, 20070776310, 19803436221, 19535304582, 19266430575, 18996767331, 18726286583, 18454979315, 18182836237, 17909847840,
  17636025222, 17361337459, 17085774256, 16809325058, 16531978971, 16253747291, 15974595988, 15694513190, 15413486692, 15131538218,
  14848638599, 14564722434, 14279830251, 13993935556, 13707001214, 13419053060, 13130030911, 12839970166, 12548796403, 12256530796,
  11963144524, 11668616734, 11372931484, 11076064466, 10777990167, 10478689651, 10178139243, 9876314400, 9573191351, 9268737737,
  8962949468, 8655771156, 8347170911, 8037115109, 7725567944, 7412491144, 7097844844, 6781585396, 6463667272, 6144041020,
  5822665068, 5499467413, 5174386097, 4847353913, 4518297135, 4187134837, 3853778318, 3518128692, 3180080007, 2839500691,
  2496249183, 2150162612, 1801050370, 1448688503, 1092803203, 733059109, 369028593, 0]

private def c170_out : List Nat :=
[0, 306370216, 612141096, 917312620, 1221884766, 1525857514, 1829230843, 2132004733, 2434179163, 2735754113,
  3036729562, 3337105489, 3636881875, 3936058699, 4234635941, 4532613580, 4829991597, 5126769971, 5422948682, 5718527711,
  6013507037, 6307886641, 6601666502, 6894846601, 7187426918, 7479407433, 7770788127, 8061568980, 8351749972, 8641331084,
  8930312296, 9218693589, 9506474944, 9793656341, 10080237761, 10366219184, 10651600592, 10936381965, 11220563284, 11504144530,
  11787125683, 12069506725, 12351287637, 12632468400, 12913048995, 13193029403, 13472409605, 13751189583, 14029369318, 14306948791,
  14583927984, 14860306878, 15136085454, 15411263694, 15685841580, 15959819093, 16233196215, 16505972927, 16778149212, 17049725051,
  17320700426, 17591075318, 17860849710, 18130023584, 18398596921, 18666569704, 18933941915, 19200713536, 19466884549, 19732454937,
  19997424682, 20261793766, 20525562172, 20788729882, 21051296879, 21313263145, 21574628663, 21835393416, 22095557386, 22355120557,
  22614082911, 22872444431, 23130205100, 23387364901, 23643923817, 23899881832, 24155238929, 24409995091, 24664150301, 24917704543,
  25170657800, 25423010056, 25674761295, 25925911500, 26176460656, 26426408746, 26675755753, 26924501662, 27172646457, 27420190123,
  27667132643, 27913474002, 28159214184, 28404353173, 28648890954, 28892827512, 29136162831, 29378896896, 29621029692, 29862561204,
  30103491417, 30343820316, 30583547886, 30822674113, 31061198981, 31299122477, 31536444585, 31773165292, 32009284583, 32244802444,
  32479718861, 32714033819, 32947747305, 33180859305, 33413369805, 33645278792, 33876586252, 34107292171, 34337396536, 34566899334,
  34795800551, 35024100175, 35251798192, 35478894590, 35705389355, 35931282475, 36156573937, 36381263729, 36605351838, 36828838252,
  37051722958, 37274005944, 37495687198, 37716766708, 37937244462, 38157120448, 38376394655, 38595067071, 38813137684, 39030606482,
  39247473454, 39463738589, 39679401876, 39894463303, 40108922859, 40322780533, 40536036314, 40748690191, 40960742153, 41172192189,
  41383040289, 41593286442, 41802930637, 42011972864, 42220413112, 42428251370, 42635487629, 42842121877, 43048154105, 43253584302,
  43458412458, 43662638562, 43866262604, 44069284574, 44271704461, 44473522256, 44674737948, 44875351526, 45075362981, 45274772302,
  45473579479, 45671784502, 45869387360, 46066388043, 46262786540, 46458582841, 46653776936, 46848368814, 47042358465, 47235745879,
  47428531045, 47620713952, 47812294591, 48003272950, 48193649019, 48383422788, 48572594246, 48761163382, 48949130186, 49136494647,
  49323256755, 49509416499, 49694973869, 49879928854, 50064281444, 50248031628, 50431179395, 50613724735, 50795667638, 50977008093,
  51157746090, 51337881618, 51517414667, 51696345227, 51874673287, 52052398837, 52229521867, 52406042367, 52581960327, 52757275737,
  52931988587, 53106098867, 53279606567, 53452511678, 53624814190, 53796514093, 53967611378, 54138106036, 54307998058, 54477287434,
  54645974155, 54814058212, 54981539597, 55148418300, 55314694313, 55480367628, 55645438236, 55809906130, 55973771301, 56137033741,
  56299693442, 56461750397, 56623204598, 56784056038, 56944304710, 57103950607, 57262993722, 57421434048, 57579271579, 57736506308,
  57893138230, 58049167338, 58204593626, 58359417089, 58513637722, 58667255519, 58820270475, 58972682586, 59124491846, 59275698251,
  59426301797, 59576302480, 59725700296, 59874495241, 60022687312, 60170276506, 60317262819, 60463646249, 60609426793, 60754604449,
  60899179214, 61043151086, 61186520064, 61329286145, 61471449329, 61613009614, 61753966999, 61894321484, 62034073068, 62173221750,
  62311767530, 62449710408, 62587050384, 62723787459, 62859921633, 62995452907, 63130381281, 63264706757, 63398429336, 63531549019,
  63664065808, 63795979704, 63927290710, 64057998827, 64188104057, 64317606403, 64446505866, 64574802450, 64702496157, 64829586989,
  64956074949, 65081960041, 65207242267, 65331921629, 65455998131, 65579471776, 65702342568, 65824610509, 65946275602, 66067337850,
  66187797257, 66307653825, 66426907558, 66545558458, 66663606529, 66781051773, 66897894193, 67014133791, 67129770570, 67244804532,
  67359235679, 67473064014, 67586289537, 67698912251, 67810932156, 67922349253, 68033163543, 68143375027, 68252983704, 68361989573,
  68470392634, 68578192886, 68685390327, 68791984954, 68897976765, 69003365756, 69108151924, 69212335263, 69315915769, 69418893435,
  69521268255, 69623040220, 69724209323, 69824775554, 69924738903, 70024099360, 70122856915, 70221011555, 70318563269, 70415512045,
  70511857870, 70607600732, 70702740617, 70797277512, 70891211404, 70984542280, 71077270126, 71169394928, 71260916673, 71351835348,
  71442150939, 71531863433, 71620972817, 71709479078, 71797382204, 71884682182, 71971379000, 72057472646, 72142963109, 72227850378,
  72312134442, 72395815291, 72478892916, 72561367307, 72643238455, 72724506352, 72805170990, 72885232363, 72964690463, 73043545285,
  73121796823, 73199445073, 73276490030, 73352931692, 73428770055, 73504005117, 73578636877, 73652665334, 73726090489, 73798912342,
  73871130894, 73942746148, 74013758107, 74084166774, 74153972154, 74223174253, 74291773076, 74359768630, 74427160923, 74493949963,
  74560135759, 74625718321, 74690697660, 74755073787, 74818846715, 74882016456, 74944583024, 75006546433, 75067906699, 75128663838,
  75188817866, 75248368800, 75307316659, 75365661461, 75423403226, 75480541974, 75537077726, 75593010504, 75648340329, 75703067224,
  75757191213, 75810712320, 75863630569, 75915945985, 75967658594, 76018768422, 76069275496, 76119179844, 76168481494, 76217180473,
  76265276811, 76312770537, 76359661680, 76405950271, 76451636340, 76496719917, 76541201034, 76585079722, 76628356012, 76671029936,
  76713101526, 76754570813, 76795437830, 76835702608, 76875365180, 76914425577, 76952883832, 76990739976, 77027994041, 77064646059,
  77100696061, 77136144077, 77170990139, 77205234276, 77238876519, 77271916897, 77304355438, 77336192171, 77367427124, 77398060324,
  77428091796, 77457521566, 77486349659, 77514576098, 77542200906, 77569224104, 77595645713, 77621465752, 77646684240, 77671301192,
  77695316625, 77718730552, 77741542985, 77763753935, 77785363410, 77806371418, 77826777964, 77846583052, 77865786682, 77884388854,
  77902389564, 77919788807, 77936586575, 77952782857, 77968377640, 77983370907, 77997762640, 78011552816, 78024741410, 78037328393,
  78049313734, 78060697396, 78071479340, 78081659522, 78091237895, 78100214407, 78108589001, 78116361616, 78123532186, 78130100640,
  78136066902, 78141430889, 78146192513, 78150351679, 78153908286, 78156862227, 78159213386, 78160961639, 78162106856, 78162648895,
  78162587607, 78161922851, 78160654495, 78158782418, 78156306511, 78153226674, 78149542815, 78145254849, 78140362700, 78134866300,
  78128765587, 78122060509, 78114751019, 78106837079, 78098318656, 78089195726, 78079468271, 78069136278, 78058199742, 78046658664,
  78034513052, 78021762918, 78008408280, 77994449162, 77979885595, 77964717614, 77948945260, 77932568580, 77915587626, 77898002453,
  77879813123, 77861019701, 77841622257, 77821620864, 77801015601, 77779806549, 77757993794, 77735577425, 77712557536, 77688934222,
  77664707583, 77639877722, 77614444745, 77588408762, 77561769884, 77534528225, 77506683901, 77478237035, 77449187748, 77419536163,
  77389282406, 77358426604, 77326968886, 77294909383, 77262248227, 77228985552, 77195121493, 77160656185, 77125589766, 77089922372,
  77053654142, 77016785215, 76979315730, 76941245826, 76902575643, 76863305320, 76823434996, 76782964811, 76741894903, 76700225410,
  76657956469, 76615088217, 76571620789, 76527554320, 76482888943, 76437624789, 76391761989, 76345300672, 76298240964, 76250582989,
  76202326871, 76153472733, 76104020701, 76053970899, 76003323448, 75952078465, 75900236063, 75847796352, 75794759439, 75741125427,
  75686894416, 75632066503, 75576641781, 75520620336, 75464002251, 75406787604, 75348976466, 75290568904, 75231564980, 75171964749,
  75111768261, 75050975559, 74989586681, 74927601657, 74865020512, 74801843264, 74738069924, 74673700498, 74608734984, 74543173372,
  74477015643, 74410261770, 74342911718, 74274965444, 74206422895, 74137284009, 74067548714, 73997216929, 73926288562, 73854763512,
  73782641666, 73709922901, 73636607084, 73562694069, 73488183698, 73413075802, 73337370197, 73261066687, 73184165063, 73106665103,
  73028566569, 72949869209, 72870572756, 72790676927, 72710181424, 72629085932, 72547390118, 72465093632, 72382196105, 72298697149,
  72214596357, 72129893301, 72044587534, 71958678585, 71872165962, 71785049148, 71697327603, 71609000759, 71520068023, 71430528773,
  71340382359, 71249628100, 71158265283, 71066293163, 70973710958, 70880517849, 70786712978, 70692295445, 70597264307, 70501618573,
  70405357202, 70308479099, 70210983111, 70112868021, 70014132544, 69914775318, 69814794897, 69714189741, 69612958200, 69511098493,
  69408612034, 69305500218, 69201764784, 69097407621, 68992430053, 68886833383, 68780618872, 68673787788, 68566341380, 68458280879,
  68349607497, 68240322402, 68130426771, 68019921760, 67908808508, 67797088136, 67684761718, 67571830285, 67458294902, 67344156670,
  67229416562, 67114075506, 66998134520, 66881594577, 66764456658, 66646721868, 66528391092, 66409465170, 66289944951, 66169831323,
  66049125097, 65927827064, 65805937997, 65683458649, 65560389755, 65436732059, 65312486287, 65187653114, 65062233196, 64936227201,
  64809635776, 64682459612, 64554699316, 64426355381, 64297428343, 64167918718, 64037827552, 63907154860, 63775901130, 63644066828,
  63511652400, 63378658271, 63245084845, 63110932505, 62976201613, 62840892475, 62705005409, 62568540712, 62431498660, 62293879507,
  62155683483, 62016910761, 61877561527, 61737635945, 61597134156, 61456056277, 61314402364, 61172172488, 61029366696, 60885985011,
  60742027431, 60597493931, 60452384459, 60306698939, 60160437230, 60013599204, 59866184709, 59718193566, 59569625569, 59420480485,
  59270758571, 59120460484, 58969585810, 58818134195, 58666105167, 58513498225, 58360312927, 58206548712, 58052204985, 57897281682,
  57741778142, 57585693672, 57429027546, 57271779004, 57113947253, 56955531464, 56796530875, 56636944585, 56476771657, 56316011116,
  56154662055, 55992723421, 55830194121, 55667073133, 55503359280, 55339051684, 55174149194, 55008650501, 54842554250, 54675859039,
  54508563420, 54340666017, 54172165281, 54003059611, 53833347354, 53663026802, 53492096324, 53320554098, 53148398244, 52975626820,
  52802238023, 52628229890, 52453600085, 52278346523, 52102466976, 51925959011, 51748820361, 51571048418, 51392640798, 51213594694,
  51033907438, 50853576210, 50672598083, 50490970053, 50308688992, 50125751640, 49942154644, 49757894532, 49572967709, 49387370459,
  49201098899, 49014149145, 48826517010, 48638198143, 48449188022, 48259481940, 48069074994, 47877962073, 47686137842, 47493596727,
  47300332898, 47106340314, 46911612546, 46716142837, 46519924077, 46322948762, 46125208957, 45926696252, 45727401705, 45527315803,
  45326428314, 45124728235, 44922203669, 44718841668, 44514628043, 44309547077, 44103581173, 43896710323, 43688910449, 43480722774,
  43272145558, 43063238640, 42854029266, 42644423015, 42434418084, 42224008384, 42013196340, 41801980093, 41590357763, 41378327449,
  41165882844, 40953026399, 40739756154, 40526070126, 40311966314, 40097438172, 39882479071, 39667096054, 39451296246, 39235059037,
  39018377568, 38801268387, 38583724601, 38365748750, 38147362524, 37928530147, 37709244475, 37489507999, 37269328148, 37048692716,
  36827599273, 36606045350, 36384028470, 36161546113, 35938600834, 35715190084, 35491306109, 35266946253, 35042113104, 34816803973,
  34591026780, 34364768144, 34138009077, 33910757519, 33683010586, 33454858970, 33226128368, 32996899063, 32767168041, 32536932245,
  32306188578, 32074933898, 31843165020, 31610878714, 31378065803, 31144728870, 30910864544, 30676469404, 30441539980, 30206072748,
  29970057943, 29733498133, 29496389633, 29258728714, 29020511564, 28781727856, 28542380146, 28302464465, 28061976754, 27820912900,
  27579268723, 27337039976, 27094222337, 26850804488, 26606788897, 26362171021, 26116946236, 25871109837, 25624657038, 25377670739,
  25130219312, 24882121414, 24633386651, 24383994739, 24133940171, 23883232728, 23631851316, 23379790135, 23127138295, 22873794596,
  22619752852, 22365006778, 22109549931, 21853375746, 21596477539, 21338865599, 21080515756, 20821420880, 20561573646, 20300984600,
  20039628052, 19777496203, 19514599752, 19250911751, 18986481382, 18721261776, 18455224666, 18188361036, 17920661596, 17652116837,
  17382737857, 17112493732, 16841374167, 16569368607, 16296466158, 16022678116, 15747970451, 15472331291, 15195748431, 14918243595,
  14639787614, 14360315087, 14079866542, 13798415485, 13515924781, 13232420265, 12947841754, 12662224647, 12375494522, 12087672553,
  11798729919, 11508645767, 11217404155, 10924980775, 10631350114, 10336493236, 10040386466, 9743005261, 9444325850, 9144315874,
  8842971243, 8540236569, 8236079962, 7930467798, 7623364271, 7314731109, 7004528447, 6692712637, 6379238151, 6064055537,
  5747123223, 5428369206, 5107731528, 4785142982, 4460529842, 4133811182, 3804898301, 3473692313, 3140087266, 2803951588,
  2465143718, 2123500785, 1778832181, 1430913952, 1079472289, 724171833, 364584955, 0]

private def c171_out : List Nat :=
[0, 305086391, 609576074, 913469030, 1216765239, 1519464682, 1821567340, 2123073194, 2423982225, 2724294414,
  3024009742, 3323128189, 3621649738, 3919574369, 4216902063, 4513632802, 4809766567, 5105303340, 5400243102, 5694585834,
  5988331518, 6281480135, 6574031667, 6865986096, 7157343403, 7448103570, 7738266578, 8027832410, 8316801047, 8605172471,
  8892946664, 9180123608, 9466703285, 9752685676, 10038070764, 10322858531, 10607048959, 10890642031, 11173637728, 11456036033,
  11737836928, 12019040395, 12299646417, 12579654976, 12859066055, 13137879636, 13416095701, 13693714233, 13970735215, 14247158629,
  14522984458, 14798212685, 15072843292, 15346876263, 15620311580, 15893149226, 16165389183, 16437031435, 16708075965, 16978522756,
  17248371790, 17517623051, 17786276522, 18054332187, 18321790028, 18588650029, 18854912173, 19120576444, 19385642825, 19650111299,
  19913981850, 20177254462, 20439929118, 20702005801, 20963484496, 21224365186, 21484647855, 21744332487, 22003419066, 22261907576,
  22519798001, 22777090324, 23033784530, 23289880604, 23545378529, 23800278290, 24054579871, 24308283256, 24561388430, 24813895378,
  25065804084, 25317114533, 25567826709, 25817940598, 26067456184, 26316373452, 26564692387, 26812412974, 27059535198, 27306059044,
  27551984498, 27797311545, 28042040170, 28286170359, 28529702097, 28772635370, 29014970163, 29256706463, 29497844255, 29738383525,
  29978324259, 30217666443, 30456410063, 30694555105, 30932101556, 31169049402, 31405398629, 31641149224, 31876301174, 32110854465,
  32344809084, 32578165018, 32810922254, 33043080778, 33274640578, 33505601641, 33735963954, 33965727505, 34194892281, 34423458269,
  34651425457, 34878793833, 35105563384, 35331734098, 35557305963, 35782278967, 36006653099, 36230428346, 36453604696, 36676182138,
  36898160660, 37119540251, 37340320899, 37560502592, 37780085320, 37999069071, 38217453834, 38435239597, 38652426350, 38869014082,
  39085002781, 39300392437, 39515183039, 39729374577, 39942967039, 40155960416, 40368354696, 40580149869, 40791345924, 41001942851,
  41211940640, 41421339280, 41630138761, 41838339073, 42045940205, 42252942148, 42459344890, 42665148422, 42870352734, 43074957815,
  43278963655, 43482370244, 43685177572, 43887385629, 44088994404, 44290003887, 44490414068, 44690224936, 44889436482, 45088048695,
  45286061564, 45483475079, 45680289230, 45876504006, 46072119397, 46267135393, 46461551983, 46655369156, 46848586902, 47041205210,
  47233224070, 47424643471, 47615463402, 47805683853, 47995304812, 48184326270, 48372748215, 48560570637, 48747793525, 48934416868,
  49120440656, 49305864877, 49490689521, 49674914577, 49858540035, 50041565883, 50223992111, 50405818708, 50587045664, 50767672968,
  50947700609, 51127128576, 51305956859, 51484185448, 51661814332, 51838843500, 52015272942, 52191102648, 52366332608, 52540962811,
  52714993247, 52888423906, 53061254778, 53233485852, 53405117119, 53576148570, 53746580194, 53916411982, 54085643925, 54254276013,
  54422308236, 54589740586, 54756573053, 54922805629, 55088438304, 55253471070, 55417903919, 55581736841, 55744969829, 55907602874,
  56069635968, 56231069103, 56391902272, 56552135467, 56711768680, 56870801904, 57029235132, 57187068357, 57344301571, 57500934769,
  57656967943, 57812401088, 57967234197, 58121467264, 58275100284, 58428133250, 58580566158, 58732399002, 58883631777, 59034264478,
  59184297100, 59333729639, 59482562090, 59630794449, 59778426712, 59925458876, 60071890937, 60217722891, 60362954735, 60507586466,
  60651618082, 60795049579, 60937880956, 61080112210, 61221743338, 61362774339, 61503205211, 61643035953, 61782266563, 61920897040,
  62058927383, 62196357591, 62333187664, 62469417601, 62605047401, 62740077064, 62874506590, 63008335979, 63141565232, 63274194348,
  63406223328, 63537652173, 63668480883, 63798709459, 63928337902, 64057366213, 64185794393, 64313622442, 64440850363, 64567478156,
  64693505823, 64818933365, 64943760783, 65067988079, 65191615254, 65314642310, 65437069247, 65558896068, 65680122773, 65800749364,
  65920775842, 66040202208, 66159028463, 66277254607, 66394880642, 66511906568, 66628332386, 66744158095, 66859383696, 66974009189,
  67088034573, 67201459848, 67314285012, 67426510064, 67538135003, 67649159826, 67759584532, 67869409117, 67978633578, 68087257912,
  68195282114, 68302706180, 68409530104, 68515753880, 68621377502, 68726400962, 68830824253, 68934647365, 69037870289, 69140493015,
  69242515532, 69343937827, 69444759889, 69544981704, 69644603259, 69743624541, 69842045535, 69939866227, 70037086602, 70133706645,
  70229726341, 70325145674, 70419964629, 70514183191, 70607801344, 70700819072, 70793236360, 70885053192, 70976269553, 71066885428,
  71156900801, 71246315658, 71335129985, 71423343767, 71510956990, 71597969640, 71684381704, 71770193169, 71855404023, 71940014253,
  72024023848, 72107432797, 72190241089, 72272448714, 72354055662, 72435061925, 72515467493, 72595272359, 72674476516, 72753079957,
  72831082675, 72908484666, 72985285924, 73061486446, 73137086228, 73212085268, 73286483563, 73360281112, 73433477915, 73506073971,
  73578069282, 73649463849, 73720257675, 73790450762, 73860043114, 73929034736, 73997425634, 74065215813, 74132405280, 74198994042,
  74264982108, 74330369487, 74395156189, 74459342224, 74522927603, 74585912338, 74648296442, 74710079928, 74771262810, 74831845103,
  74891826822, 74951207983, 75009988603, 75068168699, 75125748290, 75182727394, 75239106030, 75294884218, 75350061978, 75404639331,
  75458616299, 75511992904, 75564769169, 75616945116, 75668520770, 75719496155, 75769871295, 75819646215, 75868820941, 75917395498,
  75965369913, 76012744213, 76059518424, 76105692573, 76151266688, 76196240797, 76240614927, 76284389106, 76327563362, 76370137723,
  76412112217, 76453486872, 76494261716, 76534436778, 76574012085, 76612987665, 76651363545, 76689139753, 76726316316, 76762893260,
  76798870612, 76834248397, 76869026641, 76903205369, 76936784605, 76969764372, 77002144694, 77033925593, 77065107090, 77095689206,
  77125671961, 77155055373, 77183839460, 77212024239, 77239609724, 77266595930, 77292982870, 77318770555, 77343958996, 77368548200,
  77392538175, 77415928926, 77438720456, 77460912766, 77482505856, 77503499724, 77523894365, 77543689772, 77562885936, 77581482845,
  77599480485, 77616878840, 77633677889, 77649877611, 77665477979, 77680478965, 77694880538, 77708682661, 77721885296, 77734488401,
  77746491928, 77757895827, 77768700043, 77778904517, 77788509185, 77797513979, 77805918824, 77813723641, 77820928345, 77827532846,
  77833537047, 77838940845, 77843744130, 77847946784, 77851548682, 77854549691, 77856949669, 77858748464, 77859945934, 77860541946,
  77860536375, 77859929107, 77858720039, 77856909078, 77854496137, 77851481138, 77847864011, 77843644692, 77838823126, 77833399265,
  77827373067, 77820744498, 77813513531, 77805680145, 77797244325, 77788206064, 77778565360, 77768322217, 77757476646, 77746028662,
  77733978287, 77721325547, 77708070475, 77694213109, 77679753493, 77664691675, 77649027709, 77632761653, 77615893569, 77598423524,
  77580351589, 77561677839, 77542402353, 77522525214, 77502046508, 77480966325, 77459284758, 77437001904, 77414117863, 77390632738,
  77366546635, 77341859663, 77316571934, 77290683561, 77264194661, 77237105355, 77209415763, 77181126008, 77152236215, 77122746510,
  77092657021, 77061967878, 77030679213, 76998791157, 76966303844, 76933217408, 76899531985, 76865247710, 76830364720, 76794883152,
  76758803143, 76722124831, 76684848353, 76646973847, 76608501450, 76569431299, 76529763531, 76489498281, 76448635684, 76407175875,
  76365118986, 76322465150, 76279214498, 76235367159, 76190923260, 76145882928, 76100246286, 76054013457, 76007184561, 75959759719,
  75911739055, 75863122689, 75813910739, 75764103320, 75713700542, 75662702513, 75611109336, 75558921111, 75506137937, 75452759907,
  75398787111, 75344219633, 75289057553, 75233300945, 75176949879, 75120004419, 75062464623, 75004330544, 74945602230, 74886279721,
  74826363052, 74765852251, 74704747341, 74643048336, 74580755246, 74517868075, 74454386817, 74390311460, 74325641983, 74260378357,
  74194520545, 74128068502, 74061022173, 73993381493, 73925146389, 73856316778, 73786892566, 73716873651, 73646259918, 73575051243,
  73503247491, 73430848515, 73357854156, 73284264243, 73210078591, 73135297004, 73059919272, 72983945172, 72907374466, 72830206901,
  72752442210, 72674080111, 72595120304, 72515562475, 72435406291, 72354651403, 72273297442, 72191344021, 72108790735, 72025637156,
  71941882839, 71857527314, 71772570091, 71687010655, 71600848467, 71514082963, 71426713552, 71338739616, 71250160507, 71160975548,
  71071184030, 70980785212, 70889778316, 70798162529, 70705936998, 70613100829, 70519653084, 70425592780, 70330918882, 70235630303,
  70139725898, 70043204459, 69946064710, 69848305301, 69749924797, 69650921669, 69551294282, 69451040869, 69350162833, 69248661559,
  69146538414, 69043795106, 68940433493, 68836454871, 68731860516, 68626651661, 68520829548, 68414395398, 68307350417, 68199695790,
  68091432660, 67982562177, 67873085473, 67763003662, 67652317839, 67541029055, 67429138316, 67316646662, 67203555171, 67089864793,
  66975576431, 66860691082, 66745209695, 66629133229, 66512462764, 66395199165, 66277343250, 66158895846, 66039857819, 65920229959,
  65800013037, 65679207805, 65557814995, 65435835322, 65313269511, 65190118268, 65066382248, 64942062088, 64817158437, 64691671923,
  64565603218, 64438952911, 64311721476, 64183909432, 64055517278, 63926546039, 63796995716, 63666866778, 63536159676, 63404874839,
  63273012675, 63140573572, 63007557897, 62873965996, 62739798159, 62605054690, 62469735870, 62333841960, 62197373199, 62060329804,
  61922711932, 61784519756, 61645753426, 61506413069, 61366498789, 61226010629, 61084948647, 60943312877, 60801103330, 60658319991,
  60514962822, 60371031761, 60226526720, 60081447545, 59935794098, 59789566216, 59642763708, 59495386359, 59347433925, 59198906649,
  59049805174, 58900129076, 58749877991, 58599051439, 58447648910, 58295669955, 58143114003, 57989980453, 57836269228, 57681979661,
  57527111052, 57371662668, 57215633743, 57059023477, 56901831036, 56744055650, 56585696413, 56426752383, 56267222579, 56107106090,
  55946401857, 55785108784, 55623225843, 55460751855, 55297685935, 55134026929, 54969773524, 54804924363, 54639478042, 54473433110,
  54306788190, 54139541730, 53971692129, 53803237733, 53634176833, 53464507798, 53294228805, 53123337975, 52951833367, 52779713178,
  52606975446, 52433617838, 52259638271, 52085034520, 51909804155, 51733944912, 51557454187, 51380329600, 51202568349, 51024167772,
  50845125054, 50665437275, 50485101438, 50304114422, 50122472975, 49940173754, 49757213295, 49573588013, 49389294204, 49204327996,
  49018685516, 48832362590, 48645354882, 48457657885, 48269266908, 48080177064, 47890383262, 47699880185, 47508662281, 47316723741,
  47124058547, 46930660295, 46736522257, 46541637350, 46345998102, 46149596612, 45952424505, 45754472878, 45555732260, 45356192466,
  45155842543, 44954670649, 44752663897, 44549808165, 44346087813, 44141485332, 43935980813, 43729550303, 43522733724, 43315529344,
  43107935423, 42900011800, 42691785720, 42483162763, 42274141126, 42064714720, 41854885971, 41644653019, 41434013983, 41222966964,
  41011505653, 40799632502, 40587345551, 40374642817, 40161522299, 39947977452, 39734001645, 39519601922, 39304785409, 39089531494,
  38873833319, 38657707432, 38441146940, 38224154383, 38006751451, 37788902368, 37570599990, 37351846809, 37132650252, 36912998114,
  36692887965, 36472317336, 36251283751, 36029784689, 35807822704, 35585395248, 35362494567, 35139118005, 34915268150, 34690942313,
  34466148415, 34240873073, 34015097301, 33788829037, 33562065398, 33334897076, 33107149768, 32878903757, 32650156029, 32420903527,
  32191143154, 31960871768, 31730086184, 31498783173, 31266953556, 31034599917, 30801718885, 30568307040, 30334360910, 30099876972,
  29864845461, 29629268945, 29393143739, 29156466114, 28919232258, 28681431844, 28443067428, 28204135042, 27964630625, 27724550065,
  27483889182, 27242643729, 27000809385, 26758374830, 26515342533, 26271707951, 26027466461, 25782613357, 25537143852, 25291140847,
  25044672715, 24797558111, 24549806643, 24301398025, 24052326751, 23802602602, 23552204484, 23301126597, 23049458051, 22797097647,
  22544039197, 22290276418, 22035802865, 21780611975, 21524697062, 21268068417, 21010701868, 20752590286, 20493726346, 20234120594,
  19973747341, 19712598787, 19450685630, 19187980923, 18924533849, 18660297537, 18395243722, 18129363386, 17862647240, 17595085776,
  17326690091, 17057429260, 16787292989, 16516270724, 16244351569, 15971546821, 15697822450, 15423166584, 15147567018, 14871045476,
  14593572789, 14315083556, 14035618305, 13755150542, 13473643132, 13191121911, 12907526694, 12622892881, 12337146050, 12050307375,
  11762348036, 11473247178, 11182988860, 10891548774, 10598901407, 10305027823, 10009904347, 9713506436, 9415810320, 9116783638,
  8816422301, 8514670921, 8211497608, 7906868738, 7600748505, 7293098637, 6983879269, 6673046753, 6360555561, 6046356241,
  5730407221, 5412636498, 5092982114, 4771376863, 4447747017, 4122011652, 3794082065, 3463859371, 3131237618, 2796085235,
  2458260659, 2117601020, 1773915710, 1426980775, 1076522407, 722205245, 363601661, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1017 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 887 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 119009595 119932150 1000000 tailC_130_1024 887 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 841557411816 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    841557411816 * 922555 ^ 300 ≤ 27 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 27 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1017, (runPrimalTours 1017 130 1024 300 (gsInitList180 1017)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1017) (b := 130) (epsP := 1024) (s_sub_b := 887) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 119009595) (bp := 119932150) (p := 922555) (q := 1000000)
    (D := 1000000000) (A := 841557411816) (B := 27) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 1017 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 847) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1017 170 44000 10 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 847) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1017 170 44000 24 u130 = c170_out := by
  have ha0 : runPrimalTours 1017 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1017 170 44000 24 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 1017 170 44000 t u130) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 1017 170 44000 14 10 u130).trans
        ((congrArg (runPrimalTours 1017 170 44000 10) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1017 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 846) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1017 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1017 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 303295633 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1017 W14_D_FIN W14_EPS_172 (runCone 1017 w14OuterCone c171_out) = 303295633 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 303295633 D24 (84246250 * 84246250) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1017 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1017 1017 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1017 1017 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1017, (gsSchedUQ24_180 1017 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1017 w14OuterStages = (runPrimalTours 1017 171 W14_EPS_172 3 (runPrimalTours 1017 170 W14_EPS_172 24 (runPrimalTours 1017 130 W14_EPS_PRE 300 (gsInitList180 1017)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1017 w14OuterStages = (runPrimalTours 1017 171 44000 3 (runPrimalTours 1017 170 44000 24 (runPrimalTours 1017 130 1024 300 (gsInitList180 1017)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1017, (runPrimalTours 1017 170 44000 24 (runPrimalTours 1017 130 1024 300 (gsInitList180 1017))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1017 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1017) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1017) (le_refl 1017)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1017) (le_refl 1017)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 303295633 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1017 W14_D_FIN W14_EPS_172
            (runCone 1017 w14OuterCone (gsSchedUQ24_180 1017 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1017 W14_D_FIN W14_EPS_172 (runCone 1017 w14OuterCone c171_out) := hmono_n
      _ = 303295633 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((303295633 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((84246250 * 84246250 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
