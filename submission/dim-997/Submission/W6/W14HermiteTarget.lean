import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 997` Hermite Multiplier (`gamma = 70118477 / 10000 = 7011.847700`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x16 -> 171x7` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `297136323` (`gamma_exact = 7011.819409 <= 7011.847700`).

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
def W14_GAMMA_NUM : Nat := 70118477
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 16 W14_EPS_172
  , .primal 171 7 W14_EPS_172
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
[0, 2515784448, 5026517120, 7532198016, 10032827136, 12528404480, 15018930048, 17504403840, 19984825856, 22460196096,
  24930514560, 27395781248, 29855996160, 32311159296, 34761270656, 37206330240, 39646338048, 42081294080, 44511198336, 46936050816,
  49355851520, 51770600448, 54180297600, 56584942976, 58984536576, 61379078400, 63768568448, 66153006720, 68532393216, 70906727936,
  73276010880, 75640242048, 77999421440, 80353549056, 82702624896, 85046648960, 87385621248, 89719541760, 92048410496, 94372227456,
  96690992640, 99004706048, 101313367680, 103616977536, 105915535616, 108209041920, 110497496448, 112780899200, 115059250176, 117332549376,
  119600796800, 121863992448, 124122136320, 126375228416, 128623268736, 130866257280, 133104194048, 135337079040, 137564912256, 139787693696,
  142005423360, 144218101248, 146425727360, 148628301696, 150825824256, 153018295040, 155205714048, 157388081280, 159565396736, 161737660416,
  163904872320, 166067032448, 168224140800, 170376197376, 172523202176, 174665155200, 176802056448, 178933905920, 181060703616, 183182449536,
  185299143680, 187410786048, 189517376640, 191618915456, 193715402496, 195806837760, 197893221248, 199974552960, 202050832896, 204122061056,
  206188237440, 208249362048, 210305434880, 212356455936, 214402425216, 216443342720, 218479208448, 220510022400, 222535784576, 224556494976,
  226572153600, 228582760448, 230588315520, 232588818816, 234584270336, 236574670080, 238560018048, 240540314240, 242515558656, 244485751296,
  246450892160, 248410981248, 250366018560, 252316004096, 254260937856, 256200819840, 258135650048, 260065428480, 261990155136, 263909830016,
  265824453120, 267734024448, 269638544000, 271538011776, 273432427776, 275321792000, 277206104448, 279085365120, 280959574016, 282828731136,
  284692836480, 286551890048, 288405891840, 290254841856, 292098740096, 293937586560, 295771381248, 297600124160, 299423815296, 301242454656,
  303056042240, 304864578048, 306668062080, 308466494336, 310259874816, 312048203520, 313831480448, 315609705600, 317382878976, 319151000576,
  320914070400, 322672088448, 324425054720, 326172969216, 327915831936, 329653642880, 331386402048, 333114109440, 334836765056, 336554368896,
  338266920960, 339974421248, 341676869760, 343374266496, 345066611456, 346753904640, 348436146048, 350113335680, 351785473536, 353452559616,
  355114593920, 356771576448, 358423507200, 360070386176, 361712213376, 363348988800, 364980712448, 366607384320, 368229004416, 369845572736,
  371457089280, 373063554048, 374664967040, 376261328256, 377852637696, 379438895360, 381020101248, 382596255360, 384167357696, 385733408256,
  387294407040, 388850354048, 390401249280, 391947092736, 393487884416, 395023624320, 396554312448, 398079948800, 399600533376, 401116066176,
  402626547200, 404131976448, 405632353920, 407127679616, 408617953536, 410103175680, 411583346048, 413058464640, 414528531456, 415993546496,
  417453509760, 418908421248, 420358280960, 421803088896, 423242845056, 424677549440, 426107202048, 427531802880, 428951351936, 430365849216,
  431775294720, 433179688448, 434579030400, 435973320576, 437362558976, 438746745600, 440125880448, 441499963520, 442868994816, 444232974336,
  445591902080, 446945778048, 448294602240, 449638374656, 450977095296, 452310764160, 453639381248, 454962946560, 456281460096, 457594921856,
  458903331840, 460206690048, 461504996480, 462798251136, 464086454016, 465369605120, 466647704448, 467920752000, 469188747776, 470451691776,
  471709584000, 472962424448, 474210213120, 475452950016, 476690635136, 477923268480, 479150850048, 480373379840, 481590857856, 482803284096,
  484010658560, 485212981248, 486410252160, 487602471296, 488789638656, 489971754240, 491148818048, 492320830080, 493487790336, 494649698816,
  495806555520, 496958360448, 498105113600, 499246814976, 500383464576, 501515062400, 502641608448, 503763102720, 504879545216, 505990935936,
  507097274880, 508198562048, 509294797440, 510385981056, 511472112896, 512553192960, 513629221248, 514700197760, 515766122496, 516826995456,
  517882816640, 518933586048, 519979303680, 521019969536, 522055583616, 523086145920, 524111656448, 525132115200, 526147522176, 527157877376,
  528163180800, 529163432448, 530158632320, 531148780416, 532133876736, 533113921280, 534088914048, 535058855040, 536023744256, 536983581696,
  537938367360, 538888101248, 539832783360, 540772413696, 541706992256, 542636519040, 543560994048, 544480417280, 545394788736, 546304108416,
  547208376320, 548107592448, 549001756800, 549890869376, 550774930176, 551653939200, 552527896448, 553396801920, 554260655616, 555119457536,
  555973207680, 556821906048, 557665552640, 558504147456, 559337690496, 560166181760, 560989621248, 561808008960, 562621344896, 563429629056,
  564232861440, 565031042048, 565824170880, 566612247936, 567395273216, 568173246720, 568946168448, 569714038400, 570476856576, 571234622976,
  571987337600, 572735000448, 573477611520, 574215170816, 574947678336, 575675134080, 576397538048, 577114890240, 577827190656, 578534439296,
  579236636160, 579933781248, 580625874560, 581312916096, 581994905856, 582671843840, 583343730048, 584010564480, 584672347136, 585329078016,
  585980757120, 586627384448, 587268960000, 587905483776, 588536955776, 589163376000, 589784744448, 590401061120, 591012326016, 591618539136,
  592219700480, 592815810048, 593406867840, 593992873856, 594573828096, 595149730560, 595720581248, 596286380160, 596847127296, 597402822656,
  597953466240, 598499058048, 599039598080, 599575086336, 600105522816, 600630907520, 601151240448, 601666521600, 602176750976, 602681928576,
  603182054400, 603677128448, 604167150720, 604652121216, 605132039936, 605606906880, 606076722048, 606541485440, 607001197056, 607455856896,
  607905464960, 608350021248, 608789525760, 609223978496, 609653379456, 610077728640, 610497026048, 610911271680, 611320465536, 611724607616,
  612123697920, 612517736448, 612906723200, 613290658176, 613669541376, 614043372800, 614412152448, 614775880320, 615134556416, 615488180736,
  615836753280, 616180274048, 616518743040, 616852160256, 617180525696, 617503839360, 617822101248, 618135311360, 618443469696, 618746576256,
  619044631040, 619337634048, 619625585280, 619908484736, 620186332416, 620459128320, 620726872448, 620989564800, 621247205376, 621499794176,
  621747331200, 621989816448, 622227249920, 622459631616, 622686961536, 622909239680, 623126466048, 623338640640, 623545763456, 623747834496,
  623944853760, 624136821248, 624323736960, 624505600896, 624682413056, 624854173440, 625020882048, 625182538880, 625339143936, 625490697216,
  625637198720, 625778648448, 625915046400, 626046392576, 626172686976, 626293929600, 626410120448, 626521259520, 626627346816, 626728382336,
  626824366080, 626915298048, 627001178240, 627082006656, 627157783296, 627228508160, 627294181248, 627354802560, 627410372096, 627460889856,
  627506355840, 627546770048, 627582132480, 627612443136, 627637702016, 627657909120, 627673064448, 627683168000, 627688219776, 627688219776,
  627683168000, 627673064448, 627657909120, 627637702016, 627612443136, 627582132480, 627546770048, 627506355840, 627460889856, 627410372096,
  627354802560, 627294181248, 627228508160, 627157783296, 627082006656, 627001178240, 626915298048, 626824366080, 626728382336, 626627346816,
  626521259520, 626410120448, 626293929600, 626172686976, 626046392576, 625915046400, 625778648448, 625637198720, 625490697216, 625339143936,
  625182538880, 625020882048, 624854173440, 624682413056, 624505600896, 624323736960, 624136821248, 623944853760, 623747834496, 623545763456,
  623338640640, 623126466048, 622909239680, 622686961536, 622459631616, 622227249920, 621989816448, 621747331200, 621499794176, 621247205376,
  620989564800, 620726872448, 620459128320, 620186332416, 619908484736, 619625585280, 619337634048, 619044631040, 618746576256, 618443469696,
  618135311360, 617822101248, 617503839360, 617180525696, 616852160256, 616518743040, 616180274048, 615836753280, 615488180736, 615134556416,
  614775880320, 614412152448, 614043372800, 613669541376, 613290658176, 612906723200, 612517736448, 612123697920, 611724607616, 611320465536,
  610911271680, 610497026048, 610077728640, 609653379456, 609223978496, 608789525760, 608350021248, 607905464960, 607455856896, 607001197056,
  606541485440, 606076722048, 605606906880, 605132039936, 604652121216, 604167150720, 603677128448, 603182054400, 602681928576, 602176750976,
  601666521600, 601151240448, 600630907520, 600105522816, 599575086336, 599039598080, 598499058048, 597953466240, 597402822656, 596847127296,
  596286380160, 595720581248, 595149730560, 594573828096, 593992873856, 593406867840, 592815810048, 592219700480, 591618539136, 591012326016,
  590401061120, 589784744448, 589163376000, 588536955776, 587905483776, 587268960000, 586627384448, 585980757120, 585329078016, 584672347136,
  584010564480, 583343730048, 582671843840, 581994905856, 581312916096, 580625874560, 579933781248, 579236636160, 578534439296, 577827190656,
  577114890240, 576397538048, 575675134080, 574947678336, 574215170816, 573477611520, 572735000448, 571987337600, 571234622976, 570476856576,
  569714038400, 568946168448, 568173246720, 567395273216, 566612247936, 565824170880, 565031042048, 564232861440, 563429629056, 562621344896,
  561808008960, 560989621248, 560166181760, 559337690496, 558504147456, 557665552640, 556821906048, 555973207680, 555119457536, 554260655616,
  553396801920, 552527896448, 551653939200, 550774930176, 549890869376, 549001756800, 548107592448, 547208376320, 546304108416, 545394788736,
  544480417280, 543560994048, 542636519040, 541706992256, 540772413696, 539832783360, 538888101248, 537938367360, 536983581696, 536023744256,
  535058855040, 534088914048, 533113921280, 532133876736, 531148780416, 530158632320, 529163432448, 528163180800, 527157877376, 526147522176,
  525132115200, 524111656448, 523086145920, 522055583616, 521019969536, 519979303680, 518933586048, 517882816640, 516826995456, 515766122496,
  514700197760, 513629221248, 512553192960, 511472112896, 510385981056, 509294797440, 508198562048, 507097274880, 505990935936, 504879545216,
  503763102720, 502641608448, 501515062400, 500383464576, 499246814976, 498105113600, 496958360448, 495806555520, 494649698816, 493487790336,
  492320830080, 491148818048, 489971754240, 488789638656, 487602471296, 486410252160, 485212981248, 484010658560, 482803284096, 481590857856,
  480373379840, 479150850048, 477923268480, 476690635136, 475452950016, 474210213120, 472962424448, 471709584000, 470451691776, 469188747776,
  467920752000, 466647704448, 465369605120, 464086454016, 462798251136, 461504996480, 460206690048, 458903331840, 457594921856, 456281460096,
  454962946560, 453639381248, 452310764160, 450977095296, 449638374656, 448294602240, 446945778048, 445591902080, 444232974336, 442868994816,
  441499963520, 440125880448, 438746745600, 437362558976, 435973320576, 434579030400, 433179688448, 431775294720, 430365849216, 428951351936,
  427531802880, 426107202048, 424677549440, 423242845056, 421803088896, 420358280960, 418908421248, 417453509760, 415993546496, 414528531456,
  413058464640, 411583346048, 410103175680, 408617953536, 407127679616, 405632353920, 404131976448, 402626547200, 401116066176, 399600533376,
  398079948800, 396554312448, 395023624320, 393487884416, 391947092736, 390401249280, 388850354048, 387294407040, 385733408256, 384167357696,
  382596255360, 381020101248, 379438895360, 377852637696, 376261328256, 374664967040, 373063554048, 371457089280, 369845572736, 368229004416,
  366607384320, 364980712448, 363348988800, 361712213376, 360070386176, 358423507200, 356771576448, 355114593920, 353452559616, 351785473536,
  350113335680, 348436146048, 346753904640, 345066611456, 343374266496, 341676869760, 339974421248, 338266920960, 336554368896, 334836765056,
  333114109440, 331386402048, 329653642880, 327915831936, 326172969216, 324425054720, 322672088448, 320914070400, 319151000576, 317382878976,
  315609705600, 313831480448, 312048203520, 310259874816, 308466494336, 306668062080, 304864578048, 303056042240, 301242454656, 299423815296,
  297600124160, 295771381248, 293937586560, 292098740096, 290254841856, 288405891840, 286551890048, 284692836480, 282828731136, 280959574016,
  279085365120, 277206104448, 275321792000, 273432427776, 271538011776, 269638544000, 267734024448, 265824453120, 263909830016, 261990155136,
  260065428480, 258135650048, 256200819840, 254260937856, 252316004096, 250366018560, 248410981248, 246450892160, 244485751296, 242515558656,
  240540314240, 238560018048, 236574670080, 234584270336, 232588818816, 230588315520, 228582760448, 226572153600, 224556494976, 222535784576,
  220510022400, 218479208448, 216443342720, 214402425216, 212356455936, 210305434880, 208249362048, 206188237440, 204122061056, 202050832896,
  199974552960, 197893221248, 195806837760, 193715402496, 191618915456, 189517376640, 187410786048, 185299143680, 183182449536, 181060703616,
  178933905920, 176802056448, 174665155200, 172523202176, 170376197376, 168224140800, 166067032448, 163904872320, 161737660416, 159565396736,
  157388081280, 155205714048, 153018295040, 150825824256, 148628301696, 146425727360, 144218101248, 142005423360, 139787693696, 137564912256,
  135337079040, 133104194048, 130866257280, 128623268736, 126375228416, 124122136320, 121863992448, 119600796800, 117332549376, 115059250176,
  112780899200, 110497496448, 108209041920, 105915535616, 103616977536, 101313367680, 99004706048, 96690992640, 94372227456, 92048410496,
  89719541760, 87385621248, 85046648960, 82702624896, 80353549056, 77999421440, 75640242048, 73276010880, 70906727936, 68532393216,
  66153006720, 63768568448, 61379078400, 58984536576, 56584942976, 54180297600, 51770600448, 49355851520, 46936050816, 44511198336,
  42081294080, 39646338048, 37206330240, 34761270656, 32311159296, 29855996160, 27395781248, 24930514560, 22460196096, 19984825856,
  17504403840, 15018930048, 12528404480, 10032827136, 7532198016, 5026517120, 2515784448, 0]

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

private def sStar130 : List Nat :=
[0, 358885804, 717052103, 1074498897, 1431226186, 1787233970, 2142522249, 2497091023, 2850940292, 3204070056,
  3556480315, 3908171069, 4259142318, 4609394062, 4958926301, 5307739035, 5655832264, 6003205988, 6349860207, 6695794921,
  7041010130, 7385505834, 7729282033, 8072338727, 8414675916, 8756293600, 9097191779, 9437370454, 9776829624, 10115569289,
  10453589449, 10790890104, 11127471254, 11463332899, 11798475039, 12132897674, 12466600804, 12799584430, 13131848551, 13463393167,
  13794218278, 14124323884, 14453709985, 14782376581, 15110323672, 15437551258, 15764059339, 16089847915, 16414916986, 16739266552,
  17062896613, 17385807169, 17707998220, 18029469766, 18350221807, 18670254343, 18989567374, 19308160900, 19626034920, 19943189435,
  20259624445, 20575339950, 20890335950, 21204612445, 21518169434, 21831006918, 22143124897, 22454523371, 22765202339, 23075161802,
  23384401760, 23692922212, 24000723159, 24307804600, 24614166536, 24919808967, 25224731892, 25528935312, 25832419226, 26135183635,
  26437228538, 26738553936, 27039159828, 27339046215, 27638213096, 27936660472, 28234388342, 28531396707, 28827685566, 29123254920,
  29418104768, 29712235111, 30005645948, 30298337280, 30590309107, 30881561428, 31172094244, 31461907554, 31751001359, 32039375658,
  32327030452, 32613965741, 32900181524, 33185677802, 33470454575, 33754511843, 34037849606, 34320467863, 34602366615, 34883545862,
  35164005604, 35443745841, 35722766573, 36001067800, 36278649522, 36555511740, 36831654453, 37107077661, 37381781364, 37655765563,
  37929030257, 38201575446, 38473401131, 38744507311, 39014893987, 39284561159, 39553508826, 39821736989, 40089245648, 40356034802,
  40622104452, 40887454598, 41152085240, 41415996377, 41679188010, 41941660139, 42203412764, 42464445885, 42724759502, 42984353615,
  43243228224, 43501383329, 43758818930, 44015535027, 44271531619, 44526808707, 44781366291, 45035204371, 45288322947, 45540722019,
  45792401587, 46043361650, 46293602209, 46543123264, 46791924814, 47040006860, 47287369401, 47534012438, 47779935970, 48025139997,
  48269624519, 48513389536, 48756435049, 48998761056, 49240367558, 49481254555, 49721422047, 49960870033, 50199598514, 50437607489,
  50674896959, 50911466923, 51147317381, 51382448333, 51616859779, 51850551719, 52083524153, 52315777080, 52547310501, 52778124415,
  53008218823, 53237593724, 53466249118, 53694185005, 53921401385, 54147898258, 54373675624, 54598733483, 54823071835, 55046690679,
  55269590016, 55491769846, 55713230168, 55933970983, 56153992290, 56373294090, 56591876382, 56809739167, 57026882444, 57243306214,
  57459010476, 57673995231, 57888260478, 58101806218, 58314632451, 58526739177, 58738126395, 58948794106, 59158742311, 59367971009,
  59576480200, 59784269885, 59991340063, 60197690735, 60403321901, 60608233561, 60812425716, 61015898365, 61218651509, 61420685148,
  61621999282, 61822593912, 62022469037, 62221624658, 62420060776, 62617777390, 62814774501, 63011052109, 63206610214, 63401448817,
  63595567918, 63788967517, 63981647614, 64173608210, 64364849304, 64555370898, 64745172991, 64934255583, 65122618675, 65310262267,
  65497186359, 65683390951, 65868876044, 66053641637, 66237687731, 66421014326, 66603621421, 66785509017, 66966677114, 67147125712,
  67326854811, 67505864411, 67684154512, 67861725114, 68038576216, 68214707819, 68390119922, 68564812525, 68738785628, 68912039231,
  69084573334, 69256387936, 69427483037, 69597858637, 69767514735, 69936451331, 70104668425, 70272166016, 70438944104, 70605002688,
  70770341768, 70934961343, 71098861413, 71262041978, 71424503037, 71586244589, 71747266634, 71907569172, 72067152201, 72226015722,
  72384159733, 72541584235, 72698289226, 72854274706, 73009540675, 73164087132, 73317914076, 73471021507, 73623409424, 73775077827,
  73926026716, 74076256090, 74225765948, 74374556290, 74522627116, 74669978425, 74816610217, 74962522491, 75107715248, 75252188486,
  75395942206, 75538976408, 75681291091, 75822886255, 75963761901, 76103918028, 76243354636, 76382071725, 76520069296, 76657347348,
  76793905882, 76929744898, 77064864396, 77199264377, 77332944841, 77465905788, 77598147219, 77729669135, 77860471536, 77990554423,
  78119917797, 78248561659, 78376486009, 78503690849, 78630176179, 78755942000, 78880988314, 79005315121, 79128922423, 79251810221,
  79373978516, 79495427310, 79616156604, 79736166399, 79855456697, 79974027499, 80091878807, 80209010622, 80325422946, 80441115781,
  80556089127, 80670342987, 80783877362, 80896692253, 81008787662, 81120163591, 81230820041, 81340757013, 81449974509, 81558472530,
  81666251077, 81773310152, 81879649755, 81985269887, 82090170549, 82194351742, 82297813466, 82400555721, 82502578508, 82603881827,
  82704465678, 82804330060, 82903474973, 83001900416, 83099606389, 83196592891, 83292859920, 83388407476, 83483235556, 83577344160,
  83670733285, 83763402930, 83855353092, 83946583770, 84037094961, 84126886663, 84215958873, 84304311588, 84391944806, 84478858524,
  84565052739, 84650527448, 84735282647, 84819318334, 84902634506, 84985231159, 85067108290, 85148265895, 85228703972, 85308422517,
  85387421527, 85465700998, 85543260928, 85620101313, 85696222150, 85771623436, 85846305168, 85920267343, 85993509958, 86066033011,
  86137836499, 86208920420, 86279284771, 86348929551, 86417854757, 86486060387, 86553546440, 86620312915, 86686359810, 86751687125,
  86816294858, 86880183009, 86943351578, 87005800564, 87067529968, 87128539790, 87188830031, 87248400691, 87307251772, 87365383275,
  87422795202, 87479487555, 87535460336, 87590713548, 87645247194, 87699061276, 87752155799, 87804530765, 87856186179, 87907122045,
  87957338367, 88006835151, 88055612401, 88103670122, 88151008320, 88197627001, 88243526171, 88288705836, 88333166003, 88376906679,
  88419927870, 88462229583, 88503811826, 88544674606, 88584817931, 88624241808, 88662946245, 88700931251, 88738196833, 88774742999,
  88810569757, 88845677116, 88880065083, 88913733667, 88946682875, 88978912715, 89010423196, 89041214324, 89071286107, 89100638552,
  89129271666, 89157185456, 89184379928, 89210855087, 89236610940, 89261647491, 89285964744, 89309562703, 89332441371, 89354600751,
  89376040844, 89396761651, 89416763173, 89436045408, 89454608354, 89472452007, 89489576364, 89505981419, 89521667164, 89536633591,
  89550880689, 89564408447, 89577216851, 89589305886, 89600675535, 89611325781, 89621256605, 89630467988, 89638959909, 89646732348,
  89653785283, 89660118692, 89665732553, 89670626844, 89674801542, 89678256625, 89680992071, 89683007857, 89684303961, 89684880362,
  89684737039, 89683873971, 89682291138, 89679988520, 89676966100, 89673223859, 89668761780, 89663579848, 89657678047, 89651056363,
  89643714784, 89635653297, 89626871892, 89617370559, 89607149290, 89596208078, 89584546917, 89572165803, 89559064733, 89545243705,
  89530702719, 89515441775, 89499460877, 89482760028, 89465339234, 89447198502, 89428337841, 89408757261, 89388456774, 89367436393,
  89345696132, 89323236008, 89300056039, 89276156243, 89251536641, 89226197255, 89200138108, 89173359224, 89145860630, 89117642352,
  89088704419, 89059046860, 89028669706, 88997572989, 88965756741, 88933220995, 88899965786, 88865991149, 88831297121, 88795883738,
  88759751038, 88722899059, 88685327839, 88647037418, 88608027834, 88568299128, 88527851339, 88486684507, 88444798672, 88402193874,
  88358870153, 88314827548, 88270066098, 88224585841, 88178386815, 88131469057, 88083832603, 88035477489, 87986403749, 87936611415,
  87886100520, 87834871093, 87782923162, 87730256754, 87676871894, 87622768604, 87567946904, 87512406811, 87456148341, 87399171506,
  87341476315, 87283062775, 87223930887, 87164080651, 87103512062, 87042225111, 86980219784, 86917496064, 86854053928, 86789893349,
  86725014293, 86659416721, 86593100589, 86526065846, 86458312434, 86389840288, 86320649335, 86250739496, 86180110683, 86108762798,
  86036695736, 85963909380, 85890403604, 85816178271, 85741233232, 85665568325, 85589183376, 85512078196, 85434252582, 85355706313,
  85276439150, 85196450873, 85115741281, 85034310189, 84952157428, 84869282846, 84785686306, 84701367692, 84616326899, 84530563836,
  84444078427, 84356870610, 84268940336, 84180287570, 84090912290, 84000814486, 83909994159, 83818451324, 83726186005, 83633198239,
  83539488072, 83445055561, 83349900773, 83254023783, 83157424676, 83060103546, 82962060496, 82863295634, 82763809079, 82663600955,
  82562671394, 82461020534, 82358648520, 82255555503, 82151741638, 82047207086, 81941952013, 81835976589, 81729280988, 81621865389,
  81513729973, 81404874929, 81295300460, 81185006768, 81073994059, 80962262538, 80849812411, 80736643884, 80622757163, 80508152454,
  80392829966, 80276789907, 80160032482, 80042557896, 79924366349, 79805458039, 79685833160, 79565491904, 79444434459, 79322661007,
  79200171726, 79076966790, 78953046367, 78828410619, 78703059702, 78576993766, 78450212957, 78322717414, 78194507269, 78065582643,
  77935943651, 77805590396, 77674522974, 77542741469, 77410245956, 77277036498, 77143113146, 77008475940, 76873124908, 76737060064,
  76600281409, 76462788931, 76324582604, 76185662386, 76046028219, 75905680028, 75764617722, 75622841192, 75480350311, 75337144934,
  75193224894, 75048590005, 74903240060, 74757174830, 74610394064, 74462897486, 74314684795, 74165755667, 74016109749, 73865746661,
  73714665996, 73562867315, 73410350151, 73257114003, 73103158337, 72948482584, 72793086138, 72636968354, 72480128548, 72322565993,
  72164279917, 72005269504, 71845533888, 71685072152, 71523883325, 71361966379, 71199320224, 71035943707, 70871835605, 70706994623,
  70541419386, 70375108434, 70208060217, 70040273083, 69871745271, 69702474900, 69532459953, 69361698260, 69190187477, 69017925049,
  68844913100, 68671153797, 68496649188, 68321401159, 68145411644, 67968682538, 67791216420, 67613014508, 67434078629, 67254410572,
  67074012089, 66892884895, 66711030667, 66528451046, 66345147634, 66161121950, 65976375523, 65790909843, 65604726362, 65417826495,
  65230211619, 65041883025, 64852842014, 64663089848, 64472627751, 64281456909, 64089578419, 63896993389, 63703702888, 63509707947,
  63315009555, 63119608663, 62923506181, 62726702980, 62529199836, 62330997539, 62132096838, 61932498440, 61732203011, 61531211175,
  61329524188, 61127143824, 60924070448, 60720304495, 60515846242, 60310695920, 60104853835, 59898320128, 59691094894, 59483178914,
  59274572182, 59065274648, 58855286211, 58644606723, 58433235986, 58221173752, 58008419855, 57794973943, 57580835614, 57366004411,
  57150479963, 56934261703, 56717349009, 56499741347, 56281437978, 56062438549, 55842742349, 55622348454, 55401255878, 55179463572,
  54956970422, 54733775408, 54509877279, 54285274716, 54059966328, 53833950651, 53607226320, 53379791719, 53151645152, 52922784844,
  52693209199, 52462916411, 52231904183, 52000170549, 51767713353, 51534530172, 51300618800, 51065976584, 50830601165, 50594489630,
  50357639251, 50120047099, 49881710109, 49642625115, 49402788791, 49162197638, 48920848041, 48678736230, 48435858275, 48192210095,
  47947787390, 47702585864, 47456600827, 47209827381, 46962260407, 46713894551, 46464724207, 46214743504, 45963946283, 45712326083,
  45459876112, 45206589312, 44952458126, 44697474581, 44441630248, 44184916199, 43927322954, 43668840424, 43409457840, 43149163705,
  42887945601, 42625790122, 42362682717, 42098607489, 41833546952, 41567481665, 41300389784, 41032246398, 40763021811, 40493321575,
  40223153614, 39952504547, 39681355391, 39409714087, 39137577755, 38865037089, 38591917790, 38318300143, 38044181137, 37769557718,
  37494426792, 37218785220, 36942629821, 36665957368, 36388758687, 36111036364, 35832787032, 35554007273, 35274693621, 34994842555,
  34714444314, 34433501469, 34152010340, 33869967201, 33587368244, 33304203147, 33020474469, 32736178246, 32451310422, 32165866889,
  31879843472, 31593235927, 31306039939, 31018244193, 30729851162, 30440856308, 30151255013, 29861042576, 29570214216, 29278852839,
  28987026823, 28694554829, 28401446470, 28107681467, 27813254320, 27518174816, 27222421867, 26925989679, 26628967369, 26331253745,
  26032842626, 25733727736, 25433902638, 25133360776, 24832095472, 24530117024, 24227401270, 23923941088, 23619729162, 23314776046,
  23009056061, 22702561416, 22395302820, 22087253335, 21778462154, 21468882418, 21158485871, 20847263508, 20535206052, 20222304006,
  19908568480, 19593968562, 19278493972, 18962134168, 18644878271, 18326737591, 18007678115, 17687687987, 17366755018, 17044900950,
  16722096632, 16398276682, 16073481649, 15747685059, 15420849798, 15093001726, 14764080682, 14434122090, 14103051554, 13770890276,
  13437609464, 13103188295, 12767610860, 12430852885, 12092888892, 11753699985, 11413262529, 11071552024, 10728544746, 10384208385,
  10038538903, 9691480970, 9343002757, 8993070706, 8641649083, 8288699693, 7934182756, 7578054718, 7220270153, 6860779722,
  6499541978, 6136485059, 5771547165, 5404661268, 5035753847, 4664744212, 4291543937, 3916054461, 3538170224, 3157760131,
  2774683218, 2388777381, 1999853036, 1607687661, 1212009596, 812487062, 408699594, 0]

private def eVec130 : List Nat :=
[0, 3869654, 7735921, 11598764, 15458146, 19314033, 23166388, 27015176, 30860359, 34701904,
  38539774, 42373933, 46204346, 50030978, 53853794, 57672757, 61487833, 65298986, 69106182, 72909385,
  76708561, 80503674, 84294691, 88081575, 91864292, 95642808, 99417089, 103187099, 106952805, 110714172,
  114471165, 118223752, 121971897, 125715566, 129454727, 133189344, 136919384, 140644814, 144365599, 148081706,
  151793102, 155499753, 159201626, 162898688, 166590905, 170278245, 173960674, 177638159, 181310668, 184978168,
  188640626, 192298009, 195950286, 199597422, 203239387, 206876148, 210507672, 214133927, 217754882, 221370504,
  224980762, 228585623, 232185056, 235779029, 239367511, 242950470, 246527875, 250099695, 253665897, 257226452,
  260781327, 264330493, 267873917, 271411570, 274943421, 278469438, 281989591, 285503851, 289012186, 292514566,
  296010961, 299501341, 302985675, 306463935, 309936089, 313402108, 316861963, 320315624, 323763061, 327204245,
  330639146, 334067736, 337489985, 340905864, 344315344, 347718396, 351114991, 354505102, 357888698, 361265752,
  364636234, 368000118, 371357374, 374707974, 378051890, 381389095, 384719560, 388043257, 391360159, 394670238,
  397973467, 401269819, 404559265, 407841778, 411117332, 414385900, 417647454, 420901968, 424149414, 427389767,
  430622999, 433849084, 437067996, 440279708, 443484194, 446681429, 449871385, 453054038, 456229360, 459397328,
  462557914, 465711094, 468856841, 471995132, 475125939, 478249239, 481365006, 484473216, 487573842, 490666862,
  493752249, 496829980, 499900030, 502962374, 506016989, 509063850, 512102933, 515134215, 518157670, 521173276,
  524181009, 527180846, 530172762, 533156735, 536132741, 539100757, 542060760, 545012727, 547956635, 550892462,
  553820184, 556739780, 559651227, 562554501, 565449583, 568336448, 571215075, 574085442, 576947527, 579801309,
  582646766, 585483875, 588312617, 591132969, 593944911, 596748421, 599543477, 602330061, 605108149, 607877722,
  610638760, 613391241, 616135145, 618870452, 621597142, 624315195, 627024591, 629725309, 632417330, 635100635,
  637775203, 640441016, 643098054, 645746298, 648385729, 651016327, 653638074, 656250951, 658854939, 661450019,
  664036174, 666613385, 669181632, 671740899, 674291168, 676832419, 679364636, 681887800, 684401894, 686906901,
  689402802, 691889581, 694367221, 696835704, 699295013, 701745132, 704186043, 706617730, 709040176, 711453366,
  713857281, 716251907, 718637228, 721013226, 723379886, 725737193, 728085131, 730423683, 732752835, 735072571,
  737382876, 739683735, 741975132, 744257053, 746529483, 748792407, 751045810, 753289678, 755523997, 757748752,
  759963930, 762169515, 764365494, 766551853, 768728579, 770895657, 773053075, 775200818, 777338874, 779467229,
  781585870, 783694784, 785793959, 787883380, 789963037, 792032916, 794093005, 796143292, 798183763, 800214408,
  802235214, 804246169, 806247262, 808238480, 810219813, 812191248, 814152775, 816104382, 818046058, 819977792,
  821899573, 823811390, 825713233, 827605091, 829486954, 831358811, 833220652, 835072467, 836914245, 838745978,
  840567654, 842379265, 844180801, 845972252, 847753609, 849524862, 851286003, 853037023, 854777912, 856508662,
  858229265, 859939710, 861639991, 863330098, 865010023, 866679759, 868339297, 869988629, 871627747, 873256644,
  874875312, 876483744, 878081932, 879669869, 881247547, 882814960, 884372101, 885918963, 887455539, 888981823,
  890497807, 892003487, 893498854, 894983904, 896458630, 897923026, 899377087, 900820806, 902254178, 903677198,
  905089859, 906492158, 907884087, 909265644, 910636822, 911997616, 913348023, 914688037, 916017653, 917336868,
  918645677, 919944075, 921232059, 922509625, 923776769, 925033487, 926279775, 927515630, 928741048, 929956026,
  931160561, 932354650, 933538290, 934711477, 935874209, 937026484, 938168298, 939299649, 940420536, 941530955,
  942630904, 943720382, 944799386, 945867914, 946925966, 947973539, 949010631, 950037242, 951053370, 952059014,
  953054173, 954038845, 955013030, 955976728, 956929936, 957872656, 958804886, 959726627, 960637877, 961538637,
  962428906, 963308685, 964177975, 965036774, 965885084, 966722905, 967550238, 968367084, 969173442, 969969315,
  970754703, 971529607, 972294029, 973047969, 973791430, 974524413, 975246919, 975958951, 976660509, 977351597,
  978032216, 978702368, 979362056, 980011282, 980650048, 981278358, 981896213, 982503616, 983100572, 983687081,
  984263148, 984828776, 985383969, 985928728, 986463059, 986986965, 987500448, 988003515, 988496167, 988978410,
  989450247, 989911682, 990362721, 990803367, 991233625, 991653499, 992062995, 992462118, 992850871, 993229261,
  993597292, 993954970, 994302300, 994639288, 994965939, 995282258, 995588252, 995883926, 996169287, 996444341,
  996709092, 996963549, 997207717, 997441603, 997665213, 997878554, 998081633, 998274456, 998457031, 998629365,
  998791464, 998943336, 999084988, 999216429, 999337664, 999448703, 999549552, 999640220, 999720714, 999791043,
  999851214, 999901236, 999941118, 999970866, 999990491, 1000000000, 999999402, 999988707, 999967922, 999937057,
  999896121, 999845123, 999784072, 999712978, 999631850, 999540697, 999439529, 999328356, 999207187, 999076033,
  998934903, 998783807, 998622756, 998451759, 998270828, 998079972, 997879201, 997668527, 997447960, 997217511,
  996977190, 996727008, 996466977, 996197108, 995917411, 995627898, 995328580, 995019469, 994700575, 994371912,
  994033490, 993685321, 993327417, 992959790, 992582451, 992195414, 991798691, 991392293, 990976233, 990550523,
  990115176, 989670206, 989215624, 988751443, 988277676, 987794337, 987301439, 986798994, 986287016, 985765518,
  985234515, 984694019, 984144044, 983584604, 983015713, 982437384, 981849632, 981252472, 980645916, 980029980,
  979404677, 978770023, 978126032, 977472718, 976810096, 976138181, 975456989, 974766533, 974066829, 973357893,
  972639739, 971912383, 971175840, 970430126, 969675257, 968911247, 968138113, 967355871, 966564537, 965764126,
  964954654, 964136139, 963308595, 962472040, 961626489, 960771960, 959908468, 959036031, 958154665, 957264387,
  956365214, 955457162, 954540249, 953614491, 952679907, 951736512, 950784325, 949823363, 948853642, 947875181,
  946887998, 945892109, 944887533, 943874286, 942852388, 941821856, 940782708, 939734961, 938678635, 937613746,
  936540314, 935458356, 934367891, 933268938, 932161514, 931045638, 929921329, 928788605, 927647485, 926497988,
  925340132, 924173936, 922999420, 921816601, 920625499, 919426134, 918218523, 917002686, 915778643, 914546413,
  913306014, 912057466, 910800789, 909536001, 908263123, 906982173, 905693172, 904396139, 903091093, 901778054,
  900457041, 899128076, 897791176, 896446362, 895093654, 893733072, 892364635, 890988364, 889604278, 888212398,
  886812743, 885405333, 883990190, 882567333, 881136783, 879698561, 878252687, 876799183, 875338070, 873869369,
  872393102, 870909290, 869417954, 867919117, 866412800, 864899026, 863377815, 861849192, 860313177, 858769793,
  857219063, 855661009, 854095653, 852523020, 850943130, 849356008, 847761676, 846160158, 844551476, 842935653,
  841312713, 839682679, 838045575, 836401423, 834750248, 833092073, 831426921, 829754817, 828075784, 826389845,
  824697025, 822997347, 821290835, 819577513, 817857406, 816130536, 814396928, 812656607, 810909596, 809155919,
  807395600, 805628664, 803855135, 802075037, 800288394, 798495230, 796695570, 794889437, 793076857, 791257854,
  789432451, 787600673, 785762544, 783918089, 782067332, 780210297, 778347009, 776477491, 774601768, 772719865,
  770831806, 768937614, 767037315, 765130932, 763218490, 761300013, 759375525, 757445051, 755508613, 753566238,
  751617949, 749663769, 747703724, 745737837, 743766132, 741788633, 739805365, 737816351, 735821615, 733821181,
  731815073, 729803316, 727785932, 725762945, 723734380, 721700261, 719660609, 717615451, 715564808, 713508705,
  711447165, 709380212, 707307869, 705230160, 703147108, 701058736, 698965068, 696866127, 694761936, 692652518,
  690537897, 688418095, 686293136, 684163043, 682027838, 679887544, 677742184, 675591782, 673436359, 671275939,
  669110544, 666940196, 664764919, 662584734, 660399664, 658209732, 656014959, 653815369, 651610983, 649401823,
  647187926, 644969328, 642746066, 640518176, 638285693, 636048652, 633807089, 631561038, 629310534, 627055611,
  624796303, 622532644, 620264668, 617992406, 615715894, 613435162, 611150244, 608861172, 606567977, 604270692,
  601969348, 599663976, 597354607, 595041273, 592724002, 590402826, 588077775, 585748879, 583416166, 581079667,
  578739411, 576395426, 574047741, 571696385, 569341386, 566982772, 564620570, 562254809, 559885515, 557512717,
  555136440, 552756711, 550373558, 547987006, 545597082, 543203811, 540807220, 538407333, 536004177, 533597776,
  531188155, 528775340, 526359354, 523940222, 521517968, 519092617, 516664191, 514232715, 511798213, 509360707,
  506920220, 504476776, 502030397, 499581107, 497128926, 494673877, 492215984, 489755266, 487291747, 484825447,
  482356389, 479884592, 477410080, 474932871, 472452987, 469970449, 467485277, 464997491, 462507111, 460014157,
  457518650, 455020609, 452520052, 450017000, 447511472, 445003487, 442493064, 439980221, 437464977, 434947350,
  432427360, 429905023, 427380359, 424853385, 422324118, 419792577, 417258779, 414722741, 412184480, 409644014,
  407101360, 404556534, 402009553, 399460434, 396909193, 394355846, 391800411, 389242901, 386683335, 384121727,
  381558093, 378992449, 376424810, 373855192, 371283609, 368710078, 366134612, 363557228, 360977938, 358396759,
  355813705, 353228790, 350642028, 348053434, 345463022, 342870806, 340276799, 337681016, 335083470, 332485924,
  329888378, 327290832, 324693286, 322095740, 319498194, 316900648, 314303102, 311705556, 309108010, 306510464,
  303912918, 301315372, 298717826, 296120280, 293522734, 290925188, 288327642, 285730096, 283132550, 280535004,
  277937458, 275339912, 272742366, 270144820, 267547274, 264949728, 262352182, 259754636, 257157090, 254559544,
  251961998, 249364452, 246766906, 244169360, 241571814, 238974268, 236376722, 233779176, 231181630, 228584084,
  225986538, 223388992, 220791446, 218193900, 215596354, 212998808, 210401262, 207803716, 205206170, 202608624,
  200011078, 197413532, 194815986, 192218440, 189620894, 187023348, 184425802, 181828256, 179230710, 176633164,
  174035618, 171438072, 168840526, 166242980, 163645434, 161047888, 158450342, 155852796, 153255250, 150657704,
  148060158, 145462612, 142865066, 140267520, 137669974, 135072428, 132474882, 129877336, 127279790, 124682244,
  122084698, 119487152, 116889606, 114292060, 111694514, 109096968, 106499422, 103901876, 101304330, 98706784,
  96109238, 93511692, 90914145, 88316598, 85719051, 83121504, 80523957, 77926410, 75328863, 72731316,
  70133769, 67536222, 64938675, 62341128, 59743581, 57146034, 54548487, 51950940, 49353393, 46755846,
  44158299, 41560752, 38963205, 36365658, 33768111, 31170564, 28573017, 25975470, 23377923, 20780376,
  18182829, 15585282, 12987735, 10390188, 7792641, 5195094, 2597547, 0]

private def u130 : List Nat :=
[0, 358885805, 717052104, 1074498898, 1431226187, 1787233971, 2142522250, 2497091024, 2850940293, 3204070057,
  3556480316, 3908171070, 4259142319, 4609394063, 4958926302, 5307739036, 5655832265, 6003205989, 6349860208, 6695794922,
  7041010131, 7385505835, 7729282034, 8072338728, 8414675917, 8756293601, 9097191780, 9437370456, 9776829626, 10115569291,
  10453589451, 10790890106, 11127471256, 11463332901, 11798475041, 12132897676, 12466600806, 12799584432, 13131848553, 13463393169,
  13794218280, 14124323886, 14453709987, 14782376583, 15110323674, 15437551260, 15764059341, 16089847917, 16414916988, 16739266554,
  17062896615, 17385807171, 17707998222, 18029469768, 18350221810, 18670254346, 18989567377, 19308160903, 19626034923, 19943189438,
  20259624448, 20575339953, 20890335953, 21204612448, 21518169437, 21831006921, 22143124900, 22454523374, 22765202342, 23075161805,
  23384401763, 23692922215, 24000723162, 24307804603, 24614166539, 24919808970, 25224731895, 25528935315, 25832419229, 26135183638,
  26437228541, 26738553939, 27039159832, 27339046219, 27638213100, 27936660476, 28234388346, 28531396711, 28827685570, 29123254924,
  29418104772, 29712235115, 30005645952, 30298337284, 30590309111, 30881561432, 31172094248, 31461907558, 31751001363, 32039375662,
  32327030456, 32613965745, 32900181528, 33185677806, 33470454579, 33754511847, 34037849610, 34320467867, 34602366619, 34883545866,
  35164005608, 35443745846, 35722766578, 36001067805, 36278649527, 36555511745, 36831654458, 37107077666, 37381781369, 37655765568,
  37929030262, 38201575451, 38473401136, 38744507316, 39014893992, 39284561164, 39553508831, 39821736994, 40089245653, 40356034807,
  40622104457, 40887454603, 41152085245, 41415996382, 41679188015, 41941660144, 42203412769, 42464445890, 42724759507, 42984353620,
  43243228229, 43501383334, 43758818935, 44015535033, 44271531625, 44526808713, 44781366297, 45035204377, 45288322953, 45540722025,
  45792401593, 46043361656, 46293602215, 46543123270, 46791924820, 47040006866, 47287369407, 47534012444, 47779935976, 48025140003,
  48269624525, 48513389542, 48756435055, 48998761062, 49240367564, 49481254561, 49721422053, 49960870039, 50199598520, 50437607495,
  50674896965, 50911466929, 51147317387, 51382448339, 51616859785, 51850551725, 52083524159, 52315777087, 52547310508, 52778124422,
  53008218830, 53237593731, 53466249125, 53694185012, 53921401392, 54147898265, 54373675631, 54598733490, 54823071842, 55046690686,
  55269590023, 55491769853, 55713230175, 55933970990, 56153992297, 56373294097, 56591876389, 56809739174, 57026882451, 57243306221,
  57459010483, 57673995238, 57888260485, 58101806225, 58314632458, 58526739184, 58738126402, 58948794113, 59158742318, 59367971016,
  59576480207, 59784269892, 59991340070, 60197690742, 60403321908, 60608233569, 60812425724, 61015898373, 61218651517, 61420685156,
  61621999290, 61822593920, 62022469045, 62221624666, 62420060784, 62617777398, 62814774509, 63011052117, 63206610222, 63401448825,
  63595567926, 63788967525, 63981647622, 64173608218, 64364849312, 64555370906, 64745172999, 64934255591, 65122618683, 65310262275,
  65497186367, 65683390959, 65868876052, 66053641645, 66237687739, 66421014334, 66603621429, 66785509025, 66966677122, 67147125720,
  67326854819, 67505864419, 67684154520, 67861725122, 68038576224, 68214707827, 68390119930, 68564812533, 68738785636, 68912039240,
  69084573343, 69256387945, 69427483046, 69597858646, 69767514744, 69936451340, 70104668434, 70272166025, 70438944113, 70605002697,
  70770341777, 70934961352, 71098861422, 71262041987, 71424503046, 71586244598, 71747266643, 71907569181, 72067152210, 72226015731,
  72384159742, 72541584244, 72698289235, 72854274715, 73009540684, 73164087141, 73317914085, 73471021516, 73623409433, 73775077836,
  73926026725, 74076256099, 74225765957, 74374556299, 74522627125, 74669978434, 74816610226, 74962522500, 75107715257, 75252188495,
  75395942215, 75538976417, 75681291100, 75822886264, 75963761910, 76103918037, 76243354645, 76382071734, 76520069305, 76657347357,
  76793905891, 76929744907, 77064864405, 77199264386, 77332944850, 77465905797, 77598147228, 77729669145, 77860471546, 77990554433,
  78119917807, 78248561669, 78376486019, 78503690859, 78630176189, 78755942010, 78880988324, 79005315131, 79128922433, 79251810231,
  79373978526, 79495427320, 79616156614, 79736166409, 79855456707, 79974027509, 80091878817, 80209010632, 80325422956, 80441115791,
  80556089137, 80670342997, 80783877372, 80896692263, 81008787672, 81120163601, 81230820051, 81340757023, 81449974519, 81558472540,
  81666251087, 81773310162, 81879649765, 81985269897, 82090170559, 82194351752, 82297813476, 82400555731, 82502578518, 82603881837,
  82704465688, 82804330070, 82903474983, 83001900426, 83099606399, 83196592901, 83292859930, 83388407486, 83483235566, 83577344170,
  83670733295, 83763402940, 83855353102, 83946583780, 84037094971, 84126886673, 84215958883, 84304311598, 84391944816, 84478858534,
  84565052749, 84650527458, 84735282657, 84819318344, 84902634516, 84985231169, 85067108300, 85148265905, 85228703982, 85308422527,
  85387421537, 85465701008, 85543260938, 85620101323, 85696222160, 85771623446, 85846305178, 85920267353, 85993509968, 86066033021,
  86137836509, 86208920430, 86279284781, 86348929561, 86417854767, 86486060397, 86553546450, 86620312925, 86686359820, 86751687135,
  86816294868, 86880183019, 86943351588, 87005800574, 87067529978, 87128539800, 87188830041, 87248400701, 87307251782, 87365383285,
  87422795212, 87479487565, 87535460346, 87590713558, 87645247204, 87699061286, 87752155809, 87804530775, 87856186189, 87907122055,
  87957338377, 88006835161, 88055612411, 88103670132, 88151008330, 88197627011, 88243526181, 88288705846, 88333166013, 88376906689,
  88419927880, 88462229593, 88503811836, 88544674616, 88584817941, 88624241818, 88662946255, 88700931261, 88738196843, 88774743009,
  88810569767, 88845677126, 88880065093, 88913733677, 88946682885, 88978912725, 89010423206, 89041214334, 89071286117, 89100638562,
  89129271676, 89157185466, 89184379938, 89210855097, 89236610950, 89261647501, 89285964754, 89309562713, 89332441381, 89354600761,
  89376040854, 89396761661, 89416763183, 89436045418, 89454608364, 89472452017, 89489576374, 89505981429, 89521667174, 89536633601,
  89550880699, 89564408457, 89577216861, 89589305896, 89600675545, 89611325791, 89621256615, 89630467998, 89638959919, 89646732358,
  89653785293, 89660118702, 89665732563, 89670626854, 89674801552, 89678256635, 89680992081, 89683007867, 89684303971, 89684880372,
  89684737049, 89683873981, 89682291148, 89679988530, 89676966110, 89673223869, 89668761790, 89663579858, 89657678057, 89651056373,
  89643714794, 89635653307, 89626871902, 89617370569, 89607149300, 89596208088, 89584546927, 89572165813, 89559064743, 89545243715,
  89530702729, 89515441785, 89499460887, 89482760038, 89465339244, 89447198512, 89428337851, 89408757271, 89388456784, 89367436403,
  89345696142, 89323236018, 89300056049, 89276156253, 89251536651, 89226197265, 89200138118, 89173359234, 89145860640, 89117642362,
  89088704429, 89059046870, 89028669716, 88997572999, 88965756751, 88933221005, 88899965796, 88865991159, 88831297131, 88795883748,
  88759751048, 88722899069, 88685327849, 88647037428, 88608027844, 88568299138, 88527851349, 88486684517, 88444798682, 88402193884,
  88358870163, 88314827558, 88270066108, 88224585851, 88178386825, 88131469067, 88083832613, 88035477499, 87986403759, 87936611425,
  87886100530, 87834871103, 87782923172, 87730256764, 87676871904, 87622768614, 87567946914, 87512406821, 87456148351, 87399171516,
  87341476325, 87283062785, 87223930897, 87164080661, 87103512072, 87042225121, 86980219794, 86917496074, 86854053938, 86789893359,
  86725014303, 86659416731, 86593100599, 86526065856, 86458312444, 86389840298, 86320649345, 86250739506, 86180110693, 86108762808,
  86036695746, 85963909389, 85890403613, 85816178280, 85741233241, 85665568334, 85589183385, 85512078205, 85434252591, 85355706322,
  85276439159, 85196450882, 85115741290, 85034310198, 84952157437, 84869282855, 84785686315, 84701367701, 84616326908, 84530563845,
  84444078436, 84356870619, 84268940345, 84180287579, 84090912299, 84000814495, 83909994168, 83818451333, 83726186014, 83633198248,
  83539488081, 83445055570, 83349900782, 83254023792, 83157424685, 83060103555, 82962060505, 82863295643, 82763809088, 82663600964,
  82562671403, 82461020543, 82358648529, 82255555512, 82151741647, 82047207095, 81941952022, 81835976598, 81729280997, 81621865398,
  81513729982, 81404874938, 81295300469, 81185006777, 81073994068, 80962262547, 80849812420, 80736643893, 80622757172, 80508152463,
  80392829975, 80276789916, 80160032491, 80042557905, 79924366358, 79805458047, 79685833168, 79565491912, 79444434467, 79322661015,
  79200171734, 79076966798, 78953046375, 78828410627, 78703059710, 78576993774, 78450212965, 78322717422, 78194507277, 78065582651,
  77935943659, 77805590404, 77674522982, 77542741477, 77410245964, 77277036506, 77143113154, 77008475948, 76873124916, 76737060072,
  76600281417, 76462788939, 76324582612, 76185662394, 76046028227, 75905680036, 75764617730, 75622841200, 75480350319, 75337144942,
  75193224902, 75048590013, 74903240068, 74757174838, 74610394072, 74462897494, 74314684803, 74165755675, 74016109757, 73865746669,
  73714666004, 73562867323, 73410350159, 73257114011, 73103158345, 72948482592, 72793086145, 72636968361, 72480128555, 72322566000,
  72164279924, 72005269511, 71845533895, 71685072159, 71523883332, 71361966386, 71199320231, 71035943714, 70871835612, 70706994630,
  70541419393, 70375108441, 70208060224, 70040273090, 69871745278, 69702474907, 69532459960, 69361698267, 69190187484, 69017925056,
  68844913107, 68671153804, 68496649195, 68321401166, 68145411651, 67968682545, 67791216427, 67613014515, 67434078636, 67254410579,
  67074012096, 66892884902, 66711030674, 66528451053, 66345147641, 66161121957, 65976375530, 65790909850, 65604726369, 65417826502,
  65230211626, 65041883031, 64852842020, 64663089854, 64472627757, 64281456915, 64089578425, 63896993395, 63703702894, 63509707953,
  63315009561, 63119608669, 62923506187, 62726702986, 62529199842, 62330997545, 62132096844, 61932498446, 61732203017, 61531211181,
  61329524194, 61127143830, 60924070454, 60720304501, 60515846248, 60310695926, 60104853841, 59898320134, 59691094900, 59483178920,
  59274572188, 59065274654, 58855286217, 58644606729, 58433235992, 58221173758, 58008419861, 57794973949, 57580835620, 57366004417,
  57150479969, 56934261709, 56717349015, 56499741352, 56281437983, 56062438554, 55842742354, 55622348459, 55401255883, 55179463577,
  54956970427, 54733775413, 54509877284, 54285274721, 54059966333, 53833950656, 53607226325, 53379791724, 53151645157, 52922784849,
  52693209204, 52462916416, 52231904188, 52000170554, 51767713358, 51534530177, 51300618805, 51065976589, 50830601170, 50594489635,
  50357639256, 50120047104, 49881710114, 49642625120, 49402788796, 49162197643, 48920848046, 48678736235, 48435858280, 48192210100,
  47947787395, 47702585869, 47456600832, 47209827385, 46962260411, 46713894555, 46464724211, 46214743508, 45963946287, 45712326087,
  45459876116, 45206589316, 44952458130, 44697474585, 44441630252, 44184916203, 43927322958, 43668840428, 43409457844, 43149163709,
  42887945605, 42625790126, 42362682721, 42098607493, 41833546956, 41567481669, 41300389788, 41032246402, 40763021815, 40493321579,
  40223153618, 39952504551, 39681355395, 39409714091, 39137577759, 38865037093, 38591917794, 38318300147, 38044181141, 37769557722,
  37494426796, 37218785224, 36942629824, 36665957371, 36388758690, 36111036367, 35832787035, 35554007276, 35274693624, 34994842558,
  34714444317, 34433501472, 34152010343, 33869967204, 33587368247, 33304203150, 33020474472, 32736178249, 32451310425, 32165866892,
  31879843475, 31593235930, 31306039942, 31018244196, 30729851165, 30440856311, 30151255016, 29861042579, 29570214219, 29278852842,
  28987026826, 28694554832, 28401446473, 28107681470, 27813254323, 27518174819, 27222421870, 26925989682, 26628967372, 26331253748,
  26032842629, 25733727738, 25433902640, 25133360778, 24832095474, 24530117026, 24227401272, 23923941090, 23619729164, 23314776048,
  23009056063, 22702561418, 22395302822, 22087253337, 21778462156, 21468882420, 21158485873, 20847263510, 20535206054, 20222304008,
  19908568482, 19593968564, 19278493974, 18962134170, 18644878273, 18326737593, 18007678117, 17687687989, 17366755020, 17044900952,
  16722096634, 16398276684, 16073481651, 15747685061, 15420849800, 15093001728, 14764080684, 14434122092, 14103051556, 13770890277,
  13437609465, 13103188296, 12767610861, 12430852886, 12092888893, 11753699986, 11413262530, 11071552025, 10728544747, 10384208386,
  10038538904, 9691480971, 9343002758, 8993070707, 8641649084, 8288699694, 7934182757, 7578054719, 7220270154, 6860779723,
  6499541979, 6136485060, 5771547166, 5404661269, 5035753848, 4664744213, 4291543938, 3916054462, 3538170225, 3157760132,
  2774683219, 2388777382, 1999853037, 1607687662, 1212009597, 812487063, 408699595, 0]

private def c169_out : List Nat :=
[0, 337336576, 674037217, 1010101641, 1345529567, 1680320713, 2014474800, 2347991549, 2680870680, 3013111916,
  3344714980, 3675679595, 4006005485, 4335692375, 4664739991, 4993148059, 5320916305, 5648044458, 5974532245, 6300379396,
  6625585640, 6950150708, 7274074331, 7597356240, 7919996168, 8241993848, 8563349014, 8884061400, 9204130742, 9523556775,
  9842339236, 10160477863, 10477972393, 10794822565, 11111028118, 11426588792, 11741504328, 12055774467, 12369398952, 12682377525,
  12994709929, 13306395909, 13617435210, 13927827577, 14237572756, 14546670494, 14855120538, 15162922637, 15470076540, 15776581996,
  16082438755, 16387646569, 16692205189, 16996114367, 17299373856, 17601983410, 17903942783, 18205251731, 18505910009, 18805917373,
  19105273580, 19403978388, 19702031555, 19999432841, 20296182005, 20592278808, 20887723010, 21182514373, 21476652660, 21770137634,
  22062969059, 22355146699, 22646670319, 22937539684, 23227754562, 23517314719, 23806219923, 24094469943, 24382064547, 24669003506,
  24955286589, 25240913568, 25525884215, 25810198302, 26093855602, 26376855889, 26659198937, 26940884521, 27221912417, 27502282401,
  27781994251, 28061047743, 28339442657, 28617178771, 28894255865, 29170673719, 29446432114, 29721530832, 29995969655, 30269748366,
  30542866749, 30815324587, 31087121666, 31358257771, 31628732688, 31898546203, 32167698105, 32436188181, 32704016220, 32971182011,
  33237685344, 33503526010, 33768703800, 34033218506, 34297069920, 34560257835, 34822782045, 35084642345, 35345838529, 35606370393,
  35866237733, 36125440346, 36383978030, 36641850582, 36899057802, 37155599488, 37411475440, 37666685459, 37921229346, 38175106903,
  38428317932, 38680862235, 38932739617, 39183949881, 39434492832, 39684368276, 39933576018, 40182115865, 40429987624, 40677191102,
  40923726108, 41169592451, 41414789940, 41659318385, 41903177596, 42146367385, 42388887564, 42630737945, 42871918341, 43112428566,
  43352268433, 43591437757, 43829936354, 44067764039, 44304920629, 44541405941, 44777219792, 45012362000, 45246832384, 45480630764,
  45713756959, 45946210790, 46177992078, 46409100644, 46639536310, 46869298899, 47098388235, 47326804141, 47554546442, 47781614962,
  48008009528, 48233729965, 48458776100, 48683147760, 48906844773, 49129866968, 49352214173, 49573886218, 49794882934, 50015204150,
  50234849698, 50453819410, 50672113119, 50889730657, 51106671857, 51322936554, 51538524582, 51753435777, 51967669974, 52181227010,
  52394106721, 52606308945, 52817833520, 53028680285, 53238849078, 53448339740, 53657152110, 53865286029, 54072741339, 54279517882,
  54485615500, 54691034036, 54895773334, 55099833238, 55303213592, 55505914242, 55707935034, 55909275814, 56109936429, 56309916726,
  56509216553, 56707835759, 56905774193, 57103031704, 57299608143, 57495503360, 57690717206, 57885249533, 58079100193, 58272269040,
  58464755926, 58656560705, 58847683231, 59038123360, 59227880946, 59416955846, 59605347915, 59793057011, 59980082991, 60166425712,
  60352085033, 60537060812, 60721352909, 60904961183, 61087885495, 61270125704, 61451681672, 61632553260, 61812740330, 61992242744,
  62171060365, 62349193056, 62526640681, 62703403103, 62879480186, 63054871795, 63229577795, 63403598052, 63576932431, 63749580799,
  63921543022, 64092818967, 64263408502, 64433311494, 64602527811, 64771057322, 64938899896, 65106055403, 65272523712, 65438304693,
  65603398216, 65767804153, 65931522375, 66094552754, 66256895161, 66418549470, 66579515553, 66739793284, 66899382536, 67058283184,
  67216495102, 67374018165, 67530852249, 67686997230, 67842452984, 67997219388, 68151296320, 68304683657, 68457381277, 68609389059,
  68760706882, 68911334625, 69061272169, 69210519394, 69359076181, 69506942412, 69654117968, 69800602732, 69946396587, 70091499416,
  70235911104, 70379631535, 70522660593, 70664998165, 70806644136, 70947598393, 71087860822, 71227431312, 71366309750, 71504496025,
  71641990026, 71778791643, 71914900766, 72050317286, 72185041094, 72319072081, 72452410140, 72585055164, 72717007046, 72848265681,
  72978830962, 73108702785, 73237881045, 73366365638, 73494156460, 73621253409, 73747656382, 73873365277, 73998379993, 74122700429,
  74246326485, 74369258061, 74491495057, 74613037374, 74733884914, 74854037579, 74973495272, 75092257895, 75210325352, 75327697547,
  75444374384, 75560355768, 75675641604, 75790231798, 75904126255, 76017324882, 76129827585, 76241634272, 76352744849, 76463159225,
  76572877307, 76681899004, 76790224224, 76897852876, 77004784869, 77111020112, 77216558514, 77321399985, 77425544435, 77528991774,
  77631741911, 77733794757, 77835150222, 77935808215, 78035768647, 78135031427, 78233596465, 78331463671, 78428632955, 78525104225,
  78620877391, 78715952361, 78810329044, 78904007347, 78996987178, 79089268444, 79180851051, 79271734906, 79361919915, 79451405983,
  79540193017, 79628280922, 79715669603, 79802358966, 79888348917, 79973639362, 80058230207, 80142121358, 80225312722, 80307804206,
  80389595717, 80470687162, 80551078449, 80630769487, 80709760185, 80788050452, 80865640199, 80942529336, 81018717774, 81094205426,
  81168992204, 81243078021, 81316462792, 81389146431, 81461128854, 81532409977, 81602989718, 81672867995, 81742044727, 81810519833,
  81878293235, 81945364854, 82011734612, 82077402433, 82142368241, 82206631962, 82270193522, 82333052848, 82395209869, 82456664514,
  82517416713, 82577466398, 82636813501, 82695457956, 82753399697, 82810638659, 82867174778, 82923007992, 82978138239, 83032565458,
  83086289590, 83139310575, 83191628356, 83243242875, 83294154077, 83344361905, 83393866306, 83442667225, 83490764609, 83538158406,
  83584848565, 83630835035, 83676117766, 83720696708, 83764571813, 83807743032, 83850210317, 83891973622, 83933032900, 83973388104,
  84013039189, 84051986109, 84090228818, 84127767272, 84164601426, 84200731236, 84236156657, 84270877645, 84304894155, 84338206143,
  84370813564, 84402716373, 84433914525, 84464407975, 84494196678, 84523280587, 84551659656, 84579333837, 84606303082, 84632567343,
  84658126570, 84682980713, 84707129720, 84730573538, 84753312114, 84775345393, 84796673318, 84817295831, 84837212872, 84856424380,
  84874930291, 84892730540, 84909825060, 84926213781, 84941896630, 84956873533, 84971144412, 84984709186, 84997567772, 85009720083,
  85021166028, 85031905513, 85041938440, 85051264706, 85059884205, 85067796824, 85075002447, 85081500952, 85087292211, 85092376090,
  85096752448, 85100421137, 85103382001, 85105634876, 85107179611, 85108016070, 85108144132, 85107563690, 85106274647, 85104276920,
  85101570436, 85098155135, 85094030967, 85089197893, 85083655886, 85077404929, 85070445016, 85062776151, 85054398347, 85045311629,
  85035516030, 85025011593, 85013798371, 85001876425, 84989245825, 84975906651, 84961858990, 84947102939, 84931638603, 84915466096,
  84898585539, 84880997061, 84862700798, 84843696894, 84823985500, 84803566774, 84782440880, 84760607989, 84738068278, 84714821931,
  84690869138, 84666210094, 84640845001, 84614774066, 84587997502, 84560515528, 84532328366, 84503436244, 84473839394, 84443538057,
  84412532475, 84380822893, 84348409562, 84315292736, 84281472673, 84246949635, 84211723887, 84175795698, 84139165340, 84101833087,
  84063799217, 84025064011, 83985627751, 83945490722, 83904653211, 83863115508, 83820877904, 83777940692, 83734304166, 83689968622,
  83644934356, 83599201667, 83552770853, 83505642214, 83457816050, 83409292662, 83360072350, 83310155415, 83259542158, 83208232879,
  83156227878, 83103527454, 83050131906, 82996041535, 82941256645, 82885777540, 82829604522, 82772737890, 82715177941, 82656924969,
  82597979267, 82538341124, 82478010829, 82416988668, 82355274923, 82292869873, 82229773792, 82165986950, 82101509614, 82036342045,
  81970484501, 81903937234, 81836700491, 81768774514, 81700159541, 81630855802, 81560863522, 81490182922, 81418814215, 81346757611,
  81274013311, 81200581510, 81126462395, 81051656146, 80976162934, 80899982923, 80823116268, 80745563116, 80667323603, 80588397859,
  80508786003, 80428488143, 80347504379, 80265834800, 80183479484, 80100438498, 80016711898, 79932299727, 79847202016, 79761418784,
  79674950036, 79587795765, 79499955949, 79411430552, 79322219522, 79232322794, 79141740285, 79050471897, 78958517514, 78865877003,
  78772550213, 78678536974, 78583837097, 78488450372, 78392376568, 78295615434, 78198166695, 78100030053, 78001205185, 77901691743,
  77801489351, 77700597606, 77599016076, 77496744297, 77393781775, 77290127982, 77185782354, 77080744290, 76975013148, 76868588247,
  76761468858, 76653654208, 76545143471, 76435935768, 76326030160, 76215425645, 76104121151, 75992115530, 75879407548, 75765995876,
  75651879074, 75537055570, 75421527240, 75305296304, 75188365129, 75070735511, 74952409223, 74833387993, 74713673552, 74593267610,
  74472171856, 74350387957, 74227917534, 74104762213, 73980923597, 73856403270, 73731202793, 73605323680, 73478767396, 73351535440,
  73223629344, 73095050508, 72965800285, 72835880116, 72705291394, 72574035518, 72442114008, 72309528163, 72176279231, 72042368468,
  71907797167, 71772566541, 71636677780, 71500132055, 71362930513, 71225074281, 71086564493, 70947402263, 70807588651, 70667124695,
  70526011443, 70384249920, 70241841193, 70098786242, 69955085931, 69810741163, 69665752821, 69520122319, 69373850030, 69226936801,
  69079383456, 68931190796, 68782359598, 68632890617, 68482784584, 68332042207, 68180664136, 68028651031, 67876003529, 67722722243,
  67568807762, 67414260650, 67259081411, 67103270560, 66946828587, 66789755959, 66632053116, 66473720434, 66314758303, 66155167087,
  65994947123, 65834098723, 65672622171, 65510517726, 65347785618, 65184426009, 65020439076, 64855824966, 64690583800, 64524715669,
  64358220636, 64191099253, 64023352474, 63854980175, 63685982288, 63516358626, 63346108972, 63175233166, 63003730925, 62831601934,
  62658846407, 62485463956, 62311454161, 62136816567, 61961550682, 61785655980, 61609131897, 61431977934, 61254193452, 61075777773,
  60896730181, 60717050025, 60536736506, 60355788785, 60174206090, 59991987495, 59809132370, 59625639811, 59441508752, 59256738081,
  59071326638, 58885273211, 58698576664, 58511235682, 58323248899, 58134614893, 57945332187, 57755399379, 57564814875, 57373577019,
  57181684093, 56989134517, 56795926549, 56602058070, 56407527213, 56212331965, 56016470106, 55819939581, 55622737992, 55424863164,
  55226312495, 55027083523, 54827173631, 54626580093, 54425300106, 54223330739, 54020668927, 53817311512, 53613255215, 53408496629,
  53203032228, 52996858316, 52789971194, 52582366856, 52374041133, 52164989680, 51955207967, 51744691264, 51533434634, 51321432909,
  51108680683, 50895172290, 50680901851, 50465863096, 50250049425, 50033453880, 49816069108, 49597887319, 49378900247, 49159099087,
  48938474461, 48717016268, 48494713628, 48271554762, 48047526834, 47822615757, 47596805908, 47370079772, 47142417408, 46913794781,
  46684782613, 46455440743, 46225796417, 45995755214, 45765315330, 45534470678, 45303223682, 45071572483, 44839515200, 44607049934,
  44374170377, 44140878980, 43907173782, 43673052802, 43438514038, 43203550944, 42968156891, 42732338921, 42496104161, 42259432000,
  42022315579, 41784771445, 41546792707, 41308381904, 41069560725, 40830293395, 40590572770, 40350401342, 40109786538, 39868716153,
  39627187757, 39385198882, 39142747050, 38899829741, 38656449510, 38412603807, 38168284879, 37923490070, 37678221968, 37432477884,
  37186265739, 36939572150, 36692378131, 36444691620, 36196509734, 35947923166, 35698757612, 35449093355, 35198927380, 34948256632,
  34697078012, 34445388379, 34193184548, 33940463290, 33687215426, 33433443541, 33179144263, 32924314171, 32668949794, 32413047610,
  32156597852, 31899603090, 31642059638, 31383963767, 31125311664, 30866093004, 30606310342, 30345959709, 30085037045, 29823538238,
  29561459109, 29298795409, 29035542818, 28771690017, 28507239474, 28242186646, 27976526909, 27710255558, 27443367806, 27175946554,
  26908060175, 26639527325, 26370357610, 26100530745, 25830041224, 25558898829, 25287082464, 25014586330, 24741499537, 24467720886,
  24193244189, 23918063163, 23642171363, 23365562226, 23088229067, 22810182175, 22531397380, 22251867551, 21971585364, 21690561365,
  21408769865, 21126203064, 20842871661, 20558748707, 20273883386, 19988228828, 19701756766, 19414458183, 19126323790, 18837344079,
  18547530147, 18256851070, 17965296553, 17672856041, 17379518640, 17085295645, 16790153028, 16494078916, 16197061103, 15899121314,
  15600230380, 15300322900, 14999439402, 14697553393, 14394627736, 14090688268, 13785674805, 13479622746, 13172457669, 12864200748,
  12554823162, 12244304058, 11932627493, 11619769160, 11305703546, 10990411715, 10673869992, 10356053835, 10036939472, 9716494543,
  9394714959, 9071545333, 8746953774, 8420906658, 8093368179, 7764300064, 7433662449, 7101411686, 6767502247, 6431884681,
  6094517415, 5755328445, 5414255815, 5071232317, 4726184225, 4379030613, 4029682780, 3678041839, 3324001840, 2967431210,
  2608188387, 2246110501, 1881006944, 1512653763, 1140777148, 765041739, 385019908, 0]

private def c170_m0 : List Nat :=
[0, 303847532, 607091687, 909732413, 1211769658, 1513203371, 1814033499, 2114259991, 2413882796, 2712901862,
  3011317138, 3309128573, 3606336117, 3902939718, 4198939325, 4494334888, 4789126357, 5083313681, 5376896810, 5669875694,
  5962250283, 6254020527, 6545186376, 6835747781, 7125704692, 7415057060, 7703804836, 7991947971, 8279486415, 8566420120,
  8852749037, 9138473118, 9423592314, 9708106577, 9992015858, 10275320109, 10558019283, 10840113331, 11121602206, 11402485861,
  11682764248, 11962437319, 12241505028, 12519967327, 12797824169, 13075075508, 13351721297, 13627761490, 13903196040, 14178024901,
  14452248027, 14725865372, 14998876890, 15271282535, 15543082262, 15814276026, 16084863781, 16354845483, 16624221086, 16892990545,
  17161153816, 17428710854, 17695661615, 17962006055, 18227744130, 18492875795, 18757401007, 19021319723, 19284631899, 19547337491,
  19809436457, 20070928753, 20331814337, 20592093166, 20851765198, 21110830390, 21369288700, 21627140086, 21884384506, 22141021918,
  22397052281, 22652475554, 22907291695, 23161500664, 23415102419, 23668096920, 23920484127, 24172263999, 24423436496, 24674001578,
  24923959205, 25173309337, 25422051935, 25670186960, 25917714373, 26164634135, 26410946207, 26656650550, 26901747127, 27146235899,
  27390116828, 27633389876, 27876055006, 28118112180, 28359561361, 28600402512, 28840635596, 29080260576, 29319277416, 29557686079,
  29795486530, 30032678732, 30269262650, 30505238248, 30740605490, 30975364342, 31209514768, 31443056734, 31675990205, 31908315147,
  32140031525, 32371139306, 32601638455, 32831528939, 33060810724, 33289483777, 33517548065, 33745003555, 33971850214, 34198088009,
  34423716908, 34648736879, 34873147890, 35096949909, 35320142904, 35542726843, 35764701695, 35986067429, 36206824014, 36426971419,
  36646509614, 36865438567, 37083758249, 37301468629, 37518569676, 37735061361, 37950943654, 38166216526, 38380879947, 38594933887,
  38808378317, 39021213208, 39233438531, 39445054257, 39656060357, 39866456802, 40076243564, 40285420614, 40493987923, 40701945464,
  40909293208, 41116031126, 41322159191, 41527677375, 41732585649, 41936883986, 42140572358, 42343650738, 42546119097, 42747977409,
  42949225646, 43149863780, 43349891784, 43549309631, 43748117294, 43946314746, 44143901960, 44340878910, 44537245568, 44733001908,
  44928147904, 45122683529, 45316608757, 45509923561, 45702627916, 45894721795, 46086205173, 46277078024, 46467340322, 46656992042,
  46846033159, 47034463647, 47222283481, 47409492637, 47596091089, 47782078813, 47967455784, 48152221978, 48336377371, 48519921939,
  48702855659, 48885178506, 49066890457, 49247991489, 49428481578, 49608360702, 49787628838, 49966285963, 50144332055, 50321767092,
  50498591053, 50674803915, 50850405657, 51025396258, 51199775696, 51373543951, 51546701002, 51719246829, 51891181412, 52062504731,
  52233216766, 52403317499, 52572806910, 52741684980, 52909951690, 53077607023, 53244650960, 53411083483, 53576904575, 53742114219,
  53906712398, 54070699095, 54234074294, 54396837979, 54558990134, 54720530743, 54881459792, 55041777265, 55201483148, 55360577426,
  55519060086, 55676931114, 55834190496, 55990838219, 56146874271, 56302298639, 56457111311, 56611312275, 56764901519, 56917879033,
  57070244805, 57221998825, 57373141082, 57523671566, 57673590268, 57822897178, 57971592288, 58119675588, 58267147070, 58414006726,
  58560254548, 58705890528, 58850914659, 58995326934, 59139127346, 59282315889, 59424892556, 59566857342, 59708210241, 59848951248,
  59989080358, 60128597566, 60267502867, 60405796257, 60543477731, 60680547286, 60817004918, 60952850624, 61088084400, 61222706243,
  61356716151, 61490114121, 61622900150, 61755074236, 61886636377, 62017586570, 62147924814, 62277651107, 62406765447, 62535267833,
  62663158263, 62790436735, 62917103249, 63043157803, 63168600395, 63293431024, 63417649689, 63541256389, 63664251122, 63786633887,
  63908404682, 64029563505, 64150110355, 64270045230, 64389368128, 64508079047, 64626177984, 64743664937, 64860539903, 64976802878,
  65092453859, 65207492842, 65321919823, 65435734797, 65548937760, 65661528705, 65773507627, 65884874519, 65995629374, 66105772184,
  66215302940, 66324221633, 66432528254, 66540222791, 66647305234, 66753775571, 66859633789, 66964879877, 67069513822, 67173535610,
  67276945229, 67379742665, 67481927904, 67583500933, 67684461738, 67784810305, 67884546621, 67983670672, 68082182445, 68180081927,
  68277369104, 68374043964, 68470106494, 68565556681, 68660394514, 68754619981, 68848233070, 68941233771, 69033622074, 69125397968,
  69216561445, 69307112495, 69397051110, 69486377282, 69575091005, 69663192271, 69750681075, 69837557412, 69923821277, 70009472666,
  70094511576, 70178938005, 70262751951, 70345953413, 70428542391, 70510518886, 70591882899, 70672634432, 70752773488, 70832300072,
  70911214188, 70989515841, 71067205038, 71144281786, 71220746094, 71296597970, 71371837424, 71446464467, 71520479110, 71593881366,
  71666671248, 71738848770, 71810413948, 71881366797, 71951707334, 72021435576, 72090551542, 72159055251, 72226946723, 72294225980,
  72360893042, 72426947933, 72492390676, 72557221295, 72621439815, 72685046262, 72748040662, 72810423043, 72872193432, 72933351859,
  72993898352, 73053832942, 73113155659, 73171866535, 73229965602, 73287452893, 73344328441, 73400592280, 73456244445, 73511284971,
  73565713894, 73619531250, 73672737075, 73725331407, 73777314284, 73828685743, 73879445823, 73929594562, 73979132000, 74028058176,
  74076373129, 74124076899, 74171169526, 74217651050, 74263521511, 74308780949, 74353429405, 74397466918, 74440893529, 74483709277,
  74525914202, 74567508344, 74608491742, 74648864435, 74688626462, 74727777861, 74766318670, 74804248926, 74841568666, 74878277927,
  74914376743, 74949865149, 74984743180, 75019010868, 75052668246, 75085715344, 75118152193, 75149978822, 75181195259, 75211801531,
  75241797662, 75271183677, 75299959598, 75328125446, 75355681240, 75382626997, 75408962733, 75434688462, 75459804195, 75484309942,
  75508205710, 75531491505, 75554167329, 75576233182, 75597689062, 75618534964, 75638770879, 75658396797, 75677412703, 75695818580,
  75713614407, 75730800159, 75747375809, 75763341324, 75778696668, 75793441800, 75807576676, 75821101246, 75834015456, 75846319247,
  75858012553, 75869095304, 75879567424, 75889428831, 75898679435, 75907319140, 75915347843, 75922765434, 75929571792, 75935766790,
  75941350290, 75946322163, 75950682290, 75954430563, 75957566886, 75960091172, 75962003341, 75963303323, 75963991054, 75964066480,
  75963529553, 75962380234, 75960618490, 75958244297, 75955257636, 75951658497, 75947446877, 75942622777, 75937186207, 75931137182,
  75924475724, 75917201861, 75909315626, 75900817058, 75891706202, 75881983108, 75871647834, 75860700442, 75849140998, 75836969574,
  75824186247, 75810791098, 75796784213, 75782165681, 75766935596, 75751094056, 75734641162, 75717577021, 75699901741, 75681615435,
  75662718219, 75643210213, 75623091539, 75602362323, 75581022694, 75559072782, 75536512721, 75513342649, 75489562704, 75465173027,
  75440173761, 75414565050, 75388347040, 75361519880, 75334083719, 75306038708, 75277384999, 75248122745, 75218252101, 75187773221,
  75156686261, 75124991378, 75092688729, 75059778470, 75026260759, 74992135753, 74957403609, 74922064484, 74886118534, 74849565916,
  74812406784, 74774641293, 74736269597, 74697291848, 74657708198, 74617518796, 74576723791, 74535323329, 74493317555, 74450706612,
  74407490641, 74363669784, 74319244186, 74274213989, 74228579331, 74182340348, 74135497172, 74088049932, 74039998752, 73991343753,
  73942085055, 73892222773, 73841757018, 73790687896, 73739015507, 73686739947, 73633861307, 73580379672, 73526295123, 73471607733,
  73416317570, 73360424697, 73303929169, 73246831036, 73189130341, 73130827121, 73071921406, 73012413220, 72952302579, 72891589492,
  72830273959, 72768355971, 72705835513, 72642712559, 72578987075, 72514659018, 72449728334, 72384194961, 72318058826, 72251319846,
  72183977927, 72116032965, 72047484846, 71978333441, 71908578611, 71838220205, 71767258059, 71695691995, 71623521823, 71550747338,
  71477368322, 71403384541, 71328795746, 71253601674, 71177802044, 71101396559, 71024384906, 70946766752, 70868541747, 70789709522,
  70710269688, 70630221836, 70549565536, 70468300337, 70386425764, 70303941319, 70220846479, 70137140695, 70052823392, 69967893967,
  69882351788, 69796196192, 69709426485, 69622041938, 69534041789, 69445425237, 69356191441, 69266339521, 69175868550, 69084777556,
  68993065515, 68900731351, 68807773928, 68714192048, 68619984443, 68525149770, 68429686600, 68333593411, 68236868571, 68139510316,
  68041520091, 67942899322, 67843649779, 67743773382, 67643271483, 67542145416, 67440396472, 67338025948, 67235035123, 67131425257,
  67027197592, 66922353324, 66816893659, 66710819782, 66604132860, 66496834042, 66388924431, 66280405085, 66171277097, 66061541595,
  65951199581, 65840252008, 65728699923, 65616544325, 65503786223, 65390426747, 65276466810, 65161907278, 65046749026, 64930992968,
  64814639940, 64697690760, 64580146226, 64462007116, 64343274190, 64223948218, 64104029951, 63983520089, 63862419312, 63740728313,
  63618447763, 63495578377, 63372120787, 63248075509, 63123443103, 62998224109, 62872419597, 62746029605, 62619054644, 62491495204,
  62363351753, 62234624739, 62105314589, 61975421708, 61844946481, 61713889236, 61582250313, 61450030032, 61317228690, 61183846563,
  61049883903, 60915340904, 60780217774, 60644514698, 60508231838, 60371369333, 60233927259, 60095905708, 59957304747, 59818124421,
  59678364748, 59538025722, 59397107312, 59255609463, 59113532052, 58970874973, 58827638092, 58683821251, 58539424262, 58394446913,
  58248889479, 58102752637, 57956035992, 57808739208, 57660861832, 57512403382, 57363363435, 57213741447, 57063536844, 56912749578,
  56761379006, 56609424454, 56456885214, 56303760544, 56150049668, 55995751776, 55840866122, 55685391823, 55529327959, 55372673573,
  55215427774, 55057589527, 54899157756, 54740131455, 54580509465, 54420290923, 54259474695, 54098059489, 53936043966, 53773426741,
  53610206380, 53446381525, 53281950642, 53116912146, 52951264400, 52785005712, 52618134466, 52450648856, 52282547017, 52113827022,
  51944487084, 51774525255, 51603939213, 51432726889, 51260886070, 51088414337, 50915309438, 50741568779, 50567189992, 50392170282,
  50216506997, 50040197331, 49863238371, 49685627128, 49507360488, 49328435204, 49148847937, 48968595229, 48787673498, 48606079042,
  48423807992, 48240856477, 48057220323, 47872895194, 47687876579, 47502159786, 47315739923, 47128611894, 46940770375, 46752209807,
  46562924371, 46372908039, 46182154394, 45990656693, 45798407837, 45605400336, 45411626267, 45217077231, 45021744299, 44825617969,
  44628688023, 44430943469, 44232372421, 44032961944, 43832697860, 43631564464, 43429544171, 43226616983, 43022758835, 42818512886,
  42613877396, 42408912204, 42203644556, 41997980031, 41791916825, 41585448851, 41378578533, 41171304012, 40963623407, 40755534819,
  40547031940, 40338117221, 40128788701, 39919044399, 39708882312, 39498295896, 39287278521, 39075837229, 38863979147, 38651683664,
  38438943921, 38225776465, 38012174405, 37798140280, 37583695779, 37368805127, 37153461180, 36937666430, 36721428304, 36504734597,
  36287582879, 36069970682, 35851895528, 35633354897, 35414351344, 35194882319, 34974940069, 34754521938, 34533630514, 34312263108,
  34090427641, 33868110730, 33645293389, 33421983556, 33198178348, 32973968457, 32749179581, 32523892002, 32298102705, 32071808635,
  31845006693, 31617693738, 31389866585, 31161522005, 30932650819, 30703255612, 30473333012, 30242879598, 30011891899, 29780366393,
  29548293313, 29315675229, 29082508455, 28848789261, 28614513836, 28379671854, 28144265869, 27908291914, 27671745928, 27434623799,
  27196921348, 26958634326, 26719758413, 26480282290, 26240208425, 25999532275, 25758249216, 25516354543, 25273843469, 25030798895,
  24787289194, 24543133021, 24298339984, 24052889797, 23806776954, 23560011236, 23312571549, 23064452093, 22815741978, 22566340005,
  22316239986, 22065435638, 21813920516, 21561688057, 21308731576, 21055061362, 20800653245, 20545500094, 20289594585, 20032947264,
  19775532442, 19517342319, 19258387594, 18998641318, 18738152675, 18476874795, 18214779411, 17951857506, 17688099791, 17423496758,
  17158059504, 16891757105, 16624579266, 16356515432, 16087554709, 15817708392, 15546942453, 15275245019, 15002603884, 14729040773,
  14454526517, 14178995715, 13902488895, 13624979564, 13346430585, 13066867795, 12786231010, 12504555629, 12221767230, 11937886987,
  11652886079, 11366743652, 11079443765, 10790962110, 10501273174, 10210358021, 9918192976, 9624753497, 9330015812, 9033947561,
  8736544655, 8437751707, 8137536826, 7835866387, 7532704586, 7228013149, 6921752212, 6613878127, 6304345366, 5993104478,
  5680113890, 5365301598, 5048605646, 4729958826, 4409287412, 4086510478, 3761539323, 3434275060, 3104611738, 2772417786,
  2437551641, 2099850433, 1759123554, 1415147051, 1067647114, 716288383, 360643230, 0]

private def c170_out : List Nat :=
[0, 302375470, 604149250, 905321302, 1205891586, 1505860064, 1805226697, 2103991447, 2402154275, 2699715142,
  2996674011, 3293030843, 3588785600, 3883938243, 4178488735, 4472437038, 4765783114, 5058526926, 5350668435, 5642207605,
  5933144397, 6223478775, 6513210701, 6802340138, 7090867049, 7378791397, 7666113145, 7952832256, 8238948694, 8524462421,
  8809373402, 9093681600, 9377386978, 9660489500, 9942989130, 10224885833, 10506179572, 10786870311, 11066958014, 11346442646,
  11625324171, 11903602553, 12181277758, 12458349749, 12734818492, 13010683952, 13285946093, 13560604881, 13834660281, 14108112258,
  14380960777, 14653205804, 14924847305, 15195885245, 15466319590, 15736150306, 16005377359, 16274000715, 16542020341, 16809436203,
  17076248267, 17342456499, 17608060867, 17873061337, 18137457876, 18401250452, 18664439031, 18927023580, 19189004067, 19450380460,
  19711152726, 19971320833, 20230884748, 20489844440, 20748199876, 21005951025, 21263097855, 21519640335, 21775578433, 22030912118,
  22285641359, 22539766125, 22793286385, 23046202108, 23298513264, 23550219822, 23801321752, 24051819023, 24301711605, 24550999469,
  24799682585, 25047760922, 25295234452, 25542103145, 25788366972, 26034025903, 26279079910, 26523528964, 26767373036, 27010612097,
  27253246120, 27495275076, 27736698936, 27977517673, 28217731259, 28457339667, 28696342868, 28934740836, 29172533543, 29409720962,
  29646303067, 29882279830, 30117651225, 30352417225, 30586577804, 30820132936, 31053082595, 31285426754, 31517165388, 31748298472,
  31978825980, 32208747887, 32438064167, 32666774796, 32894879748, 33122378999, 33349272524, 33575560299, 33801242300, 34026318502,
  34250788882, 34474653415, 34697912078, 34920564847, 35142611698, 35364052609, 35584887556, 35805116515, 36024739464, 36243756380,
  36462167240, 36679972022, 36897170703, 37113763261, 37329749673, 37545129917, 37759903971, 37974071813, 38187633421, 38400588774,
  38612937849, 38824680625, 39035817081, 39246347194, 39456270944, 39665588309, 39874299267, 40082403798, 40289901880, 40496793492,
  40703078612, 40908757220, 41113829295, 41318294816, 41522153761, 41725406110, 41928051842, 42130090936, 42331523372, 42532349129,
  42732568185, 42932180521, 43131186116, 43329584949, 43527376999, 43724562247, 43921140671, 44117112252, 44312476969, 44507234802,
  44701385730, 44894929734, 45087866793, 45280196888, 45471919998, 45663036104, 45853545186, 46043447224, 46232742199, 46421430091,
  46609510880, 46796984547, 46983851073, 47170110439, 47355762626, 47540807615, 47725245387, 47909075923, 48092299205, 48274915214,
  48456923932, 48638325340, 48819119421, 48999306156, 49178885528, 49357857519, 49536222111, 49713979288, 49891129032, 50067671326,
  50243606153, 50418933496, 50593653339, 50767765666, 50941270460, 51114167705, 51286457386, 51458139487, 51629213993, 51799680888,
  51969540158, 52138791788, 52307435763, 52475472069, 52642900691, 52809721616, 52975934830, 53141540320, 53306538073, 53470928075,
  53634710314, 53797884777, 53960451452, 54122410327, 54283761390, 54444504630, 54604640035, 54764167595, 54923087298, 55081399134,
  55239103093, 55396199165, 55552687340, 55708567609, 55863839963, 56018504392, 56172560888, 56326009442, 56478850047, 56631082694,
  56782707376, 56933724086, 57084132816, 57233933560, 57383126311, 57531711063, 57679687810, 57827056546, 57973817266, 58119969964,
  58265514635, 58410451275, 58554779879, 58698500443, 58841612963, 58984117436, 59126013857, 59267302224, 59407982533, 59548054781,
  59687518966, 59826375086, 59964623138, 60102263120, 60239295031, 60375718868, 60511534631, 60646742318, 60781341928, 60915333460,
  61048716913, 61181492287, 61313659581, 61445218794, 61576169926, 61706512978, 61836247948, 61965374837, 62093893645, 62221804372,
  62349107019, 62475801585, 62601888070, 62727366475, 62852236800, 62976499045, 63100153210, 63223199295, 63345637300, 63467467225,
  63588689069, 63709302833, 63829308515, 63948706115, 64067495632, 64185677065, 64303250412, 64420215671, 64536572841, 64652321919,
  64767462903, 64881995790, 64995920576, 65109237257, 65221945829, 65334046287, 65445538625, 65556422838, 65666698918, 65776366859,
  65885426652, 65993878289, 66101721760, 66208957054, 66315584161, 66421603070, 66527013768, 66631816244, 66736010485, 66839596478,
  66942574210, 67044943667, 67146704836, 67247857703, 67348402254, 67448338476, 67547666354, 67646385875, 67744497026, 67841999792,
  67938894160, 68035180117, 68130857650, 68225926746, 68320387393, 68414239578, 68507483290, 68600118517, 68692145248, 68783563473,
  68874373181, 68964574363, 69054167010, 69143151113, 69231526664, 69319293655, 69406452080, 69493001933, 69578943207, 69664275898,
  69749000002, 69833115515, 69916622434, 69999520757, 70081810483, 70163491610, 70244564139, 70325028071, 70404883407, 70484130150,
  70562768302, 70640797868, 70718218853, 70795031262, 70871235101, 70946830378, 71021817101, 71096195278, 71169964919, 71243126035,
  71315678637, 71387622738, 71458958350, 71529685487, 71599804163, 71669314395, 71738216198, 71806509589, 71874194587, 71941271210,
  72007739477, 72073599409, 72138851026, 72203494350, 72267529404, 72330956211, 72393774795, 72455985180, 72517587392, 72578581457,
  72638967402, 72698745254, 72757915040, 72816476790, 72874430532, 72931776297, 72988514115, 73044644017, 73100166035, 73155080201,
  73209386548, 73263085108, 73316175916, 73368659005, 73420534409, 73471802164, 73522462304, 73572514865, 73621959883, 73670797394,
  73719027433, 73766650037, 73813665243, 73860073086, 73905873604, 73951066833, 73995652809, 74039631569, 74083003149, 74125767586,
  74167924916, 74209475174, 74250418396, 74290754617, 74330483872, 74369606195, 74408121620, 74446030181, 74483331910, 74520026840,
  74556115002, 74591596426, 74626471143, 74660739181, 74694400569, 74727455333, 74759903500, 74791745094, 74822980138, 74853608656,
  74883630668, 74913046193, 74941855250, 74970057855, 74997654022, 75024643765, 75051027095, 75076804021, 75101974550, 75126538687,
  75150496435, 75173847794, 75196592763, 75218731337, 75240263508, 75261189267, 75281508601, 75301221494, 75320327928, 75338827880,
  75356721324, 75374008230, 75390688566, 75406762295, 75422229375, 75437089762, 75451343405, 75464990250, 75478030238, 75490463304,
  75502289378, 75513508384, 75524120242, 75534124863, 75543522154, 75552312013, 75560494332, 75568068994, 75575035875, 75581394842,
  75587145751, 75592288469, 75596822871, 75600748844, 75604066286, 75606775104, 75608875213, 75610366536, 75611249005, 75611522559,
  75611187146, 75610242719, 75608689241, 75606526680, 75603755013, 75600374223, 75596384301, 75591785242, 75586577050, 75580759733,
  75574333307, 75567297794, 75559653220, 75551399618, 75542537027, 75533065491, 75522985060, 75512295790, 75500997741, 75489090979,
  75476575573, 75463451597, 75449719131, 75435378257, 75420429063, 75404871639, 75388706081, 75371932487, 75354550959, 75336561603,
  75317964528, 75298759847, 75278947675, 75258528131, 75237501336, 75215867414, 75193626492, 75170778700, 75147324170, 75123263035,
  75098595430, 75073321493, 75047441363, 75020955180, 74993863087, 74966165227, 74937861745, 74908952787, 74879438500, 74849319031,
  74818594528, 74787265141, 74755331019, 74722792311, 74689649167, 74655901737, 74621550171, 74586594617, 74551035225, 74514872143,
  74478105518, 74440735498, 74402762228, 74364185853, 74325006517, 74285224362, 74244839529, 74203852157, 74162262383, 74120070342,
  74077276167, 74033879993, 73989881956, 73945282191, 73900080829, 73854277997, 73807873820, 73760868419, 73713261911, 73665054408,
  73616246023, 73566836862, 73516827029, 73466216622, 73415005734, 73363194453, 73310782861, 73257771036, 73204159051, 73149946971,
  73095134857, 73039722763, 72983710737, 72927098821, 72869887050, 72812075452, 72753664050, 72694652861, 72635041893, 72574831146,
  72514020613, 72452610277, 72390600115, 72327990094, 72264780171, 72200970295, 72136560405, 72071550431, 72005940292, 71939729898,
  71872919146, 71805507924, 71737496110, 71668883568, 71599670152, 71529855702, 71459440045, 71388422997, 71316804359, 71244583920,
  71171761452, 71098336715, 71024309452, 70949679391, 70874446244, 70798609706, 70722169456, 70645125154, 70567476442, 70489222943,
  70410364260, 70330899977, 70250829656, 70170152837, 70088869039, 70006977755, 69924478455, 69841370583, 69757653555, 69673326761,
  69588389561, 69502841285, 69416681230, 69329908661, 69242522807, 69154522860, 69065907972, 68976677254, 68886829773, 68796364548,
  68705280549, 68613576691, 68521251831, 68428304763, 68334734212, 68240538827, 68145717172, 68050267717, 67954188823, 67857478718,
  67760138835, 67662170586, 67563575729, 67464356170, 67364513249, 67264048288, 67162962565, 67061257365, 66958933955, 66855993582,
  66752437475, 66648266819, 66543482807, 66438086612, 66332079390, 66225462278, 66118236367, 66010402703, 65901962368, 65792916478,
  65683266023, 65573011946, 65462155281, 65350697016, 65238638149, 65125979799, 65012722868, 64898868210, 64784416690, 64669369210,
  64553726597, 64437489656, 64320659176, 64203235924, 64085220649, 63966614111, 63847417049, 63727630154, 63607254095, 63486289555,
  63364737195, 63242597719, 63119871750, 62996559793, 62872662399, 62748180097, 62623113947, 62497463978, 62371230691, 62244414565,
  62117016060, 61989035614, 61860473645, 61731330548, 61601606698, 61471302414, 61340418027, 61208953848, 61076910164, 60944287242,
  60811085325, 60677304598, 60542945260, 60408007487, 60272491432, 60136397225, 59999724934, 59862474642, 59724646408, 59586240266,
  59447256227, 59307694277, 59167554377, 59026836462, 58885540401, 58743666080, 58601213357, 58458182064, 58314572007, 58170382964,
  58025615203, 57880269393, 57734345131, 57587842073, 57440759758, 57293097696, 57144855456, 56996032487, 56846628206, 56696642559,
  56546074895, 56394924532, 56243190754, 56090872812, 55937969923, 55784481269, 55630406097, 55475743516, 55320492599, 55164652382,
  55008221967, 54851200311, 54693586332, 54535379016, 54376577197, 54217180006, 54057186302, 53896594785, 53735404110, 53573612884,
  53411219668, 53248223096, 53084621628, 52920413672, 52755597585, 52590171667, 52424134297, 52257483662, 52090217890, 51922335048,
  51753833343, 51584710820, 51414965151, 51244594260, 51073595928, 50901967731, 50729707409, 50556812364, 50383280220, 50209108177,
  50034293577, 49858833608, 49682725351, 49505965810, 49328551866, 49150480266, 48971747666, 48792350601, 48612285484, 48431548607,
  48250136096, 48068044073, 47885268360, 47701804613, 47517648318, 47332794776, 47147239090, 46960976159, 46774000653, 46586307007,
  46397889398, 46208741792, 46018857767, 45828230575, 45636853112, 45444717881, 45251816955, 45058141930, 44863683871, 44668433273,
  44472379911, 44275512788, 44077820015, 43879288650, 43679904510, 43479651886, 43278513188, 43076468414, 42873493493, 42670130771,
  42466378508, 42262296543, 42057912122, 41853130823, 41647950844, 41442366097, 41236379006, 41029987712, 40823190334, 40615984973,
  40408365320, 40200333827, 39991888534, 39783027458, 39573748598, 39364045409, 39153911261, 38943353196, 38732378341, 38520966085,
  38309109569, 38096825340, 37884106507, 37670955608, 37457394334, 37243386909, 37028926189, 36814014666, 36598659767, 36382849287,
  36166580796, 35949851826, 35732659899, 35515002495, 35296882168, 35078296370, 34859237347, 34639702443, 34419694246, 34199210067,
  33978257827, 33756824143, 33534890029, 33312463423, 33089541442, 32866214778, 32642309128, 32417904776, 32192998706, 31967587863,
  31741669148, 31515239420, 31288295494, 31060834141, 30832846182, 30604334202, 30375294829, 30145724642, 29915620170, 29684977891,
  29453788038, 29222053180, 28989769633, 28756933666, 28523541468, 28289582712, 28055059954, 27819969226, 27584306467, 27348067565,
  27111248341, 26873844546, 26635851860, 26397258963, 26158068325, 25918275402, 25677875570, 25436864124, 25195236277, 24953074930,
  24710448456, 24467175510, 24223265700, 23978698740, 23733469124, 23487586633, 23241030173, 22993793944, 22745967056, 22497448310,
  22248231518, 21998310397, 21747678502, 21496329270, 21244256015, 20991469028, 20737944138, 20483674214, 20228651932, 19972887838,
  19716356243, 19459049347, 19200977848, 18942114799, 18682509383, 18422114730, 18160902573, 17898863895, 17635989407, 17372269601,
  17107715574, 16842296402, 16576001790, 16308821183, 16040743686, 15771780596, 15501897883, 15231083675, 14959325767, 14686645883,
  14413014854, 14138367279, 13862743686, 13586117582, 13308451830, 13029772267, 12750018708, 12469226553, 12187321381, 11904324364,
  11620206683, 11334947483, 11048530823, 10760932395, 10472126686, 10182094760, 9890812942, 9598256689, 9304402231, 9009217207,
  8712697528, 8414787806, 8115456152, 7814668940, 7512390366, 7208582156, 6903204446, 6596213588, 6287564054, 5977206393,
  5665099032, 5351169967, 5035357242, 4717593649, 4397805462, 4075911755, 3751823827, 3425442791, 3096662696, 2765351971,
  2431369053, 2094551072, 1754707420, 1411614143, 1064997433, 714521929, 359760003, 0]

private def c171_out : List Nat :=
[0, 298812419, 597028343, 894647753, 1191670632, 1488096961, 1783926723, 2079159900, 2373796475, 2667836429,
  2961279745, 3254126405, 3546376391, 3838029686, 4129086273, 4419546133, 4709409249, 4998675604, 5287345180, 5575417960,
  5862893926, 6149773061, 6436055348, 6721740770, 7006829309, 7291320948, 7575215669, 7858513456, 8141214291, 8423318157,
  8704825038, 8985734916, 9266047774, 9545763595, 9824882362, 10103404059, 10381328668, 10658656173, 10935386557, 11211519803,
  11487055894, 11761994814, 12036336546, 12310081074, 12583228381, 12855778450, 13127731265, 13399086810, 13669845068, 13940006023,
  14209569658, 14478535958, 14746904906, 15014676486, 15281850682, 15548427477, 15814406856, 16079788803, 16344573302, 16608760336,
  16872349891, 17135341950, 17397736498, 17659533519, 17920732997, 18181334917, 18441339263, 18700746020, 18959555172, 19217766705,
  19475380603, 19732396850, 19988815432, 20244636333, 20499859539, 20754485034, 21008512804, 21261942834, 21514775109, 21767009614,
  22018646335, 22269685257, 22520126366, 22769969648, 23019215088, 23267862671, 23515912384, 23763364212, 24010218142, 24256474159,
  24502132249, 24747192399, 24991654595, 25235518823, 25478785070, 25721453322, 25963523566, 26204995788, 26445869975, 26686146114,
  26925824192, 27164904196, 27403386112, 27641269928, 27878555631, 28115243209, 28351332648, 28586823937, 28821717062, 29056012012,
  29289708774, 29522807335, 29755307684, 29987209808, 30218513696, 30449219336, 30679326715, 30908835822, 31137746646, 31366059174,
  31593773396, 31820889299, 32047406873, 32273326106, 32498646986, 32723369503, 32947493646, 33171019403, 33393946763, 33616275716,
  33838006251, 34059138357, 34279672023, 34499607238, 34718943992, 34937682275, 35155822075, 35373363383, 35590306188, 35806650479,
  36022396246, 36237543479, 36452092168, 36666042302, 36879393871, 37092146865, 37304301273, 37515857085, 37726814291, 37937172881,
  38146932845, 38356094172, 38564656852, 38772620875, 38979986231, 39186752909, 39392920899, 39598490191, 39803460774, 40007832638,
  40211605772, 40414780166, 40617355810, 40819332693, 41020710804, 41221490133, 41421670670, 41621252404, 41820235324, 42018619419,
  42216404679, 42413591094, 42610178652, 42806167343, 43001557157, 43196348082, 43390540108, 43584133224, 43777127419, 43969522683,
  44161319005, 44352516374, 44543114780, 44733114211, 44922514658, 45111316109, 45299518554, 45487121982, 45674126383, 45860531746,
  46046338061, 46231545317, 46416153503, 46600162610, 46783572627, 46966383544, 47148595350, 47330208036, 47511221591, 47691636005,
  47871451269, 48050667372, 48229284305, 48407302059, 48584720623, 48761539988, 48937760145, 49113381085, 49288402798, 49462825275,
  49636648508, 49809872487, 49982497204, 50154522650, 50325948817, 50496775697, 50667003281, 50836631561, 51005660530, 51174090180,
  51341920503, 51509151492, 51675783139, 51841815437, 52007248380, 52172081960, 52336316171, 52499951007, 52662986461, 52825422527,
  52987259200, 53148496473, 53309134341, 53469172799, 53628611841, 53787451462, 53945691658, 54103332424, 54260373755, 54416815647,
  54572658097, 54727901100, 54882544653, 55036588752, 55190033394, 55342878576, 55495124295, 55646770548, 55797817333, 55948264648,
  56098112490, 56247360858, 56396009750, 56544059164, 56691509100, 56838359556, 56984610531, 57130262024, 57275314035, 57419766563,
  57563619608, 57706873170, 57849527249, 57991581845, 58133036959, 58273892591, 58414148742, 58553805413, 58692862605, 58831320319,
  58969178556, 59106437318, 59243096606, 59379156421, 59514616765, 59649477640, 59783739048, 59917400991, 60050463471, 60182926490,
  60314790050, 60446054153, 60576718801, 60706783996, 60836249741, 60965116037, 61093382887, 61221050293, 61348118256, 61474586779,
  61600455864, 61725725512, 61850395725, 61974466505, 62097937853, 62220809771, 62343082259, 62464755318, 62585828949, 62706303153,
  62826177929, 62945453277, 63064129197, 63182205689, 63299682751, 63416560381, 63532838578, 63648517339, 63763596662, 63878076543,
  63991956979, 64105237965, 64217919496, 64330001566, 64441484169, 64552367298, 64662650945, 64772335102, 64881419759, 64989904906,
  65097790532, 65205076625, 65311763174, 65417850166, 65523337589, 65628225430, 65732513674, 65836202309, 65939291320, 66041780693,
  66143670413, 66244960467, 66345650839, 66445741516, 66545232482, 66644123723, 66742415225, 66840106974, 66937198955, 67033691155,
  67129583559, 67224876155, 67319568929, 67413661868, 67507154960, 67600048192, 67692341553, 67784035032, 67875128617, 67965622298,
  68055516065, 68144809909, 68233503820, 68321597790, 68409091812, 68495985878, 68582279981, 68667974116, 68753068277, 68837562459,
  68921456658, 69004750871, 69087445094, 69169539326, 69251033565, 69331927811, 69412222064, 69491916324, 69571010593, 69649504873,
  69727399167, 69804693479, 69881387814, 69957482176, 70032976572, 70107871008, 70182165492, 70255860032, 70328954636, 70401449315,
  70473344079, 70544638940, 70615333909, 70685429000, 70754924225, 70823819599, 70892115137, 70959810854, 71026906767, 71093402892,
  71159299248, 71224595852, 71289292724, 71353389884, 71416887351, 71479785147, 71542083293, 71603781811, 71664880724, 71725380056,
  71785279830, 71844580070, 71903280802, 71961382051, 72018883843, 72075786204, 72132089162, 72187792744, 72242896977, 72297401890,
  72351307512, 72404613871, 72457320996, 72509428917, 72560937663, 72611847264, 72662157751, 72711869153, 72760981501, 72809494825,
  72857409155, 72904724522, 72951440956, 72997558487, 73043077146, 73087996962, 73132317965, 73176040184, 73219163649, 73261688388,
  73303614430, 73344941803, 73385670535, 73425800652, 73465332181, 73504265148, 73542599577, 73580335494, 73617472921, 73654011881,
  73689952396, 73725294487, 73760038173, 73794183473, 73827730405, 73860678984, 73893029225, 73924781142, 73955934747, 73986490050,
  74016447059, 74045805782, 74074566224, 74102728389, 74130292278, 74157257890, 74183625223, 74209394271, 74234565028, 74259137483,
  74283111624, 74306487436, 74329264901, 74351443998, 74373024704, 74394006992, 74414390831, 74434176188, 74453363025, 74471951302,
  74489940974, 74507331991, 74524124300, 74540317844, 74555912560, 74570908382, 74585305236, 74599103045, 74612301726, 74624901190,
  74636901342, 74648302079, 74659103293, 74669304868, 74678906681, 74687908599, 74696310482, 74704112180, 74711313551, 74717914464,
  74723914795, 74729314431, 74734113271, 74738311222, 74741908199, 74744904124, 74747298928, 74749092549, 74750284932, 74750876030,
  74750865802, 74750254214, 74749041240, 74747226859, 74744811058, 74741793830, 74738175173, 74733955092, 74729133598, 74723710707,
  74717686440, 74711060825, 74703833895, 74696005687, 74687576246, 74678545620, 74668913863, 74658681033, 74647847192, 74636412408,
  74624376751, 74611740296, 74598503122, 74584665312, 74570226951, 74555188130, 74539548942, 74523309483, 74506469853, 74489030154,
  74470990492, 74452350976, 74433111717, 74413272828, 74392834425, 74371796629, 74350159560, 74327923339, 74305088091, 74281653942,
  74257621020, 74232989453, 74207759372, 74181930908, 74155504194, 74128479364, 74100856551, 74072635892, 74043817521, 74014401575,
  73984388191, 73953777505, 73922569653, 73890764772, 73858362999, 73825364469, 73791769318, 73757577680, 73722789689, 73687405478,
  73651425180, 73614848926, 73577676845, 73539909065, 73501545713, 73462586913, 73423032788, 73382883460, 73342139047, 73300799668,
  73258865446, 73216336501, 73173212949, 73129494903, 73085182472, 73040275763, 72994774877, 72948679913, 72901990967, 72854708133,
  72806831498, 72758361145, 72709297152, 72659639592, 72609388533, 72558544037, 72507106162, 72455074959, 72402450473, 72349232744,
  72295421804, 72241017681, 72186020394, 72130429957, 72074246378, 72017469659, 71960099793, 71902136766, 71843580555, 71784431129,
  71724688450, 71664352470, 71603423133, 71541900373, 71479784114, 71417074271, 71353770750, 71289873445, 71225382240, 71160297010,
  71094617617, 71028343913, 70961475736, 70894012913, 70825955259, 70757302575, 70688054649, 70618211256, 70547772155, 70476737093,
  70405105800, 70332877992, 70260053368, 70186631611, 70112612386, 70037995342, 69962780109, 69886966298, 69810553500, 69733541287,
  69655929211, 69577716801, 69498903563, 69419488982, 69339472516, 69258853599, 69177631638, 69095806013, 69013376074, 68930341142,
  68846700506, 68762453422, 68677599111, 68592136757, 68506065505, 68419384460, 68332092681, 68244189182, 68155672927, 68066542827,
  67976797735, 67886436440, 67795457665, 67703860057, 67611642179, 67518802500, 67425339383, 67331251058, 67236538924, 67141204362,
  67045248733, 66948673741, 66851481239, 66753672518, 66655248849, 66556211462, 66456561593, 66356300460, 66255429263, 66153949184,
  66051861360, 65949166937, 65845867043, 65741962787, 65637455260, 65532345509, 65426634535, 65320323374, 65213413100, 65105904658,
  64997798948, 64889096962, 64779799645, 64669907952, 64559422959, 64448345526, 64336676467, 64224416606, 64111566805, 63998127850,
  63884100507, 63769485525, 63654283632, 63538495539, 63422121967, 63305163617, 63187621142, 63069495175, 62950786360, 62831495322,
  62711622729, 62591169167, 62470135106, 62348521061, 62226327527, 62103555526, 61980205054, 61856276579, 61731770546, 61606687382,
  61481027491, 61354791257, 61227979044, 61100591195, 60972627996, 60844089747, 60714976727, 60585289193, 60455027380, 60324191502,
  60192781713, 60060798183, 59928241058, 59795110461, 59661406494, 59527129197, 59392278624, 59256854806, 59120857750, 58984287439,
  58847143832, 58709426863, 58571136441, 58432272410, 58292834628, 58152822929, 58012237119, 57871076980, 57729342265, 57587033215,
  57444150468, 57300693598, 57156662239, 57012055908, 56866874091, 56721116336, 56574782070, 56427870689, 56280382113, 56132315672,
  55983670664, 55834446352, 55684641968, 55534256710, 55383289740, 55231740286, 55079607439, 54926890254, 54773587749, 54619699008,
  54465222971, 54310158539, 54154504681, 53998260215, 53841424254, 53683995642, 53525973063, 53367355158, 53208140520, 53048327695,
  52887915303, 52726901791, 52565285555, 52403064939, 52240238231, 52076803797, 51912759814, 51748104398, 51582835607, 51416951635,
  51250450519, 51083329922, 50915587759, 50747221803, 50578229622, 50408608949, 50238357179, 50067471928, 49895950393, 49723789909,
  49550987660, 49377540722, 49203446098, 49028700663, 48853301164, 48677244255, 48500526471, 48323144224, 48145093807, 47966371348,
  47786972971, 47606894500, 47426131596, 47244679751, 47062534271, 46879690268, 46696142649, 46511886094, 46326915050, 46141223705,
  45954806040, 45767655649, 45579765802, 45391129414, 45201739011, 45011586690, 44820664075, 44628962260, 44436471772, 44243182425,
  44049083263, 43854162443, 43658407076, 43461803039, 43264334689, 43065984515, 42866732608, 42666555012, 42465991346, 42265039879,
  42063698871, 41862028161, 41660054995, 41457684952, 41254916229, 41051742737, 40848166901, 40644186862, 40439800740, 40235006634,
  40029798237, 39824178000, 39618143962, 39411694142, 39204826538, 38997534604, 38789811711, 38581664901, 38373101301, 38164100300,
  37954655039, 37744782065, 37534474487, 37323734844, 37112584825, 36900988655, 36688939190, 36476438922, 36263495278, 36050096053,
  35836238817, 35621921102, 35407140430, 35191894281, 34976185210, 34760010667, 34543362899, 34326239250, 34108642308, 33890569385,
  33672028400, 33453005972, 33233483113, 33013467763, 32792957037, 32572041629, 32350547235, 32128554138, 31906059323, 31683059735,
  31459552275, 31235533802, 31011001131, 30785951033, 30560374329, 30334273604, 30107645486, 29880486554, 29652793338, 29424562314,
  29195783716, 28966460114, 28736587822, 28506163111, 28275182168, 28043634668, 27811523166, 27578843693, 27345592190, 27111764544,
  26877356575, 26642364035, 26406782604, 26170600963, 25933821580, 25696439912, 25458451335, 25219851144, 24980634552, 24740884460,
  24500669241, 24259807551, 24018308996, 23776153291, 23533334931, 23289863696, 23045718491, 22800893517, 22555477885, 22309370394,
  22062564857, 21815054991, 21566834351, 21317896374, 21068234375, 20817858643, 20566745008, 20314886340, 20062275313, 19808922474,
  19554802134, 19299906493, 19044246250, 18787794457, 18530600296, 18272616898, 18013815996, 17754188574, 17493725342, 17232416791,
  16970274019, 16707266102, 16443382745, 16178613393, 15912947152, 15646395318, 15378923861, 15110520909, 14841174256, 14570905627,
  14299685854, 14027449534, 13754237196, 13480022347, 13204767850, 12928499542, 12651157239, 12372776340, 12093282423, 11812696662,
  11530990236, 11248142292, 10964136887, 10678949715, 10392555261, 10104934590, 9816064028, 9525919031, 9234475828, 8941702060,
  8647593636, 8352095170, 8055174771, 7756798815, 7456931496, 7155534542, 6852568087, 6547988484, 6241750205, 5933803799,
  5624107693, 5312589883, 4999188413, 4683836075, 4366459143, 4046976691, 3725300018, 3401330237, 3074961398, 2746061928,
  2414490265, 2080083540, 1742651143, 1401969122, 1057763667, 709699418, 357348747, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 997 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 867 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118618467 119537990 1000000 tailC_130_1024 867 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 811182571095 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    811182571095 * 919523 ^ 300 ≤ 10 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 10 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 997, (runPrimalTours 997 130 1024 300 (gsInitList180 997)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 997) (b := 130) (epsP := 1024) (s_sub_b := 867) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118618467) (bp := 119537990) (p := 919523) (q := 1000000)
    (D := 1000000000) (A := 811182571095) (B := 10) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 997 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 828) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 997 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 827) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 997 170 44000 2 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 827) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 997 170 44000 16 c169_out = c170_out := by
  have ha0 : runPrimalTours 997 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 997 170 44000 16 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 997 170 44000 t c169_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 997 170 44000 14 2 c169_out).trans
        ((congrArg (runPrimalTours 997 170 44000 2) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 997 171 44000 7 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 826) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 997 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 997 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 297136323 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 997 W14_D_FIN W14_EPS_172 (runCone 997 w14OuterCone c171_out) = 297136323 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 297136323 D24 (70118477 * 70118477) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 997 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 997 997 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 997 997 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 997, (gsSchedUQ24_180 997 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 997 w14OuterStages = (runPrimalTours 997 171 W14_EPS_172 7 (runPrimalTours 997 170 W14_EPS_172 16 (runPrimalTours 997 169 W14_EPS_172 3 (runPrimalTours 997 130 W14_EPS_PRE 300 (gsInitList180 997))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 997 w14OuterStages = (runPrimalTours 997 171 44000 7 (runPrimalTours 997 170 44000 16 (runPrimalTours 997 169 44000 3 (runPrimalTours 997 130 1024 300 (gsInitList180 997))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 997, (runPrimalTours 997 169 44000 3 (runPrimalTours 997 130 1024 300 (gsInitList180 997))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 997, (runPrimalTours 997 170 44000 16 (runPrimalTours 997 169 44000 3 (runPrimalTours 997 130 1024 300 (gsInitList180 997)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 997 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 997) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 997) (le_refl 997)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 997) (le_refl 997)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 297136323 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 997 W14_D_FIN W14_EPS_172
            (runCone 997 w14OuterCone (gsSchedUQ24_180 997 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 997 W14_D_FIN W14_EPS_172 (runCone 997 w14OuterCone c171_out) := hmono_n
      _ = 297136323 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((297136323 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((70118477 * 70118477 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
