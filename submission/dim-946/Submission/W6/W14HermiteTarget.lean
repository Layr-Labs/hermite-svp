import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 946` Hermite Multiplier (`gamma = 44067072 / 10000 = 4406.707200`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x15 -> 171x9` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `281551071` (`gamma_exact = 4406.675312 <= 4406.707200`).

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
def W14_GAMMA_NUM : Nat := 44067072
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 15 W14_EPS_172
  , .primal 171 9 W14_EPS_172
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
[0, 2386964160, 4768876544, 7145737152, 9517545984, 11884303040, 14246008320, 16602661824, 18954263552, 21300813504,
  23642311680, 25978758080, 28310152704, 30636495552, 32957786624, 35274025920, 37585213440, 39891349184, 42192433152, 44488465344,
  46779445760, 49065374400, 51346251264, 53622076352, 55892849664, 58158571200, 60419240960, 62674858944, 64925425152, 67170939584,
  69411402240, 71646813120, 73877172224, 76102479552, 78322735104, 80537938880, 82748090880, 84953191104, 87153239552, 89348236224,
  91538181120, 93723074240, 95902915584, 98077705152, 100247442944, 102412128960, 104571763200, 106726345664, 108875876352, 111020355264,
  113159782400, 115294157760, 117423481344, 119547753152, 121666973184, 123781141440, 125890257920, 127994322624, 130093335552, 132187296704,
  134276206080, 136360063680, 138438869504, 140512623552, 142581325824, 144644976320, 146703575040, 148757121984, 150805617152, 152849060544,
  154887452160, 156920792000, 158949080064, 160972316352, 162990500864, 165003633600, 167011714560, 169014743744, 171012721152, 173005646784,
  174993520640, 176976342720, 178954113024, 180926831552, 182894498304, 184857113280, 186814676480, 188767187904, 190714647552, 192657055424,
  194594411520, 196526715840, 198453968384, 200376169152, 202293318144, 204205415360, 206112460800, 208014454464, 209911396352, 211803286464,
  213690124800, 215571911360, 217448646144, 219320329152, 221186960384, 223048539840, 224905067520, 226756543424, 228602967552, 230444339904,
  232280660480, 234111929280, 235938146304, 237759311552, 239575425024, 241386486720, 243192496640, 244993454784, 246789361152, 248580215744,
  250366018560, 252146769600, 253922468864, 255693116352, 257458712064, 259219256000, 260974748160, 262725188544, 264470577152, 266210913984,
  267946199040, 269676432320, 271401613824, 273121743552, 274836821504, 276546847680, 278251822080, 279951744704, 281646615552, 283336434624,
  285021201920, 286700917440, 288375581184, 290045193152, 291709753344, 293369261760, 295023718400, 296673123264, 298317476352, 299956777664,
  301591027200, 303220224960, 304844370944, 306463465152, 308077507584, 309686498240, 311290437120, 312889324224, 314483159552, 316071943104,
  317655674880, 319234354880, 320807983104, 322376559552, 323940084224, 325498557120, 327051978240, 328600347584, 330143665152, 331681930944,
  333215144960, 334743307200, 336266417664, 337784476352, 339297483264, 340805438400, 342308341760, 343806193344, 345298993152, 346786741184,
  348269437440, 349747081920, 351219674624, 352687215552, 354149704704, 355607142080, 357059527680, 358506861504, 359949143552, 361386373824,
  362818552320, 364245679040, 365667753984, 367084777152, 368496748544, 369903668160, 371305536000, 372702352064, 374094116352, 375480828864,
  376862489600, 378239098560, 379610655744, 380977161152, 382338614784, 383695016640, 385046366720, 386392665024, 387733911552, 389070106304,
  390401249280, 391727340480, 393048379904, 394364367552, 395675303424, 396981187520, 398282019840, 399577800384, 400868529152, 402154206144,
  403434831360, 404710404800, 405980926464, 407246396352, 408506814464, 409762180800, 411012495360, 412257758144, 413497969152, 414733128384,
  415963235840, 417188291520, 418408295424, 419623247552, 420833147904, 422037996480, 423237793280, 424432538304, 425622231552, 426806873024,
  427986462720, 429161000640, 430330486784, 431494921152, 432654303744, 433808634560, 434957913600, 436102140864, 437241316352, 438375440064,
  439504512000, 440628532160, 441747500544, 442861417152, 443970281984, 445074095040, 446172856320, 447266565824, 448355223552, 449438829504,
  450517383680, 451590886080, 452659336704, 453722735552, 454781082624, 455834377920, 456882621440, 457925813184, 458963953152, 459997041344,
  461025077760, 462048062400, 463065995264, 464078876352, 465086705664, 466089483200, 467087208960, 468079882944, 469067505152, 470050075584,
  471027594240, 472000061120, 472967476224, 473929839552, 474887151104, 475839410880, 476786618880, 477728775104, 478665879552, 479597932224,
  480524933120, 481446882240, 482363779584, 483275625152, 484182418944, 485084160960, 485980851200, 486872489664, 487759076352, 488640611264,
  489517094400, 490388525760, 491254905344, 492116233152, 492972509184, 493823733440, 494669905920, 495511026624, 496347095552, 497178112704,
  498004078080, 498824991680, 499640853504, 500451663552, 501257421824, 502058128320, 502853783040, 503644385984, 504429937152, 505210436544,
  505985884160, 506756280000, 507521624064, 508281916352, 509037156864, 509787345600, 510532482560, 511272567744, 512007601152, 512737582784,
  513462512640, 514182390720, 514897217024, 515606991552, 516311714304, 517011385280, 517706004480, 518395571904, 519080087552, 519759551424,
  520433963520, 521103323840, 521767632384, 522426889152, 523081094144, 523730247360, 524374348800, 525013398464, 525647396352, 526276342464,
  526900236800, 527519079360, 528132870144, 528741609152, 529345296384, 529943931840, 530537515520, 531126047424, 531709527552, 532287955904,
  532861332480, 533429657280, 533992930304, 534551151552, 535104321024, 535652438720, 536195504640, 536733518784, 537266481152, 537794391744,
  538317250560, 538835057600, 539347812864, 539855516352, 540358168064, 540855768000, 541348316160, 541835812544, 542318257152, 542795649984,
  543267991040, 543735280320, 544197517824, 544654703552, 545106837504, 545553919680, 545995950080, 546432928704, 546864855552, 547291730624,
  547713553920, 548130325440, 548542045184, 548948713152, 549350329344, 549746893760, 550138406400, 550524867264, 550906276352, 551282633664,
  551653939200, 552020192960, 552381394944, 552737545152, 553088643584, 553434690240, 553775685120, 554111628224, 554442519552, 554768359104,
  555089146880, 555404882880, 555715567104, 556021199552, 556321780224, 556617309120, 556907786240, 557193211584, 557473585152, 557748906944,
  558019176960, 558284395200, 558544561664, 558799676352, 559049739264, 559294750400, 559534709760, 559769617344, 559999473152, 560224277184,
  560444029440, 560658729920, 560868378624, 561072975552, 561272520704, 561467014080, 561656455680, 561840845504, 562020183552, 562194469824,
  562363704320, 562527887040, 562687017984, 562841097152, 562990124544, 563134100160, 563273024000, 563406896064, 563535716352, 563659484864,
  563778201600, 563891866560, 564000479744, 564104041152, 564202550784, 564296008640, 564384414720, 564467769024, 564546071552, 564619322304,
  564687521280, 564750668480, 564808763904, 564861807552, 564909799424, 564952739520, 564990627840, 565023464384, 565051249152, 565073982144,
  565091663360, 565104292800, 565111870464, 565114396352, 565111870464, 565104292800, 565091663360, 565073982144, 565051249152, 565023464384,
  564990627840, 564952739520, 564909799424, 564861807552, 564808763904, 564750668480, 564687521280, 564619322304, 564546071552, 564467769024,
  564384414720, 564296008640, 564202550784, 564104041152, 564000479744, 563891866560, 563778201600, 563659484864, 563535716352, 563406896064,
  563273024000, 563134100160, 562990124544, 562841097152, 562687017984, 562527887040, 562363704320, 562194469824, 562020183552, 561840845504,
  561656455680, 561467014080, 561272520704, 561072975552, 560868378624, 560658729920, 560444029440, 560224277184, 559999473152, 559769617344,
  559534709760, 559294750400, 559049739264, 558799676352, 558544561664, 558284395200, 558019176960, 557748906944, 557473585152, 557193211584,
  556907786240, 556617309120, 556321780224, 556021199552, 555715567104, 555404882880, 555089146880, 554768359104, 554442519552, 554111628224,
  553775685120, 553434690240, 553088643584, 552737545152, 552381394944, 552020192960, 551653939200, 551282633664, 550906276352, 550524867264,
  550138406400, 549746893760, 549350329344, 548948713152, 548542045184, 548130325440, 547713553920, 547291730624, 546864855552, 546432928704,
  545995950080, 545553919680, 545106837504, 544654703552, 544197517824, 543735280320, 543267991040, 542795649984, 542318257152, 541835812544,
  541348316160, 540855768000, 540358168064, 539855516352, 539347812864, 538835057600, 538317250560, 537794391744, 537266481152, 536733518784,
  536195504640, 535652438720, 535104321024, 534551151552, 533992930304, 533429657280, 532861332480, 532287955904, 531709527552, 531126047424,
  530537515520, 529943931840, 529345296384, 528741609152, 528132870144, 527519079360, 526900236800, 526276342464, 525647396352, 525013398464,
  524374348800, 523730247360, 523081094144, 522426889152, 521767632384, 521103323840, 520433963520, 519759551424, 519080087552, 518395571904,
  517706004480, 517011385280, 516311714304, 515606991552, 514897217024, 514182390720, 513462512640, 512737582784, 512007601152, 511272567744,
  510532482560, 509787345600, 509037156864, 508281916352, 507521624064, 506756280000, 505985884160, 505210436544, 504429937152, 503644385984,
  502853783040, 502058128320, 501257421824, 500451663552, 499640853504, 498824991680, 498004078080, 497178112704, 496347095552, 495511026624,
  494669905920, 493823733440, 492972509184, 492116233152, 491254905344, 490388525760, 489517094400, 488640611264, 487759076352, 486872489664,
  485980851200, 485084160960, 484182418944, 483275625152, 482363779584, 481446882240, 480524933120, 479597932224, 478665879552, 477728775104,
  476786618880, 475839410880, 474887151104, 473929839552, 472967476224, 472000061120, 471027594240, 470050075584, 469067505152, 468079882944,
  467087208960, 466089483200, 465086705664, 464078876352, 463065995264, 462048062400, 461025077760, 459997041344, 458963953152, 457925813184,
  456882621440, 455834377920, 454781082624, 453722735552, 452659336704, 451590886080, 450517383680, 449438829504, 448355223552, 447266565824,
  446172856320, 445074095040, 443970281984, 442861417152, 441747500544, 440628532160, 439504512000, 438375440064, 437241316352, 436102140864,
  434957913600, 433808634560, 432654303744, 431494921152, 430330486784, 429161000640, 427986462720, 426806873024, 425622231552, 424432538304,
  423237793280, 422037996480, 420833147904, 419623247552, 418408295424, 417188291520, 415963235840, 414733128384, 413497969152, 412257758144,
  411012495360, 409762180800, 408506814464, 407246396352, 405980926464, 404710404800, 403434831360, 402154206144, 400868529152, 399577800384,
  398282019840, 396981187520, 395675303424, 394364367552, 393048379904, 391727340480, 390401249280, 389070106304, 387733911552, 386392665024,
  385046366720, 383695016640, 382338614784, 380977161152, 379610655744, 378239098560, 376862489600, 375480828864, 374094116352, 372702352064,
  371305536000, 369903668160, 368496748544, 367084777152, 365667753984, 364245679040, 362818552320, 361386373824, 359949143552, 358506861504,
  357059527680, 355607142080, 354149704704, 352687215552, 351219674624, 349747081920, 348269437440, 346786741184, 345298993152, 343806193344,
  342308341760, 340805438400, 339297483264, 337784476352, 336266417664, 334743307200, 333215144960, 331681930944, 330143665152, 328600347584,
  327051978240, 325498557120, 323940084224, 322376559552, 320807983104, 319234354880, 317655674880, 316071943104, 314483159552, 312889324224,
  311290437120, 309686498240, 308077507584, 306463465152, 304844370944, 303220224960, 301591027200, 299956777664, 298317476352, 296673123264,
  295023718400, 293369261760, 291709753344, 290045193152, 288375581184, 286700917440, 285021201920, 283336434624, 281646615552, 279951744704,
  278251822080, 276546847680, 274836821504, 273121743552, 271401613824, 269676432320, 267946199040, 266210913984, 264470577152, 262725188544,
  260974748160, 259219256000, 257458712064, 255693116352, 253922468864, 252146769600, 250366018560, 248580215744, 246789361152, 244993454784,
  243192496640, 241386486720, 239575425024, 237759311552, 235938146304, 234111929280, 232280660480, 230444339904, 228602967552, 226756543424,
  224905067520, 223048539840, 221186960384, 219320329152, 217448646144, 215571911360, 213690124800, 211803286464, 209911396352, 208014454464,
  206112460800, 204205415360, 202293318144, 200376169152, 198453968384, 196526715840, 194594411520, 192657055424, 190714647552, 188767187904,
  186814676480, 184857113280, 182894498304, 180926831552, 178954113024, 176976342720, 174993520640, 173005646784, 171012721152, 169014743744,
  167011714560, 165003633600, 162990500864, 160972316352, 158949080064, 156920792000, 154887452160, 152849060544, 150805617152, 148757121984,
  146703575040, 144644976320, 142581325824, 140512623552, 138438869504, 136360063680, 134276206080, 132187296704, 130093335552, 127994322624,
  125890257920, 123781141440, 121666973184, 119547753152, 117423481344, 115294157760, 113159782400, 111020355264, 108875876352, 106726345664,
  104571763200, 102412128960, 100247442944, 98077705152, 95902915584, 93723074240, 91538181120, 89348236224, 87153239552, 84953191104,
  82748090880, 80537938880, 78322735104, 76102479552, 73877172224, 71646813120, 69411402240, 67170939584, 64925425152, 62674858944,
  60419240960, 58158571200, 55892849664, 53622076352, 51346251264, 49065374400, 46779445760, 44488465344, 42192433152, 39891349184,
  37585213440, 35274025920, 32957786624, 30636495552, 28310152704, 25978758080, 23642311680, 21300813504, 18954263552, 16602661824,
  14246008320, 11884303040, 9517545984, 7145737152, 4768876544, 2386964160, 0]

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
[0, 340569283, 680419061, 1019549334, 1357960102, 1695651364, 2032623121, 2368875373, 2704408120, 3039221362,
  3373315099, 3706689331, 4039344057, 4371279278, 4702494994, 5032991205, 5362767910, 5691825110, 6020162805, 6347780994,
  6674679678, 7000858857, 7326318530, 7651058698, 7975079360, 8298380517, 8620962169, 8942824315, 9263966956, 9584390091,
  9904093721, 10223077845, 10541342464, 10858887577, 11175713185, 11491819287, 11807205884, 12121872975, 12435820561, 12749048641,
  13061557216, 13373346285, 13684415849, 13994765907, 14304396460, 14613307507, 14921499049, 15228971086, 15535723617, 15841756643,
  16147070163, 16451664178, 16755538688, 17058693693, 17361129192, 17662845186, 17963841675, 18264118659, 18563676138, 18862514112,
  19160632581, 19458031545, 19754711004, 20050670958, 20345911407, 20640432351, 20934233791, 21227315726, 21519678156, 21811321082,
  22102244503, 22392448420, 22681932832, 22970697740, 23258743143, 23546069042, 23832675437, 24118562327, 24403729713, 24688177595,
  24971905973, 25254914846, 25537204215, 25818774080, 26099624441, 26379755298, 26659166651, 26937858500, 27215830845, 27493083686,
  27769617022, 28045430854, 28320525182, 28594900006, 28868555326, 29141491142, 29413707454, 29685204262, 29955981565, 30226039364,
  30495377659, 30763996450, 31031895736, 31299075518, 31565535795, 31831276568, 32096297836, 32360599600, 32624181859, 32887044613,
  33149187862, 33410611606, 33671315845, 33931300579, 34190565808, 34449111532, 34706937750, 34964044463, 35220431670, 35476099371,
  35731047567, 35985276257, 36238785441, 36491575119, 36743645291, 36994995956, 37245627115, 37495538768, 37744730914, 37993203553,
  38240956686, 38487990312, 38734304431, 38979899043, 39224774148, 39468929746, 39712365837, 39955082420, 40197079496, 40438357065,
  40678915126, 40918753680, 41157872726, 41396272265, 41633952296, 41870912820, 42107153836, 42342675345, 42577477346, 42811559840,
  43044922826, 43277566305, 43509490277, 43740694741, 43971179698, 44200945148, 44429991091, 44658317527, 44885924456, 45112811879,
  45338979795, 45564428205, 45789157109, 46013166507, 46236456399, 46459026785, 46680877666, 46902009042, 47122420913, 47342113279,
  47561086141, 47779339498, 47996873351, 48213687700, 48429782546, 48645157889, 48859813729, 49073750066, 49286966901, 49499464233,
  49711242063, 49922300392, 50132639219, 50342258545, 50551158370, 50759338695, 50966799519, 51173540843, 51379562667, 51584864991,
  51789447815, 51993311139, 52196454964, 52398879290, 52600584116, 52801569443, 53001835271, 53201381600, 53400208430, 53598315761,
  53795703593, 53992371926, 54188320759, 54383550093, 54578059927, 54771850262, 54964921097, 55157272432, 55348904267, 55539816601,
  55730009435, 55919482768, 56108236599, 56296270929, 56483585757, 56670181082, 56856056905, 57041213224, 57225650040, 57409367352,
  57592365159, 57774643461, 57956202258, 58137041548, 58317161332, 58496561609, 58675242378, 58853203639, 59030445391, 59206967634,
  59382770367, 59557853590, 59732217302, 59905861502, 60078786190, 60250991366, 60422477029, 60593243178, 60763289813, 60932616933,
  61101224538, 61269112628, 61436281202, 61602730259, 61768459800, 61933469823, 62097760329, 62261331317, 62424182787, 62586314739,
  62747727172, 62908420087, 63068393483, 63227647360, 63386181719, 63543996559, 63701091880, 63857467682, 64013123966, 64168060732,
  64322277980, 64475775710, 64628553922, 64780612618, 64931951797, 65082571460, 65232471608, 65381652241, 65530113360, 65677854966,
  65824877059, 65971179641, 66116762712, 66261626274, 66405770327, 66549194872, 66691899911, 66833885445, 66975151475, 67115698002,
  67255525028, 67394632554, 67533020581, 67670689111, 67807638145, 67943867685, 68079377732, 68214168288, 68348239354, 68481590932,
  68614223024, 68746135631, 68877328754, 69007802395, 69137556556, 69266591238, 69394906442, 69522502170, 69649378423, 69775535202,
  69900972508, 70025690342, 70149688706, 70272967600, 70395527024, 70517366980, 70638487467, 70758888486, 70878570037, 70997532119,
  71115774733, 71233297878, 71350101553, 71466185758, 71581550491, 71696195752, 71810121539, 71923327851, 72035814686, 72147582043,
  72258629919, 72368958313, 72478567222, 72587456645, 72695626578, 72803077019, 72909807966, 73015819416, 73121111365, 73225683811,
  73329536751, 73432670182, 73535084101, 73636778504, 73737753388, 73838008750, 73937544587, 74036360895, 74134457672, 74231834913,
  74328492616, 74424430777, 74519649393, 74614148461, 74707927978, 74800987941, 74893328348, 74984949195, 75075850480, 75166032200,
  75255494352, 75344236935, 75432259946, 75519563384, 75606147246, 75692011531, 75777156238, 75861581365, 75945286911, 76028272876,
  76110539259, 76192086059, 76272913277, 76353020912, 76432408966, 76511077438, 76589026330, 76666255643, 76742765378, 76818555537,
  76893626122, 76967977135, 77041608579, 77114520456, 77186712770, 77258185524, 77328938722, 77398972368, 77468286466, 77536881020,
  77604756035, 77671911516, 77738347469, 77804063899, 77869060812, 77933338214, 77996896111, 78059734510, 78121853417, 78183252839,
  78243932784, 78303893259, 78363134271, 78421655827, 78479457936, 78536540605, 78592903842, 78648547655, 78703472053, 78757677043,
  78811162633, 78863928832, 78915975647, 78967303087, 79017911159, 79067799871, 79116969231, 79165419246, 79213149923, 79260161269,
  79306453291, 79352025994, 79396879385, 79441013469, 79484428251, 79527123735, 79569099926, 79610356826, 79650894438, 79690712763,
  79729811802, 79768191555, 79805852021, 79842793198, 79879015083, 79914517671, 79949300957, 79983364934, 80016709592, 80049334922,
  80081240912, 80112427547, 80142894813, 80172642694, 80201671172, 80229980228, 80257569842, 80284439995, 80310590666, 80336021833,
  80360733474, 80384725567, 80407998090, 80430551020, 80452384335, 80473498012, 80493892029, 80513566365, 80532520998, 80550755906,
  80568271069, 80585066467, 80601142081, 80616497892, 80631133882, 80645050035, 80658246334, 80670722765, 80682479313, 80693515965,
  80703832710, 80713429536, 80722306435, 80730463398, 80737900418, 80744617489, 80750614607, 80755891768, 80760448971, 80764286216,
  80767403504, 80769800837, 80771478220, 80772435658, 80772673158, 80772190729, 80770988381, 80769066126, 80766423977, 80763061948,
  80758980056, 80754178318, 80748656754, 80742415384, 80735454229, 80727773313, 80719372661, 80710252298, 80700412252, 80689852551,
  80678573224, 80666574302, 80653855816, 80640417799, 80626260285, 80611383308, 80595786903, 80579471106, 80562435955, 80544681486,
  80526207738, 80507014750, 80487102560, 80466471208, 80445120733, 80423051176, 80400262576, 80376754973, 80352528407, 80327582918,
  80301918545, 80275535326, 80248433301, 80220612507, 80192072981, 80162814759, 80132837877, 80102142368, 80070728266, 80038595602,
  80005744406, 79972174707, 79937886531, 79902879902, 79867154843, 79830711374, 79793549513, 79755669275, 79717070672, 79677753713,
  79637718404, 79596964748, 79555492744, 79513302387, 79470393667, 79426766572, 79382421084, 79337357180, 79291574832, 79245074008,
  79197854668, 79149916768, 79101260256, 79051885075, 79001791160, 78950978439, 78899446832, 78847196250, 78794226597, 78740537766,
  78686129642, 78631002098, 78575154996, 78518588188, 78461301513, 78403294796, 78344567848, 78285120465, 78224952427, 78164063496,
  78102453451, 78040122090, 77977069229, 77913294699, 77848798348, 77783580039, 77717639657, 77650977096, 77583592265, 77515485088,
  77446655502, 77377103460, 77306828926, 77235831877, 77164112304, 77091670209, 77018505606, 76944618519, 76870008985, 76794677050,
  76718622771, 76641846215, 76564347457, 76486126582, 76407183684, 76327518865, 76247132235, 76166023912, 76084194020, 76001642691,
  75918370063, 75834376281, 75749661495, 75664225862, 75578069542, 75491192701, 75403595509, 75315278140, 75226240772, 75136483587,
  75046006775, 74954810537, 74862895077, 74770260599, 74676907310, 74582835414, 74488045119, 74392536630, 74296310152, 74199365895,
  74101704067, 74003324874, 73904228520, 73804415205, 73703885127, 73602638480, 73500675456, 73397996242, 73294601022, 73190489973,
  73085663269, 72980121077, 72873863560, 72766890875, 72659203171, 72550800594, 72441683283, 72331851369, 72221304975, 72110044214,
  71998069191, 71885380000, 71771976727, 71657859446, 71543028220, 71427483100, 71311224126, 71194251326, 71076564714, 70958164291,
  70839050045, 70719221950, 70598679964, 70477424028, 70355454069, 70232769995, 70109371697, 69985259048, 69860431902, 69734890093,
  69608633436, 69481661723, 69353974725, 69225572190, 69096453843, 68966619384, 68836068487, 68704800800, 68572815944, 68440113510,
  68306693061, 68172554128, 68037696212, 67902118778, 67765821257, 67628803043, 67491063491, 67352601917, 67213417593, 67073509749,
  66932877567, 66791520182, 66649436678, 66506626083, 66363087368, 66218819445, 66073821160, 65928091290, 65781628539, 65634431533,
  65486498813, 65337828827, 65188419925, 65038270345, 64887378206, 64735741490, 64583358029, 64430225478, 64276341282, 64121707564,
  63966326492, 63810200115, 63653330318, 63495719034, 63337368159, 63178280272, 63018456592, 62857898944, 62696609119, 62534588868,
  62371839906, 62208363910, 62044162520, 61879237339, 61713589887, 61547221692, 61380134244, 61212328995, 61043807360, 60874570716,
  60704620354, 60533957574, 60362583639, 60190499774, 60017707164, 59844206906, 59670000108, 59495087839, 59319471129, 59143150968,
  58966128307, 58788404057, 58609979087, 58430854175, 58251030110, 58070507640, 57889287474, 57707370277, 57524756672, 57341447917,
  57157445785, 56972750640, 56787362919, 56601282897, 56414510807, 56227046954, 56038891479, 55850044477, 55660506728, 55470278228,
  55279358925, 55087748719, 54895447462, 54702454956, 54508770954, 54314395288, 54119327608, 53923567511, 53727114540, 53529968323,
  53332128294, 53133593832, 52934364401, 52734439264, 52533818067, 52332500098, 52130484434, 51927770090, 51724356016, 51520241098,
  51315424315, 51109904418, 50903680086, 50696749929, 50489112484, 50280766385, 50071710016, 49861941681, 49651459605, 49440262192,
  49228347635, 49015713639, 48802358236, 48588279272, 48373474323, 48157941183, 47941677199, 47724680012, 47506946709, 47288474562,
  47069260642, 46849301883, 46628595121, 46407137028, 46184924107, 45961952742, 45738219163, 45513719440, 45288449491, 45062405018,
  44835581723, 44607974918, 44379579704, 44150390962, 43920403338, 43689611225, 43458008754, 43225589765, 42992347796, 42758276056,
  42523367487, 42287614533, 42051009219, 41813543118, 41575207301, 41335992287, 41095887988, 40854883636, 40612967733, 40370127861,
  40126350613, 39881621440, 39635924444, 39389242139, 39141555084, 38892841435, 38643076281, 38392229926, 38140907922, 37889118192,
  37636847357, 37384076433, 37130813361, 36877055260, 36622892826, 36368151758, 36112912343, 35857171568, 35600926381, 35344173687,
  35086910347, 34829133179, 34570838958, 34312018508, 34052674417, 33792803317, 33532401790, 33271466369, 33009993535, 32747973525,
  32485408912, 32222296015, 31958631108, 31694410383, 31429623517, 31164273071, 30898355079, 30631865487, 30364800186, 30097155001,
  29828925688, 29560107932, 29290690418, 29020675619, 28750058997, 28478835933, 28207001727, 27934551598, 27661568452, 27388120667,
  27114026905, 26839296778, 26563910007, 26287861092, 26011159820, 25733785102, 25455731146, 25177087068, 24897751676, 24617718789,
  24336982131, 24055535264, 23773371633, 23490484561, 23206884345, 22922546822, 22637464871, 22351631176, 22065056292, 21777714539,
  21489598126, 21200717762, 20911046509, 20620633560, 20329432056, 20037413741, 19744569610, 19450890385, 19156366570, 18861009275,
  18564787589, 18267691230, 17969709658, 17670831992, 17371069544, 17070388300, 16768776403, 16466221665, 16162745828, 15858319742,
  15552878024, 15246461222, 14939042864, 14630585835, 14321115994, 14010573181, 13698992820, 13386300516, 13072517470, 12757614890,
  12441571953, 12124372750, 11805993006, 11486407245, 11165596570, 10843537346, 10520205073, 10195576027, 9869617897, 9542326647,
  9213646946, 8883546965, 8551993146, 8218949755, 7884378597, 7548239892, 7210490086, 6871083752, 6529971552, 6187112040,
  5842433352, 5495873690, 5147366025, 4796836836, 4444205432, 4089383389, 3732272145, 3372766140, 3010734279, 2646035597,
  2278507992, 1907961878, 1534174735, 1156874901, 775730599, 390321362, 0]

private def eVec130 : List Nat :=
[0, 4122050, 8240089, 12354072, 16463958, 20569705, 24671271, 28768613, 32861689, 36950458,
  41034878, 45114907, 49190503, 53261625, 57328231, 61390281, 65447732, 69500544, 73548676, 77592086,
  81630734, 85664579, 89693580, 93717696, 97736887, 101751113, 105760334, 109764508, 113763596, 117757558,
  121746354, 125729943, 129708287, 133681346, 137649080, 141611449, 145568414, 149519936, 153465976, 157406495,
  161341454, 165270813, 169194534, 173112579, 177024908, 180931484, 184832268, 188727221, 192616307, 196499485,
  200376719, 204247971, 208113203, 211972377, 215825456, 219672402, 223513178, 227347747, 231176072, 234998115,
  238813840, 242623209, 246426187, 250222737, 254012822, 257796405, 261573451, 265343924, 269107786, 272865003,
  276615539, 280359357, 284096423, 287826700, 291550154, 295266749, 298976449, 302679221, 306375028, 310063836,
  313745611, 317420317, 321087920, 324748387, 328401682, 332047771, 335686620, 339318196, 342942465, 346559393,
  350168946, 353771090, 357365794, 360953022, 364532743, 368104923, 371669529, 375226528, 378775889, 382317577,
  385851562, 389377810, 392896289, 396406968, 399909814, 403404796, 406891881, 410371039, 413842237, 417305445,
  420760631, 424207764, 427646813, 431077748, 434500537, 437915149, 441321555, 444719724, 448109625, 451491229,
  454864506, 458229425, 461585957, 464934072, 468273741, 471604934, 474927622, 478241775, 481547366, 484844364,
  488132741, 491412469, 494683519, 497945862, 501199470, 504444316, 507680370, 510907605, 514125994, 517335508,
  520536121, 523727804, 526910530, 530084273, 533249005, 536404699, 539551329, 542688868, 545817289, 548936567,
  552046674, 555147584, 558239273, 561321713, 564394879, 567458746, 570513288, 573558479, 576594295, 579620710,
  582637699, 585645238, 588643301, 591631865, 594610904, 597580395, 600540313, 603490634, 606431335, 609362391,
  612283779, 615195475, 618097456, 620989699, 623872181, 626744877, 629607767, 632460826, 635304033, 638137364,
  640960799, 643774313, 646577885, 649371494, 652155117, 654928734, 657692321, 660445858, 663189324, 665922697,
  668645957, 671359082, 674062052, 676754846, 679437444, 682109825, 684771970, 687423857, 690065468, 692696782,
  695317780, 697928442, 700528749, 703118682, 705698221, 708267347, 710826042, 713374287, 715912062, 718439351,
  720956135, 723462394, 725958112, 728443270, 730917851, 733381837, 735835210, 738277953, 740710049, 743131481,
  745542232, 747942285, 750331623, 752710230, 755078089, 757435185, 759781500, 762117019, 764441727, 766755606,
  769058643, 771350821, 773632125, 775902539, 778162050, 780410641, 782648299, 784875008, 787090754, 789295522,
  791489299, 793672071, 795843823, 798004541, 800154213, 802292823, 804420360, 806536810, 808642159, 810736395,
  812819505, 814891476, 816952295, 819001951, 821040430, 823067721, 825083812, 827088690, 829082345, 831064764,
  833035936, 834995850, 836944494, 838881857, 840807929, 842722699, 844626156, 846518289, 848399089, 850268545,
  852126646, 853973384, 855808747, 857632728, 859445315, 861246499, 863036272, 864814624, 866581546, 868337029,
  870081065, 871813645, 873534761, 875244404, 876942566, 878629239, 880304415, 881968086, 883620246, 885260885,
  886889998, 888507576, 890113613, 891708102, 893291036, 894862408, 896422211, 897970440, 899507088, 901032149,
  902545617, 904047486, 905537751, 907016405, 908483444, 909938862, 911382653, 912814814, 914235338, 915644221,
  917041459, 918427047, 919800981, 921163256, 922513868, 923852814, 925180089, 926495690, 927799613, 929091854,
  930372412, 931641281, 932898460, 934143946, 935377734, 936599824, 937810213, 939008897, 940195876, 941371146,
  942534706, 943686554, 944826689, 945955108, 947071811, 948176796, 949270061, 950351607, 951421431, 952479534,
  953525914, 954560572, 955583506, 956594716, 957594203, 958581967, 959558007, 960522324, 961474918, 962415790,
  963344941, 964262372, 965168082, 966062075, 966944350, 967814909, 968673754, 969520885, 970356306, 971180018,
  971992023, 972792322, 973580919, 974357816, 975123015, 975876519, 976618330, 977348452, 978066888, 978773641,
  979468714, 980152111, 980823835, 981483890, 982132279, 982769008, 983394079, 984007498, 984609267, 985199393,
  985777879, 986344731, 986899952, 987443549, 987975526, 988495888, 989004641, 989501790, 989987341, 990461300,
  990923672, 991374464, 991813682, 992241331, 992657418, 993061950, 993454934, 993836375, 994206281, 994564659,
  994911516, 995246860, 995570696, 995883034, 996183880, 996473242, 996751129, 997017547, 997272506, 997516012,
  997748075, 997968704, 998177905, 998375689, 998562063, 998737037, 998900620, 999052821, 999193648, 999323112,
  999441222, 999547987, 999643418, 999727523, 999800313, 999861797, 999911987, 999950891, 999978522, 999994888,
  1000000000, 999993870, 999976507, 999947924, 999908130, 999857137, 999794956, 999721599, 999637077, 999541402,
  999434585, 999316637, 999187572, 999047401, 998896136, 998733790, 998560374, 998375902, 998180386, 997973838,
  997756272, 997527701, 997288137, 997037594, 996776085, 996503624, 996220224, 995925899, 995620663, 995304529,
  994977512, 994639626, 994290884, 993931302, 993560894, 993179674, 992787658, 992384860, 991971294, 991546977,
  991111923, 990666148, 990209666, 989742494, 989264647, 988776141, 988276992, 987767215, 987246828, 986715845,
  986174283, 985622159, 985059489, 984486290, 983902579, 983308372, 982703686, 982088538, 981462946, 980826927,
  980180497, 979523675, 978856479, 978178925, 977491031, 976792816, 976084297, 975365493, 974636421, 973897100,
  973147548, 972387783, 971617824, 970837691, 970047400, 969246972, 968436425, 967615778, 966785050, 965944261,
  965093429, 964232574, 963361716, 962480873, 961590066, 960689314, 959778637, 958858055, 957927587, 956987255,
  956037077, 955077073, 954107266, 953127673, 952138317, 951139217, 950130393, 949111868, 948083660, 947045792,
  945998283, 944941155, 943874428, 942798124, 941712264, 940616869, 939511960, 938397559, 937273686, 936140364,
  934997613, 933845456, 932683913, 931513007, 930332759, 929143191, 927944325, 926736182, 925518785, 924292156,
  923056317, 921811289, 920557095, 919293757, 918021297, 916739738, 915449102, 914149412, 912840689, 911522956,
  910196236, 908860552, 907515926, 906162383, 904799945, 903428635, 902048478, 900659498, 899261718, 897855163,
  896439856, 895015823, 893583088, 892141676, 890691611, 889232919, 887765625, 886289754, 884805331, 883312382,
  881810933, 880301009, 878782636, 877255840, 875720648, 874177084, 872625176, 871064949, 869496431, 867919647,
  866334625, 864741390, 863139970, 861530392, 859912682, 858286867, 856652974, 855011031, 853361064, 851703101,
  850037169, 848363295, 846681507, 844991832, 843294298, 841588931, 839875760, 838154812, 836426115, 834689696,
  832945584, 831193805, 829434388, 827667360, 825892750, 824110584, 822320891, 820523699, 818719036, 816906929,
  815087406, 813260496, 811426226, 809584624, 807735718, 805879536, 804016106, 802145456, 800267614, 798382608,
  796490466, 794591215, 792684884, 790771500, 788851092, 786923688, 784989314, 783048000, 781099773, 779144660,
  777182690, 775213890, 773238289, 771255913, 769266791, 767270951, 765268419, 763259224, 761243393, 759220955,
  757191935, 755156363, 753114264, 751065668, 749010601, 746949091, 744881164, 742806849, 740726172, 738639161,
  736545843, 734446245, 732340394, 730228318, 728110042, 725985595, 723855002, 721718292, 719575490, 717426623,
  715271719, 713110804, 710943903, 708771045, 706592255, 704407560, 702216987, 700020560, 697818308, 695610255,
  693396429, 691176855, 688951559, 686720568, 684483906, 682241601, 679993678, 677740161, 675481079, 673216472,
  670946383, 668670855, 666389930, 664103649, 661812053, 659515183, 657213079, 654905783, 652593333, 650275770,
  647953133, 645625461, 643292792, 640955165, 638612619, 636265190, 633912917, 631555837, 629193987, 626827403,
  624456122, 622080180, 619699613, 617314457, 614924746, 612530516, 610131802, 607728638, 605321058, 602909096,
  600492786, 598072162, 595647256, 593218102, 590784732, 588347179, 585905475, 583459651, 581009740, 578555773,
  576097781, 573635795, 571169845, 568699963, 566226179, 563748522, 561267022, 558781709, 556292613, 553799762,
  551303185, 548802910, 546298968, 543791384, 541280188, 538765408, 536247070, 533725203, 531199833, 528670988,
  526138693, 523602976, 521063863, 518521380, 515975554, 513426408, 510873970, 508318265, 505759317, 503197152,
  500631795, 498063269, 495491600, 492916811, 490338926, 487757970, 485173966, 482586937, 479996907, 477403899,
  474807935, 472209039, 469607232, 467002538, 464394979, 461784576, 459171351, 456555327, 453936524, 451314964,
  448690669, 446063659, 443433955, 440801578, 438166549, 435528887, 432888614, 430245749, 427600311, 424952322,
  422301801, 419648766, 416993238, 414335236, 411674778, 409011883, 406346571, 403678860, 401008768, 398336313,
  395661514, 392984389, 390304956, 387623232, 384939236, 382252984, 379564493, 376873782, 374180867, 371485765,
  368788494, 366089068, 363387507, 360683824, 357978038, 355270164, 352560218, 349848217, 347136216, 344424215,
  341712214, 339000213, 336288212, 333576211, 330864210, 328152209, 325440208, 322728207, 320016206, 317304205,
  314592204, 311880203, 309168202, 306456201, 303744200, 301032199, 298320198, 295608197, 292896196, 290184195,
  287472194, 284760193, 282048192, 279336191, 276624190, 273912189, 271200188, 268488187, 265776186, 263064185,
  260352184, 257640183, 254928182, 252216181, 249504180, 246792179, 244080178, 241368177, 238656176, 235944174,
  233232172, 230520170, 227808168, 225096166, 222384164, 219672162, 216960160, 214248158, 211536156, 208824154,
  206112152, 203400150, 200688148, 197976146, 195264144, 192552142, 189840140, 187128138, 184416136, 181704134,
  178992132, 176280130, 173568128, 170856126, 168144124, 165432122, 162720120, 160008118, 157296116, 154584114,
  151872112, 149160110, 146448108, 143736106, 141024104, 138312102, 135600100, 132888098, 130176096, 127464094,
  124752092, 122040090, 119328088, 116616086, 113904084, 111192082, 108480080, 105768078, 103056076, 100344074,
  97632072, 94920070, 92208068, 89496066, 86784064, 84072062, 81360060, 78648058, 75936056, 73224054,
  70512052, 67800050, 65088048, 62376046, 59664044, 56952042, 54240040, 51528038, 48816036, 46104034,
  43392032, 40680030, 37968028, 35256026, 32544024, 29832022, 27120020, 24408018, 21696016, 18984014,
  16272012, 13560010, 10848008, 8136006, 5424004, 2712002, 0]

private def u130 : List Nat :=
[0, 340569284, 680419062, 1019549335, 1357960103, 1695651365, 2032623122, 2368875374, 2704408121, 3039221363,
  3373315100, 3706689332, 4039344058, 4371279279, 4702494995, 5032991206, 5362767911, 5691825111, 6020162806, 6347780995,
  6674679679, 7000858858, 7326318531, 7651058699, 7975079361, 8298380518, 8620962170, 8942824316, 9263966957, 9584390092,
  9904093722, 10223077846, 10541342465, 10858887578, 11175713186, 11491819288, 11807205885, 12121872976, 12435820562, 12749048642,
  13061557217, 13373346286, 13684415850, 13994765908, 14304396461, 14613307508, 14921499050, 15228971087, 15535723618, 15841756644,
  16147070164, 16451664179, 16755538689, 17058693694, 17361129193, 17662845187, 17963841676, 18264118660, 18563676139, 18862514113,
  19160632582, 19458031546, 19754711005, 20050670959, 20345911408, 20640432352, 20934233792, 21227315727, 21519678157, 21811321083,
  22102244504, 22392448421, 22681932833, 22970697741, 23258743144, 23546069043, 23832675438, 24118562328, 24403729714, 24688177596,
  24971905974, 25254914847, 25537204216, 25818774081, 26099624442, 26379755299, 26659166652, 26937858501, 27215830846, 27493083687,
  27769617023, 28045430855, 28320525183, 28594900007, 28868555327, 29141491143, 29413707455, 29685204263, 29955981566, 30226039365,
  30495377660, 30763996451, 31031895737, 31299075519, 31565535796, 31831276569, 32096297837, 32360599601, 32624181860, 32887044614,
  33149187863, 33410611607, 33671315846, 33931300580, 34190565809, 34449111533, 34706937751, 34964044464, 35220431671, 35476099372,
  35731047568, 35985276258, 36238785442, 36491575120, 36743645292, 36994995957, 37245627116, 37495538769, 37744730915, 37993203554,
  38240956687, 38487990313, 38734304432, 38979899044, 39224774149, 39468929747, 39712365838, 39955082421, 40197079497, 40438357066,
  40678915127, 40918753681, 41157872727, 41396272266, 41633952297, 41870912821, 42107153837, 42342675346, 42577477347, 42811559841,
  43044922827, 43277566306, 43509490278, 43740694742, 43971179699, 44200945149, 44429991092, 44658317528, 44885924457, 45112811880,
  45338979796, 45564428206, 45789157110, 46013166508, 46236456400, 46459026786, 46680877667, 46902009043, 47122420914, 47342113280,
  47561086142, 47779339499, 47996873352, 48213687701, 48429782547, 48645157890, 48859813730, 49073750067, 49286966902, 49499464234,
  49711242064, 49922300393, 50132639220, 50342258546, 50551158371, 50759338696, 50966799520, 51173540844, 51379562668, 51584864992,
  51789447816, 51993311140, 52196454965, 52398879291, 52600584117, 52801569444, 53001835272, 53201381601, 53400208431, 53598315762,
  53795703594, 53992371927, 54188320760, 54383550094, 54578059928, 54771850263, 54964921098, 55157272433, 55348904268, 55539816602,
  55730009436, 55919482769, 56108236600, 56296270930, 56483585758, 56670181083, 56856056906, 57041213225, 57225650041, 57409367353,
  57592365160, 57774643462, 57956202259, 58137041549, 58317161333, 58496561610, 58675242379, 58853203640, 59030445392, 59206967635,
  59382770368, 59557853591, 59732217303, 59905861503, 60078786191, 60250991367, 60422477030, 60593243179, 60763289814, 60932616934,
  61101224539, 61269112629, 61436281203, 61602730260, 61768459801, 61933469824, 62097760330, 62261331318, 62424182788, 62586314740,
  62747727173, 62908420088, 63068393484, 63227647361, 63386181720, 63543996560, 63701091881, 63857467683, 64013123967, 64168060733,
  64322277981, 64475775711, 64628553923, 64780612619, 64931951798, 65082571461, 65232471609, 65381652242, 65530113361, 65677854967,
  65824877060, 65971179642, 66116762713, 66261626275, 66405770328, 66549194873, 66691899912, 66833885446, 66975151476, 67115698003,
  67255525029, 67394632555, 67533020582, 67670689112, 67807638146, 67943867686, 68079377733, 68214168289, 68348239355, 68481590933,
  68614223025, 68746135632, 68877328755, 69007802396, 69137556557, 69266591239, 69394906443, 69522502171, 69649378424, 69775535203,
  69900972509, 70025690343, 70149688707, 70272967601, 70395527025, 70517366981, 70638487468, 70758888487, 70878570038, 70997532120,
  71115774734, 71233297879, 71350101554, 71466185759, 71581550492, 71696195753, 71810121540, 71923327852, 72035814687, 72147582044,
  72258629920, 72368958314, 72478567223, 72587456646, 72695626579, 72803077020, 72909807967, 73015819417, 73121111366, 73225683812,
  73329536752, 73432670183, 73535084102, 73636778505, 73737753389, 73838008751, 73937544588, 74036360896, 74134457673, 74231834914,
  74328492617, 74424430778, 74519649394, 74614148462, 74707927979, 74800987942, 74893328349, 74984949196, 75075850481, 75166032201,
  75255494353, 75344236936, 75432259947, 75519563385, 75606147247, 75692011532, 75777156239, 75861581366, 75945286912, 76028272877,
  76110539260, 76192086060, 76272913278, 76353020913, 76432408967, 76511077439, 76589026331, 76666255644, 76742765379, 76818555538,
  76893626123, 76967977136, 77041608580, 77114520457, 77186712771, 77258185525, 77328938723, 77398972369, 77468286467, 77536881021,
  77604756036, 77671911517, 77738347470, 77804063900, 77869060813, 77933338215, 77996896112, 78059734511, 78121853418, 78183252840,
  78243932785, 78303893260, 78363134272, 78421655828, 78479457937, 78536540606, 78592903843, 78648547656, 78703472054, 78757677044,
  78811162634, 78863928833, 78915975648, 78967303088, 79017911160, 79067799872, 79116969232, 79165419247, 79213149924, 79260161270,
  79306453292, 79352025995, 79396879386, 79441013470, 79484428252, 79527123736, 79569099927, 79610356827, 79650894439, 79690712764,
  79729811803, 79768191556, 79805852022, 79842793199, 79879015084, 79914517672, 79949300958, 79983364935, 80016709593, 80049334923,
  80081240913, 80112427548, 80142894814, 80172642695, 80201671173, 80229980229, 80257569843, 80284439996, 80310590667, 80336021834,
  80360733475, 80384725568, 80407998091, 80430551021, 80452384336, 80473498013, 80493892030, 80513566366, 80532520999, 80550755907,
  80568271070, 80585066468, 80601142082, 80616497893, 80631133883, 80645050036, 80658246335, 80670722766, 80682479314, 80693515966,
  80703832711, 80713429537, 80722306436, 80730463399, 80737900419, 80744617490, 80750614608, 80755891769, 80760448972, 80764286217,
  80767403505, 80769800838, 80771478221, 80772435659, 80772673159, 80772190730, 80770988382, 80769066127, 80766423978, 80763061949,
  80758980057, 80754178319, 80748656755, 80742415385, 80735454230, 80727773314, 80719372662, 80710252299, 80700412253, 80689852552,
  80678573225, 80666574303, 80653855817, 80640417800, 80626260286, 80611383309, 80595786904, 80579471107, 80562435956, 80544681487,
  80526207739, 80507014751, 80487102561, 80466471209, 80445120734, 80423051177, 80400262577, 80376754974, 80352528408, 80327582919,
  80301918546, 80275535327, 80248433302, 80220612508, 80192072982, 80162814760, 80132837878, 80102142369, 80070728267, 80038595603,
  80005744407, 79972174708, 79937886532, 79902879903, 79867154844, 79830711375, 79793549514, 79755669276, 79717070673, 79677753714,
  79637718405, 79596964749, 79555492745, 79513302388, 79470393668, 79426766573, 79382421085, 79337357181, 79291574833, 79245074009,
  79197854669, 79149916769, 79101260257, 79051885076, 79001791161, 78950978440, 78899446833, 78847196251, 78794226598, 78740537767,
  78686129643, 78631002099, 78575154997, 78518588189, 78461301514, 78403294797, 78344567849, 78285120466, 78224952428, 78164063497,
  78102453452, 78040122091, 77977069230, 77913294700, 77848798349, 77783580040, 77717639658, 77650977097, 77583592266, 77515485089,
  77446655503, 77377103461, 77306828927, 77235831878, 77164112305, 77091670210, 77018505607, 76944618520, 76870008986, 76794677051,
  76718622772, 76641846216, 76564347458, 76486126583, 76407183685, 76327518866, 76247132236, 76166023913, 76084194021, 76001642692,
  75918370064, 75834376282, 75749661496, 75664225863, 75578069543, 75491192702, 75403595510, 75315278141, 75226240773, 75136483588,
  75046006776, 74954810538, 74862895078, 74770260600, 74676907311, 74582835415, 74488045120, 74392536631, 74296310153, 74199365896,
  74101704068, 74003324875, 73904228521, 73804415206, 73703885128, 73602638481, 73500675457, 73397996243, 73294601023, 73190489974,
  73085663270, 72980121078, 72873863561, 72766890876, 72659203172, 72550800595, 72441683284, 72331851370, 72221304976, 72110044215,
  71998069192, 71885380001, 71771976728, 71657859447, 71543028221, 71427483101, 71311224127, 71194251327, 71076564715, 70958164292,
  70839050046, 70719221951, 70598679965, 70477424029, 70355454070, 70232769996, 70109371698, 69985259049, 69860431903, 69734890094,
  69608633437, 69481661724, 69353974726, 69225572191, 69096453844, 68966619385, 68836068488, 68704800801, 68572815945, 68440113511,
  68306693062, 68172554129, 68037696213, 67902118779, 67765821258, 67628803044, 67491063492, 67352601918, 67213417594, 67073509750,
  66932877568, 66791520183, 66649436679, 66506626084, 66363087369, 66218819446, 66073821161, 65928091291, 65781628540, 65634431534,
  65486498814, 65337828828, 65188419926, 65038270346, 64887378207, 64735741491, 64583358030, 64430225479, 64276341283, 64121707565,
  63966326493, 63810200116, 63653330319, 63495719035, 63337368160, 63178280273, 63018456593, 62857898945, 62696609120, 62534588869,
  62371839907, 62208363911, 62044162521, 61879237340, 61713589888, 61547221693, 61380134245, 61212328996, 61043807361, 60874570717,
  60704620355, 60533957575, 60362583640, 60190499775, 60017707165, 59844206907, 59670000109, 59495087840, 59319471130, 59143150969,
  58966128308, 58788404058, 58609979088, 58430854176, 58251030111, 58070507641, 57889287475, 57707370278, 57524756673, 57341447918,
  57157445786, 56972750641, 56787362920, 56601282898, 56414510808, 56227046955, 56038891480, 55850044478, 55660506729, 55470278229,
  55279358926, 55087748720, 54895447463, 54702454957, 54508770955, 54314395289, 54119327609, 53923567512, 53727114541, 53529968324,
  53332128295, 53133593833, 52934364402, 52734439265, 52533818068, 52332500099, 52130484435, 51927770091, 51724356017, 51520241099,
  51315424316, 51109904419, 50903680087, 50696749930, 50489112485, 50280766386, 50071710017, 49861941682, 49651459606, 49440262193,
  49228347636, 49015713640, 48802358237, 48588279273, 48373474324, 48157941184, 47941677200, 47724680013, 47506946710, 47288474563,
  47069260643, 46849301884, 46628595122, 46407137029, 46184924108, 45961952743, 45738219164, 45513719441, 45288449492, 45062405019,
  44835581724, 44607974919, 44379579705, 44150390963, 43920403339, 43689611226, 43458008755, 43225589766, 42992347797, 42758276057,
  42523367488, 42287614534, 42051009220, 41813543119, 41575207302, 41335992288, 41095887989, 40854883637, 40612967734, 40370127862,
  40126350614, 39881621441, 39635924445, 39389242140, 39141555085, 38892841436, 38643076282, 38392229927, 38140907923, 37889118193,
  37636847358, 37384076434, 37130813362, 36877055261, 36622892827, 36368151759, 36112912344, 35857171569, 35600926382, 35344173688,
  35086910348, 34829133180, 34570838959, 34312018509, 34052674418, 33792803318, 33532401791, 33271466370, 33009993536, 32747973526,
  32485408913, 32222296016, 31958631109, 31694410384, 31429623518, 31164273072, 30898355080, 30631865488, 30364800187, 30097155002,
  29828925689, 29560107933, 29290690419, 29020675620, 28750058998, 28478835934, 28207001728, 27934551599, 27661568453, 27388120668,
  27114026906, 26839296779, 26563910008, 26287861093, 26011159821, 25733785103, 25455731147, 25177087069, 24897751677, 24617718790,
  24336982132, 24055535265, 23773371634, 23490484562, 23206884346, 22922546823, 22637464872, 22351631177, 22065056293, 21777714540,
  21489598127, 21200717763, 20911046510, 20620633561, 20329432057, 20037413742, 19744569611, 19450890386, 19156366571, 18861009276,
  18564787590, 18267691231, 17969709659, 17670831993, 17371069545, 17070388301, 16768776404, 16466221666, 16162745829, 15858319743,
  15552878025, 15246461223, 14939042865, 14630585836, 14321115995, 14010573182, 13698992821, 13386300517, 13072517471, 12757614891,
  12441571954, 12124372751, 11805993007, 11486407246, 11165596571, 10843537347, 10520205074, 10195576028, 9869617898, 9542326648,
  9213646947, 8883546966, 8551993147, 8218949756, 7884378598, 7548239893, 7210490087, 6871083753, 6529971553, 6187112041,
  5842433353, 5495873691, 5147366026, 4796836837, 4444205433, 4089383390, 3732272146, 3372766141, 3010734280, 2646035598,
  2278507993, 1907961879, 1534174736, 1156874902, 775730600, 390321363, 0]

private def c169_out : List Nat :=
[0, 319020066, 637404197, 955152110, 1272263524, 1588738158, 1904575732, 2219775967, 2534338584, 2848263305,
  3161549853, 3474197951, 3786207323, 4097577694, 4408308789, 4718400335, 5027852058, 5336663686, 5644834948, 5952365572,
  6259255288, 6565503826, 6871110917, 7176076293, 7480399686, 7784080829, 8087119457, 8389515303, 8691268103, 8992377593,
  9292843509, 9592665589, 9891843571, 10190377193, 10488266195, 10785510316, 11082109298, 11378062882, 11673370810, 11968032825,
  12262048670, 12555418089, 12848140828, 13140216632, 13431645247, 13722426420, 14012559899, 14302045433, 14590882770, 14879071660,
  15166611853, 15453503100, 15739745154, 16025337766, 16310280690, 16594573680, 16878216490, 17161208875, 17443550591, 17725241394,
  18006281042, 18286669293, 18566405905, 18845490638, 19123923251, 19401703505, 19678831161, 19955305981, 20231127727, 20506296163,
  20780811053, 21054672161, 21327879253, 21600432094, 21872330451, 22143574091, 22414162782, 22684096292, 22953374390, 23221996847,
  23489963433, 23757273918, 24023928075, 24289925676, 24555266494, 24819950303, 25083976877, 25347345991, 25610057421, 25872110943,
  26133506334, 26394243371, 26654321833, 26913741498, 27172502146, 27430603557, 27688045511, 27944827790, 28200950176, 28456412452,
  28711214401, 28965355807, 29218836454, 29471656128, 29723814614, 29975311699, 30226147169, 30476320813, 30725832418, 30974681774,
  31222868670, 31470392897, 31717254245, 31963452506, 32208987471, 32453858934, 32698066688, 32941610526, 33184490244, 33426705636,
  33668256499, 33909142629, 34149363823, 34388919878, 34627810593, 34866035767, 35103595200, 35340488692, 35576716043, 35812277055,
  36047171531, 36281399273, 36514960084, 36747853768, 36980080130, 37211638975, 37442530109, 37672753338, 37902308470, 38131195312,
  38359413673, 38586963361, 38813844186, 39040055959, 39265598490, 39490471590, 39714675072, 39938208749, 40161072433, 40383265939,
  40604789081, 40825641674, 41045823534, 41265334478, 41484174322, 41702342884, 41919839983, 42136665437, 42352819065, 42568300688,
  42783110126, 42997247201, 43210711734, 43423503548, 43635622466, 43847068311, 44057840908, 44267940081, 44477365656, 44686117459,
  44894195316, 45101599055, 45308328503, 45514383488, 45719763840, 45924469387, 46128499960, 46331855389, 46534535505, 46736540140,
  46937869125, 47138522294, 47338499479, 47537800514, 47736425234, 47934373473, 48131645066, 48328239849, 48524157658, 48719398329,
  48913961700, 49107847608, 49301055891, 49493586387, 49685438936, 49876613377, 50067109549, 50256927293, 50446066450, 50634526861,
  50822308367, 51009410811, 51195834035, 51381577883, 51566642197, 51751026822, 51934731602, 52117756382, 52300101007, 52481765323,
  52662749176, 52843052413, 53022674881, 53201616428, 53379876901, 53557456149, 53734354022, 53910570369, 54086105040, 54260957885,
  54435128755, 54608617502, 54781423978, 54953548035, 55124989527, 55295748307, 55465824229, 55635217147, 55803926917, 55971953394,
  56139296434, 56305955894, 56471931632, 56637223505, 56801831371, 56965755089, 57128994519, 57291549520, 57453419953, 57614605679,
  57775106560, 57934922458, 58094053236, 58252498757, 58410258885, 58567333485, 58723722421, 58879425560, 59034442768, 59188773911,
  59342418857, 59495377474, 59647649631, 59799235197, 59950134042, 60100346037, 60249871052, 60398708959, 60546859630, 60694322938,
  60841098757, 60987186960, 61132587422, 61277300018, 61421324624, 61564661116, 61707309371, 61849269267, 61990540681, 62131123493,
  62271017581, 62410222825, 62548739105, 62686566303, 62823704299, 62960152975, 63095912214, 63230981899, 63365361913, 63499052140,
  63632052464, 63764362770, 63895982943, 64026912870, 64157152436, 64286701528, 64415560033, 64543727838, 64671204832, 64797990902,
  64924085937, 65049489826, 65174202457, 65298223721, 65421553507, 65544191705, 65666138205, 65787392897, 65907955672, 66027826421,
  66147005034, 66265491403, 66383285418, 66500386970, 66616795951, 66732512251, 66847535761, 66961866372, 67075503974, 67188448458,
  67300699714, 67412257631, 67523122099, 67633293007, 67742770244, 67851553698, 67959643257, 68067038808, 68173740240, 68279747440,
  68385060296, 68489678695, 68593602525, 68696831674, 68799366030, 68901205482, 69002349918, 69102799227, 69202553298, 69301612021,
  69399975286, 69497642984, 69594615006, 69690891243, 69786471588, 69881355933, 69975544173, 70069036201, 70161831912, 70253931202,
  70345333968, 70436040107, 70526049516, 70615362095, 70703977743, 70791896361, 70879117851, 70965642115, 71051469056, 71136598579,
  71221030589, 71304764992, 71387801695, 71470140607, 71551781636, 71632724693, 71712969689, 71792516537, 71871365150, 71949515442,
  72026967329, 72103720727, 72179775554, 72255131729, 72329789171, 72403747801, 72477007541, 72549568314, 72621430043, 72692592654,
  72763056072, 72832820223, 72901885036, 72970250439, 73037916361, 73104882733, 73171149486, 73236716551, 73301583862, 73365751353,
  73429218957, 73491986610, 73554054248, 73615421807, 73676089224, 73736056437, 73795323385, 73853890006, 73911756239, 73968922025,
  74025387303, 74081152014, 74136216098, 74190579497, 74244242152, 74297204004, 74349464995, 74401025067, 74451884161, 74502042218,
  74551499180, 74600254988, 74648309583, 74695662906, 74742314897, 74788265495, 74833514640, 74878062270, 74921908323, 74965052736,
  75007495445, 75049236385, 75090275491, 75130612695, 75170247929, 75209181124, 75247412208, 75284941108, 75321767750, 75357892058,
  75393313953, 75428033355, 75462050181, 75495364346, 75527975763, 75559884341, 75591089987, 75621592604, 75651392093, 75680488351,
  75708881272, 75736570744, 75763556653, 75789838880, 75815417300, 75840291785, 75864462200, 75887928405, 75910690253, 75932747592,
  75954100262, 75974748095, 75994690915, 76013928558, 76032460877, 76050287740, 76067409027, 76083824630, 76099534453, 76114538413,
  76128836436, 76142428462, 76155314441, 76167494333, 76178968110, 76189735755, 76199797259, 76209152626, 76217801868, 76225745007,
  76232982075, 76239513113, 76245338171, 76250457308, 76254870593, 76258578101, 76261579919, 76263876140, 76265466868, 76266352212,
  76266532291, 76266007230, 76264777162, 76262842227, 76260202572, 76256858350, 76252809722, 76248056854, 76242599920, 76236439098,
  76229574574, 76222006538, 76213735187, 76204760724, 76195083356, 76184703296, 76173620762, 76161835975, 76149349166, 76136160566,
  76122270411, 76107678940, 76092386398, 76076393033, 76059699097, 76042304845, 76024210536, 76005416431, 75985922795, 75965729896,
  75944838004, 75923247392, 75900958335, 75877971111, 75854286000, 75829903283, 75804823243, 75779046164, 75752572333, 75725402037,
  75697535565, 75668973206, 75639715250, 75609761987, 75579113709, 75547770708, 75515733274, 75483001699, 75449576274, 75415457290,
  75380645036, 75345139802, 75308941880, 75272051566, 75234469153, 75196194935, 75157229202, 75117572242, 75077224340, 75036185780,
  74994456843, 74952037808, 74908928953, 74865130550, 74820642870, 74775466179, 74729600738, 74683046804, 74635804631, 74587874467,
  74539256556, 74489951137, 74439958444, 74389278705, 74337912142, 74285858973, 74233119409, 74179693656, 74125581915, 74070784379,
  74015301234, 73959132659, 73902278826, 73844739898, 73786516031, 73727607372, 73668014059, 73607736221, 73546773980, 73485127446,
  73422796720, 73359781894, 73296083048, 73231700254, 73166633571, 73100883046, 73034448715, 72967330601, 72899528715, 72831043055,
  72761873606, 72692020338, 72621483208, 72550262157, 72478357111, 72405767981, 72332494660, 72258537026, 72183894939, 72108568239,
  72032556750, 71955860274, 71878478594, 71800411474, 71721658654, 71642219852, 71562094763, 71481283056, 71399784377, 71317598342,
  71234724542, 71151162537, 71066911857, 70981972000, 70896342432, 70810022581, 70723011839, 70635309559, 70546915051, 70457827581,
  70368046368, 70277570579, 70186399329, 70094531672, 70001966600, 69908703034, 69814739819, 69720075714, 69624709384, 69528639383,
  69431864131, 69334385497, 69236205691, 69137327073, 69037751430, 68937480526, 68836516081, 68734859818, 68632513439, 68529478624,
  68425757033, 68321350278, 68216259976, 68110487724, 68004035097, 67896903648, 67789094883, 67680610260, 67571451270, 67461619437,
  67351116154, 67239942765, 67128100705, 67015591358, 66902416117, 66788576493, 66674073778, 66558909213, 66443084047, 66326599565,
  66209456973, 66091657454, 65973202172, 65854092267, 65734328858, 65613913073, 65492846018, 65371128746, 65248762289, 65125747688,
  65002085962, 64877778170, 64752825286, 64627228166, 64500987708, 64374104788, 64246580812, 64118416148, 63989611636, 63860168093,
  63730086314, 63599367070, 63468011110, 63336019158, 63203391916, 63070130027, 62936234145, 62801704902, 62666542904, 62530748734,
  62394322950, 62257266049, 62119578541, 61981260911, 61842313618, 61702737097, 61562531719, 61421697868, 61280235901, 61138146151,
  60995428923, 60852084496, 60708113122, 60563515027, 60418290367, 60272439313, 60125962007, 59978858564, 59831129070, 59682773582,
  59533792648, 59384187216, 59233957156, 59083102395, 58931622742, 58779517973, 58626787924, 58473432306, 58319450799, 58164843612,
  58009610353, 57853750596, 57697263880, 57540149710, 57382407553, 57224036842, 57065037072, 56905407599, 56745147741, 56584256777,
  56422734051, 56260578760, 56097790059, 55934367172, 55770309168, 55605615412, 55440284996, 55274316850, 55107709857, 54940462852,
  54772574619, 54604044017, 54434869727, 54265050378, 54094584545, 53923470746, 53751707574, 53579293431, 53406226657, 53232505529,
  53058128464, 52883093715, 52707399158, 52531042923, 52354022993, 52176337143, 51997983314, 51818959105, 51639262336, 51458890401,
  51277840835, 51096111016, 50913698214, 50730599623, 50546812307, 50362333198, 50177159134, 49991286831, 49804712879, 49617433749,
  49429445740, 49240745150, 49051327969, 48861190024, 48670326968, 48478734266, 48286407184, 48093340781, 47899529887, 47704969092,
  47509652726, 47313574906, 47116729359, 46919109482, 46720708313, 46521518495, 46321532236, 46120741265, 45919136775, 45716709385,
  45513448989, 45309344704, 45104384749, 44898556283, 44691845217, 44484235924, 44275710887, 44066250160, 43855829706, 43645019711,
  43433880014, 43222437861, 43010598831, 42798361121, 42585718642, 42372673819, 42159224793, 41945369684, 41731106591, 41516429207,
  41301339983, 41085836958, 40869918151, 40653581560, 40436820639, 40219628759, 40002012962, 39783980375, 39565510387, 39346596139,
  39127254178, 38907477613, 38687268983, 38466649977, 38245584820, 38024066368, 37802097113, 37579684482, 37356816270, 37133490047,
  36909703345, 36685453686, 36460738550, 36235560492, 36009916962, 35783800207, 35557207571, 35330141642, 35102599732, 34874589760,
  34646098345, 34417106499, 34187622162, 33957642449, 33727258054, 33496294673, 33264832589, 33032868787, 32800400212, 32567423765,
  32333936305, 32099934647, 31865415562, 31630369871, 31394800159, 31158703054, 30922075135, 30684912932, 30447212921, 30208965336,
  29970172747, 29730831468, 29490937770, 29250487840, 29009471353, 28767890864, 28525742404, 28283021913, 28039725279, 27795848323,
  27551386796, 27306336378, 27060685750, 26814437380, 26567586725, 26320129161, 26072059983, 25823374404, 25574155325, 25324471119,
  25074140442, 24823172900, 24571548208, 24319260860, 24066320638, 23812706446, 23558412485, 23303527865, 23047951387, 22791676863,
  22534698010, 22277008383, 22018601419, 21759470433, 21499625714, 21239043092, 20977715436, 20715635422, 20452813596, 20189224269,
  19924859641, 19659730411, 19393809631, 19127146483, 18859694098, 18591424209, 18322327799, 18052395580, 17781618042, 17510006283,
  17237529379, 16964177035, 16689938696, 16414803468, 16138782647, 15861842203, 15583970264, 15305154624, 15025417008, 14744728247,
  14463022940, 14180341615, 13896657779, 13611934295, 13326197000, 13039385710, 12751535824, 12462572920, 12172518172, 11881342759,
  11589025828, 11295551436, 11000895276, 10705031835, 10407942177, 10109602627, 9809988643, 9509076453, 9206833697, 8903256286,
  8598288833, 8291899447, 7984054504, 7674718198, 7363852257, 7051416815, 6737368225, 6421660959, 6104245566, 5785080473,
  5464093676, 5141223219, 4816401894, 4489555975, 4160604536, 3829458876, 3496020108, 3160182282, 2821813825, 2480773175,
  2136897463, 1789996079, 1439845071, 1086170629, 728637393, 366817735, 0]

private def c170_m0 : List Nat :=
[0, 287123777, 573645398, 859564820, 1144882001, 1429596898, 1713709470, 1997219674, 2280127469, 2562432813,
  2844135665, 3125235983, 3405733726, 3685628853, 3964921322, 4243611093, 4521698124, 4799182375, 5076063806, 5352342376,
  5628018044, 5903090771, 6177560516, 6451427239, 6724690901, 6997351462, 7269408882, 7540863122, 7811714143, 8081961905,
  8351606370, 8620647498, 8889085251, 9156919591, 9424150479, 9690777877, 9956801746, 10222222049, 10487038748, 10751251805,
  11014861182, 11277866842, 11540268748, 11802066863, 12063261150, 12323851572, 12583838092, 12843220674, 13101999282, 13360173879,
  13617744430, 13874710898, 14131073248, 14386831445, 14641985453, 14896535236, 15150480760, 15403821990, 15656558891, 15908691428,
  16160219567, 16411143274, 16661462515, 16911177255, 17160287461, 17408793100, 17656694138, 17903990541, 18150682277, 18396769312,
  18642251614, 18887129150, 19131401887, 19375069793, 19618132836, 19860590984, 20102444205, 20343692468, 20584335740, 20824373991,
  21063807189, 21302635303, 21540858302, 21778476155, 22015488831, 22251896300, 22487698532, 22722895496, 22957487162, 23191473501,
  23424854482, 23657630075, 23889800251, 24121364981, 24352324235, 24582677984, 24812426199, 25041568850, 25270105909, 25498037347,
  25725363135, 25952083245, 26178197648, 26403706316, 26628609220, 26852906332, 27076597623, 27299683065, 27522162631, 27744036292,
  27965304020, 28185965787, 28406021566, 28625471328, 28844315046, 29062552692, 29280184239, 29497209659, 29713628924, 29929442007,
  30144648881, 30359249518, 30573243891, 30786631973, 30999413737, 31211589155, 31423158201, 31634120847, 31844477067, 32054226834,
  32263370121, 32471906902, 32679837150, 32887160839, 33093877942, 33299988433, 33505492286, 33710389474, 33914679972, 34118363754,
  34321440794, 34523911067, 34725774547, 34927031209, 35127681027, 35327723976, 35527160031, 35725989168, 35924211361, 36121826586,
  36318834819, 36515236035, 36711030210, 36906217321, 37100797343, 37294770253, 37488136027, 37680894642, 37873046075, 38064590303,
  38255527303, 38445857053, 38635579531, 38824694714, 39013202581, 39201103109, 39388396278, 39575082066, 39761160452, 39946631415,
  40131494934, 40315750989, 40499399560, 40682440628, 40864874172, 41046700173, 41227918612, 41408529470, 41588532729, 41767928370,
  41946716374, 42124896724, 42302469403, 42479434393, 42655791677, 42831541238, 43006683060, 43181217126, 43355143420, 43528461927,
  43701172632, 43873275519, 44044770573, 44215657780, 44385937125, 44555608595, 44724672176, 44893127854, 45060975617, 45228215451,
  45394847344, 45560871284, 45726287258, 45891095255, 46055295264, 46218887273, 46381871272, 46544247250, 46706015197, 46867175102,
  47027726956, 47187670750, 47347006474, 47505734120, 47663853678, 47821365141, 47978268500, 48134563747, 48290250874, 48445329874,
  48599800740, 48753663465, 48906918042, 49059564465, 49211602727, 49363032822, 49513854744, 49664068487, 49813674046, 49962671416,
  50111060591, 50258841566, 50406014336, 50552578896, 50698535241, 50843883367, 50988623270, 51132754945, 51276278387, 51419193593,
  51561500558, 51703199278, 51844289749, 51984771967, 52124645927, 52263911626, 52402569059, 52540618222, 52678059110, 52814891719,
  52951116045, 53086732082, 53221739826, 53356139272, 53489930414, 53623113248, 53755687767, 53887653965, 54019011836, 54149761374,
  54279902571, 54409435420, 54538359913, 54666676042, 54794383799, 54921483173, 55047974156, 55173856736, 55299130903, 55423796644,
  55547853947, 55671302799, 55794143186, 55916375093, 56037998505, 56159013407, 56279419783, 56399217616, 56518406891, 56636987590,
  56754959697, 56872323194, 56989078065, 57105224292, 57220761858, 57335690745, 57450010937, 57563722416, 57676825166, 57789319169,
  57901204409, 58012480870, 58123148536, 58233207391, 58342657419, 58451498606, 58559730937, 58667354398, 58774368975, 58880774655,
  58986571425, 59091759272, 59196338186, 59300308155, 59403669168, 59506421216, 59608564290, 59710098381, 59811023481, 59911339583,
  60011046681, 60110144769, 60208633842, 60306513895, 60403784926, 60500446931, 60596499909, 60691943858, 60786778778, 60881004670,
  60974621534, 61067629373, 61160028190, 61251817989, 61342998775, 61433570553, 61523533329, 61612887110, 61701631905, 61789767722,
  61877294572, 61964212464, 62050521410, 62136221423, 62221312515, 62305794701, 62389667995, 62472932413, 62555587971, 62637634686,
  62719072577, 62799901662, 62880121961, 62959733494, 63038736282, 63117130347, 63194915711, 63272092398, 63348660432, 63424619837,
  63499970639, 63574712863, 63648846537, 63722371687, 63795288342, 63867596530, 63939296281, 64010387624, 64080870590, 64150745209,
  64220011513, 64288669533, 64356719302, 64424160852, 64490994216, 64557219428, 64622836522, 64687845531, 64752246490, 64816039434,
  64879224397, 64941801414, 65003770519, 65065131748, 65125885136, 65186030718, 65245568529, 65304498604, 65362820977, 65420535683,
  65477642757, 65534142233, 65590034144, 65645318524, 65699995406, 65754064823, 65807526807, 65860381389, 65912628600, 65964268470,
  66015301029, 66065726306, 66115544328, 66164755122, 66213358714, 66261355129, 66308744390, 66355526520, 66401701540, 66447269470,
  66492230329, 66536584133, 66580330898, 66623470638, 66666003364, 66707929087, 66749247815, 66789959554, 66830064309, 66869562081,
  66908452870, 66946736673, 66984413484, 67021483296, 67057946098, 67093801877, 67129050615, 67163692293, 67197726888, 67231154374,
  67263974720, 67296187893, 67327793855, 67358792564, 67389183974, 67418968035, 67448144692, 67476713884, 67504675547, 67532029610,
  67558775997, 67584914626, 67610445409, 67635368251, 67659683051, 67683389699, 67706488079, 67728978066, 67750859526, 67772132315,
  67792796300, 67812851355, 67832297367, 67851134233, 67869361860, 67886980164, 67903989067, 67920388500, 67936178403, 67951358722,
  67965929412, 67979890434, 67993241758, 68005983359, 68018115221, 68029637334, 68040549694, 68050852304, 68060545173, 68069628317,
  68078101757, 68085965520, 68093219639, 68099864153, 68105899106, 68111324549, 68116140537, 68120347131, 68123944396, 68126932402,
  68129311224, 68131080942, 68132241638, 68132793400, 68132736319, 68132070490, 68130796013, 68128912990, 68126421527, 68123321734,
  68119613723, 68115297611, 68110373517, 68104841563, 68098701873, 68091954573, 68084599796, 68076637673, 68068068338, 68058891927,
  68049108578, 68038718431, 68027721626, 68016118307, 68003908618, 67991092704, 67977670712, 67963642789, 67949009084, 67933769746,
  67917924924, 67901474768, 67884419429, 67866759057, 67848493803, 67829623817, 67810149249, 67790070248, 67769386964, 67748099545,
  67726208139, 67703712893, 67680613953, 67656911463, 67632605566, 67607696404, 67582184116, 67556068841, 67529350715, 67502029872,
  67474106447, 67445580578, 67416452400, 67386722045, 67356389642, 67325455316, 67293919189, 67261781379, 67229042000, 67195701164,
  67161758981, 67127215554, 67092070982, 67056325359, 67019978774, 66983031311, 66945483049, 66907334061, 66868584414, 66829234170,
  66789283384, 66748732105, 66707580376, 66665828233, 66623475706, 66580522819, 66536969589, 66492816025, 66448062129, 66402707895,
  66356753308, 66310198345, 66263042974, 66215287154, 66166930835, 66117973957, 66068416451, 66018258238, 65967499228, 65916139320,
  65864178403, 65811616356, 65758453045, 65704688324, 65650322035, 65595354007, 65539784056, 65483611984, 65426837582, 65369460623,
  65311480868, 65252898061, 65193711932, 65133922194, 65073528544, 65012530661, 64950928207, 64888720825, 64825908140, 64762489756,
  64698465257, 64633834207, 64568596148, 64502750599, 64436297056, 64369234989, 64301563843, 64233283037, 64164391961, 64094889977,
  64024776415, 63954050575, 63882711722, 63810759087, 63738191862, 63665009202, 63591210219, 63516793980, 63441759507, 63366105770,
  63289831686, 63212936114, 63135417848, 63057275615, 62978508065, 62899113764, 62819091183, 62738438684, 62657154497, 62575240057,
  62492696780, 62409526425, 62325730902, 62241311554, 62156269705, 62070606636, 61984323634, 61897421969, 61809902891, 61721767632,
  61633017379, 61543653328, 61453676655, 61363088518, 61271890056, 61180082363, 61087666488, 60994643514, 60901014562, 60806780623,
  60711942642, 60616501657, 60520458658, 60423814644, 60326570738, 60228727843, 60130286817, 60031248526, 59931613876, 59831383694,
  59730558790, 59629139953, 59527127954, 59424523544, 59321327484, 59217540517, 59113163335, 59008196610, 58902641026, 58796497248,
  58689765982, 58582447851, 58474543365, 58366053075, 58256977513, 58147317742, 58037073792, 57926246166, 57814835346, 57702841794,
  57590265949, 57477108232, 57363369040, 57249048750, 57134147682, 57018666171, 56902604528, 56785963044, 56668741986, 56550941600,
  56432562073, 56313603606, 56194066377, 56073950540, 55953256228, 55831983510, 55710132471, 55587703172, 55464695650, 55341109917,
  55216945960, 55092203743, 54966883202, 54840984209, 54714506650, 54587450386, 54459815251, 54331601053, 54202807571, 54073435075,
  53943484235, 53812954651, 53681845980, 53550157763, 53417889511, 53285040796, 53151611068, 53017599746, 52883006776, 52747831510,
  52612073268, 52475731335, 52338804964, 52201293373, 52063195746, 51924511332, 51785239241, 51645378548, 51504928290, 51363887571,
  51222255350, 51080030546, 50937212146, 50793798986, 50649790198, 50505184644, 50359981024, 50214177995, 50067774166, 49920768099,
  49773158429, 49624943618, 49476122076, 49326692160, 49176652173, 49026000494, 48874735312, 48722854756, 48570356895, 48417239937,
  48263501928, 48109140542, 47954153705, 47798539199, 47642294600, 47485417651, 47327905755, 47169756537, 47010967198, 46851535082,
  46691457377, 46530731166, 46369353455, 46207321125, 46044630926, 45881279513, 45717263424, 45552579073, 45387222753, 45221190591,
  45054478711, 44887082935, 44718998921, 44550222156, 44380747942, 44210571384, 44039687381, 43868090605, 43695775493, 43522736221,
  43348966758, 43174460682, 42999211247, 42823211349, 42646453493, 42468929753, 42290631726, 42111550479, 41931676506, 41750999584,
  41569508718, 41387192019, 41204036547, 41020028120, 40835151030, 40649387687, 40462718091, 40275118172, 40087130452, 39898753191,
  39710046228, 39521036809, 39331630512, 39141825535, 38951615790, 38761003701, 38569987409, 38378565033, 38186734674, 37994490023,
  37801833532, 37608763241, 37415277167, 37221373309, 37027045122, 36832285975, 36637102912, 36441503059, 36245465804, 36048984290,
  35852075063, 35654731232, 35456955335, 35258769063, 35060136640, 34861050922, 34661514401, 34461534504, 34261099026, 34060205537,
  33858851569, 33657034644, 33454752242, 33252006917, 33048796121, 32845112100, 32640952198, 32436319003, 32231209826, 32025632588,
  31819573906, 31613014794, 31405963190, 31198416211, 30990464549, 30781933901, 30572904551, 30363373483, 30153337641, 29942793928,
  29731739202, 29520170278, 29308083927, 29095470970, 28882333992, 28668669620, 28454474435, 28239744965, 28024477687, 27808662836,
  27592302980, 27375394434, 27157933469, 26939916273, 26721332519, 26502184763, 26282469037, 26062181280, 25841317380, 25619873157,
  25397844364, 25175226680, 24952008785, 24728193149, 24503775228, 24278750398, 24053113954, 23826861109, 23600074764, 23372823292,
  23144925348, 22916390540, 22687198582, 22457343968, 22226836479, 21995655021, 21763793794, 21531341908, 21298198164, 21064356374,
  20829810255, 20594553362, 20358579132, 20121880879, 19884468894, 19646319005, 19407424083, 19167776803, 18927387711, 18686231118,
  18444299224, 18201602727, 17958114680, 17713884266, 17468864614, 17223027459, 16976363783, 16728864297, 16480519493, 16231340468,
  15981296297, 15730376686, 15478571081, 15225868586, 14972280498, 14717772787, 14462333581, 14205950675, 13948645793, 13690389766,
  13431117193, 13170868602, 12909617500, 12647326750, 12384022189, 12119643632, 11854226479, 11587696309, 11320074294, 11051331615,
  10781447417, 10510405759, 10238182333, 9964751626, 9690094702, 9414187886, 9137006635, 8858527179, 8578717157, 8297572480,
  8015037760, 7731081107, 7445668897, 7158765324, 6870332116, 6580329408, 6288713552, 5995439020, 5700456360, 5403724000,
  5105169937, 4804732213, 4502343622, 4197930436, 3891411731, 3582698805, 3271692771, 2958287678, 2642351955, 2323744039,
  2002301060, 1677832410, 1350114135, 1018872427, 683771925, 344385001, 0]

private def c170_out : List Nat :=
[0, 286483687, 572366035, 857647008, 1142326569, 1426404683, 1709881314, 1992756426, 2275029984, 2556701952,
  2837772295, 3118240977, 3398107963, 3677373217, 3956036705, 4234098392, 4511558243, 4788416223, 5064672298, 5340326433,
  5615378594, 5889828746, 6163676855, 6436922888, 6709566810, 6981608587, 7253048186, 7523885573, 7794120715, 8063753578,
  8332784129, 8601212335, 8869038163, 9136261580, 9402882553, 9668901050, 9934317038, 10199130485, 10463341359, 10726949628,
  10989955259, 11252358221, 11514158482, 11775356010, 12035950774, 12295942743, 12555331885, 12814118170, 13072301566, 13329882043,
  13586859570, 13843234117, 14099005653, 14354174148, 14608739572, 14862701895, 15116061088, 15368817120, 15620969962, 15872519585,
  16123465959, 16373809056, 16623548846, 16872685301, 17121218392, 17369148090, 17616474367, 17863197195, 18109316545, 18354832390,
  18599744702, 18844053453, 19087758616, 19330860163, 19573358067, 19815252300, 20056542836, 20297229648, 20537312709, 20776791993,
  21015667473, 21253939122, 21491606915, 21728670825, 21965130827, 22200986894, 22436239001, 22670887122, 22904931232, 23138371305,
  23371207316, 23603439240, 23835067052, 24066090727, 24296510240, 24526325566, 24755536680, 24984143558, 25212146176, 25439544509,
  25666338532, 25892528222, 26118113554, 26343094504, 26567471048, 26791243161, 27014410820, 27236974001, 27458932680, 27680286833,
  27901036436, 28121181466, 28340721899, 28559657711, 28777988878, 28995715377, 29212837184, 29429354276, 29645266629, 29860574219,
  30075277023, 30289375018, 30502868181, 30715756488, 30928039916, 31139718441, 31350792041, 31561260692, 31771124372, 31980383057,
  32189036724, 32397085351, 32604528914, 32811367391, 33017600759, 33223228996, 33428252079, 33632669985, 33836482692, 34039690178,
  34242292420, 34444289397, 34645681086, 34846467466, 35046648514, 35246224209, 35445194530, 35643559455, 35841318962, 36038473030,
  36235021639, 36430964767, 36626302393, 36821034497, 37015161058, 37208682055, 37401597469, 37593907279, 37785611465, 37976710008,
  38167202888, 38357090085, 38546371580, 38735047354, 38923117389, 39110581665, 39297440164, 39483692868, 39669339758, 39854380817,
  40038816027, 40222645370, 40405868829, 40588486388, 40770498029, 40951903735, 41132703490, 41312897278, 41492485083, 41671466890,
  41849842683, 42027612446, 42204776165, 42381333825, 42557285411, 42732630910, 42907370307, 43081503588, 43255030740, 43427951750,
  43600266605, 43771975292, 43943077798, 44113574112, 44283464221, 44452748114, 44621425779, 44789497206, 44956962383, 45123821300,
  45290073947, 45455720313, 45620760389, 45785194165, 45949021632, 46112242781, 46274857603, 46436866090, 46598268233, 46759064025,
  46919253457, 47078836522, 47237813213, 47396183523, 47553947445, 47711104973, 47867656100, 48023600821, 48178939129, 48333671019,
  48487796485, 48641315522, 48794228126, 48946534291, 49098234012, 49249327286, 49399814108, 49549694473, 49698968378, 49847635819,
  49995696792, 50143151294, 50289999321, 50436240870, 50581875938, 50726904522, 50871326618, 51015142224, 51158351337, 51300953953,
  51442950070, 51584339685, 51725122796, 51865299399, 52004869491, 52143833070, 52282190132, 52419940675, 52557084695, 52693622189,
  52829553154, 52964877586, 53099595481, 53233706835, 53367211644, 53500109904, 53632401610, 53764086756, 53895165338, 54025637350,
  54155502786, 54284761639, 54413413903, 54541459570, 54668898632, 54795731080, 54921956906, 55047576100, 55172588652, 55296994550,
  55420793783, 55543986338, 55666572202, 55788551361, 55909923800, 56030689505, 56150848461, 56270400652, 56389346062, 56507684675,
  56625416474, 56742541443, 56859059565, 56974970824, 57090275203, 57204972684, 57319063251, 57432546888, 57545423578, 57657693304,
  57769356050, 57880411800, 57990860538, 58100702249, 58209936918, 58318564530, 58426585070, 58533998525, 58640804880, 58747004123,
  58852596241, 58957581222, 59061959055, 59165729728, 59268893231, 59371449554, 59473398688, 59574740624, 59675475354, 59775602872,
  59875123170, 59974036243, 60072342085, 60170040692, 60267132061, 60363616188, 60459493072, 60554762710, 60649425103, 60743480250,
  60836928153, 60929768813, 61022002233, 61113628417, 61204647368, 61295059092, 61384863595, 61474060883, 61562650964, 61650633846,
  61738009538, 61824778051, 61910939395, 61996493582, 62081440625, 62165780537, 62249513332, 62332639025, 62415157631, 62497069167,
  62578373650, 62659071099, 62739161532, 62818644969, 62897521430, 62975790936, 63053453508, 63130509169, 63206957942, 63282799851,
  63358034921, 63432663176, 63506684642, 63580099345, 63652907313, 63725108573, 63796703153, 63867691082, 63938072389, 64007847103,
  64077015255, 64145576876, 64213531997, 64280880649, 64347622864, 64413758674, 64479288112, 64544211211, 64608528003, 64672238522,
  64735342801, 64797840874, 64859732774, 64921018535, 64981698191, 65041771775, 65101239321, 65160100863, 65218356433, 65276006065,
  65333049792, 65389487647, 65445319662, 65500545869, 65555166299, 65609180983, 65662589952, 65715393236, 65767590864, 65819182865,
  65870169267, 65920550096, 65970325379, 66019495141, 66068059406, 66116018197, 66163371536, 66210119444, 66256261940, 66301799043,
  66346730769, 66391057133, 66434778149, 66477893829, 66520404183, 66562309219, 66603608944, 66644303362, 66684392475, 66723876284,
  66762754786, 66801027976, 66838695847, 66875758389, 66912215589, 66948067432, 66983313899, 67017954968, 67051990614, 67085420809,
  67118245521, 67150464713, 67182078346, 67213086377, 67243488757, 67273285433, 67302476348, 67331061440, 67359040642, 67386413881,
  67413181079, 67439342152, 67464897010, 67489845555, 67514187684, 67537923285, 67561052240, 67583574421, 67605489692, 67626797907,
  67647498930, 67667592634, 67687078902, 67705957630, 67724228723, 67741892092, 67758947659, 67775395352, 67791235107, 67806466869,
  67821090590, 67835106229, 67848513752, 67861313133, 67873504352, 67885087396, 67896062259, 67906428942, 67916187450, 67925337797,
  67933880001, 67941814086, 67949140082, 67955858025, 67961967957, 67967469925, 67972363982, 67976650186, 67980328599, 67983399288,
  67985862325, 67987717785, 67988965750, 67989606303, 67989639533, 67989065532, 67987884396, 67986096224, 67983701119, 67980699188,
  67977090540, 67972875289, 67968053550, 67962625442, 67956591086, 67949950605, 67942704128, 67934851784, 67926393703, 67917330017,
  67907660862, 67897386373, 67886506689, 67875021949, 67862932294, 67850237866, 67836938808, 67823035264, 67808527379, 67793415299,
  67777699170, 67761379139, 67744455352, 67726927957, 67708797101, 67690062930, 67670725591, 67650785230, 67630241993, 67609096025,
  67587347470, 67564996472, 67542043173, 67518487713, 67494330232, 67469570869, 67444209759, 67418247037, 67391682836, 67364517286,
  67336750519, 67308382669, 67279413868, 67249844244, 67219673922, 67188903024, 67157531669, 67125559970, 67092988038, 67059815982,
  67026043908, 66991671915, 66956700099, 66921128550, 66884957354, 66848186591, 66810816335, 66772846657, 66734277620, 66695109282,
  66655341694, 66614974903, 66574008947, 66532443859, 66490279665, 66447516385, 66404154032, 66360192613, 66315632126, 66270472560,
  66224713897, 66178356111, 66131399166, 66083843017, 66035687611, 65986932884, 65937578763, 65887625165, 65837071997, 65785919154,
  65734166522, 65681813976, 65628861378, 65575308579, 65521155417, 65466401717, 65411047292, 65355091941, 65298535449, 65241377588,
  65183618113, 65125256766, 65066293273, 65006727344, 64946558671, 64885786930, 64824411779, 64762432858, 64699849788, 64636662169,
  64572869582, 64508471588, 64443467724, 64377857506, 64311640426, 64244815951, 64177383523, 64109342556, 64040692438, 63971432525,
  63901562146, 63831080596, 63759987137, 63688280995, 63615961361, 63543027384, 63469478173, 63395312793, 63320530261, 63245129544,
  63169109555, 63092469149, 63015207118, 62937322184, 62858812994, 62779678111, 62699916002, 62619525025, 62538503407, 62456852577,
  62374573944, 62291669262, 62208140435, 62123988799, 62039215673, 61953822331, 61867810056, 61781180110, 61693933738, 61606072166,
  61517596576, 61428508157, 61338808080, 61248497497, 61157577542, 61066049303, 60973913824, 60881172182, 60787825492, 60693874740,
  60599320866, 60504164901, 60408407831, 60312050651, 60215094476, 60117540205, 60019388690, 59920640793, 59821297414, 59721359375,
  59620827481, 59519702516, 59417985245, 59315676414, 59212776781, 59109287082, 59005208005, 58900540217, 58795284397, 58689441204,
  58583011340, 58475995425, 58368393961, 58260207497, 58151436559, 58042082205, 57932144461, 57821623825, 57710520775, 57598835767,
  57486569237, 57373721600, 57260293250, 57146284559, 57031695843, 56916527431, 56800779631, 56684452729, 56567546988, 56450062650,
  56331999897, 56213358926, 56094139910, 55974343000, 55853968324, 55733015948, 55611485952, 55489378393, 55366693303, 55243430691,
  55119590540, 54995172808, 54870177430, 54744604272, 54618453217, 54491724122, 54364416817, 54236531105, 54108066763, 53979024056,
  53849403650, 53719205141, 53588428183, 53457072314, 53325137040, 53192621930, 53059526429, 52925849954, 52791592447, 52656753256,
  52521331697, 52385327052, 52248738570, 52111565466, 51973806920, 51835462178, 51696530346, 51557010496, 51416901661, 51276202943,
  51134913296, 50993031636, 50850556947, 50707488062, 50563824109, 50419563946, 50274706271, 50129249738, 49983192952, 49836534472,
  49689272930, 49541406784, 49392934441, 49243854255, 49094164526, 48943863631, 48792949754, 48641421022, 48489275501, 48336511396,
  48183126750, 48029119234, 47874486770, 47719227138, 47563337911, 47406816829, 47249661291, 47091868920, 46933436915, 46774362616,
  46614643209, 46454275774, 46293257314, 46131584707, 45969254700, 45806263946, 45642608980, 45478286212, 45313291934, 45147622270,
  44981273341, 44814240966, 44646520801, 44478108330, 44308998852, 44139187470, 43968669080, 43797438352, 43625489720, 43452817358,
  43279415231, 43105276916, 42930395664, 42754764369, 42578375533, 42401221227, 42223293047, 42044582056, 41865078747, 41684772894,
  41503653500, 41321708673, 41138925470, 40955289708, 40770785676, 40585395782, 40399100023, 40211874328, 40024260832, 39836257795,
  39647925056, 39459289860, 39270257787, 39080827034, 38890991512, 38700753647, 38510111579, 38319063427, 38127607292, 37935736865,
  37743454598, 37550758531, 37357646681, 37164117047, 36970163084, 36775778161, 36580969322, 36385743693, 36190080662, 35993973371,
  35797438368, 35600468760, 35403067087, 35205255039, 35006996840, 34808285346, 34609123049, 34409517376, 34209456122, 34008936857,
  33807957112, 33606514411, 33404606233, 33202235132, 32999398560, 32796088763, 32592303085, 32388044114, 32183309161, 31978106147,
  31772421689, 31566236801, 31359559421, 31152386666, 30944809228, 30736652804, 30527997677, 30318840833, 30109179215, 29899009726,
  29688329224, 29477134524, 29265422397, 29053183664, 28840420909, 28627130761, 28413309800, 28198954554, 27984061500, 27768620873,
  27552635241, 27336100919, 27119014178, 26901371206, 26683161676, 26464388144, 26245046642, 26025133109, 25804643433, 25583573434,
  25361918865, 25139675405, 24916831734, 24693390321, 24469346623, 24244696017, 24019433797, 23793555176, 23567143055, 23340265807,
  23112742087, 22884581503, 22655763769, 22426283379, 22196150114, 21965342880, 21733855877, 21501778215, 21269008695, 21035541129,
  20801369234, 20566486565, 20330886559, 20094562530, 19857524769, 19619749104, 19381228406, 19141955350, 18901940482, 18661158113,
  18419600443, 18177278170, 17934164347, 17690308157, 17445662729, 17200199798, 16953910346, 16706785084, 16458814504, 16210009703,
  15960339756, 15709794369, 15458362988, 15206034717, 14952820853, 14698687366, 14443622384, 14187613702, 13930683044, 13672801241,
  13413902892, 13154028525, 12893151646, 12631235120, 12368304783, 12104300450, 11839257521, 11573101574, 11305853783, 11037485328,
  10767975354, 10497307920, 10225458718, 9952402235, 9678119535, 9402586943, 9125779916, 8847674684, 8568238886, 8287468433,
  8005307937, 7721725508, 7436687522, 7150158173, 6862099189, 6572470705, 6281229073, 5988328765, 5693720329, 5397362193,
  5099182354, 4799118854, 4497104487, 4193065525, 3886921044, 3578582341, 3267950531, 2954919662, 2639358163, 2321124471,
  2000055716, 1675961290, 1348617239, 1017749755, 683023477, 344010777, 0]

private def c171_out : List Nat :=
[0, 282805082, 565014514, 846628283, 1127646379, 1408068790, 1687895504, 1967126511, 2245761798, 2523801355,
  2801245170, 3078093232, 3354345530, 3630002052, 3905062788, 4179527726, 4453396855, 4726670164, 4999347643, 5271429280,
  5542915064, 5813804985, 6084099031, 6353797192, 6622899457, 6891405816, 7159316258, 7426630772, 7693349348, 7959471975,
  8224998643, 8489929341, 8754264059, 9018002787, 9281145515, 9543692232, 9805642929, 10066997595, 10327756220, 10587918795,
  10847485309, 11106455753, 11364830117, 11622608391, 11879790565, 12136376630, 12392366577, 12647760396, 12902558077, 13156759611,
  13410364989, 13663374202, 13915787240, 14167604095, 14418824757, 14669449217, 14919477467, 15168909498, 15417745300, 15665984865,
  15913628185, 16160675251, 16407126054, 16652980586, 16898238838, 17142900802, 17386966470, 17630435833, 17873308884, 18115585614,
  18357266015, 18598350079, 18838837798, 19078729164, 19318024169, 19556722806, 19794825066, 20032330942, 20269240427, 20505553512,
  20741270190, 20976390454, 21210914296, 21444841708, 21678172683, 21910907214, 22143045293, 22374586913, 22605532066, 22835880745,
  23065632943, 23294788653, 23523347867, 23751310578, 23978676778, 24205446460, 24431619617, 24657196242, 24882176327, 25106559865,
  25330346848, 25553537269, 25776131120, 25998128394, 26219529083, 26440333180, 26660540677, 26880151567, 27099165841, 27317583492,
  27535404512, 27752628893, 27969256628, 28185287708, 28400722125, 28615559872, 28829800940, 29043445321, 29256493007, 29468943990,
  29680798261, 29892055812, 30102716635, 30312780722, 30522248064, 30731118653, 30939392480, 31147069537, 31354149816, 31560633308,
  31766520004, 31971809896, 32176502976, 32380599235, 32584098665, 32787001257, 32989307002, 33191015892, 33392127919, 33592643074,
  33792561349, 33991882735, 34190607224, 34388734808, 34586265478, 34783199226, 34979536044, 35175275924, 35370418857, 35564964836,
  35758913852, 35952265898, 36145020965, 36337179046, 36528740133, 36719704219, 36910071296, 37099841357, 37289014394, 37477590400,
  37665569367, 37852951289, 38039736158, 38225923968, 38411514712, 38596508384, 38780904977, 38964704484, 39147906899, 39330512216,
  39512520430, 39693931534, 39874745522, 40054962389, 40234582130, 40413604739, 40592030211, 40769858542, 40947089726, 41123723759,
  41299760636, 41475200353, 41650042905, 41824288289, 41997936501, 42170987537, 42343441393, 42515298067, 42686557555, 42857219854,
  43027284961, 43196752874, 43365623590, 43533897107, 43701573423, 43868652536, 44035134444, 44201019145, 44366306638, 44530996922,
  44695089996, 44858585859, 45021484510, 45183785949, 45345490175, 45506597188, 45667106989, 45827019577, 45986334952, 46145053115,
  46303174066, 46460697806, 46617624336, 46773953657, 46929685770, 47084820677, 47239358378, 47393298876, 47546642171, 47699388266,
  47851537162, 48003088861, 48154043365, 48304400677, 48454160798, 48603323730, 48751889476, 48899858038, 49047229419, 49194003620,
  49340180644, 49485760494, 49630743171, 49775128678, 49918917018, 50062108192, 50204702203, 50346699053, 50488098744, 50628901278,
  50769106657, 50908714883, 51047725957, 51186139880, 51323956654, 51461176280, 51597798758, 51733824090, 51869252275, 52004083314,
  52138317206, 52271953950, 52404993546, 52537435993, 52669281288, 52800529430, 52931180416, 53061234243, 53190690907, 53319550404,
  53447812730, 53575477879, 53702545845, 53829016621, 53954890200, 54080166574, 54204845733, 54328927668, 54452412368, 54575299821,
  54697590016, 54819282941, 54940378582, 55060876926, 55180777960, 55300081669, 55418788039, 55536897055, 55654408702, 55771322966,
  55887639831, 56003359282, 56118481304, 56233005881, 56346932998, 56460262640, 56572994792, 56685129439, 56796666566, 56907606159,
  57017948203, 57127692684, 57236839589, 57345388904, 57453340615, 57560694710, 57667451177, 57773610003, 57879171178, 57984134690,
  58088500528, 58192268682, 58295439143, 58398011902, 58499986951, 58601364281, 58702143886, 58802325759, 58901909893, 59000896284,
  59099284926, 59197075816, 59294268950, 59390864325, 59486861939, 59582261791, 59677063880, 59771268207, 59864874772, 59957883576,
  60050294622, 60142107913, 60233323453, 60323941246, 60413961297, 60503383612, 60592208198, 60680435062, 60768064212, 60855095657,
  60941529407, 61027365472, 61112603863, 61197244591, 61281287669, 61364733111, 61447580930, 61529831141, 61611483758, 61692538798,
  61772996277, 61852856213, 61932118623, 62010783525, 62088850939, 62166320884, 62243193380, 62319468448, 62395146110, 62470226387,
  62544709301, 62618594876, 62691883135, 62764574102, 62836667801, 62908164257, 62979063495, 63049365541, 63119070421, 63188178161,
  63256688788, 63324602329, 63391918811, 63458638262, 63524760709, 63590286180, 63655214702, 63719546304, 63783281014, 63846418859,
  63908959868, 63970904068, 64032251488, 64093002155, 64153156096, 64212713339, 64271673911, 64330037839, 64387805148, 64444975865,
  64501550016, 64557527625, 64612908717, 64667693316, 64721881444, 64775473125, 64828468380, 64880867230, 64932669695, 64983875794,
  65034485545, 65084498966, 65133916072, 65182736877, 65230961396, 65278589640, 65325621620, 65372057345, 65417896823, 65463140060,
  65507787060, 65551837825, 65595292357, 65638150653, 65680412711, 65722078524, 65763148085, 65803621384, 65843498407, 65882779140,
  65921463565, 65959551661, 65997043404, 66033938767, 66070237721, 66105940232, 66141046264, 66175555776, 66209468725, 66242785062,
  66275504736, 66307627690, 66339153864, 66370083192, 66400415604, 66430151024, 66459289372, 66487830561, 66515774499, 66543121088,
  66569870223, 66596021792, 66621575676, 66646531748, 66670889873, 66694649907, 66717811697, 66740375098, 66762339975, 66783706202,
  66804473662, 66824642251, 66844211872, 66863182437, 66881553866, 66899326085, 66916499028, 66933072638, 66949046863, 66964421659,
  66979196989, 66993372823, 67006949137, 67019925914, 67032303143, 67044080819, 67055258942, 67065837520, 67075816566, 67085196097,
  67093976137, 67102156714, 67109737863, 67116719624, 67123102042, 67128885167, 67134069053, 67138653758, 67142639346, 67146025883,
  67148813441, 67151002094, 67152591921, 67153583004, 67153975429, 67153769285, 67152964664, 67151561662, 67149560377, 67146960911,
  67143763369, 67139967858, 67135574487, 67130583367, 67124994615, 67118808347, 67112024681, 67104643737, 67096665637, 67088090503,
  67078918461, 67069149637, 67058784158, 67047822152, 67036263749, 67024109079, 67011358273, 66998011462, 66984068778, 66969530354,
  66954396321, 66938666812, 66922341959, 66905421894, 66887906749, 66869796654, 66851091740, 66831792137, 66811897973, 66791409376,
  66770326473, 66748649389, 66726378247, 66703513170, 66680054278, 66656001689, 66631355520, 66606115886, 66580282901, 66553856684,
  66526837350, 66499225011, 66471019775, 66442221747, 66412831029, 66382847719, 66352271910, 66321103695, 66289343162, 66256990394,
  66224045470, 66190508464, 66156379444, 66121658473, 66086345610, 66050440907, 66013944411, 65976856163, 65939176197, 65900904543,
  65862041223, 65822586252, 65782539640, 65741901390, 65700671499, 65658849956, 65616436742, 65573431831, 65529835187, 65485646767,
  65440866519, 65395494382, 65349530286, 65302974151, 65255825887, 65208085395, 65159752566, 65110827279, 65061309404, 65011198799,
  64960495311, 64909198774, 64857309012, 64804825833, 64751749035, 64698078402, 64643813703, 64588954695, 64533501119, 64477452701,
  64420809152, 64363570167, 64305735424, 64247304585, 64188277294, 64128653176, 64068431838, 64007612868, 63946195832, 63884180278,
  63821565730, 63758351692, 63694537642, 63630123035, 63565107301, 63499489842, 63433270033, 63366447221, 63299020722, 63230989821,
  63162353769, 63093111784, 63023263045, 62952806693, 62881741827, 62810067504, 62737782733, 62664886474, 62591377633, 62517255059,
  62442517538, 62367163787, 62291192449, 62214602084, 62137391156, 62059558023, 61981100913, 61902021216, 61822320306, 61741999537,
  61661060606, 61579505360, 61497335081, 61414551035, 61331154444, 61247146538, 61162528527, 61077301605, 60991466947, 60905025684,
  60817978955, 60730327880, 60642073563, 60553217088, 60463759495, 60373701779, 60283044970, 60191790135, 60099938213, 60007490097,
  59914446773, 59820809180, 59726578267, 59631755104, 59536340545, 59440335397, 59343740478, 59246556644, 59148784675, 59050425332,
  58951479357, 58851947473, 58751830384, 58651128806, 58549843434, 58447974915, 58345523876, 58242490957, 58138876776, 58034681995,
  57929907195, 57824552840, 57718619440, 57612107484, 57505017989, 57397350947, 57289106818, 57180286044, 57070889044, 56960916219,
  56850367947, 56739244587, 56627546475, 56515273894, 56402427138, 56289006481, 56175012175, 56060444450, 55945303514, 55829589517,
  55713302624, 55596442976, 55479010691, 55361005866, 55242428536, 55123278750, 55003556535, 54883261893, 54762394802, 54640955216,
  54518943065, 54396358253, 54273200619, 54149470018, 54025166277, 53900289200, 53774838562, 53648814113, 53522216089, 53395045124,
  53267300788, 53138982710, 53010090401, 52880623345, 52750581085, 52619963043, 52488768612, 52356997707, 52224649654, 52091723746,
  51958219244, 51824135374, 51689471330, 51554226270, 51418399418, 51281989861, 51144996650, 51007418799, 50869255388, 50730505353,
  50591167591, 50451241068, 50310724597, 50169617288, 50027917980, 49885625354, 49742738047, 49599254648, 49455173700, 49310493819,
  49165213448, 49019330980, 48872844754, 48725753055, 48578054246, 48429746499, 48280827928, 48131296586, 47981150665, 47830388197,
  47679006843, 47527004514, 47374378979, 47221127802, 47067248714, 46912739105, 46757596590, 46601818361, 46445401750, 46288343937,
  46130641996, 45972292926, 45813293599, 45653640758, 45493331055, 45332361021, 45170727065, 45008425477, 44845452381, 44681803899,
  44517475851, 44352463896, 44186763522, 44020370033, 43853278537, 43685483937, 43516980912, 43347763905, 43177827102, 43007164480,
  42835769630, 42663635819, 42490755960, 42317122576, 42142727760, 41967563134, 41791619789, 41614888250, 41437358327, 41259019062,
  41079858609, 40899864076, 40719021337, 40537314747, 40354726792, 40171237560, 39986823093, 39802022556, 39616834218, 39431256339,
  39245348758, 39059138721, 38872531807, 38685526213, 38498115850, 38310303143, 38122086233, 37933463240, 37744432263, 37554986995,
  37365129887, 37174858978, 36984172287, 36793067812, 36601539007, 36409579243, 36217195562, 36024395091, 35831157219, 35637475087,
  35443365242, 35248820793, 35053844279, 34858457389, 34662624348, 34466338012, 34269600873, 34072420358, 33874784262, 33676690155,
  33478135569, 33279118026, 33079635006, 32879689064, 32679277650, 32478393011, 32277032491, 32075198678, 31872888884, 31670111028,
  31466851729, 31263091999, 31058839778, 30854092181, 30648939902, 30443208637, 30236978669, 30030246983, 29823010524, 29615266193,
  29407010849, 29198241307, 28988954338, 28779140763, 28568803167, 28357938178, 28146542375, 27934612288, 27722144393, 27509128924,
  27295568451, 27081459288, 26866797706, 26651579892, 26435795521, 26219447148, 26002530804, 25785042429, 25566977911, 25348333071,
  25129103660, 24909285358, 24688866846, 24467850592, 24246232053, 24024006605, 23801169543, 23577716080, 23353729117, 23129277027,
  22904178466, 22678443040, 22452050464, 22224995232, 21997287126, 21768905050, 21539843205, 21310190701, 21079846339, 20848803931,
  20617057194, 20384599683, 20151424835, 19917525965, 19682913362, 19447562856, 19211467316, 18974619418, 18737029708, 18498672497,
  18259539985, 18019642871, 17778954207, 17537523175, 17295302906, 17052265133, 16808400839, 16563700736, 16318155314, 16071775671,
  15824530883, 15576410655, 15327404432, 15077501320, 14826712615, 14575004287, 14322364464, 14068780940, 13814275440, 13558818795,
  13302345604, 13044896395, 12786444675, 12526953307, 12266448128, 12004868954, 11742251184, 11478520396, 11213697764, 10947754467,
  10680669652, 10412427376, 10143003332, 9872372007, 9600514465, 9327407031, 9053025163, 8777345089, 8500334449, 8221989154,
  7942253817, 7661096547, 7378483720, 7094379530, 6808745705, 6521542379, 6232725905, 5942250755, 5650067478, 5356134501,
  5060379820, 4762741479, 4463152270, 4161538467, 3857819144, 3551905600, 3243698948, 2933093238, 2619956897, 2304148363,
  1985504767, 1663835499, 1338916607, 1010474281, 678173161, 341585619, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 946 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 816 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117512292 118423240 1000000 tailC_130_1024 816 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 736224677563 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    736224677563 * 910948 ^ 300 ≤ 1 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 946, (runPrimalTours 946 130 1024 300 (gsInitList180 946)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 946) (b := 130) (epsP := 1024) (s_sub_b := 816) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117512292) (bp := 118423240) (p := 910948) (q := 1000000)
    (D := 1000000000) (A := 736224677563) (B := 1) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 946 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 777) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 946 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 776) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 946 170 44000 1 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 776) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 946 170 44000 15 c169_out = c170_out := by
  have ha0 : runPrimalTours 946 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 946 170 44000 15 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 946 170 44000 t c169_out) (show (15 : Nat) = 14 + 1 from rfl)).trans
      ((runPrimalTours_add 946 170 44000 14 1 c169_out).trans
        ((congrArg (runPrimalTours 946 170 44000 1) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 946 171 44000 9 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 775) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 946 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 946 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 281551071 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 946 W14_D_FIN W14_EPS_172 (runCone 946 w14OuterCone c171_out) = 281551071 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 281551071 D24 (44067072 * 44067072) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 946 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 946 946 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 946 946 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 946, (gsSchedUQ24_180 946 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 946 w14OuterStages = (runPrimalTours 946 171 W14_EPS_172 9 (runPrimalTours 946 170 W14_EPS_172 15 (runPrimalTours 946 169 W14_EPS_172 3 (runPrimalTours 946 130 W14_EPS_PRE 300 (gsInitList180 946))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 946 w14OuterStages = (runPrimalTours 946 171 44000 9 (runPrimalTours 946 170 44000 15 (runPrimalTours 946 169 44000 3 (runPrimalTours 946 130 1024 300 (gsInitList180 946))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 946, (runPrimalTours 946 169 44000 3 (runPrimalTours 946 130 1024 300 (gsInitList180 946))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 946, (runPrimalTours 946 170 44000 15 (runPrimalTours 946 169 44000 3 (runPrimalTours 946 130 1024 300 (gsInitList180 946)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 15 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 946 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 946) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 946) (le_refl 946)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 946) (le_refl 946)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 281551071 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 946 W14_D_FIN W14_EPS_172
            (runCone 946 w14OuterCone (gsSchedUQ24_180 946 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 946 W14_D_FIN W14_EPS_172 (runCone 946 w14OuterCone c171_out) := hmono_n
      _ = 281551071 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((281551071 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((44067072 * 44067072 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
