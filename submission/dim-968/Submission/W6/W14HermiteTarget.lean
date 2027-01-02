import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 968` Hermite Multiplier (`gamma = 53796399 / 10000 = 5379.639900`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x17 -> 171x7` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `288245211` (`gamma_exact = 5379.639831 <= 5379.639900`).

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
def W14_GAMMA_NUM : Nat := 53796399
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 17 W14_EPS_172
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
[0, 2442533696, 4880015616, 7312445760, 9739824128, 12162150720, 14579425536, 16991648576, 19398819840, 21800939328,
  24198007040, 26590022976, 28976987136, 31358899520, 33735760128, 36107568960, 38474326016, 40836031296, 43192684800, 45544286528,
  47890836480, 50232334656, 52568781056, 54900175680, 57226518528, 59547809600, 61864048896, 64175236416, 66481372160, 68782456128,
  71078488320, 73369468736, 75655397376, 77936274240, 80212099328, 82482872640, 84748594176, 87009263936, 89264881920, 91515448128,
  93760962560, 96001425216, 98236836096, 100467195200, 102692502528, 104912758080, 107127961856, 109338113856, 111543214080, 113743262528,
  115938259200, 118128204096, 120313097216, 122492938560, 124667728128, 126837465920, 129002151936, 131161786176, 133316368640, 135465899328,
  137610378240, 139749805376, 141884180736, 144013504320, 146137776128, 148256996160, 150371164416, 152480280896, 154584345600, 156683358528,
  158777319680, 160866229056, 162950086656, 165028892480, 167102646528, 169171348800, 171234999296, 173293598016, 175347144960, 177395640128,
  179439083520, 181477475136, 183510814976, 185539103040, 187562339328, 189580523840, 191593656576, 193601737536, 195604766720, 197602744128,
  199595669760, 201583543616, 203566365696, 205544136000, 207516854528, 209484521280, 211447136256, 213404699456, 215357210880, 217304670528,
  219247078400, 221184434496, 223116738816, 225043991360, 226966192128, 228883341120, 230795438336, 232702483776, 234604477440, 236501419328,
  238393309440, 240280147776, 242161934336, 244038669120, 245910352128, 247776983360, 249638562816, 251495090496, 253346566400, 255192990528,
  257034362880, 258870683456, 260701952256, 262528169280, 264349334528, 266165448000, 267976509696, 269782519616, 271583477760, 273379384128,
  275170238720, 276956041536, 278736792576, 280512491840, 282283139328, 284048735040, 285809278976, 287564771136, 289315211520, 291060600128,
  292800936960, 294536222016, 296266455296, 297991636800, 299711766528, 301426844480, 303136870656, 304841845056, 306541767680, 308236638528,
  309926457600, 311611224896, 313290940416, 314965604160, 316635216128, 318299776320, 319959284736, 321613741376, 323263146240, 324907499328,
  326546800640, 328181050176, 329810247936, 331434393920, 333053488128, 334667530560, 336276521216, 337880460096, 339479347200, 341073182528,
  342661966080, 344245697856, 345824377856, 347398006080, 348966582528, 350530107200, 352088580096, 353642001216, 355190370560, 356733688128,
  358271953920, 359805167936, 361333330176, 362856440640, 364374499328, 365887506240, 367395461376, 368898364736, 370396216320, 371889016128,
  373376764160, 374859460416, 376337104896, 377809697600, 379277238528, 380739727680, 382197165056, 383649550656, 385096884480, 386539166528,
  387976396800, 389408575296, 390835702016, 392257776960, 393674800128, 395086771520, 396493691136, 397895558976, 399292375040, 400684139328,
  402070851840, 403452512576, 404829121536, 406200678720, 407567184128, 408928637760, 410285039616, 411636389696, 412982688000, 414323934528,
  415660129280, 416991272256, 418317363456, 419638402880, 420954390528, 422265326400, 423571210496, 424872042816, 426167823360, 427458552128,
  428744229120, 430024854336, 431300427776, 432570949440, 433836419328, 435096837440, 436352203776, 437602518336, 438847781120, 440087992128,
  441323151360, 442553258816, 443778314496, 444998318400, 446213270528, 447423170880, 448628019456, 449827816256, 451022561280, 452212254528,
  453396896000, 454576485696, 455751023616, 456920509760, 458084944128, 459244326720, 460398657536, 461547936576, 462692163840, 463831339328,
  464965463040, 466094534976, 467218555136, 468337523520, 469451440128, 470560304960, 471664118016, 472762879296, 473856588800, 474945246528,
  476028852480, 477107406656, 478180909056, 479249359680, 480312758528, 481371105600, 482424400896, 483472644416, 484515836160, 485553976128,
  486587064320, 487615100736, 488638085376, 489656018240, 490668899328, 491676728640, 492679506176, 493677231936, 494669905920, 495657528128,
  496640098560, 497617617216, 498590084096, 499557499200, 500519862528, 501477174080, 502429433856, 503376641856, 504318798080, 505255902528,
  506187955200, 507114956096, 508036905216, 508953802560, 509865648128, 510772441920, 511674183936, 512570874176, 513462512640, 514349099328,
  515230634240, 516107117376, 516978548736, 517844928320, 518706256128, 519562532160, 520413756416, 521259928896, 522101049600, 522937118528,
  523768135680, 524594101056, 525415014656, 526230876480, 527041686528, 527847444800, 528648151296, 529443806016, 530234408960, 531019960128,
  531800459520, 532575907136, 533346302976, 534111647040, 534871939328, 535627179840, 536377368576, 537122505536, 537862590720, 538597624128,
  539327605760, 540052535616, 540772413696, 541487240000, 542197014528, 542901737280, 543601408256, 544296027456, 544985594880, 545670110528,
  546349574400, 547023986496, 547693346816, 548357655360, 549016912128, 549671117120, 550320270336, 550964371776, 551603421440, 552237419328,
  552866365440, 553490259776, 554109102336, 554722893120, 555331632128, 555935319360, 556533954816, 557127538496, 557716070400, 558299550528,
  558877978880, 559451355456, 560019680256, 560582953280, 561141174528, 561694344000, 562242461696, 562785527616, 563323541760, 563856504128,
  564384414720, 564907273536, 565425080576, 565937835840, 566445539328, 566948191040, 567445790976, 567938339136, 568425835520, 568908280128,
  569385672960, 569858014016, 570325303296, 570787540800, 571244726528, 571696860480, 572143942656, 572585973056, 573022951680, 573454878528,
  573881753600, 574303576896, 574720348416, 575132068160, 575538736128, 575940352320, 576336916736, 576728429376, 577114890240, 577496299328,
  577872656640, 578243962176, 578610215936, 578971417920, 579327568128, 579678666560, 580024713216, 580365708096, 580701651200, 581032542528,
  581358382080, 581679169856, 581994905856, 582305590080, 582611222528, 582911803200, 583207332096, 583497809216, 583783234560, 584063608128,
  584338929920, 584609199936, 584874418176, 585134584640, 585389699328, 585639762240, 585884773376, 586124732736, 586359640320, 586589496128,
  586814300160, 587034052416, 587248752896, 587458401600, 587662998528, 587862543680, 588057037056, 588246478656, 588430868480, 588610206528,
  588784492800, 588953727296, 589117910016, 589277040960, 589431120128, 589580147520, 589724123136, 589863046976, 589996919040, 590125739328,
  590249507840, 590368224576, 590481889536, 590590502720, 590694064128, 590792573760, 590886031616, 590974437696, 591057792000, 591136094528,
  591209345280, 591277544256, 591340691456, 591398786880, 591451830528, 591499822400, 591542762496, 591580650816, 591613487360, 591641272128,
  591664005120, 591681686336, 591694315776, 591701893440, 591704419328, 591701893440, 591694315776, 591681686336, 591664005120, 591641272128,
  591613487360, 591580650816, 591542762496, 591499822400, 591451830528, 591398786880, 591340691456, 591277544256, 591209345280, 591136094528,
  591057792000, 590974437696, 590886031616, 590792573760, 590694064128, 590590502720, 590481889536, 590368224576, 590249507840, 590125739328,
  589996919040, 589863046976, 589724123136, 589580147520, 589431120128, 589277040960, 589117910016, 588953727296, 588784492800, 588610206528,
  588430868480, 588246478656, 588057037056, 587862543680, 587662998528, 587458401600, 587248752896, 587034052416, 586814300160, 586589496128,
  586359640320, 586124732736, 585884773376, 585639762240, 585389699328, 585134584640, 584874418176, 584609199936, 584338929920, 584063608128,
  583783234560, 583497809216, 583207332096, 582911803200, 582611222528, 582305590080, 581994905856, 581679169856, 581358382080, 581032542528,
  580701651200, 580365708096, 580024713216, 579678666560, 579327568128, 578971417920, 578610215936, 578243962176, 577872656640, 577496299328,
  577114890240, 576728429376, 576336916736, 575940352320, 575538736128, 575132068160, 574720348416, 574303576896, 573881753600, 573454878528,
  573022951680, 572585973056, 572143942656, 571696860480, 571244726528, 570787540800, 570325303296, 569858014016, 569385672960, 568908280128,
  568425835520, 567938339136, 567445790976, 566948191040, 566445539328, 565937835840, 565425080576, 564907273536, 564384414720, 563856504128,
  563323541760, 562785527616, 562242461696, 561694344000, 561141174528, 560582953280, 560019680256, 559451355456, 558877978880, 558299550528,
  557716070400, 557127538496, 556533954816, 555935319360, 555331632128, 554722893120, 554109102336, 553490259776, 552866365440, 552237419328,
  551603421440, 550964371776, 550320270336, 549671117120, 549016912128, 548357655360, 547693346816, 547023986496, 546349574400, 545670110528,
  544985594880, 544296027456, 543601408256, 542901737280, 542197014528, 541487240000, 540772413696, 540052535616, 539327605760, 538597624128,
  537862590720, 537122505536, 536377368576, 535627179840, 534871939328, 534111647040, 533346302976, 532575907136, 531800459520, 531019960128,
  530234408960, 529443806016, 528648151296, 527847444800, 527041686528, 526230876480, 525415014656, 524594101056, 523768135680, 522937118528,
  522101049600, 521259928896, 520413756416, 519562532160, 518706256128, 517844928320, 516978548736, 516107117376, 515230634240, 514349099328,
  513462512640, 512570874176, 511674183936, 510772441920, 509865648128, 508953802560, 508036905216, 507114956096, 506187955200, 505255902528,
  504318798080, 503376641856, 502429433856, 501477174080, 500519862528, 499557499200, 498590084096, 497617617216, 496640098560, 495657528128,
  494669905920, 493677231936, 492679506176, 491676728640, 490668899328, 489656018240, 488638085376, 487615100736, 486587064320, 485553976128,
  484515836160, 483472644416, 482424400896, 481371105600, 480312758528, 479249359680, 478180909056, 477107406656, 476028852480, 474945246528,
  473856588800, 472762879296, 471664118016, 470560304960, 469451440128, 468337523520, 467218555136, 466094534976, 464965463040, 463831339328,
  462692163840, 461547936576, 460398657536, 459244326720, 458084944128, 456920509760, 455751023616, 454576485696, 453396896000, 452212254528,
  451022561280, 449827816256, 448628019456, 447423170880, 446213270528, 444998318400, 443778314496, 442553258816, 441323151360, 440087992128,
  438847781120, 437602518336, 436352203776, 435096837440, 433836419328, 432570949440, 431300427776, 430024854336, 428744229120, 427458552128,
  426167823360, 424872042816, 423571210496, 422265326400, 420954390528, 419638402880, 418317363456, 416991272256, 415660129280, 414323934528,
  412982688000, 411636389696, 410285039616, 408928637760, 407567184128, 406200678720, 404829121536, 403452512576, 402070851840, 400684139328,
  399292375040, 397895558976, 396493691136, 395086771520, 393674800128, 392257776960, 390835702016, 389408575296, 387976396800, 386539166528,
  385096884480, 383649550656, 382197165056, 380739727680, 379277238528, 377809697600, 376337104896, 374859460416, 373376764160, 371889016128,
  370396216320, 368898364736, 367395461376, 365887506240, 364374499328, 362856440640, 361333330176, 359805167936, 358271953920, 356733688128,
  355190370560, 353642001216, 352088580096, 350530107200, 348966582528, 347398006080, 345824377856, 344245697856, 342661966080, 341073182528,
  339479347200, 337880460096, 336276521216, 334667530560, 333053488128, 331434393920, 329810247936, 328181050176, 326546800640, 324907499328,
  323263146240, 321613741376, 319959284736, 318299776320, 316635216128, 314965604160, 313290940416, 311611224896, 309926457600, 308236638528,
  306541767680, 304841845056, 303136870656, 301426844480, 299711766528, 297991636800, 296266455296, 294536222016, 292800936960, 291060600128,
  289315211520, 287564771136, 285809278976, 284048735040, 282283139328, 280512491840, 278736792576, 276956041536, 275170238720, 273379384128,
  271583477760, 269782519616, 267976509696, 266165448000, 264349334528, 262528169280, 260701952256, 258870683456, 257034362880, 255192990528,
  253346566400, 251495090496, 249638562816, 247776983360, 245910352128, 244038669120, 242161934336, 240280147776, 238393309440, 236501419328,
  234604477440, 232702483776, 230795438336, 228883341120, 226966192128, 225043991360, 223116738816, 221184434496, 219247078400, 217304670528,
  215357210880, 213404699456, 211447136256, 209484521280, 207516854528, 205544136000, 203566365696, 201583543616, 199595669760, 197602744128,
  195604766720, 193601737536, 191593656576, 189580523840, 187562339328, 185539103040, 183510814976, 181477475136, 179439083520, 177395640128,
  175347144960, 173293598016, 171234999296, 169171348800, 167102646528, 165028892480, 162950086656, 160866229056, 158777319680, 156683358528,
  154584345600, 152480280896, 150371164416, 148256996160, 146137776128, 144013504320, 141884180736, 139749805376, 137610378240, 135465899328,
  133316368640, 131161786176, 129002151936, 126837465920, 124667728128, 122492938560, 120313097216, 118128204096, 115938259200, 113743262528,
  111543214080, 109338113856, 107127961856, 104912758080, 102692502528, 100467195200, 98236836096, 96001425216, 93760962560, 91515448128,
  89264881920, 87009263936, 84748594176, 82482872640, 80212099328, 77936274240, 75655397376, 73369468736, 71078488320, 68782456128,
  66481372160, 64175236416, 61864048896, 59547809600, 57226518528, 54900175680, 52568781056, 50232334656, 47890836480, 45544286528,
  43192684800, 40836031296, 38474326016, 36107568960, 33735760128, 31358899520, 28976987136, 26590022976, 24198007040, 21800939328,
  19398819840, 16991648576, 14579425536, 12162150720, 9739824128, 7312445760, 4880015616, 2442533696, 0]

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
[0, 348470128, 696220751, 1043251869, 1389563482, 1735155590, 2080028194, 2424181293, 2767614887, 3110328976,
  3452323560, 3793598639, 4134154213, 4473990282, 4813106846, 5151503905, 5489181459, 5826139508, 6162378052, 6497897091,
  6832696625, 7166776654, 7500137178, 7832778197, 8164699711, 8495901720, 8826384224, 9156147223, 9485190717, 9813514706,
  10141119190, 10468004168, 10794169641, 11119615609, 11444342072, 11768349030, 12091636482, 12414204429, 12736052871, 13057181807,
  13377591238, 13697281164, 14016251584, 14334502499, 14652033909, 14968845813, 15284938212, 15600311106, 15914964494, 16228898377,
  16542112754, 16854607626, 17166382992, 17477438853, 17787775208, 18097392058, 18406289402, 18714467241, 19021925574, 19328664402,
  19634683724, 19939983541, 20244563852, 20548424658, 20851565958, 21153987753, 21455690042, 21756672826, 22056936104, 22356479877,
  22655304145, 22953408907, 23250794164, 23547459916, 23843406162, 24138632903, 24433140139, 24726927870, 25019996096, 25312344816,
  25603974031, 25894883741, 26185073946, 26474544646, 26763295841, 27051327532, 27338639718, 27625232399, 27911105575, 28196259247,
  28480693414, 28764408076, 29047403234, 29329678887, 29611235036, 29892071680, 30172188820, 30451586455, 30730264586, 31008223213,
  31285462335, 31561981953, 31837782067, 32112862677, 32387223783, 32660865385, 32933787482, 33205990075, 33477473164, 33748236749,
  34018280830, 34287605407, 34556210480, 34824096049, 35091262114, 35357708675, 35623435732, 35888443284, 36152731332, 36416299876,
  36679148916, 36941278452, 37202688483, 37463379010, 37723350033, 37982601551, 38241133565, 38498946074, 38756039079, 39012412579,
  39268066574, 39523001065, 39777216051, 40030711532, 40283487508, 40535543979, 40786880944, 41037498404, 41287396359, 41536574808,
  41785033752, 42032773190, 42279793122, 42526093548, 42771674468, 43016535882, 43260677790, 43504100192, 43746803088, 43988786477,
  44230050360, 44470594736, 44710419605, 44949524967, 45187910823, 45425577172, 45662524013, 45898751347, 46134259174, 46369047494,
  46603116307, 46836465612, 47069095410, 47301005700, 47532196483, 47762667758, 47992419526, 48221451786, 48449764539, 48677357784,
  48904231522, 49130385752, 49355820475, 49580535691, 49804531399, 50027807600, 50250364294, 50472201481, 50693319161, 50913717334,
  51133396000, 51352355159, 51570594812, 51788114959, 52004915599, 52220996733, 52436358362, 52651000485, 52864923102, 53078126214,
  53290609821, 53502373924, 53713418522, 53923743616, 54133349206, 54342235292, 54550401874, 54757848953, 54964576529, 55170584602,
  55375873173, 55580442242, 55784291809, 55987421874, 56189832438, 56391523501, 56592495063, 56792747124, 56992279685, 57191092745,
  57389186305, 57586560365, 57783214926, 57979149987, 58174365548, 58368861610, 58562638173, 58755695237, 58948032802, 59139650867,
  59330549433, 59520728500, 59710188068, 59898928137, 60086948707, 60274249777, 60460831348, 60646693419, 60831835991, 61016259063,
  61199962634, 61382946705, 61565211275, 61746756344, 61927581912, 62107687978, 62287074542, 62465741604, 62643689163, 62820917219,
  62997425771, 63173214819, 63348284363, 63522634402, 63696264935, 63869175962, 64041367482, 64212839495, 64383592001, 64553624999,
  64722938488, 64891532468, 65059406938, 65226561897, 65392997345, 65558713282, 65723709707, 65887986619, 66051544018, 66214381904,
  66376500275, 66537899132, 66698578474, 66858538300, 67017778610, 67176299404, 67334100681, 67491182441, 67647544683, 67803187408,
  67958110615, 68112314303, 68265798473, 68418563124, 68570608257, 68721933871, 68872539966, 69022426542, 69171593600, 69320041139,
  69467769159, 69614777661, 69761066645, 69906636111, 70051486060, 70195616492, 70339027408, 70481718808, 70623690692, 70764943062,
  70905475918, 71045289260, 71184383090, 71322757408, 71460412216, 71597347514, 71733563304, 71869059586, 72003836362, 72137893632,
  72271231398, 72403849662, 72535748424, 72666927686, 72797387450, 72927127716, 73056148487, 73184449763, 73312031547, 73438893839,
  73565036642, 73690459957, 73815163785, 73939148128, 74062412988, 74184958366, 74306784263, 74427890681, 74548277621, 74667945085,
  74786893074, 74905121589, 75022630632, 75139420203, 75255490303, 75370840933, 75485472094, 75599383786, 75712576010, 75825048765,
  75936802052, 76047835871, 76158150221, 76267745102, 76376620514, 76484776455, 76592212925, 76698929923, 76804927447, 76910205496,
  77014764068, 77118603161, 77221722774, 77324122905, 77425803551, 77526764710, 77627006380, 77726528558, 77825331241, 77923414427,
  78020778113, 78117422296, 78213346973, 78308552141, 78403037796, 78496803936, 78589850557, 78682177656, 78773785230, 78864673275,
  78954841788, 79044290766, 79133020205, 79221030103, 79308320456, 79394891261, 79480742515, 79565874215, 79650286358, 79733978942,
  79816951963, 79899205419, 79980739308, 80061553627, 80141648375, 80221023549, 80299679148, 80377615170, 80454831613, 80531328476,
  80607105759, 80682163460, 80756501579, 80830120116, 80903019070, 80975198442, 81046658232, 81117398441, 81187419069, 81256720118,
  81325301590, 81393163485, 81460305806, 81526728556, 81592431736, 81657415350, 81721679401, 81785223892, 81848048827, 81910154209,
  81971540043, 82032206334, 82092153086, 82151380304, 82209887994, 82267676161, 82324744811, 82381093949, 82436723583, 82491633718,
  82545824362, 82599295521, 82652047202, 82704079413, 82755392161, 82805985454, 82855859299, 82905013705, 82953448679, 83001164229,
  83048160363, 83094437090, 83139994417, 83184832352, 83228950904, 83272350080, 83315029889, 83356990338, 83398231434, 83438753185,
  83478555599, 83517638682, 83556002440, 83593646880, 83630572008, 83666777829, 83702264348, 83737031569, 83771079496, 83804408132,
  83837017480, 83868907542, 83900078318, 83930529808, 83960262011, 83989274925, 84017568547, 84045142872, 84071997895, 84098133608,
  84123550003, 84148247070, 84172224796, 84195483168, 84218022171, 84239841788, 84260942002, 84281322794, 84300984145, 84319926035,
  84338148442, 84355651345, 84372434723, 84388498553, 84403842812, 84418467479, 84432372530, 84445557944, 84458023698, 84469769770,
  84480796139, 84491102784, 84500689684, 84509556819, 84517704170, 84525131718, 84531839445, 84537827334, 84543095370, 84547643537,
  84551471821, 84554580210, 84556968691, 84558637254, 84559585889, 84559814588, 84559323344, 84558112151, 84556181005, 84553529903,
  84550158843, 84546067825, 84541256850, 84535725920, 84529475039, 84522504214, 84514813451, 84506402759, 84497272148, 84487421629,
  84476851216, 84465560924, 84453550768, 84440820767, 84427370939, 84413201305, 84398311887, 84382702708, 84366373793, 84349325167,
  84331556858, 84313068893, 84293861303, 84273934117, 84253287368, 84231921088, 84209835310, 84187030069, 84163505401, 84139261341,
  84114297926, 84088615194, 84062213183, 84035091931, 84007251478, 83978691863, 83949413125, 83919415304, 83888698441, 83857262575,
  83825107746, 83792233993, 83758641356, 83724329874, 83689299585, 83653550527, 83617082737, 83579896252, 83541991106, 83503367334,
  83464024969, 83423964042, 83383184583, 83341686620, 83299470180, 83256535288, 83212881966, 83168510234, 83123420110, 83077611608,
  83031084742, 82983839520, 82935875948, 82887194029, 82837793761, 82787675140, 82736838157, 82685282799, 82633009047, 82580016880,
  82526306269, 82471877181, 82416729578, 82360863414, 82304278639, 82246975195, 82188953017, 82130212033, 82070752163, 82010573318,
  81949675402, 81888058308, 81825721920, 81762666112, 81698890747, 81634395676, 81569180737, 81503245756, 81436590545, 81369214899,
  81301118598, 81232301403, 81162763095, 81092503471, 81021522347, 80949819554, 80877394940, 80804248368, 80730379722, 80655788897,
  80580475802, 80504440361, 80427682512, 80350202206, 80271999408, 80193074096, 80113426260, 80033055902, 79951963035, 79870147685,
  79787609887, 79704349689, 79620367147, 79535662327, 79450235305, 79364086167, 79277215006, 79189621924, 79101307031, 79012270444,
  78922512288, 78832032695, 78740831804, 78648909758, 78556266709, 78462902812, 78368818229, 78274013124, 78178487668, 78082242036,
  77985276405, 77887590957, 77789185881, 77690061380, 77590217656, 77489654915, 77388373362, 77286373203, 77183654644, 77080217892,
  76976063151, 76871190631, 76765600540, 76659293084, 76552268466, 76444526887, 76336068545, 76226893635, 76117002348, 76006394871,
  75895071387, 75783032074, 75670277106, 75556806651, 75442620871, 75327719922, 75212103955, 75095773114, 74978727540, 74860967363,
  74742492706, 74623303682, 74503400395, 74382782941, 74261451405, 74139405860, 74016646370, 73893172986, 73768985749, 73644084685,
  73518469810, 73392141123, 73265098613, 73137342255, 73008872005, 72879687806, 72749789584, 72619177246, 72487850685, 72355809772,
  72223054363, 72089584291, 71955399370, 71820499393, 71684884131, 71548553333, 71411506723, 71273744001, 71135264841, 70996068891,
  70856155772, 70715525075, 70574176362, 70432109166, 70289322986, 70145817289, 70001591505, 69856645027, 69710977212, 69564587374,
  69417474787, 69269638680, 69121078235, 68971792587, 68821780819, 68671041960, 68519574982, 68367378796, 68214452247, 68060794114,
  67906403100, 67751277831, 67595416848, 67438818599, 67281481433, 67123403590, 66964583187, 66805018208, 66644706483, 66483645668,
  66321833209, 66159271228, 65995961893, 65831907252, 65667109192, 65501569645, 65335290507, 65168274357, 65000522413, 64832036502,
  64662818413, 64492869898, 64322192672, 64150788413, 63978658760, 63805805316, 63632229601, 63457933142, 63282917430, 63107183918,
  62930734020, 62753569113, 62575690487, 62397099444, 62217797246, 62037785118, 61857064245, 61675635723, 61493500662, 61310660130,
  61127115157, 60942866733, 60757915809, 60572263295, 60385910062, 60198856886, 60011104557, 59822653824, 59633505394, 59443659933,
  59253118065, 59061881047, 58869950652, 58677327244, 58484011259, 58290002974, 58095302620, 57899910504, 57703826766, 57507051501,
  57309585489, 57111428726, 56912581160, 56713042691, 56512813171, 56311892402, 56110280136, 55907976207, 55704980264, 55501291903,
  55296910668, 55091836188, 54886067896, 54679605170, 54472447476, 54264594076, 54056044616, 53846798384, 53636854457, 53426211849,
  53214869512, 53002826330, 52790081284, 52576633123, 52362480528, 52147622108, 51932056400, 51715782038, 51498797405, 51281100807,
  51062690467, 50843564791, 50623721971, 50403159711, 50181876045, 49959868818, 49737135606, 49513674202, 49289481955, 49064556505,
  48838894939, 48612494528, 48385352345, 48157465323, 47928830298, 47699443942, 47469302758, 47238403130, 47006741287, 46774313301,
  46541115089, 46307142353, 46072390795, 45836855726, 45600532248, 45363415243, 45125499356, 44886778980, 44647248246, 44406900994,
  44165730762, 43923730759, 43680893927, 43437212709, 43192679132, 42947284768, 42701020688, 42453877411, 42205844849, 41956912234,
  41707068067, 41456299932, 41204594421, 40951936984, 40698311725, 40443701157, 40188085839, 39931443926, 39673750509, 39414975890,
  39155725623, 38896007630, 38635808532, 38375109344, 38113918009, 37852231645, 37590140948, 37327471617, 37064303939, 36800634901,
  36536461451, 36271780493, 36006588890, 35740883459, 35474660975, 35207912262, 34940639908, 34672840544, 34404510754, 34135647070,
  33866245972, 33596297699, 33325804823, 33054763662, 32783170492, 32511021503, 32238306374, 31965027664, 31691181409, 31416763553,
  31141769988, 30866196539, 30590038963, 30313292943, 30035947165, 29758004103, 29479459218, 29200307891, 28920545422, 28640167030,
  28359255621, 28077879573, 27795857548, 27513199158, 27229884124, 26945906945, 26661277409, 26375974428, 26089992209, 25803419868,
  25516156213, 25228195063, 24939530142, 24650155012, 24360063118, 24069247782, 23777719302, 23485453516, 23192443302, 22898681344,
  22604178196, 22308908179, 22012863503, 21716054876, 21418455360, 21120114147, 20820984379, 20521037801, 20220265407, 19918657919,
  19616205841, 19312920283, 19008770334, 18703745712, 18397835877, 18091029948, 17783339237, 17474729729, 17165189569, 16854706568,
  16543302468, 16230948119, 15917578138, 15603233073, 15287886452, 14971501160, 14654103056, 14335631980, 14016123356, 13695502789,
  13373791479, 13050960635, 12726989435, 12401861968, 12075553961, 11748039937, 11419300998, 11089313510, 10758052974, 10425495665,
  10091609272, 9756389759, 9419781795, 9081753551, 8742271468, 8401299813, 8058800392, 7714733424, 7369055354, 7021720757,
  6672680294, 6321892519, 5969285568, 5614797642, 5258361714, 4899904261, 4539344594, 4176594287, 3811554780, 3444120511,
  3074160387, 2701533442, 2326077573, 1947603196, 1565887789, 1180659692, 791587126, 398249626, 0]

private def eVec130 : List Nat :=
[0, 4009318, 8014911, 12016739, 16014762, 20008941, 23999237, 27985611, 31968023, 35946434,
  39920806, 43891099, 47857274, 51819294, 55777119, 59730710, 63680029, 67625038, 71565698, 75501971,
  79433819, 83361204, 87284087, 91202431, 95116198, 99025350, 102929850, 106829660, 110724742, 114615059,
  118500573, 122381248, 126257046, 130127930, 133993863, 137854808, 141710728, 145561587, 149407348, 153247975,
  157083430, 160913678, 164738682, 168558406, 172372814, 176181870, 179985538, 183783782, 187576566, 191363855,
  195145613, 198921805, 202692395, 206457349, 210216629, 213970203, 217718034, 221460088, 225196330, 228926725,
  232651239, 236369836, 240082484, 243789146, 247489790, 251184380, 254872883, 258555265, 262231491, 265901529,
  269565344, 273222904, 276874173, 280519120, 284157710, 287789911, 291415690, 295035013, 298647847, 302254161,
  305853920, 309447094, 313033648, 316613551, 320186770, 323753274, 327313029, 330866005, 334412169, 337951490,
  341483936, 345009475, 348528075, 352039706, 355544337, 359041935, 362532471, 366015912, 369492229, 372961390,
  376423365, 379878123, 383325634, 386765868, 390198794, 393624383, 397042604, 400453427, 403856822, 407252761,
  410641213, 414022149, 417395539, 420761355, 424119567, 427470146, 430813063, 434148289, 437475796, 440795556,
  444107539, 447411717, 450708062, 453996545, 457277140, 460549817, 463814550, 467071310, 470320069, 473560800,
  476793477, 480018071, 483234555, 486442902, 489643086, 492835080, 496018856, 499194389, 502361651, 505520617,
  508671260, 511813554, 514947473, 518072991, 521190082, 524298721, 527398881, 530490539, 533573667, 536648242,
  539714237, 542771628, 545820390, 548860498, 551891928, 554914655, 557928654, 560933902, 563930373, 566918045,
  569896893, 572866892, 575828021, 578780254, 581723569, 584657941, 587583348, 590499767, 593407175, 596305548,
  599194864, 602075100, 604946234, 607808244, 610661106, 613504799, 616339300, 619164589, 621980642, 624787438,
  627584956, 630373174, 633152071, 635921625, 638681816, 641432622, 644174022, 646905997, 649628524, 652341584,
  655045156, 657739220, 660423756, 663098743, 665764163, 668419994, 671066218, 673702814, 676329764, 678947048,
  681554646, 684152541, 686740712, 689319141, 691887810, 694446699, 696995790, 699535066, 702064507, 704584096,
  707093814, 709593644, 712083569, 714563569, 717033629, 719493731, 721943856, 724383989, 726814113, 729234209,
  731644263, 734044256, 736434173, 738813997, 741183713, 743543302, 745892751, 748232043, 750561162, 752880092,
  755188818, 757487325, 759775597, 762053619, 764321377, 766578855, 768826038, 771062912, 773289463, 775505676,
  777711536, 779907030, 782092143, 784266862, 786431172, 788585061, 790728514, 792861519, 794984062, 797096129,
  799197708, 801288786, 803369350, 805439388, 807498886, 809547833, 811586216, 813614023, 815631242, 817637862,
  819633869, 821619253, 823594002, 825558105, 827511550, 829454327, 831386424, 833307830, 835218534, 837118527,
  839007796, 840886333, 842754126, 844611166, 846457442, 848292945, 850117664, 851931590, 853734714, 855527026,
  857308517, 859079178, 860838999, 862587971, 864326087, 866053337, 867769713, 869475206, 871169808, 872853511,
  874526306, 876188187, 877839144, 879479171, 881108260, 882726404, 884333594, 885929825, 887515088, 889089378,
  890652687, 892205008, 893746336, 895276663, 896795983, 898304291, 899801579, 901287843, 902763076, 904227272,
  905680427, 907122535, 908553589, 909973586, 911382520, 912780386, 914167180, 915542896, 916907530, 918261078,
  919603535, 920934897, 922255160, 923564320, 924862373, 926149316, 927425145, 928689856, 929943446, 931185911,
  932417250, 933637458, 934846533, 936044472, 937231272, 938406932, 939571448, 940724818, 941867040, 942998113,
  944118033, 945226800, 946324412, 947410867, 948486164, 949550302, 950603279, 951645094, 952675746, 953695235,
  954703560, 955700720, 956686715, 957661545, 958625208, 959577706, 960519038, 961449205, 962368205, 963276041,
  964172713, 965058220, 965932565, 966795747, 967647768, 968488628, 969318330, 970136874, 970944262, 971740495,
  972525576, 973299505, 974062285, 974813918, 975554406, 976283752, 977001958, 977709025, 978404958, 979089759,
  979763430, 980425975, 981077397, 981717698, 982346883, 982964955, 983571917, 984167774, 984752528, 985326185,
  985888747, 986440219, 986980606, 987509912, 988028141, 988535298, 989031388, 989516415, 989990386, 990453303,
  990905174, 991346003, 991775796, 992194558, 992602295, 992999013, 993384717, 993759414, 994123110, 994475811,
  994817523, 995148253, 995468007, 995776793, 996074616, 996361484, 996637404, 996902383, 997156428, 997399546,
  997631746, 997853034, 998063418, 998262906, 998451507, 998629227, 998796075, 998952059, 999097188, 999231470,
  999354914, 999467527, 999569320, 999660300, 999740477, 999809860, 999868458, 999916280, 999953336, 999979635,
  999995186, 1000000000, 999994086, 999977454, 999950114, 999912076, 999863350, 999803947, 999733877, 999653151,
  999561778, 999459770, 999347138, 999223891, 999090043, 998945602, 998790582, 998624992, 998448844, 998262150,
  998064921, 997857170, 997638907, 997410145, 997170895, 996921171, 996660983, 996390344, 996109267, 995817765,
  995515849, 995203533, 994880829, 994547750, 994204310, 993850521, 993486397, 993111951, 992727197, 992332147,
  991926817, 991511219, 991085368, 990649277, 990202960, 989746433, 989279708, 988802801, 988315725, 987818497,
  987311129, 986793638, 986266037, 985728342, 985180569, 984622732, 984054846, 983476928, 982888992, 982291054,
  981683130, 981065236, 980437387, 979799600, 979151891, 978494275, 977826770, 977149391, 976462156, 975765080,
  975058180, 974341474, 973614977, 972878707, 972132682, 971376917, 970611430, 969836239, 969051361, 968256813,
  967452614, 966638780, 965815329, 964982280, 964139649, 963287456, 962425718, 961554453, 960673680, 959783416,
  958883681, 957974492, 957055869, 956127830, 955190393, 954243578, 953287403, 952321887, 951347049, 950362908,
  949369484, 948366795, 947354861, 946333702, 945303336, 944263783, 943215063, 942157195, 941090199, 940014095,
  938928902, 937834641, 936731332, 935618993, 934497646, 933367311, 932228008, 931079756, 929922577, 928756490,
  927581517, 926397677, 925204991, 924003479, 922793163, 921574063, 920346199, 919109592, 917864264, 916610235,
  915347526, 914076158, 912796151, 911507528, 910210309, 908904515, 907590167, 906267287, 904935896, 903596015,
  902247666, 900890869, 899525647, 898152022, 896770014, 895379646, 893980941, 892573920, 891158607, 889735023,
  888303192, 886863136, 885414879, 883958444, 882493854, 881021133, 879540303, 878051390, 876554416, 875049406,
  873536383, 872015372, 870486397, 868949482, 867404652, 865851932, 864291345, 862722917, 861146672, 859562635,
  857970832, 856371287, 854764025, 853149071, 851526452, 849896191, 848258315, 846612849, 844959818, 843299249,
  841631165, 839955594, 838272561, 836582092, 834884212, 833178947, 831466324, 829746367, 828019104, 826284560,
  824542761, 822793734, 821037503, 819274096, 817503539, 815725857, 813941077, 812149226, 810350328, 808544412,
  806731501, 804911624, 803084807, 801251075, 799410454, 797562972, 795708655, 793847528, 791979618, 790104952,
  788223555, 786335454, 784440675, 782539245, 780631189, 778716535, 776795307, 774867533, 772933239, 770992450,
  769045194, 767091495, 765131381, 763164878, 761192011, 759212806, 757227290, 755235489, 753237428, 751233134,
  749222633, 747205950, 745183111, 743154143, 741119071, 739077920, 737030717, 734977487, 732918256, 730853050,
  728781893, 726704813, 724621833, 722532980, 720438280, 718337756, 716231436, 714119343, 712001504, 709877943,
  707748686, 705613758, 703473184, 701326988, 699175196, 697017833, 694854923, 692686492, 690512564, 688333163,
  686148315, 683958044, 681762374, 679561331, 677354937, 675143219, 672926199, 670703903, 668476354, 666243577,
  664005595, 661762449, 659514178, 657260822, 655002420, 652739011, 650470633, 648197324, 645919123, 643636067,
  641348193, 639055539, 636758140, 634456035, 632149258, 629837847, 627521835, 625201260, 622876155, 620546557,
  618212498, 615874015, 613531140, 611183908, 608832351, 606476504, 604116400, 601752070, 599383548, 597010866,
  594634055, 592253148, 589868176, 587479171, 585086163, 582689182, 580288261, 577883429, 575474716, 573062151,
  570645766, 568225588, 565801647, 563373973, 560942593, 558507537, 556068832, 553626507, 551180590, 548731107,
  546278087, 543821557, 541361544, 538898074, 536431175, 533960872, 531487192, 529010160, 526529803, 524046146,
  521559215, 519069034, 516575628, 514079024, 511579244, 509076313, 506570257, 504061098, 501548861, 499033569,
  496515246, 493993915, 491469599, 488942321, 486412105, 483878972, 481342945, 478804046, 476262298, 473717722,
  471170340, 468620174, 466067245, 463511574, 460953182, 458392091, 455828321, 453261893, 450692826, 448121143,
  445546862, 442970003, 440390587, 437808632, 435224160, 432637188, 430047737, 427455825, 424861471, 422264694,
  419665512, 417063945, 414460010, 411853726, 409245110, 406634181, 404020957, 401405455, 398787692, 396167687,
  393545455, 390921015, 388294384, 385665578, 383034614, 380401508, 377766277, 375128938, 372489507, 369847999,
  367204430, 364558818, 361911176, 359261522, 356609870, 353956235, 351300634, 348643081, 345983591, 343322179,
  340660767, 337999355, 335337943, 332676531, 330015119, 327353707, 324692295, 322030883, 319369471, 316708059,
  314046647, 311385235, 308723823, 306062411, 303400999, 300739587, 298078175, 295416763, 292755351, 290093939,
  287432527, 284771115, 282109703, 279448291, 276786879, 274125467, 271464055, 268802643, 266141231, 263479819,
  260818407, 258156995, 255495583, 252834171, 250172759, 247511347, 244849935, 242188523, 239527111, 236865699,
  234204287, 231542875, 228881463, 226220051, 223558639, 220897227, 218235815, 215574403, 212912991, 210251579,
  207590167, 204928755, 202267343, 199605931, 196944519, 194283107, 191621695, 188960283, 186298871, 183637459,
  180976047, 178314635, 175653223, 172991811, 170330399, 167668987, 165007575, 162346163, 159684751, 157023339,
  154361927, 151700515, 149039103, 146377691, 143716279, 141054867, 138393455, 135732043, 133070631, 130409219,
  127747807, 125086395, 122424983, 119763571, 117102159, 114440747, 111779335, 109117923, 106456511, 103795099,
  101133687, 98472275, 95810863, 93149451, 90488039, 87826627, 85165215, 82503803, 79842390, 77180977,
  74519564, 71858151, 69196738, 66535325, 63873912, 61212499, 58551086, 55889673, 53228260, 50566847,
  47905434, 45244021, 42582608, 39921195, 37259782, 34598369, 31936956, 29275543, 26614130, 23952717,
  21291304, 18629891, 15968478, 13307065, 10645652, 7984239, 5322826, 2661413, 0]

private def u130 : List Nat :=
[0, 348470129, 696220752, 1043251870, 1389563483, 1735155591, 2080028195, 2424181294, 2767614888, 3110328977,
  3452323561, 3793598640, 4134154214, 4473990283, 4813106847, 5151503906, 5489181460, 5826139509, 6162378053, 6497897092,
  6832696626, 7166776655, 7500137179, 7832778198, 8164699712, 8495901721, 8826384225, 9156147224, 9485190718, 9813514707,
  10141119191, 10468004169, 10794169642, 11119615610, 11444342073, 11768349031, 12091636483, 12414204430, 12736052872, 13057181808,
  13377591239, 13697281165, 14016251585, 14334502500, 14652033910, 14968845814, 15284938213, 15600311107, 15914964495, 16228898378,
  16542112755, 16854607627, 17166382993, 17477438854, 17787775209, 18097392059, 18406289403, 18714467242, 19021925575, 19328664403,
  19634683725, 19939983542, 20244563853, 20548424659, 20851565959, 21153987754, 21455690043, 21756672827, 22056936105, 22356479878,
  22655304146, 22953408908, 23250794165, 23547459917, 23843406163, 24138632904, 24433140140, 24726927871, 25019996097, 25312344817,
  25603974032, 25894883742, 26185073947, 26474544647, 26763295842, 27051327533, 27338639719, 27625232400, 27911105576, 28196259248,
  28480693415, 28764408077, 29047403235, 29329678888, 29611235037, 29892071681, 30172188821, 30451586456, 30730264587, 31008223214,
  31285462336, 31561981954, 31837782068, 32112862678, 32387223784, 32660865386, 32933787483, 33205990076, 33477473165, 33748236750,
  34018280831, 34287605408, 34556210481, 34824096050, 35091262115, 35357708676, 35623435733, 35888443285, 36152731333, 36416299877,
  36679148917, 36941278453, 37202688484, 37463379011, 37723350034, 37982601552, 38241133566, 38498946075, 38756039080, 39012412580,
  39268066575, 39523001066, 39777216052, 40030711533, 40283487509, 40535543980, 40786880945, 41037498405, 41287396361, 41536574810,
  41785033754, 42032773192, 42279793124, 42526093550, 42771674470, 43016535884, 43260677792, 43504100194, 43746803090, 43988786479,
  44230050362, 44470594738, 44710419607, 44949524969, 45187910825, 45425577174, 45662524015, 45898751349, 46134259176, 46369047496,
  46603116309, 46836465614, 47069095412, 47301005702, 47532196485, 47762667760, 47992419528, 48221451788, 48449764541, 48677357786,
  48904231524, 49130385754, 49355820477, 49580535693, 49804531401, 50027807602, 50250364296, 50472201483, 50693319163, 50913717336,
  51133396002, 51352355161, 51570594814, 51788114961, 52004915601, 52220996735, 52436358364, 52651000487, 52864923104, 53078126216,
  53290609823, 53502373926, 53713418524, 53923743618, 54133349208, 54342235294, 54550401876, 54757848955, 54964576531, 55170584604,
  55375873175, 55580442244, 55784291811, 55987421876, 56189832440, 56391523503, 56592495065, 56792747126, 56992279687, 57191092747,
  57389186307, 57586560367, 57783214928, 57979149989, 58174365550, 58368861612, 58562638175, 58755695239, 58948032804, 59139650869,
  59330549435, 59520728502, 59710188070, 59898928139, 60086948709, 60274249779, 60460831350, 60646693421, 60831835993, 61016259065,
  61199962636, 61382946707, 61565211277, 61746756346, 61927581914, 62107687980, 62287074544, 62465741606, 62643689165, 62820917221,
  62997425773, 63173214821, 63348284365, 63522634404, 63696264937, 63869175964, 64041367484, 64212839497, 64383592003, 64553625001,
  64722938490, 64891532470, 65059406940, 65226561899, 65392997347, 65558713284, 65723709709, 65887986621, 66051544020, 66214381906,
  66376500277, 66537899134, 66698578476, 66858538302, 67017778612, 67176299406, 67334100683, 67491182443, 67647544685, 67803187410,
  67958110617, 68112314305, 68265798475, 68418563126, 68570608259, 68721933873, 68872539968, 69022426544, 69171593602, 69320041141,
  69467769161, 69614777663, 69761066647, 69906636113, 70051486062, 70195616494, 70339027410, 70481718810, 70623690694, 70764943064,
  70905475920, 71045289262, 71184383092, 71322757410, 71460412218, 71597347516, 71733563306, 71869059588, 72003836364, 72137893634,
  72271231400, 72403849664, 72535748426, 72666927688, 72797387452, 72927127718, 73056148489, 73184449765, 73312031549, 73438893841,
  73565036644, 73690459959, 73815163787, 73939148130, 74062412990, 74184958368, 74306784265, 74427890683, 74548277623, 74667945087,
  74786893076, 74905121591, 75022630634, 75139420205, 75255490305, 75370840935, 75485472096, 75599383788, 75712576012, 75825048767,
  75936802054, 76047835873, 76158150223, 76267745104, 76376620516, 76484776457, 76592212927, 76698929925, 76804927449, 76910205498,
  77014764070, 77118603163, 77221722776, 77324122907, 77425803553, 77526764712, 77627006382, 77726528560, 77825331243, 77923414429,
  78020778115, 78117422298, 78213346975, 78308552143, 78403037798, 78496803938, 78589850559, 78682177658, 78773785232, 78864673277,
  78954841790, 79044290768, 79133020207, 79221030105, 79308320458, 79394891263, 79480742517, 79565874217, 79650286360, 79733978944,
  79816951965, 79899205421, 79980739310, 80061553629, 80141648377, 80221023551, 80299679150, 80377615172, 80454831615, 80531328478,
  80607105761, 80682163462, 80756501581, 80830120118, 80903019072, 80975198444, 81046658234, 81117398443, 81187419071, 81256720120,
  81325301592, 81393163487, 81460305808, 81526728558, 81592431738, 81657415352, 81721679403, 81785223894, 81848048829, 81910154211,
  81971540045, 82032206336, 82092153088, 82151380306, 82209887996, 82267676163, 82324744813, 82381093951, 82436723585, 82491633720,
  82545824364, 82599295523, 82652047204, 82704079415, 82755392163, 82805985456, 82855859301, 82905013707, 82953448681, 83001164231,
  83048160365, 83094437092, 83139994419, 83184832354, 83228950906, 83272350082, 83315029891, 83356990340, 83398231436, 83438753187,
  83478555601, 83517638684, 83556002442, 83593646882, 83630572010, 83666777831, 83702264350, 83737031571, 83771079498, 83804408134,
  83837017482, 83868907544, 83900078320, 83930529810, 83960262013, 83989274927, 84017568549, 84045142874, 84071997897, 84098133610,
  84123550005, 84148247072, 84172224798, 84195483170, 84218022173, 84239841790, 84260942004, 84281322796, 84300984147, 84319926037,
  84338148444, 84355651347, 84372434725, 84388498555, 84403842814, 84418467481, 84432372532, 84445557946, 84458023700, 84469769772,
  84480796141, 84491102786, 84500689686, 84509556821, 84517704172, 84525131720, 84531839447, 84537827336, 84543095372, 84547643539,
  84551471823, 84554580212, 84556968693, 84558637256, 84559585891, 84559814590, 84559323346, 84558112153, 84556181007, 84553529905,
  84550158845, 84546067827, 84541256852, 84535725922, 84529475041, 84522504216, 84514813453, 84506402761, 84497272150, 84487421631,
  84476851218, 84465560926, 84453550770, 84440820769, 84427370941, 84413201307, 84398311889, 84382702710, 84366373795, 84349325169,
  84331556860, 84313068895, 84293861305, 84273934119, 84253287370, 84231921090, 84209835312, 84187030071, 84163505403, 84139261343,
  84114297928, 84088615196, 84062213185, 84035091933, 84007251480, 83978691865, 83949413127, 83919415306, 83888698443, 83857262577,
  83825107748, 83792233995, 83758641358, 83724329876, 83689299587, 83653550529, 83617082739, 83579896254, 83541991108, 83503367336,
  83464024971, 83423964044, 83383184585, 83341686622, 83299470182, 83256535290, 83212881968, 83168510236, 83123420112, 83077611610,
  83031084744, 82983839522, 82935875950, 82887194031, 82837793763, 82787675142, 82736838159, 82685282801, 82633009049, 82580016882,
  82526306271, 82471877183, 82416729580, 82360863416, 82304278641, 82246975197, 82188953019, 82130212035, 82070752165, 82010573320,
  81949675404, 81888058310, 81825721922, 81762666114, 81698890749, 81634395678, 81569180739, 81503245758, 81436590547, 81369214901,
  81301118600, 81232301405, 81162763097, 81092503473, 81021522349, 80949819556, 80877394942, 80804248370, 80730379724, 80655788899,
  80580475804, 80504440363, 80427682514, 80350202208, 80271999410, 80193074098, 80113426262, 80033055904, 79951963037, 79870147687,
  79787609889, 79704349691, 79620367149, 79535662329, 79450235307, 79364086169, 79277215008, 79189621926, 79101307033, 79012270446,
  78922512290, 78832032697, 78740831806, 78648909760, 78556266711, 78462902814, 78368818231, 78274013126, 78178487670, 78082242038,
  77985276407, 77887590959, 77789185883, 77690061382, 77590217658, 77489654917, 77388373364, 77286373205, 77183654646, 77080217894,
  76976063153, 76871190633, 76765600542, 76659293086, 76552268468, 76444526889, 76336068547, 76226893637, 76117002350, 76006394873,
  75895071389, 75783032076, 75670277108, 75556806653, 75442620873, 75327719924, 75212103957, 75095773116, 74978727542, 74860967365,
  74742492708, 74623303684, 74503400397, 74382782943, 74261451407, 74139405862, 74016646372, 73893172988, 73768985751, 73644084687,
  73518469812, 73392141125, 73265098615, 73137342257, 73008872007, 72879687808, 72749789586, 72619177248, 72487850687, 72355809774,
  72223054365, 72089584293, 71955399372, 71820499395, 71684884133, 71548553335, 71411506725, 71273744003, 71135264843, 70996068893,
  70856155774, 70715525077, 70574176364, 70432109168, 70289322988, 70145817291, 70001591507, 69856645029, 69710977214, 69564587376,
  69417474789, 69269638682, 69121078237, 68971792589, 68821780821, 68671041962, 68519574984, 68367378798, 68214452249, 68060794116,
  67906403102, 67751277833, 67595416850, 67438818601, 67281481435, 67123403592, 66964583189, 66805018210, 66644706485, 66483645670,
  66321833211, 66159271230, 65995961895, 65831907254, 65667109194, 65501569647, 65335290509, 65168274359, 65000522415, 64832036504,
  64662818415, 64492869900, 64322192674, 64150788415, 63978658762, 63805805318, 63632229603, 63457933144, 63282917432, 63107183920,
  62930734022, 62753569115, 62575690489, 62397099446, 62217797248, 62037785120, 61857064247, 61675635725, 61493500664, 61310660132,
  61127115159, 60942866735, 60757915811, 60572263297, 60385910064, 60198856888, 60011104559, 59822653826, 59633505396, 59443659935,
  59253118067, 59061881049, 58869950654, 58677327246, 58484011261, 58290002976, 58095302622, 57899910506, 57703826768, 57507051503,
  57309585491, 57111428728, 56912581162, 56713042693, 56512813173, 56311892404, 56110280138, 55907976209, 55704980266, 55501291905,
  55296910670, 55091836190, 54886067898, 54679605172, 54472447478, 54264594078, 54056044618, 53846798386, 53636854459, 53426211850,
  53214869513, 53002826331, 52790081285, 52576633124, 52362480529, 52147622109, 51932056401, 51715782039, 51498797406, 51281100808,
  51062690468, 50843564792, 50623721972, 50403159712, 50181876046, 49959868819, 49737135607, 49513674203, 49289481956, 49064556506,
  48838894940, 48612494529, 48385352346, 48157465324, 47928830299, 47699443943, 47469302759, 47238403131, 47006741288, 46774313302,
  46541115090, 46307142354, 46072390796, 45836855727, 45600532249, 45363415244, 45125499357, 44886778981, 44647248247, 44406900995,
  44165730763, 43923730760, 43680893928, 43437212710, 43192679133, 42947284769, 42701020689, 42453877412, 42205844850, 41956912235,
  41707068068, 41456299933, 41204594422, 40951936985, 40698311726, 40443701158, 40188085840, 39931443927, 39673750510, 39414975891,
  39155725624, 38896007631, 38635808533, 38375109345, 38113918010, 37852231646, 37590140949, 37327471618, 37064303940, 36800634902,
  36536461452, 36271780494, 36006588891, 35740883460, 35474660976, 35207912263, 34940639909, 34672840545, 34404510755, 34135647071,
  33866245973, 33596297700, 33325804824, 33054763663, 32783170493, 32511021504, 32238306375, 31965027665, 31691181410, 31416763554,
  31141769989, 30866196540, 30590038964, 30313292944, 30035947166, 29758004104, 29479459219, 29200307892, 28920545423, 28640167031,
  28359255622, 28077879574, 27795857549, 27513199159, 27229884125, 26945906946, 26661277410, 26375974429, 26089992210, 25803419869,
  25516156214, 25228195064, 24939530143, 24650155013, 24360063119, 24069247783, 23777719303, 23485453517, 23192443303, 22898681345,
  22604178197, 22308908180, 22012863504, 21716054877, 21418455361, 21120114148, 20820984380, 20521037802, 20220265408, 19918657920,
  19616205842, 19312920284, 19008770335, 18703745713, 18397835878, 18091029949, 17783339238, 17474729730, 17165189570, 16854706569,
  16543302469, 16230948120, 15917578139, 15603233074, 15287886453, 14971501161, 14654103057, 14335631981, 14016123357, 13695502790,
  13373791480, 13050960636, 12726989436, 12401861969, 12075553962, 11748039938, 11419300999, 11089313511, 10758052975, 10425495666,
  10091609273, 9756389760, 9419781796, 9081753552, 8742271469, 8401299814, 8058800393, 7714733425, 7369055355, 7021720758,
  6672680295, 6321892520, 5969285569, 5614797643, 5258361715, 4899904262, 4539344595, 4176594288, 3811554781, 3444120512,
  3074160388, 2701533443, 2326077574, 1947603197, 1565887790, 1180659693, 791587127, 398249627, 0]

private def c169_out : List Nat :=
[0, 326920909, 653205883, 978854640, 1303866899, 1628242379, 1951980800, 2275081882, 2597545347, 2919370917,
  3240558315, 3561107264, 3881017488, 4200288711, 4518920660, 4836913060, 5154265639, 5470978124, 5787050243, 6102481725,
  6417272300, 6731421698, 7044929650, 7357795888, 7670020144, 7981602151, 8292541643, 8602838355, 8912492022, 9221502379,
  9529869163, 9837592112, 10144670963, 10451105455, 10756895327, 11062040319, 11366540172, 11670394627, 11973603426, 12276166312,
  12578083028, 12879353319, 13179976929, 13479953604, 13779283090, 14077965133, 14375999482, 14673385884, 14970124089, 15266213846,
  15561654905, 15856447018, 16150589936, 16444083411, 16736927196, 17029121045, 17320664713, 17611557954, 17901800525, 18191392181,
  18480332680, 18768621780, 19056259239, 19343244816, 19629578271, 19915259364, 20200287857, 20484663512, 20768386091, 21051455357,
  21333871074, 21615633007, 21896740921, 22177194582, 22456993756, 22736138210, 23014627713, 23292462033, 23569640939, 23846164201,
  24122031590, 24397242877, 24671797833, 24945696232, 25218937846, 25491522449, 25763449816, 26034719722, 26305331943, 26575286255,
  26844582435, 27113220261, 27381199512, 27648519966, 27915181403, 28181183603, 28446526348, 28711209419, 28975232598, 29238595668,
  29501298412, 29763340615, 30024722061, 30285442536, 30545501826, 30804899717, 31063635997, 31321710454, 31579122876, 31835873052,
  32091960772, 32347385827, 32602148007, 32856247104, 33109682910, 33362455218, 33614563822, 33866008516, 34116789094, 34366905352,
  34616357086, 34865144092, 35113266167, 35360723109, 35607514717, 35853640789, 36099101125, 36343895526, 36588023792, 36831485724,
  37074281125, 37316409797, 37557871543, 37798666167, 38038793474, 38278253269, 38517045357, 38755169545, 38992625639, 39229413447,
  39465532777, 39700983437, 39935765237, 40169877987, 40403321497, 40636095579, 40868200044, 41099634704, 41330399372, 41560493862,
  41789917987, 42018671563, 42246754404, 42474166327, 42700907148, 42926976684, 43152374753, 43377101173, 43601155763, 43824538342,
  44047248731, 44269286750, 44490652220, 44711344964, 44931364803, 45150711561, 45369385062, 45587385130, 45804711589, 46021364265,
  46237342984, 46452647573, 46667277859, 46881233670, 47094514834, 47307121180, 47519052538, 47730308738, 47940889610, 48150794986,
  48360024698, 48568578578, 48776456460, 48983658177, 49190183563, 49396032453, 49601204682, 49805700087, 50009518503, 50212659768,
  50415123719, 50616910195, 50818019034, 51018450075, 51218203159, 51417278125, 51615674815, 51813393069, 52010432730, 52206793640,
  52402475642, 52597478580, 52791802297, 52985446638, 53178411448, 53370696573, 53562301858, 53753227150, 53943472295, 54133037141,
  54321921536, 54510125328, 54697648365, 54884490497, 55070651573, 55256131443, 55440929958, 55625046968, 55808482325, 55991235881,
  56173307487, 56354696996, 56535404262, 56715429137, 56894771476, 57073431132, 57251407960, 57428701816, 57605312555, 57781240033,
  57956484106, 58131044631, 58304921466, 58478114468, 58650623495, 58822448406, 58993589060, 59164045317, 59333817036, 59502904078,
  59671306304, 59839023574, 60006055751, 60172402697, 60338064275, 60503040348, 60667330779, 60830935433, 60993854175, 61156086869,
  61317633381, 61478493578, 61638667326, 61798154492, 61956954944, 62115068550, 62272495178, 62429234698, 62585286980, 62740651894,
  62895329310, 63049319100, 63202621136, 63355235291, 63507161437, 63658399448, 63808949198, 63958810561, 64107983413, 64256467630,
  64404263087, 64551369662, 64697787232, 64843515675, 64988554870, 65132904696, 65276565032, 65419535759, 65561816757, 65703407908,
  65844309094, 65984520197, 66124041101, 66262871689, 66401011845, 66538461454, 66675220402, 66811288574, 66946665857, 67081352138,
  67215347304, 67348651243, 67481263844, 67613184996, 67744414588, 67874952511, 68004798655, 68133952912, 68262415173, 68390185330,
  68517263276, 68643648904, 68769342108, 68894342781, 69018650818, 69142266114, 69265188564, 69387418063, 69508954508, 69629797795,
  69749947820, 69869404481, 69988167675, 70106237300, 70223613254, 70340295435, 70456283742, 70571578073, 70686178327, 70800084403,
  70913296201, 71025813620, 71137636559, 71248764918, 71359198596, 71468937493, 71577981508, 71686330541, 71793984491, 71900943257,
  72007206739, 72112774835, 72217647443, 72321824462, 72425305789, 72528091322, 72630180957, 72731574591, 72832272121, 72932273442,
  73031578450, 73130187041, 73228099111, 73325314556, 73421833271, 73517655152, 73612780096, 73707207999, 73800938757, 73893972267,
  73986308427, 74077947134, 74168888286, 74259131781, 74348677519, 74437525399, 74525675321, 74613127185, 74699880893, 74785936347,
  74871293450, 74955952104, 75039912214, 75123173685, 75205736422, 75287600332, 75368765322, 75449231301, 75528998177, 75608065860,
  75686434261, 75764103292, 75841072865, 75917342894, 75992913293, 76067783978, 76141954866, 76215425874, 76288196920, 76360267924,
  76431638807, 76502309490, 76572279896, 76641549949, 76710119573, 76777988695, 76845157241, 76911625138, 76977392316, 77042458704,
  77106824233, 77170488835, 77233452443, 77295714990, 77357276410, 77418136639, 77478295614, 77537753271, 77596509549, 77654564386,
  77711917722, 77768569497, 77824519653, 77879768131, 77934314873, 77988159823, 78041302925, 78093744123, 78145483361, 78196520586,
  78246855742, 78296488777, 78345419636, 78393648267, 78441174617, 78487998634, 78534120265, 78579539458, 78624256161, 78668270322,
  78711581888, 78754190808, 78796097029, 78837300498, 78877801163, 78917598971, 78956693868, 78995085799, 79032774710, 79069760546,
  79106043251, 79141622768, 79176499039, 79210672005, 79244141606, 79276907782, 79308970469, 79340329605, 79370985124, 79400936959,
  79430185041, 79458729300, 79486569664, 79513706058, 79540138405, 79565866626, 79590890639, 79615210360, 79638825701, 79661736571,
  79683942877, 79705444521, 79726241402, 79746333415, 79765720451, 79784402397, 79802379133, 79819650537, 79836216479, 79852076825,
  79867231434, 79881680159, 79895422845, 79908459330, 79920789443, 79932413027, 79943329939, 79953540052, 79963043251, 79971839435,
  79979928513, 79987310406, 79993985047, 79999952380, 80005212361, 80009764955, 80013610139, 80016747901, 80019178238, 80020901159,
  80021916681, 80022224831, 80021825646, 80020719172, 80018905465, 80016384589, 80013156617, 80009221630, 80004579719, 79999230984,
  79993175532, 79986413478, 79978944945, 79970770064, 79961888973, 79952301816, 79942008745, 79931009919, 79919305503, 79906895668,
  79893780592, 79879960460, 79865435461, 79850205790, 79834271650, 79817633247, 79800290794, 79782244509, 79763494613, 79744041334,
  79723884905, 79703025563, 79681463549, 79659199107, 79636232486, 79612563939, 79588193722, 79563122094, 79537349319, 79510875663,
  79483701396, 79455826790, 79427252119, 79397977661, 79368003696, 79337330506, 79305958374, 79273887587, 79241118432, 79207651198,
  79173486176, 79138623657, 79103063934, 79066807301, 79029854052, 78992204482, 78953858887, 78914817562, 78875080803, 78834648905,
  78793522164, 78751700874, 78709185330, 78665975825, 78622072655, 78577476121, 78532186520, 78486204149, 78439529303, 78392162274,
  78344103352, 78295352824, 78245910974, 78195778087, 78144954444, 78093440322, 78041235995, 77988341732, 77934757799, 77880484458,
  77825521966, 77769870575, 77713530533, 77656502082, 77598785461, 77540380901, 77481288629, 77421508866, 77361041826, 77299887720,
  77238046752, 77175519119, 77112305012, 77048404613, 76983818096, 76918545630, 76852587373, 76785943477, 76718614083, 76650599325,
  76581899327, 76512514203, 76442444058, 76371688987, 76300249075, 76228124396, 76155315012, 76081820975, 76007642324, 75932779086,
  75857231276, 75780998894, 75704081930, 75626480356, 75548194133, 75469223206, 75389567504, 75309226941, 75228201414, 75146490804,
  75064094974, 74981013769, 74897247014, 74812794517, 74727656063, 74641831418, 74555320327, 74468122511, 74380237668, 74291665471,
  74202405568, 74112457579, 74021821098, 73930495688, 73838480883, 73745776184, 73652381059, 73558294940, 73463517223, 73368047263,
  73271884373, 73175027823, 73077476834, 72979230577, 72880288170, 72780648670, 72680311071, 72579274298, 72477537199, 72375098537,
  72271956979, 72168111081, 72063559268, 71958303411, 71852345725, 71745688574, 71638333748, 71530283016, 71421538101, 71312100730,
  71201972609, 71091155421, 70979650830, 70867460453, 70754585910, 70641028801, 70526790704, 70411873177, 70296277729, 70180005822,
  70063058950, 69945438641, 69827146291, 69708183249, 69588550951, 69468250787, 69347284152, 69225652561, 69103357308, 68980399639,
  68856780805, 68732502096, 68607564720, 68481969865, 68355718696, 68228812357, 68101251971, 67973038668, 67844173558, 67714657698,
  67584492122, 67453677874, 67322215976, 67190107491, 67057353396, 66923954550, 66789911853, 66655226185, 66519898955, 66383930534,
  66247321765, 66110073468, 65972186440, 65833661456, 65694499267, 65554700601, 65414266162, 65273196596, 65131492560, 64989154689,
  64846183591, 64702579853, 64558344035, 64413476637, 64267978172, 64121849127, 63975089965, 63827701122, 63679682973, 63531035903,
  63381760274, 63231856420, 63081324649, 62930165242, 62778378455, 62625964515, 62472923582, 62319255829, 62164961400, 62010040413,
  61854492957, 61698319091, 61541519364, 61384094728, 61226045055, 61067370275, 60908070199, 60748144605, 60587593332, 60426416094,
  60264612572, 60102182978, 59939126922, 59775443980, 59611133694, 59446195571, 59280629081, 59114433658, 58947608800, 58780153865,
  58612068173, 58443351005, 58274001708, 58104019481, 57933403481, 57762152934, 57590266911, 57417744780, 57244585634, 57070788406,
  56896351980, 56721275194, 56545556834, 56369195760, 56192190657, 56014540155, 55836242830, 55657297203, 55477701869, 55297455232,
  55116555633, 54935001353, 54752790809, 54569922257, 54386393575, 54202202894, 54017348199, 53831827268, 53645638043, 53458778125,
  53271245336, 53083037072, 52894150869, 52704584107, 52514334059, 52323397919, 52131772754, 51939455498, 51746442990, 51552731948,
  51358318964, 51163200511, 50967372889, 50770832397, 50573575029, 50375596612, 50176892800, 49977459061, 49777290663, 49576382666,
  49374729901, 49172326961, 48969168177, 48765247668, 48560559162, 48355096057, 48148851394, 47941817817, 47733987535, 47525352280,
  47315903245, 47105631051, 46894525594, 46682575993, 46469770467, 46256096177, 46041539036, 45826083418, 45609711807, 45392404260,
  45174136740, 44955479679, 44736492916, 44517203697, 44297517601, 44077432825, 43856943280, 43636051391, 43414755299, 43193053124,
  42970942965, 42748418515, 42525482225, 42302132134, 42078366261, 41854182604, 41629574617, 41404535671, 41179072809, 40953193156,
  40726876102, 40500114788, 40272925762, 40045302131, 39817246435, 39588780364, 39359868142, 39130502624, 38900686303, 38670426606,
  38439711329, 38208538041, 37976904273, 37744807548, 37512245346, 37279220222, 37045729627, 36811765807, 36577326106, 36342413112,
  36107024136, 35871167098, 35634828617, 35397989705, 35160658302, 34922831524, 34684600063, 34445789616, 34206480466, 33966669599,
  33726353958, 33485530446, 33244195921, 33002347198, 32759981047, 32517088291, 32273671513, 32029727342, 31785252357, 31540243088,
  31294696011, 31048601361, 30801961706, 30554773361, 30307032597, 30058735602, 29809872049, 29560444494, 29310448968, 29059881412,
  28808737713, 28557013691, 28304705098, 28051807614, 27798309920, 27544214484, 27289516763, 27034212133, 26778295889, 26521763245,
  26264697101, 26007165829, 25748988086, 25490173478, 25230701721, 24970567308, 24709780020, 24448318763, 24186177737, 23923446052,
  23660022508, 23395900919, 23131075000, 22865538307, 22599284277, 22332306225, 22064614440, 21796184752, 21527010031, 21257082952,
  20986414061, 20714977668, 20442765974, 20169789678, 19896021832, 19621511618, 19346212167, 19070095212, 18793151737, 18515372452,
  18236747848, 17957289023, 17676965053, 17395765643, 17113680238, 16830697944, 16546830057, 16262042547, 15976323542, 15689660837,
  15402076156, 15113540330, 14823987958, 14533459568, 14241928666, 13949358117, 13655773756, 13361115400, 13065418448, 12768608478,
  12470706664, 12171684185, 11871520188, 11570198731, 11267695506, 10963984999, 10659048276, 10352861661, 10045400611, 9736641355,
  9426551534, 9115127058, 8802312539, 8488076087, 8172384078, 7855200706, 7536487699, 7216205192, 6894309537, 6570755206,
  6245492747, 5918480588, 5589646726, 5258929203, 4926260812, 4591567827, 4254769322, 3915776596, 3574490763, 3230805871,
  2884590348, 2535702633, 2183979855, 1829231406, 1471233332, 1109711824, 744331523, 374664800, 0]

private def c170_m0 : List Nat :=
[0, 294306261, 588009843, 881110700, 1173608785, 1465504052, 1756796455, 2047485948, 2337572484, 2627056018,
  2915936504, 3204213897, 3491888151, 3778959220, 4065427059, 4351291623, 4636552867, 4921210746, 5205265216, 5488716231,
  5771563747, 6053807719, 6335448104, 6616484856, 6896917932, 7176747288, 7455972880, 7734594664, 8012612597, 8290026635,
  8566836735, 8843042854, 9118644948, 9393642975, 9668036892, 9941826656, 10215012225, 10487593556, 10759570607, 11030943336,
  11301711701, 11571875660, 11841435171, 12110390193, 12378740685, 12646486605, 12913627912, 13180164565, 13446096523, 13711423745,
  13976146191, 14240263821, 14503776594, 14766684471, 15028987411, 15290685375, 15551778323, 15812266215, 16072149012, 16331426676,
  16590099167, 16848166446, 17105628475, 17362485215, 17618736628, 17874382675, 18129423319, 18383858522, 18637688246, 18890912453,
  19143531107, 19395544170, 19646951605, 19897753375, 20147949444, 20397539775, 20646524332, 20894903078, 21142675978, 21389842996,
  21636404096, 21882359243, 22127708401, 22372451536, 22616588612, 22860119595, 23103044450, 23345363143, 23587075639, 23828181904,
  24068681905, 24308575607, 24547862977, 24786543982, 25024618589, 25262086764, 25498948475, 25735203688, 25970852372, 26205894494,
  26440330021, 26674158922, 26907381165, 27139996718, 27372005549, 27603407627, 27834202921, 28064391399, 28293973031, 28522947786,
  28751315633, 28979076542, 29206230482, 29432777423, 29658717336, 29884050190, 30108775955, 30332894601, 30556406099, 30779310420,
  31001607534, 31223297412, 31444380025, 31664855344, 31884723339, 32103983982, 32322637245, 32540683098, 32758121513, 32974952462,
  33191175916, 33406791847, 33621800226, 33836201025, 34049994217, 34263179773, 34475757665, 34687727865, 34899090345, 35109845078,
  35319992036, 35529531191, 35738462516, 35946785983, 36154501565, 36361609234, 36568108963, 36774000725, 36979284493, 37183960240,
  37388027939, 37591487563, 37794339085, 37996582479, 38198217718, 38399244775, 38599663624, 38799474239, 38998676594, 39197270663,
  39395256419, 39592633837, 39789402891, 39985563556, 40181115806, 40376059616, 40570394961, 40764121816, 40957240155, 41149749954,
  41341651189, 41532943835, 41723627868, 41913703263, 42103169997, 42292028046, 42480277386, 42667917994, 42854949847, 43041372921,
  43227187194, 43412392643, 43596989246, 43780976980, 43964355824, 44147125755, 44329286752, 44510838794, 44691781859, 44872115927,
  45051840976, 45230956987, 45409463939, 45587361812, 45764650586, 45941330242, 46117400761, 46292862124, 46467714312, 46641957306,
  46815591088, 46988615641, 47161030946, 47332836987, 47504033746, 47674621206, 47844599351, 48013968165, 48182727631, 48350877734,
  48518418458, 48685349789, 48851671711, 49017384210, 49182487272, 49346980882, 49510865027, 49674139694, 49836804870, 49998860542,
  50160306697, 50321143323, 50481370409, 50640987942, 50799995912, 50958394307, 51116183117, 51273362332, 51429931941, 51585891934,
  51741242302, 51895983036, 52050114127, 52203635566, 52356547344, 52508849454, 52660541887, 52811624636, 52962097694, 53111961053,
  53261214707, 53409858649, 53557892873, 53705317373, 53852132143, 53998337177, 54143932470, 54288918016, 54433293810, 54577059848,
  54720216125, 54862762637, 55004699379, 55146026347, 55286743537, 55426850945, 55566348568, 55705236402, 55843514443, 55981182689,
  56118241135, 56254689779, 56390528617, 56525757647, 56660376865, 56794386268, 56927785853, 57060575617, 57192755557, 57324325670,
  57455285952, 57585636400, 57715377011, 57844507781, 57973028706, 58100939783, 58228241007, 58354932374, 58481013880, 58606485519,
  58731347287, 58855599178, 58979241187, 59102273307, 59224695532, 59346507855, 59467710268, 59588302763, 59708285331, 59827657964,
  59946420651, 60064573382, 60182116146, 60299048931, 60415371724, 60531084512, 60646187281, 60760680017, 60874562705, 60987835331,
  61100497880, 61212550336, 61323992684, 61434824908, 61545046992, 61654658921, 61763660679, 61872052249, 61979833616, 62087004765,
  62193565680, 62299516345, 62404856746, 62509586868, 62613706696, 62717216216, 62820115414, 62922404276, 63024082789, 63125150941,
  63225608720, 63325456113, 63424693110, 63523319700, 63621335873, 63718741619, 63815536930, 63911721797, 64007296213, 64102260171,
  64196613664, 64290356687, 64383489236, 64476011306, 64567922893, 64659223995, 64749914611, 64839994739, 64929464379, 65018323532,
  65106572199, 65194210382, 65281238084, 65367655309, 65453462062, 65538658348, 65623244174, 65707219547, 65790584475, 65873338967,
  65955483033, 66037016684, 66117939931, 66198252786, 66277955263, 66357047376, 66435529140, 66513400570, 66590661683, 66667312497,
  66743353029, 66818783299, 66893603327, 66967813133, 67041412739, 67114402167, 67186781440, 67258550582, 67329709617, 67400258571,
  67470197469, 67539526338, 67608245205, 67676354098, 67743853046, 67810742078, 67877021224, 67942690515, 68007749982, 68072199656,
  68136039570, 68199269756, 68261890248, 68323901080, 68385302286, 68446093901, 68506275960, 68565848498, 68624811551, 68683165156,
  68740909348, 68798044164, 68854569641, 68910485816, 68965792726, 69020490408, 69074578899, 69128058236, 69180928456, 69233189597,
  69284841695, 69335884787, 69386318909, 69436144098, 69485360390, 69533967821, 69581966425, 69629356238, 69676137293, 69722309625,
  69767873266, 69812828249, 69857174605, 69900912365, 69944041560, 69986562218, 70028474367, 70069778035, 70110473247, 70150560028,
  70190038402, 70228908391, 70267170015, 70304823293, 70341868244, 70378304883, 70414133224, 70449353280, 70483965062, 70517968578,
  70551363834, 70584150835, 70616329582, 70647900075, 70678862311, 70709216284, 70738961986, 70768099405, 70796628527, 70824549335,
  70851861808, 70878565922, 70904661649, 70930148957, 70955027812, 70979298173, 71002959998, 71026013238, 71048457840, 71070293747,
  71091520896, 71112139218, 71132148641, 71151549084, 71170340462, 71188522682, 71206095645, 71223059245, 71239413367, 71255157888,
  71270292678, 71284817595, 71298732507, 71312037291, 71324731837, 71336816044, 71348289822, 71359153089, 71369405769, 71379047797,
  71388079114, 71396499669, 71404309420, 71411508330, 71418096371, 71424073522, 71429439769, 71434195104, 71438339526, 71441873040,
  71444795658, 71447107399, 71448808287, 71449898351, 71450377627, 71450246156, 71449503985, 71448151167, 71446187761, 71443613830,
  71440429441, 71436634668, 71432229588, 71427214283, 71421588839, 71415353346, 71408507898, 71401052594, 71392987535, 71384312826,
  71375028576, 71365134898, 71354631907, 71343519722, 71331798465, 71319468260, 71306529235, 71292981519, 71278825247, 71264060553,
  71248687574, 71232706449, 71216117318, 71198920324, 71181115611, 71162703324, 71143683611, 71124056620, 71103822500, 71082981402,
  71061533477, 71039478877, 71016817754, 70993550261, 70969676551, 70945196778, 70920111094, 70894419654, 70868122610, 70841220114,
  70813712319, 70785599375, 70756881434, 70727558645, 70697631157, 70667099117, 70635962671, 70604221964, 70571877138, 70538928334,
  70505375692, 70471219348, 70436459440, 70401096109, 70365129493, 70328559727, 70291386943, 70253611268, 70215232828, 70176251743,
  70136668130, 70096482105, 70055693779, 70014303259, 69972310647, 69929716040, 69886519530, 69842721203, 69798321141, 69753319420,
  69707716110, 69661511275, 69614704974, 69567297259, 69519288175, 69470677762, 69421466052, 69371653071, 69321238840, 69270223371,
  69218606669, 69166388730, 69113569542, 69060149085, 69006127330, 68951504239, 68896279765, 68840453850, 68784026428, 68726997423,
  68669366748, 68611134304, 68552299984, 68492863670, 68432825230, 68372184521, 68310941387, 68249095661, 68186647161, 68123595693,
  68059941049, 67995683006, 67930821327, 67865355760, 67799286037, 67732611874, 67665332971, 67597449009, 67528959653, 67459864549,
  67390163324, 67319855585, 67248940920, 67177418895, 67105289055, 67032550921, 66959203992, 66885247741, 66810681616, 66735505038,
  66659717400, 66583318066, 66506306370, 66428681613, 66350443064, 66271589957, 66192121486, 66112036809, 66031335040, 65950015250,
  65868076462, 65785517650, 65702337733, 65618535572, 65534109965, 65449059641, 65363383253, 65277079369, 65190146463, 65102582900,
  65014386912, 64925559938, 64836103399, 64746019059, 64655308831, 64563974062, 64472016081, 64379436173, 64286235630, 64192415725,
  64097977712, 64002922828, 63907252264, 63810967219, 63714068873, 63616558389, 63518436909, 63419705532, 63320365310, 63220417331,
  63119862719, 63018702469, 62916937530, 62814568943, 62711597703, 62608024813, 62503851398, 62399078367, 62293706580, 62187736907,
  62081170257, 61974007462, 61866249335, 61757896668, 61648950236, 61539410794, 61429279106, 61318555919, 61207241928, 61095337809,
  60982844249, 60869761916, 60756091520, 60641833688, 60526988932, 60411557807, 60295540849, 60178939123, 60061752663, 59943981975,
  59825627545, 59706689837, 59587169295, 59467066341, 59346381376, 59225114781, 59103266879, 58980838007, 58857828480, 58734238591,
  58610068611, 58485318789, 58359989315, 58234080393, 58107592204, 57980524905, 57852878631, 57724653456, 57595849466, 57466466726,
  57336505275, 57205965128, 57074846276, 56943148684, 56810872293, 56678016976, 56544582623, 56410569097, 56275976235, 56140803847,
  56005051716, 55868720115, 55731809715, 55594320119, 55456250987, 55317601863, 55178372261, 55038561755, 54898169797, 54757195809,
  54615639740, 54473500945, 54330778745, 54187472429, 54043581252, 53899104434, 53754041162, 53608390687, 53462152122, 53315324544,
  53167906992, 53019898573, 52871298249, 52722104940, 52572317637, 52421935177, 52270956695, 52119381054, 51967206958, 51814433066,
  51661057989, 51507080291, 51352498610, 51197311409, 51041517101, 50885114045, 50728100546, 50570474986, 50412235556, 50253380387,
  50093907550, 49933815255, 49773101551, 49611764113, 49449800869, 49287209604, 49123987896, 48960133489, 48795643788, 48630516421,
  48464748592, 48298337645, 48131280771, 47963575055, 47795217505, 47626205004, 47456534303, 47286202060, 47115204815, 46943538983,
  46771200860, 46598186574, 46424492251, 46250113715, 46075046626, 45899286473, 45722828560, 45545667993, 45367799673, 45189218275,
  45009918236, 44829893735, 44649138742, 44467646838, 44285411277, 44102424958, 43918680388, 43734169642, 43548884319, 43362815487,
  43175953643, 42988288565, 42799809260, 42610503840, 42420359367, 42229361660, 42037495013, 41844741839, 41651082138, 41456491842,
  41261513745, 41066146107, 40870448767, 40674448971, 40478052298, 40281256944, 40084056822, 39886454356, 39688447687, 39490034934,
  39291214198, 39091979171, 38892332304, 38692271636, 38491795186, 38290900952, 38089582388, 37887832865, 37685659425, 37483069195,
  37280041564, 37076569673, 36872670069, 36668335861, 36463569588, 36258392939, 36052770139, 35846694044, 35640167146, 35433196872,
  35225771017, 35017887151, 34809542806, 34600735504, 34391462725, 34181727024, 33971525851, 33760851453, 33549701174, 33338077602,
  33125978048, 32913410433, 32700361374, 32486811885, 32272769904, 32058232548, 31843290510, 31627769486, 31411749759, 31195228314,
  30978202096, 30760668006, 30542622903, 30324063602, 30104986874, 29885383540, 29665256185, 29444601437, 29223415875, 29001696028,
  28779438374, 28556633146, 28333282914, 28109383992, 27884932651, 27659925078, 27434350948, 27208212816, 26981506713, 26754228579,
  26526374302, 26297939703, 26068920533, 25839312472, 25609104201, 25378298188, 25146889890, 24914874683, 24682247862, 24449004640,
  24215227918, 23980986069, 23746097748, 23510572563, 23274390228, 23037545237, 22800047372, 22561875537, 22323023933, 22083581670,
  21843447549, 21602615382, 21361078886, 21118831616, 20875867009, 20632178380, 20387776018, 20142635753, 19896750454, 19650112797,
  19402733328, 19154586358, 18905664087, 18655977214, 18405498790, 18154277999, 17902267971, 17649440439, 17395786386, 17141296523,
  16885961342, 16629791940, 16372757393, 16114847406, 15856051424, 15596358553, 15335780088, 15074282001, 14811852419, 14548479136,
  14284183877, 14018937473, 13752674523, 13485435555, 13217194076, 12947912949, 12677618011, 12406249078, 12133841549, 11860321002,
  11585708611, 11309975555, 11033100980, 10755068945, 10475855142, 10195434058, 9913786757, 9630889564, 9346717937, 9061248104,
  8774447705, 8486312651, 8196787555, 7905840526, 7613437939, 7319543990, 7024120405, 6727127320, 6428521087, 6128256178,
  5826283142, 5522560406, 5217015966, 4909587866, 4600208898, 4288805336, 3975296254, 3659592951, 3341596540, 3021201070,
  2698274970, 2372676677, 2044243321, 1712784294, 1378075643, 1039843558, 697752679, 351375378, 0]

private def c170_out : List Nat :=
[0, 292479949, 584359446, 875638461, 1166316964, 1456394927, 1745872320, 2034749114, 2323025279, 2610700787,
  2897775609, 3184249716, 3470123079, 3755395669, 4040067458, 4324138417, 4607608517, 4890477730, 5172746027, 5454413381,
  5735479762, 6015945143, 6295809496, 6575072792, 6853735004, 7131796104, 7409256063, 7686114855, 7962372451, 8238028824,
  8513083947, 8787537792, 9061390331, 9334641538, 9607291385, 9879339846, 10150786893, 10421632499, 10691876638, 10961519283,
  11230560407, 11498999984, 11766837987, 12034074390, 12300709167, 12566742292, 12832173738, 13097003480, 13361231491, 13624857746,
  13887882219, 14150304885, 14412125718, 14673344693, 14933961785, 15193976968, 15453390217, 15712201508, 15970410815, 16228018114,
  16485023380, 16741426589, 16997227716, 17252426737, 17507023628, 17761018365, 18014410923, 18267201279, 18519389409, 18770975290,
  19021958898, 19272340210, 19522119202, 19771295851, 20019870135, 20267842030, 20515211513, 20761978562, 21008143154, 21253705267,
  21498664879, 21743021967, 21986776509, 22229928483, 22472477868, 22714424641, 22955768781, 23196510267, 23436649077, 23676185190,
  23915118585, 24153449240, 24391177135, 24628302249, 24864824562, 25100744053, 25336060701, 25570774486, 25804885388, 26038393387,
  26271298463, 26503600596, 26735299766, 26966395953, 27196889138, 27426779302, 27656066425, 27884750488, 28112831472, 28340309358,
  28567184126, 28793455758, 29019124235, 29244189539, 29468651650, 29692510550, 29915766221, 30138418644, 30360467801, 30581913674,
  30802756245, 31022995495, 31242631406, 31461663960, 31680093140, 31897918927, 32115141303, 32331760250, 32547775751, 32763187787,
  32977996341, 33192201395, 33405802931, 33618800931, 33831195378, 34042986253, 34254173539, 34464757219, 34674737274, 34884113687,
  35092886440, 35301055516, 35508620897, 35715582565, 35921940502, 36127694691, 36332845115, 36537391756, 36741334596, 36944673618,
  37147408804, 37349540137, 37551067599, 37751991173, 37952310842, 38152026588, 38351138394, 38549646243, 38747550117, 38944850000,
  39141545874, 39337637723, 39533125530, 39728009277, 39922288948, 40115964526, 40309035995, 40501503338, 40693366538, 40884625579,
  41075280445, 41265331120, 41454777587, 41643619831, 41831857836, 42019491586, 42206521065, 42392946258, 42578767149, 42763983723,
  42948595965, 43132603860, 43316007393, 43498806550, 43681001316, 43862591676, 44043577617, 44223959124, 44403736183, 44582908781,
  44761476904, 44939440539, 45116799672, 45293554291, 45469704382, 45645249933, 45820190932, 45994527366, 46168259224, 46341386493,
  46513909162, 46685827219, 46857140653, 47027849453, 47197953609, 47367453110, 47536347945, 47704638104, 47872323578, 48039404356,
  48205880430, 48371751790, 48537018427, 48701680332, 48865737497, 49029189914, 49192037574, 49354280470, 49515918594, 49676951939,
  49837380498, 49997204264, 50156423230, 50315037390, 50473046738, 50630451268, 50787250974, 50943445851, 51099035894, 51254021097,
  51408401456, 51562176967, 51715347625, 51867913426, 52019874367, 52171230443, 52321981652, 52472127990, 52621669454, 52770606041,
  52918937749, 53066664575, 53213786517, 53360303573, 53506215741, 53651523020, 53796225408, 53940322903, 54083815504, 54226703210,
  54368986021, 54510663935, 54651736951, 54792205069, 54932068289, 55071326609, 55209980030, 55348028551, 55485472172, 55622310892,
  55758544712, 55894173631, 56029197649, 56163616766, 56297430982, 56430640296, 56563244708, 56695244218, 56826638825, 56957428528,
  57087613327, 57217193221, 57346168209, 57474538290, 57602303462, 57729463724, 57856019074, 57981969509, 58107315028, 58232055627,
  58356191304, 58479722055, 58602647876, 58724968762, 58846684709, 58967795712, 59088301764, 59208202860, 59327498992, 59446190152,
  59564276333, 59681757525, 59798633718, 59914904901, 60030571063, 60145632192, 60260088275, 60373939300, 60487185253, 60599826120,
  60711861886, 60823292538, 60934118060, 61044338438, 61153953657, 61262963701, 61371368555, 61479168204, 61586362633, 61692951826,
  61798935768, 61904314444, 62009087840, 62113255940, 62216818731, 62319776198, 62422128327, 62523875105, 62625016518, 62725552554,
  62825483200, 62924808444, 63023528275, 63121642682, 63219151654, 63316055182, 63412353256, 63508045867, 63603133007, 63697614668,
  63791490843, 63884761526, 63977426711, 64069486393, 64160940568, 64251789232, 64342032383, 64431670018, 64520702135, 64609128734,
  64696949815, 64784165379, 64870775427, 64956779962, 65042178987, 65126972506, 65211160524, 65294743046, 65377720079, 65460091629,
  65541857705, 65623018315, 65703573469, 65783523178, 65862867452, 65941606304, 66019739746, 66097267792, 66174190456, 66250507753,
  66326219699, 66401326311, 66475827606, 66549723602, 66623014318, 66695699773, 66767779988, 66839254984, 66910124782, 66980389405,
  67050048875, 67119103217, 67187552454, 67255396612, 67322635716, 67389269792, 67455298867, 67520722968, 67585542123, 67649756360,
  67713365709, 67776370198, 67838769858, 67900564718, 67961754810, 68022340164, 68082320812, 68141696786, 68200468117, 68258634838,
  68316196982, 68373154580, 68429507666, 68485256273, 68540400433, 68594940180, 68648875546, 68702206565, 68754933269, 68807055691,
  68858573864, 68909487820, 68959797591, 69009503209, 69058604705, 69107102111, 69154995457, 69202284773, 69248970089, 69295051433,
  69340528834, 69385402320, 69429671917, 69473337651, 69516399548, 69558857631, 69600711924, 69641962448, 69682609225, 69722652274,
  69762091613, 69800927259, 69839159228, 69876787533, 69913812187, 69950233200, 69986050582, 70021264339, 70055874477, 70089880998,
  70123283903, 70156083191, 70188278858, 70219870898, 70250859302, 70281244059, 70311025155, 70340202572, 70368776291, 70396746288,
  70424112536, 70450875006, 70477033664, 70502588472, 70527539389, 70551886369, 70575629363, 70598768316, 70621303170, 70643233860,
  70664560318, 70685282470, 70705400235, 70724913527, 70743822255, 70762126319, 70779825614, 70796920027, 70813409438, 70829293717,
  70844572726, 70859246317, 70873314352, 70886776702, 70899633249, 70911883886, 70923528516, 70934567048, 70944999402, 70954825504,
  70964045288, 70972658697, 70980665680, 70988066193, 70994860201, 71001047675, 71006628593, 71011602941, 71015970709, 71019731895,
  71022886503, 71025434543, 71027376032, 71028710991, 71029439448, 71029561436, 71029076993, 71027986165, 71026289002, 71023985558,
  71021075894, 71017560074, 71013438166, 71008710244, 71003376386, 70997436673, 70990891190, 70983740027, 70975983277, 70967621037,
  70958653406, 70949080488, 70938902390, 70928119221, 70916731095, 70904738127, 70892140436, 70878938141, 70865131369, 70850720244,
  70835704894, 70820085449, 70803862040, 70787034800, 70769603864, 70751569369, 70732931452, 70713690252, 70693845909, 70673398563,
  70652348357, 70630695433, 70608439934, 70585582003, 70562121784, 70538059420, 70513395055, 70488128833, 70462260897, 70435791390,
  70408720454, 70381048231, 70352774861, 70323900485, 70294425241, 70264349267, 70233672699, 70202395672, 70170518318, 70138040769,
  70104963154, 70071285600, 70037008235, 70002131189, 69966654591, 69930578566, 69893903236, 69856628718, 69818755128, 69780282576,
  69741211169, 69701541013, 69661272209, 69620404854, 69578939040, 69536874853, 69494212376, 69450951685, 69407092851, 69362635941,
  69317581014, 69271928125, 69225677322, 69178828647, 69131382135, 69083337816, 69034695711, 68985455838, 68935618206, 68885182818,
  68834149668, 68782518742, 68730290018, 68677463466, 68624039047, 68570016713, 68515396406, 68460178059, 68404361596, 68347946930,
  68290933963, 68233322588, 68175112687, 68116304131, 68056896779, 67996890477, 67936285061, 67875080351, 67813276157, 67750872274,
  67687868484, 67624264555, 67560060239, 67495255274, 67429849381, 67363842267, 67297233621, 67230023116, 67162210405, 67093795125,
  67024776892, 66955155305, 66884929940, 66814100353, 66742666079, 66670626631, 66597981496, 66524730138, 66450871995, 66376406477,
  66301332968, 66225650823, 66149359364, 66072457884, 65994945642, 65916821860, 65838085725, 65758736383, 65678772939, 65598194454,
  65516999941, 65435188365, 65352758634, 65269709601, 65186040053, 65101748709, 65016834212, 64931295122, 64845129901, 64758336905,
  64670914358, 64582863681, 64494186278, 64404883895, 64314958431, 64224411215, 64133243560, 64041456735, 63949052015, 63856030657,
  63762393899, 63668142962, 63573279021, 63477803260, 63381716844, 63285020919, 63187716612, 63089805007, 62991287140, 62892164085,
  62792436949, 62692106713, 62591174312, 62489640771, 62387507070, 62284774198, 62181443266, 62077515167, 61972990747, 61867870862,
  61762156407, 61655848200, 61548947039, 61441453703, 61333368953, 61224693529, 61115428183, 61005573647, 60895130602, 60784099712,
  60672481650, 60560277071, 60447486671, 60334111064, 60220150749, 60105606268, 59990478143, 59874767428, 59758474143, 59641598782,
  59524141818, 59406103702, 59287484865, 59168285718, 59048506649, 58928148027, 58807210162, 58685693379, 58563597982, 58440924251,
  58317672446, 58193842804, 58069435502, 57944450733, 57818888666, 57692749447, 57566033200, 57438739986, 57310869881, 57182422938,
  57053399185, 56923798626, 56793621240, 56662866982, 56531535781, 56399627500, 56267142017, 56134079185, 56000438830, 55866220752,
  55731424723, 55596051005, 55460100259, 55323572078, 55186466111, 55048781892, 54910518924, 54771676772, 54632254877, 54492252652,
  54351670035, 54210506371, 54068760972, 53926433116, 53783522049, 53640026981, 53495947089, 53351281615, 53206029663, 53060190300,
  52913762556, 52766745528, 52619138168, 52470939388, 52322148169, 52172763340, 52022784026, 51872209081, 51721037200, 51569267033,
  51416897182, 51263926203, 51110352724, 50956175201, 50801392037, 50646001583, 50490002135, 50333392066, 50176169559, 50018332736,
  49859879661, 49700808535, 49541117398, 49380803918, 49219866014, 49058301463, 48896107835, 48733282867, 48569823955, 48405728719,
  48240994354, 48075618198, 47909597434, 47742929138, 47575610311, 47407637829, 47239008434, 47069718778, 46899765392, 46729144684,
  46557852943, 46385886289, 46213240842, 46039912417, 45865896668, 45691189076, 45515784938, 45339679353, 45162867215, 44985343191,
  44807101712, 44628136950, 44448442867, 44268013038, 44086840710, 43904918776, 43722239735, 43538795655, 43354578130, 43169578220,
  42983786416, 42797192489, 42609785439, 42421553373, 42232483345, 42042561169, 41851771132, 41660095640, 41467514687, 41274004200,
  41080105912, 40885818083, 40691200552, 40496280564, 40300963699, 40105248154, 39909127840, 39712605183, 39515678323, 39318345379,
  39120604451, 38922449232, 38723882173, 38524901314, 38325504672, 38125690246, 37925451491, 37724781776, 37523688145, 37322177724,
  37120229901, 36917837818, 36715018023, 36511763623, 36308077158, 36103980318, 35899437327, 35694441041, 35488993951, 35283103486,
  35076757440, 34869953383, 34662688846, 34454961352, 34246768382, 34038112489, 33828991125, 33619396536, 33409326066, 33198782303,
  32987762558, 32776274752, 32564305502, 32351835821, 32138873649, 31925416102, 31711553872, 31497112656, 31282172737, 31066731101,
  30850784691, 30634330410, 30417365116, 30199885624, 29981888704, 29763365179, 29544317632, 29324742692, 29104636938, 28883996900,
  28662819054, 28441093635, 28218823211, 27996004097, 27772632564, 27548704800, 27324210478, 27099152154, 26873525859, 26647327534,
  26420553066, 26193198275, 25965258914, 25736730661, 25507602198, 25277875993, 25047547503, 24816612104, 24585065091, 24352901678,
  24120204765, 23887042725, 23653234213, 23418788836, 23183686310, 22947921128, 22711503071, 22474411045, 22236639250, 21998276796,
  21759222484, 21519470126, 21279013438, 21037845977, 20795961178, 20553352357, 20310029803, 20065969346, 19821163856, 19575606008,
  19329306348, 19082239186, 18834396723, 18585789658, 18336391043, 18086250060, 17835319840, 17583572116, 17330997872, 17077587818,
  16823332446, 16568242853, 16312288114, 16055457935, 15797741761, 15539128698, 15279630042, 15019211763, 14757861989, 14495568515,
  14232353065, 13968186470, 13703003329, 13436844170, 13169682499, 12901481181, 12632266051, 12361976926, 12090649205, 11818208466,
  11544675883, 11270022635, 10994227869, 10717275643, 10439141649, 10159800374, 9879232882, 9597415498, 9314323679, 9029933655,
  8744213065, 8457157820, 8168712532, 7878845311, 7587522533, 7294708392, 7000364616, 6704451340, 6406924916, 6107739816,
  5806846588, 5504203660, 5199739029, 4893390737, 4585091577, 4274767823, 3962338549, 3647715054, 3330798452, 3011482791,
  2689636499, 2365118015, 2037764468, 1707385250, 1373756407, 1036604131, 695593061, 350295569, 0]

private def c171_out : List Nat :=
[0, 289661220, 578726479, 867195763, 1155069058, 1442346351, 1729027627, 2015112872, 2300602073, 2585495215,
  2869792285, 3153493269, 3436598153, 3719106924, 4001019567, 4282336069, 4563056416, 4843180595, 5122708592, 5401640394,
  5679975986, 5957715356, 6234858490, 6511405374, 6787355995, 7062710339, 7337468394, 7611630145, 7885195580, 8158164685,
  8430537448, 8702313855, 8973493892, 9244077547, 9514064807, 9783455659, 10052250089, 10320448085, 10588049634, 10855054723,
  11121463340, 11387275472, 11652491105, 11917110228, 12181132828, 12444558892, 12707388408, 12969621363, 13231257745, 13492297542,
  13752740741, 14012587330, 14271837297, 14530490630, 14788547317, 15046007346, 15302870705, 15559137382, 15814807365, 16069880643,
  16324357204, 16578237036, 16831520128, 17084206468, 17336296045, 17587788847, 17838684864, 18088984083, 18338686494, 18587792086,
  18836300848, 19084212768, 19331527836, 19578246041, 19824367373, 20069891820, 20314819372, 20559150019, 20802883750, 21046020554,
  21288560421, 21530503341, 21771849304, 22012598299, 22252750317, 22492305347, 22731263380, 22969624406, 23207388414, 23444555395,
  23681125340, 23917098239, 24152474082, 24387252860, 24621434563, 24855019182, 25088006707, 25320397130, 25552190441, 25783386631,
  26013985691, 26243987611, 26473392383, 26702199998, 26930410447, 27158023721, 27385039811, 27611458708, 27837280404, 28062504890,
  28287132157, 28511162196, 28734594999, 28957430557, 29179668861, 29401309903, 29622353674, 29842800166, 30062649370, 30281901277,
  30500555878, 30718613165, 30936073129, 31152935762, 31369201054, 31584868997, 31799939582, 32014412800, 32228288643, 32441567101,
  32654248165, 32866331827, 33077818077, 33288706906, 33498998305, 33708692265, 33917788777, 34126287832, 34334189420, 34541493532,
  34748200159, 34954309291, 35159820919, 35364735034, 35569051626, 35772770686, 35975892204, 36178416171, 36380342577, 36581671412,
  36782402668, 36982536334, 37182072401, 37381010859, 37579351699, 37777094912, 37974240487, 38170788416, 38366738688, 38562091294,
  38756846225, 38951003471, 39144563023, 39337524871, 39529889006, 39721655419, 39912824100, 40103395041, 40293368232, 40482743663,
  40671521326, 40859701212, 41047283312, 41234267617, 41420654118, 41606442807, 41791633675, 41976226713, 42160221913, 42343619266,
  42526418765, 42708620401, 42890224166, 43071230052, 43251638052, 43431448157, 43610660361, 43789274655, 43967291033, 44144709487,
  44321530010, 44497752595, 44673377236, 44848403925, 45022832657, 45196663425, 45369896223, 45542531044, 45714567883, 45886006735,
  46056847593, 46227090453, 46396735309, 46565782156, 46734230989, 46902081803, 47069334594, 47235989358, 47402046090, 47567504787,
  47732365445, 47896628060, 48060292628, 48223359147, 48385827613, 48547698023, 48708970375, 48869644666, 49029720894, 49189199057,
  49348079153, 49506361180, 49664045136, 49821131020, 49977618831, 50133508567, 50288800228, 50443493813, 50597589322, 50751086754,
  50903986108, 51056287385, 51207990585, 51359095708, 51509602755, 51659511726, 51808822622, 51957535443, 52105650191, 52253166866,
  52400085470, 52546406004, 52692128470, 52837252869, 52981779203, 53125707473, 53269037681, 53411769829, 53553903919, 53695439953,
  53836377932, 53976717859, 54116459736, 54255603565, 54394149348, 54532097087, 54669446784, 54806198441, 54942352060, 55077907643,
  55212865191, 55347224707, 55480986192, 55614149647, 55746715074, 55878682474, 56010051848, 56140823197, 56270996522, 56400571823,
  56529549100, 56657928353, 56785709581, 56912892784, 57039477961, 57165465110, 57290854229, 57415645317, 57539838370, 57663433386,
  57786430360, 57908829289, 58030630167, 58151832989, 58272437750, 58392444442, 58511853058, 58630663589, 58748876027, 58866490361,
  58983506581, 59099924676, 59215744634, 59330966442, 59445590087, 59559615556, 59673042836, 59785871912, 59898102770, 60009735395,
  60120769773, 60231205888, 60341043726, 60450283271, 60558924508, 60666967422, 60774411998, 60881258221, 60987506076, 61093155548,
  61198206623, 61302659286, 61406513523, 61509769320, 61612426663, 61714485539, 61815945935, 61916807838, 62017071237, 62116736119,
  62215802474, 62314270290, 62412139557, 62509410266, 62606082407, 62702155971, 62797630950, 62892507337, 62986785125, 63080464307,
  63173544878, 63266026833, 63357910167, 63449194876, 63539880957, 63629968408, 63719457228, 63808347415, 63896638969, 63984331891,
  64071426181, 64157921842, 64243818876, 64329117287, 64413817079, 64497918256, 64581420825, 64664324791, 64746630162, 64828336946,
  64909445151, 64989954787, 65069865863, 65149178391, 65227892382, 65306007848, 65383524802, 65460443258, 65536763231, 65612484735,
  65687607786, 65762132401, 65836058596, 65909386390, 65982115800, 66054246846, 66125779547, 66196713924, 66267049997, 66336787788,
  66405927319, 66474468612, 66542411690, 66609756577, 66676503297, 66742651874, 66808202334, 66873154702, 66937509004, 67001265266,
  67064423515, 67126983778, 67188946083, 67250310457, 67311076928, 67371245525, 67430816275, 67489789207, 67548164350, 67605941733,
  67663121384, 67719703332, 67775687606, 67831074235, 67885863247, 67940054671, 67993648535, 68046644867, 68099043695, 68150845047,
  68202048949, 68252655429, 68302664513, 68352076227, 68400890596, 68449107645, 68496727398, 68543749879, 68590175110, 68636003113,
  68681233909, 68725867518, 68769903958, 68813343248, 68856185405, 68898430444, 68940078380, 68981129226, 69021582993, 69061439692,
  69100699331, 69139361917, 69177427456, 69214895951, 69251767403, 69288041812, 69323719176, 69358799490, 69393282747, 69427168938,
  69460458052, 69493150074, 69525244987, 69556742771, 69587643404, 69617946861, 69647653112, 69676762125, 69705273865, 69733188293,
  69760505365, 69787225035, 69813347252, 69838871961, 69863799102, 69888128611, 69911860418, 69934994450, 69957530626, 69979468862,
  70000809066, 70021551142, 70041694985, 70061240485, 70080187524, 70098535976, 70116285707, 70133436575, 70149988427, 70165941121,
  70181294522, 70196048504, 70210202953, 70223757766, 70236712847, 70249068109, 70260823473, 70271978867, 70282534226, 70292489494,
  70301844621, 70310599564, 70318754288, 70326308763, 70333262967, 70339616884, 70345370505, 70350523826, 70355076849, 70359029583,
  70362382042, 70365134245, 70367286217, 70368837988, 70369789594, 70370141076, 70369892482, 70369043862, 70367595271, 70365546770,
  70362898424, 70359650301, 70355802473, 70351355017, 70346308013, 70340661544, 70334415698, 70327570566, 70320126241, 70312082821,
  70303440405, 70294199097, 70284359004, 70273920234, 70262882897, 70251247107, 70239012981, 70226180638, 70212750197, 70198721779,
  70184095508, 70168871508, 70153049907, 70136630831, 70119614410, 70102000774, 70083790054, 70064982382, 70045577890, 70025576711,
  70004978979, 69983784828, 69961994391, 69939607803, 69916625197, 69893046707, 69868872467, 69844102609, 69818737265, 69792776566,
  69766220643, 69739069625, 69711323641, 69682982817, 69654047279, 69624517151, 69594392555, 69563673611, 69532360437, 69500453149,
  69467951865, 69434856704, 69401167782, 69366885214, 69332009110, 69296539576, 69260476716, 69223820630, 69186571413, 69148729159,
  69110293957, 69071265893, 69031645048, 68991431497, 68950625310, 68909226552, 68867235283, 68824651557, 68781475423, 68737706923,
  68693346095, 68648392968, 68602847567, 68556709909, 68509980005, 68462657861, 68414743474, 68366236836, 68317137930, 68267446731,
  68217163205, 68166287311, 68114818998, 68062758207, 68010104870, 67956858908, 67903020234, 67848588751, 67793564350, 67737946913,
  67681736311, 67624932405, 67567535042, 67509544059, 67450959281, 67391780519, 67332007572, 67271640225, 67210678250, 67149121405,
  67086969432, 67024222060, 66960879001, 66896939952, 66832404594, 66767272589, 66701543583, 66635217203, 66568293058, 66500770737,
  66432649809, 66363929822, 66294610303, 66224690757, 66154170664, 66083049481, 66011326639, 65939001542, 65866073568, 65792542064,
  65718406348, 65643665707, 65568319395, 65492366629, 65415806591, 65338638424, 65260861230, 65182474065, 65103475941, 65023865820,
  64943642609, 64862805159, 64781352257, 64699282623, 64616594901, 64533287652, 64449359343, 64364808333, 64279632851, 64193834291,
  64107414030, 64020373424, 63932714174, 63844438128, 63755546572, 63666040775, 63575921961, 63485191363, 63393850194, 63301899651,
  63209340910, 63116175106, 63022403381, 62928026858, 62833046642, 62737463821, 62641279437, 62544494488, 62447110007, 62349127063,
  62250546597, 62151369506, 62051596777, 61951229352, 61850268183, 61748714341, 61646568684, 61543832021, 61440505173, 61336588998,
  61232084278, 61126991776, 61021312237, 60915046386, 60808194931, 60700758588, 60592738056, 60484133984, 60374947001, 60265177749,
  60154826849, 60043894965, 59932382680, 59820290461, 59707618819, 59594368246, 59480539761, 59366133358, 59251149499, 59135588628,
  59019451167, 58902737519, 58785448064, 58667583162, 58549143153, 58430128321, 58310538962, 58190375352, 58069637746, 57948326375,
  57826441450, 57703983122, 57580951558, 57457346901, 57333169272, 57208418769, 57083095429, 56957199304, 56830730422, 56703688787,
  56576074379, 56447887154, 56319127044, 56189793954, 56059887726, 55929408216, 55798355254, 55666728644, 55534528164, 55401753566,
  55268405087, 55134483363, 54999987966, 54864918526, 54729274558, 54593055546, 54456261035, 54318890449, 54180943181, 54042419150,
  53903317683, 53763638074, 53623379586, 53482541447, 53341122852, 53199122962, 53056541002, 52913376060, 52769627189, 52625293404,
  52480373788, 52334867278, 52188772772, 52042089238, 51894815491, 51746950641, 51598493530, 51449442841, 51299797211, 51149555232,
  50998715447, 50847276474, 50695236758, 50542594693, 50389348619, 50235496824, 50081037672, 49925969336, 49770289931, 49613997512,
  49457090273, 49299566246, 49141423094, 48982658729, 48823270922, 48663257239, 48502615411, 48341342831, 48179437114, 48016895454,
  47853715184, 47689893485, 47525427433, 47360314028, 47194550144, 47028132525, 46861057823, 46693322571, 46524923179, 46355855940,
  46186116978, 46015702416, 45844608076, 45672829618, 45500362530, 45327202118, 45153343492, 44978781556, 44803510990, 44627526238,
  44450821487, 44273390715, 44095227516, 43916325156, 43736676550, 43556274222, 43375110267, 43193176307, 43010463435, 42826962176,
  42642662342, 42457552976, 42271622233, 42084857222, 41897243819, 41708766380, 41519407391, 41329146941, 41137961074, 40946389137,
  40754429399, 40562080120, 40369401139, 40176419702, 39983041388, 39789264394, 39595082631, 39400498524, 39205510214, 39010115821,
  38814313444, 38618096776, 38421468268, 38224425959, 38026967868, 37829091993, 37630791788, 37432060624, 37232905543, 37033333672,
  36833324400, 36632870868, 36431989623, 36230673774, 36028925860, 35826767570, 35624163129, 35421105393, 35217596854, 35013644939,
  34809237443, 34604371936, 34399045950, 34193257007, 33987002587, 33780285245, 33573102431, 33365446392, 33157314472, 32948709259,
  32739628065, 32530078809, 32320048110, 32109516980, 31898493359, 31686974362, 31475050683, 31262548018, 31049546650, 30836043564,
  30622035705, 30407519974, 30192493230, 29976952288, 29760893919, 29544308945, 29327199949, 29109563560, 28891396357, 28672694870,
  28453455575, 28233668707, 28013336834, 27792456271, 27571023289, 27349034075, 27126478304, 26903358531, 26679670787, 26455411013,
  26230575096, 26005158856, 25779158045, 25552568343, 25325378431, 25097590777, 24869200838, 24640203990, 24410595528, 24180370665,
  23949612302, 23718388812, 23486518851, 23254012025, 23020848049, 22787021418, 22552541912, 22317388437, 22081555192, 21845131289,
  21608015527, 21370201719, 21131683582, 20892454671, 20652508423, 20411838153, 20170454150, 19928332244, 19685465305, 19441846008,
  19197484898, 18952356287, 18706452375, 18459783861, 18212323797, 17964121365, 17715129696, 17465320523, 17214684830, 16963213327,
  16710896505, 16457745462, 16203729274, 15948837646, 15693060023, 15436385511, 15178825406, 14920345678, 14660934455, 14400579531,
  14139302631, 13877074587, 13613829996, 13349609387, 13084386267, 12818123499, 12550846920, 12282496346, 12013107176, 11742604988,
  11471010956, 11198296259, 10924440044, 10649426369, 10373230926, 10095828201, 9817199260, 9537320427, 9256167159, 8973715685,
  8689933646, 8404816951, 8118310214, 7830381544, 7540997317, 7250121727, 6957716502, 6663741776, 6368153903, 6070907353,
  5771952676, 5471248299, 5168722218, 4864312477, 4557951868, 4249566665, 3939075942, 3626390998, 3311412947, 2994035837,
  2674128096, 2351548162, 2026133166, 1697692498, 1366002206, 1030788480, 691715960, 348357018, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 968 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 838 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118009845 118924650 1000000 tailC_130_1024 838 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 768119818308 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    768119818308 * 914805 ^ 300 ≤ 2 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 968, (runPrimalTours 968 130 1024 300 (gsInitList180 968)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 968) (b := 130) (epsP := 1024) (s_sub_b := 838) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118009845) (bp := 118924650) (p := 914805) (q := 1000000)
    (D := 1000000000) (A := 768119818308) (B := 2) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 968 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 799) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 968 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 798) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 968 170 44000 3 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 798) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 968 170 44000 17 c169_out = c170_out := by
  have ha0 : runPrimalTours 968 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 968 170 44000 17 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 968 170 44000 t c169_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 968 170 44000 14 3 c169_out).trans
        ((congrArg (runPrimalTours 968 170 44000 3) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 968 171 44000 7 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 797) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 968 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 968 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 288245211 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 968 W14_D_FIN W14_EPS_172 (runCone 968 w14OuterCone c171_out) = 288245211 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 288245211 D24 (53796399 * 53796399) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 968 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 968 968 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 968 968 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 968, (gsSchedUQ24_180 968 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 968 w14OuterStages = (runPrimalTours 968 171 W14_EPS_172 7 (runPrimalTours 968 170 W14_EPS_172 17 (runPrimalTours 968 169 W14_EPS_172 3 (runPrimalTours 968 130 W14_EPS_PRE 300 (gsInitList180 968))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 968 w14OuterStages = (runPrimalTours 968 171 44000 7 (runPrimalTours 968 170 44000 17 (runPrimalTours 968 169 44000 3 (runPrimalTours 968 130 1024 300 (gsInitList180 968))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 968, (runPrimalTours 968 169 44000 3 (runPrimalTours 968 130 1024 300 (gsInitList180 968))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 968, (runPrimalTours 968 170 44000 17 (runPrimalTours 968 169 44000 3 (runPrimalTours 968 130 1024 300 (gsInitList180 968)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 968 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 968) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 968) (le_refl 968)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 968) (le_refl 968)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 288245211 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 968 W14_D_FIN W14_EPS_172
            (runCone 968 w14OuterCone (gsSchedUQ24_180 968 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 968 W14_D_FIN W14_EPS_172 (runCone 968 w14OuterCone c171_out) := hmono_n
      _ = 288245211 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((288245211 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((53796399 * 53796399 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
