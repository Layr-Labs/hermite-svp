import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 992` Hermite Multiplier (`gamma = 66956117 / 10000 = 6695.611700`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x1 -> 170x21 -> 171x5` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `295587901` (`gamma_exact = 6695.600310 <= 6695.611700`).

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
def W14_GAMMA_NUM : Nat := 66956117
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 21 W14_EPS_172
  , .primal 171 5 W14_EPS_172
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
[0, 2503155008, 5001258240, 7494309696, 9982309376, 12465257280, 14943153408, 17415997760, 19883790336, 22346531136,
  24804220160, 27256857408, 29704442880, 32146976576, 34584458496, 37016888640, 39444267008, 41866593600, 44283868416, 46696091456,
  49103262720, 51505382208, 53902449920, 56294465856, 58681430016, 61063342400, 63440203008, 65812011840, 68178768896, 70540474176,
  72897127680, 75248729408, 77595279360, 79936777536, 82273223936, 84604618560, 86930961408, 89252252480, 91568491776, 93879679296,
  96185815040, 98486899008, 100782931200, 103073911616, 105359840256, 107640717120, 109916542208, 112187315520, 114453037056, 116713706816,
  118969324800, 121219891008, 123465405440, 125705868096, 127941278976, 130171638080, 132396945408, 134617200960, 136832404736, 139042556736,
  141247656960, 143447705408, 145642702080, 147832646976, 150017540096, 152197381440, 154372171008, 156541908800, 158706594816, 160866229056,
  163020811520, 165170342208, 167314821120, 169454248256, 171588623616, 173717947200, 175842219008, 177961439040, 180075607296, 182184723776,
  184288788480, 186387801408, 188481762560, 190570671936, 192654529536, 194733335360, 196807089408, 198875791680, 200939442176, 202998040896,
  205051587840, 207100083008, 209143526400, 211181918016, 213215257856, 215243545920, 217266782208, 219284966720, 221298099456, 223306180416,
  225309209600, 227307187008, 229300112640, 231287986496, 233270808576, 235248578880, 237221297408, 239188964160, 241151579136, 243109142336,
  245061653760, 247009113408, 248951521280, 250888877376, 252821181696, 254748434240, 256670635008, 258587784000, 260499881216, 262406926656,
  264308920320, 266205862208, 268097752320, 269984590656, 271866377216, 273743112000, 275614795008, 277481426240, 279343005696, 281199533376,
  283051009280, 284897433408, 286738805760, 288575126336, 290406395136, 292232612160, 294053777408, 295869890880, 297680952576, 299486962496,
  301287920640, 303083827008, 304874681600, 306660484416, 308441235456, 310216934720, 311987582208, 313753177920, 315513721856, 317269214016,
  319019654400, 320765043008, 322505379840, 324240664896, 325970898176, 327696079680, 329416209408, 331131287360, 332841313536, 334546287936,
  336246210560, 337941081408, 339630900480, 341315667776, 342995383296, 344670047040, 346339659008, 348004219200, 349663727616, 351318184256,
  352967589120, 354611942208, 356251243520, 357885493056, 359514690816, 361138836800, 362757931008, 364371973440, 365980964096, 367584902976,
  369183790080, 370777625408, 372366408960, 373950140736, 375528820736, 377102448960, 378671025408, 380234550080, 381793022976, 383346444096,
  384894813440, 386438131008, 387976396800, 389509610816, 391037773056, 392560883520, 394078942208, 395591949120, 397099904256, 398602807616,
  400100659200, 401593459008, 403081207040, 404563903296, 406041547776, 407514140480, 408981681408, 410444170560, 411901607936, 413353993536,
  414801327360, 416243609408, 417680839680, 419113018176, 420540144896, 421962219840, 423379243008, 424791214400, 426198134016, 427600001856,
  428996817920, 430388582208, 431775294720, 433156955456, 434533564416, 435905121600, 437271627008, 438633080640, 439989482496, 441340832576,
  442687130880, 444028377408, 445364572160, 446695715136, 448021806336, 449342845760, 450658833408, 451969769280, 453275653376, 454576485696,
  455872266240, 457162995008, 458448672000, 459729297216, 461004870656, 462275392320, 463540862208, 464801280320, 466056646656, 467306961216,
  468552224000, 469792435008, 471027594240, 472257701696, 473482757376, 474702761280, 475917713408, 477127613760, 478332462336, 479532259136,
  480727004160, 481916697408, 483101338880, 484280928576, 485455466496, 486624952640, 487789387008, 488948769600, 490103100416, 491252379456,
  492396606720, 493535782208, 494669905920, 495798977856, 496922998016, 498041966400, 499155883008, 500264747840, 501368560896, 502467322176,
  503561031680, 504649689408, 505733295360, 506811849536, 507885351936, 508953802560, 510017201408, 511075548480, 512128843776, 513177087296,
  514220279040, 515258419008, 516291507200, 517319543616, 518342528256, 519360461120, 520373342208, 521381171520, 522383949056, 523381674816,
  524374348800, 525361971008, 526344541440, 527322060096, 528294526976, 529261942080, 530224305408, 531181616960, 532133876736, 533081084736,
  534023240960, 534960345408, 535892398080, 536819398976, 537741348096, 538658245440, 539570091008, 540476884800, 541378626816, 542275317056,
  543166955520, 544053542208, 544935077120, 545811560256, 546682991616, 547549371200, 548410699008, 549266975040, 550118199296, 550964371776,
  551805492480, 552641561408, 553472578560, 554298543936, 555119457536, 555935319360, 556746129408, 557551887680, 558352594176, 559148248896,
  559938851840, 560724403008, 561504902400, 562280350016, 563050745856, 563816089920, 564576382208, 565331622720, 566081811456, 566826948416,
  567567033600, 568302067008, 569032048640, 569756978496, 570476856576, 571191682880, 571901457408, 572606180160, 573305851136, 574000470336,
  574690037760, 575374553408, 576054017280, 576728429376, 577397789696, 578062098240, 578721355008, 579375560000, 580024713216, 580668814656,
  581307864320, 581941862208, 582570808320, 583194702656, 583813545216, 584427336000, 585036075008, 585639762240, 586238397696, 586831981376,
  587420513280, 588003993408, 588582421760, 589155798336, 589724123136, 590287396160, 590845617408, 591398786880, 591946904576, 592489970496,
  593027984640, 593560947008, 594088857600, 594611716416, 595129523456, 595642278720, 596149982208, 596652633920, 597150233856, 597642782016,
  598130278400, 598612723008, 599090115840, 599562456896, 600029746176, 600491983680, 600949169408, 601401303360, 601848385536, 602290415936,
  602727394560, 603159321408, 603586196480, 604008019776, 604424791296, 604836511040, 605243179008, 605644795200, 606041359616, 606432872256,
  606819333120, 607200742208, 607577099520, 607948405056, 608314658816, 608675860800, 609032011008, 609383109440, 609729156096, 610070150976,
  610406094080, 610736985408, 611062824960, 611383612736, 611699348736, 612010032960, 612315665408, 612616246080, 612911774976, 613202252096,
  613487677440, 613768051008, 614043372800, 614313642816, 614578861056, 614839027520, 615094142208, 615344205120, 615589216256, 615829175616,
  616064083200, 616293939008, 616518743040, 616738495296, 616953195776, 617162844480, 617367441408, 617566986560, 617761479936, 617950921536,
  618135311360, 618314649408, 618488935680, 618658170176, 618822352896, 618981483840, 619135563008, 619284590400, 619428566016, 619567489856,
  619701361920, 619830182208, 619953950720, 620072667456, 620186332416, 620294945600, 620398507008, 620497016640, 620590474496, 620678880576,
  620762234880, 620840537408, 620913788160, 620981987136, 621045134336, 621103229760, 621156273408, 621204265280, 621247205376, 621285093696,
  621317930240, 621345715008, 621368448000, 621386129216, 621398758656, 621406336320, 621408862208, 621406336320, 621398758656, 621386129216,
  621368448000, 621345715008, 621317930240, 621285093696, 621247205376, 621204265280, 621156273408, 621103229760, 621045134336, 620981987136,
  620913788160, 620840537408, 620762234880, 620678880576, 620590474496, 620497016640, 620398507008, 620294945600, 620186332416, 620072667456,
  619953950720, 619830182208, 619701361920, 619567489856, 619428566016, 619284590400, 619135563008, 618981483840, 618822352896, 618658170176,
  618488935680, 618314649408, 618135311360, 617950921536, 617761479936, 617566986560, 617367441408, 617162844480, 616953195776, 616738495296,
  616518743040, 616293939008, 616064083200, 615829175616, 615589216256, 615344205120, 615094142208, 614839027520, 614578861056, 614313642816,
  614043372800, 613768051008, 613487677440, 613202252096, 612911774976, 612616246080, 612315665408, 612010032960, 611699348736, 611383612736,
  611062824960, 610736985408, 610406094080, 610070150976, 609729156096, 609383109440, 609032011008, 608675860800, 608314658816, 607948405056,
  607577099520, 607200742208, 606819333120, 606432872256, 606041359616, 605644795200, 605243179008, 604836511040, 604424791296, 604008019776,
  603586196480, 603159321408, 602727394560, 602290415936, 601848385536, 601401303360, 600949169408, 600491983680, 600029746176, 599562456896,
  599090115840, 598612723008, 598130278400, 597642782016, 597150233856, 596652633920, 596149982208, 595642278720, 595129523456, 594611716416,
  594088857600, 593560947008, 593027984640, 592489970496, 591946904576, 591398786880, 590845617408, 590287396160, 589724123136, 589155798336,
  588582421760, 588003993408, 587420513280, 586831981376, 586238397696, 585639762240, 585036075008, 584427336000, 583813545216, 583194702656,
  582570808320, 581941862208, 581307864320, 580668814656, 580024713216, 579375560000, 578721355008, 578062098240, 577397789696, 576728429376,
  576054017280, 575374553408, 574690037760, 574000470336, 573305851136, 572606180160, 571901457408, 571191682880, 570476856576, 569756978496,
  569032048640, 568302067008, 567567033600, 566826948416, 566081811456, 565331622720, 564576382208, 563816089920, 563050745856, 562280350016,
  561504902400, 560724403008, 559938851840, 559148248896, 558352594176, 557551887680, 556746129408, 555935319360, 555119457536, 554298543936,
  553472578560, 552641561408, 551805492480, 550964371776, 550118199296, 549266975040, 548410699008, 547549371200, 546682991616, 545811560256,
  544935077120, 544053542208, 543166955520, 542275317056, 541378626816, 540476884800, 539570091008, 538658245440, 537741348096, 536819398976,
  535892398080, 534960345408, 534023240960, 533081084736, 532133876736, 531181616960, 530224305408, 529261942080, 528294526976, 527322060096,
  526344541440, 525361971008, 524374348800, 523381674816, 522383949056, 521381171520, 520373342208, 519360461120, 518342528256, 517319543616,
  516291507200, 515258419008, 514220279040, 513177087296, 512128843776, 511075548480, 510017201408, 508953802560, 507885351936, 506811849536,
  505733295360, 504649689408, 503561031680, 502467322176, 501368560896, 500264747840, 499155883008, 498041966400, 496922998016, 495798977856,
  494669905920, 493535782208, 492396606720, 491252379456, 490103100416, 488948769600, 487789387008, 486624952640, 485455466496, 484280928576,
  483101338880, 481916697408, 480727004160, 479532259136, 478332462336, 477127613760, 475917713408, 474702761280, 473482757376, 472257701696,
  471027594240, 469792435008, 468552224000, 467306961216, 466056646656, 464801280320, 463540862208, 462275392320, 461004870656, 459729297216,
  458448672000, 457162995008, 455872266240, 454576485696, 453275653376, 451969769280, 450658833408, 449342845760, 448021806336, 446695715136,
  445364572160, 444028377408, 442687130880, 441340832576, 439989482496, 438633080640, 437271627008, 435905121600, 434533564416, 433156955456,
  431775294720, 430388582208, 428996817920, 427600001856, 426198134016, 424791214400, 423379243008, 421962219840, 420540144896, 419113018176,
  417680839680, 416243609408, 414801327360, 413353993536, 411901607936, 410444170560, 408981681408, 407514140480, 406041547776, 404563903296,
  403081207040, 401593459008, 400100659200, 398602807616, 397099904256, 395591949120, 394078942208, 392560883520, 391037773056, 389509610816,
  387976396800, 386438131008, 384894813440, 383346444096, 381793022976, 380234550080, 378671025408, 377102448960, 375528820736, 373950140736,
  372366408960, 370777625408, 369183790080, 367584902976, 365980964096, 364371973440, 362757931008, 361138836800, 359514690816, 357885493056,
  356251243520, 354611942208, 352967589120, 351318184256, 349663727616, 348004219200, 346339659008, 344670047040, 342995383296, 341315667776,
  339630900480, 337941081408, 336246210560, 334546287936, 332841313536, 331131287360, 329416209408, 327696079680, 325970898176, 324240664896,
  322505379840, 320765043008, 319019654400, 317269214016, 315513721856, 313753177920, 311987582208, 310216934720, 308441235456, 306660484416,
  304874681600, 303083827008, 301287920640, 299486962496, 297680952576, 295869890880, 294053777408, 292232612160, 290406395136, 288575126336,
  286738805760, 284897433408, 283051009280, 281199533376, 279343005696, 277481426240, 275614795008, 273743112000, 271866377216, 269984590656,
  268097752320, 266205862208, 264308920320, 262406926656, 260499881216, 258587784000, 256670635008, 254748434240, 252821181696, 250888877376,
  248951521280, 247009113408, 245061653760, 243109142336, 241151579136, 239188964160, 237221297408, 235248578880, 233270808576, 231287986496,
  229300112640, 227307187008, 225309209600, 223306180416, 221298099456, 219284966720, 217266782208, 215243545920, 213215257856, 211181918016,
  209143526400, 207100083008, 205051587840, 202998040896, 200939442176, 198875791680, 196807089408, 194733335360, 192654529536, 190570671936,
  188481762560, 186387801408, 184288788480, 182184723776, 180075607296, 177961439040, 175842219008, 173717947200, 171588623616, 169454248256,
  167314821120, 165170342208, 163020811520, 160866229056, 158706594816, 156541908800, 154372171008, 152197381440, 150017540096, 147832646976,
  145642702080, 143447705408, 141247656960, 139042556736, 136832404736, 134617200960, 132396945408, 130171638080, 127941278976, 125705868096,
  123465405440, 121219891008, 118969324800, 116713706816, 114453037056, 112187315520, 109916542208, 107640717120, 105359840256, 103073911616,
  100782931200, 98486899008, 96185815040, 93879679296, 91568491776, 89252252480, 86930961408, 84604618560, 82273223936, 79936777536,
  77595279360, 75248729408, 72897127680, 70540474176, 68178768896, 65812011840, 63440203008, 61063342400, 58681430016, 56294465856,
  53902449920, 51505382208, 49103262720, 46696091456, 44283868416, 41866593600, 39444267008, 37016888640, 34584458496, 32146976576,
  29704442880, 27256857408, 24804220160, 22346531136, 19883790336, 17415997760, 14943153408, 12465257280, 9982309376, 7494309696,
  5001258240, 2503155008, 0]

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
[0, 357089926, 713460347, 1069111263, 1424042674, 1778254580, 2131746981, 2484519877, 2836573268, 3187907154,
  3538521535, 3888416411, 4237591782, 4586047648, 4933784009, 5280800865, 5627098216, 5972676062, 6317534403, 6661673240,
  7005092572, 7347792399, 7689772721, 8031033538, 8371574850, 8711396657, 9050498959, 9388881756, 9726545048, 10063488835,
  10399713118, 10735217896, 11070003169, 11404068937, 11737415200, 12070041958, 12401949211, 12733136959, 13063605202, 13393353940,
  13722383173, 14050692901, 14378283124, 14705153842, 15031305055, 15356736763, 15681448966, 16005441664, 16328714857, 16651268545,
  16973102728, 17294217406, 17614612579, 17934288247, 18253244410, 18571481067, 18888998219, 19205795866, 19521874008, 19837232645,
  20151871776, 20465791402, 20778991523, 21091472138, 21403233248, 21714274853, 22024596952, 22334199546, 22643082635, 22951246218,
  23258690296, 23565414868, 23871419935, 24176705497, 24481271553, 24785118104, 25088245149, 25390652689, 25692340723, 25993309252,
  26293558275, 26593087793, 26891897805, 27189988312, 27487359313, 27784010809, 28079942799, 28375155284, 28669648263, 28963421737,
  29256475705, 29548810168, 29840425125, 30131320577, 30421496524, 30710952965, 30999689901, 31287707332, 31575005257, 31861583677,
  32147442592, 32432582002, 32717001907, 33000702306, 33283683200, 33565944589, 33847486473, 34128308852, 34408411726, 34687795096,
  34966458961, 35244403321, 35521628176, 35798133526, 36073919372, 36348985713, 36623332550, 36896959882, 37169867710, 37442056033,
  37713524852, 37984274166, 38254303976, 38523614282, 38792205083, 39060076380, 39327228173, 39593660462, 39859373247, 40124366527,
  40388640303, 40652194575, 40915029343, 41177144607, 41438540367, 41699216623, 41959173375, 42218410623, 42476928367, 42734726607,
  42991805343, 43248164574, 43503804301, 43758724524, 44012925243, 44266406458, 44519168168, 44771210374, 45022533076, 45273136273,
  45523019966, 45772184154, 46020628838, 46268354017, 46515359691, 46761645861, 47007212526, 47252059686, 47496187341, 47739595491,
  47982284135, 48224253274, 48465502908, 48706033036, 48945843659, 49184934776, 49423306387, 49660958492, 49897891091, 50134104184,
  50369597771, 50604371852, 50838426427, 51071761495, 51304377057, 51536273112, 51767449660, 51997906701, 52227644235, 52456662262,
  52684960782, 52912539795, 53139399301, 53365539300, 53590959792, 53815660776, 54039642253, 54262904222, 54485446684, 54707269638,
  54928373085, 55148757024, 55368421456, 55587366380, 55805591797, 56023097706, 56239884108, 56455951002, 56671298389, 56885926269,
  57099834642, 57313023508, 57525492867, 57737242719, 57948273064, 58158583902, 58368175234, 58577047059, 58785199378, 58992632191,
  59199345498, 59405339300, 59610613596, 59815168387, 60019003673, 60222119454, 60424515731, 60626192504, 60827149773, 61027387538,
  61226905799, 61425704557, 61623783812, 61821143564, 62017783814, 62213704562, 62408905808, 62603387552, 62797149795, 62990192537,
  63182515778, 63374119518, 63565003758, 63755168497, 63944613736, 64133339475, 64321345714, 64508632454, 64695199694, 64881047435,
  65066175677, 65250584420, 65434273664, 65617243408, 65799493653, 65981024399, 66161835646, 66341927394, 66521299643, 66699952392,
  66877885642, 67055099392, 67231593643, 67407368394, 67582423644, 67756759394, 67930375643, 68103272391, 68275449638, 68446907383,
  68617645626, 68787664367, 68956963605, 69125543340, 69293403571, 69460544298, 69626965521, 69792667239, 69957649451, 70121912157,
  70285455356, 70448279048, 70610383233, 70771767910, 70932433078, 71092378737, 71251604886, 71410111524, 71567898651, 71724966267,
  71881314371, 72036942962, 72191852040, 72346041605, 72499511655, 72652262191, 72804293212, 72955604717, 73106196706, 73256069179,
  73405222135, 73553655574, 73701369495, 73848363899, 73994638785, 74140194152, 74285030001, 74429146331, 74572543143, 74715220436,
  74857178210, 74998416465, 75138935201, 75278734419, 75417814118, 75556174299, 75693814962, 75830736107, 75966937735, 76102419846,
  76237182441, 76371225520, 76504549083, 76637153132, 76769037667, 76900202688, 77030648197, 77160374194, 77289380681, 77417667658,
  77545235126, 77672083087, 77798211541, 77923620490, 78048309935, 78172279878, 78295530319, 78418061260, 78539872703, 78660964648,
  78781337098, 78900990053, 79019923516, 79138137487, 79255631969, 79372406963, 79488462470, 79603798492, 79718415031, 79832312088,
  79945489664, 80057947761, 80169686380, 80280705523, 80391005191, 80500585385, 80609446107, 80717587357, 80825009136, 80931711445,
  81037694285, 81142957656, 81247501559, 81351325993, 81454430959, 81556816457, 81658482486, 81759429046, 81859656137, 81959163757,
  82057951906, 82156020582, 82253369785, 82349999513, 82445909764, 82541100536, 82635571828, 82729323638, 82822355963, 82914668801,
  83006262150, 83097136007, 83187290369, 83276725234, 83365440599, 83453436461, 83540712817, 83627269664, 83713106998, 83798224817,
  83882623117, 83966301895, 84049261147, 84131500871, 84213021063, 84293821720, 84373902838, 84453264415, 84531906447, 84609828931,
  84687031864, 84763515243, 84839279065, 84914323327, 84988648027, 85062253162, 85135138730, 85207304728, 85278751155, 85349478008,
  85419485286, 85488772987, 85557341109, 85625189651, 85692318613, 85758727993, 85824417791, 85889388007, 85953638640, 86017169691,
  86079981160, 86142073048, 86203445355, 86264098083, 86324031233, 86383244807, 86441738807, 86499513235, 86556568094, 86612903387,
  86668519117, 86723415287, 86777591900, 86831048961, 86883786474, 86935804443, 86987102874, 87037681771, 87087541139, 87136680985,
  87185101313, 87232802130, 87279783443, 87326045257, 87371587580, 87416410418, 87460513778, 87503897668, 87546562095, 87588507067,
  87629732591, 87670238676, 87710025329, 87749092558, 87787440371, 87825068776, 87861977782, 87898167396, 87933637627, 87968388482,
  88002419970, 88035732098, 88068324873, 88100198303, 88131352395, 88161787157, 88191502594, 88220498713, 88248775520, 88276333020,
  88303171218, 88329290118, 88354689724, 88379370039, 88403331066, 88426572806, 88449095261, 88470898430, 88491982312, 88512346905,
  88531992206, 88550918210, 88569124912, 88586612304, 88603380378, 88619429124, 88634758529, 88649368580, 88663259262, 88676430558,
  88688882451, 88700614922, 88711627952, 88721921520, 88731495606, 88740350188, 88748485244, 88755900753, 88762596691, 88768573037,
  88773829767, 88778366860, 88782184293, 88785282044, 88787660092, 88789318416, 88790256995, 88790475809, 88789974838, 88788754065,
  88786813471, 88784153039, 88780772754, 88776672600, 88771852563, 88766312631, 88760052791, 88753073033, 88745373347, 88736953725,
  88727814160, 88717954646, 88707375179, 88696075756, 88684056375, 88671317036, 88657857739, 88643678488, 88628779286, 88613160139,
  88596821055, 88579762041, 88561983108, 88543484268, 88524265534, 88504326921, 88483668444, 88462290122, 88440191973, 88417374018,
  88393836279, 88369578779, 88344601542, 88318904595, 88292487964, 88265351678, 88237495767, 88208920260, 88179625190, 88149610589,
  88118876490, 88087422928, 88055249939, 88022357558, 87988745822, 87954414769, 87919364437, 87883594864, 87847106090, 87809898153,
  87771971094, 87733324952, 87693959767, 87653875580, 87613072429, 87571550355, 87529309397, 87486349594, 87442670984, 87398273605,
  87353157494, 87307322688, 87260769221, 87213497128, 87165506442, 87116797194, 87067369414, 87017223130, 86966358369, 86914775156,
  86862473513, 86809453460, 86755715015, 86701258192, 86646083004, 86590189461, 86533577568, 86476247328, 86418198739, 86359431797,
  86299946493, 86239742814, 86178820741, 86117180252, 86054821320, 85991743911, 85927947987, 85863433502, 85798200406, 85732248641,
  85665578142, 85598188837, 85530080645, 85461253479, 85391707241, 85321441826, 85250457117, 85178752988, 85106329302, 85033185910,
  84959322650, 84884739348, 84809435815, 84733411848, 84656667226, 84579201710, 84501015080, 84422107135, 84342477690, 84262126576,
  84181053641, 84099258748, 84016741781, 83933502635, 83849541219, 83764857457, 83679451287, 83593322660, 83506471541, 83418897908,
  83330601751, 83241583071, 83151841883, 83061378212, 82970192093, 82878283573, 82785652709, 82692299568, 82598224225, 82503426765,
  82407907282, 82311665879, 82214702665, 82117017757, 82018611280, 81919483366, 81819634153, 81719063786, 81617772416, 81515760198,
  81413027293, 81309573867, 81205400090, 81100506137, 80994892185, 80888558416, 80781505019, 80673732197, 80565240152, 80456029090,
  80346099216, 80235450736, 80124083856, 80011998782, 79899195720, 79785674879, 79671436467, 79556480690, 79440807751, 79324417851,
  79207311188, 79089487957, 78970948348, 78851692550, 78731720745, 78611033111, 78489629822, 78367511046, 78244676945, 78121127675,
  77996863386, 77871884224, 77746190329, 77619781831, 77492658853, 77364821508, 77236269900, 77107004125, 76977024267, 76846330401,
  76714922590, 76582800885, 76449965326, 76316415941, 76182152744, 76047175736, 75911484905, 75775080226, 75637961655, 75500129135,
  75361582591, 75222321932, 75082347050, 74941657816, 74800254086, 74658135693, 74515302451, 74371754153, 74227490570, 74082511451,
  73936816520, 73790405477, 73643277996, 73495433725, 73346872284, 73197593266, 73047596232, 72896880715, 72745446214, 72593292195,
  72440418089, 72286823290, 72132507154, 71977468995, 71821708087, 71665223658, 71508014892, 71350080923, 71191420834, 71032033654,
  70871918355, 70711073847, 70549498977, 70387192523, 70224153188, 70060379598, 69895870293, 69730623723, 69564638236, 69397912071,
  69230443347, 69062230047, 68893270001, 68723560865, 68553100084, 68381889782, 68209932126, 68037229164, 67863782783, 67689594915,
  67514667456, 67339002985, 67162602720, 66985468488, 66807602078, 66629005242, 66449679695, 66269627114, 66088849140, 65907347375,
  65725123339, 65542178559, 65358514526, 65174132692, 64989034472, 64803221243, 64616694296, 64429454932, 64241504413, 64052843963,
  63863474768, 63673397925, 63482614542, 63291125689, 63098932395, 62906035650, 62712436405, 62518135570, 62323134016, 62127432519,
  61931031869, 61733932815, 61536136064, 61337642282, 61138452093, 60938566754, 60737988037, 60536716308, 60334752002, 60132095396,
  59928746721, 59724706283, 59519974223, 59314550636, 59108436303, 58901631219, 58694135332, 58485948542, 58277070701, 58067501611,
  57857241024, 57646288774, 57434644510, 57222307828, 57009278272, 56795555471, 56581138858, 56366027811, 56150221796, 55933720074,
  55716522292, 55498627739, 55280035491, 55060744562, 54840753903, 54620062400, 54398669033, 54176572551, 53953771635, 53730264894,
  53506050864, 53281128181, 53055495227, 52829150308, 52602091647, 52374317649, 52145826508, 51916615927, 51686683940, 51456028392,
  51224646859, 50992537134, 50759696565, 50526122794, 50291812906, 50056764174, 49820973670, 49584438327, 49347154980, 49109120303,
  48870330798, 48630782848, 48390472684, 48149396376, 47907549843, 47664928785, 47421528906, 47177345516, 46932373717, 46686608390,
  46440044181, 46192675484, 45944496428, 45695500854, 45445682301, 45195033977, 44943548824, 44691219285, 44438037387, 44183994702,
  43929082301, 43673290703, 43416609820, 43159028883, 42900536395, 42641119938, 42380766106, 42119460348, 41857186767, 41593927878,
  41329664238, 41064374004, 40798032266, 40530609326, 40262710738, 39994344424, 39725497005, 39456149496, 39186309840, 38915975155,
  38645236137, 38373918485, 38102102485, 37829785126, 37556963354, 37283634075, 37009794150, 36735440398, 36460569592, 36185172558,
  35909251882, 35632804197, 35355826085, 35078314080, 34800264661, 34521668067, 34242526870, 33962837388, 33682595896, 33401798586,
  33120435136, 32838508105, 32556013529, 32272947352, 31989305466, 31705083696, 31420277799, 31134883458, 30848889359, 30562297975,
  30275104769, 29987305121, 29698894331, 29409867618, 29120307888, 28830283519, 28539613172, 28248306460, 27956343104, 27663717604,
  27370439747, 27076488445, 26781857904, 26486637242, 26190725265, 25894115793, 25596802550, 25298779099, 25000038884, 24700575227,
  24400398426, 24099484319, 23797825784, 23495415505, 23192264036, 22888345698, 22583652701, 22278195752, 21971947914, 21664958380,
  21357180291, 21048585392, 20739164677, 20428908868, 20117808469, 19805874590, 19493076319, 19179403376, 18864845219, 18549390969,
  18233051937, 17915794108, 17597605627, 17278474305, 16958421884, 16637419214, 16315400912, 15992407526, 15668412584, 15343378970,
  15017332545, 14690213148, 14362056203, 14032787314, 13702427683, 13370948518, 13038328996, 12704553208, 12369596880, 12033434535,
  11696047275, 11357411466, 11017502609, 10676296978, 10333762264, 9989894429, 9644638143, 9297961578, 8949831174, 8600211198,
  8249063455, 7896348166, 7542021775, 7186038857, 6828350073, 6468913977, 6107658705, 5744522458, 5379438209, 5012332435,
  4643124447, 4271725819, 3898037991, 3521955401, 3143346955, 2762071689, 2377967499, 1990844801, 1600481073, 1206604655,
  808883768, 406897947, 0]

private def eVec130 : List Nat :=
[0, 3893045, 7782648, 11668771, 15551377, 19430431, 23305895, 27177733, 31045910, 34910388,
  38771132, 42628105, 46481271, 50330595, 54176040, 58017570, 61855150, 65688745, 69518318, 73343833,
  77165257, 80982552, 84795683, 88604617, 92409316, 96209746, 100005873, 103797660, 107585074, 111368079,
  115146640, 118920724, 122690295, 126455319, 130215761, 133971587, 137722763, 141469254, 145211027, 148948047,
  152680280, 156407693, 160130252, 163847922, 167560671, 171268465, 174971269, 178669052, 182361778, 186049416,
  189731932, 193409293, 197081466, 200748418, 204410116, 208066527, 211717618, 215363358, 219003714, 222638652,
  226268141, 229892149, 233510643, 237123591, 240730961, 244332722, 247928841, 251519286, 255104027, 258683031,
  262256266, 265823703, 269385308, 272941051, 276490901, 280034827, 283572797, 287104781, 290630748, 294150668,
  297664509, 301172241, 304673833, 308169257, 311658480, 315141473, 318618205, 322088648, 325552770, 329010542,
  332461935, 335906918, 339345463, 342777539, 346203117, 349622168, 353034664, 356440574, 359839869, 363232522,
  366618503, 369997783, 373370333, 376736126, 380095133, 383447325, 386792674, 390131153, 393462732, 396787384,
  400105082, 403415796, 406719501, 410016167, 413305769, 416588277, 419863666, 423131907, 426392974, 429646839,
  432893477, 436132859, 439364959, 442589752, 445807209, 449017305, 452220013, 455415308, 458603162, 461783551,
  464956447, 468121826, 471279662, 474429928, 477572600, 480707652, 483835058, 486954794, 490066834, 493171154,
  496267728, 499356531, 502437539, 505510728, 508576072, 511633547, 514683129, 517724794, 520758517, 523784275,
  526802044, 529811800, 532813518, 535807177, 538792751, 541770218, 544739555, 547700737, 550653743, 553598549,
  556535132, 559463470, 562383539, 565295318, 568198783, 571093913, 573980685, 576859077, 579729067, 582590633,
  585443753, 588288405, 591124569, 593952222, 596771342, 599581910, 602383903, 605177300, 607962080, 610738223,
  613505708, 616264513, 619014619, 621756005, 624488651, 627212536, 629927641, 632633944, 635331427, 638020070,
  640699852, 643370755, 646032758, 648685842, 651329989, 653965179, 656591392, 659208611, 661816815, 664415987,
  667006107, 669587158, 672159121, 674721977, 677275708, 679820297, 682355724, 684881974, 687399027, 689906866,
  692405473, 694894831, 697374924, 699845732, 702307241, 704759431, 707202288, 709635793, 712059930, 714474683,
  716880035, 719275970, 721662472, 724039525, 726407111, 728765217, 731113826, 733452921, 735782489, 738102513,
  740412977, 742713868, 745005169, 747286866, 749558943, 751821387, 754074182, 756317313, 758550767, 760774529,
  762988585, 765192920, 767387521, 769572374, 771747465, 773912780, 776068306, 778214030, 780349937, 782476015,
  784592252, 786698632, 788795145, 790881777, 792958515, 795025348, 797082261, 799129244, 801166284, 803193369,
  805210487, 807217625, 809214773, 811201919, 813179050, 815146157, 817103226, 819050248, 820987211, 822914104,
  824830916, 826737637, 828634255, 830520761, 832397144, 834263393, 836119499, 837965451, 839801240, 841626855,
  843442287, 845247526, 847042563, 848827389, 850601993, 852366367, 854120502, 855864388, 857598018, 859321382,
  861034471, 862737278, 864429794, 866112010, 867783918, 869445511, 871096780, 872737717, 874368316, 875988568,
  877598465, 879198001, 880787168, 882365959, 883934366, 885492384, 887040005, 888577223, 890104030, 891620421,
  893126389, 894621928, 896107032, 897581694, 899045909, 900499671, 901942974, 903375813, 904798182, 906210076,
  907611490, 909002418, 910382855, 911752797, 913112239, 914461176, 915799604, 917127518, 918444913, 919751786,
  921048132, 922333947, 923609228, 924873971, 926128171, 927371826, 928604931, 929827484, 931039482, 932240920,
  933431797, 934612109, 935781854, 936941028, 938089629, 939227655, 940355103, 941471971, 942578257, 943673959,
  944759075, 945833603, 946897542, 947950889, 948993644, 950025804, 951047369, 952058338, 953058709, 954048481,
  955027654, 955996227, 956954200, 957901571, 958838340, 959764507, 960680072, 961585035, 962479396, 963363155,
  964236312, 965098867, 965950821, 966792175, 967622929, 968443083, 969252640, 970051600, 970839963, 971617731,
  972384906, 973141489, 973887481, 974622884, 975347700, 976061931, 976765578, 977458643, 978141130, 978813039,
  979474374, 980125137, 980765331, 981394957, 982014020, 982622521, 983220465, 983807853, 984384690, 984950979,
  985506723, 986051925, 986586590, 987110720, 987624321, 988127395, 988619948, 989101983, 989573504, 990034516,
  990485023, 990925030, 991354542, 991773563, 992182099, 992580154, 992967733, 993344842, 993711486, 994067671,
  994413402, 994748684, 995073524, 995387926, 995691898, 995985446, 996268574, 996541290, 996803600, 997055511,
  997297028, 997528159, 997748910, 997959289, 998159302, 998348955, 998528258, 998697215, 998855836, 999004127,
  999142096, 999269751, 999387099, 999494148, 999590907, 999677382, 999753583, 999819517, 999875193, 999920620,
  999955805, 999980758, 999995486, 1000000000, 999994307, 999978418, 999952340, 999916083, 999869656, 999813069,
  999746332, 999669453, 999582442, 999485310, 999378065, 999260718, 999133279, 998995758, 998848165, 998690510,
  998522804, 998345057, 998157280, 997959483, 997751677, 997533874, 997306082, 997068315, 996820582, 996562895,
  996295266, 996017705, 995730223, 995432834, 995125547, 994808375, 994481329, 994144421, 993797664, 993441070,
  993074650, 992698416, 992312382, 991916559, 991510960, 991095598, 990670486, 990235635, 989791059, 989336772,
  988872786, 988399114, 987915769, 987422765, 986920116, 986407835, 985885935, 985354431, 984813336, 984262664,
  983702429, 983132645, 982553326, 981964487, 981366142, 980758306, 980140992, 979514217, 978877993, 978232337,
  977577264, 976912787, 976238923, 975555686, 974863091, 974161155, 973449893, 972729319, 971999450, 971260302,
  970511890, 969754229, 968987337, 968211229, 967425921, 966631429, 965827770, 965014959, 964193015, 963361952,
  962521787, 961672538, 960814221, 959946853, 959070450, 958185030, 957290610, 956387207, 955474838, 954553521,
  953623272, 952684109, 951736050, 950779112, 949813314, 948838672, 947855204, 946862928, 945861863, 944852026,
  943833435, 942806109, 941770065, 940725321, 939671897, 938609810, 937539080, 936459723, 935371759, 934275207,
  933170085, 932056412, 930934206, 929803487, 928664274, 927516585, 926360439, 925195856, 924022854, 922841453,
  921651672, 920453530, 919247046, 918032241, 916809132, 915577740, 914338085, 913090185, 911834061, 910569732,
  909297218, 908016537, 906727712, 905430760, 904125702, 902812558, 901491347, 900162090, 898824807, 897479517,
  896126242, 894765000, 893395812, 892018699, 890633680, 889240775, 887840006, 886431393, 885014956, 883590716,
  882158694, 880718912, 879271390, 877816150, 876353214, 874882603, 873404340, 871918445, 870424941, 868923850,
  867415194, 865898996, 864375278, 862844062, 861305372, 859759230, 858205658, 856644681, 855076320, 853500599,
  851917541, 850327169, 848729507, 847124578, 845512406, 843893013, 842266425, 840632663, 838991753, 837343717,
  835688580, 834026366, 832357098, 830680801, 828997499, 827307215, 825609975, 823905801, 822194719, 820476752,
  818751925, 817020263, 815281789, 813536528, 811784504, 810025743, 808260267, 806488103, 804709273, 802923804,
  801131719, 799333043, 797527801, 795716017, 793897716, 792072922, 790241660, 788403955, 786559831, 784709313,
  782852425, 780989193, 779119640, 777243792, 775361673, 773473307, 771578720, 769677935, 767770978, 765857873,
  763938645, 762013318, 760081916, 758144464, 756200988, 754251510, 752296056, 750334650, 748367316, 746394079,
  744414964, 742429994, 740439194, 738442588, 736440201, 734432056, 732418178, 730398591, 728373319, 726342387,
  724305818, 722263636, 720215865, 718162530, 716103655, 714039262, 711969376, 709894021, 707813220, 705726998,
  703635378, 701538383, 699436037, 697328364, 695215388, 693097130, 690973616, 688844869, 686710911, 684571766,
  682427457, 680278007, 678123440, 675963779, 673799046, 671629264, 669454457, 667274647, 665089857, 662900109,
  660705428, 658505834, 656301351, 654092001, 651877806, 649658805, 647435033, 645206528, 642973326, 640735463,
  638492974, 636245897, 633994265, 631738114, 629477478, 627212393, 624942892, 622669009, 620390779, 618108233,
  615821407, 613530332, 611235041, 608935567, 606631942, 604324197, 602012365, 599696477, 597376565, 595052658,
  592724788, 590392985, 588057280, 585717702, 583374282, 581027049, 578676032, 576321260, 573962762, 571600568,
  569234704, 566865201, 564492085, 562115384, 559735126, 557351338, 554964048, 552573282, 550179067, 547781430,
  545380397, 542975994, 540568247, 538157181, 535742823, 533325198, 530904330, 528480245, 526052967, 523622522,
  521188932, 518752223, 516312419, 513869543, 511423619, 508974670, 506522720, 504067792, 501609908, 499149092,
  496685366, 494218752, 491749273, 489276950, 486801806, 484323862, 481843139, 479359660, 476873445, 474384515,
  471892892, 469398595, 466901646, 464402065, 461899872, 459395087, 456887730, 454377822, 451865381, 449350427,
  446832979, 444313057, 441790680, 439265866, 436738634, 434209004, 431676992, 429142618, 426605900, 424066856,
  421525503, 418981860, 416435944, 413887773, 411337363, 408784733, 406229899, 403672878, 401113687, 398552343,
  395988861, 393423260, 390855555, 388285761, 385713897, 383139976, 380564015, 377986030, 375406036, 372824049,
  370240084, 367654156, 365066280, 362476472, 359884746, 357291117, 354695600, 352098209, 349498958, 346897862,
  344294935, 341690191, 339083645, 336475310, 333866975, 331258640, 328650305, 326041970, 323433635, 320825300,
  318216965, 315608630, 313000295, 310391960, 307783625, 305175290, 302566955, 299958620, 297350285, 294741950,
  292133615, 289525280, 286916945, 284308610, 281700275, 279091940, 276483605, 273875270, 271266935, 268658600,
  266050265, 263441930, 260833595, 258225260, 255616925, 253008590, 250400255, 247791920, 245183584, 242575248,
  239966912, 237358576, 234750240, 232141904, 229533568, 226925232, 224316896, 221708560, 219100224, 216491888,
  213883552, 211275216, 208666880, 206058544, 203450208, 200841872, 198233536, 195625200, 193016864, 190408528,
  187800192, 185191856, 182583520, 179975184, 177366848, 174758512, 172150176, 169541840, 166933504, 164325168,
  161716832, 159108496, 156500160, 153891824, 151283488, 148675152, 146066816, 143458480, 140850144, 138241808,
  135633472, 133025136, 130416800, 127808464, 125200128, 122591792, 119983456, 117375120, 114766784, 112158448,
  109550112, 106941776, 104333440, 101725104, 99116768, 96508432, 93900096, 91291760, 88683424, 86075088,
  83466752, 80858416, 78250080, 75641744, 73033408, 70425072, 67816736, 65208400, 62600064, 59991728,
  57383392, 54775056, 52166720, 49558384, 46950048, 44341712, 41733376, 39125040, 36516704, 33908368,
  31300032, 28691696, 26083360, 23475024, 20866688, 18258352, 15650016, 13041680, 10433344, 7825008,
  5216672, 2608336, 0]

private def u130 : List Nat :=
[0, 357089927, 713460348, 1069111264, 1424042675, 1778254581, 2131746982, 2484519878, 2836573269, 3187907155,
  3538521536, 3888416412, 4237591783, 4586047649, 4933784010, 5280800866, 5627098217, 5972676063, 6317534404, 6661673241,
  7005092573, 7347792400, 7689772722, 8031033539, 8371574851, 8711396658, 9050498960, 9388881757, 9726545049, 10063488836,
  10399713119, 10735217897, 11070003170, 11404068939, 11737415202, 12070041960, 12401949213, 12733136961, 13063605204, 13393353942,
  13722383175, 14050692903, 14378283126, 14705153844, 15031305057, 15356736765, 15681448968, 16005441666, 16328714859, 16651268547,
  16973102730, 17294217408, 17614612581, 17934288249, 18253244412, 18571481069, 18888998221, 19205795868, 19521874010, 19837232647,
  20151871778, 20465791404, 20778991525, 21091472140, 21403233250, 21714274855, 22024596954, 22334199549, 22643082638, 22951246221,
  23258690299, 23565414871, 23871419938, 24176705500, 24481271556, 24785118107, 25088245152, 25390652692, 25692340726, 25993309255,
  26293558278, 26593087796, 26891897808, 27189988315, 27487359316, 27784010812, 28079942802, 28375155287, 28669648266, 28963421740,
  29256475708, 29548810171, 29840425128, 30131320580, 30421496527, 30710952968, 30999689904, 31287707335, 31575005260, 31861583680,
  32147442595, 32432582005, 32717001910, 33000702310, 33283683204, 33565944593, 33847486477, 34128308856, 34408411730, 34687795100,
  34966458965, 35244403325, 35521628180, 35798133530, 36073919376, 36348985717, 36623332554, 36896959886, 37169867714, 37442056037,
  37713524856, 37984274170, 38254303980, 38523614286, 38792205087, 39060076384, 39327228177, 39593660466, 39859373251, 40124366531,
  40388640307, 40652194579, 40915029347, 41177144611, 41438540371, 41699216627, 41959173379, 42218410627, 42476928371, 42734726611,
  42991805347, 43248164578, 43503804306, 43758724529, 44012925248, 44266406463, 44519168173, 44771210379, 45022533081, 45273136278,
  45523019971, 45772184159, 46020628843, 46268354022, 46515359696, 46761645866, 47007212531, 47252059691, 47496187346, 47739595496,
  47982284140, 48224253279, 48465502913, 48706033041, 48945843664, 49184934781, 49423306392, 49660958497, 49897891096, 50134104189,
  50369597776, 50604371857, 50838426432, 51071761500, 51304377062, 51536273117, 51767449665, 51997906706, 52227644240, 52456662267,
  52684960787, 52912539800, 53139399306, 53365539305, 53590959797, 53815660782, 54039642259, 54262904228, 54485446690, 54707269644,
  54928373091, 55148757030, 55368421462, 55587366386, 55805591803, 56023097712, 56239884114, 56455951008, 56671298395, 56885926275,
  57099834648, 57313023514, 57525492873, 57737242725, 57948273070, 58158583908, 58368175240, 58577047065, 58785199384, 58992632197,
  59199345504, 59405339306, 59610613602, 59815168393, 60019003679, 60222119460, 60424515737, 60626192510, 60827149779, 61027387544,
  61226905805, 61425704563, 61623783818, 61821143570, 62017783820, 62213704568, 62408905814, 62603387558, 62797149801, 62990192543,
  63182515784, 63374119524, 63565003764, 63755168503, 63944613742, 64133339482, 64321345721, 64508632461, 64695199701, 64881047442,
  65066175684, 65250584427, 65434273671, 65617243415, 65799493660, 65981024406, 66161835653, 66341927401, 66521299650, 66699952399,
  66877885649, 67055099399, 67231593650, 67407368401, 67582423651, 67756759401, 67930375650, 68103272398, 68275449645, 68446907390,
  68617645633, 68787664374, 68956963612, 69125543347, 69293403578, 69460544305, 69626965528, 69792667246, 69957649458, 70121912164,
  70285455363, 70448279055, 70610383240, 70771767917, 70932433085, 71092378744, 71251604893, 71410111531, 71567898658, 71724966274,
  71881314378, 72036942969, 72191852047, 72346041612, 72499511662, 72652262198, 72804293219, 72955604724, 73106196713, 73256069186,
  73405222142, 73553655581, 73701369502, 73848363906, 73994638792, 74140194159, 74285030008, 74429146338, 74572543150, 74715220444,
  74857178218, 74998416473, 75138935209, 75278734427, 75417814126, 75556174307, 75693814970, 75830736115, 75966937743, 76102419854,
  76237182449, 76371225528, 76504549091, 76637153140, 76769037675, 76900202696, 77030648205, 77160374202, 77289380689, 77417667666,
  77545235134, 77672083095, 77798211549, 77923620498, 78048309943, 78172279886, 78295530327, 78418061268, 78539872711, 78660964656,
  78781337106, 78900990061, 79019923524, 79138137495, 79255631977, 79372406971, 79488462478, 79603798500, 79718415039, 79832312096,
  79945489672, 80057947769, 80169686388, 80280705531, 80391005199, 80500585393, 80609446115, 80717587365, 80825009144, 80931711453,
  81037694293, 81142957664, 81247501567, 81351326001, 81454430967, 81556816465, 81658482494, 81759429054, 81859656145, 81959163765,
  82057951914, 82156020590, 82253369793, 82349999521, 82445909772, 82541100544, 82635571836, 82729323646, 82822355971, 82914668809,
  83006262158, 83097136015, 83187290377, 83276725242, 83365440607, 83453436469, 83540712825, 83627269672, 83713107006, 83798224825,
  83882623125, 83966301903, 84049261155, 84131500879, 84213021071, 84293821728, 84373902846, 84453264423, 84531906455, 84609828939,
  84687031872, 84763515251, 84839279073, 84914323335, 84988648035, 85062253170, 85135138738, 85207304736, 85278751163, 85349478016,
  85419485294, 85488772995, 85557341117, 85625189659, 85692318621, 85758728001, 85824417799, 85889388015, 85953638648, 86017169699,
  86079981168, 86142073056, 86203445363, 86264098091, 86324031241, 86383244815, 86441738815, 86499513243, 86556568102, 86612903395,
  86668519125, 86723415295, 86777591908, 86831048969, 86883786482, 86935804451, 86987102882, 87037681779, 87087541147, 87136680993,
  87185101321, 87232802138, 87279783451, 87326045265, 87371587588, 87416410426, 87460513786, 87503897676, 87546562103, 87588507075,
  87629732599, 87670238684, 87710025337, 87749092566, 87787440379, 87825068784, 87861977790, 87898167404, 87933637635, 87968388490,
  88002419978, 88035732106, 88068324881, 88100198311, 88131352403, 88161787165, 88191502602, 88220498721, 88248775528, 88276333028,
  88303171226, 88329290126, 88354689732, 88379370047, 88403331074, 88426572814, 88449095269, 88470898438, 88491982320, 88512346913,
  88531992214, 88550918218, 88569124920, 88586612312, 88603380386, 88619429132, 88634758537, 88649368588, 88663259270, 88676430566,
  88688882459, 88700614930, 88711627960, 88721921528, 88731495614, 88740350196, 88748485252, 88755900761, 88762596699, 88768573045,
  88773829775, 88778366868, 88782184301, 88785282052, 88787660100, 88789318424, 88790257003, 88790475817, 88789974846, 88788754073,
  88786813479, 88784153047, 88780772762, 88776672608, 88771852571, 88766312639, 88760052799, 88753073041, 88745373355, 88736953733,
  88727814168, 88717954654, 88707375187, 88696075764, 88684056383, 88671317044, 88657857747, 88643678496, 88628779294, 88613160147,
  88596821063, 88579762049, 88561983116, 88543484276, 88524265542, 88504326929, 88483668452, 88462290130, 88440191981, 88417374026,
  88393836287, 88369578787, 88344601550, 88318904603, 88292487972, 88265351686, 88237495775, 88208920268, 88179625198, 88149610597,
  88118876498, 88087422936, 88055249947, 88022357566, 87988745830, 87954414777, 87919364445, 87883594872, 87847106098, 87809898161,
  87771971102, 87733324960, 87693959775, 87653875588, 87613072437, 87571550363, 87529309405, 87486349602, 87442670992, 87398273613,
  87353157502, 87307322696, 87260769229, 87213497136, 87165506450, 87116797202, 87067369422, 87017223138, 86966358377, 86914775164,
  86862473521, 86809453468, 86755715023, 86701258200, 86646083012, 86590189469, 86533577576, 86476247336, 86418198747, 86359431805,
  86299946501, 86239742822, 86178820749, 86117180260, 86054821328, 85991743919, 85927947995, 85863433510, 85798200414, 85732248649,
  85665578150, 85598188845, 85530080653, 85461253487, 85391707249, 85321441834, 85250457125, 85178752996, 85106329310, 85033185918,
  84959322658, 84884739356, 84809435823, 84733411856, 84656667234, 84579201718, 84501015088, 84422107143, 84342477698, 84262126584,
  84181053649, 84099258756, 84016741789, 83933502643, 83849541227, 83764857464, 83679451294, 83593322667, 83506471548, 83418897915,
  83330601758, 83241583078, 83151841890, 83061378219, 82970192100, 82878283580, 82785652716, 82692299575, 82598224232, 82503426772,
  82407907289, 82311665886, 82214702672, 82117017764, 82018611287, 81919483373, 81819634160, 81719063793, 81617772423, 81515760205,
  81413027300, 81309573874, 81205400097, 81100506144, 80994892192, 80888558423, 80781505026, 80673732204, 80565240159, 80456029097,
  80346099223, 80235450743, 80124083863, 80011998789, 79899195727, 79785674886, 79671436474, 79556480697, 79440807758, 79324417858,
  79207311195, 79089487964, 78970948355, 78851692557, 78731720752, 78611033118, 78489629829, 78367511053, 78244676952, 78121127682,
  77996863393, 77871884231, 77746190336, 77619781838, 77492658860, 77364821515, 77236269907, 77107004132, 76977024274, 76846330408,
  76714922597, 76582800892, 76449965333, 76316415948, 76182152751, 76047175743, 75911484912, 75775080233, 75637961661, 75500129141,
  75361582597, 75222321938, 75082347056, 74941657822, 74800254092, 74658135699, 74515302457, 74371754159, 74227490576, 74082511457,
  73936816526, 73790405483, 73643278002, 73495433731, 73346872290, 73197593272, 73047596238, 72896880721, 72745446220, 72593292201,
  72440418095, 72286823296, 72132507160, 71977469001, 71821708093, 71665223664, 71508014898, 71350080929, 71191420840, 71032033660,
  70871918361, 70711073853, 70549498983, 70387192529, 70224153194, 70060379604, 69895870299, 69730623729, 69564638242, 69397912077,
  69230443353, 69062230053, 68893270007, 68723560871, 68553100090, 68381889788, 68209932132, 68037229170, 67863782789, 67689594921,
  67514667462, 67339002991, 67162602726, 66985468494, 66807602084, 66629005248, 66449679700, 66269627119, 66088849145, 65907347380,
  65725123344, 65542178564, 65358514531, 65174132697, 64989034477, 64803221248, 64616694301, 64429454937, 64241504418, 64052843968,
  63863474773, 63673397930, 63482614547, 63291125694, 63098932400, 62906035655, 62712436410, 62518135575, 62323134021, 62127432524,
  61931031874, 61733932820, 61536136069, 61337642287, 61138452098, 60938566759, 60737988042, 60536716313, 60334752007, 60132095401,
  59928746726, 59724706288, 59519974228, 59314550641, 59108436308, 58901631224, 58694135337, 58485948547, 58277070706, 58067501616,
  57857241029, 57646288779, 57434644515, 57222307833, 57009278277, 56795555476, 56581138863, 56366027816, 56150221801, 55933720078,
  55716522296, 55498627743, 55280035495, 55060744566, 54840753907, 54620062404, 54398669037, 54176572555, 53953771639, 53730264898,
  53506050868, 53281128185, 53055495231, 52829150312, 52602091651, 52374317653, 52145826512, 51916615931, 51686683944, 51456028396,
  51224646863, 50992537138, 50759696569, 50526122798, 50291812910, 50056764178, 49820973674, 49584438331, 49347154984, 49109120307,
  48870330802, 48630782852, 48390472688, 48149396380, 47907549847, 47664928789, 47421528910, 47177345520, 46932373721, 46686608394,
  46440044185, 46192675488, 45944496432, 45695500858, 45445682305, 45195033981, 44943548828, 44691219289, 44438037391, 44183994705,
  43929082304, 43673290706, 43416609823, 43159028886, 42900536398, 42641119941, 42380766109, 42119460351, 41857186770, 41593927881,
  41329664241, 41064374007, 40798032269, 40530609329, 40262710741, 39994344427, 39725497008, 39456149499, 39186309843, 38915975158,
  38645236140, 38373918488, 38102102488, 37829785129, 37556963357, 37283634078, 37009794153, 36735440401, 36460569595, 36185172561,
  35909251885, 35632804200, 35355826088, 35078314083, 34800264664, 34521668070, 34242526873, 33962837391, 33682595899, 33401798589,
  33120435139, 32838508108, 32556013532, 32272947355, 31989305469, 31705083699, 31420277802, 31134883460, 30848889361, 30562297977,
  30275104771, 29987305123, 29698894333, 29409867620, 29120307890, 28830283521, 28539613174, 28248306462, 27956343106, 27663717606,
  27370439749, 27076488447, 26781857906, 26486637244, 26190725267, 25894115795, 25596802552, 25298779101, 25000038886, 24700575229,
  24400398428, 24099484321, 23797825786, 23495415507, 23192264038, 22888345700, 22583652703, 22278195754, 21971947916, 21664958382,
  21357180293, 21048585394, 20739164679, 20428908870, 20117808471, 19805874592, 19493076321, 19179403378, 18864845221, 18549390971,
  18233051939, 17915794110, 17597605629, 17278474307, 16958421886, 16637419215, 16315400913, 15992407527, 15668412585, 15343378971,
  15017332546, 14690213149, 14362056204, 14032787315, 13702427684, 13370948519, 13038328997, 12704553209, 12369596881, 12033434536,
  11696047276, 11357411467, 11017502610, 10676296979, 10333762265, 9989894430, 9644638144, 9297961579, 8949831175, 8600211199,
  8249063456, 7896348167, 7542021776, 7186038858, 6828350074, 6468913978, 6107658706, 5744522459, 5379438210, 5012332436,
  4643124448, 4271725820, 3898037992, 3521955402, 3143346956, 2762071690, 2377967500, 1990844802, 1600481074, 1206604656,
  808883769, 406897948, 0]

private def c169_out : List Nat :=
[0, 346978093, 693296514, 1038954909, 1383952927, 1728290217, 2071966432, 2414981226, 2757334255, 3099025178,
  3440053654, 3780419347, 4120121920, 4459161040, 4797536376, 5135247597, 5472294376, 5808676387, 6144393306, 6479444811,
  6813830582, 7147550301, 7480603652, 7812990320, 8144709992, 8475762358, 8806147109, 9135863938, 9464912539, 9793292610,
  10121003848, 10448045954, 10774418629, 11100121578, 11425154506, 11749517119, 12073209127, 12396230241, 12718580173, 13040258637,
  13361265348, 13681600024, 14001262385, 14320252151, 14638569044, 14956212788, 15273183110, 15589479736, 15905102396, 16220050819,
  16534324739, 16847923888, 17160848003, 17473096820, 17784670077, 18095567515, 18405788875, 18715333900, 19024202334, 19332393924,
  19639908417, 19946745562, 20252905110, 20558386813, 20863190425, 21167315700, 21470762395, 21773530268, 22075619078, 22377028586,
  22677758554, 22977808745, 23277178925, 23575868860, 23873878317, 24171207066, 24467854877, 24763821522, 25059106774, 25353710408,
  25647632199, 25940871925, 26233429364, 26525304296, 26816496502, 27107005764, 27396831867, 27685974595, 27974433734, 28262209072,
  28549300398, 28835707501, 29121430173, 29406468206, 29690821395, 29974489534, 30257472419, 30539769847, 30821381617, 31102307529,
  31382547383, 31662100982, 31940968129, 32219148628, 32496642285, 32773448907, 33049568301, 33325000277, 33599744644, 33873801214,
  34147169799, 34419850213, 34691842270, 34963145786, 35233760577, 35503686462, 35772923259, 36041470788, 36309328870, 36576497327,
  36842975983, 37108764661, 37373863187, 37638271387, 37901989089, 38165016120, 38427352310, 38688997489, 38949951489, 39210214142,
  39469785281, 39728664740, 39986852355, 40244347962, 40501151398, 40757262501, 41012681111, 41267407068, 41521440212, 41774780386,
  42027427432, 42279381195, 42530641519, 42781208250, 43031081234, 43280260319, 43528745353, 43776536186, 44023632668, 44270034650,
  44515741984, 44760754523, 45005072121, 45248694632, 45491621912, 45733853818, 45975390206, 46216230935, 46456375863, 46695824850,
  46934577757, 47172634445, 47409994777, 47646658616, 47882625825, 48117896270, 48352469815, 48586346327, 48819525674, 49052007723,
  49283792343, 49514879403, 49745268774, 49974960327, 50203953934, 50432249467, 50659846799, 50886745805, 51112946360, 51338448339,
  51563251619, 51787356076, 52010761589, 52233468036, 52455475296, 52676783250, 52897391778, 53117300761, 53336510082, 53555019623,
  53772829268, 53989938901, 54206348407, 54422057671, 54637066580, 54851375020, 55064982879, 55277890045, 55490096407, 55701601855,
  55912406279, 56122509569, 56331911617, 56540612314, 56748611554, 56955909229, 57162505234, 57368399463, 57573591811, 57778082174,
  57981870448, 58184956530, 58387340317, 58589021708, 58790000601, 58990276895, 59189850490, 59388721287, 59586889186, 59784354090,
  59981115900, 60177174518, 60372529848, 60567181794, 60761130260, 60954375151, 61146916372, 61338753829, 61529887429, 61720317078,
  61910042685, 62099064157, 62287381403, 62474994332, 62661902854, 62848106879, 63033606318, 63218401082, 63402491083, 63585876233,
  63768556445, 63950531633, 64131801710, 64312366590, 64492226189, 64671380422, 64849829205, 65027572454, 65204610086, 65380942019,
  65556568170, 65731488458, 65905702802, 66079211121, 66252013335, 66424109365, 66595499132, 66766182557, 66936159562, 67105430069,
  67273994001, 67441851282, 67609001835, 67775445585, 67941182457, 68106212376, 68270535268, 68434151059, 68597059675, 68759261045,
  68920755095, 69081541754, 69241620951, 69400992615, 69559656675, 69717613062, 69874861706, 70031402538, 70187235489, 70342360491,
  70496777477, 70650486379, 70803487131, 70955779666, 71107363918, 71258239822, 71408407313, 71557866327, 71706616799, 71854658665,
  72001991862, 72148616327, 72294531998, 72439738812, 72584236708, 72728025624, 72871105499, 73013476273, 73155137885, 73296090276,
  73436333385, 73575867154, 73714691524, 73852806436, 73990211832, 74126907654, 74262893844, 74398170345, 74532737100, 74666594052,
  74799741145, 74932178322, 75063905527, 75194922704, 75325229797, 75454826751, 75583713510, 75711890020, 75839356225, 75966112071,
  76092157503, 76217492467, 76342116909, 76466030775, 76589234012, 76711726565, 76833508382, 76954579409, 77074939593, 77194588881,
  77313527221, 77431754560, 77549270846, 77666076027, 77782170052, 77897552869, 78012224426, 78126184673, 78239433558, 78351971031,
  78463797042, 78574911540, 78685314475, 78795005798, 78903985460, 79012253411, 79119809603, 79226653987, 79332786515, 79438207139,
  79542915811, 79646912484, 79750197111, 79852769646, 79954630042, 80055778253, 80156214234, 80255937939, 80354949323, 80453248342,
  80550834952, 80647709109, 80743870770, 80839319891, 80934056430, 81028080345, 81121391594, 81213990136, 81305875929, 81397048934,
  81487509110, 81577256417, 81666290817, 81754612270, 81842220738, 81929116183, 82015298568, 82100767856, 82185524010, 82269566994,
  82352896772, 82435513310, 82517416572, 82598606524, 82679083132, 82758846362, 82837896182, 82916232559, 82993855460, 83070764854,
  83146960710, 83222442996, 83297211682, 83371266738, 83444608134, 83517235841, 83589149830, 83660350072, 83730836538, 83800609201,
  83869668033, 83938013007, 84005644096, 84072561272, 84138764510, 84204253783, 84269029065, 84333090330, 84396437553, 84459070708,
  84520989770, 84582194714, 84642685514, 84702462146, 84761524584, 84819872804, 84877506780, 84934426488, 84990631902, 85046122997,
  85100899748, 85154962129, 85208310114, 85260943677, 85312862792, 85364067432, 85414557570, 85464333178, 85513394228, 85561740691,
  85609372538, 85656289738, 85702492261, 85747980075, 85792753147, 85836811444, 85880154931, 85922783571, 85964697328, 86005896164,
  86046380040, 86086148916, 86125202751, 86163541505, 86201165137, 86238073604, 86274266865, 86309744877, 86344507598, 86378554986,
  86411886998, 86444503592, 86476404726, 86507590358, 86538060447, 86567814951, 86596853830, 86625177044, 86652784554, 86679676320,
  86705852304, 86731312469, 86756056778, 86780085196, 86803397687, 86825994217, 86847874753, 86869039262, 86889487714, 86909220078,
  86928236325, 86946536428, 86964120359, 86980988093, 86997139605, 87012574871, 87027293870, 87041296580, 87054582982, 87067153057,
  87079006788, 87090144159, 87100565156, 87110269766, 87119257976, 87127529776, 87135085157, 87141924111, 87148046631, 87153452711,
  87158142347, 87162115536, 87165372276, 87167912567, 87169736409, 87170843803, 87171234752, 87170909260, 87169867331, 87168108971,
  87165634187, 87162442986, 87158535376, 87153911366, 87148570966, 87142514187, 87135741040, 87128251537, 87120045690, 87111123512,
  87101485016, 87091130216, 87080059126, 87068271760, 87055768133, 87042548259, 87028612152, 87013959827, 86998591298, 86982506578,
  86965705682, 86948188622, 86929955412, 86911006063, 86891340586, 86870958992, 86849861291, 86828047491, 86805517600, 86782271624,
  86758309567, 86733631433, 86708237223, 86682126937, 86655300573, 86627758127, 86599499592, 86570524960, 86540834219, 86510427355,
  86479304351, 86447465187, 86414909840, 86381638283, 86347650486, 86312946415, 86277526031, 86241389292, 86204536150, 86166966554,
  86128680446, 86089677764, 86049958439, 86009522397, 85968369557, 85926499832, 85883913127, 85840609340, 85796588360, 85751850069,
  85706394339, 85660221032, 85613330001, 85565721087, 85517394119, 85468348913, 85418585272, 85368103011, 85316901961, 85264981965,
  85212342878, 85158984567, 85104906912, 85050109809, 84994593160, 84938356881, 84881400897, 84823725144, 84765329570, 84706214132,
  84646378797, 84585823543, 84524548355, 84462553229, 84399838168, 84336403186, 84272248303, 84207373548, 84141778958, 84075464576,
  84008430454, 83940676649, 83872203226, 83803010257, 83733097818, 83662465992, 83591114867, 83519044537, 83446255101, 83372746663,
  83298519331, 83223573216, 83147908436, 83071525110, 82994423361, 82916603316, 82838065104, 82758808862, 82678834736, 82598142872,
  82516733420, 82434606529, 82351762349, 82268201032, 82183922728, 82098927588, 82013215767, 81926787417, 81839642691, 81751781740,
  81663204713, 81573911757, 81483903016, 81393178633, 81301738747, 81209583496, 81116713012, 81023127426, 80928826863, 80833811445,
  80738081290, 80641636510, 80544477216, 80446603512, 80348015497, 80248713263, 80148696897, 80047966477, 79946522075, 79844363755,
  79741491574, 79637905579, 79533605808, 79428592292, 79322865052, 79216424098, 79109269429, 79001401037, 78892818900, 78783522986,
  78673513249, 78562789631, 78451352061, 78339200455, 78226334713, 78112754722, 77998460353, 77883451461, 77767727885, 77651289447,
  77534135950, 77416267180, 77297682902, 77178382863, 77058366788, 76937634380, 76816185320, 76694019266, 76571135852, 76447534687,
  76323215353, 76198177403, 76072420363, 75945943727, 75818746959, 75690829488, 75562190709, 75432829980, 75302746621, 75171939912,
  75040409089, 74908153344, 74775171820, 74641463609, 74507027749, 74371863220, 74235968940, 74099343759, 73961986456, 73823895730,
  73685070194, 73545508366, 73405208658, 73264169361, 73122388629, 72979864452, 72836598415, 72692592140, 72547847160, 72402364887,
  72256146771, 72109194238, 71961509240, 71813092688, 71663945962, 71514070415, 71363467376, 71212138146, 71060084001, 70907306189,
  70753805934, 70599584396, 70444642745, 70288982123, 70132603646, 69975508403, 69817697455, 69659171799, 69499932441, 69339980361,
  69179316509, 69017941808, 68855857114, 68693063294, 68529561186, 68365351598, 68200435310, 68034813072, 67868485606, 67701453602,
  67533717680, 67365278471, 67196136576, 67026292564, 66855746974, 66684500312, 66512553573, 66339908149, 66166564353, 65992522552,
  65817782990, 65642345878, 65466211483, 65289379947, 65111851375, 64933626401, 64754705054, 64575087327, 64394773177, 64213762522,
  64032055243, 63849651181, 63666550238, 63482752176, 63298256715, 63113063533, 62927172373, 62740582827, 62553294444, 62365306839,
  62176619469, 61987232087, 61797144168, 61606355024, 61414863918, 61222670062, 61029772617, 60836170815, 60641863708, 60446850295,
  60251129516, 60054700255, 59857561469, 59659711919, 59461150305, 59261875260, 59061885556, 58861179799, 58659756217, 58457613287,
  58254749339, 58051162493, 57846851034, 57641812901, 57436046255, 57229548826, 57022318485, 56814352944, 56605649805, 56396206591,
  56186020696, 55975089378, 55763409800, 55550979002, 55337793896, 55123851272, 54909147748, 54693679938, 54477444149, 54260436521,
  54042653019, 53824089419, 53604741298, 53384604022, 53163672727, 52941942310, 52719407406, 52496062436, 52271901428, 52046918082,
  51821105736, 51594457335, 51366965386, 51138621918, 50909418424, 50679345823, 50448394312, 50216553311, 49983811344, 49750155882,
  49515573152, 49280047856, 49043562823, 48806098495, 48567631601, 48328775166, 48089589029, 47850100436, 47610214966, 47369930816,
  47129241897, 46888150634, 46646655168, 46404753619, 46162444086, 45919720262, 45676584598, 45433035133, 45189069886, 44944686855,
  44699879494, 44454641174, 44208978937, 43962899910, 43716383482, 43469422794, 43222034393, 42974211388, 42725956318, 42477290873,
  42228179276, 41978614384, 41728598689, 41478139618, 41227224966, 40975852303, 40724019161, 40471723062, 40218961486, 39965736988,
  39712047018, 39457883823, 39203244747, 38948132378, 38692544028, 38436487616, 38179949761, 37922911475, 37665380698, 37407354545,
  37148923710, 36889913889, 36630405365, 36370395123, 36109880108, 35848857221, 35587323321, 35325275223, 35062709698, 34799617568,
  34536001416, 34271857871, 34007183512, 33741974869, 33476228418, 33209934394, 32943095365, 32675707646, 32407767508, 32139271138,
  31870208211, 31600581282, 31330386382, 31059619452, 30788276379, 30516352983, 30243845016, 29970748158, 29697051090, 29422756280,
  29147859185, 28872355181, 28596239563, 28319507544, 28042242026, 27764511380, 27486134263, 27207120281, 26927449149, 26647115362,
  26366128700, 26084468069, 25802127669, 25519196610, 25235573692, 24951252728, 24666227435, 24380491368, 24094037964, 23806860538,
  23518969379, 23230340317, 22940966222, 22650839769, 22359971503, 22068335736, 21775924668, 21482748998, 21188781778, 20894072190,
  20598573365, 20302257036, 20005114187, 19707135528, 19408311550, 19108653351, 18808130007, 18506731223, 18204446444, 17901264776,
  17597197515, 17292210631, 16986292252, 16679430172, 16371646116, 16062910916, 15753159169, 15442431405, 15130701129, 14817931205,
  14504147470, 14189289740, 13873393414, 13556384070, 13238282882, 12919061029, 12598697658, 12277176827, 11954474228, 11630564347,
  11305428250, 10979042261, 10651381837, 10322423207, 9992134012, 9660510161, 9327496268, 8993060442, 8657169059, 8319786313,
  7980873932, 7640392051, 7298297022, 6954543316, 6609081483, 6261869950, 5912836713, 5561919816, 5209052051, 4854159692,
  4497161813, 4137969713, 3776484506, 3412600240, 3046185343, 2677098254, 2305176102, 1930228278, 1552030830, 1170309948,
  784730272, 394864174, 0]

private def c170_m0 : List Nat :=
[0, 304043198, 607481009, 910313366, 1212540201, 1514161448, 1815177039, 2115586907, 2415390985, 2714589206,
  3013181504, 3311167813, 3608548067, 3905322199, 4201490144, 4497051836, 4792007210, 5086356200, 5380098741, 5673234768,
  5965764216, 6257687020, 6549003116, 6839712440, 7129814927, 7419310513, 7708199135, 7996480728, 8284155229, 8571222575,
  8857682703, 9143535549, 9428781051, 9713419146, 9997449771, 10280872864, 10563688363, 10845896206, 11127496331, 11408488677,
  11688873181, 11968649783, 12247818422, 12526379036, 12804331565, 13081675948, 13358412125, 13634540036, 13910059620, 14184970818,
  14459273570, 14732967816, 15006053497, 15278530555, 15550398930, 15821658563, 16092309396, 16362351371, 16631784429, 16900608513,
  17168823564, 17436429525, 17703426339, 17969813949, 18235592297, 18500761327, 18765320982, 19029271206, 19292611943, 19555343137,
  19817464732, 20078976672, 20339878902, 20600171367, 20859854012, 21118926783, 21377389625, 21635242483, 21892485304, 22149118033,
  22405140617, 22660553003, 22915355138, 23169546968, 23423128441, 23676099504, 23928460105, 24180210192, 24431349713, 24681878616,
  24931796850, 25181104364, 25429801107, 25677887028, 25925362076, 26172226202, 26418479355, 26664121485, 26909152543, 27153572480,
  27397381247, 27640578794, 27883165073, 28125140036, 28366503635, 28607255821, 28847396547, 29086925765, 29325843429, 29564149491,
  29801843904, 30038926623, 30275397600, 30511256790, 30746504147, 30981139625, 31215163179, 31448574764, 31681374335, 31913561848,
  32145137258, 32376100521, 32606451593, 32836190430, 33065316989, 33293831226, 33521733099, 33749022564, 33975699579, 34201764102,
  34427216091, 34652055504, 34876282299, 35099896434, 35322897868, 35545286561, 35767062471, 35988225558, 36208775781, 36428713100,
  36648037475, 36866748866, 37084847233, 37302332537, 37519204739, 37735463799, 37951109679, 38166142339, 38380561741, 38594367847,
  38807560618, 39020140016, 39232106003, 39443458541, 39654197592, 39864323118, 40073835083, 40282733448, 40491018177, 40698689232,
  40905746577, 41112190175, 41318019989, 41523235982, 41727838119, 41931826363, 42135200677, 42337961026, 42540107374, 42741639685,
  42942557924, 43142862055, 43342552043, 43541627853, 43740089450, 43937936799, 44135169865, 44331788614, 44527793011, 44723183022,
  44917958613, 45112119751, 45305666401, 45498598530, 45690916105, 45882619093, 46073707460, 46264181174, 46454040202, 46643284512,
  46831914072, 47019928849, 47207328812, 47394113930, 47580284171, 47765839504, 47950779898, 48135105322, 48318815746, 48501911140,
  48684391473, 48866256716, 49047506840, 49228141815, 49408161613, 49587566205, 49766355562, 49944529656, 50122088459, 50299031944,
  50475360084, 50651072851, 50826170219, 51000652161, 51174518651, 51347769663, 51520405172, 51692425152, 51863829579, 52034618428,
  52204791674, 52374349294, 52543291264, 52711617561, 52879328162, 53046423044, 53212902184, 53378765561, 53544013153, 53708644939,
  53872660898, 54036061009, 54198845252, 54361013607, 54522566055, 54683502576, 54843823152, 55003527764, 55162616394, 55321089024,
  55478945636, 55636186214, 55792810741, 55948819201, 56104211577, 56258987854, 56413148017, 56566692051, 56719619942, 56871931675,
  57023627236, 57174706612, 57325169790, 57475016757, 57624247501, 57772862010, 57920860272, 58068242276, 58215008011, 58361157466,
  58506690630, 58651607494, 58795908048, 58939592283, 59082660190, 59225111759, 59366946983, 59508165853, 59648768362, 59788754502,
  59928124265, 60066877645, 60205014635, 60342535228, 60479439419, 60615727201, 60751398568, 60886453515, 61020892037, 61154714129,
  61287919785, 61420509001, 61552481772, 61683838094, 61814577963, 61944701374, 62074208324, 62203098809, 62331372824, 62459030366,
  62586071432, 62712496018, 62838304120, 62963495734, 63088070857, 63212029486, 63335371616, 63458097244, 63580206366, 63701698978,
  63822575076, 63942834656, 64062477714, 64181504244, 64299914242, 64417707703, 64534884621, 64651444991, 64767388807, 64882716062,
  64997426749, 65111520860, 65224998388, 65337859325, 65450103661, 65561731387, 65672742492, 65783136966, 65892914797, 66002075972,
  66110620480, 66218548307, 66325859440, 66432553866, 66538631571, 66644092541, 66748936762, 66853164220, 66956774901, 67059768791,
  67162145875, 67263906140, 67365049572, 67465576157, 67565485881, 67664778732, 67763454696, 67861513761, 67958955914, 68055781144,
  68151989439, 68247580787, 68342555179, 68436912604, 68530653052, 68623776515, 68716282984, 68808172451, 68899444909, 68990100352,
  69080138773, 69169560167, 69258364530, 69346551858, 69434122148, 69521075398, 69607411607, 69693130773, 69778232897, 69862717979,
  69946586022, 70029837028, 70112471000, 70194487943, 70275887862, 70356670763, 70436836653, 70516385540, 70595317433, 70673632341,
  70751330275, 70828411247, 70904875268, 70980722353, 71055952515, 71130565770, 71204562133, 71277941622, 71350704254, 71422850048,
  71494379024, 71565291203, 71635586606, 71705265255, 71774327174, 71842772386, 71910600917, 71977812792, 72044408039, 72110386684,
  72175748756, 72240494284, 72304623298, 72368135829, 72431031908, 72493311567, 72554974839, 72616021758, 72676452358, 72736266675,
  72795464744, 72854046601, 72912012284, 72969361831, 73026095279, 73082212668, 73137714038, 73192599428, 73246868879, 73300522432,
  73353560129, 73405982011, 73457788121, 73508978501, 73559553194, 73609512244, 73658855694, 73707583587, 73755695967, 73803192879,
  73850074366, 73896340472, 73941991241, 73987026718, 74031446946, 74075251970, 74118441833, 74161016578, 74202976249, 74244320888,
  74285050538, 74325165242, 74364665041, 74403549976, 74441820087, 74479475415, 74516515999, 74552941877, 74588753087, 74623949666,
  74658531650, 74692499073, 74725851970, 74758590373, 74790714313, 74822223820, 74853118923, 74883399650, 74913066026, 74942118075,
  74970555820, 74998379281, 75025588477, 75052183425, 75078164140, 75103530634, 75128282917, 75152420998, 75175944882, 75198854571,
  75221150066, 75242831364, 75263898460, 75284351344, 75304190005, 75323414427, 75342024591, 75360020474, 75377402050, 75394169289,
  75410322155, 75425860610, 75440784609, 75455094104, 75468789041, 75481869361, 75494335000, 75506185887, 75517421945, 75528043091,
  75538049236, 75547440281, 75556216122, 75564376645, 75571921729, 75578851241, 75585165059, 75590863070, 75595945173, 75600411277,
  75604261301, 75607495173, 75610112828, 75612114210, 75613499270, 75614267968, 75614420271, 75613956154, 75612875598, 75611178593,
  75608865135, 75605935227, 75602388879, 75598226106, 75593446932, 75588051385, 75582039501, 75575411320, 75568166889, 75560306260,
  75551829491, 75542736647, 75533027797, 75522703016, 75511762383, 75500205983, 75488033904, 75475246240, 75461843089, 75447824552,
  75433190735, 75417941747, 75402077702, 75385598718, 75368504915, 75350796417, 75332473352, 75313535851, 75293984048, 75273818080,
  75253038085, 75231644205, 75209636588, 75187015379, 75163780728, 75139932786, 75115471706, 75090397642, 75064710752, 75038411193,
  75011499125, 74983974708, 74955838105, 74927089478, 74897728991, 74867756808, 74837173095, 74805978017, 74774171740, 74741754430,
  74708726253, 74675087375, 74640837962, 74605978179, 74570508191, 74534428162, 74497738255, 74460438633, 74422529458, 74384010889,
  74344883086, 74305146206, 74264800405, 74223845836, 74182282652, 74140111002, 74097331038, 74053942913, 74009946778, 73965342782,
  73920131069, 73874311780, 73827885052, 73780851020, 73733209814, 73684961563, 73636106391, 73586644417, 73536575757, 73485900521,
  73434618814, 73382730736, 73330236381, 73277135839, 73223429193, 73169116520, 73114197891, 73058673372, 73002543022, 72945806893,
  72888465030, 72830517473, 72771964256, 72712805404, 72653040935, 72592670858, 72531695174, 72470113877, 72407926950, 72345134369,
  72281736099, 72217732096, 72153122307, 72087906669, 72022085108, 71955657538, 71888623866, 71820983985, 71752737777, 71683885113,
  71614425850, 71544359833, 71473686894, 71402406851, 71330519510, 71258024661, 71184922079, 71111211525, 71036892745, 70961965467,
  70886429404, 70810284251, 70733529685, 70656165365, 70578190931, 70499606003, 70420410181, 70340603045, 70260184152, 70179153037,
  70097509211, 70015252160, 69932381344, 69848896197, 69764796126, 69680080507, 69594748686, 69508799978, 69422233664, 69335048990,
  69247245164, 69158821356, 69069776692, 68980110256, 68889821084, 68798908162, 68707370422, 68615206738, 68522415920, 68428996709,
  68334947771, 68240267686, 68144954941, 68049007912, 67952424845, 67855207200, 67757356419, 67658874286, 67559762736, 67460023137,
  67359656839, 67258665146, 67157049371, 67054810807, 66951950729, 66848470393, 66744371010, 66639653800, 66534319962, 66428370678,
  66321807111, 66214630378, 66106841551, 65998441737, 65889432078, 65779813588, 65669587236, 65558754081, 65447315136, 65335271423,
  65222624086, 65109374051, 64995522197, 64881069412, 64766016623, 64650364679, 64534114411, 64417266629, 64299822125, 64181781671,
  64063146050, 63943916025, 63824092308, 63703675592, 63582666582, 63461065961, 63338874457, 63216092713, 63092721257, 62968760662,
  62844211479, 62719074789, 62593350643, 62467039563, 62340142050, 62212658585, 62084589627, 61955935614, 61826696963, 61696874069,
  61566467271, 61435476921, 61303903350, 61171746866, 61039007755, 60905686281, 60771782648, 60637297075, 60502229758, 60366580869,
  60230350557, 60093538909, 59956146028, 59818171991, 59679616852, 59540480641, 59400763362, 59260464994, 59119585491, 58978124741,
  58836082647, 58693459086, 58550253908, 58406466937, 58262097969, 58117147289, 57971615584, 57825502468, 57678807615, 57531530581,
  57383670893, 57235228138, 57086201782, 56936591258, 56786396529, 56635616961, 56484251888, 56332300611, 56179762398, 56026636481,
  55872922059, 55718618395, 55563724614, 55408239805, 55252163020, 55095493376, 54938229847, 54780371365, 54621916933, 54462865399,
  54303215910, 54142967340, 53982118404, 53820667772, 53658614067, 53495955864, 53332691811, 53168820383, 53004340004, 52839249043,
  52673545817, 52507228718, 52340295947, 52172745646, 52004575897, 51835784920, 51666370775, 51496331148, 51325663976, 51154367054,
  50982437971, 50809874481, 50636673999, 50462834163, 50288352186, 50113225423, 49937451075, 49761026236, 49583947924, 49406213031,
  49227818318, 49048760454, 48869035986, 48688641340, 48507572821, 48325826566, 48143398711, 47960285089, 47776481369, 47591983048,
  47406785440, 47220883660, 47034272618, 46846946998, 46658901245, 46470129548, 46280625885, 46090383846, 45899396693, 45707657334,
  45515158284, 45321891627, 45127848971, 44933021392, 44737399394, 44540972765, 44343730519, 44145660777, 43946750609, 43746985843,
  43546350779, 43344827839, 43142397031, 42939034294, 42735283756, 42531143677, 42326673896, 42121901659, 41916732545, 41711164751,
  41505192188, 41298817281, 41092038171, 40884852978, 40677259801, 40469252333, 40260833025, 40051999917, 39842751026, 39633084351,
  39422993346, 39212471382, 39001525502, 38790162831, 38578362759, 38366118427, 38153446383, 37940339734, 37726801020, 37512851931,
  37298456691, 37083608156, 36868308817, 36652566103, 36436367808, 36219711502, 36002594716, 35785014973, 35566969754, 35348461612,
  35129487999, 34910041161, 34690118442, 34469722430, 34248850436, 34027510380, 33805688881, 33583366951, 33360552530, 33137242734,
  32913528255, 32689234790, 32464442622, 32239148737, 32013350078, 31787043548, 31560226005, 31332894264, 31105045095, 30876669321,
  30647769525, 30418342336, 30188384333, 29957892046, 29726861951, 29495284283, 29263161610, 29030490247, 28797266465, 28563486452,
  28329139881, 28094229308, 27858750764, 27622700190, 27386073473, 27148866433, 26911074823, 26672694321, 26433713609, 26194135155,
  25953954416, 25713166768, 25471767506, 25229751844, 24987202682, 24744188392, 24500527631, 24256230005, 24011275230, 23765657799,
  23519387493, 23272443218, 23024819174, 22776604471, 22527697909, 22278093302, 22027784365, 21776764655, 21525027607, 21272566537,
  21019391734, 20765479028, 20510821289, 20255411192, 19999259283, 19742339872, 19484645160, 19226185846, 18966934982, 18706941750,
  18446159281, 18184559308, 17922132815, 17658870512, 17394762890, 17129821047, 16864014059, 16597331631, 16329763208, 16061297896,
  15791946991, 15521676463, 15250474440, 14978328717, 14705261018, 14431242174, 14156206784, 13880195376, 13603181456, 13325127889,
  13046060510, 12765919136, 12484739166, 12202446178, 11919061346, 11634555849, 11348908834, 11062104359, 10774118116, 10484924592,
  10194504851, 9902835218, 9609891150, 9315648876, 9020076037, 8723168543, 8424871006, 8125151536, 7823976509, 7521310119,
  7217114094, 6911348569, 6603969896, 6294932547, 5984187070, 5671691893, 5357375013, 5041174472, 4723023063, 4402847060,
  4080565537, 3756089793, 3429320942, 3100153032, 2768454491, 2434083758, 2096877962, 1756646495, 1413165403, 1066160878,
  715297559, 360147818, 0]

private def c170_out : List Nat :=
[0, 299211605, 597823415, 895835406, 1193247553, 1490059833, 1786272221, 2081884693, 2376897225, 2671309794,
  2965122375, 3258334944, 3550947477, 3842959951, 4134372342, 4425184626, 4715396780, 5005008780, 5294020602, 5582432224,
  5870243621, 6157454770, 6444065648, 6730076232, 7015486498, 7300296424, 7584505986, 7868115161, 8151123926, 8433532258,
  8715340134, 8996547532, 9277154428, 9557160800, 9836566626, 10115371882, 10393576546, 10671180596, 10948184009, 11224586763,
  11500388835, 11775590203, 12050190845, 12324190739, 12597589862, 12870388193, 13142585710, 13414182391, 13685178213, 13955573156,
  14225367197, 14494560315, 14763152488, 15031143695, 15298533914, 15565323124, 15831511303, 16097098431, 16362084486, 16626469447,
  16890253293, 17153436003, 17416017556, 17677997932, 17939377110, 18200155069, 18460331788, 18719907247, 18978881426, 19237254304,
  19495025861, 19752196077, 20008764932, 20264732406, 20520098478, 20774863129, 21029026340, 21282588090, 21535548360, 21787907131,
  22039664383, 22290820097, 22541374254, 22791326834, 23040677819, 23289427190, 23537574927, 23785121013, 24032065428, 24278408154,
  24524149172, 24769288464, 25013826012, 25257761798, 25501095804, 25743828011, 25985958402, 26227486959, 26468413665, 26708738501,
  26948461451, 27187582497, 27426101622, 27664018809, 27901334040, 28138047299, 28374158569, 28609667833, 28844575075, 29078880278,
  29312583425, 29545684501, 29778183489, 30010080373, 30241375137, 30472067765, 30702158241, 30931646550, 31160532676, 31388816603,
  31616498316, 31843577800, 32070055040, 32295930020, 32521202726, 32745873142, 32969941254, 33193407047, 33416270506, 33638531617,
  33860190365, 34081246735, 34301700714, 34521552287, 34740801440, 34959448159, 35177492430, 35394934238, 35611773570, 35828010413,
  36043644752, 36258676573, 36473105863, 36686932609, 36900156796, 37112778411, 37324797441, 37536213872, 37747027690, 37957238883,
  38166847436, 38375853337, 38584256571, 38792057126, 38999254988, 39205850144, 39411842580, 39617232283, 39822019239, 40026203435,
  40229784858, 40432763494, 40635139329, 40836912351, 41038082546, 41238649900, 41438614400, 41637976033, 41836734785, 42034890642,
  42232443592, 42429393621, 42625740715, 42821484861, 43016626045, 43211164254, 43405099475, 43598431695, 43791160900, 43983287076,
  44174810211, 44365730291, 44556047303, 44745761233, 44934872069, 45123379797, 45311284404, 45498585878, 45685284205, 45871379372,
  46056871367, 46241760176, 46426045787, 46609728187, 46792807364, 46975283305, 47157155998, 47338425430, 47519091589, 47699154463,
  47878614040, 48057470308, 48235723256, 48413372871, 48590419142, 48766862057, 48942701605, 49117937775, 49292570555, 49466599935,
  49640025904, 49812848451, 49985067565, 50156683237, 50327695455, 50498104210, 50667909492, 50837111291, 51005709598, 51173704403,
  51341095697, 51507883471, 51674067716, 51839648423, 52004625584, 52168999190, 52332769233, 52495935706, 52658498600, 52820457908,
  52981813623, 53142565737, 53302714244, 53462259137, 53621200409, 53779538054, 53937272066, 54094402439, 54250929168, 54406852247,
  54562171670, 54716887433, 54870999531, 55024507960, 55177412715, 55329713791, 55481411185, 55632504894, 55782994914, 55932881241,
  56082163873, 56230842806, 56378918038, 56526389567, 56673257391, 56819521507, 56965181914, 57110238610, 57254691594, 57398540864,
  57541786420, 57684428261, 57826466386, 57967900795, 58108731487, 58248958462, 58388581721, 58527601263, 58666017089, 58803829200,
  58941037596, 59077642278, 59213643247, 59349040504, 59483834050, 59618023887, 59751610016, 59884592438, 60016971155, 60148746168,
  60279917479, 60410485090, 60540449002, 60669809217, 60798565737, 60926718563, 61054267698, 61181213143, 61307554899, 61433292969,
  61558427353, 61682958054, 61806885072, 61930208409, 62052928065, 62175044042, 62296556340, 62417464960, 62537769902, 62657471166,
  62776568752, 62895062660, 63012952888, 63130239436, 63246922301, 63363001482, 63478476977, 63593348782, 63707616895, 63821281311,
  63934342027, 64046799037, 64158652335, 64269901916, 64380547772, 64490589895, 64600028277, 64708862909, 64817093780, 64924720880,
  65031744197, 65138163720, 65243979436, 65349191333, 65453799398, 65557803617, 65661203977, 65764000464, 65866193064, 65967781763,
  66068766547, 66169147402, 66268924313, 66368097266, 66466666248, 66564631244, 66661992240, 66758749222, 66854902177, 66950451092,
  67045395954, 67139736750, 67233473467, 67326606094, 67419134619, 67511059031, 67602379319, 67693095473, 67783207484, 67872715342,
  67961619038, 68049918564, 68137613912, 68224705076, 68311192049, 68397074826, 68482353401, 68567027770, 68651097929, 68734563874,
  68817425604, 68899683117, 68981336411, 69062385487, 69142830345, 69222670986, 69301907412, 69380539626, 69458567632, 69535991434,
  69612811037, 69689026446, 69764637669, 69839644712, 69914047584, 69987846294, 70061040852, 70133631268, 70205617554, 70276999721,
  70347777783, 70417951753, 70487521645, 70556487475, 70624849259, 70692607013, 70759760754, 70826310501, 70892256273, 70957598089,
  71022335969, 71086469934, 71150000006, 71212926207, 71275248559, 71336967087, 71398081814, 71458592765, 71518499965, 71577803440,
  71636503217, 71694599323, 71752091785, 71808980632, 71865265892, 71920947594, 71976025768, 72030500443, 72084371650, 72137639419,
  72190303782, 72242364769, 72293822413, 72344676745, 72394927797, 72444575601, 72493620189, 72542061594, 72589899849, 72637134985,
  72683767035, 72729796032, 72775222007, 72820044993, 72864265022, 72907882125, 72950896334, 72993307680, 73035116194, 73076321906,
  73116924846, 73156925044, 73196322528, 73235117326, 73273309466, 73310898975, 73347885879, 73384270202, 73420051969, 73455231204,
  73489807928, 73523782162, 73557153927, 73589923241, 73622090121, 73653654584, 73684616644, 73714976314, 73744733605, 73773888527,
  73802441087, 73830391292, 73857739146, 73884484650, 73910627805, 73936168608, 73961107054, 73985443136, 74009176844, 74032308165,
  74054837084, 74076763583, 74098087640, 74118809231, 74138928329, 74158444902, 74177358915, 74195670329, 74213379102, 74230485187,
  74246988533, 74262889084, 74278186780, 74292881556, 74306973342, 74320462062, 74333347635, 74345629974, 74357308985, 74368384568,
  74378856616, 74388725014, 74397989641, 74406650366, 74414707049, 74422159541, 74429007703, 74435251404, 74440890524, 74445924955,
  74450354598, 74454179361, 74457399162, 74460013925, 74462023583, 74463428077, 74464227354, 74464421370, 74464010087, 74462993474,
  74461371508, 74459144171, 74456311454, 74452873352, 74448829867, 74444181007, 74438926787, 74433067227, 74426602352, 74419532193,
  74411856787, 74403576177, 74394690412, 74385199544, 74375103630, 74364402734, 74353096922, 74341186265, 74328670838, 74315550721,
  74301825998, 74287496755, 74272563083, 74257025077, 74240882835, 74224136457, 74206786049, 74188831718, 74170273575, 74151111733,
  74131346307, 74110977416, 74090005183, 74068429732, 74046251187, 74023469676, 74000085327, 73976098272, 73951508643, 73926316573,
  73900522199, 73874125656, 73847127082, 73819526616, 73791324397, 73762520564, 73733115259, 73703108622, 73672500794, 73641291916,
  73609482130, 73577071577, 73544060397, 73510448731, 73476236719, 73441424499, 73406012210, 73369999990, 73333387974, 73296176298,
  73258365095, 73219954497, 73180944634, 73141335635, 73101127627, 73060320734, 73018915081, 72976910797, 72934308007, 72891106834,
  72847307396, 72802909809, 72757914185, 72712320633, 72666129256, 72619340158, 72571953437, 72523969187, 72475387497, 72426208452,
  72376432131, 72326058608, 72275087951, 72223520224, 72171355485, 72118593784, 72065235167, 72011279674, 71956727337, 71901578183,
  71845832231, 71789489495, 71732549982, 71675013692, 71616880617, 71558150740, 71498824036, 71438900473, 71378380008, 71317262591,
  71255548162, 71193236650, 71130327976, 71066822051, 71002718775, 70938018038, 70872719718, 70806823685, 70740329794, 70673237889,
  70605547802, 70537259352, 70468372345, 70398886574, 70328801818, 70258117842, 70186834395, 70114951213, 70042468014, 69969384503,
  69895700365, 69821415270, 69746528870, 69671040798, 69594950668, 69518258075, 69440962593, 69363063777, 69284561158, 69205454245,
  69125742523, 69045425454, 68964502472, 68882972986, 68800836377, 68718091996, 68634739163, 68550777169, 68466205269, 68381022683,
  68295228595, 68208822148, 68121802445, 68034168544, 67945919456, 67857054142, 67767571509, 67677470405, 67586749616, 67495407858,
  67403443772, 67310855913, 67217642743, 67123802614, 67029333747, 66934237559, 66838515449, 66742169159, 66645200582, 66547611044,
  66449401852, 66350574270, 66251129569, 66151069001, 66050393801, 65949105184, 65847204322, 65744692393, 65641570558, 65537839958,
  65433501717, 65328556913, 65223006580, 65116851785, 65010093633, 64902733100, 64794771115, 64686208701, 64577046834, 64467286498,
  64356928799, 64245974627, 64134424824, 64022280242, 63909541771, 63796210226, 63682286400, 63567771069, 63452664989, 63336968897,
  63220683541, 63103809649, 62986347899, 62868298950, 62749663472, 62630442115, 62510635572, 62390244453, 62269269254, 62147710513,
  62025568749, 61902845010, 61779539315, 61655652153, 61531183993, 61406135284, 61280506453, 61154297907, 61027510031, 60900143189,
  60772197689, 60643673853, 60514571980, 60384892348, 60254635213, 60123800808, 59992389308, 59860400902, 59727835755, 59594694011,
  59460975790, 59326681150, 59191810164, 59056362881, 58920339326, 58783739500, 58646563379, 58508810915, 58370482034, 58231576596,
  58092094476, 57952035523, 57811399561, 57670186386, 57528395768, 57386027965, 57243083636, 57099562370, 56955463814, 56810787498,
  56665532924, 56519699652, 56373287122, 56226294742, 56078722449, 55930569585, 55781835458, 55632519344, 55482620486, 55332138093,
  55181071337, 55029419458, 54877181557, 54724356699, 54570943911, 54416942287, 54262350777, 54107168290, 53951393805, 53795026148,
  53638064441, 53480507536, 53322354125, 53163602855, 53004252327, 52844301093, 52683747780, 52522590840, 52360828674, 52198459631,
  52035482004, 51871894165, 51707694293, 51542880509, 51377450873, 51211403584, 51044736681, 50877447828, 50709534943, 50540995800,
  50371827967, 50202029178, 50031596828, 49860528533, 49688821488, 49516473027, 49343480331, 49169840475, 48995550457, 48820607150,
  48645007296, 48468747543, 48291824421, 48114234335, 47935973572, 47757038250, 47577424487, 47397128096, 47216144729, 47034469865,
  46852098798, 46669026626, 46485248241, 46300758308, 46115551255, 45929621253, 45742962263, 45555567856, 45367431279, 45178545421,
  44988902780, 44798495423, 44607314941, 44415352393, 44222598267, 44029042333, 43834673589, 43639480139, 43443449037, 43246566094,
  43048815596, 42850179946, 42650639138, 42450169095, 42249311251, 42048063866, 41846486779, 41644607236, 41442330815, 41239655714,
  41036575845, 40833093632, 40629207216, 40424914716, 40220214233, 40015099459, 39809572845, 39603632430, 39397276232, 39190502250,
  38983303939, 38775674669, 38567621482, 38359151505, 38150244127, 37940892489, 37731113138, 37520899183, 37310253163, 37099196767,
  36887694220, 36675738378, 36463331733, 36250481712, 36037176110, 35823412497, 35609188405, 35394501356, 35179348830, 34963733382,
  34747652462, 34531098317, 34314068291, 34096564972, 33878585671, 33660138309, 33441209503, 33221780267, 33001858539, 32781441436,
  32560619650, 32339218878, 32117319404, 31894918212, 31672012247, 31448598410, 31224673560, 31000234512, 30775278037, 30549794956,
  30323787854, 30097253359, 29870188050, 29642588456, 29414451055, 29185766080, 28956536101, 28726757432, 28496426343, 28265539023,
  28034085146, 27802067266, 27569481416, 27336323535, 27102589511, 26868275165, 26633376248, 26397888440, 26161800422, 25925114662,
  25687826617, 25449931663, 25211425095, 24972302126, 24732645657, 24492524061, 24251755993, 24010351061, 23768288979, 23525564241,
  23282186628, 23038135046, 22793403695, 22548081685, 22302067817, 22055355903, 21807939660, 21559812643, 21310968289, 21061399913,
  20811117804, 20560097792, 20308332746, 20055815342, 19802556126, 19548529409, 19293727391, 19038160771, 18781802600, 18524702062,
  18266812287, 18008105008, 17748571208, 17488201598, 17226986670, 16964937521, 16702023227, 16438233493, 16173557764, 15907985146,
  15641526934, 15374149100, 15105839771, 14836586741, 14566411735, 14295285584, 14023142887, 13750024172, 13475902946, 13200742072,
  12924567387, 12647318707, 12369031431, 12089631137, 11809138999, 11527526196, 11244771874, 10960860092, 10675766542, 10389465711,
  10101938663, 9813161723, 9523110349, 9231760769, 8939080623, 8645065822, 8349660978, 8052834202, 7754551868, 7454778172,
  7153474840, 6850602008, 6546116028, 6239971372, 5932118589, 5622516106, 5311091919, 4997784072, 4682525357, 4365242048,
  4045853219, 3724270169, 3400394011, 3074118794, 2745312947, 2413834907, 2079521804, 1742183030, 1401594631, 1057482799,
  709512173, 357255125, 0]

private def c171_out : List Nat :=
[0, 297180322, 593764365, 889752112, 1185143548, 1479938656, 1774137420, 2067739823, 2360745850, 2653155484,
  2944968709, 3236185509, 3526805868, 3816829770, 4106257199, 4395088139, 4683322574, 4970960488, 5258001865, 5544446689,
  5830294944, 6115546615, 6400201685, 6684260139, 6967721961, 7250587136, 7532855647, 7814527479, 8095602617, 8376081044,
  8655962746, 8935247706, 9213935909, 9492027340, 9769521983, 10046419823, 10322720844, 10598425031, 10873532368, 11148042840,
  11421956432, 11695273129, 11967992916, 12240115777, 12511641697, 12782570661, 13052902654, 13322637661, 13591775667, 13860316657,
  14128260617, 14395607531, 14662357384, 14928510162, 15194065850, 15459024433, 15723385897, 15987150227, 16250317408, 16512887426,
  16774860267, 17036235916, 17297014358, 17557195580, 17816779567, 18075766305, 18334155779, 18591947976, 18849142881, 19105740481,
  19361740761, 19617143708, 19871949308, 20126157547, 20379768411, 20632781886, 20885197959, 21137016617, 21388237846, 21638861632,
  21888887962, 22138316823, 22387148202, 22635382085, 22883018460, 23130057313, 23376498631, 23622342402, 23867588612, 24112237249,
  24356288300, 24599741753, 24842597595, 25084855813, 25326516395, 25567579329, 25808044602, 26047912202, 26287182117, 26525854335,
  26763928844, 27001405632, 27238284687, 27474565997, 27710249551, 27945335337, 28179823343, 28413713558, 28647005970, 28879700568,
  29111797341, 29343296277, 29574197366, 29804500596, 30034205956, 30263313435, 30491823023, 30719734708, 30947048480, 31173764328,
  31399882241, 31625402209, 31850324221, 32074648266, 32298374335, 32521502416, 32744032500, 32965964576, 33187298634, 33408034664,
  33628172656, 33847712599, 34066654483, 34284998299, 34502744036, 34719891684, 34936441234, 35152392675, 35367745997, 35582501191,
  35796658246, 36010217153, 36223177902, 36435540482, 36647304884, 36858471098, 37069039114, 37279008922, 37488380511, 37697153872,
  37905328995, 38112905869, 38319884485, 38526264832, 38732046900, 38937230678, 39141816157, 39345803326, 39549192174, 39751982692,
  39954174869, 40155768694, 40356764157, 40557161247, 40756959954, 40956160267, 41154762176, 41352765670, 41550170738, 41746977370,
  41943185555, 42138795282, 42333806540, 42528219319, 42722033608, 42915249396, 43107866673, 43299885427, 43491305648, 43682127325,
  43872350448, 44061975005, 44251000986, 44439428381, 44627257178, 44814487367, 45001118938, 45187151879, 45372586181, 45557421833,
  45741658824, 45925297144, 46108336782, 46290777729, 46472619974, 46653863507, 46834508318, 47014554397, 47194001734, 47372850319,
  47551100143, 47728751196, 47905803468, 48082256950, 48258111632, 48433367505, 48608024560, 48782082789, 48955542182, 49128402730,
  49300664425, 49472327258, 49643391221, 49813856306, 49983722504, 50152989808, 50321658209, 50489727700, 50657198274, 50824069923,
  50990342640, 51156016418, 51321091250, 51485567129, 51649444049, 51812722003, 51975400985, 52137480990, 52298962011, 52459844042,
  52620127078, 52779811114, 52938896145, 53097382165, 53255269170, 53412557156, 53569246118, 53725336051, 53880826952, 54035718817,
  54190011642, 54343705424, 54496800160, 54649295846, 54801192480, 54952490059, 55103188581, 55253288043, 55402788443, 55551689779,
  55699992050, 55847695254, 55994799389, 56141304454, 56287210448, 56432517371, 56577225221, 56721333998, 56864843702, 57007754332,
  57150065888, 57291778370, 57432891779, 57573406114, 57713321376, 57852637566, 57991354684, 58129472731, 58266991708, 58403911616,
  58540232456, 58675954229, 58811076936, 58945600579, 59079525158, 59212850675, 59345577132, 59477704529, 59609232869, 59740162152,
  59870492380, 60000223554, 60129355676, 60257888746, 60385822766, 60513157737, 60639893660, 60766030536, 60891568366, 61016507150,
  61140846889, 61264587583, 61387729232, 61510271835, 61632215393, 61753559905, 61874305369, 61994451785, 62113999151, 62232947465,
  62351296724, 62469046926, 62586198068, 62702750146, 62818703155, 62934057092, 63048811950, 63162967724, 63276524408, 63389481994,
  63501840474, 63613599840, 63724760082, 63835321190, 63945283152, 64054645957, 64163409593, 64271574047, 64379139305, 64486105354,
  64592472180, 64698239768, 64803408104, 64907977173, 65011946960, 65115317449, 65218088625, 65320260473, 65421832977, 65522806122,
  65623179892, 65722954272, 65822129247, 65920704802, 66018680922, 66116057592, 66212834798, 66309012526, 66404590762, 66499569492,
  66593948704, 66687728385, 66780908522, 66873489103, 66965470118, 67056851555, 67147633404, 67237815654, 67327398297, 67416381324,
  67504764726, 67592548496, 67679732627, 67766317113, 67852301947, 67937687125, 68022472642, 68106658495, 68190244681, 68273231197,
  68355618041, 68437405213, 68518592712, 68599180539, 68679168696, 68758557184, 68837346006, 68915535165, 68993124666, 69070114514,
  69146504715, 69222295275, 69297486201, 69372077502, 69446069186, 69519461263, 69592253743, 69664446637, 69736039957, 69807033715,
  69877427925, 69947222600, 70016417756, 70085013407, 70153009570, 70220406261, 70287203498, 70353401299, 70418999683, 70483998669,
  70548398277, 70612198527, 70675399441, 70738001041, 70800003348, 70861406386, 70922210178, 70982414749, 71042020123, 71101026325,
  71159433380, 71217241314, 71274450154, 71331059927, 71387070660, 71442482381, 71497295117, 71551508897, 71605123749, 71658139702,
  71710556785, 71762375027, 71813594457, 71864215104, 71914236998, 71963660169, 72012484645, 72060710457, 72108337633, 72155366203,
  72201796195, 72247627639, 72292860563, 72337494995, 72381530963, 72424968495, 72467807618, 72510048358, 72551690742, 72592734795,
  72633180542, 72673028007, 72712277213, 72750928183, 72788980939, 72826435502, 72863291892, 72899550127, 72935210225, 72970272203,
  73004736076, 73038601857, 73071869560, 73104539195, 73136610772, 73168084299, 73198959781, 73229237224, 73258916630, 73287997999,
  73316481330, 73344366619, 73371653861, 73398343047, 73424434166, 73449927206, 73474822150, 73499118980, 73522817674, 73545918207,
  73568420552, 73590324678, 73611630550, 73632338130, 73652447376, 73671958242, 73690870679, 73709184632, 73726900043, 73744016849,
  73760534981, 73776454367, 73791774928, 73806496580, 73820619233, 73834142791, 73847067151, 73859392204, 73871117833, 73882243914,
  73892770314, 73902696891, 73912023495, 73920749983, 73928876223, 73936402090, 73943327471, 73949652264, 73955376375, 73960499718,
  73965022214, 73968943794, 73972264394, 73974983960, 73977102442, 73978619800, 73979535999, 73979851011, 73979564816, 73978677400,
  73977188754, 73975098876, 73972407770, 73969115445, 73965221918, 73960727209, 73955631345, 73949934358, 73943636285, 73936737169,
  73929237059, 73921136007, 73912434070, 73903131310, 73893227794, 73882723591, 73871618776, 73859913427, 73847607626, 73834701458,
  73821195012, 73807088381, 73792381660, 73777074948, 73761168348, 73744661964, 73727555904, 73709850279, 73691545201, 73672640785,
  73653137151, 73633034419, 73612332710, 73591032147, 73569132856, 73546634963, 73523538597, 73499843887, 73475550965, 73450659962,
  73425171011, 73399084246, 73372399801, 73345117812, 73317238414, 73288761742, 73259687933, 73230017122, 73199749446, 73168885040,
  73137424039, 73105366578, 73072712791, 73039462811, 73005616771, 72971174802, 72936137034, 72900503597, 72864274618, 72827450223,
  72790030536, 72752015679, 72713405772, 72674200934, 72634401283, 72594006942, 72553018029, 72511434660, 72469256947, 72426484999,
  72383118922, 72339158817, 72294604782, 72249456913, 72203715302, 72157380036, 72110451198, 72062928865, 72014813109, 71966103998,
  71916801594, 71866905953, 71816417126, 71765335157, 71713660085, 71661391943, 71608530757, 71555076547, 71501029325, 71446389099,
  71391155870, 71335329631, 71278910367, 71221898055, 71164292663, 71106094152, 71047302474, 70987917572, 70927939380, 70867367821,
  70806202810, 70744444252, 70682092041, 70619146060, 70555606183, 70491472272, 70426744178, 70361421739, 70295504782, 70228993120,
  70161886554, 70094184872, 70025887848, 69956995241, 69887506797, 69817422246, 69746741302, 69675463665, 69603589017, 69531117023,
  69458047331, 69384379570, 69310113351, 69235248264, 69159783881, 69083719753, 69007055409, 68929790355, 68851924074, 68773456025,
  68694385641, 68614712328, 68534435466, 68453554405, 68372068464, 68289976933, 68207279067, 68123974086, 68040061174, 67955539476,
  67870408095, 67784666091, 67698312477, 67611346217, 67523766221, 67435571341, 67346760367, 67257332021, 67167284949, 67076617714,
  66985328784, 66893416521, 66800879156, 66707718087, 66613934694, 66519530337, 66424506720, 66328865696, 66232608554, 66135736566,
  66038250960, 65940152972, 65841443820, 65742124702, 65642196800, 65541661251, 65440519201, 65338771776, 65236420085, 65133465218,
  65029908221, 64925750096, 64820991878, 64715634640, 64609679327, 64503126838, 64395978164, 64288234250, 64179896051, 64070964642,
  63961440882, 63851325585, 63740619575, 63629323712, 63517438782, 63404965552, 63291904768, 63178257160, 63064023437, 62949204319,
  62833800508, 62717812656, 62601241395, 62484087369, 62366351203, 62248033564, 62129135036, 62009656091, 61889597242, 61768958984,
  61647742338, 61525947301, 61403574339, 61280623898, 61157096403, 61032992258, 60908311848, 60783055535, 60657223661, 60530816513,
  60403834390, 60276277570, 60148146310, 60019440845, 59890161388, 59760308093, 59629881129, 59498880642, 59367306756, 59235159570,
  59102439125, 58969145474, 58835278648, 58700838654, 58565825474, 58430239066, 58294079365, 58157346279, 58020039651, 57882159339,
  57743705177, 57604676971, 57465074501, 57324897521, 57184146270, 57042821387, 56900922446, 56758449080, 56615400805, 56471777108,
  56327577536, 56182801515, 56037448441, 55891518234, 55745010224, 55597923707, 55450257948, 55302012177, 55153185592, 55003777354,
  54853786692, 54703212696, 54552054421, 54400310883, 54247981167, 54095064213, 53941558921, 53787464260, 53632779048, 53477502397,
  53321633151, 53165169994, 53008111566, 52850456460, 52692203222, 52533350471, 52373896654, 52213840167, 52053179353, 51891912500,
  51730037974, 51567553951, 51404458548, 51240749821, 51076425965, 50911485016, 50745924637, 50579742743, 50412937106, 50245505293,
  50077445038, 49908753736, 49739429003, 49569468034, 49398868165, 49227626579, 49055740352, 48883206486, 48710021858, 48536183213,
  48361687204, 48186530367, 48010709113, 47834219736, 47657058362, 47479221115, 47300703820, 47121502138, 46941611559, 46761027390,
  46579744742, 46397758521, 46215063409, 46031653851, 45847524035, 45662667942, 45477079166, 45290750976, 45103676287, 44915847626,
  44727257088, 44537896297, 44347756348, 44156827767, 43965100367, 43772563193, 43579204401, 43385011102, 43189969173, 42994062971,
  42797274984, 42599585303, 42400969972, 42201968571, 42002579369, 41802800626, 41602692181, 41402281280, 41201473502, 41000267044,
  40798655817, 40596642246, 40394224472, 40191400615, 39988168774, 39784522642, 39580464670, 39375992897, 39171105342, 38965800003,
  38760070334, 38553909706, 38347325161, 38140323826, 37932885090, 37725002094, 37516691385, 37307946072, 37098768694, 36889180940,
  36679147035, 36468659835, 36257721832, 36046340453, 35834503493, 35622208522, 35409453072, 35196234665, 34982550781, 34768403975,
  34553791697, 34338706194, 34123144810, 33907110133, 33690599475, 33473620755, 33256160592, 33038199998, 32819746913, 32600798452,
  32381445309, 32161513180, 31941082348, 31720149798, 31498712475, 31276767280, 31054311072, 30831340666, 30607852833, 30383838394,
  30159299934, 29934234081, 29708637414, 29482506463, 29255837704, 29028621371, 28800860034, 28572550007, 28343687561, 28114268883,
  27884283648, 27653734411, 27422617203, 27190927964, 26958662582, 26725816878, 26492386603, 26258367437, 26023748061, 25788530943,
  25552711540, 25316285228, 25079247302, 24841592975, 24603405148, 24364752194, 24125452769, 23885516479, 23644923039, 23403666943,
  23161757973, 22919175033, 22675912324, 22432058956, 22187513730, 21942270458, 21696322857, 21449664482, 21202288770, 20954189036,
  20705375569, 20455824199, 20205527796, 19954479034, 19702688460, 19450130385, 19196797009, 18942699031, 18687809503, 18432177607,
  18175756474, 17918517837, 17660452679, 17401551712, 17141805426, 16881224919, 16619779267, 16357458175, 16094251088, 15830147112,
  15565157543, 15299248351, 15032407664, 14764623276, 14495916912, 14226259403, 13955585348, 13683935275, 13411282691, 13137590459,
  12862884416, 12587104378, 12310285744, 12032354092, 11753330596, 11473186435, 11191900756, 10909457616, 10625832708, 10341000519,
  10054942113, 9767633815, 9479051083, 9189170145, 8897958641, 8605412482, 8311476281, 8016118147, 7719304456, 7420999402,
  7121164713, 6819760523, 6516743185, 6212067171, 5905683030, 5597549189, 5287593644, 4975754439, 4661964366, 4346149699,
  4028229512, 3708115104, 3385707588, 3060901014, 2733563809, 2403554411, 2070709951, 1734839819, 1395720063, 1053076873,
  706574889, 355786483, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 992 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 862 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118517202 119435940 1000000 tailC_130_1024 862 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 803676006849 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    803676006849 * 918738 ^ 300 ≤ 8 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 8 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 992, (runPrimalTours 992 130 1024 300 (gsInitList180 992)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 992) (b := 130) (epsP := 1024) (s_sub_b := 862) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118517202) (bp := 119435940) (p := 918738) (q := 1000000)
    (D := 1000000000) (A := 803676006849) (B := 8) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 992 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 823) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 992 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 822) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 992 170 44000 7 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 822) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 992 170 44000 21 c169_out = c170_out := by
  have ha0 : runPrimalTours 992 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 992 170 44000 21 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 992 170 44000 t c169_out) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 992 170 44000 14 7 c169_out).trans
        ((congrArg (runPrimalTours 992 170 44000 7) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 992 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 821) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 992 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 992 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 295587901 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 992 W14_D_FIN W14_EPS_172 (runCone 992 w14OuterCone c171_out) = 295587901 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 295587901 D24 (66956117 * 66956117) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 992 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 992 992 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 992 992 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 992, (gsSchedUQ24_180 992 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 992 w14OuterStages = (runPrimalTours 992 171 W14_EPS_172 5 (runPrimalTours 992 170 W14_EPS_172 21 (runPrimalTours 992 169 W14_EPS_172 1 (runPrimalTours 992 130 W14_EPS_PRE 300 (gsInitList180 992))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 992 w14OuterStages = (runPrimalTours 992 171 44000 5 (runPrimalTours 992 170 44000 21 (runPrimalTours 992 169 44000 1 (runPrimalTours 992 130 1024 300 (gsInitList180 992))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 992, (runPrimalTours 992 169 44000 1 (runPrimalTours 992 130 1024 300 (gsInitList180 992))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 992, (runPrimalTours 992 170 44000 21 (runPrimalTours 992 169 44000 1 (runPrimalTours 992 130 1024 300 (gsInitList180 992)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 992 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 992) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 992) (le_refl 992)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 992) (le_refl 992)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 295587901 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 992 W14_D_FIN W14_EPS_172
            (runCone 992 w14OuterCone (gsSchedUQ24_180 992 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 992 W14_D_FIN W14_EPS_172 (runCone 992 w14OuterCone c171_out) := hmono_n
      _ = 295587901 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((295587901 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((66956117 * 66956117 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
