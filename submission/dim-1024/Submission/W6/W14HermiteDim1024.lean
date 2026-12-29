import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-14 Option 2B M2-DFIN169 (`b_2 = 125`, `T1 c = 70`, `K = 260` CE `167..169`) All-`k ≤ 1024` Hermite Multiplier (`γ = 95089910 / 10000 = 9508.9910`)

Certifies the complete Wave-14 M2-DFIN169 10-stage outer schedule (`169 × 45` + 5-sweep `169`-cone):
- Pre-tours (`isTop = false`, `W14_EPS_PRE = 1024`): `52 × 20 → 96 × 25 → 125 × 200`
  certified via exact zero-division `Nat` super-fixed-point (`52 × 20`) and 1-pass Perron eigenvector
  contraction (`96 × 25`, `125 × 200`), replacing 245 raw division tours with O(1024) checks!
- Main `DP-Pr` tours (`W14_EPS_172 = 44000`): `169 × 45` (`22 + 23` raw checks)
- Shrinking causal cone (`W14_EPS_172 = 44000`): `(848, 169) → (679, 169) → (510, 169) → (341, 169) → (172, 169)`
- 1-level `AEPS Left` closing call (`dFin = 169`, `W14_EPS_172 = 44000`) -> exact `307358363` (`γ = 9508.990730 ≤ 9508.9910`).

Strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`.
-/

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W14.HermiteDim1024

open HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem HermiteSVP.W8.Poly180
open HermiteSVP.W14.SdbkzChord HermiteSVP.W14.OuterSched

def W14_EPS_PRE   : Nat := 1024
def W14_EPS_172   : Nat := 44000
def W14_D_FIN     : Nat := 169
def W14_GAMMA_NUM : Nat := 95089910
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 52  20  W14_EPS_PRE
  , .primal 96  25  W14_EPS_PRE
  , .primal 125 200 W14_EPS_PRE
  , .primal 169 45  W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨848, 169, W14_EPS_172⟩
  , ⟨679, 169, W14_EPS_172⟩
  , ⟨510, 169, W14_EPS_172⟩
  , ⟨341, 169, W14_EPS_172⟩
  , ⟨172, 169, W14_EPS_172⟩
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

/-! ### Section 3: Witness Data (Stages 1-3 Perron + Stage 4 Exact `169 × 45`) -/

private def s0Lit : List Nat :=
[0, 2583983424, 5162915072, 7736794944, 10305623040, 12869399360, 15428123904, 17981796672, 20530417664, 23073986880,
  25612504320, 28145969984, 30674383872, 33197745984, 35716056320, 38229314880, 40737521664, 43240676672, 45738779904, 48231831360,
  50719831040, 53202778944, 55680675072, 58153519424, 60621312000, 63084052800, 65541741824, 67994379072, 70441964544, 72884498240,
  75321980160, 77754410304, 80181788672, 82604115264, 85021390080, 87433613120, 89840784384, 92242903872, 94639971584, 97031987520,
  99418951680, 101800864064, 104177724672, 106549533504, 108916290560, 111277995840, 113634649344, 115986251072, 118332801024, 120674299200,
  123010745600, 125342140224, 127668483072, 129989774144, 132306013440, 134617200960, 136923336704, 139224420672, 141520452864, 143811433280,
  146097361920, 148378238784, 150654063872, 152924837184, 155190558720, 157451228480, 159706846464, 161957412672, 164202927104, 166443389760,
  168678800640, 170909159744, 173134467072, 175354722624, 177569926400, 179780078400, 181985178624, 184185227072, 186380223744, 188570168640,
  190755061760, 192934903104, 195109692672, 197279430464, 199444116480, 201603750720, 203758333184, 205907863872, 208052342784, 210191769920,
  212326145280, 214455468864, 216579740672, 218698960704, 220813128960, 222922245440, 225026310144, 227125323072, 229219284224, 231308193600,
  233392051200, 235470857024, 237544611072, 239613313344, 241676963840, 243735562560, 245789109504, 247837604672, 249881048064, 251919439680,
  253952779520, 255981067584, 258004303872, 260022488384, 262035621120, 264043702080, 266046731264, 268044708672, 270037634304, 272025508160,
  274008330240, 275986100544, 277958819072, 279926485824, 281889100800, 283846664000, 285799175424, 287746635072, 289689042944, 291626399040,
  293558703360, 295485955904, 297408156672, 299325305664, 301237402880, 303144448320, 305046441984, 306943383872, 308835273984, 310722112320,
  312603898880, 314480633664, 316352316672, 318218947904, 320080527360, 321937055040, 323788530944, 325634955072, 327476327424, 329312648000,
  331143916800, 332970133824, 334791299072, 336607412544, 338418474240, 340224484160, 342025442304, 343821348672, 345612203264, 347398006080,
  349178757120, 350954456384, 352725103872, 354490699584, 356251243520, 358006735680, 359757176064, 361502564672, 363242901504, 364978186560,
  366708419840, 368433601344, 370153731072, 371868809024, 373578835200, 375283809600, 376983732224, 378678603072, 380368422144, 382053189440,
  383732904960, 385407568704, 387077180672, 388741740864, 390401249280, 392055705920, 393705110784, 395349463872, 396988765184, 398623014720,
  400252212480, 401876358464, 403495452672, 405109495104, 406718485760, 408322424640, 409921311744, 411515147072, 413103930624, 414687662400,
  416266342400, 417839970624, 419408547072, 420972071744, 422530544640, 424083965760, 425632335104, 427175652672, 428713918464, 430247132480,
  431775294720, 433298405184, 434816463872, 436329470784, 437837425920, 439340329280, 440838180864, 442330980672, 443818728704, 445301424960,
  446779069440, 448251662144, 449719203072, 451181692224, 452639129600, 454091515200, 455538849024, 456981131072, 458418361344, 459850539840,
  461277666560, 462699741504, 464116764672, 465528736064, 466935655680, 468337523520, 469734339584, 471126103872, 472512816384, 473894477120,
  475271086080, 476642643264, 478009148672, 479370602304, 480727004160, 482078354240, 483424652544, 484765899072, 486102093824, 487433236800,
  488759328000, 490080367424, 491396355072, 492707290944, 494013175040, 495314007360, 496609787904, 497900516672, 499186193664, 500466818880,
  501742392320, 503012913984, 504278383872, 505538801984, 506794168320, 508044482880, 509289745664, 510529956672, 511765115904, 512995223360,
  514220279040, 515440282944, 516655235072, 517865135424, 519069984000, 520269780800, 521464525824, 522654219072, 523838860544, 525018450240,
  526192988160, 527362474304, 528526908672, 529686291264, 530840622080, 531989901120, 533134128384, 534273303872, 535407427584, 536536499520,
  537660519680, 538779488064, 539893404672, 541002269504, 542106082560, 543204843840, 544298553344, 545387211072, 546470817024, 547549371200,
  548622873600, 549691324224, 550754723072, 551813070144, 552866365440, 553914608960, 554957800704, 555995940672, 557029028864, 558057065280,
  559080049920, 560097982784, 561110863872, 562118693184, 563121470720, 564119196480, 565111870464, 566099492672, 567082063104, 568059581760,
  569032048640, 569999463744, 570961827072, 571919138624, 572871398400, 573818606400, 574760762624, 575697867072, 576629919744, 577556920640,
  578478869760, 579395767104, 580307612672, 581214406464, 582116148480, 583012838720, 583904477184, 584791063872, 585672598784, 586549081920,
  587420513280, 588286892864, 589148220672, 590004496704, 590855720960, 591701893440, 592543014144, 593379083072, 594210100224, 595036065600,
  595856979200, 596672841024, 597483651072, 598289409344, 599090115840, 599885770560, 600676373504, 601461924672, 602242424064, 603017871680,
  603788267520, 604553611584, 605313903872, 606069144384, 606819333120, 607564470080, 608304555264, 609039588672, 609769570304, 610494500160,
  611214378240, 611929204544, 612638979072, 613343701824, 614043372800, 614737992000, 615427559424, 616112075072, 616791538944, 617465951040,
  618135311360, 618799619904, 619458876672, 620113081664, 620762234880, 621406336320, 622045385984, 622679383872, 623308329984, 623932224320,
  624551066880, 625164857664, 625773596672, 626377283904, 626975919360, 627569503040, 628158034944, 628741515072, 629319943424, 629893320000,
  630461644800, 631024917824, 631583139072, 632136308544, 632684426240, 633227492160, 633765506304, 634298468672, 634826379264, 635349238080,
  635867045120, 636379800384, 636887503872, 637390155584, 637887755520, 638380303680, 638867800064, 639350244672, 639827637504, 640299978560,
  640767267840, 641229505344, 641686691072, 642138825024, 642585907200, 643027937600, 643464916224, 643896843072, 644323718144, 644745541440,
  645162312960, 645574032704, 645980700672, 646382316864, 646778881280, 647170393920, 647556854784, 647938263872, 648314621184, 648685926720,
  649052180480, 649413382464, 649769532672, 650120631104, 650466677760, 650807672640, 651143615744, 651474507072, 651800346624, 652121134400,
  652436870400, 652747554624, 653053187072, 653353767744, 653649296640, 653939773760, 654225199104, 654505572672, 654780894464, 655051164480,
  655316382720, 655576549184, 655831663872, 656081726784, 656326737920, 656566697280, 656801604864, 657031460672, 657256264704, 657476016960,
  657690717440, 657900366144, 658104963072, 658304508224, 658499001600, 658688443200, 658872833024, 659052171072, 659226457344, 659395691840,
  659559874560, 659719005504, 659873084672, 660022112064, 660166087680, 660305011520, 660438883584, 660567703872, 660691472384, 660810189120,
  660923854080, 661032467264, 661136028672, 661234538304, 661327996160, 661416402240, 661499756544, 661578059072, 661651309824, 661719508800,
  661782656000, 661840751424, 661893795072, 661941786944, 661984727040, 662022615360, 662055451904, 662083236672, 662105969664, 662123650880,
  662136280320, 662143857984, 662146383872, 662143857984, 662136280320, 662123650880, 662105969664, 662083236672, 662055451904, 662022615360,
  661984727040, 661941786944, 661893795072, 661840751424, 661782656000, 661719508800, 661651309824, 661578059072, 661499756544, 661416402240,
  661327996160, 661234538304, 661136028672, 661032467264, 660923854080, 660810189120, 660691472384, 660567703872, 660438883584, 660305011520,
  660166087680, 660022112064, 659873084672, 659719005504, 659559874560, 659395691840, 659226457344, 659052171072, 658872833024, 658688443200,
  658499001600, 658304508224, 658104963072, 657900366144, 657690717440, 657476016960, 657256264704, 657031460672, 656801604864, 656566697280,
  656326737920, 656081726784, 655831663872, 655576549184, 655316382720, 655051164480, 654780894464, 654505572672, 654225199104, 653939773760,
  653649296640, 653353767744, 653053187072, 652747554624, 652436870400, 652121134400, 651800346624, 651474507072, 651143615744, 650807672640,
  650466677760, 650120631104, 649769532672, 649413382464, 649052180480, 648685926720, 648314621184, 647938263872, 647556854784, 647170393920,
  646778881280, 646382316864, 645980700672, 645574032704, 645162312960, 644745541440, 644323718144, 643896843072, 643464916224, 643027937600,
  642585907200, 642138825024, 641686691072, 641229505344, 640767267840, 640299978560, 639827637504, 639350244672, 638867800064, 638380303680,
  637887755520, 637390155584, 636887503872, 636379800384, 635867045120, 635349238080, 634826379264, 634298468672, 633765506304, 633227492160,
  632684426240, 632136308544, 631583139072, 631024917824, 630461644800, 629893320000, 629319943424, 628741515072, 628158034944, 627569503040,
  626975919360, 626377283904, 625773596672, 625164857664, 624551066880, 623932224320, 623308329984, 622679383872, 622045385984, 621406336320,
  620762234880, 620113081664, 619458876672, 618799619904, 618135311360, 617465951040, 616791538944, 616112075072, 615427559424, 614737992000,
  614043372800, 613343701824, 612638979072, 611929204544, 611214378240, 610494500160, 609769570304, 609039588672, 608304555264, 607564470080,
  606819333120, 606069144384, 605313903872, 604553611584, 603788267520, 603017871680, 602242424064, 601461924672, 600676373504, 599885770560,
  599090115840, 598289409344, 597483651072, 596672841024, 595856979200, 595036065600, 594210100224, 593379083072, 592543014144, 591701893440,
  590855720960, 590004496704, 589148220672, 588286892864, 587420513280, 586549081920, 585672598784, 584791063872, 583904477184, 583012838720,
  582116148480, 581214406464, 580307612672, 579395767104, 578478869760, 577556920640, 576629919744, 575697867072, 574760762624, 573818606400,
  572871398400, 571919138624, 570961827072, 569999463744, 569032048640, 568059581760, 567082063104, 566099492672, 565111870464, 564119196480,
  563121470720, 562118693184, 561110863872, 560097982784, 559080049920, 558057065280, 557029028864, 555995940672, 554957800704, 553914608960,
  552866365440, 551813070144, 550754723072, 549691324224, 548622873600, 547549371200, 546470817024, 545387211072, 544298553344, 543204843840,
  542106082560, 541002269504, 539893404672, 538779488064, 537660519680, 536536499520, 535407427584, 534273303872, 533134128384, 531989901120,
  530840622080, 529686291264, 528526908672, 527362474304, 526192988160, 525018450240, 523838860544, 522654219072, 521464525824, 520269780800,
  519069984000, 517865135424, 516655235072, 515440282944, 514220279040, 512995223360, 511765115904, 510529956672, 509289745664, 508044482880,
  506794168320, 505538801984, 504278383872, 503012913984, 501742392320, 500466818880, 499186193664, 497900516672, 496609787904, 495314007360,
  494013175040, 492707290944, 491396355072, 490080367424, 488759328000, 487433236800, 486102093824, 484765899072, 483424652544, 482078354240,
  480727004160, 479370602304, 478009148672, 476642643264, 475271086080, 473894477120, 472512816384, 471126103872, 469734339584, 468337523520,
  466935655680, 465528736064, 464116764672, 462699741504, 461277666560, 459850539840, 458418361344, 456981131072, 455538849024, 454091515200,
  452639129600, 451181692224, 449719203072, 448251662144, 446779069440, 445301424960, 443818728704, 442330980672, 440838180864, 439340329280,
  437837425920, 436329470784, 434816463872, 433298405184, 431775294720, 430247132480, 428713918464, 427175652672, 425632335104, 424083965760,
  422530544640, 420972071744, 419408547072, 417839970624, 416266342400, 414687662400, 413103930624, 411515147072, 409921311744, 408322424640,
  406718485760, 405109495104, 403495452672, 401876358464, 400252212480, 398623014720, 396988765184, 395349463872, 393705110784, 392055705920,
  390401249280, 388741740864, 387077180672, 385407568704, 383732904960, 382053189440, 380368422144, 378678603072, 376983732224, 375283809600,
  373578835200, 371868809024, 370153731072, 368433601344, 366708419840, 364978186560, 363242901504, 361502564672, 359757176064, 358006735680,
  356251243520, 354490699584, 352725103872, 350954456384, 349178757120, 347398006080, 345612203264, 343821348672, 342025442304, 340224484160,
  338418474240, 336607412544, 334791299072, 332970133824, 331143916800, 329312648000, 327476327424, 325634955072, 323788530944, 321937055040,
  320080527360, 318218947904, 316352316672, 314480633664, 312603898880, 310722112320, 308835273984, 306943383872, 305046441984, 303144448320,
  301237402880, 299325305664, 297408156672, 295485955904, 293558703360, 291626399040, 289689042944, 287746635072, 285799175424, 283846664000,
  281889100800, 279926485824, 277958819072, 275986100544, 274008330240, 272025508160, 270037634304, 268044708672, 266046731264, 264043702080,
  262035621120, 260022488384, 258004303872, 255981067584, 253952779520, 251919439680, 249881048064, 247837604672, 245789109504, 243735562560,
  241676963840, 239613313344, 237544611072, 235470857024, 233392051200, 231308193600, 229219284224, 227125323072, 225026310144, 222922245440,
  220813128960, 218698960704, 216579740672, 214455468864, 212326145280, 210191769920, 208052342784, 205907863872, 203758333184, 201603750720,
  199444116480, 197279430464, 195109692672, 192934903104, 190755061760, 188570168640, 186380223744, 184185227072, 181985178624, 179780078400,
  177569926400, 175354722624, 173134467072, 170909159744, 168678800640, 166443389760, 164202927104, 161957412672, 159706846464, 157451228480,
  155190558720, 152924837184, 150654063872, 148378238784, 146097361920, 143811433280, 141520452864, 139224420672, 136923336704, 134617200960,
  132306013440, 129989774144, 127668483072, 125342140224, 123010745600, 120674299200, 118332801024, 115986251072, 113634649344, 111277995840,
  108916290560, 106549533504, 104177724672, 101800864064, 99418951680, 97031987520, 94639971584, 92242903872, 89840784384, 87433613120,
  85021390080, 82604115264, 80181788672, 77754410304, 75321980160, 72884498240, 70441964544, 67994379072, 65541741824, 63084052800,
  60621312000, 58153519424, 55680675072, 53202778944, 50719831040, 48231831360, 45738779904, 43240676672, 40737521664, 38229314880,
  35716056320, 33197745984, 30674383872, 28145969984, 25612504320, 23073986880, 20530417664, 17981796672, 15428123904, 12869399360,
  10305623040, 7736794944, 5162915072, 2583983424, 0]

private def tailC_52_1024 : List Nat :=
[33377784, 33101598, 32820789, 32569502, 32297784, 31969339, 31689241, 31391890, 31066671, 30776340,
  30436138, 30140935, 29782515, 29455427, 29111036, 28757464, 28400016, 28030905, 27649326, 27262270,
  26865667, 26459253, 26044455, 25613456, 25195102, 24739803, 24271054, 23788058, 23289655, 22774482,
  22242139, 21690187, 21118169, 20523786, 19916684, 19269078, 18592421, 17883913, 17139811, 16356044,
  15528408, 14650881, 13721208, 12719931, 11643102, 10477479, 9205217, 7805231, 6243849, 4480664,
  2456062]

private def tailC_96_1024 : List Nat :=
[41900218, 41741515, 41588289, 41433652, 41277576, 41120034, 40961000, 40888219, 40888219, 40712221,
  40549254, 40369660, 40188107, 40019944, 39834547, 39647093, 39552560, 39361911, 39169056, 38973974,
  38776581, 38576838, 38374705, 38187242, 37980314, 37770820, 37558659, 37361798, 37144367, 36924101,
  36719606, 36493634, 36322151, 36110138, 35875749, 35638060, 35396934, 35152292, 34924886, 34673212,
  34417704, 34158267, 33894734, 33649475, 33377784, 33101598, 32820789, 32569502, 32297784, 31969339,
  31689241, 31391890, 31066671, 30776340, 30436138, 30140935, 29782515, 29455427, 29111036, 28757464,
  28400016, 28030905, 27649326, 27262270, 26865667, 26459253, 26044455, 25613456, 25195102, 24739803,
  24271054, 23788058, 23289655, 22774482, 22242139, 21690187, 21118169, 20523786, 19916684, 19269078,
  18592421, 17883913, 17139811, 16356044, 15528408, 14650881, 13721208, 12719931, 11643102, 10477479,
  9205217, 7805231, 6243849, 4480664, 2456062]

private def tailC_125_1024 : List Nat :=
[45809538, 45683941, 45651022, 45446577, 45323821, 45200160, 45075581, 44950070, 44823613, 44696196,
  44567805, 44432522, 44302089, 44170634, 44038141, 43904594, 43769975, 43628077, 43491213, 43353223,
  43214101, 43073803, 42925855, 42783116, 42639166, 42493957, 42347480, 42199713, 42050634, 41900218,
  41741515, 41588289, 41433652, 41277576, 41120034, 40961000, 40888219, 40888219, 40712221, 40549254,
  40369660, 40188107, 40019944, 39834547, 39647093, 39552560, 39361911, 39169056, 38973974, 38776581,
  38576838, 38374705, 38187242, 37980314, 37770820, 37558659, 37361798, 37144367, 36924101, 36719606,
  36493634, 36322151, 36110138, 35875749, 35638060, 35396934, 35152292, 34924886, 34673212, 34417704,
  34158267, 33894734, 33649475, 33377784, 33101598, 32820789, 32569502, 32297784, 31969339, 31689241,
  31391890, 31066671, 30776340, 30436138, 30140935, 29782515, 29455427, 29111036, 28757464, 28400016,
  28030905, 27649326, 27262270, 26865667, 26459253, 26044455, 25613456, 25195102, 24739803, 24271054,
  23788058, 23289655, 22774482, 22242139, 21690187, 21118169, 20523786, 19916684, 19269078, 18592421,
  17883913, 17139811, 16356044, 15528408, 14650881, 13721208, 12719931, 11643102, 10477479, 9205217,
  7805231, 6243849, 4480664, 2456062]

private def tailC_169_44000 : List Nat :=
[50327158, 50237133, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283, 49640045,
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

private def sStar96 : List Nat :=
[0, 451557232, 902232354, 1352025366, 1800936268, 2248965061, 2696111744, 3142376317, 3587758780, 4032259133,
  4475877376, 4918613509, 5360467532, 5801439445, 6241529249, 6680736943, 7119062527, 7556506001, 7993067365, 8428746619,
  8863543763, 9297458797, 9730491721, 10162642536, 10593911241, 11024297836, 11453802321, 11882424696, 12310164961, 12737023116,
  13162999161, 13588093097, 14012304923, 14435634639, 14858082245, 15279647741, 15700331127, 16120132403, 16539051569, 16957088625,
  17374243572, 17790516409, 18205907136, 18620415753, 19034042260, 19446786657, 19858648944, 20269629121, 20679727188, 21088943146,
  21497276994, 21904728732, 22311298360, 22716985878, 23121791286, 23525714584, 23928755772, 24330914851, 24732191820, 25132586679,
  25532099428, 25930730067, 26328478596, 26725345015, 27121329324, 27516431523, 27910651613, 28303989593, 28696445463, 29088019223,
  29478710873, 29868520413, 30257447843, 30645493163, 31032656374, 31418937475, 31804336466, 32188853347, 32572488118, 32955240779,
  33337111330, 33718099771, 34098206102, 34477430324, 34855772436, 35233232438, 35609810330, 35985506112, 36360319784, 36734251346,
  37107300798, 37479468141, 37850753374, 38221156497, 38590677510, 38959316413, 39327073206, 39693947889, 40059940462, 40425050925,
  40789279279, 41152625523, 41515089657, 41876671681, 42237371595, 42597189399, 42956125093, 43314178677, 43671350151, 44027639516,
  44383046771, 44737571916, 45091214951, 45443975876, 45795854691, 46146851396, 46496965991, 46846198476, 47194548852, 47542017118,
  47888603274, 48234307320, 48579129256, 48923069082, 49266126798, 49608302404, 49949595901, 50290007288, 50629536565, 50968183732,
  51305948789, 51642831736, 51978832573, 52313951300, 52648187917, 52981542425, 53314014823, 53645605111, 53976313289, 54306139357,
  54635083315, 54963145163, 55290324901, 55616622530, 55942038049, 56266571458, 56590222757, 56912991946, 57234879025, 57555883994,
  57876006853, 58195247603, 58513606243, 58831082773, 59147677193, 59463389503, 59778219703, 60092167793, 60405233773, 60717417643,
  61028719404, 61339139055, 61648676596, 61957332027, 62265105348, 62571996559, 62878005660, 63183132651, 63487377533, 63790740305,
  64093220967, 64394819519, 64695535961, 64995370293, 65294322515, 65592392627, 65889580629, 66185886522, 66481310305, 66775851978,
  67069511541, 67362288994, 67654184337, 67945197570, 68235328693, 68524577706, 68812944610, 69100429404, 69387032088, 69672752662,
  69957591126, 70241547480, 70524621724, 70806813858, 71088123882, 71368551796, 71648097601, 71926761296, 72204542881, 72481442356,
  72757459721, 73032594976, 73306848121, 73580219156, 73852708081, 74124314896, 74395039602, 74664882198, 74933842684, 75201921060,
  75469117326, 75735431482, 76000863528, 76265413464, 76529081291, 76791867008, 77053770615, 77314792112, 77574931499, 77834188776,
  78092563943, 78350057001, 78606667949, 78862396787, 79117243515, 79371208133, 79624290641, 79876491039, 80127809328, 80378245507,
  80627799576, 80876471535, 81124261384, 81371169123, 81617194752, 81862338272, 82106599682, 82349978982, 82592476172, 82834091252,
  83074824222, 83314675082, 83553643833, 83791730474, 84028935005, 84265257426, 84500697737, 84735255938, 84968932029, 85201726010,
  85433637882, 85664667644, 85894815296, 86124080838, 86352464270, 86579965592, 86806584804, 87032321906, 87257176898, 87481149780,
  87704240552, 87926449214, 88147775767, 88368220210, 88587782543, 88806462766, 89024260879, 89241176882, 89457210775, 89672362558,
  89886632231, 90100019794, 90312525247, 90524148590, 90734889823, 90944748946, 91153725959, 91361820862, 91569033655, 91775364338,
  91980812911, 92185379374, 92389063727, 92591865970, 92793786103, 92994824127, 93194980041, 93394253845, 93592645539, 93790155123,
  93986782597, 94182527961, 94377391215, 94571372360, 94764471395, 94956688320, 95148023135, 95338475840, 95528046436, 95716734922,
  95904541298, 96091465564, 96277507721, 96462667768, 96646945705, 96830341532, 97012855250, 97194486858, 97375236356, 97555103745,
  97734089024, 97912192193, 98089413253, 98265752203, 98441209043, 98615783774, 98789476395, 98962286906, 99134215307, 99305261599,
  99475425781, 99644707853, 99813107815, 99980625668, 100147261411, 100313015044, 100477886567, 100641875980, 100804983284, 100967208478,
  101128551562, 101289012536, 101448591400, 101607288154, 101765102798, 101922035332, 102078085756, 102233254070, 102387540273, 102540944366,
  102693466349, 102845106222, 102995863985, 103145739637, 103294733179, 103442844611, 103590073933, 103736421144, 103881886245, 104026469236,
  104170170116, 104312988886, 104454925545, 104595980094, 104736152533, 104875442861, 105013851079, 105151377187, 105288021184, 105423783071,
  105558662848, 105692660514, 105825776070, 105958009516, 106089360852, 106219830078, 106349417194, 106478122200, 106605945096, 106732885882,
  106858944558, 106984121125, 107108415582, 107231827929, 107354358167, 107476006295, 107596772314, 107716656223, 107835658023, 107953777714,
  108071015296, 108187370769, 108302844133, 108417435388, 108531144534, 108643971571, 108755916499, 108866979318, 108977160029, 109086458631,
  109194875124, 109302409508, 109409061784, 109514831951, 109619720009, 109723725958, 109826849799, 109929091531, 110030451154, 110130928668,
  110230524073, 110329237369, 110427068556, 110524017633, 110620084601, 110715269460, 110809572209, 110902992848, 110995531378, 111087187798,
  111177962108, 111267854308, 111356864397, 111444992376, 111532238244, 111618602001, 111704083647, 111788683182, 111872400606, 111955235919,
  112037189120, 112118260210, 112198449188, 112277756054, 112356180808, 112433723450, 112510383979, 112586162396, 112661058700, 112735072892,
  112808204971, 112880454938, 112951822792, 113022308533, 113091912162, 113160633678, 113228473081, 113295430372, 113361505550, 113426698616,
  113491009570, 113554438412, 113616985142, 113678649760, 113739432267, 113799332662, 113858350946, 113916487120, 113973741183, 114030113136,
  114085602980, 114140210714, 114193936339, 114246779856, 114298741265, 114349820566, 114400017759, 114449332846, 114497765826, 114545316700,
  114591985468, 114637772131, 114682676689, 114726699142, 114769839491, 114812097736, 114853473877, 114893967915, 114933579849, 114972309680,
  115010157408, 115047123033, 115083206555, 115118407974, 115152727290, 115186164503, 115218719613, 115250392619, 115281183521, 115311092319,
  115340119012, 115368263600, 115395526083, 115421906460, 115447404730, 115472020893, 115495754948, 115518606895, 115540576732, 115561664459,
  115581870076, 115601193581, 115619634973, 115637194252, 115653871417, 115669666467, 115684579401, 115698610219, 115711758919, 115724025501,
  115735409963, 115745912305, 115755532527, 115764270627, 115772126605, 115779100460, 115785192192, 115790401800, 115794729284, 115798174643,
  115800737877, 115802418985, 115803217968, 115803134825, 115802169557, 115800322163, 115797592644, 115793981000, 115789487231, 115784111339,
  115777853323, 115770713185, 115762690925, 115753786545, 115744000045, 115733331427, 115721780692, 115709347842, 115696032878, 115681835802,
  115666756615, 115650795320, 115633951919, 115616226413, 115597618805, 115578129097, 115557757292, 115536503392, 115514367399, 115491349315,
  115467449143, 115442666885, 115417002544, 115390456122, 115363027621, 115334717044, 115305524392, 115275449667, 115244492871, 115212654005,
  115179933070, 115146330067, 115111844996, 115076477858, 115040228652, 115003097378, 114965084035, 114926188622, 114886411137, 114845751578,
  114804209943, 114761786229, 114718480433, 114674292552, 114629222582, 114583270520, 114536436361, 114488720101, 114440121735, 114390641259,
  114340278668, 114289033956, 114236907119, 114183898152, 114130007049, 114075233806, 114019578417, 113963040877, 113905621182, 113847319326,
  113788135305, 113728069114, 113667120750, 113605290208, 113542577484, 113478982575, 113414505478, 113349146190, 113282904709, 113215781033,
  113147775160, 113078887090, 113009116821, 112938464354, 112866929689, 112794512827, 112721213770, 112647032520, 112571969079, 112496023451,
  112419195639, 112341485648, 112262893483, 112183419149, 112103062652, 112021824000, 111939703199, 111856700257, 111772815183, 111688047985,
  111602398673, 111515867257, 111428453747, 111340158153, 111250980487, 111160920761, 111069978986, 110978155174, 110885449337, 110791861488,
  110697391639, 110602039802, 110505805990, 110408690215, 110310692490, 110211812826, 110112051235, 110011407727, 109909882313, 109807475003,
  109704185806, 109600014729, 109494961780, 109389026964, 109282210285, 109174511746, 109065931348, 108956469090, 108846124970, 108734898981,
  108622791116, 108509801364, 108395929712, 108281176142, 108165540633, 108049023160, 107931623697, 107813342214, 107694178679, 107574133059,
  107453205319, 107331395423, 107208703336, 107085129021, 106960672443, 106835333566, 106709112356, 106582008779, 106454022802, 106325154395,
  106195403528, 106064770174, 105933254307, 105800855904, 105667574944, 105533411408, 105398365281, 105262436549, 105125625201, 104987931230,
  104849354630, 104709895400, 104569553541, 104428329057, 104286221955, 104143232245, 103999359941, 103854605059, 103708967618, 103562447641,
  103415045154, 103266760186, 103117592768, 102967542934, 102816610722, 102664796171, 102512099324, 102358520225, 102204058922, 102048715463,
  101892489900, 101735382286, 101577392676, 101418521127, 101258767696, 101098132442, 100936615425, 100774216705, 100610936344, 100446774403,
  100281730943, 100115806025, 99948999709, 99781312055, 99612743121, 99443292964, 99272961640, 99101749201, 98929655697, 98756681176,
  98582825682, 98408089255, 98232471932, 98055973744, 97878594718, 97700334874, 97521194228, 97341172788, 97160270555, 96978487522,
  96795823673, 96612278984, 96427853422, 96242546941, 96056359485, 95869290986, 95681341362, 95492510519, 95302798345, 95112204714,
  94920729483, 94728372489, 94535133549, 94341012460, 94146008994, 93950122899, 93753353896, 93555701677, 93357165899, 93157746186,
  92957442200, 92756253640, 92554180242, 92351221779, 92147378058, 91942648918, 91737034242, 91530533958, 91323148024, 91114876425,
  90905719171, 90695676296, 90484747859, 90272933941, 90060234643, 89846650096, 89632180450, 89416825872, 89200586545, 88983462667,
  88765454450, 88546562120, 88326785915, 88106126086, 87884582894, 87662156607, 87438847504, 87214655870, 86989581997, 86763626183,
  86536788730, 86309069949, 86080470154, 85850989661, 85620628783, 85389387833, 85157267122, 84924266958, 84690387645, 84455629481,
  84219992757, 83983477757, 83746084757, 83507814024, 83268665813, 83028640367, 82787737920, 82545958691, 82303302882, 82059770678,
  81815362247, 81570077737, 81323917278, 81076880974, 80828968912, 80580181149, 80330517719, 80079978629, 79828563857, 79576273350,
  79323107024, 79069064760, 78814146405, 78558351768, 78301680618, 78044132685, 77785707654, 77526405168, 77266224821, 77005166158,
  76743228670, 76480411792, 76216714900, 75952137310, 75686678272, 75420336968, 75153112506, 74885003920, 74616010163, 74346130100,
  74075362506, 73803706058, 73531159327, 73257720775, 72983388743, 72708161443, 72432036949, 72155013181, 71877087893, 71598258656,
  71318522839, 71037877581, 70756319763, 70473845966, 70190452409, 69906142426, 69620919340, 69334786394, 69047746749, 68759803484,
  68470959595, 68181218912, 67890585936, 67599063233, 67306653442, 67013358964, 66719182117, 66424125296, 66128190653, 65831380257,
  65533697083, 65235143021, 64935719878, 64635429375, 64334273150, 64032252754, 63729369653, 63425625405, 63121021300, 62815558540,
  62509238239, 62202061609, 61894029582, 61585142998, 61275402802, 60964809647, 60653364692, 60341068596, 60027921716, 59713924313,
  59399076547, 59083378478, 58766830282, 58449431810, 58131182808, 57812082914, 57492131658, 57171328692, 56849673317, 56527164717,
  56203801960, 55879584348, 55554510887, 55228579913, 54901790201, 54574140263, 54245628241, 53916252564, 53586011053, 53254901918,
  52922922615, 52590070846, 52256344037, 51921739424, 51586254107, 51249884963, 50912628635, 50574481606, 50235440147, 49895500315,
  49554657960, 49212908639, 48870247912, 48526670810, 48182172085, 47836746192, 47490387273, 47143089133, 46794845226, 46445648622,
  46095491990, 45744367560, 45392267213, 45039182164, 44685103077, 44330020016, 43973922380, 43616798840, 43258637264, 42899424618,
  42539146906, 42177788911, 41815334107, 41451764451, 41087060113, 40721199152, 40354157025, 39985905990, 39616414213, 39245643451,
  38874272931, 38502305126, 38129735499, 37756559430, 37382772219, 37008369085, 36633432934, 36258032144, 35881985376, 35505302243,
  35127962466, 34749960545, 34371306267, 33991978544, 33611971582, 33231374499, 32850086101, 32468100208, 32085410544, 31702010672,
  31317894036, 30933053958, 30547500736, 30161210208, 29774175252, 29386388552, 28997860662, 28608565903, 28218496485, 27827663115,
  27436038856, 27043672901, 26650518391, 26256547071, 25861749935, 25466117705, 25069640885, 24672330585, 24274155893, 23875106529,
  23475171951, 23074341280, 22672625827, 22269991577, 21866426675, 21461918932, 21056490090, 20650110999, 20242716276, 19834346469,
  19424975106, 19014565072, 18603142226, 18190646408, 17777113042, 17362467732, 16946731680, 16529876094, 16111880152, 15692727943,
  15272395194, 14850856428, 14428092747, 14004080517, 13578795239, 13152213187, 12724302052, 12295057796, 11864425089, 11432372103,
  10998865278, 10563868881, 10127344717, 9689253007, 9249550195, 8808190856, 8365125651, 7920313134, 7473681441, 7025168773,
  6574708103, 6122225908, 5667641499, 5210866450, 4751802201, 4290343190, 3826358323, 3359706636, 2890226025, 2417726906,
  1941986757, 1462733918, 979636610, 492274368, 0]

private def eVec96 : List Nat :=
[0, 3560554, 7118929, 10675094, 14229016, 17780662, 21330001, 24876999, 28421625, 31963847,
  35503631, 39040947, 42575761, 46108043, 49637759, 53164879, 56689369, 60211198, 63730335, 67246747,
  70760403, 74271270, 77779318, 81284515, 84786829, 88286229, 91782683, 95276159, 98766627, 102254055,
  105738412, 109219666, 112697786, 116172742, 119644501, 123113034, 126578309, 130040295, 133498961, 136954276,
  140406210, 143854732, 147299811, 150741417, 154179518, 157614085, 161045087, 164472493, 167896273, 171316397,
  174732834, 178145555, 181554529, 184959726, 188361115, 191758668, 195152353, 198542142, 201928004, 205309909,
  208687828, 212061731, 215431588, 218797370, 222159047, 225516591, 228869971, 232219158, 235564122, 238904836,
  242241269, 245573392, 248901177, 252224594, 255543615, 258858210, 262168351, 265474008, 268775155, 272071760,
  275363797, 278651237, 281934050, 285212210, 288485687, 291754453, 295018480, 298277740, 301532204, 304781846,
  308026636, 311266547, 314501551, 317731621, 320956728, 324176845, 327391944, 330601998, 333806980, 337006862,
  340201616, 343391216, 346575635, 349754844, 352928818, 356097529, 359260950, 362419055, 365571816, 368719207,
  371861201, 374997772, 378128893, 381254538, 384374680, 387489293, 390598350, 393701827, 396799695, 399891930,
  402978506, 406059396, 409134575, 412204017, 415267696, 418325586, 421377663, 424423900, 427464273, 430498755,
  433527322, 436549949, 439566609, 442577279, 445581933, 448580547, 451573095, 454559552, 457539895, 460514098,
  463482137, 466443987, 469399624, 472349024, 475292163, 478229015, 481159558, 484083767, 487001618, 489913088,
  492818152, 495716786, 498608968, 501494673, 504373879, 507246560, 510112696, 512972261, 515825233, 518671588,
  521511304, 524344358, 527170727, 529990387, 532803317, 535609493, 538408894, 541201495, 543987276, 546766214,
  549538285, 552303470, 555061744, 557813086, 560557475, 563294888, 566025303, 568748699, 571465055, 574174347,
  576876556, 579571660, 582259637, 584940467, 587614127, 590280597, 592939857, 595591884, 598236658, 600874159,
  603504366, 606127258, 608742815, 611351016, 613951841, 616545270, 619131283, 621709859, 624280978, 626844621,
  629400767, 631949398, 634490493, 637024032, 639549996, 642068367, 644579123, 647082247, 649577719, 652065520,
  654545630, 657018032, 659482705, 661939632, 664388794, 666830172, 669263747, 671689502, 674107418, 676517476,
  678919659, 681313948, 683700325, 686078774, 688449274, 690811810, 693166364, 695512917, 697851453, 700181953,
  702504401, 704818780, 707125072, 709423261, 711713329, 713995259, 716269035, 718534641, 720792059, 723041272,
  725282266, 727515023, 729739526, 731955761, 734163710, 736363359, 738554690, 740737688, 742912338, 745078624,
  747236529, 749386040, 751527140, 753659815, 755784048, 757899825, 760007132, 762105952, 764196271, 766278075,
  768351349, 770416078, 772472248, 774519845, 776558854, 778589260, 780611051, 782624211, 784628728, 786624586,
  788611773, 790590275, 792560078, 794521168, 796473533, 798417159, 800352033, 802278142, 804195472, 806104012,
  808003747, 809894666, 811776755, 813650002, 815514395, 817369921, 819216568, 821054324, 822883177, 824703114,
  826514124, 828316195, 830109315, 831893473, 833668657, 835434855, 837192057, 838940250, 840679425, 842409569,
  844130672, 845842722, 847545710, 849239623, 850924453, 852600188, 854266817, 855924331, 857572718, 859211970,
  860842076, 862463026, 864074809, 865677417, 867270840, 868855067, 870430090, 871995899, 873552485, 875099838,
  876637949, 878166810, 879686411, 881196744, 882697800, 884189569, 885672045, 887145217, 888609078, 890063619,
  891508833, 892944710, 894371244, 895788425, 897196247, 898594702, 899983781, 901363478, 902733785, 904094695,
  905446200, 906788293, 908120967, 909444215, 910758030, 912062406, 913357335, 914642812, 915918829, 917185380,
  918442459, 919690060, 920928176, 922156802, 923375931, 924585558, 925785677, 926976282, 928157367, 929328928,
  930490958, 931643453, 932786407, 933919815, 935043672, 936157974, 937262714, 938357890, 939443496, 940519526,
  941585978, 942642847, 943690128, 944727817, 945755911, 946774404, 947783294, 948782576, 949772247, 950752304,
  951722742, 952683558, 953634749, 954576311, 955508242, 956430539, 957343198, 958246217, 959139593, 960023322,
  960897404, 961761835, 962616612, 963461734, 964297198, 965123002, 965939144, 966745622, 967542435, 968329580,
  969107056, 969874862, 970632995, 971381455, 972120240, 972849349, 973568781, 974278535, 974978611, 975669006,
  976349721, 977020754, 977682106, 978333776, 978975763, 979608068, 980230689, 980843628, 981446883, 982040456,
  982624346, 983198553, 983763079, 984317923, 984863086, 985398568, 985924371, 986440495, 986946941, 987443711,
  987930804, 988408224, 988875970, 989334044, 989782447, 990221182, 990650250, 991069653, 991479391, 991879469,
  992269886, 992650646, 993021751, 993383203, 993735004, 994077157, 994409665, 994732529, 995045754, 995349341,
  995643293, 995927614, 996202307, 996467375, 996722821, 996968648, 997204860, 997431461, 997648454, 997855843,
  998053632, 998241824, 998420424, 998589435, 998748863, 998898710, 999038982, 999169683, 999290817, 999402389,
  999504404, 999596867, 999679782, 999753154, 999816989, 999871291, 999916066, 999951319, 999977055, 999993281,
  1000000000, 999997221, 999984947, 999963185, 999931940, 999891219, 999841028, 999781373, 999712260, 999633696,
  999545687, 999448239, 999341360, 999225055, 999099332, 998964197, 998819658, 998665721, 998502394, 998329684,
  998147598, 997956143, 997755327, 997545157, 997325642, 997096788, 996858604, 996611098, 996354276, 996088149,
  995812723, 995528007, 995234008, 994930737, 994618200, 994296407, 993965366, 993625086, 993275576, 992916844,
  992548900, 992171752, 991785410, 991389883, 990985180, 990571311, 990148284, 989716111, 989274799, 988824359,
  988364801, 987896135, 987418369, 986931516, 986435584, 985930583, 985416525, 984893419, 984361276, 983820106,
  983269920, 982710728, 982142542, 981565372, 980979228, 980384123, 979780067, 979167070, 978545146, 977914303,
  977274555, 976625912, 975968386, 975301988, 974626731, 973942626, 973249684, 972547918, 971837339, 971117960,
  970389793, 969652850, 968907143, 968152685, 967389488, 966617564, 965836927, 965047588, 964249560, 963442857,
  962627491, 961803475, 960970822, 960129545, 959279658, 958421173, 957554104, 956678465, 955794268, 954901528,
  954000258, 953090471, 952172182, 951245404, 950310151, 949366437, 948414276, 947453683, 946484671, 945507255,
  944521449, 943527268, 942524726, 941513837, 940494616, 939467079, 938431239, 937387112, 936334712, 935274055,
  934205155, 933128028, 932042689, 930949153, 929847435, 928737552, 927619517, 926493348, 925359059, 924216667,
  923066186, 921907633, 920741024, 919566374, 918383700, 917193018, 915994344, 914787694, 913573084, 912350531,
  911120051, 909881661, 908635377, 907381216, 906119194, 904849328, 903571636, 902286133, 900992837, 899691765,
  898382934, 897066360, 895742062, 894410056, 893070359, 891722989, 890367964, 889005300, 887635016, 886257128,
  884871655, 883478614, 882078023, 880669899, 879254262, 877831127, 876400514, 874962440, 873516923, 872063982,
  870603635, 869135900, 867660795, 866178339, 864688550, 863191446, 861687047, 860175370, 858656435, 857130260,
  855596864, 854056266, 852508485, 850953539, 849391449, 847822232, 846245908, 844662497, 843072018, 841474490,
  839869932, 838258365, 836639807, 835014278, 833381799, 831742388, 830096065, 828442851, 826782765, 825115828,
  823442059, 821761478, 820074106, 818379963, 816679069, 814971444, 813257110, 811536085, 809808392, 808074049,
  806333079, 804585501, 802831336, 801070606, 799303330, 797529530, 795749226, 793962440, 792169192, 790369504,
  788563397, 786750891, 784932008, 783106769, 781275195, 779437308, 777593129, 775742679, 773885980, 772023053,
  770153919, 768278600, 766397118, 764509493, 762615749, 760715905, 758809985, 756898009, 754979999, 753055978,
  751125966, 749189985, 747248058, 745300206, 743346451, 741386815, 739421319, 737449986, 735472837, 733489894,
  731501180, 729506716, 727506524, 725500626, 723489045, 721471801, 719448918, 717420416, 715386319, 713346648,
  711301425, 709250673, 707194413, 705132670, 703065464, 700992820, 698914760, 696831307, 694742484, 692648314,
  690548822, 688444030, 686333961, 684218641, 682098091, 679972337, 677841401, 675705308, 673564082, 671417747,
  669266327, 667109845, 664948327, 662781797, 660610278, 658433796, 656252374, 654066037, 651874809, 649678715,
  647477780, 645272027, 643061481, 640846167, 638626110, 636401333, 634171861, 631937720, 629698932, 627455524,
  625207519, 622954942, 620697818, 618436170, 616170024, 613899404, 611624334, 609344839, 607060942, 604772670,
  602480045, 600183092, 597881835, 595576299, 593266507, 590952485, 588634255, 586311842, 583985270, 581654564,
  579319746, 576980841, 574637872, 572290864, 569939840, 567584824, 565225839, 562862909, 560496057, 558125307,
  555750682, 553372206, 550989901, 548603791, 546213899, 543820247, 541422860, 539021760, 536616969, 534208510,
  531796407, 529380681, 526961355, 524538452, 522111993, 519682002, 517248501, 514811511, 512371054, 509927153,
  507479830, 505029106, 502575003, 500117542, 497656746, 495192649, 492725285, 490254689, 487780893, 485303932,
  482823838, 480340645, 477854383, 475365086, 472872784, 470377510, 467879294, 465378167, 462874158, 460367299,
  457857619, 455345146, 452829911, 450311942, 447791268, 445267916, 442741915, 440213292, 437682074, 435148289,
  432611963, 430073123, 427531795, 424988005, 422441778, 419893140, 417342116, 414788731, 412233010, 409674976,
  407114654, 404552067, 401987240, 399420196, 396850957, 394279547, 391705988, 389130302, 386552512, 383972640,
  381390708, 378806736, 376220746, 373632759, 371042796, 368450878, 365857024, 363261255, 360663591, 358064052,
  355462657, 352859426, 350254377, 347647530, 345038903, 342428515, 339816385, 337202529, 334586967, 331969716,
  329350794, 326730218, 324108005, 321484173, 318858738, 316231716, 313603126, 310972982, 308341301, 305708099,
  303073392, 300437195, 297799525, 295160396, 292519823, 289877822, 287234408, 284589595, 281943398, 279295831,
  276646908, 273996644, 271345053, 268692148, 266037943, 263382452, 260725687, 258067664, 255408393, 252747889,
  250087385, 247426881, 244766377, 242105873, 239445369, 236784865, 234124361, 231463857, 228803353, 226142849,
  223482345, 220821841, 218161337, 215500833, 212840329, 210179825, 207519321, 204858817, 202198313, 199537809,
  196877305, 194216801, 191556297, 188895793, 186235289, 183574785, 180914281, 178253777, 175593273, 172932769,
  170272265, 167611761, 164951257, 162290753, 159630249, 156969745, 154309241, 151648737, 148988233, 146327729,
  143667225, 141006721, 138346217, 135685713, 133025209, 130364705, 127704201, 125043697, 122383193, 119722689,
  117062185, 114401681, 111741177, 109080673, 106420169, 103759665, 101099161, 98438657, 95778153, 93117649,
  90457145, 87796641, 85136137, 82475633, 79815129, 77154625, 74494121, 71833617, 69173113, 66512609,
  63852105, 61191601, 58531097, 55870593, 53210089, 50549585, 47889081, 45228577, 42568073, 39907569,
  37247065, 34586561, 31926057, 29265553, 26605049, 23944545, 21284040, 18623535, 15963030, 13302525,
  10642020, 7981515, 5321010, 2660505, 0]

private def u96 : List Nat :=
[0, 1404861752, 2808257987, 4210180406, 5610620172, 7009568453, 8407016946, 9802956548, 11197378960, 12590275614,
  13981637406, 15371456305, 16759723207, 18146430080, 19531567822, 20915128400, 22297102710, 23677482452, 25056259328, 26433424500,
  27808969670, 29182886001, 30555165462, 31925799485, 33294779503, 34662097215, 36027744053, 37391711450, 38753991374, 40114575257,
  41473454798, 42830621432, 44186066857, 45539783041, 46891761149, 48241993416, 49590471274, 50937186423, 52282130565, 53625295398,
  54966672891, 56306254743, 57644032655, 58979998595, 60314143993, 61646461087, 62976941576, 64305577160, 65632359807, 66957281486,
  68280333896, 69601509272, 70920799314, 72238195990, 73553691000, 74867276848, 76178944966, 77488687858, 78796497222, 80102365028,
  81406283510, 82708244636, 84008240373, 85306262959, 86602304359, 87896357078, 89188412817, 90478463810, 91766502024, 93052520232,
  94336510132, 95618463961, 96898374221, 98176232881, 99452032445, 100725764879, 101997422687, 103266997837, 104534483367, 105799870709,
  107063152903, 108324322184, 109583370520, 110840290950, 112095075441, 113347716496, 114598206620, 115846538314, 117092703815, 118336696162,
  119578507321, 120818130066, 122055556897, 123290780588, 124523793372, 125754588021, 126983157038, 128209493194, 129433589260, 130655437740,
  131875031138, 133092362491, 134307424570, 135520209612, 136730710922, 137938921003, 139144832628, 140348438834, 141549732124, 142748705539,
  143945351849, 145139664092, 146331635039, 147521257729, 148708524933, 149893429690, 151075964771, 152256123749, 153433898863, 154609283684,
  155782271251, 156952854336, 158121026245, 159286780016, 160450108689, 161611005303, 162769463432, 163925475846, 165079036120, 166230137024,
  167378772134, 168524934755, 169668617658, 170809814686, 171948518877, 173084723806, 174218422512, 175349608300, 176478275012, 177604415688,
  178728023901, 179849092959, 180967616435, 182083587904, 183197000940, 184307848581, 185416124937, 186521823315, 187624937289, 188725460701,
  189823386858, 190918709333, 192011422237, 193101518876, 194188993359, 195273838726, 196356049621, 197435619083, 198512541222, 199586809612,
  200658418364, 201727361318, 202793632317, 203857224936, 204918133550, 205976351736, 207031873869, 208084693257, 209134804546, 210182201576,
  211226877923, 212268828498, 213308046609, 214344526632, 215378262946, 216409249392, 217437480080, 218462949389, 219485651694, 220505580571,
  221522730931, 222537096885, 223548672543, 224557452549, 225563430746, 226566601778, 227566960293, 228564500130, 229559215936, 230551102355,
  231540153765, 232526364542, 233509729334, 234490242516, 235467898734, 236442692634, 237414618861, 238383671791, 239349846071, 240313136613,
  241273537794, 242231044796, 243185651995, 244137354037, 245086145834, 246032022568, 246974978349, 247915008624, 248852108039, 249786271507,
  250717493672, 251645769984, 252571094819, 253493463626, 254412871319, 255329312811, 256242783013, 257153277374, 258060790808, 258965318226,
  259866855079, 260765396278, 261660937005, 262553472975, 263442998566, 264329509761, 265213001742, 266093469421, 266970908516, 267845313937,
  268716681403, 269585006360, 270450283989, 271312510008, 272171679595, 273027788202, 273880831542, 274730805333, 275577704754, 276421525254,
  277262263086, 278099913428, 278934471732, 279765934247, 280594296154, 281419553705, 282241702081, 283060737265, 283876655241, 284689451726,
  285499122169, 286305663087, 287109069931, 287909338950, 288706465595, 289500446115, 290291276764, 291078952989, 291863471042, 292644827174,
  293423017370, 294198037614, 294969884157, 295738553252, 296504040880, 297266343027, 298025456480, 298781376954, 299534101238, 300283625046,
  301029945166, 301773057850, 302512959350, 303249645916, 303983114337, 304713360863, 305440382014, 306164174310, 306884734002, 307602058145,
  308316142723, 309026984791, 309734580600, 310438926937, 311140020590, 311837858079, 312532436190, 313223751710, 313911801427, 314596581859,
  315278090062, 315956322822, 316631276927, 317302949433, 317971337125, 318636436792, 319298245754, 319956760533, 320611978718, 321263896830,
  321912512189, 322557821583, 323199822604, 323838511770, 324473886939, 325105944899, 325734682704, 326360097944, 326982187407, 327600948951,
  328216379631, 328828476769, 329437237420, 330042659443, 330644740158, 331243476624, 331838866695, 332430907696, 333019597216, 333604932578,
  334186911374, 334765531459, 335340790157, 335912685328, 336481214560, 337046375175, 337608165569, 338166582794, 338721624979, 339273289712,
  339821575120, 340366478524, 340907998319, 341446131827, 341980877442, 342512233022, 343040196156, 343564765239, 344085938128, 344603712949,
  345118087561, 345629060089, 346136628659, 346640791397, 347141546428, 347638892146, 348132826411, 348623347880, 349110454415, 349594144408,
  350074416252, 350551268342, 351024698802, 351494706294, 351961288945, 352424445415, 352884174098, 353340473387, 353793341677, 354242777895,
  354688780169, 355131347427, 355570478062, 356006170736, 356438424111, 356867237115, 357292607874, 357714535854, 358133019446, 358548057046,
  358959648117, 359367791322, 359772485321, 360173729043, 360571521686, 360965861642, 361356748377, 361744180552, 362128157364, 362508678009,
  362885741149, 363259345982, 363629491703, 363996177241, 364359402062, 364719165362, 365075466070, 365428303650, 365777677301, 366123585950,
  366466029598, 366805007173, 367140517873, 367472561429, 367801137039, 368126244167, 368447882278, 368766050835, 369080749572, 369391977684,
  369699734905, 370004020965, 370304835063, 370602177197, 370896046833, 371186443702, 371473367537, 371756818069, 372036795300, 372313298425,
  372586327711, 372855882624, 373121963431, 373384569863, 373643701654, 373899359070, 374151541575, 374400249707, 374645482928, 374887241775,
  375125525978, 375360335539, 375591670992, 375819532070, 376043919040, 376264831902, 376482271191, 376696236908, 376906729319, 377113748960,
  377317295564, 377517370202, 377713972606, 377907103310, 378096762584, 378282951229, 378465669515, 378644917976, 378820696612, 378993006763,
  379161848161, 379327221877, 379489128447, 379647568405, 379802542289, 379954050900, 380102095044, 380246674987, 380387792069, 380525446559,
  380659639259, 380790371241, 380917643308, 381041456264, 381161810914, 381278708060, 381392148772, 381502134125, 381608664920, 381711742229,
  381811367124, 381907540408, 382000263419, 382089536963, 382175362645, 382257741001, 382336673638, 382412161627, 382484206039, 382552808214,
  382617969489, 382679691204, 382737974430, 382792820505, 382844231036, 382892207094, 382936750285, 382977861947, 383015543419, 383049796574,
  383080622215, 383108022753, 383131998989, 383152552797, 383169685515, 383183399017, 383193694908, 383200574796, 383204040283, 383204093245,
  383200735288, 383193968017, 383183793571, 383170213291, 383153229317, 383132843254, 383109057243, 383081872892, 383051292338, 383017317458,
  382979950123, 382939192207, 382895045852, 382847512930, 382796595852, 382742296222, 382684616450, 382623558677, 382559124509, 382491316891,
  382420137429, 382345588532, 382267672075, 382186391002, 382101746920, 382013742507, 381922379904, 381827661521, 381729589769, 381628166791,
  381523395263, 381415277330, 381303815668, 381189012690, 381070870805, 380949392693, 380824580496, 380696437430, 380564965369, 380430167261,
  380292045783, 380150603618, 380005842907, 379857767134, 379706378443, 379551679513, 379393673561, 379232362997, 379067750769, 378899839557,
  378728632309, 378554131703, 378376340957, 378195262748, 378010899758, 377823255469, 377632332559, 377438133709, 377240662668, 377039921580,
  376835914194, 376628643187, 376418111774, 376204322901, 375987280046, 375766986155, 375543444172, 375316657577, 375086629313, 374853362858,
  374616861424, 374377128221, 374134166457, 373887979612, 373638570893, 373385943511, 373130101209, 372871046927, 372608784143, 372343316600,
  372074647506, 371802780335, 371527718565, 371249465671, 370968025395, 370683400946, 370395596067, 370104614500, 369810459455, 369513134943,
  369212644438, 368908991418, 368602179895, 368292213345, 367979095512, 367662830142, 367343420980, 367020872038, 366695186797, 366366369269,
  366034423202, 365699352611, 365361161242, 365019852845, 364675431437, 364327901302, 363977265922, 363623529583, 363266696037, 362906769570,
  362543753934, 362177653418, 361808472043, 361436213830, 361060882801, 360682483517, 360301019462, 359916495465, 359528915284, 359138283477,
  358744603803, 358347880824, 357948118833, 357545321857, 357139494459, 356730640935, 356318765580, 355903872690, 355485966560, 355065051756,
  354641132573, 354214213574, 353784299057, 353351393584, 352915501454, 352476627228, 352034775738, 351589951010, 351142157874, 350691400892,
  350237684625, 349781013362, 349321392200, 348858825428, 348393317600, 347924873539, 347453498066, 346979195463, 346501970815, 346021828399,
  345538773296, 345052810046, 344563943455, 344072178056, 343577519185, 343079970831, 342579538323, 342076226184, 341570039200, 341060982425,
  340549060645, 340034278641, 339516641199, 338996153369, 338472819934, 337946645679, 337417635924, 336885795186, 336351128788, 335813641518,
  335273338435, 334730224597, 334184305066, 333635584639, 333084068916, 332529762431, 331972670523, 331412798533, 330850151537, 330284734616,
  329716552849, 329145611860, 328571916467, 327995472031, 327416284180, 326834357744, 326249698091, 325662310861, 325072201159, 324479374631,
  323883836390, 323285591819, 322684646573, 322081006039, 321474675612, 320865660684, 320253967189, 319639599991, 319022565295, 318402867968,
  317780514221, 317155509194, 316527858564, 315897568279, 315264643483, 314629090124, 313990913618, 313350119915, 312706714432, 312060703121,
  311412091664, 310760885477, 310107090512, 309450712449, 308791756971, 308130230024, 307466137286, 306799484433, 306130277404, 305458521871,
  304784223499, 304107388220, 303428021959, 302746130104, 302061719106, 301374794074, 300685361448, 299993426592, 299298995396, 298602074012,
  297902667779, 297200782563, 296496424489, 295789599133, 295080312330, 294368569903, 293654377391, 292937740858, 292218665816, 291497158028,
  290773223510, 290046867721, 289318096369, 288586915140, 287853329965, 287117345946, 286378969231, 285638204865, 284895058933, 284149536680,
  283401643659, 282651385727, 281898768241, 281143797670, 280386479175, 279626819287, 278864823781, 278100498742, 277333850287, 276564884559,
  275793608260, 275020027316, 274244147943, 273465977184, 272685520762, 271902785769, 271117778246, 270330505053, 269540972800, 268749188109,
  267955157618, 267158887712, 266360385590, 265559657929, 264756711147, 263951552474, 263144188347, 262334625745, 261522871385, 260708932258,
  259892815360, 259074527161, 258254074668, 257431464890, 256606704833, 255779800970, 254950760304, 254119590104, 253286296566, 252450887215,
  251613368501, 250773747401, 249932030886, 249088225379, 248242338098, 247394375710, 246544344877, 245692252510, 244838104968, 243981909668,
  243123672666, 242263400804, 241401100637, 240536778965, 239670442030, 238802096852, 237931749356, 237059406240, 236185073910, 235308759006,
  234430467334, 233550205468, 232667979414, 231783795674, 230897660176, 230009579074, 229119558212, 228227603658, 227333721166, 226437916705,
  225540195925, 224640564685, 223739028254, 222835592372, 221930262447, 221023043552, 220113941489, 219202961180, 218290107471, 217375385383,
  216458800118, 215540355975, 214620057684, 213697909863, 212773916478, 211848082165, 210920410888, 209990906191, 209059571718, 208126411198,
  207191427889, 206254624554, 205316003964, 204375568322, 203433320006, 202489271452, 201543435087, 200595823525, 199646448494, 198695322445,
  197742456940, 196787864914, 195831558899, 194873550564, 193913850582, 192952470187, 191989419731, 191024709909, 190058350636, 189090352550,
  188120726390, 187149481543, 186176628115, 185202175325, 184226132575, 183248508644, 182269312765, 181288553722, 180306240036, 179322380405,
  178336982905, 177350055976, 176361607511, 175371645312, 174380177018, 173387210243, 172392752838, 171396812157, 170399395251, 169400508537,
  168400158871, 167398352469, 166395096201, 165390396077, 164384257732, 163376687231, 162367689993, 161357271562, 160345437395, 159332192567,
  158317542037, 157301490462, 156284042737, 155265202821, 154244975112, 153223363745, 152200371948, 151176003772, 150150262395, 149123151380,
  148094673271, 147064831124, 146033627185, 145001064044, 143967143621, 142931867881, 141895238552, 140857256402, 139817923057, 138777239125,
  137735205276, 136691821618, 135647088263, 134601005061, 133553571048, 132504784963, 131454646035, 130403151817, 129350300315, 128296088882,
  127240514472, 126183573331, 125125261891, 124065575115, 123004507684, 121942053946, 120878207316, 119812960212, 118746304520, 117678230953,
  116608729264, 115537788252, 114465395139, 113391535364, 112316192843, 111239349386, 110160983661, 109081072210, 107999585878, 106916490436,
  105832795236, 104748502751, 103663608445, 102578107696, 101491995805, 100405267991, 99318007161, 98230281691, 97141910243, 96052902431,
  94963237974, 93872911373, 92781932415, 91690280013, 90597948371, 89505026608, 88411413530, 87317102958, 86222088614, 85126364062,
  84029922746, 82932757989, 81834880087, 80736264879, 79636905244, 78536793864, 77435941294, 76334321855, 75231927758, 74128769708,
  73024820769, 71920130134, 70814650945, 69708354945, 68601233129, 67493276219, 66384474720, 65274839740, 64164340368, 63052966325,
  61940707067, 60827551716, 59713511583, 58598552654, 57482663072, 56365830649, 55248077127, 54129373357, 53009653954, 51888959467,
  50767263424, 49644528711, 48520781185, 47395960687, 46270102642, 45143132652, 44015071920, 42885891654, 41755571033, 40624094144,
  39491436715, 38357573269, 37222484909, 36086147999, 34948538041, 33809631309, 32669395495, 31527826559, 30384869172, 29240491507,
  28094660002, 26947338925, 25798490081, 24648073692, 23496046200, 22342362181, 21186972296, 20029835100, 18870878727, 17710041379,
  16547256029, 15382449155, 14215540066, 13046440337, 11875051409, 10701267718, 9524957903, 8345981269, 7164175710, 5979351644,
  4791286547, 3599708761, 2404286505, 1204599316, 0]

private def sStar125 : List Nat :=
[0, 378455361, 756171858, 1133149492, 1509388262, 1884888169, 2259649212, 2633671392, 3006954708, 3379499161,
  3751304750, 4122371476, 4492699338, 4862288336, 5231138471, 5599249742, 5966622150, 6333255694, 6699150375, 7064306192,
  7428723146, 7792401236, 8155340462, 8517540825, 8879002324, 9239724960, 9599708732, 9958953641, 10317459686, 10675226867,
  11032255185, 11388544639, 11744095230, 12098906957, 12452979820, 12806313820, 13158908956, 13510765229, 13861882638, 14212261183,
  14561900865, 14910801683, 15258963638, 15606386729, 15953070956, 16299016320, 16644222820, 16988690456, 17332419229, 17675409138,
  18017660184, 18359172366, 18699945684, 19039980139, 19379275730, 19717832458, 20055650322, 20392729322, 20729069459, 21064670732,
  21399533142, 21733656688, 22067041371, 22399687190, 22731594145, 23062762237, 23393191465, 23722881830, 24051833331, 24380045969,
  24707519743, 25034254654, 25360250701, 25685507885, 26010026205, 26333805662, 26656846255, 26979147985, 27300710852, 27621534855,
  27941619995, 28260966271, 28579573684, 28897442233, 29214571919, 29530962742, 29846614701, 30161527797, 30475702029, 30789137398,
  31101833904, 31413791546, 31725010325, 32035490241, 32345231293, 32654233482, 32962496808, 33270021270, 33576806869, 33882853604,
  34188161476, 34492730485, 34796560630, 35099651912, 35402004331, 35703617886, 36004492578, 36304628406, 36604025371, 36902683473,
  37200602711, 37497783086, 37794224597, 38089927245, 38384891029, 38679115950, 38972602007, 39265349201, 39557357531, 39848626998,
  40139157601, 40428949340, 40718002216, 41006316228, 41293891377, 41580727662, 41866825083, 42152183641, 42436803335, 42720684165,
  43003826131, 43286229234, 43567893473, 43848818848, 44129005359, 44408453006, 44687161789, 44965131709, 45242362765, 45518854957,
  45794608285, 46069622749, 46343898349, 46617435085, 46890232957, 47162291965, 47433612109, 47704193389, 47974035805, 48243139357,
  48511504045, 48779129869, 49046016829, 49312164925, 49577574157, 49842244525, 50106176030, 50369368671, 50631822448, 50893537361,
  51154513410, 51414750595, 51674248916, 51933008374, 52191028968, 52448310698, 52704853564, 52960657567, 53215722706, 53470048981,
  53723636393, 53976484941, 54228594626, 54479965447, 54730597405, 54980490500, 55229644731, 55478060099, 55725736604, 55972674246,
  56218873025, 56464332941, 56709053994, 56953036184, 57196279511, 57438783975, 57680549576, 57921576314, 58161864189, 58401413202,
  58640223352, 58878294639, 59115627064, 59352220626, 59588075326, 59823191163, 60057568137, 60291206249, 60524105498, 60756265885,
  60987687409, 61218370071, 61448313870, 61677518807, 61905984881, 62133712093, 62360700442, 62586949929, 62812460553, 63037232314,
  63261265213, 63484559249, 63707114422, 63928930732, 64150008179, 64370346763, 64589946484, 64808807342, 65026929337, 65244312469,
  65460956738, 65676862143, 65892028685, 66106456363, 66320145177, 66533095128, 66745306215, 66956778438, 67167511797, 67377506292,
  67586761922, 67795278688, 68003056590, 68210095627, 68416395799, 68621957107, 68826779550, 69030863128, 69234207841, 69436813688,
  69638680670, 69839808787, 70040198038, 70239848424, 70438759944, 70636932598, 70834366387, 71031061310, 71227017367, 71422234558,
  71616712883, 71810452342, 72003452935, 72195714662, 72387237523, 72578021518, 72768066647, 72957372910, 73145940307, 73333768838,
  73520858503, 73707209302, 73892821236, 74077694304, 74261828506, 74445223843, 74627880315, 74809797921, 74990976662, 75171416539,
  75351117551, 75530079698, 75708302981, 75885787400, 76062532955, 76238539646, 76413807474, 76588336439, 76762126541, 76935177780,
  77107490157, 77279063672, 77449898325, 77619994116, 77789351046, 77957969115, 78125848323, 78292988671, 78459390158, 78625052785,
  78789976553, 78954161461, 79117607510, 79280314700, 79442283032, 79603512505, 79764003120, 79923754877, 80082767776, 80241041817,
  80398577000, 80555373326, 80711430794, 80866749405, 81021329158, 81175170054, 81328272093, 81480635274, 81632259598, 81783145064,
  81933291672, 82082699422, 82231368314, 82379298348, 82526489524, 82672941841, 82818655299, 82963629898, 83107865637, 83251362516,
  83394120535, 83536139693, 83677419990, 83817961425, 83957763998, 84096827709, 84235152557, 84372738541, 84509585661, 84645693917,
  84781063307, 84915693832, 85049585490, 85182738282, 85315152206, 85446827262, 85577763449, 85707960767, 85837419215, 85966138793,
  86094119500, 86221361335, 86347864298, 86473628388, 86598653605, 86722939949, 86846487418, 86969296013, 87091365733, 87212696577,
  87333288545, 87453141637, 87572255853, 87690631192, 87808267654, 87925165239, 88041323946, 88156743776, 88271424728, 88385366803,
  88498570000, 88611034320, 88722759762, 88833746327, 88943994015, 89053502827, 89162272762, 89270303822, 89377596006, 89484149316,
  89589963751, 89695039313, 89799376002, 89902973819, 90005832765, 90107952841, 90209334048, 90309976387, 90409879859, 90509044465,
  90607470206, 90705157084, 90802105100, 90898314255, 90993784551, 91088515989, 91182508571, 91275762298, 91368277172, 91460053194,
  91551090366, 91641388690, 91730948167, 91819768799, 91907850588, 91995193535, 92081797642, 92167662910, 92252789341, 92337176937,
  92420825698, 92503735627, 92585906724, 92667338991, 92748032429, 92827987038, 92907202820, 92985679775, 93063417904, 93140417207,
  93216677684, 93292199335, 93366982160, 93441026158, 93514331329, 93586897673, 93658725188, 93729813873, 93800163727, 93869774749,
  93938646936, 94006780287, 94074174800, 94140830473, 94206747304, 94271925290, 94336364428, 94400064716, 94463026151, 94525248730,
  94586732450, 94647477307, 94707483299, 94766750422, 94825278673, 94883068048, 94940118544, 94996430158, 95052002886, 95106836724,
  95160931669, 95214287717, 95266904865, 95318783110, 95369922448, 95420322876, 95469984391, 95518906990, 95567090669, 95614535426,
  95661241258, 95707208163, 95752436138, 95796925181, 95840675290, 95883686463, 95925958699, 95967491996, 96008286352, 96048341767,
  96087658240, 96126235771, 96164074359, 96201174005, 96237534708, 96273156470, 96308039291, 96342183172, 96375588115, 96408254122,
  96440181194, 96471369334, 96501818545, 96531528830, 96560500192, 96588732634, 96616226161, 96642980777, 96668996486, 96694273293,
  96718811203, 96742610222, 96765670356, 96787991610, 96809573991, 96830417505, 96850522159, 96869887960, 96888514915, 96906403031,
  96923552317, 96939962780, 96955634428, 96970567269, 96984761312, 96998216565, 97010933036, 97022910734, 97034149668, 97044649846,
  97054411276, 97063433968, 97071717929, 97079263168, 97086069693, 97092137513, 97097466634, 97102057065, 97105908812, 97109021883,
  97111396284, 97113032021, 97113929099, 97114087523, 97113507298, 97112188427, 97110130913, 97107334758, 97103799963, 97099526528,
  97094514453, 97088763735, 97082274371, 97075046357, 97067079687, 97058374353, 97048930346, 97038747654, 97027826265, 97016166165,
  97003767337, 96990629763, 96976753424, 96962138301, 96946784372, 96930691615, 96913860008, 96896289528, 96877980152, 96858931856,
  96839144615, 96818618406, 96797353205, 96775348989, 96752605733, 96729123415, 96704902012, 96679941503, 96654241865, 96627803078,
  96600625123, 96572707980, 96544051631, 96514656060, 96484521250, 96453647186, 96422033855, 96389681245, 96356589345, 96322758144,
  96288187635, 96252877810, 96216828664, 96180040193, 96142512394, 96104245267, 96065238812, 96025493032, 95985007931, 95943783515,
  95901819792, 95859116770, 95815674460, 95771492875, 95726572029, 95680911938, 95634512620, 95587374093, 95539496378, 95490879497,
  95441523474, 95391428334, 95340594104, 95289020812, 95236708487, 95183657159, 95129866861, 95075337625, 95020069486, 94964062479,
  94907316640, 94849832006, 94791608616, 94732646508, 94672945723, 94612506300, 94551328280, 94489411705, 94426756617, 94363363057,
  94299231068, 94234360692, 94168751971, 94102404948, 94035319664, 93967496162, 93898934482, 93829634665, 93759596750, 93688820777,
  93617306783, 93545054805, 93472064879, 93398337038, 93323871315, 93248667741, 93172726345, 93096047153, 93018630189, 92940475475,
  92861583030, 92781952871, 92701585010, 92620479458, 92538636221, 92456055301, 92372736697, 92288680403, 92203886409, 92118354700,
  92032085256, 91945078052, 91857333056, 91768850232, 91679629535, 91589670916, 91498974317, 91407539673, 91315366911, 91222455951,
  91128806702, 91034419064, 90939292929, 90843428176, 90746824674, 90649482280, 90551400838, 90452580180, 90353020121, 90252720463,
  90151680990, 90049901469, 89947381647, 89844121290, 89740120189, 89635378150, 89529894998, 89423670574, 89316704738, 89208997368,
  89100548357, 88991357615, 88881425069, 88770750659, 88659334341, 88547176085, 88434275875, 88320633710, 88206249600, 88091123569,
  87975255652, 87858645896, 87741294360, 87623201114, 87504366237, 87384789820, 87264471962, 87143412772, 87021612368, 86899070876,
  86775788430, 86651765173, 86527001253, 86401496825, 86275252051, 86148267099, 86020542143, 85892077361, 85762872942, 85632929090,
  85502246011, 85370823915, 85238663013, 85105763518, 84972125646, 84837749612, 84702635633, 84566783931, 84430194728, 84292868245,
  84154804700, 84016004312, 83876467296, 83736193864, 83595184228, 83453438595, 83310957169, 83167740149, 83023787731, 82879100105,
  82733677457, 82587519967, 82440627809, 82293001154, 82144640166, 81995545002, 81845715810, 81695152729, 81543855889, 81391825412,
  81239061409, 81085563981, 80931333217, 80776369195, 80620671980, 80464241627, 80307078175, 80149181650, 79990552066, 79831189422,
  79671093699, 79510264863, 79348702864, 79186407633, 79023379084, 78859617110, 78695121587, 78529892368, 78363929287, 78197232154,
  78029800758, 77861634863, 77692734208, 77523098507, 77352727447, 77181620687, 77009777857, 76837198557, 76663882356, 76489828790,
  76315037363, 76139507541, 75963238755, 75786230395, 75608481811, 75429992311, 75250761158, 75070787568, 74890070708, 74708609694,
  74526403587, 74343451390, 74159752046, 73975304433, 73790107360, 73604159562, 73417459697, 73230006338, 73041797969, 72852832974,
  72663109631, 72472626101, 72281380415, 72089370460, 71896593958, 71703048445, 71508731231, 71313644530, 71117791262, 70921172931,
  70723791670, 70525649573, 70326748690, 70127091032, 69926678568, 69725513226, 69523596892, 69320931364, 69117518447, 68913359904,
  68708457456, 68502812784, 68296427526, 68089303229, 67881441449, 67672843699, 67463511451, 67253446135, 67042649086, 66831121649,
  66618865126, 66405880778, 66192169822, 65977733431, 65762572736, 65546688824, 65330082683, 65112755312, 64894707666, 64675940656,
  64456455148, 64236251962, 64015332575, 63793699001, 63571351784, 63348291543, 63124518729, 62900033746, 62674837072, 62448929013,
  62222309826, 61994980479, 61766941123, 61538191858, 61308732733, 61078563746, 60847684841, 60616095910, 60383796928, 60150787677,
  59917067883, 59682637218, 59447495438, 59211642098, 58975076692, 58737798806, 58499807812, 58261103482, 58021685214, 57781552185,
  57540703506, 57299138222, 57056855309, 56813853840, 56570132649, 56325690496, 56080526067, 55834637971, 55588024920, 55340685363,
  55092617666, 54843820112, 54594291171, 54344029092, 54093031615, 53841296823, 53588822602, 53335606558, 53081646523, 52826939865,
  52571484256, 52315276793, 52058314765, 51800595252, 51542115191, 51282871416, 51022860592, 50762079208, 50500523629, 50238190060,
  49975074541, 49711172953, 49446480952, 49180994196, 48914707936, 48647617205, 48379716809, 48111001308, 47841465001, 47571101914,
  47299905773, 47027869990, 46754987635, 46481251502, 46206653868, 45931186577, 45654841002, 45377607997, 45099477844, 44820440196,
  44540483998, 44259597441, 43977767761, 43694981168, 43411222686, 43126475943, 42840722916, 42553943553, 42266115310, 41977212459,
  41687204299, 41396701110, 41105793588, 40814307432, 40522322929, 40229837066, 39936846791, 39643349008, 39349340580, 39054818324,
  38759779015, 38464213477, 38168124298, 37871508109, 37574361494, 37276680985, 36978463063, 36679697965, 36380388264, 36080530278,
  35780120283, 35479154469, 35177622515, 34875526980, 34572863900, 34269629219, 33965818830, 33661428556, 33356454155, 33050891310,
  32744728707, 32437968820, 32130607110, 31822638958, 31514059664, 31204864447, 30895136213, 30584943340, 30274104490, 29962629275,
  29650497416, 29337703412, 29024257051, 28710137245, 28395338201, 28079949035, 27763868555, 27447090580, 27129608834, 26811416879,
  26492508160, 26172875999, 25852530695, 25531448084, 25209621045, 24887042262, 24563722290, 24239635448, 23914773947, 23589148495,
  23262732154, 22935574117, 22607627524, 22278864121, 21949274902, 21618850589, 21287581686, 20955479303, 20622512529, 20288671082,
  19953944422, 19618321668, 19281814132, 18944387800, 18606030815, 18266730989, 17926510064, 17585338890, 17243152084, 16899990194,
  16555826748, 16210624631, 15864409702, 15517121801, 15168796352, 14819358960, 14468830825, 14117183157, 13764395132, 13410450840,
  13055326008, 12698995159, 12341439395, 11982635082, 11622557721, 11261183587, 10898480369, 10534444031, 10169019242, 9802174173,
  9433875266, 9064086786, 8692770540, 8319886747, 7945391852, 7569240430, 7191383142, 6811778542, 6430354766, 6047050016,
  5661797263, 5274522985, 4885146493, 4493579361, 4099723029, 3703471935, 3304694986, 2903251216, 2498978523, 2091687321,
  1681155089, 1267110167, 849220776, 427066451, 0]

private def eVec125 : List Nat :=
[0, 3719964, 7436962, 11150960, 14861927, 18569827, 22274630, 25976300, 29674807, 33370117,
  37062196, 40751013, 44436535, 48118728, 51797561, 55473002, 59145016, 62813573, 66478640, 70140185,
  73798174, 77452577, 81103361, 84750495, 88393945, 92033681, 95669670, 99301881, 102930281, 106554840,
  110175526, 113792306, 117405150, 121014026, 124618904, 128219750, 131816535, 135409227, 138997795, 142582209,
  146162436, 149738446, 153310209, 156877693, 160440868, 163999703, 167554168, 171104232, 174649864, 178191034,
  181727713, 185259869, 188787473, 192310494, 195828902, 199342667, 202851760, 206356151, 209855809, 213350706,
  216840811, 220326094, 223806527, 227282080, 230752724, 234218429, 237679166, 241134906, 244585620, 248031278,
  251471853, 254907314, 258337634, 261762783, 265182733, 268597456, 272006922, 275411104, 278809972, 282203499,
  285591657, 288974417, 292351751, 295723632, 299090031, 302450921, 305806273, 309156060, 312500255, 315838830,
  319171757, 322499009, 325820559, 329136379, 332446442, 335750722, 339049191, 342341823, 345628589, 348909465,
  352184422, 355453434, 358716476, 361973519, 365224539, 368469508, 371708400, 374941190, 378167851, 381388356,
  384602681, 387810799, 391012685, 394208313, 397397657, 400580692, 403757392, 406927732, 410091687, 413249232,
  416400340, 419544988, 422683151, 425814803, 428939920, 432058476, 435170448, 438275811, 441374541, 444466612,
  447552001, 450630684, 453702636, 456767833, 459826252, 462877868, 465922658, 468960597, 471991663, 475015832,
  478033081, 481043385, 484046722, 487043068, 490032401, 493014697, 495989933, 498958087, 501919136, 504873056,
  507819826, 510759423, 513691825, 516617008, 519534952, 522445633, 525349029, 528245120, 531133882, 534015294,
  536889333, 539755980, 542615211, 545467006, 548311343, 551148200, 553977558, 556799393, 559613686, 562420415,
  565219560, 568011100, 570795014, 573571281, 576339882, 579100795, 581854000, 584599478, 587337207, 590067168,
  592789341, 595503707, 598210244, 600908934, 603599757, 606282694, 608957724, 611624830, 614283990, 616935187,
  619578402, 622213615, 624840807, 627459959, 630071054, 632674072, 635268995, 637855805, 640434482, 643005009,
  645567369, 648121542, 650667510, 653205257, 655734763, 658256012, 660768986, 663273668, 665770039, 668258083,
  670737783, 673209120, 675672080, 678126643, 680572794, 683010516, 685439792, 687860606, 690272941, 692676780,
  695072108, 697458909, 699837165, 702206862, 704567984, 706920513, 709264436, 711599736, 713926397, 716244405,
  718553744, 720854398, 723146353, 725429594, 727704105, 729969872, 732226880, 734475114, 736714560, 738945203,
  741167029, 743380024, 745584173, 747779463, 749965879, 752143407, 754312034, 756471745, 758622528, 760764369,
  762897255, 765021171, 767136105, 769242044, 771338975, 773426884, 775505759, 777575588, 779636357, 781688053,
  783730666, 785764181, 787788588, 789803873, 791810024, 793807031, 795794880, 797773560, 799743060, 801703367,
  803654471, 805596359, 807529021, 809452446, 811366622, 813271538, 815167183, 817053547, 818930619, 820798389,
  822656845, 824505977, 826345775, 828176229, 829997329, 831809065, 833611426, 835404403, 837187986, 838962166,
  840726932, 842482276, 844228189, 845964660, 847691681, 849409243, 851117336, 852815952, 854505083, 856184719,
  857854852, 859515473, 861166574, 862808147, 864440184, 866062676, 867675616, 869278995, 870872806, 872457042,
  874031694, 875596755, 877152218, 878698075, 880234319, 881760943, 883277941, 884785305, 886283028, 887771103,
  889249525, 890718286, 892177380, 893626801, 895066542, 896496598, 897916962, 899327628, 900728591, 902119845,
  903501384, 904873203, 906235296, 907587657, 908930282, 910263166, 911586303, 912899688, 914203317, 915497185,
  916781286, 918055617, 919320173, 920574950, 921819943, 923055148, 924280562, 925496179, 926701996, 927898010,
  929084217, 930260612, 931427194, 932583957, 933730899, 934868017, 935995307, 937112766, 938220392, 939318182,
  940406133, 941484242, 942552507, 943610925, 944659494, 945698212, 946727076, 947746085, 948755236, 949754528,
  950743959, 951723527, 952693230, 953653068, 954603038, 955543140, 956473372, 957393733, 958304222, 959204839,
  960095581, 960976450, 961847443, 962708561, 963559803, 964401168, 965232657, 966054269, 966866005, 967667863,
  968459845, 969241951, 970014180, 970776534, 971529012, 972271616, 973004346, 973727203, 974440188, 975143301,
  975836544, 976519918, 977193424, 977857064, 978510838, 979154749, 979788798, 980412987, 981027318, 981631792,
  982226411, 982811178, 983386095, 983951164, 984506387, 985051766, 985587306, 986113007, 986628872, 987134906,
  987631109, 988117486, 988594040, 989060773, 989517689, 989964791, 990402083, 990829568, 991247250, 991655132,
  992053219, 992441514, 992820022, 993188746, 993547690, 993896859, 994236258, 994565890, 994885760, 995195872,
  995496233, 995786845, 996067715, 996338847, 996600246, 996851917, 997093866, 997326098, 997548618, 997761433,
  997964547, 998157966, 998341696, 998515742, 998680112, 998834811, 998979844, 999115219, 999240942, 999357018,
  999463455, 999560260, 999647437, 999724996, 999792941, 999851281, 999900023, 999939172, 999968738, 999988726,
  999999144, 1000000000, 999991302, 999973056, 999945271, 999907955, 999861114, 999804758, 999738894, 999663531,
  999578677, 999484339, 999380527, 999267249, 999144513, 999012328, 998870703, 998719647, 998559168, 998389276,
  998209980, 998021288, 997823210, 997615756, 997398934, 997172754, 996937227, 996692360, 996438165, 996174650,
  995901826, 995619703, 995328291, 995027600, 994717639, 994398421, 994069953, 993732248, 993385316, 993029167,
  992663812, 992289261, 991905526, 991512618, 991110547, 990699324, 990278961, 989849468, 989410858, 988963140,
  988506328, 988040432, 987565464, 987081435, 986588357, 986086243, 985575103, 985054950, 984525796, 983987653,
  983440533, 982884448, 982319410, 981745433, 981162528, 980570707, 979969984, 979360371, 978741881, 978114527,
  977478321, 976833277, 976179407, 975516725, 974845244, 974164977, 973475938, 972778139, 972071595, 971356319,
  970632325, 969899627, 969158237, 968408171, 967649442, 966882065, 966106053, 965321420, 964528181, 963726351,
  962915943, 962096972, 961269454, 960433402, 959588831, 958735756, 957874192, 957004154, 956125657, 955238716,
  954343346, 953439563, 952527382, 951606818, 950677887, 949740605, 948794986, 947841048, 946878805, 945908273,
  944929468, 943942407, 942947105, 941943579, 940931844, 939911917, 938883814, 937847552, 936803148, 935750616,
  934689975, 933621241, 932544431, 931459560, 930366647, 929265709, 928156761, 927039821, 925914907, 924782035,
  923641223, 922492487, 921335846, 920171316, 918998915, 917818661, 916630571, 915434662, 914230953, 913019460,
  911800203, 910573198, 909338464, 908096017, 906845878, 905588062, 904322589, 903049477, 901768743, 900480406,
  899184485, 897880996, 896569960, 895251394, 893925316, 892591746, 891250701, 889902200, 888546262, 887182905,
  885812148, 884434010, 883048510, 881655665, 880255496, 878848021, 877433259, 876011228, 874581949, 873145438,
  871701717, 870250803, 868792717, 867327476, 865855100, 864375609, 862889021, 861395356, 859894632, 858386870,
  856872089, 855350307, 853821544, 852285821, 850743155, 849193568, 847637078, 846073707, 844503473, 842926398,
  841342501, 839751804, 838154326, 836550089, 834939113, 833321419, 831697028, 830065962, 828428240, 826783886,
  825132919, 823475362, 821811235, 820140561, 818463361, 816779657, 815089471, 813392824, 811689739, 809980238,
  808264341, 806542073, 804813454, 803078508, 801337256, 799589720, 797835924, 796075889, 794309638, 792537193,
  790758578, 788973814, 787182924, 785385931, 783582857, 781773726, 779958559, 778137380, 776310211, 774477076,
  772637996, 770792995, 768942096, 767085322, 765222694, 763354237, 761479974, 759599926, 757714117, 755822570,
  753925307, 752022352, 750113728, 748199457, 746279562, 744354067, 742422994, 740486365, 738544205, 736596535,
  734643378, 732684758, 730720698, 728751219, 726776345, 724796098, 722810502, 720819579, 718823352, 716821843,
  714815075, 712803071, 710785853, 708763444, 706735867, 704703143, 702665296, 700622349, 698574322, 696521239,
  694463123, 692399995, 690331878, 688258794, 686180765, 684097814, 682009963, 679917233, 677819647, 675717227,
  673609995, 671497973, 669381182, 667259646, 665133384, 663002420, 660866774, 658726470, 656581527, 654431968,
  652277815, 650119088, 647955810, 645788001, 643615683, 641438878, 639257606, 637071889, 634881747, 632687202,
  630488276, 628284988, 626077360, 623865412, 621649166, 619428642, 617203861, 614974857, 612741663, 610504314,
  608262842, 606017280, 603767662, 601514019, 599256384, 596994789, 594729265, 592459844, 590186557, 587909435,
  585628508, 583343808, 581055364, 578763206, 576467364, 574167867, 571864745, 569558027, 567247741, 564933916,
  562616580, 560295761, 557971488, 555643787, 553312687, 550978214, 548640396, 546299259, 543954830, 541607134,
  539256199, 536902050, 534544713, 532184213, 529820576, 527453826, 525083990, 522711090, 520335152, 517956201,
  515574260, 513189353, 510801504, 508410736, 506017073, 503620538, 501221154, 498818944, 496413930, 494006134,
  491595580, 489182289, 486766283, 484347583, 481926212, 479502190, 477075540, 474646281, 472214434, 469780022,
  467343063, 464903578, 462461588, 460017113, 457570172, 455120785, 452668972, 450214752, 447758144, 445299168,
  442837842, 440374186, 437908218, 435439956, 432969418, 430496624, 428021591, 425544336, 423064878, 420583235,
  418099423, 415613461, 413125364, 410635152, 408142839, 405648444, 403151982, 400653471, 398152927, 395650365,
  393145803, 390639256, 388130740, 385620271, 383107864, 380593535, 378077299, 375559172, 373039168, 370517303,
  367993592, 365468049, 362940689, 360411526, 357880576, 355347852, 352813368, 350277138, 347739178, 345199499,
  342658117, 340115044, 337570294, 335023881, 332475819, 329926119, 327374795, 324821861, 322267329, 319711212,
  317153523, 314595834, 312038145, 309480456, 306922767, 304365078, 301807389, 299249700, 296692011, 294134322,
  291576633, 289018944, 286461255, 283903566, 281345877, 278788188, 276230499, 273672810, 271115121, 268557432,
  265999743, 263442054, 260884365, 258326676, 255768987, 253211298, 250653609, 248095920, 245538231, 242980542,
  240422853, 237865164, 235307475, 232749786, 230192097, 227634408, 225076719, 222519030, 219961340, 217403650,
  214845960, 212288270, 209730580, 207172890, 204615200, 202057510, 199499820, 196942130, 194384440, 191826750,
  189269060, 186711370, 184153680, 181595990, 179038300, 176480610, 173922920, 171365230, 168807540, 166249850,
  163692160, 161134470, 158576780, 156019090, 153461400, 150903710, 148346020, 145788330, 143230640, 140672950,
  138115260, 135557570, 132999880, 130442190, 127884500, 125326810, 122769120, 120211430, 117653740, 115096050,
  112538360, 109980670, 107422980, 104865290, 102307600, 99749910, 97192220, 94634530, 92076840, 89519150,
  86961460, 84403770, 81846080, 79288390, 76730700, 74173010, 71615320, 69057630, 66499940, 63942250,
  61384560, 58826870, 56269180, 53711490, 51153800, 48596110, 46038420, 43480730, 40923040, 38365350,
  35807660, 33249970, 30692280, 28134590, 25576900, 23019210, 20461520, 17903830, 15346140, 12788450,
  10230760, 7673070, 5115380, 2557690, 0]

private def u125 : List Nat :=
[0, 378455832, 756172799, 1133150903, 1509390143, 1884890519, 2259652031, 2633674679, 3006958463, 3379503384,
  3751309440, 4122376633, 4492704961, 4862294425, 5231145025, 5599256761, 5966629634, 6333263642, 6699158787, 7064315067,
  7428732484, 7792411036, 8155350724, 8517551549, 8879013509, 9239736605, 9599720837, 9958966206, 10317472710, 10675240350,
  11032269126, 11388559038, 11744110086, 12098922269, 12452995588, 12806330044, 13158925635, 13510782363, 13861900226, 14212279224,
  14561919359, 14910820630, 15258983037, 15606406579, 15953091257, 16299037071, 16644244021, 16988712106, 17332441328, 17675431685,
  18017683178, 18359195807, 18699969572, 19040004472, 19379300509, 19717857681, 20055675989, 20392755433, 20729096012, 21064697728,
  21399560579, 21733684566, 22067069690, 22399715948, 22731623342, 23062791873, 23393221539, 23722912341, 24051864279, 24380077353,
  24707551562, 25034286908, 25360283389, 25685541006, 26010059759, 26333839648, 26656880672, 26979182833, 27300746130, 27621570562,
  27941656131, 28261002835, 28579610675, 28897479651, 29214609763, 29531001011, 29846653395, 30161566915, 30475741570, 30789177361,
  31101874289, 31413832352, 31725051551, 32035531887, 32345273358, 32654275965, 32962539708, 33270064587, 33576850602, 33882897752,
  34188206038, 34492775461, 34796606019, 35099697713, 35402050543, 35703664509, 36004539610, 36304675847, 36604073221, 36902731730,
  37200651375, 37497832156, 37794274072, 38089977124, 38384941312, 38679166636, 38972653095, 39265400690, 39557409420, 39848679287,
  40139210288, 40429002425, 40718055698, 41006370106, 41293945651, 41580782330, 41866880145, 42152239096, 42436859182, 42720740403,
  43003882760, 43286286252, 43567950880, 43848876643, 44129063541, 44408511574, 44687220742, 44965191047, 45242422486, 45518915061,
  45794668771, 46069683615, 46343959595, 46617496711, 46890294961, 47162354346, 47433674867, 47704256522, 47974099313, 48243203239,
  48511568299, 48779194495, 49046081826, 49312230293, 49577639894, 49842310630, 50106242502, 50369435510, 50631889652, 50893604930,
  51154581343, 51414818890, 51674317573, 51933077392, 52191098346, 52448380435, 52704923659, 52960728019, 53215793514, 53470120144,
  53723707910, 53976556811, 54228666849, 54480038021, 54730670329, 54980563774, 55229718353, 55478134068, 55725810920, 55972748907,
  56218948031, 56464408290, 56709129685, 56953112217, 57196355884, 57438860688, 57680626627, 57921653703, 58161941914, 58401491263,
  58640301747, 58878373368, 59115706125, 59352300018, 59588155049, 59823271215, 60057648517, 60291286957, 60524186532, 60756347244,
  60987769092, 61218452078, 61448396199, 61677601457, 61906067851, 62133795382, 62360784049, 62587033853, 62812544793, 63037316869,
  63261350081, 63484644430, 63707199915, 63929016535, 64150094292, 64370433184, 64590033213, 64808894377, 65027016677, 65244400113,
  65461044685, 65676950392, 65892117235, 66106545213, 66320234326, 66533184574, 66745395958, 66956868477, 67167602130, 67377596918,
  67586852840, 67795369897, 68003148089, 68210187415, 68416487875, 68622049470, 68826872198, 69030956061, 69234301057, 69436907186,
  69638774450, 69839902847, 70040292377, 70239943040, 70438854837, 70637027766, 70834461830, 71031157026, 71227113355, 71422330817,
  71616809412, 71810549140, 72003550000, 72195811994, 72387335120, 72578119379, 72768164771, 72957471296, 73146038954, 73333867745,
  73520957668, 73707308724, 73892920915, 74077794238, 74261928693, 74445324283, 74627981007, 74809898863, 74991077853, 75171517978,
  75351219237, 75530181630, 75708405157, 75885889820, 76062635617, 76238642549, 76413910617, 76588439820, 76762230160, 76935281635,
  77107594247, 77279167996, 77450002882, 77620098905, 77789456065, 77958074363, 78125953800, 78293094374, 78459496087, 78625158939,
  78790082930, 78954268060, 79117714330, 79280421740, 79442390290, 79603619980, 79764110812, 79923862783, 80082875896, 80241150150,
  80398685544, 80555482080, 80711539757, 80866858576, 81021438535, 81175279637, 81328381880, 81480745264, 81632369789, 81783255456,
  81933402263, 82082810211, 82231479300, 82379409529, 82526600900, 82673053410, 82818767060, 82963741849, 83107977778, 83251474845,
  83394233051, 83536252395, 83677532877, 83818074495, 83957877250, 84096941142, 84235266170, 84372852333, 84509699630, 84645808062,
  84781177627, 84915808325, 85049700156, 85182853119, 85315267213, 85446942437, 85577878792, 85708076276, 85837534889, 85966254630,
  86094235500, 86221477496, 86347980619, 86473744868, 86598770242, 86723056743, 86846604367, 86969413116, 87091482988, 87212813984,
  87333406102, 87453259342, 87572373706, 87690749191, 87808385799, 87925283527, 88041442377, 88156862348, 88271543441, 88385485654,
  88498688989, 88611153446, 88722879023, 88833865722, 88944113542, 89053622486, 89162392551, 89270423740, 89377716052, 89484269488,
  89590084048, 89695159734, 89799496546, 89903094484, 90005953550, 90108073745, 90209455070, 90310097526, 90410001113, 90509165833,
  90607591686, 90705278676, 90802226802, 90898436066, 90993906470, 91088638014, 91182630701, 91275884532, 91368399509, 91460175633,
  91551212905, 91641511328, 91731070902, 91819891631, 91907973515, 91995316556, 92081920756, 92167786115, 92252912636, 92337300321,
  92420949170, 92503859186, 92586030368, 92667462719, 92748156239, 92828110930, 92907326792, 92985803826, 93063542033, 93140541412,
  93216801965, 93292323690, 93367106587, 93441150657, 93514455898, 93587022311, 93658849894, 93729938645, 93800288565, 93869899651,
  93938771900, 94006905313, 94074299886, 94140955618, 94206872507, 94272050550, 94336489743, 94400190085, 94463151573, 94525374204,
  94586857974, 94647602880, 94707608920, 94766876090, 94825404386, 94883193805, 94940244344, 94996556000, 95052128768, 95106962646,
  95161057629, 95214413713, 95267030897, 95318909176, 95370048547, 95420449007, 95470110553, 95519033181, 95567216888, 95614661672,
  95661367530, 95707334459, 95752562458, 95797051523, 95840801652, 95883812845, 95926085099, 95967618414, 96008412785, 96048468215,
  96087784702, 96126362245, 96164200844, 96201300500, 96237661211, 96273282981, 96308165808, 96342309694, 96375714641, 96408380650,
  96440307723, 96471495863, 96501945073, 96531655356, 96560626715, 96588859152, 96616352673, 96643107282, 96669122982, 96694399780,
  96718937679, 96742736686, 96765796807, 96788118047, 96809700412, 96830543910, 96850648546, 96870014327, 96888641262, 96906529357,
  96923678620, 96940089059, 96955760682, 96970693497, 96984887512, 96998342737, 97011059178, 97023036845, 97034275747, 97044775891,
  97054537287, 97063559943, 97071843867, 97079389068, 97086195554, 97092263334, 97097592413, 97102182801, 97106034505, 97109147530,
  97111521885, 97113157575, 97114054604, 97114212979, 97113632703, 97112313780, 97110256213, 97107460003, 97103925153, 97099651661,
  97094639528, 97088888751, 97082399327, 97075171252, 97067204520, 97058499122, 97049055050, 97038872293, 97027950837, 97016290668,
  97003891771, 96990754127, 96976877716, 96962262521, 96946908518, 96930815686, 96913984003, 96896413446, 96878103992, 96859055616,
  96839268295, 96818742004, 96797476721, 96775472421, 96752729080, 96729246676, 96705025185, 96680064588, 96654364861, 96627925983,
  96600747937, 96572830701, 96544174258, 96514778592, 96484643686, 96453769525, 96422156096, 96389803387, 96356711386, 96322880084,
  96288309472, 96252999544, 96216950293, 96180161716, 96142633810, 96104366575, 96065360011, 96025614121, 95985128909, 95943904381,
  95901940545, 95859237408, 95815794983, 95771613281, 95726692318, 95681032108, 95634632671, 95587494023, 95539616186, 95490999182,
  95441643035, 95391547771, 95340713415, 95289139996, 95236827543, 95183776086, 95129985658, 95075456290, 95020188019, 94964180879,
  94907434906, 94849950137, 94791726610, 94732764365, 94673063442, 94612623880, 94551445719, 94489529003, 94426873773, 94363480069,
  94299347936, 94234477415, 94168868547, 94102521377, 94035435945, 93967612293, 93899050463, 93829750495, 93759712427, 93688936301,
  93617422153, 93545170019, 93472179937, 93398451939, 93323986058, 93248782325, 93172840769, 93096161415, 93018744289, 92940589412,
  92861696803, 92782066479, 92701698453, 92620592734, 92538749329, 92456168240, 92372849467, 92288793002, 92203998836, 92118466955,
  92032197337, 91945189959, 91857444788, 91768961788, 91679740913, 91589782116, 91499085338, 91407650514, 91315477571, 91222566430,
  91128916998, 91034529176, 90939402857, 90843537919, 90746934230, 90649591649, 90551510019, 90452689172, 90353128923, 90252829074,
  90151789410, 90050009696, 89947489681, 89844229129, 89740227833, 89635485598, 89530002249, 89423777627, 89316811593, 89209104023,
  89100654812, 88991463868, 88881531120, 88770856507, 88659439986, 88547281525, 88434381109, 88320738738, 88206354421, 88091228182,
  87975360056, 87858750090, 87741398343, 87623304886, 87504469797, 87384893167, 87264575095, 87143515690, 87021715071, 86899173362,
  86775890699, 86651867224, 86527103086, 86401598438, 86275353444, 86148368271, 86020643093, 85892178088, 85762973446, 85633029369,
  85502346065, 85370923744, 85238762615, 85105862893, 84972224792, 84837848530, 84702734321, 84566882388, 84430292954, 84292966239,
  84154902462, 84016101840, 83876564590, 83736290923, 83595281051, 83453535182, 83311053519, 83167836261, 83023883604, 82879195739,
  82733772851, 82587615120, 82440722721, 82293095823, 82144734593, 81995639185, 81845809749, 81695246422, 81543949337, 81391918613,
  81239154363, 81085656687, 80931425675, 80776461404, 80620763939, 80464333335, 80307169632, 80149272855, 79990643018, 79831280121,
  79671184144, 79510355054, 79348792800, 79186497313, 79023468507, 78859706276, 78695210495, 78529981018, 78364017677, 78197320285,
  78029888628, 77861722472, 77692821556, 77523185592, 77352814269, 77181707246, 77009864152, 76837284587, 76663968120, 76489914288,
  76315122595, 76139592505, 75963323452, 75786314823, 75608565970, 75430076201, 75250844777, 75070870917, 74890153785, 74708692499,
  74526486120, 74343533649, 74159834032, 73975386144, 73790188797, 73604240723, 73417540582, 73230086947, 73041878300, 72852913028,
  72663189407, 72472705598, 72281459632, 72089449398, 71896672615, 71703126821, 71508809326, 71313722343, 71117868792, 70921250178,
  70723868633, 70525726252, 70326825085, 70127167141, 69926754392, 69725588764, 69523672143, 69321006328, 69117593123, 68913434292,
  68708531555, 68502886594, 68296501047, 68089376460, 67881514389, 67672916348, 67463583809, 67253518201, 67042720860, 66831193130,
  66618936314, 66405951672, 66192240422, 65977803737, 65762642747, 65546758539, 65330152102, 65112824435, 64894776493, 64676009186,
  64456523380, 64236319896, 64015400211, 63793766338, 63571418822, 63348358282, 63124585168, 62900099885, 62674902910, 62448994550,
  62222375062, 61995045413, 61767005755, 61538256187, 61308796759, 61078627469, 60847748261, 60616159026, 60383859739, 60150850184,
  59917130085, 59682699114, 59447557029, 59211703383, 58975137670, 58737859477, 58499868176, 58261163539, 58021744963, 57781611626,
  57540762639, 57299197046, 57056913824, 56813912046, 56570190545, 56325748082, 56080583343, 55834694937, 55588081575, 55340741707,
  55092673698, 54843875833, 54594346580, 54344084188, 54093086399, 53841351294, 53588876760, 53335660402, 53081700053, 52826993081,
  52571537158, 52315329381, 52058367038, 51800647210, 51542166833, 51282922743, 51022911603, 50762129903, 50500574007, 50238240122,
  49975124286, 49711222381, 49446530062, 49181042989, 48914756411, 48647665362, 48379764647, 48111048828, 47841512202, 47571148796,
  47299952335, 47027916233, 46755033558, 46481297105, 46206699151, 45931231539, 45654885644, 45377652318, 45099521844, 44820483874,
  44540527355, 44259640476, 43977810474, 43695023559, 43411264754, 43126517689, 42840764339, 42553984653, 42266156087, 41977252912,
  41687244429, 41396740916, 41105833070, 40814346591, 40522361764, 40229875578, 39936884979, 39643386872, 39349378121, 39054855541,
  38759815908, 38464250047, 38168160544, 37871544032, 37574397093, 37276716260, 36978498015, 36679732593, 36380422568, 36080564259,
  35780153940, 35479187803, 35177655525, 34875559666, 34572896263, 34269661258, 33965850545, 33661459948, 33356485223, 33050922055,
  32744759128, 32437998917, 32130636884, 31822668408, 31514088790, 31204893250, 30895164692, 30584971496, 30274132322, 29962656783,
  29650524601, 29337730273, 29024283589, 28710163459, 28395364091, 28079974602, 27763893798, 27447115499, 27129633430, 26811441151,
  26492532109, 26172899624, 25852553996, 25531471062, 25209643699, 24887064592, 24563744297, 24239657131, 23914795307, 23589169531,
  23262752866, 22935594506, 22607647589, 22278883862, 21949294320, 21618869683, 21287600457, 20955497750, 20622530652, 20288688882,
  19953961898, 19618338820, 19281830961, 18944404305, 18606046997, 18266746847, 17926525598, 17585354101, 17243166971, 16900004757,
  16555840988, 16210638547, 15864423295, 15517135070, 15168809297, 14819371582, 14468843123, 14117195132, 13764406783, 13410462167,
  13055337012, 12699005839, 12341449751, 11982645115, 11622567430, 11261192973, 10898489431, 10534452769, 10169027657, 9802182264,
  9433883033, 9064094230, 8692777660, 8319893544, 7945398325, 7569246579, 7191388968, 6811784044, 6430359944, 6047054871,
  5661801794, 5274527193, 4885150377, 4493582921, 4099726266, 3703474848, 3304697575, 2903253482, 2498980465, 2091688940,
  1681156384, 1267111138, 849221424, 427066775, 0]

private def c5_mid : List Nat :=
[0, 311254273, 621905109, 931952474, 1241396335, 1550236658, 1858473410, 2166106557, 2473136067, 2779561906,
  3085384041, 3390602439, 3695217067, 3999227892, 4302634882, 4605438003, 4907637224, 5209232511, 5510223833, 5810611157,
  6110394451, 6409573682, 6708148819, 7006119830, 7303486682, 7600249344, 7896407784, 8191961971, 8486911873, 8781257458,
  9074998695, 9368135553, 9660668000, 9952596006, 10243919539, 10534638568, 10824753062, 11114262990, 11403168322, 11691469027,
  11979165074, 12266256432, 12552743072, 12838624963, 13123902074, 13408574375, 13692641836, 13976104427, 14258962119, 14541214881,
  14822862683, 15103905495, 15384343288, 15664176033, 15943403699, 16222026257, 16500043678, 16777455933, 17054262992, 17330464826,
  17606061407, 17881052705, 18155438691, 18429219336, 18702394612, 18974964490, 19246928941, 19518287937, 19789041450, 20059189451,
  20328731911, 20597668803, 20866000098, 21133725769, 21400845787, 21667360125, 21933268755, 22198571649, 22463268780, 22727360120,
  22990845641, 23253725317, 23515999120, 23777667023, 24038728998, 24299185019, 24559035059, 24818279091, 25076917088, 25334949024,
  25592374872, 25849194606, 26105408199, 26361015625, 26616016858, 26870411872, 27124200641, 27377383139, 27629959340, 27881929219,
  28133292750, 28384049907, 28634200665, 28883744999, 29132682884, 29381014295, 29628739207, 29875857595, 30122369434, 30368274699,
  30613573367, 30858265412, 31102350811, 31345829539, 31588701572, 31830966886, 32072625458, 32313677264, 32554122280, 32793960483,
  33033191849, 33271816355, 33509833978, 33747244695, 33984048483, 34220245320, 34455835182, 34690818048, 34925193895, 35158962700,
  35392124442, 35624679098, 35856626647, 36087967067, 36318700336, 36548826433, 36778345336, 37007257025, 37235561478, 37463258674,
  37690348592, 37916831212, 38142706513, 38367974474, 38592635076, 38816688298, 39040134120, 39262972522, 39485203484, 39706826987,
  39927843011, 40148251537, 40368052545, 40587246016, 40805831932, 41023810273, 41241181020, 41457944155, 41674099660, 41889647516,
  42104587705, 42318920208, 42532645008, 42745762086, 42958271425, 43170173007, 43381466815, 43592152831, 43802231037, 44011701417,
  44220563953, 44428818628, 44636465426, 44843504329, 45049935321, 45255758385, 45460973505, 45665580664, 45869579845, 46072971032,
  46275754209, 46477929360, 46679496469, 46880455519, 47080806495, 47280549380, 47479684159, 47678210816, 47876129335, 48073439700,
  48270141895, 48466235905, 48661721713, 48856599305, 49050868664, 49244529775, 49437582622, 49630027190, 49821863463, 50013091425,
  50203711061, 50393722355, 50583125292, 50771919856, 50960106032, 51147683805, 51334653159, 51521014078, 51706766548, 51891910553,
  52076446077, 52260373106, 52443691624, 52626401616, 52808503067, 52989995961, 53170880284, 53351156021, 53530823157, 53709881677,
  53888331566, 54066172809, 54243405392, 54420029300, 54596044518, 54771451032, 54946248828, 55120437891, 55294018207, 55466989763,
  55639352544, 55811106536, 55982251725, 56152788098, 56322715641, 56492034341, 56660744184, 56828845157, 56996337247, 57163220441,
  57329494726, 57495160090, 57660216520, 57824664004, 57988502530, 58151732085, 58314352658, 58476364237, 58637766810, 58798560366,
  58958744894, 59118320383, 59277286822, 59435644201, 59593392509, 59750531735, 59907061870, 60062982904, 60218294827, 60372997630,
  60527091304, 60680575839, 60833451227, 60985717460, 61137374529, 61288422426, 61438861143, 61588690672, 61737911006, 61886522138,
  62034524061, 62181916768, 62328700252, 62474874508, 62620439529, 62765395310, 62909741845, 63053479129, 63196607157, 63339125925,
  63481035427, 63622335660, 63763026619, 63903108301, 64042580702, 64181443819, 64319697649, 64457342189, 64594377437, 64730803390,
  64866620046, 65001827403, 65136425460, 65270414215, 65403793668, 65536563817, 65668724661, 65800276200, 65931218434, 66061551363,
  66191274987, 66320389306, 66448894320, 66576790031, 66704076439, 66830753545, 66956821351, 67082279858, 67207129067, 67331368981,
  67454999600, 67578020927, 67700432964, 67822235714, 67943429178, 68064013359, 68183988259, 68303353881, 68422110228, 68540257302,
  68657795105, 68774723641, 68891042912, 69006752921, 69121853670, 69236345162, 69350227400, 69463500386, 69576164122, 69688218611,
  69799663855, 69910499857, 70020726618, 70130344139, 70239352423, 70347751470, 70455541282, 70562721859, 70669293202, 70775255311,
  70880608186, 70985351826, 71089486231, 71193011398, 71295927326, 71398234013, 71499931456, 71601019651, 71701498594, 71801368280,
  71900628703, 71999279858, 72097321737, 72194754332, 72291577635, 72387791637, 72483396328, 72578391697, 72672777734, 72766554429,
  72859721769, 72952279744, 73044228341, 73135567548, 73226297353, 73316417743, 73405928706, 73494830230, 73583122302, 73670804910,
  73757878042, 73844341685, 73930195828, 74015440459, 74100075566, 74184101138, 74267517164, 74350323634, 74432520537, 74514107863,
  74595085603, 74675453748, 74755212290, 74834361220, 74912900531, 74990830216, 75068150269, 75144860684, 75220961456, 75296452580,
  75371334052, 75445605870, 75519268030, 75592320531, 75664763372, 75736596552, 75807820071, 75878433931, 75948438133, 76017832680,
  76086617575, 76154792822, 76222358426, 76289314393, 76355660730, 76421397443, 76486524541, 76551042033, 76614949929, 76678248239,
  76740936974, 76803016147, 76864485770, 76925345858, 76985596425, 77045237486, 77104269058, 77162691158, 77220503803, 77277707013,
  77334300806, 77390285203, 77445660225, 77500425893, 77554582230, 77608129259, 77661067004, 77713395489, 77765114740, 77816224782,
  77866725642, 77916617348, 77965899927, 78014573408, 78062637820, 78110093193, 78156939557, 78203176943, 78248805383, 78293824908,
  78338235552, 78382037347, 78425230327, 78467814525, 78509789976, 78551156715, 78591914776, 78632064195, 78671605008, 78710537250,
  78748860957, 78786576165, 78823682911, 78860181231, 78896071161, 78931352738, 78966025998, 79000090978, 79033547713, 79066396240,
  79098636594, 79130268812, 79161292928, 79191708978, 79221516996, 79250717016, 79279309072, 79307293197, 79334669424, 79361437784,
  79387598309, 79413151029, 79438095973, 79462433170, 79486162648, 79509284433, 79531798551, 79553705027, 79575003884, 79595695143,
  79615778825, 79635254949, 79654123533, 79672384592, 79690038141, 79707084192, 79723522755, 79739353839, 79754577451, 79769193595,
  79783202273, 79796603485, 79809397228, 79821583496, 79833162282, 79844133575, 79854497361, 79864253623, 79873402341, 79881943492,
  79889877048, 79897202980, 79903921253, 79910031828, 79915534664, 79920429713, 79924716924, 79928396241, 79931467603, 79933930944,
  79935786193, 79937033271, 79937672096, 79937702578, 79937124620, 79935938119, 79934142964, 79931739037, 79928726210, 79925104348,
  79920873304, 79916032942, 79910583136, 79904523774, 79897854752, 79890575974, 79882687353, 79874188810, 79865080274, 79855361682,
  79845032980, 79834094120, 79822545061, 79810385772, 79797616227, 79784236407, 79770246301, 79755645903, 79740435215, 79724614245,
  79708183007, 79691141521, 79673489812, 79655227913, 79636355860, 79616873698, 79596781477, 79576079250, 79554767077, 79532845022,
  79510313154, 79487171546, 79463420276, 79439059426, 79414089083, 79388509336, 79362320280, 79335522013, 79308114635, 79280098252,
  79251472973, 79222238909, 79192396175, 79161944889, 79130885171, 79099217144, 79066940936, 79034056676, 79000564493, 78966464521,
  78931756893, 78896441746, 78860519218, 78823989449, 78786852581, 78749108756, 78710758117, 78671800809, 78632236978, 78592066771,
  78551290335, 78509907817, 78467919365, 78425325127, 78382125252, 78338319888, 78293909183, 78248893284, 78203272339, 78157046494,
  78110215895, 78062780687, 78014741014, 77966097018, 77916848841, 77866996623, 77816540503, 77765480616, 77713817097, 77661550079,
  77608679696, 77555206084, 77501129376, 77446449704, 77391167195, 77335281973, 77278794158, 77221703867, 77164011213, 77105716307,
  77046819257, 76987320165, 76927219129, 76866516242, 76805211592, 76743305261, 76680797326, 76617687859, 76553976926, 76489664587,
  76424750897, 76359235903, 76293119646, 76226402161, 76159083476, 76091163614, 76022642590, 75953520413, 75883797082, 75813472589,
  75742546917, 75671020042, 75598891930, 75526162539, 75452831816, 75378899699, 75304366117, 75229230989, 75153494222, 75077155713,
  75000215350, 74922673008, 74844528551, 74765781830, 74686432684, 74606480940, 74525926410, 74444768895, 74363008180, 74280644037,
  74197676222, 74114104477, 74029928527, 73945148082, 73859762835, 73773772461, 73687176617, 73599974942, 73512167056, 73423752559,
  73334731030, 73245102028, 73154865089, 73064019727, 72972565432, 72880501669, 72787827876, 72694543465, 72600647820, 72506140296,
  72411020216, 72315286871, 72218939520, 72121977385, 72024399650, 71926205460, 71827393917, 71727964080, 71627914959, 71527245514,
  71425954651, 71324041216, 71221503992, 71118341691, 71014552950, 70910136319, 70805090254, 70699413099, 70593103066, 70486161594,
  70378590466, 70270391618, 70161566416, 70052116207, 69942042294, 69831345987, 69720028577, 69608091336, 69495535518, 69382362332,
  69268572993, 69154168700, 69039150630, 68923519944, 68807277755, 68690425132, 68572963179, 68454893034, 68336215709, 68216932167,
  68097043465, 67976550612, 67855454626, 67733756647, 67611457598, 67488558353, 67365059797, 67240962852, 67116268363, 66990977155,
  66865090035, 66738607789, 66611531185, 66483861000, 66355597992, 66226742870, 66097296320, 65967259042, 65836631715, 65705415061,
  65573609718, 65441216208, 65308235097, 65174666931, 65040512789, 64905772713, 64770447219, 64634536802, 64498041936, 64360963074,
  64223300649, 64085055070, 63946226727, 63806815952, 63666823090, 63526248465, 63385092379, 63243355111, 63101036917, 62958137995,
  62814658556, 62670598788, 62525958857, 62380738904, 62234939009, 62088559266, 61941599746, 61794060494, 61645941532, 61497242856,
  61347964437, 61198106221, 61047668087, 60896649930, 60745051618, 60592872993, 60440113869, 60286774035, 60132853769, 59978353754,
  59823273595, 59667612956, 59511371384, 59354548395, 59197143566, 59039156352, 58880586177, 58721432996, 58561696164, 58401375004,
  58240468806, 58078976827, 57916898287, 57754232374, 57590978340, 57427135298, 57262702325, 57097678461, 56932062812, 56765854338,
  56599051960, 56431654667, 56263661296, 56095070982, 55925882587, 55756094812, 55585706313, 55414715699, 55243121531, 55070922445,
  54898116900, 54724703305, 54550680015, 54376045331, 54200797630, 54024935098, 53848455861, 53671357985, 53493639675, 53315298973,
  53136333548, 52956741320, 52776520067, 52595667359, 52414180933, 52232058185, 52049296733, 51865893772, 51681846636, 51497152507,
  51311808458, 51125811485, 50939158460, 50751846121, 50563871113, 50375229962, 50185919068, 49995934713, 49805273008, 49613930064,
  49421901687, 49229183519, 49035771029, 48841659500, 48646844018, 48451319461, 48255080480, 48058121487, 47860436636, 47662019868,
  47462864735, 47262964460, 47062311908, 46860899551, 46658719426, 46455763093, 46252021576, 46047485325, 45842144069, 45635986759,
  45429001449, 45221175134, 45012493563, 44802940947, 44592499607, 44381149439, 44168866246, 43956193461, 43743190448, 43529884979,
  43316182633, 43102081607, 42887575812, 42672667673, 42457355331, 42241636906, 42025510497, 41808969797, 41592017257, 41374650916,
  41156868793, 40938668886, 40720044649, 40500989453, 40281510340, 40061614437, 39841281133, 39620503569, 39399298292, 39177658411,
  38955586465, 38733104143, 38510175670, 38286793902, 38062961331, 37838685384, 37613953856, 37388764317, 37163114299, 36937001324,
  36710422872, 36483381498, 36255874652, 36027894581, 35799438629, 35570509384, 35341104158, 35111230870, 34880876139, 34650020977,
  34418673324, 34186830295, 33954582584, 33721755887, 33488430487, 33254603369, 33020271478, 32785431715, 32550080939, 32314215965,
  32077833564, 31840924558, 31603491530, 31365531109, 31127039874, 30888014355, 30648451028, 30408340128, 30167684223, 29926479628,
  29684722614, 29442409368, 29199529565, 28956085760, 28712073984, 28467490178, 28222330229, 27976589957, 27730265114, 27483351380,
  27235837436, 26987725750, 26739011779, 26489690899, 26239758405, 25989209510, 25738127115, 25486579593, 25234385600, 24981554742,
  24728066734, 24473916071, 24219112533, 23963635026, 23707477749, 23450729814, 23193290020, 22935152180, 22676310011, 22416757068,
  22156486788, 21895492486, 21633784451, 21371338513, 21108147542, 20844204213, 20579519071, 20314066428, 20047838484, 19780845938,
  19513061842, 19244535378, 18975219677, 18705086472, 18434126747, 18162331212, 17889690358, 17616215283, 17341875063, 17066659403,
  16790557748, 16513559204, 16235675067, 15956871307, 15677136052, 15396457096, 15114856164, 14832304088, 14548735465, 14264190825,
  13978643673, 13692056873, 13404456262, 13115781656, 12826068454, 12535242234, 12243324170, 11950285441, 11656105194, 11360767487,
  11064248012, 10766521255, 10467568282, 10167365417, 9865888117, 9563112611, 9259006540, 8953565813, 8646735044, 8338482342,
  8028774083, 7717574461, 7404845204, 7090546447, 6774634542, 6457063960, 6137785251, 5816756842, 5493906729, 5169172956,
  4842488315, 4513779080, 4182964325, 3849955349, 3514653266, 3176952124, 2836720351, 2493816386, 2148077358, 1799312658,
  1447298334, 1091760576, 732364024, 368681050, 0]

private def c5_out : List Nat :=
[0, 307456753, 614314180, 920572280, 1226231051, 1531290493, 1835750604, 2139611382, 2442872826, 2745534935,
  3047597707, 3349061141, 3649925236, 3950189991, 4249855404, 4548921474, 4847388199, 5145255578, 5442523610, 5739192294,
  6035261628, 6330731612, 6625602243, 6919873521, 7213545444, 7506618012, 7799091222, 8090965074, 8382239566, 8672914698,
  8962990467, 9252466873, 9541343915, 9829621591, 10117299900, 10404378840, 10690858411, 10976738611, 11262019439, 11546700893,
  11830782973, 12114265677, 12397149004, 12679432952, 12961117521, 13242202709, 13522688514, 13802574936, 14081861973, 14360549624,
  14638637887, 14916126762, 15193016246, 15469306339, 15744997039, 16020088345, 16294580255, 16568472768, 16841765883, 17114459598,
  17386553912, 17658048824, 17928944332, 18199240435, 18468937131, 18738034419, 19006532297, 19274430764, 19541729819, 19808429460,
  20074529685, 20340030494, 20604931884, 20869233854, 21132936403, 21396039529, 21658543231, 21920447507, 22181752356, 22442457776,
  22702563765, 22962070322, 23220977446, 23479285135, 23736993388, 23994102203, 24250611578, 24506521512, 24761832003, 25016543050,
  25270654652, 25524166806, 25777079512, 26029392767, 26281106571, 26532220922, 26782735818, 27032651258, 27281967240, 27530683763,
  27778800825, 28026318425, 28273236562, 28519555234, 28765274439, 29010394176, 29254914444, 29498835242, 29742156568, 29984878420,
  30227000798, 30468523700, 30709447125, 30949771071, 31189495537, 31428620522, 31667146025, 31905072044, 32142398579, 32379125628,
  32615253190, 32850781264, 33085709849, 33320038944, 33553768548, 33786898659, 34019429277, 34251360401, 34482692030, 34713424163,
  34943556800, 35173089939, 35402023580, 35630357721, 35858092363, 36085227504, 36311763144, 36537699282, 36763035917, 36987773049,
  37211910678, 37435448803, 37658387423, 37880726538, 38102466148, 38323606252, 38544146850, 38764087941, 38983429526, 39202171604,
  39420314175, 39637857238, 39854800794, 40071144842, 40286889383, 40502034416, 40716579941, 40930525958, 41143872468, 41356619470,
  41568766964, 41780314951, 41991263430, 42201612402, 42411361867, 42620511825, 42829062276, 43037013220, 43244364658, 43451116589,
  43657269014, 43862821934, 44067775348, 44272129256, 44475883659, 44679038557, 44881593950, 45083549839, 45284906223, 45485663103,
  45685820479, 45885378350, 46084336717, 46282695580, 46480454939, 46677614794, 46874175144, 47070135989, 47265497329, 47460259164,
  47654421493, 47847984316, 48040947632, 48233311441, 48425075742, 48616240534, 48806805816, 48996771587, 49186137847, 49374904594,
  49563071827, 49750639545, 49937607746, 50123976429, 50309745592, 50494915234, 50679485354, 50863455949, 51046827018, 51229598559,
  51411770570, 51593343049, 51774315994, 51954689403, 52134463274, 52313637604, 52492212391, 52670187633, 52847563328, 53024339473,
  53200516065, 53376093102, 53551070582, 53725448502, 53899226859, 54072405651, 54244984876, 54416964530, 54588344611, 54759125116,
  54929306043, 55098887389, 55267869151, 55436251327, 55604033914, 55771216910, 55937800311, 56103784116, 56269168321, 56433952925,
  56598137924, 56761723317, 56924709101, 57087095274, 57248881833, 57410068776, 57570656101, 57730643806, 57890031889, 58048820348,
  58207009181, 58364598386, 58521587962, 58677977907, 58833768220, 58988958899, 59143549942, 59297541349, 59450933118, 59603725249,
  59755917740, 59907510591, 60058503801, 60208897369, 60358691295, 60507885579, 60656480221, 60804475220, 60951870577, 61098666291,
  61244862364, 61390458795, 61535455585, 61679852735, 61823650246, 61966848119, 62109446355, 62251444956, 62392843922, 62533643256,
  62673842959, 62813443034, 62952443482, 63090844305, 63228645506, 63365847087, 63502449051, 63638451401, 63773854140, 63908657271,
  64042860796, 64176464720, 64309469046, 64441873777, 64573678917, 64704884470, 64835490440, 64965496831, 65094903647, 65223710892,
  65351918571, 65479526688, 65606535248, 65732944256, 65858753716, 65983963634, 66108574014, 66232584861, 66355996180, 66478807977,
  66601020256, 66722633022, 66843646281, 66964060038, 67083874298, 67203089067, 67321704349, 67439720150, 67557136474, 67673953327,
  67790170714, 67905788640, 68020807109, 68135226126, 68249045696, 68362265823, 68474886512, 68586907767, 68698329592, 68809151990,
  68919374966, 69028998522, 69138022662, 69246447388, 69354272703, 69461498609, 69568125108, 69674152202, 69779579891, 69884408177,
  69988637059, 70092266538, 70195296612, 70297727281, 70399558542, 70500790393, 70601422831, 70701455853, 70800889454, 70899723628,
  70997958370, 71095593673, 71192629529, 71289065930, 71384902866, 71480140327, 71574778303, 71668816782, 71762255752, 71855095201,
  71947335116, 72038975484, 72130016292, 72220457526, 72310299172, 72399541216, 72488183643, 72576226439, 72663669590, 72750513080,
  72836756896, 72922401022, 73007445445, 73091890149, 73175735121, 73258980347, 73341625813, 73423671505, 73505117410, 73585963515,
  73666209807, 73745856274, 73824902904, 73903349685, 73981196607, 74058443658, 74135090829, 74211138109, 74286585490, 74361432963,
  74435680520, 74509328153, 74582375856, 74654823622, 74726671445, 74797919320, 74868567243, 74938615209, 75008063216, 75076911261,
  75145159343, 75212807460, 75279855612, 75346303799, 75412152022, 75477400282, 75542048583, 75606096927, 75669545318, 75732393761,
  75794642261, 75856290824, 75917339457, 75977788167, 76037636962, 76096885852, 76155534846, 76213583954, 76271033188, 76327882559,
  76384132079, 76439781762, 76494831621, 76549281671, 76603131927, 76656382405, 76709033121, 76761084092, 76812535336, 76863386871,
  76913638715, 76963290888, 77012343410, 77060796301, 77108649582, 77155903275, 77202557402, 77248611985, 77294067048, 77338922614,
  77383178706, 77426835349, 77469892568, 77512350388, 77554208834, 77595467931, 77636127706, 77676188184, 77715649392, 77754511356,
  77792774102, 77830437658, 77867502050, 77903967304, 77939833447, 77975100506, 78009768507, 78043837477, 78077307442, 78110178427,
  78142450458, 78174123561, 78205197761, 78235673082, 78265549548, 78294827183, 78323506010, 78351586051, 78379067328, 78405949862,
  78432233673, 78457918781, 78483005204, 78507492960, 78531382065, 78554672535, 78577364384, 78599457625, 78620952269, 78641848327,
  78662145808, 78681844719, 78700945067, 78719446855, 78737350085, 78754654759, 78771360874, 78787468428, 78802977414, 78817887825,
  78832199651, 78845912879, 78859027495, 78871543480, 78883460814, 78894779474, 78905499434, 78915620664, 78925143131, 78934066799,
  78942391629, 78950117577, 78957244597, 78963772637, 78969701641, 78975031550, 78979762299, 78983893820, 78987426038, 78990358873,
  78992692241, 78994426051, 78995560206, 78996094603, 78996029133, 78995363678, 78994098114, 78992232309, 78989766122, 78986699403,
  78983031993, 78978763741, 78973894508, 78968424167, 78962352600, 78955679696, 78948405354, 78940529481, 78932051991, 78922972806,
  78913291856, 78903009079, 78892124419, 78880637828, 78868549266, 78855858699, 78842566099, 78828671445, 78814174723, 78799075925,
  78783375049, 78767072098, 78750167082, 78732660016, 78714550922, 78695839827, 78676526763, 78656611769, 78636094886, 78614976162,
  78593255649, 78570933404, 78548009487, 78524483963, 78500356901, 78475628373, 78450298457, 78424367232, 78397834783, 78370701197,
  78342966565, 78314630980, 78285694540, 78256157345, 78226019497, 78195281101, 78163942267, 78132003105, 78099463727, 78066324247,
  78032584782, 77998245450, 77963306370, 77927767664, 77891629454, 77854891865, 77817555021, 77779619049, 77741084076, 77701950229,
  77662217637, 77621886429, 77580956733, 77539428679, 77497302397, 77454578016, 77411255664, 77367335470, 77322817563, 77277702069,
  77231989116, 77185678829, 77138771333, 77091266752, 77043165207, 76994466820, 76945171709, 76895279991, 76844791782, 76793707195,
  76742026344, 76689749347, 76636876317, 76583407366, 76529342602, 76474682130, 76419426050, 76363574460, 76307127453, 76250085121,
  76192447551, 76134214827, 76075387027, 76015964224, 75955946486, 75895333876, 75834126452, 75772324266, 75709927365, 75646935789,
  75583349572, 75519168743, 75454393323, 75389023327, 75323058764, 75256499637, 75189345941, 75121597665, 75053254790, 74984317287,
  74914785121, 74844658247, 74773936612, 74702620153, 74630708799, 74558202468, 74485101069, 74411404501, 74337112652, 74262225400,
  74186742612, 74110664145, 74033989843, 73956719537, 73878853048, 73800390181, 73721330731, 73641674478, 73561421188, 73480570613,
  73399122491, 73317076543, 73234432476, 73151189979, 73067348726, 72982908373, 72897868558, 72812228901, 72725989002, 72639148441,
  72551706779, 72463663555, 72375018287, 72285770469, 72195919571, 72105465039, 72014406293, 71922742725, 71830473701, 71737598555,
  71644116592, 71550027085, 71455329272, 71360022357, 71264105505, 71167577842, 71070438452, 70972686374, 70874320600, 70775340071,
  70675743673, 70575530235, 70474698520, 70373247222, 70271174959, 70168480262, 70065161568, 69961217204, 69856645362, 69751447450,
  69645625219, 69539180573, 69432114847, 69324429356, 69216125373, 69107204177, 68997667028, 68887515168, 68776749820, 68665372163,
  68553383383, 68440784648, 68327577107, 68213761890, 68099340081, 67984312721, 67868680883, 67752445679, 67635608090, 67518169053,
  67400129595, 67281490697, 67162253350, 67042418666, 66921987541, 66800960821, 66679339363, 66557124062, 66434315737, 66310915187,
  66186923191, 66062340509, 65937167883, 65811406063, 65685055782, 65558117722, 65430592545, 65302480925, 65173783515, 65044501012,
  64914634029, 64784183063, 64653148656, 64521531329, 64389332136, 64256551095, 64123188698, 63989245415, 63854721697, 63719617974,
  63583934654, 63447672123, 63310830748, 63173410837, 63035412713, 62896836677, 62757683007, 62617951960, 62477643770, 62336758612,
  62195296675, 62053258126, 61910643107, 61767451739, 61623684079, 61479340200, 61334420150, 61188923955, 61042851614, 60896203102,
  60748978370, 60601177343, 60452799879, 60303845853, 60154315112, 60004207477, 59853522743, 59702260677, 59550421539, 59398005991,
  59245013619, 59091444067, 58937296862, 58782571501, 58627267542, 58471384421, 58314921543, 58157878842, 58000255656, 57842051290,
  57683265014, 57523896067, 57363943651, 57203406934, 57042285151, 56880577398, 56718282733, 56555400177, 56391928819, 56227867602,
  56063215429, 55897971272, 55732133951, 55565702582, 55398676011, 55231052922, 55062831954, 54894011700, 54724590703, 54554567582,
  54383940781, 54212708691, 54040869652, 53868421948, 53695363940, 53521693798, 53347409633, 53172509493, 52996991568, 52820853886,
  52644094098, 52466710111, 52288699685, 52110060376, 51930789906, 51750885655, 51570345228, 51389165803, 51207344700, 51024879085,
  50841766017, 50658002479, 50473585327, 50288511284, 50102776982, 49916378932, 49729313520, 49541577014, 49353165511, 49164075108,
  48974301597, 48783840606, 48592687591, 48400837821, 48208286369, 48015028099, 47821057648, 47626369416, 47430957543, 47234815958,
  47037938198, 46840317475, 46641946640, 46442818153, 46242924038, 46042255841, 45840804575, 45638560677, 45435513863, 45231653073,
  45026966347, 44821440669, 44615061775, 44407813865, 44199679248, 43990637807, 43780665334, 43570303269, 43359610976, 43148616227,
  42937224600, 42725434293, 42513239218, 42300641799, 42087640177, 41874232471, 41660416782, 41446186802, 41231544982, 41016489361,
  40801017957, 40585128769, 40368815252, 40152070776, 39934902383, 39717317200, 39499294616, 39280827772, 39061933215, 38842604054,
  38622842828, 38402671226, 38182053473, 37960982425, 37739460574, 37517495347, 37295074539, 37072195720, 36848856422, 36625054167,
  36400786435, 36176055781, 35950859655, 35725190304, 35499045072, 35272426547, 35045332040, 34817769472, 34589725460, 34361181018,
  34132144084, 33902611775, 33672674783, 33442158805, 33211144125, 32979627727, 32747606556, 32515077513, 32282037457, 32048483203,
  31814411522, 31579813235, 31344690927, 31109041226, 30872860711, 30636145911, 30398893304, 30161093123, 29922747938, 29683854063,
  29444407768, 29204405242, 28963836159, 28722703073, 28481002017, 28238728930, 27995879700, 27752450148, 27508436025, 27263833011,
  27018629787, 26772828821, 26526425570, 26279415410, 26031793636, 25783555461, 25534783786, 25285546984, 25035663710, 24785143572,
  24533966284, 24282126340, 24029633521, 23776466733, 23522620176, 23268182960, 23013053886, 22757226766, 22500695317, 22243453094,
  21985493534, 21726809952, 21467412637, 21207277419, 20946397167, 20684764557, 20422390135, 20159248212, 19895330988, 19630649162,
  19365175785, 19098960041, 18831955060, 18564132575, 18295483569, 18025998753, 17755668619, 17484504264, 17212474764, 16939569824,
  16665778889, 16391091065, 16115517647, 15839024607, 15561600072, 15283231836, 15003941624, 14723700267, 14442442364, 14160208443,
  13876972011, 13592695931, 13307406040, 13021042154, 12733639671, 12445124171, 12155516827, 11864788818, 11572919290, 11279892302,
  10985683546, 10690267509, 10393625255, 10095733109, 9796566529, 9496101743, 9194306391, 8891176384, 8586656334, 8280714352,
  7973316812, 7664427910, 7354009372, 7042021334, 6728420148, 6413160286, 6096192297, 5777474608, 5456935215, 5134512162,
  4810138241, 4483739726, 4155235691, 3824537435, 3491546071, 3156155648, 2818234595, 2477641349, 2134213040, 1787759060,
  1438055455, 1084828417, 727742585, 366370331, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_52  : tailC_52_1024  = mkTailCRaw 1024  52  := by decide +kernel
private theorem h_tailC_96  : tailC_96_1024  = mkTailCRaw 1024  96  := by decide +kernel
private theorem h_tailC_125 : tailC_125_1024 = mkTailCRaw 1024  125 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel

private theorem h_init_eq : gsInitList180 1024 = s0Lit := by decide +kernel

-- Stage 1 (52 × 20): T_52(s0Lit) ≤ s0Lit in 1 zero-division pass!
private theorem h_fp_52 :
    checkFPBulk 52 51 1735644819 tailC_52_1024 972 0 s0Lit.tail (s0Lit.drop 52) = true := by
  decide +kernel

private theorem h_stage1_le :
    ∀ r ≤ 1024, (runPrimalTours 1024 52 1024 20 (gsInitList180 1024)).getD r 0 ≤ s0Lit.getD r 0 := by
  rw [h_init_eq]
  have h1 : ∀ r ≤ 1024, (gsPrimalTourEps 1024 52 1024 s0Lit).getD r 0 ≤ s0Lit.getD r 0 := by
    rw [gsPrimalTourEps_eq_raw (s_sub_b := 972) (b1 := 51) (cBulk := 33377784) (tailC := tailC_52_1024)
      (by decide) (by decide) rfl rfl (by decide) h_tailC_52]
    unfold gsTourRaw
    have htail_len : tailC_52_1024.length < 52 := by rw [h_tailC_52, mkTailCRaw_length 1024 52 (by decide)]; decide
    have hcons : (0 :: s0Lit.tail) = s0Lit := rfl
    have hres := gsBulkRaw_superFP 52 51 33377784 1735644819 tailC_52_1024
      (by decide) rfl rfl htail_len 972 0 0 [] [] s0Lit.tail (s0Lit.drop 52) (s0Lit.drop 52)
      rfl (fun r => by cases r <;> simp [List.getD]) (fun _ => le_refl _) h_fp_52
    rw [reverseAux_singleton, hcons] at hres
    exact fun r _ => hres r
  exact runPrimalTours_superFP_of_one (by decide) (by decide) (by decide) h1 20

-- Stage 2 (96 × 25): 1-pass exact-Nat Perron contraction s0Lit -> u96
private theorem h_fp_96 :
    checkFPBulk 96 95 4022421023 tailC_96_1024 928 0 sStar96.tail (sStar96.drop 96) = true := by
  decide +kernel

private theorem h_eig_96 :
    checkEigenBulk 96 90993565 91951392 1000000 tailC_96_1024 928 0 eVec96.tail (eVec96.drop 96) = true := by
  decide +kernel

private theorem h_init_96 :
    checkInitBound 1000000000 786207526767 s0Lit sStar96 eVec96 = true := by
  decide +kernel

private theorem h_pow_96 :
    786207526767 * 957827 ^ 25 ≤ 267740503203 * 1000000 ^ 25 := by
  decide +kernel

private theorem h_out_96 :
    checkOutBound 1000000000 267740503203 sStar96 eVec96 u96 = true := by
  decide +kernel

private theorem h_stage2_le :
    ∀ r ≤ 1024, (runPrimalTours 1024 96 1024 25 s0Lit).getD r 0 ≤ u96.getD r 0 := by
  have hfs : (0 :: sStar96.tail) = sStar96 := rfl
  have hes : (0 :: eVec96.tail) = eVec96 := rfl
  exact perron_stage_le (s := 1024) (b := 96) (epsP := 1024) (s_sub_b := 928) (b1 := 95)
    (cBulk := 41900218) (cTerm := 4022421023)
    (b1p := 90993565) (bp := 91951392) (p := 957827) (q := 1000000)
    (D := 1000000000) (A := 786207526767) (B := 267740503203) (t := 25)
    (tailC := tailC_96_1024) (f0 := 0) (e0 := 0) (fTail := sStar96.tail) (eTail := eVec96.tail)
    (S_in := s0Lit) (U := u96)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_96 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_96) (by rw [hes]; exact h_eig_96)
    (by rw [hfs, hes]; exact h_init_96) h_pow_96 (by rw [hfs, hes]; exact h_out_96)

-- Stage 3 (125 × 200): 1-pass exact-Nat Perron contraction u96 -> u125
private theorem h_fp_125 :
    checkFPBulk 125 124 5726192374 tailC_125_1024 899 0 sStar125.tail (sStar125.drop 125) = true := by
  decide +kernel

private theorem h_eig_125 :
    checkEigenBulk 125 115217452 116146625 1000000 tailC_125_1024 899 0 eVec125.tail (eVec125.drop 125) = true := by
  decide +kernel

private theorem h_init_125 :
    checkInitBound 1000000000 303998086164 u96 sStar125 eVec125 = true := by
  decide +kernel

private theorem h_pow_125 :
    303998086164 * 929173 ^ 200 ≤ 126529 * 1000000 ^ 200 := by
  decide +kernel

private theorem h_out_125 :
    checkOutBound 1000000000 126529 sStar125 eVec125 u125 = true := by
  decide +kernel

private theorem h_stage3_le :
    ∀ r ≤ 1024, (runPrimalTours 1024 125 1024 200 u96).getD r 0 ≤ u125.getD r 0 := by
  have hfs : (0 :: sStar125.tail) = sStar125 := rfl
  have hes : (0 :: eVec125.tail) = eVec125 := rfl
  exact perron_stage_le (s := 1024) (b := 125) (epsP := 1024) (s_sub_b := 899) (b1 := 124)
    (cBulk := 45809538) (cTerm := 5726192374)
    (b1p := 115217452) (bp := 116146625) (p := 929173) (q := 1000000)
    (D := 1000000000) (A := 303998086164) (B := 126529) (t := 200)
    (tailC := tailC_125_1024) (f0 := 0) (e0 := 0) (fTail := sStar125.tail) (eTail := eVec125.tail)
    (S_in := u96) (U := u125)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_125 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_125) (by rw [hes]; exact h_eig_125)
    (by rw [hfs, hes]; exact h_init_125) h_pow_125 (by rw [hfs, hes]; exact h_out_125)

-- Stage 4 (169 × 45 = 22 + 23) & 5-sweep 169-cone + factored closing value check
private theorem h_c5a : runPrimalTours 1024 169 44000 22 u125 = c5_mid := by
  rw [runPrimalTours_eq_raw (s_sub_b := 855) (b1 := 168) (cBulk := 50327158) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c5b : runPrimalTours 1024 169 44000 23 c5_mid = c5_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 855) (b1 := 168) (cBulk := 50327158) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c5_all : runPrimalTours 1024 169 44000 45 u125 = c5_out :=
  (congrArg (fun t => runPrimalTours 1024 169 44000 t u125) (show (45 : Nat) = 22 + 23 from rfl)).trans
    ((runPrimalTours_add 1024 169 44000 22 23 u125).trans
      ((congrArg (runPrimalTours 1024 169 44000 23) h_c5a).trans h_c5b))

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1024 w14OuterCone c5_out =
      gsConeStepRaw 172 169 168 50327158
        (gsConeStepRaw 341 169 168 50327158
          (gsConeStepRaw 510 169 168 50327158
            (gsConeStepRaw 679 169 168 50327158
              (gsConeStepRaw 848 169 168 50327158 c5_out)))) := by
  have hcone_eq : w14OuterCone =
      [⟨848, 169, 44000⟩, ⟨679, 169, 44000⟩, ⟨510, 169, 44000⟩, ⟨341, 169, 44000⟩, ⟨172, 169, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 168) (cBulk := 50327158) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 168) (cBulk := 50327158) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 168) (cBulk := 50327158) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 168) (cBulk := 50327158) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 168) (cBulk := 50327158) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1024 169 44000
      (gsConeStepRaw 172 169 168 50327158
        (gsConeStepRaw 341 169 168 50327158
          (gsConeStepRaw 510 169 168 50327158
            (gsConeStepRaw 679 169 168 50327158
              (gsConeStepRaw 848 169 168 50327158 c5_out))))) = 307358363 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1024 W14_D_FIN W14_EPS_172 (runCone 1024 w14OuterCone c5_out) = 307358363 := by
  rw [show W14_D_FIN = 169 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 307358363 D24 (95089910 * 95089910) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1024 w14OuterStages ≤ c5_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1024 1024 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide),
    ⟨⟨by decide, by decide⟩, Or.inr (by decide),
      ⟨⟨by decide, by decide⟩, Or.inr (by decide),
        ⟨⟨by decide, by decide⟩, Or.inr (by decide),
          ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1024 1024 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_c5out :
    ∀ r ≤ 1024, (gsSchedUQ24_180 1024 w14OuterStages).getD r 0 ≤ c5_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1024 w14OuterStages =
      runPrimalTours 1024 169 W14_EPS_172 45
        (runPrimalTours 1024 125 W14_EPS_PRE 200
          (runPrimalTours 1024 96 W14_EPS_PRE 25 (runPrimalTours 1024 52 W14_EPS_PRE 20 (gsInitList180 1024)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil,
        applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1024 w14OuterStages =
      runPrimalTours 1024 169 44000 45
        (runPrimalTours 1024 125 1024 200
          (runPrimalTours 1024 96 1024 25 (runPrimalTours 1024 52 1024 20 (gsInitList180 1024)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h12 : ∀ r ≤ 1024,
      (runPrimalTours 1024 96 1024 25 (runPrimalTours 1024 52 1024 20 (gsInitList180 1024))).getD r 0 ≤
        u96.getD r 0 := fun r hr =>
    Nat.le_trans (runPrimalTours_mono_same (by decide) (by decide) (by decide) 25 h_stage1_le r hr)
      (h_stage2_le r hr)
  have h123 : ∀ r ≤ 1024,
      (runPrimalTours 1024 125 1024 200
        (runPrimalTours 1024 96 1024 25 (runPrimalTours 1024 52 1024 20 (gsInitList180 1024)))).getD r 0 ≤
        u125.getD r 0 := fun r hr =>
    Nat.le_trans (runPrimalTours_mono_same (by decide) (by decide) (by decide) 200 h12 r hr)
      (h_stage3_le r hr)
  intro r hr
  rw [h0, ← h_c5_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 45 h123 r hr

theorem w14_hermite_dim1024_all_k :
    ∀ k, 2 ≤ k → k ≤ 1024 →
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
  have hS1024_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1024) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1024) (le_refl 1024)
      w14OuterCone_valid hS1024_0 h_sched_le_c5out
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1024) (le_refl 1024)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 307358363 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1024 W14_D_FIN W14_EPS_172
            (runCone 1024 w14OuterCone (gsSchedUQ24_180 1024 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1024 W14_D_FIN W14_EPS_172 (runCone 1024 w14OuterCone c5_out) := hmono_n
      _ = 307358363 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((307358363 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((95089910 * 95089910 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_dim1024_all_k

end HermiteSVP.W14.HermiteDim1024
