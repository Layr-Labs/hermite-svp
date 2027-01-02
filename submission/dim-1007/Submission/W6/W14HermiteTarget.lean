import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1007` Hermite Multiplier (`gamma = 76833487 / 10000 = 7683.348700`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x20 -> 171x4` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `300204610` (`gamma_exact = 7683.224306 <= 7683.348700`).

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
def W14_GAMMA_NUM : Nat := 76833487
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 20 W14_EPS_172
  , .primal 171 4 W14_EPS_172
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
[0, 2541043328, 5077034880, 7607974656, 10133862656, 12654698880, 15170483328, 17681216000, 20186896896, 22687526016,
  25183103360, 27673628928, 30159102720, 32639524736, 35114894976, 37585213440, 40050480128, 42510695040, 44965858176, 47415969536,
  49861029120, 52301036928, 54735992960, 57165897216, 59590749696, 62010550400, 64425299328, 66834996480, 69239641856, 71639235456,
  74033777280, 76423267328, 78807705600, 81187092096, 83561426816, 85930709760, 88294940928, 90654120320, 93008247936, 95357323776,
  97701347840, 100040320128, 102374240640, 104703109376, 107026926336, 109345691520, 111659404928, 113968066560, 116271676416, 118570234496,
  120863740800, 123152195328, 125435598080, 127713949056, 129987248256, 132255495680, 134518691328, 136776835200, 139029927296, 141277967616,
  143520956160, 145758892928, 147991777920, 150219611136, 152442392576, 154660122240, 156872800128, 159080426240, 161283000576, 163480523136,
  165672993920, 167860412928, 170042780160, 172220095616, 174392359296, 176559571200, 178721731328, 180878839680, 183030896256, 185177901056,
  187319854080, 189456755328, 191588604800, 193715402496, 195837148416, 197953842560, 200065484928, 202172075520, 204273614336, 206370101376,
  208461536640, 210547920128, 212629251840, 214705531776, 216776759936, 218842936320, 220904060928, 222960133760, 225011154816, 227057124096,
  229098041600, 231133907328, 233164721280, 235190483456, 237211193856, 239226852480, 241237459328, 243243014400, 245243517696, 247238969216,
  249229368960, 251214716928, 253195013120, 255170257536, 257140450176, 259105591040, 261065680128, 263020717440, 264970702976, 266915636736,
  268855518720, 270790348928, 272720127360, 274644854016, 276564528896, 278479152000, 280388723328, 282293242880, 284192710656, 286087126656,
  287976490880, 289860803328, 291740064000, 293614272896, 295483430016, 297347535360, 299206588928, 301060590720, 302909540736, 304753438976,
  306592285440, 308426080128, 310254823040, 312078514176, 313897153536, 315710741120, 317519276928, 319322760960, 321121193216, 322914573696,
  324702902400, 326486179328, 328264404480, 330037577856, 331805699456, 333568769280, 335326787328, 337079753600, 338827668096, 340570530816,
  342308341760, 344041100928, 345768808320, 347491463936, 349209067776, 350921619840, 352629120128, 354331568640, 356028965376, 357721310336,
  359408603520, 361090844928, 362768034560, 364440172416, 366107258496, 367769292800, 369426275328, 371078206080, 372725085056, 374366912256,
  376003687680, 377635411328, 379262083200, 380883703296, 382500271616, 384111788160, 385718252928, 387319665920, 388916027136, 390507336576,
  392093594240, 393674800128, 395250954240, 396822056576, 398388107136, 399949105920, 401505052928, 403055948160, 404601791616, 406142583296,
  407678323200, 409209011328, 410734647680, 412255232256, 413770765056, 415281246080, 416786675328, 418287052800, 419782378496, 421272652416,
  422757874560, 424238044928, 425713163520, 427183230336, 428648245376, 430108208640, 431563120128, 433012979840, 434457787776, 435897543936,
  437332248320, 438761900928, 440186501760, 441606050816, 443020548096, 444429993600, 445834387328, 447233729280, 448628019456, 450017257856,
  451401444480, 452780579328, 454154662400, 455523693696, 456887673216, 458246600960, 459600476928, 460949301120, 462293073536, 463631794176,
  464965463040, 466294080128, 467617645440, 468936158976, 470249620736, 471558030720, 472861388928, 474159695360, 475452950016, 476741152896,
  478024304000, 479302403328, 480575450880, 481843446656, 483106390656, 484364282880, 485617123328, 486864912000, 488107648896, 489345334016,
  490577967360, 491805548928, 493028078720, 494245556736, 495457982976, 496665357440, 497867680128, 499064951040, 500257170176, 501444337536,
  502626453120, 503803516928, 504975528960, 506142489216, 507304397696, 508461254400, 509613059328, 510759812480, 511901513856, 513038163456,
  514169761280, 515296307328, 516417801600, 517534244096, 518645634816, 519751973760, 520853260928, 521949496320, 523040679936, 524126811776,
  525207891840, 526283920128, 527354896640, 528420821376, 529481694336, 530537515520, 531588284928, 532634002560, 533674668416, 534710282496,
  535740844800, 536766355328, 537786814080, 538802221056, 539812576256, 540817879680, 541818131328, 542813331200, 543803479296, 544788575616,
  545768620160, 546743612928, 547713553920, 548678443136, 549638280576, 550593066240, 551542800128, 552487482240, 553427112576, 554361691136,
  555291217920, 556215692928, 557135116160, 558049487616, 558958807296, 559863075200, 560762291328, 561656455680, 562545568256, 563429629056,
  564308638080, 565182595328, 566051500800, 566915354496, 567774156416, 568627906560, 569476604928, 570320251520, 571158846336, 571992389376,
  572820880640, 573644320128, 574462707840, 575276043776, 576084327936, 576887560320, 577685740928, 578478869760, 579266946816, 580049972096,
  580827945600, 581600867328, 582368737280, 583131555456, 583889321856, 584642036480, 585389699328, 586132310400, 586869869696, 587602377216,
  588329832960, 589052236928, 589769589120, 590481889536, 591189138176, 591891335040, 592588480128, 593280573440, 593967614976, 594649604736,
  595326542720, 595998428928, 596665263360, 597327046016, 597983776896, 598635456000, 599282083328, 599923658880, 600560182656, 601191654656,
  601818074880, 602439443328, 603055760000, 603667024896, 604273238016, 604874399360, 605470508928, 606061566720, 606647572736, 607228526976,
  607804429440, 608375280128, 608941079040, 609501826176, 610057521536, 610608165120, 611153756928, 611694296960, 612229785216, 612760221696,
  613285606400, 613805939328, 614321220480, 614831449856, 615336627456, 615836753280, 616331827328, 616821849600, 617306820096, 617786738816,
  618261605760, 618731420928, 619196184320, 619655895936, 620110555776, 620560163840, 621004720128, 621444224640, 621878677376, 622308078336,
  622732427520, 623151724928, 623565970560, 623975164416, 624379306496, 624778396800, 625172435328, 625561422080, 625945357056, 626324240256,
  626698071680, 627066851328, 627430579200, 627789255296, 628142879616, 628491452160, 628834972928, 629173441920, 629506859136, 629835224576,
  630158538240, 630476800128, 630790010240, 631098168576, 631401275136, 631699329920, 631992332928, 632280284160, 632563183616, 632841031296,
  633113827200, 633381571328, 633644263680, 633901904256, 634154493056, 634402030080, 634644515328, 634881948800, 635114330496, 635341660416,
  635563938560, 635781164928, 635993339520, 636200462336, 636402533376, 636599552640, 636791520128, 636978435840, 637160299776, 637337111936,
  637508872320, 637675580928, 637837237760, 637993842816, 638145396096, 638291897600, 638433347328, 638569745280, 638701091456, 638827385856,
  638948628480, 639064819328, 639175958400, 639282045696, 639383081216, 639479064960, 639569996928, 639655877120, 639736705536, 639812482176,
  639883207040, 639948880128, 640009501440, 640065070976, 640115588736, 640161054720, 640201468928, 640236831360, 640267142016, 640292400896,
  640312608000, 640327763328, 640337866880, 640342918656, 640342918656, 640337866880, 640327763328, 640312608000, 640292400896, 640267142016,
  640236831360, 640201468928, 640161054720, 640115588736, 640065070976, 640009501440, 639948880128, 639883207040, 639812482176, 639736705536,
  639655877120, 639569996928, 639479064960, 639383081216, 639282045696, 639175958400, 639064819328, 638948628480, 638827385856, 638701091456,
  638569745280, 638433347328, 638291897600, 638145396096, 637993842816, 637837237760, 637675580928, 637508872320, 637337111936, 637160299776,
  636978435840, 636791520128, 636599552640, 636402533376, 636200462336, 635993339520, 635781164928, 635563938560, 635341660416, 635114330496,
  634881948800, 634644515328, 634402030080, 634154493056, 633901904256, 633644263680, 633381571328, 633113827200, 632841031296, 632563183616,
  632280284160, 631992332928, 631699329920, 631401275136, 631098168576, 630790010240, 630476800128, 630158538240, 629835224576, 629506859136,
  629173441920, 628834972928, 628491452160, 628142879616, 627789255296, 627430579200, 627066851328, 626698071680, 626324240256, 625945357056,
  625561422080, 625172435328, 624778396800, 624379306496, 623975164416, 623565970560, 623151724928, 622732427520, 622308078336, 621878677376,
  621444224640, 621004720128, 620560163840, 620110555776, 619655895936, 619196184320, 618731420928, 618261605760, 617786738816, 617306820096,
  616821849600, 616331827328, 615836753280, 615336627456, 614831449856, 614321220480, 613805939328, 613285606400, 612760221696, 612229785216,
  611694296960, 611153756928, 610608165120, 610057521536, 609501826176, 608941079040, 608375280128, 607804429440, 607228526976, 606647572736,
  606061566720, 605470508928, 604874399360, 604273238016, 603667024896, 603055760000, 602439443328, 601818074880, 601191654656, 600560182656,
  599923658880, 599282083328, 598635456000, 597983776896, 597327046016, 596665263360, 595998428928, 595326542720, 594649604736, 593967614976,
  593280573440, 592588480128, 591891335040, 591189138176, 590481889536, 589769589120, 589052236928, 588329832960, 587602377216, 586869869696,
  586132310400, 585389699328, 584642036480, 583889321856, 583131555456, 582368737280, 581600867328, 580827945600, 580049972096, 579266946816,
  578478869760, 577685740928, 576887560320, 576084327936, 575276043776, 574462707840, 573644320128, 572820880640, 571992389376, 571158846336,
  570320251520, 569476604928, 568627906560, 567774156416, 566915354496, 566051500800, 565182595328, 564308638080, 563429629056, 562545568256,
  561656455680, 560762291328, 559863075200, 558958807296, 558049487616, 557135116160, 556215692928, 555291217920, 554361691136, 553427112576,
  552487482240, 551542800128, 550593066240, 549638280576, 548678443136, 547713553920, 546743612928, 545768620160, 544788575616, 543803479296,
  542813331200, 541818131328, 540817879680, 539812576256, 538802221056, 537786814080, 536766355328, 535740844800, 534710282496, 533674668416,
  532634002560, 531588284928, 530537515520, 529481694336, 528420821376, 527354896640, 526283920128, 525207891840, 524126811776, 523040679936,
  521949496320, 520853260928, 519751973760, 518645634816, 517534244096, 516417801600, 515296307328, 514169761280, 513038163456, 511901513856,
  510759812480, 509613059328, 508461254400, 507304397696, 506142489216, 504975528960, 503803516928, 502626453120, 501444337536, 500257170176,
  499064951040, 497867680128, 496665357440, 495457982976, 494245556736, 493028078720, 491805548928, 490577967360, 489345334016, 488107648896,
  486864912000, 485617123328, 484364282880, 483106390656, 481843446656, 480575450880, 479302403328, 478024304000, 476741152896, 475452950016,
  474159695360, 472861388928, 471558030720, 470249620736, 468936158976, 467617645440, 466294080128, 464965463040, 463631794176, 462293073536,
  460949301120, 459600476928, 458246600960, 456887673216, 455523693696, 454154662400, 452780579328, 451401444480, 450017257856, 448628019456,
  447233729280, 445834387328, 444429993600, 443020548096, 441606050816, 440186501760, 438761900928, 437332248320, 435897543936, 434457787776,
  433012979840, 431563120128, 430108208640, 428648245376, 427183230336, 425713163520, 424238044928, 422757874560, 421272652416, 419782378496,
  418287052800, 416786675328, 415281246080, 413770765056, 412255232256, 410734647680, 409209011328, 407678323200, 406142583296, 404601791616,
  403055948160, 401505052928, 399949105920, 398388107136, 396822056576, 395250954240, 393674800128, 392093594240, 390507336576, 388916027136,
  387319665920, 385718252928, 384111788160, 382500271616, 380883703296, 379262083200, 377635411328, 376003687680, 374366912256, 372725085056,
  371078206080, 369426275328, 367769292800, 366107258496, 364440172416, 362768034560, 361090844928, 359408603520, 357721310336, 356028965376,
  354331568640, 352629120128, 350921619840, 349209067776, 347491463936, 345768808320, 344041100928, 342308341760, 340570530816, 338827668096,
  337079753600, 335326787328, 333568769280, 331805699456, 330037577856, 328264404480, 326486179328, 324702902400, 322914573696, 321121193216,
  319322760960, 317519276928, 315710741120, 313897153536, 312078514176, 310254823040, 308426080128, 306592285440, 304753438976, 302909540736,
  301060590720, 299206588928, 297347535360, 295483430016, 293614272896, 291740064000, 289860803328, 287976490880, 286087126656, 284192710656,
  282293242880, 280388723328, 278479152000, 276564528896, 274644854016, 272720127360, 270790348928, 268855518720, 266915636736, 264970702976,
  263020717440, 261065680128, 259105591040, 257140450176, 255170257536, 253195013120, 251214716928, 249229368960, 247238969216, 245243517696,
  243243014400, 241237459328, 239226852480, 237211193856, 235190483456, 233164721280, 231133907328, 229098041600, 227057124096, 225011154816,
  222960133760, 220904060928, 218842936320, 216776759936, 214705531776, 212629251840, 210547920128, 208461536640, 206370101376, 204273614336,
  202172075520, 200065484928, 197953842560, 195837148416, 193715402496, 191588604800, 189456755328, 187319854080, 185177901056, 183030896256,
  180878839680, 178721731328, 176559571200, 174392359296, 172220095616, 170042780160, 167860412928, 165672993920, 163480523136, 161283000576,
  159080426240, 156872800128, 154660122240, 152442392576, 150219611136, 147991777920, 145758892928, 143520956160, 141277967616, 139029927296,
  136776835200, 134518691328, 132255495680, 129987248256, 127713949056, 125435598080, 123152195328, 120863740800, 118570234496, 116271676416,
  113968066560, 111659404928, 109345691520, 107026926336, 104703109376, 102374240640, 100040320128, 97701347840, 95357323776, 93008247936,
  90654120320, 88294940928, 85930709760, 83561426816, 81187092096, 78807705600, 76423267328, 74033777280, 71639235456, 69239641856,
  66834996480, 64425299328, 62010550400, 59590749696, 57165897216, 54735992960, 52301036928, 49861029120, 47415969536, 44965858176,
  42510695040, 40050480128, 37585213440, 35114894976, 32639524736, 30159102720, 27673628928, 25183103360, 22687526016, 20186896896,
  17681216000, 15170483328, 12654698880, 10133862656, 7607974656, 5077034880, 2541043328, 0]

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
[0, 362477647, 724235789, 1085274426, 1445593557, 1805193183, 2164073304, 2522233920, 2879675031, 3236396637,
  3592398738, 3947681334, 4302244425, 4656088011, 5009212092, 5361616668, 5713301739, 6064267305, 6414513366, 6764039922,
  7112846973, 7460934519, 7808302560, 8154951096, 8500880127, 8846089653, 9190579674, 9534350190, 9877401201, 10219732707,
  10561344708, 10902237204, 11242410195, 11581863681, 11920597662, 12258612138, 12595907109, 12932482575, 13268338536, 13603474993,
  13937891945, 14271589392, 14604567334, 14936825771, 15268364703, 15599184130, 15929284052, 16258664469, 16587325381, 16915266788,
  17242488691, 17568991089, 17894773982, 18219837370, 18544181253, 18867805631, 19190710504, 19512895872, 19834361735, 20155108093,
  20475134946, 20794442294, 21113030137, 21430898475, 21748047308, 22064476636, 22380186458, 22695176775, 23009447587, 23322998894,
  23635830696, 23947942993, 24259335785, 24570009071, 24879962852, 25189197128, 25497711899, 25805507164, 26112582924, 26418939179,
  26724575928, 27029493172, 27333690911, 27637169144, 27939927872, 28241967094, 28543286811, 28843887023, 29143767729, 29442928930,
  29741370625, 30039092815, 30336095499, 30632378678, 30927942351, 31222786519, 31516911181, 31810316338, 32103001989, 32394968135,
  32686214775, 32976741910, 33266549539, 33555637663, 33844006281, 34131655394, 34418585001, 34704795103, 34990285700, 35275056791,
  35559108377, 35842440457, 36125053032, 36406946102, 36688119667, 36968573726, 37248308280, 37527323329, 37805618873, 38083194912,
  38360051446, 38636188475, 38911605999, 39186304018, 39460282532, 39733541541, 40006081045, 40277901045, 40549001540, 40819382530,
  41089044016, 41357985997, 41626208474, 41893711446, 42160494914, 42426558877, 42691903336, 42956528291, 43220433741, 43483619687,
  43746086129, 44007833066, 44268860499, 44529168428, 44788756853, 45047625774, 45305775191, 45563205104, 45819915513, 46075906418,
  46331177818, 46585729714, 46839562106, 47092674994, 47345068378, 47596742258, 47847696634, 48097931506, 48347446874, 48596242737,
  48844319096, 49091675951, 49338313302, 49584231148, 49829429490, 50073908327, 50317667660, 50560707488, 50803027812, 51044628631,
  51285509945, 51525671754, 51765114058, 52003836857, 52241840151, 52479123940, 52715688224, 52951533002, 53186658275, 53421064042,
  53654750303, 53887717059, 54119964309, 54351492053, 54582300291, 54812389023, 55041758248, 55270407967, 55498338180, 55725548886,
  55952040085, 56177811778, 56402863964, 56627196643, 56850809815, 57073703480, 57295877638, 57517332289, 57738067432, 57958083068,
  58177379197, 58395955818, 58613812932, 58830950538, 59047368637, 59263067228, 59478046312, 59692305888, 59905845957, 60118666518,
  60330767572, 60542149118, 60752811157, 60962753689, 61171976713, 61380480230, 61588264240, 61795328743, 62001673739, 62207299228,
  62412205211, 62616391687, 62819858657, 63022606121, 63224634079, 63425942531, 63626531477, 63826400918, 64025550854, 64223981285,
  64421692211, 64618683632, 64814955549, 65010507962, 65205340871, 65399454277, 65592848180, 65785522580, 65977477477, 66168712871,
  66359228763, 66549025153, 66738102042, 66926459429, 67114097315, 67301015700, 67487214584, 67672693968, 67857453852, 68041494236,
  68224815120, 68407416504, 68589298388, 68770460773, 68950903659, 69130627045, 69309630932, 69487915320, 69665480209, 69842325599,
  70018451490, 70193857882, 70368544774, 70542512167, 70715760061, 70888288455, 71060097350, 71231186745, 71401556640, 71571207035,
  71740137929, 71908349323, 72075841216, 72242613607, 72408666497, 72573999885, 72738613770, 72902508152, 73065683031, 73228138407,
  73389874279, 73550890646, 73711187508, 73870764864, 74029622714, 74187761058, 74345179895, 74501879224, 74657859045, 74813119357,
  74967660160, 75121481453, 75274583236, 75426965508, 75578628268, 75729571516, 75879795252, 76029299475, 76178084184, 76326149379,
  76473495059, 76620121224, 76766027874, 76911215008, 77055682625, 77199430725, 77342459308, 77484768374, 77626357922, 77767227952,
  77907378464, 78046809457, 78185520932, 78323512888, 78460785325, 78597338243, 78733171643, 78868285524, 79002679886, 79136354730,
  79269310055, 79401545862, 79533062152, 79663858924, 79793936179, 79923293918, 80051932141, 80179850849, 80307050042, 80433529721,
  80559289887, 80684330540, 80808651682, 80932253313, 81055135435, 81177298048, 81298741153, 81419464752, 81539468846, 81658753436,
  81777318523, 81895164109, 82012290195, 82128696782, 82244383872, 82359351466, 82473599566, 82587128173, 82699937289, 82812026915,
  82923397053, 83034047704, 83143978870, 83253190553, 83361682754, 83469455475, 83576508716, 83682842480, 83788456768, 83893351581,
  83997526920, 84100982786, 84203719180, 84305736104, 84407033558, 84507611542, 84607470057, 84706609104, 84805028683, 84902728794,
  84999709436, 85095970610, 85191512315, 85286334550, 85380437315, 85473820608, 85566484429, 85658428776, 85749653648, 85840159043,
  85929944960, 86019011396, 86107358350, 86194985819, 86281893801, 86368082294, 86453551295, 86538300802, 86622330811, 86705641320,
  86788232326, 86870103826, 86951255817, 87031688296, 87111401259, 87190394703, 87268668625, 87346223022, 87423057890, 87499173226,
  87574569027, 87649245290, 87723202011, 87796439187, 87868956815, 87940754892, 88011833415, 88082192382, 88151831789, 88220751634,
  88288951914, 88356432626, 88423193769, 88489235340, 88554557337, 88619159759, 88683042604, 88746205871, 88808649558, 88870373664,
  88931378189, 88991663132, 89051228492, 89110074270, 89168200465, 89225607078, 89282294110, 89338261562, 89393509435, 89448037730,
  89501846449, 89554935594, 89607305167, 89658955171, 89709885608, 89760096482, 89809587796, 89858359554, 89906411760, 89953744417,
  90000357531, 90046251106, 90091425147, 90135879660, 90179614650, 90222630123, 90264926085, 90306502542, 90347359501, 90387496968,
  90426914950, 90465613455, 90503592490, 90540852062, 90577392178, 90613212847, 90648314076, 90682695873, 90716358246, 90749301204,
  90781524754, 90813028904, 90843813663, 90873879038, 90903225038, 90931851670, 90959758942, 90986946862, 91013415437, 91039164674,
  91064194580, 91088505162, 91112096425, 91134968376, 91157121020, 91178554362, 91199268406, 91219263157, 91238538617, 91257094788,
  91274931673, 91292049272, 91308447585, 91324126611, 91339086348, 91353326793, 91366847941, 91379649787, 91391732324, 91403095542,
  91413739432, 91423663982, 91432869177, 91441355003, 91449121444, 91456168481, 91462496097, 91468104271, 91472992984, 91477162215,
  91480611942, 91483342143, 91485352796, 91486643879, 91487215369, 91487067244, 91486199481, 91484612058, 91482304954, 91479278146,
  91475531614, 91471065337, 91465879295, 91459973469, 91453347840, 91446002390, 91437937103, 91429151962, 91419646953, 91409422061,
  91398477273, 91386812578, 91374427964, 91361323423, 91347498945, 91332954524, 91317690155, 91301705833, 91285001554, 91267577317,
  91249433122, 91230568970, 91210984863, 91190680806, 91169656804, 91147912864, 91125448995, 91102265207, 91078361512, 91053737923,
  91028394454, 91002331122, 90975547944, 90948044940, 90919822129, 90890879534, 90861217178, 90830835086, 90799733283, 90767911797,
  90735370656, 90702109889, 90668129527, 90633429601, 90598010144, 90561871190, 90525012773, 90487434928, 90449137691, 90410121100,
  90370385191, 90329930003, 90288755575, 90246861945, 90204249153, 90160917238, 90116866241, 90072096201, 90026607158, 89980399152,
  89933472223, 89885826409, 89837461750, 89788378285, 89738576051, 89688055085, 89636815423, 89584857101, 89532180152, 89478784610,
  89424670506, 89369837870, 89314286731, 89258017115, 89201029046, 89143322547, 89084897638, 89025754337, 88965892659, 88905312616,
  88844014217, 88781997468, 88719262372, 88655808928, 88591637131, 88526746971, 88461138436, 88394811508, 88327766164, 88260002376,
  88191520112, 88122319332, 88052399992, 87981762040, 87910405419, 87838330064, 87765535903, 87692022856, 87617790834, 87542839741,
  87467169470, 87390779906, 87313670922, 87235842380, 87157294132, 87078026017, 86998037860, 86917329472, 86835900649, 86753751171,
  86670880800, 86587289315, 86502976514, 86417942213, 86332186243, 86245708452, 86158508703, 86070586881, 85981942879, 85892576608,
  85802487990, 85711676964, 85620143481, 85527887507, 85434909018, 85341208005, 85246784470, 85151638427, 85055769900, 84959178926,
  84861865551, 84763829832, 84665071835, 84565591637, 84465389322, 84364464984, 84262818725, 84160450655, 84057360891, 83953549559,
  83849016790, 83743762722, 83637787500, 83531091274, 83423674201, 83315536441, 83206678160, 83097099528, 82986800719, 82875781911,
  82764043286, 82651585034, 82538407356, 82424510456, 82309894538, 82194559808, 82078506472, 81961734737, 81844244808, 81726036890,
  81607111193, 81487467925, 81367107292, 81246029497, 81124234742, 81001723224, 80878495137, 80754550673, 80629890019, 80504513359,
  80378420870, 80251612726, 80124089094, 79995850137, 79866896012, 79737226868, 79606842851, 79475744100, 79343930746, 79211402912,
  79078160711, 78944204248, 78809533617, 78674148904, 78538050183, 78401237516, 78263710955, 78125470541, 77986516301, 77846848249,
  77706466386, 77565370700, 77423561165, 77281037739, 77137800363, 76993848964, 76849183450, 76703803712, 76557709623, 76410901037,
  76263377788, 76115139691, 75966186538, 75816518100, 75666134125, 75515034338, 75363218439, 75210686102, 75057436975, 74903470679,
  74748786805, 74593384916, 74437264543, 74280425187, 74122866313, 73964587352, 73805587698, 73645866706, 73485423692, 73324257928,
  73162368644, 72999755022, 72836416197, 72672351253, 72507559218, 72342039063, 72175789700, 72008809975, 71841098665, 71672654474,
  71503476028, 71333561868, 71162910442, 70991520100, 70819389080, 70646515500, 70472897344, 70298532443, 70123418452, 69947552816,
  69770937658, 69593575146, 69415467329, 69236616092, 69057023368, 68876691053, 68695621726, 68513816606, 68331277518, 68148006253,
  67964004562, 67779274160, 67593816724, 67407633894, 67220727273, 67033098381, 66844748746, 66655679857, 66465893168, 66275390093,
  66084172009, 65892240207, 65699595987, 65506240612, 65312175307, 65117401257, 64921919559, 64725731321, 64528837612, 64331239462,
  64132937861, 63933933760, 63734228070, 63533821660, 63332715308, 63130909803, 62928405893, 62725204287, 62521305649, 62316710604,
  62111420409, 61905436837, 61698760252, 61491391091, 61283329629, 61074576099, 60865130806, 60654993891, 60444165449, 60232646260,
  60020436320, 59807535577, 59593943931, 59379661234, 59164687288, 58949021845, 58732664739, 58515615619, 58297874082, 58079439671,
  57860312014, 57640490545, 57419974643, 57198763772, 56976857195, 56754254558, 56530955149, 56306958045, 56082262261, 55856866747,
  55630770389, 55403972166, 55176470829, 54948265057, 54719353460, 54489734575, 54259407036, 54028369227, 53796619452, 53564155935,
  53330977082, 53097081085, 52862465649, 52627128806, 52391068402, 52154282013, 51916767433, 51678522009, 51439543382, 51199828639,
  50959375052, 50718179692, 50476239493, 50233551291, 49990111758, 49745917397, 49500964592, 49255249573, 49008768410, 48761517021,
  48513491108, 48264686373, 48015098128, 47764721473, 47513551291, 47261582227, 47008808674, 46755224763, 46500824334, 46245600925,
  45989547745, 45732657736, 45474923342, 45216336588, 44956889047, 44696571790, 44435375336, 44173289597, 43910303805, 43646406462,
  43381585150, 43115826462, 42849115848, 42581437412, 42312773667, 42043105172, 41772410083, 41500663489, 41227835693, 40954532249,
  40680761079, 40406508804, 40131756440, 39856511928, 39580772387, 39304628513, 39027906005, 38750685150, 38472962935, 38194736308,
  37916002173, 37636757393, 37356998785, 37076723124, 36795921234, 36514595703, 36232743163, 35950360196, 35667443335, 35383989061,
  35099987611, 34815441558, 34530347221, 34244700874, 33958498709, 33671730403, 33384398517, 33096499085, 32808028053, 32518981312,
  32229354687, 31939143934, 31648344738, 31356945784, 31064949545, 30772351483, 30479146979, 30185331333, 29890899764, 29595935178,
  29300505953, 29004430751, 28707719184, 28410350973, 28112320618, 27813637905, 27514281747, 27214246351, 26913620833, 26612304001,
  26310289674, 26007571576, 25704143269, 25399998198, 25095129686, 24789548030, 24483229067, 24176165676, 23868350541, 23559794217,
  23250471023, 22940373170, 22629511366, 22317858673, 22005464284, 21692281340, 21378281585, 21063456014, 20747795349, 20431290094,
  20113951359, 19795748233, 19476670434, 19156707422, 18835848316, 18514104428, 18191441744, 17867848407, 17543312229, 17217854952,
  16891447426, 16564024268, 16235626026, 15906226228, 15575787759, 15244336478, 14911812225, 14578250424, 14243576680, 13907812194,
  13570928174, 13232903797, 12893723153, 12553361969, 12211794768, 11869002653, 11524961989, 11179648276, 10833037790, 10485098220,
  10135825530, 9785164389, 9433082968, 9079547709, 8724522878, 8367970280, 8009850135, 7650118888, 7288731114, 6925637474,
  6560796522, 6194136394, 5825595292, 5455106187, 5082595557, 4707982713, 4331179230, 3952086546, 3570599101, 3186585800,
  2799905678, 2410396633, 2017869079, 1622100495, 1222819221, 819693479, 412302802, 0]

private def eVec130 : List Nat :=
[0, 3823683, 7644086, 11461173, 15274909, 19085259, 22892189, 26695664, 30495648, 34292108,
  38085009, 41874316, 45659994, 49442010, 53220330, 56994918, 60765740, 64532763, 68295953, 72055275,
  75810695, 79562180, 83309697, 87053210, 90792687, 94528093, 98259396, 101986563, 105709558, 109428350,
  113142905, 116853190, 120559172, 124260817, 127958093, 131650968, 135339407, 139023378, 142702850, 146377788,
  150048161, 153713936, 157375081, 161031563, 164683351, 168330411, 171972713, 175610223, 179242911, 182870743,
  186493689, 190111717, 193724795, 197332891, 200935974, 204534013, 208126976, 211714832, 215297549, 218875098,
  222447446, 226014563, 229576418, 233132980, 236684218, 240230102, 243770602, 247305686, 250835324, 254359487,
  257878143, 261391263, 264898816, 268400774, 271897104, 275387779, 278872768, 282352041, 285825569, 289293322,
  292755272, 296211388, 299661641, 303106002, 306544443, 309976933, 313403445, 316823949, 320238417, 323646819,
  327049128, 330445314, 333835350, 337219207, 340596857, 343968271, 347333422, 350692281, 354044821, 357391014,
  360730832, 364064247, 367391233, 370711761, 374025803, 377333334, 380634325, 383928749, 387216580, 390497791,
  393772353, 397040242, 400301430, 403555890, 406803597, 410044523, 413278642, 416505928, 419726355, 422939898,
  426146529, 429346223, 432538954, 435724697, 438903426, 442075115, 445239739, 448397273, 451547692, 454690970,
  457827082, 460956003, 464077709, 467192175, 470299375, 473399286, 476491883, 479577142, 482655037, 485725546,
  488788643, 491844305, 494892509, 497933229, 500966442, 503992126, 507010255, 510020807, 513023758, 516019085,
  519006765, 521986775, 524959092, 527923692, 530880554, 533829653, 536770969, 539704478, 542630158, 545547986,
  548457941, 551360000, 554254141, 557140342, 560018581, 562888838, 565751089, 568605314, 571451491, 574289599,
  577119616, 579941522, 582755295, 585560914, 588358358, 591147608, 593928641, 596701439, 599465979, 602222242,
  604970207, 607709855, 610441164, 613164117, 615878691, 618584869, 621282629, 623971953, 626652820, 629325213,
  631989110, 634644494, 637291346, 639929645, 642559373, 645180513, 647793044, 650396948, 652992208, 655578804,
  658156718, 660725933, 663286429, 665838190, 668381197, 670915433, 673440879, 675957520, 678465336, 680964310,
  683454426, 685935667, 688408014, 690871452, 693325964, 695771532, 698208140, 700635772, 703054412, 705464042,
  707864647, 710256210, 712638717, 715012150, 717376493, 719731733, 722077851, 724414834, 726742666, 729061331,
  731370815, 733671102, 735962177, 738244026, 740516634, 742779985, 745034066, 747278862, 749514359, 751740543,
  753957398, 756164912, 758363071, 760551860, 762731266, 764901275, 767061874, 769213049, 771354788, 773487076,
  775609901, 777723250, 779827110, 781921468, 784006311, 786081627, 788147404, 790203629, 792250290, 794287375,
  796314871, 798332767, 800341051, 802339711, 804328735, 806308113, 808277832, 810237882, 812188251, 814128928,
  816059902, 817981162, 819892698, 821794498, 823686553, 825568851, 827441383, 829304137, 831157105, 833000276,
  834833639, 836657186, 838470906, 840274790, 842068828, 843853012, 845627330, 847391776, 849146338, 850891009,
  852625779, 854350640, 856065583, 857770599, 859465681, 861150819, 862826005, 864491232, 866146491, 867791774,
  869427074, 871052382, 872667692, 874272995, 875868284, 877453553, 879028793, 880593997, 882149160, 883694273,
  885229330, 886754325, 888269250, 889774100, 891268868, 892753548, 894228133, 895692618, 897146996, 898591263,
  900025411, 901449437, 902863333, 904267095, 905660717, 907044194, 908417522, 909780694, 911133707, 912476556,
  913809235, 915131740, 916444067, 917746212, 919038169, 920319936, 921591508, 922852881, 924104051, 925345015,
  926575768, 927796308, 929006631, 930206734, 931396613, 932576265, 933745688, 934904879, 936053834, 937192551,
  938321028, 939439261, 940547249, 941644990, 942732480, 943809719, 944876704, 945933433, 946979905, 948016117,
  949042069, 950057758, 951063184, 952058346, 953043241, 954017870, 954982230, 955936322, 956880145, 957813697,
  958736979, 959649990, 960552730, 961445197, 962327393, 963199318, 964060970, 964912352, 965753461, 966584301,
  967404869, 968215168, 969015198, 969804959, 970584453, 971353681, 972112643, 972861340, 973599775, 974327948,
  975045862, 975753516, 976450914, 977138057, 977814947, 978481585, 979137975, 979784118, 980420016, 981045671,
  981661087, 982266266, 982861211, 983445923, 984020407, 984584665, 985138700, 985682516, 986216115, 986739502,
  987252679, 987755650, 988248419, 988730990, 989203366, 989665551, 990117550, 990559367, 990991005, 991412470,
  991823766, 992224897, 992615868, 992996683, 993367348, 993727868, 994078248, 994418492, 994748606, 995068595,
  995378465, 995678222, 995967870, 996247416, 996516866, 996776225, 997025499, 997264695, 997493819, 997712876,
  997921874, 998120819, 998309717, 998488576, 998657401, 998816200, 998964980, 999103748, 999232511, 999351276,
  999460051, 999558842, 999647658, 999726506, 999795394, 999854330, 999903320, 999942375, 999971501, 999990706,
  1000000000, 999999390, 999988884, 999968492, 999938222, 999898082, 999848081, 999788229, 999718534, 999639005,
  999549651, 999450482, 999341506, 999222734, 999094175, 998955838, 998807733, 998649870, 998482258, 998304908,
  998117829, 997921032, 997714527, 997498323, 997272432, 997036863, 996791627, 996536736, 996272198, 995998026,
  995714230, 995420820, 995117809, 994805206, 994483024, 994151272, 993809963, 993459108, 993098719, 992728807,
  992349383, 991960459, 991562048, 991154161, 990736810, 990310007, 989873764, 989428094, 988973009, 988508521,
  988034643, 987551387, 987058767, 986556794, 986045482, 985524843, 984994891, 984455639, 983907100, 983349287,
  982782214, 982205894, 981620341, 981025567, 980421588, 979808417, 979186067, 978554553, 977913888, 977264088,
  976605165, 975937135, 975260012, 974573810, 973878544, 973174228, 972460878, 971738507, 971007132, 970266766,
  969517425, 968759125, 967991880, 967215705, 966430617, 965636629, 964833759, 964022022, 963201432, 962372007,
  961533761, 960686712, 959830874, 958966264, 958092898, 957210792, 956319963, 955420426, 954512199, 953595297,
  952669738, 951735538, 950792713, 949841282, 948881259, 947912662, 946935509, 945949816, 944955601, 943952880,
  942941671, 941921991, 940893857, 939857287, 938812299, 937758910, 936697137, 935626999, 934548512, 933461696,
  932366567, 931263143, 930151443, 929031485, 927903286, 926766865, 925622240, 924469429, 923308450, 922139322,
  920962063, 919776692, 918583227, 917381687, 916172089, 914954454, 913728799, 912495143, 911253505, 910003904,
  908746359, 907480888, 906207511, 904926246, 903637112, 902340129, 901035316, 899722692, 898402275, 897074086,
  895738143, 894394466, 893043074, 891683987, 890317223, 888942802, 887560744, 886171068, 884773794, 883368941,
  881956529, 880536577, 879109106, 877674135, 876231685, 874781775, 873324427, 871859661, 870387496, 868907956,
  867421059, 865926827, 864425282, 862916444, 861400335, 859876976, 858346389, 856808595, 855263617, 853711476,
  852152194, 850585792, 849012294, 847431721, 845844095, 844249439, 842647776, 841039127, 839423515, 837800963,
  836171494, 834535130, 832891893, 831241808, 829584897, 827921182, 826250687, 824573434, 822889448, 821198751,
  819501366, 817797316, 816086625, 814369316, 812645413, 810914938, 809177916, 807434369, 805684321, 803927796,
  802164816, 800395407, 798619590, 796837390, 795048831, 793253935, 791452727, 789645230, 787831467, 786011463,
  784185241, 782352825, 780514238, 778669504, 776818647, 774961690, 773098657, 771229572, 769354458, 767473339,
  765586238, 763693180, 761794188, 759889285, 757978495, 756061842, 754139349, 752211039, 750276937, 748337066,
  746391450, 744440111, 742483073, 740520360, 738551995, 736578002, 734598403, 732613223, 730622484, 728626210,
  726624424, 724617150, 722604410, 720586227, 718562626, 716533628, 714499257, 712459536, 710414488, 708364136,
  706308502, 704247610, 702181483, 700110143, 698033613, 695951916, 693865074, 691773111, 689676047, 687573907,
  685466713, 683354487, 681237251, 679115029, 676987841, 674855711, 672718660, 670576711, 668429887, 666278208,
  664121697, 661960376, 659794267, 657623391, 655447771, 653267429, 651082385, 648892662, 646698281, 644499263,
  642295645, 640087462, 637874749, 635657540, 633435871, 631209775, 628979287, 626744440, 624505268, 622261805,
  620014083, 617762135, 615505993, 613245690, 610981258, 608712728, 606440133, 604163503, 601882869, 599598262,
  597309713, 595017252, 592720910, 590420715, 588116698, 585808888, 583497314, 581182006, 578862991, 576540299,
  574213957, 571883994, 569550438, 567213316, 564872656, 562528485, 560180830, 557829717, 555475174, 553117226,
  550755901, 548391223, 546023219, 543651914, 541277333, 538899503, 536518448, 534134192, 531746760, 529356177,
  526962467, 524565654, 522165762, 519762814, 517356835, 514947847, 512535873, 510120937, 507703061, 505282268,
  502858580, 500432020, 498002610, 495570371, 493135325, 490697495, 488256901, 485813564, 483367507, 480918748,
  478467311, 476013214, 473556479, 471097126, 468635175, 466170645, 463703558, 461233931, 458761786, 456287141,
  453810016, 451330429, 448848400, 446363947, 443877090, 441387845, 438896233, 436402271, 433905977, 431407369,
  428906465, 426403282, 423897839, 421390152, 418880239, 416368116, 413853802, 411337312, 408818664, 406297873,
  403774958, 401249933, 398722815, 396193620, 393662365, 391129065, 388593735, 386056392, 383517051, 380975727,
  378432435, 375887191, 373340010, 370790906, 368239894, 365686990, 363132207, 360575560, 358017064, 355456732,
  352894578, 350330618, 347764864, 345197330, 342628031, 340056979, 337484189, 334909673, 332333445, 329757217,
  327180989, 324604761, 322028533, 319452305, 316876077, 314299849, 311723621, 309147393, 306571165, 303994937,
  301418709, 298842481, 296266253, 293690025, 291113797, 288537569, 285961341, 283385113, 280808885, 278232657,
  275656429, 273080201, 270503973, 267927745, 265351517, 262775289, 260199061, 257622833, 255046605, 252470377,
  249894149, 247317921, 244741693, 242165465, 239589237, 237013009, 234436781, 231860553, 229284325, 226708097,
  224131869, 221555641, 218979413, 216403185, 213826957, 211250729, 208674501, 206098273, 203522045, 200945817,
  198369589, 195793361, 193217133, 190640905, 188064677, 185488449, 182912221, 180335993, 177759765, 175183537,
  172607309, 170031081, 167454853, 164878625, 162302397, 159726169, 157149941, 154573713, 151997485, 149421257,
  146845029, 144268801, 141692573, 139116345, 136540117, 133963889, 131387661, 128811433, 126235205, 123658977,
  121082749, 118506521, 115930293, 113354065, 110777837, 108201609, 105625381, 103049153, 100472925, 97896697,
  95320469, 92744241, 90168013, 87591785, 85015557, 82439328, 79863099, 77286870, 74710641, 72134412,
  69558183, 66981954, 64405725, 61829496, 59253267, 56677038, 54100809, 51524580, 48948351, 46372122,
  43795893, 41219664, 38643435, 36067206, 33490977, 30914748, 28338519, 25762290, 23186061, 20609832,
  18033603, 15457374, 12881145, 10304916, 7728687, 5152458, 2576229, 0]

private def u130 : List Nat :=
[0, 362477648, 724235790, 1085274427, 1445593558, 1805193184, 2164073305, 2522233921, 2879675032, 3236396638,
  3592398739, 3947681335, 4302244426, 4656088012, 5009212093, 5361616669, 5713301740, 6064267307, 6414513368, 6764039924,
  7112846975, 7460934521, 7808302562, 8154951098, 8500880129, 8846089655, 9190579676, 9534350192, 9877401203, 10219732709,
  10561344710, 10902237206, 11242410197, 11581863683, 11920597665, 12258612141, 12595907112, 12932482578, 13268338539, 13603474996,
  13937891948, 14271589395, 14604567337, 14936825774, 15268364706, 15599184133, 15929284055, 16258664472, 16587325384, 16915266791,
  17242488694, 17568991093, 17894773986, 18219837374, 18544181257, 18867805635, 19190710508, 19512895876, 19834361739, 20155108097,
  20475134950, 20794442298, 21113030141, 21430898479, 21748047312, 22064476640, 22380186462, 22695176779, 23009447592, 23322998899,
  23635830701, 23947942998, 24259335790, 24570009076, 24879962857, 25189197133, 25497711904, 25805507169, 26112582929, 26418939184,
  26724575933, 27029493177, 27333690916, 27637169149, 27939927877, 28241967099, 28543286817, 28843887029, 29143767735, 29442928936,
  29741370631, 30039092821, 30336095505, 30632378684, 30927942357, 31222786525, 31516911187, 31810316344, 32103001995, 32394968141,
  32686214781, 32976741916, 33266549545, 33555637669, 33844006287, 34131655401, 34418585008, 34704795110, 34990285707, 35275056798,
  35559108384, 35842440464, 36125053039, 36406946109, 36688119674, 36968573733, 37248308287, 37527323336, 37805618880, 38083194919,
  38360051453, 38636188482, 38911606006, 39186304025, 39460282540, 39733541549, 40006081053, 40277901053, 40549001548, 40819382538,
  41089044024, 41357986005, 41626208482, 41893711454, 42160494922, 42426558885, 42691903344, 42956528299, 43220433749, 43483619695,
  43746086137, 44007833074, 44268860507, 44529168436, 44788756862, 45047625783, 45305775200, 45563205113, 45819915522, 46075906427,
  46331177827, 46585729723, 46839562115, 47092675003, 47345068387, 47596742267, 47847696643, 48097931515, 48347446883, 48596242746,
  48844319105, 49091675960, 49338313311, 49584231157, 49829429499, 50073908337, 50317667670, 50560707498, 50803027822, 51044628641,
  51285509955, 51525671764, 51765114068, 52003836867, 52241840161, 52479123950, 52715688234, 52951533012, 53186658285, 53421064052,
  53654750313, 53887717069, 54119964319, 54351492063, 54582300301, 54812389033, 55041758258, 55270407977, 55498338191, 55725548897,
  55952040096, 56177811789, 56402863975, 56627196654, 56850809826, 57073703491, 57295877649, 57517332300, 57738067443, 57958083079,
  58177379208, 58395955829, 58613812943, 58830950549, 59047368648, 59263067239, 59478046323, 59692305899, 59905845968, 60118666529,
  60330767583, 60542149129, 60752811169, 60962753701, 61171976725, 61380480242, 61588264252, 61795328755, 62001673751, 62207299240,
  62412205223, 62616391699, 62819858669, 63022606133, 63224634091, 63425942543, 63626531489, 63826400930, 64025550866, 64223981297,
  64421692223, 64618683644, 64814955561, 65010507974, 65205340883, 65399454289, 65592848192, 65785522592, 65977477489, 66168712884,
  66359228776, 66549025166, 66738102055, 66926459442, 67114097328, 67301015713, 67487214597, 67672693981, 67857453865, 68041494249,
  68224815133, 68407416517, 68589298401, 68770460786, 68950903672, 69130627058, 69309630945, 69487915333, 69665480222, 69842325612,
  70018451503, 70193857895, 70368544787, 70542512180, 70715760074, 70888288468, 71060097363, 71231186758, 71401556653, 71571207049,
  71740137943, 71908349337, 72075841230, 72242613621, 72408666511, 72573999899, 72738613784, 72902508166, 73065683045, 73228138421,
  73389874293, 73550890660, 73711187522, 73870764878, 74029622728, 74187761072, 74345179909, 74501879238, 74657859059, 74813119371,
  74967660174, 75121481467, 75274583250, 75426965522, 75578628282, 75729571530, 75879795266, 76029299489, 76178084198, 76326149393,
  76473495073, 76620121238, 76766027888, 76911215022, 77055682640, 77199430740, 77342459323, 77484768389, 77626357937, 77767227967,
  77907378479, 78046809472, 78185520947, 78323512903, 78460785340, 78597338258, 78733171658, 78868285539, 79002679901, 79136354745,
  79269310070, 79401545877, 79533062167, 79663858939, 79793936194, 79923293933, 80051932156, 80179850864, 80307050057, 80433529736,
  80559289902, 80684330555, 80808651697, 80932253328, 81055135450, 81177298063, 81298741168, 81419464767, 81539468861, 81658753451,
  81777318538, 81895164124, 82012290210, 82128696797, 82244383887, 82359351481, 82473599581, 82587128188, 82699937304, 82812026930,
  82923397069, 83034047720, 83143978886, 83253190569, 83361682770, 83469455491, 83576508732, 83682842496, 83788456784, 83893351597,
  83997526936, 84100982802, 84203719196, 84305736120, 84407033574, 84507611558, 84607470073, 84706609120, 84805028699, 84902728810,
  84999709452, 85095970626, 85191512331, 85286334566, 85380437331, 85473820624, 85566484445, 85658428792, 85749653664, 85840159059,
  85929944976, 86019011412, 86107358366, 86194985835, 86281893817, 86368082310, 86453551311, 86538300818, 86622330827, 86705641336,
  86788232342, 86870103842, 86951255833, 87031688312, 87111401275, 87190394719, 87268668641, 87346223038, 87423057906, 87499173242,
  87574569043, 87649245306, 87723202027, 87796439203, 87868956831, 87940754908, 88011833431, 88082192398, 88151831805, 88220751650,
  88288951930, 88356432642, 88423193785, 88489235356, 88554557353, 88619159775, 88683042620, 88746205887, 88808649574, 88870373680,
  88931378205, 88991663148, 89051228508, 89110074286, 89168200481, 89225607094, 89282294126, 89338261578, 89393509451, 89448037746,
  89501846465, 89554935610, 89607305183, 89658955187, 89709885624, 89760096498, 89809587812, 89858359570, 89906411776, 89953744433,
  90000357547, 90046251122, 90091425163, 90135879676, 90179614666, 90222630139, 90264926101, 90306502558, 90347359517, 90387496984,
  90426914966, 90465613471, 90503592506, 90540852078, 90577392194, 90613212863, 90648314092, 90682695889, 90716358262, 90749301220,
  90781524770, 90813028920, 90843813679, 90873879054, 90903225054, 90931851686, 90959758958, 90986946878, 91013415453, 91039164690,
  91064194596, 91088505178, 91112096441, 91134968392, 91157121036, 91178554378, 91199268422, 91219263173, 91238538633, 91257094804,
  91274931689, 91292049288, 91308447601, 91324126627, 91339086364, 91353326809, 91366847957, 91379649803, 91391732340, 91403095558,
  91413739448, 91423663998, 91432869193, 91441355019, 91449121460, 91456168497, 91462496113, 91468104287, 91472993000, 91477162231,
  91480611958, 91483342159, 91485352812, 91486643895, 91487215385, 91487067260, 91486199497, 91484612074, 91482304970, 91479278162,
  91475531630, 91471065353, 91465879311, 91459973485, 91453347856, 91446002406, 91437937119, 91429151978, 91419646969, 91409422077,
  91398477289, 91386812594, 91374427980, 91361323439, 91347498961, 91332954540, 91317690171, 91301705849, 91285001570, 91267577333,
  91249433138, 91230568986, 91210984879, 91190680822, 91169656820, 91147912880, 91125449011, 91102265223, 91078361528, 91053737939,
  91028394470, 91002331138, 90975547960, 90948044956, 90919822145, 90890879550, 90861217194, 90830835102, 90799733299, 90767911813,
  90735370672, 90702109905, 90668129543, 90633429617, 90598010160, 90561871206, 90525012789, 90487434944, 90449137707, 90410121116,
  90370385207, 90329930019, 90288755591, 90246861961, 90204249169, 90160917254, 90116866257, 90072096217, 90026607174, 89980399168,
  89933472239, 89885826425, 89837461766, 89788378301, 89738576067, 89688055101, 89636815438, 89584857116, 89532180167, 89478784625,
  89424670521, 89369837885, 89314286746, 89258017130, 89201029061, 89143322562, 89084897653, 89025754352, 88965892674, 88905312631,
  88844014232, 88781997483, 88719262387, 88655808943, 88591637146, 88526746986, 88461138451, 88394811523, 88327766179, 88260002391,
  88191520127, 88122319347, 88052400007, 87981762055, 87910405434, 87838330079, 87765535918, 87692022871, 87617790849, 87542839756,
  87467169485, 87390779921, 87313670937, 87235842395, 87157294147, 87078026032, 86998037875, 86917329487, 86835900664, 86753751186,
  86670880815, 86587289330, 86502976529, 86417942228, 86332186258, 86245708466, 86158508717, 86070586895, 85981942893, 85892576622,
  85802488004, 85711676978, 85620143495, 85527887521, 85434909032, 85341208019, 85246784484, 85151638441, 85055769914, 84959178940,
  84861865565, 84763829846, 84665071849, 84565591651, 84465389336, 84364464998, 84262818739, 84160450669, 84057360905, 83953549573,
  83849016804, 83743762736, 83637787514, 83531091288, 83423674215, 83315536455, 83206678174, 83097099542, 82986800733, 82875781925,
  82764043300, 82651585048, 82538407370, 82424510470, 82309894552, 82194559821, 82078506485, 81961734750, 81844244821, 81726036903,
  81607111206, 81487467938, 81367107305, 81246029510, 81124234755, 81001723237, 80878495150, 80754550686, 80629890032, 80504513372,
  80378420883, 80251612739, 80124089107, 79995850150, 79866896025, 79737226881, 79606842864, 79475744113, 79343930759, 79211402925,
  79078160724, 78944204261, 78809533630, 78674148917, 78538050196, 78401237529, 78263710968, 78125470554, 77986516314, 77846848261,
  77706466398, 77565370712, 77423561177, 77281037751, 77137800375, 76993848976, 76849183462, 76703803724, 76557709635, 76410901049,
  76263377800, 76115139703, 75966186550, 75816518112, 75666134137, 75515034350, 75363218451, 75210686114, 75057436987, 74903470691,
  74748786817, 74593384928, 74437264555, 74280425199, 74122866325, 73964587364, 73805587710, 73645866718, 73485423704, 73324257940,
  73162368655, 72999755033, 72836416208, 72672351264, 72507559229, 72342039074, 72175789711, 72008809986, 71841098676, 71672654485,
  71503476039, 71333561879, 71162910453, 70991520111, 70819389091, 70646515511, 70472897355, 70298532454, 70123418463, 69947552827,
  69770937669, 69593575157, 69415467340, 69236616103, 69057023379, 68876691064, 68695621737, 68513816617, 68331277528, 68148006263,
  67964004572, 67779274170, 67593816734, 67407633904, 67220727283, 67033098391, 66844748756, 66655679867, 66465893178, 66275390103,
  66084172019, 65892240217, 65699595997, 65506240622, 65312175317, 65117401267, 64921919569, 64725731331, 64528837622, 64331239472,
  64132937871, 63933933770, 63734228080, 63533821670, 63332715318, 63130909813, 62928405902, 62725204296, 62521305658, 62316710613,
  62111420418, 61905436846, 61698760261, 61491391100, 61283329638, 61074576108, 60865130815, 60654993900, 60444165458, 60232646269,
  60020436329, 59807535586, 59593943940, 59379661243, 59164687297, 58949021854, 58732664748, 58515615628, 58297874091, 58079439680,
  57860312023, 57640490554, 57419974651, 57198763780, 56976857203, 56754254566, 56530955157, 56306958053, 56082262269, 55856866755,
  55630770397, 55403972174, 55176470837, 54948265065, 54719353468, 54489734583, 54259407044, 54028369235, 53796619460, 53564155943,
  53330977090, 53097081093, 52862465657, 52627128814, 52391068410, 52154282021, 51916767441, 51678522016, 51439543389, 51199828646,
  50959375059, 50718179699, 50476239500, 50233551298, 49990111765, 49745917404, 49500964599, 49255249580, 49008768417, 48761517028,
  48513491115, 48264686380, 48015098135, 47764721480, 47513551298, 47261582234, 47008808681, 46755224770, 46500824341, 46245600932,
  45989547752, 45732657743, 45474923348, 45216336594, 44956889053, 44696571796, 44435375342, 44173289603, 43910303811, 43646406468,
  43381585156, 43115826468, 42849115854, 42581437418, 42312773673, 42043105178, 41772410089, 41500663495, 41227835699, 40954532255,
  40680761085, 40406508810, 40131756446, 39856511934, 39580772393, 39304628519, 39027906010, 38750685155, 38472962940, 38194736313,
  37916002178, 37636757398, 37356998790, 37076723129, 36795921239, 36514595708, 36232743168, 35950360201, 35667443340, 35383989066,
  35099987616, 34815441563, 34530347226, 34244700879, 33958498714, 33671730408, 33384398522, 33096499090, 32808028058, 32518981317,
  32229354691, 31939143938, 31648344742, 31356945788, 31064949549, 30772351487, 30479146983, 30185331337, 29890899768, 29595935182,
  29300505957, 29004430755, 28707719188, 28410350977, 28112320622, 27813637909, 27514281751, 27214246355, 26913620837, 26612304005,
  26310289678, 26007571580, 25704143273, 25399998202, 25095129690, 24789548033, 24483229070, 24176165679, 23868350544, 23559794220,
  23250471026, 22940373173, 22629511369, 22317858676, 22005464287, 21692281343, 21378281588, 21063456017, 20747795352, 20431290097,
  20113951362, 19795748236, 19476670437, 19156707425, 18835848319, 18514104431, 18191441747, 17867848410, 17543312232, 17217854954,
  16891447428, 16564024270, 16235626028, 15906226230, 15575787761, 15244336480, 14911812227, 14578250426, 14243576682, 13907812196,
  13570928176, 13232903799, 12893723155, 12553361971, 12211794770, 11869002655, 11524961991, 11179648278, 10833037792, 10485098222,
  10135825532, 9785164391, 9433082970, 9079547710, 8724522879, 8367970281, 8009850136, 7650118889, 7288731115, 6925637475,
  6560796523, 6194136395, 5825595293, 5455106188, 5082595558, 4707982714, 4331179231, 3952086547, 3570599102, 3186585801,
  2799905679, 2410396634, 2017869080, 1622100496, 1222819222, 819693480, 412302803, 0]

private def c169_out : List Nat :=
[0, 340928418, 681220901, 1020877167, 1359896934, 1698279922, 2036025850, 2373134440, 2709605412, 3045438489,
  3380633393, 3715189848, 4049107578, 4382386308, 4715025763, 5047025670, 5378385756, 5709105748, 6039185374, 6368624364,
  6697422447, 7025579353, 7353094814, 7679968561, 8006200327, 8331789845, 8656736849, 8981041073, 9304702253, 9627720124,
  9950094423, 10271824888, 10592911256, 10913353266, 11233150657, 11552303169, 11870810543, 12188672521, 12505888844, 12822459256,
  13138383499, 13453661318, 13768292458, 14082276664, 14395613683, 14708303261, 15020345146, 15331739086, 15642484830, 15952582127,
  16262030728, 16570830384, 16878980846, 17186481867, 17493333200, 17799534598, 18105085816, 18409986608, 18714236731, 19017835940,
  19320783993, 19623080648, 19924725662, 20225718795, 20526059807, 20825748458, 21124784509, 21423167722, 21720897859, 22017974683,
  22314397958, 22610167448, 22905282919, 23199744136, 23493550866, 23786702875, 24079199932, 24371041805, 24662228262, 24952759074,
  25242634011, 25531852844, 25820415345, 26108321286, 26395570440, 26682162581, 26968097483, 27253374921, 27537994671, 27821956509,
  28105260212, 28387905558, 28669892325, 28951220292, 29231889239, 29511898945, 29791249192, 30069939761, 30347970435, 30625340996,
  30902051228, 31178100915, 31453489841, 31728217792, 32002284554, 32275689914, 32548433660, 32820515579, 33091935460, 33362693092,
  33632788265, 33902220769, 34170990396, 34439096938, 34706540187, 34973319936, 35239435979, 35504888110, 35769676124, 36033799817,
  36297258985, 36560053425, 36822182934, 37083647310, 37344446352, 37604579860, 37864047633, 38122849472, 38380985178, 38638454553,
  38895257399, 39151393519, 39406862717, 39661664797, 39915799563, 40169266821, 40422066377, 40674198038, 40925661611, 41176456904,
  41426583725, 41676041882, 41924831186, 42172951447, 42420402475, 42667184081, 42913296078, 43158738278, 43403510494, 43647612540,
  43891044229, 44133805377, 44375895799, 44617315311, 44858063729, 45098140871, 45337546554, 45576280597, 45814342818, 46051733036,
  46288451072, 46524496746, 46759869879, 46994570292, 47228597808, 47461952250, 47694633441, 47926641205, 48157975366, 48388635749,
  48618622180, 48847934485, 49076572491, 49304536025, 49531824914, 49758438987, 49984378073, 50209642002, 50434230603, 50658143707,
  50881381146, 51103942751, 51325828354, 51547037788, 51767570887, 51987427484, 52206607414, 52425110512, 52642936613, 52860085554,
  53076557171, 53292351302, 53507467784, 53721906456, 53935667157, 54148749726, 54361154003, 54572879829, 54783927045, 54994295493,
  55203985015, 55412995453, 55621326651, 55828978453, 56035950703, 56242243247, 56447855929, 56652788596, 56857041095, 57060613272,
  57263504976, 57465716054, 57667246355, 57868095729, 58068264026, 58267751096, 58466556789, 58664680958, 58862123454, 59058884130,
  59254962839, 59450359435, 59645073771, 59839105703, 60032455085, 60225121774, 60417105625, 60608406495, 60799024242, 60988958723,
  61178209796, 61366777320, 61554661155, 61741861160, 61928377195, 62114209121, 62299356800, 62483820093, 62667598862, 62850692970,
  63033102279, 63214826654, 63395865958, 63576220056, 63755888813, 63934872094, 64113169764, 64290781690, 64467707739, 64643947777,
  64819501672, 64994369291, 65168550503, 65342045176, 65514853179, 65686974382, 65858408654, 66029155865, 66199215886, 66368588587,
  66537273840, 66705271516, 66872581487, 67039203626, 67205137805, 67370383897, 67534941776, 67698811316, 67861992390, 68024484874,
  68186288642, 68347403570, 68507829534, 68667566410, 68826614074, 68984972403, 69142641275, 69299620568, 69455910159, 69611509927,
  69766419752, 69920639512, 70074169088, 70227008359, 70379157207, 70530615512, 70681383156, 70831460021, 70980845990, 71129540945,
  71277544770, 71424857349, 71571478565, 71717408304, 71862646450, 72007192890, 72151047509, 72294210194, 72436680832, 72578459311,
  72719545519, 72859939344, 72999640676, 73138649404, 73276965418, 73414588608, 73551518866, 73687756083, 73823300152, 73958150964,
  74092308414, 74225772394, 74358542799, 74490619524, 74622002463, 74752691513, 74882686569, 75011987529, 75140594289, 75268506748,
  75395724803, 75522248354, 75648077300, 75773211541, 75897650977, 76021395509, 76144445038, 76266799467, 76388458697, 76509422632,
  76629691175, 76749264230, 76868141701, 76986323493, 77103809511, 77220599661, 77336693849, 77452091982, 77566793967, 77680799712,
  77794109124, 77906722112, 78018638585, 78129858451, 78240381620, 78350208003, 78459337509, 78567770049, 78675505534, 78782543875,
  78888884983, 78994528771, 79099475150, 79203724033, 79307275332, 79410128960, 79512284830, 79613742854, 79714502946, 79814565019,
  79913928987, 80012594763, 80110562260, 80207831392, 80304402072, 80400274213, 80495447729, 80589922532, 80683698536, 80776775653,
  80869153795, 80960832874, 81051812802, 81142093490, 81231674849, 81320556789, 81408739219, 81496222049, 81583005189, 81669088548,
  81754472034, 81839155557, 81923139025, 82006422347, 82089005432, 82170888189, 82252070527, 82332552356, 82412333585, 82491414124,
  82569793884, 82647472775, 82724450709, 82800727597, 82876303351, 82951177883, 83025351107, 83098822936, 83171593285, 83243662069,
  83315029203, 83385694604, 83455658189, 83524919875, 83593479582, 83661337228, 83728492734, 83794946021, 83860697011, 83925745627,
  83990091792, 84053735430, 84116676468, 84178914831, 84240450447, 84301283244, 84361413151, 84420840098, 84479564017, 84537584840,
  84594902499, 84651516930, 84707428067, 84762635846, 84817140205, 84870941081, 84924038414, 84976432143, 85028122210, 85079108557,
  85129391126, 85178969862, 85227844709, 85276015612, 85323482519, 85370245376, 85416304131, 85461658733, 85506309132, 85550255279,
  85593497124, 85636034619, 85677867717, 85718996371, 85759420535, 85799140163, 85838155210, 85876465631, 85914071382, 85950972420,
  85987168701, 86022660182, 86057446821, 86091528575, 86124905401, 86157577258, 86189544104, 86220805896, 86251362593, 86281214153,
  86310360533, 86338801692, 86366537586, 86393568173, 86419893410, 86445513253, 86470427657, 86494636578, 86518139970, 86540937787,
  86563029981, 86584416505, 86605097309, 86625072343, 86644341556, 86662904895, 86680762305, 86697913731, 86714359115, 86730098399,
  86745131521, 86759458418, 86773079025, 86785993274, 86798201095, 86809702416, 86820497161, 86830585252, 86839966607, 86848641142,
  86856608768, 86863869394, 86870422923, 86876269255, 86881408285, 86885839904, 86889563997, 86892580444, 86894889119, 86896489891,
  86897382620, 86897567161, 86897043360, 86895811055, 86893870097, 86891220352, 86887861702, 86883794041, 86879017275, 86873531322,
  86867336112, 86860431586, 86852817696, 86844494406, 86835461691, 86825719536, 86815267936, 86804106897, 86792236436, 86779656578,
  86766367359, 86752368824, 86737661027, 86722244032, 86706117911, 86689282745, 86671738623, 86653485644, 86634523916, 86614853554,
  86594474681, 86573387428, 86551591934, 86529088344, 86505876811, 86481957494, 86457330560, 86431996181, 86405954536, 86379205812,
  86351750200, 86323587897, 86294719106, 86265144037, 86234862904, 86203875928, 86172183333, 86139785349, 86106682210, 86072874159,
  86038361438, 86003144296, 85967222984, 85930597759, 85893268881, 85855236613, 85816501222, 85777062978, 85736922155, 85696079030,
  85654533882, 85612286992, 85569338646, 85525689130, 85481338733, 85436287746, 85390536462, 85344085176, 85296934183, 85249083781,
  85200534269, 85151285946, 85101339112, 85050694069, 84999351118, 84947310562, 84894572703, 84841137844, 84787006286, 84732178332,
  84676654283, 84620434440, 84563519103, 84505908574, 84447603161, 84388603168, 84328908898, 84268520652, 84207438729, 84145663425,
  84083195034, 84020033846, 83956180152, 83891634239, 83826396392, 83760466890, 83693846009, 83626534021, 83558531193, 83489837789,
  83420454068, 83350380284, 83279616685, 83208163515, 83136021012, 83063189409, 82989668932, 82915459803, 82840562237, 82764976445,
  82688702630, 82611740989, 82534091709, 82455754971, 82376730949, 82297019808, 82216621704, 82135536785, 82053765190, 81971307049,
  81888162483, 81804331602, 81719814505, 81634611284, 81548722019, 81462146778, 81374885617, 81286938582, 81198305704, 81108987004,
  81018982489, 80928292152, 80836915973, 80744853917, 80652105934, 80558671959, 80464551912, 80369745695, 80274253194, 80178074278,
  80081208796, 79983656580, 79885417441, 79786491171, 79686877541, 79586576300, 79485587175, 79383909870, 79281544062, 79178489404,
  79074745522, 78970312014, 78865188449, 78759374365, 78652869269, 78545672634, 78437783897, 78329202458, 78219927677, 78109958873,
  77999295319, 77887936243, 77775880820, 77663128172, 77549677362, 77435527389, 77320677182, 77205125594, 77088871392, 76971913248,
  76854249723, 76735879246, 76616803696, 76497025293, 76376546407, 76255368834, 76133494349, 76010924681, 75887661562, 75763706705,
  75639061799, 75513728513, 75387708470, 75261003296, 75133614596, 75005543955, 74876792936, 74747363054, 74617255776, 74486472602,
  74355015064, 74222884565, 74090082459, 73956610188, 73822469147, 73687660735, 73552186474, 73416047664, 73279245554, 73141781402,
  73003656502, 72864872068, 72725429292, 72585329346, 72444573378, 72303162516, 72161097895, 72018380630, 71875011783, 71730992393,
  71586323509, 71441006158, 71295041407, 71148430238, 71001173515, 70853272143, 70704727006, 70555539519, 70405710057, 70255239467,
  70104128574, 69952378180, 69799989065, 69646961983, 69493297667, 69338996826, 69184060111, 69028488183, 68872281680, 68715441217,
  68557967383, 68399860743, 68241121802, 68081751076, 67921749057, 67761116212, 67599852982, 67437959745, 67275436892, 67112284787,
  66948503769, 66784094150, 66619056215, 66453390224, 66287096408, 66120174931, 65952625969, 65784449672, 65615646161, 65446215528,
  65276157836, 65105473639, 64934163892, 64762228471, 64589667310, 64416480223, 64242666993, 64068227462, 63893161347, 63717468334,
  63541148637, 63364201871, 63186627615, 63008425415, 62829594781, 62650135187, 62470046070, 62289326932, 62107977135, 61925996001,
  61743382815, 61560136927, 61376257540, 61191743815, 61006594980, 60820810111, 60634388577, 60447329477, 60259631745, 60071294270,
  59882315891, 59692695399, 59502431657, 59311523352, 59119969118, 58927767535, 58734917126, 58541416490, 58347264033, 58152458100,
  57956996974, 57760879076, 57564102664, 57366665620, 57168566077, 56969802024, 56770371241, 56570271674, 56369500926, 56168056822,
  55965936761, 55763138282, 55559658768, 55355495495, 55150645659, 54945106330, 54738874445, 54531946845, 54324320252, 54115991260,
  53906956344, 53697211808, 53486753954, 53275578777, 53063682108, 52851059603, 52637706733, 52423618768, 52208790771, 51993217575,
  51776893776, 51559813707, 51341971491, 51123360857, 50903975207, 50683807583, 50462850632, 50241096566, 50018537118, 49795163485,
  49570966289, 49345935429, 49120060026, 48893328302, 48665727420, 48437243295, 48207860305, 47977560935, 47746325244, 47514129198,
  47281543611, 47048628322, 46815410577, 46581795954, 46347782651, 46113364580, 45878544165, 45643319547, 45407688845, 45171650160,
  44935197183, 44698332366, 44461053749, 44223359349, 43985247165, 43746710652, 43507743180, 43268351791, 43028543612, 42788298032,
  42547608192, 42306490639, 42064938482, 41822954259, 41580559661, 41337718912, 41094424868, 40850680021, 40606491798, 40361847994,
  40116746179, 39871183885, 39625158634, 39378667906, 39131714255, 38884295133, 38636402786, 38388034558, 38139193037, 37889875534,
  37640089970, 37389822962, 37139055524, 36887795594, 36636040289, 36383880301, 36131141327, 35877903651, 35624164257, 35369920090,
  35115168051, 34859904999, 34604127749, 34347833072, 34091011789, 33833666485, 33575793788, 33317390277, 33058452481, 32798976878,
  32538953701, 32278385519, 32017268648, 31755599357, 31493373835, 31230581755, 30967225673, 30703301621, 30438805538, 30173733312,
  29908080764, 29641843645, 29375017635, 29107591415, 28839567453, 28570941206, 28301708050, 28031863280, 27761402109, 27490407438,
  27218947640, 26946841370, 26674098236, 26400697952, 26126635012, 25851919197, 25576529413, 25300459860, 25023799648, 24746447578,
  24468397462, 24189643017, 23910177798, 23629995242, 23349088663, 23067468352, 22785110138, 22502006890, 22218151284, 21933553866,
  21648188947, 21362048727, 21075143905, 20787447532, 20499008792, 20209780815, 19919735334, 19628863332, 19337155520, 19044602390,
  18751215039, 18456962543, 18161834607, 17865820676, 17568909855, 17271113441, 16972397405, 16672749874, 16372158642, 16070645434,
  15768181081, 15464700182, 15160243265, 14854783837, 14548284761, 14240771874, 13932184991, 13622559512, 13311821016, 12999990675,
  12687039670, 12372947146, 12057697162, 11741265410, 11423626377, 11104761127, 10784645985, 10463256409, 10140568627, 9816550279,
  9491197276, 9164454230, 8836289252, 8506668716, 8175556818, 7842915284, 7508704250, 7172880068, 6835397210, 6496206225,
  6155265540, 5812503151, 5467857102, 5121260185, 4772638674, 4421911643, 4068990391, 3713776031, 3356162612, 2996018563,
  2633202321, 2267551016, 1898874040, 1526947439, 1151497405, 772188577, 388593327, 0]

private def c170_m0 : List Nat :=
[0, 307156567, 613709515, 919658791, 1225004340, 1529746109, 1833884044, 2137418092, 2440348199, 2742674312,
  3044396378, 3345514344, 3646028157, 3945937764, 4245243113, 4543944151, 4842040826, 5139533086, 5436420879, 5732704152,
  6028382854, 6323456933, 6617926338, 6911791017, 7205050918, 7497705991, 7789756184, 8081201447, 8372041729, 8662276979,
  8951907146, 9240932180, 9529352031, 9817166648, 10104375982, 10390979983, 10676978601, 10962371786, 11247159488, 11531341659,
  11814918249, 12097889209, 12380254490, 12662014043, 12943167819, 13223715770, 13503657847, 13782994002, 14061724187, 14339848354,
  14617366455, 14894278442, 15170584268, 15446283885, 15721377245, 15995864302, 16269745008, 16543019316, 16815687180, 17087748553,
  17359203388, 17630051640, 17900293261, 18169928206, 18438956429, 18707377884, 18975192526, 19242400309, 19509001187, 19774995116,
  20040382050, 20305161945, 20569334756, 20832900438, 21095858947, 21358210239, 21619954269, 21881090994, 22141620370, 22401542353,
  22660856900, 22919563968, 23177663513, 23435155492, 23692039863, 23948316583, 24203985610, 24459046901, 24713500414, 24967346108,
  25220583940, 25473213869, 25725235853, 25976649851, 26227455823, 26477653727, 26727243522, 26976225168, 27224598625, 27472363852,
  27719520810, 27966069458, 28212009757, 28457341668, 28702065151, 28946180167, 29189686677, 29432584643, 29674874026, 29916554787,
  30157626889, 30398090294, 30637944963, 30877190860, 31115827946, 31353856185, 31591275540, 31828085974, 32064287450, 32299879932,
  32534863383, 32769237768, 33003003050, 33236159195, 33468706166, 33700643928, 33931972447, 34162691687, 34392801614, 34622302193,
  34851193390, 35079475171, 35307147502, 35534210349, 35760663678, 35986507456, 36211741651, 36436366229, 36660381157, 36883786403,
  37106581934, 37328767718, 37550343723, 37771309917, 37991666268, 38211412745, 38430549317, 38649075952, 38866992619, 39084299288,
  39300995927, 39517082507, 39732558997, 39947425366, 40161681585, 40375327624, 40588363452, 40800789041, 41012604361, 41223809382,
  41434404075, 41644388412, 41853762363, 42062525899, 42270678992, 42478221613, 42685153733, 42891475324, 43097186358, 43302286806,
  43506776641, 43710655834, 43913924357, 44116582183, 44318629283, 44520065630, 44720891197, 44921105956, 45120709879, 45319702939,
  45518085109, 45715856362, 45913016670, 46109566007, 46305504346, 46500831660, 46695547922, 46889653106, 47083147185, 47276030133,
  47468301923, 47659962530, 47851011927, 48041450088, 48231276988, 48420492601, 48609096901, 48797089863, 48984471461, 49171241670,
  49357400466, 49542947823, 49727883716, 49912208121, 50095921013, 50279022368, 50461512162, 50643390371, 50824656971, 51005311938,
  51185355249, 51364786880, 51543606808, 51721815010, 51899411464, 52076396147, 52252769036, 52428530110, 52603679346, 52778216723,
  52952142219, 53125455813, 53298157483, 53470247209, 53641724970, 53812590746, 53982844516, 54152486261, 54321515961, 54489933596,
  54657739147, 54824932596, 54991513923, 55157483110, 55322840139, 55487584993, 55651717653, 55815238102, 55978146324, 56140442301,
  56302126017, 56463197456, 56623656601, 56783503438, 56942737950, 57101360123, 57259369942, 57416767393, 57573552461, 57729725133,
  57885285395, 58040233234, 58194568637, 58348291592, 58501402086, 58653900107, 58805785644, 58957058685, 59107719219, 59257767235,
  59407202723, 59556025673, 59704236076, 59851833921, 59998819200, 60145191904, 60290952024, 60436099552, 60580634480, 60724556800,
  60867866505, 61010563588, 61152648042, 61294119861, 61434979039, 61575225570, 61714859448, 61853880668, 61992289225, 62130085114,
  62267268330, 62403838870, 62539796729, 62675141904, 62809874391, 62943994187, 63077501288, 63210395692, 63342677397, 63474346399,
  63605402697, 63735846289, 63865677172, 63994895345, 64123500807, 64251493556, 64378873591, 64505640910, 64631795513, 64757337398,
  64882266565, 65006583013, 65130286742, 65253377750, 65375856037, 65497721602, 65618974445, 65739614565, 65859641962, 65979056634,
  66097858581, 66216047802, 66333624296, 66450588061, 66566939097, 66682677402, 66797802974, 66912315811, 67026215911, 67139503272,
  67252177890, 67364239763, 67475688887, 67586525259, 67696748874, 67806359727, 67915357813, 68023743126, 68131515660, 68238675407,
  68345222360, 68451156510, 68556477848, 68661186365, 68765282050, 68868764892, 68971634880, 69073892002, 69175536246, 69276567600,
  69376986052, 69476791589, 69575984198, 69674563867, 69772530582, 69869884331, 69966625101, 70062752879, 70158267652, 70253169408,
  70347458135, 70441133821, 70534196454, 70626646022, 70718482515, 70809705921, 70900316230, 70990313433, 71079697519, 71168468480,
  71256626307, 71344170992, 71431102528, 71517420908, 71603126125, 71688218174, 71772697050, 71856562749, 71939815267, 72022454601,
  72104480749, 72185893709, 72266693481, 72346880064, 72426453460, 72505413670, 72583760696, 72661494541, 72738615210, 72815122707,
  72891017038, 72966298209, 73040966228, 73115021103, 73188462843, 73261291458, 73333506958, 73405109355, 73476098662, 73546474892,
  73616238060, 73685388180, 73753925269, 73821849343, 73889160420, 73955858519, 74021943659, 74087415860, 74152275144, 74216521532,
  74280155047, 74343175713, 74405583554, 74467378595, 74528560863, 74589130383, 74649087184, 74708431294, 74767162741, 74825281556,
  74882787768, 74939681409, 74995962511, 75051631106, 75106687227, 75161130909, 75214962185, 75268181091, 75320787662, 75372781934,
  75424163945, 75474933731, 75525091331, 75574636782, 75623570123, 75671891393, 75719600632, 75766697880, 75813183176, 75859056561,
  75904318076, 75948967761, 75993005657, 76036431806, 76079246248, 76121449025, 76163040178, 76204019748, 76244387776, 76284144303,
  76323289371, 76361823020, 76399745290, 76437056221, 76473755853, 76509844226, 76545321378, 76580187348, 76614442174, 76648085893,
  76681118542, 76713540156, 76745350771, 76776550421, 76807139139, 76837116957, 76866483907, 76895240019, 76923385321, 76950919842,
  76977843608, 77004156644, 77029858973, 77054950618, 77079431599, 77103301934, 77126561640, 77149210732, 77171249223, 77192677123,
  77213494441, 77233701183, 77253297354, 77272282954, 77290657982, 77308422434, 77325576303, 77342119580, 77358052251, 77373374300,
  77388085707, 77402186449, 77415676499, 77428555825, 77440824393, 77452482164, 77463529094, 77473965135, 77483790233, 77493004330,
  77501607363, 77509599262, 77516979952, 77523749352, 77529907374, 77535453923, 77540388897, 77544712186, 77548423673, 77551523230,
  77554010720, 77555886016, 77557149001, 77557799567, 77557837620, 77557263073, 77556075848, 77554275876, 77551863095, 77548837451,
  77545198898, 77540947398, 77536082919, 77530605438, 77524514939, 77517811412, 77510494855, 77502565271, 77494022670, 77484867070,
  77475098493, 77464716968, 77453722530, 77442115220, 77429895083, 77417062172, 77403616545, 77389558265, 77374887400, 77359604023,
  77343708213, 77327200051, 77310079625, 77292347026, 77274002348, 77255045691, 77235477158, 77215296856, 77194504896, 77173101391,
  77151086459, 77128460221, 77105222800, 77081374324, 77056914923, 77031844729, 77006163876, 76979872504, 76952970753, 76925458765,
  76897336684, 76868604656, 76839262828, 76809311350, 76778750372, 76747580047, 76715800529, 76683411972, 76650414531, 76616808363,
  76582593625, 76547770476, 76512339073, 76476299574, 76439652138, 76402396924, 76364534090, 76326063795, 76286986196, 76247301450,
  76207009714, 76166111144, 76124605895, 76082494121, 76039775975, 75996451608, 75952521169, 75907984807, 75862842668, 75817094896,
  75770741633, 75723783023, 75676219212, 75628050343, 75579276556, 75529897989, 75479914774, 75429327042, 75378134919, 75326338527,
  75273937987, 75220933415, 75167324924, 75113112621, 75058296608, 75002876982, 74946853835, 74890227254, 74832997321, 74775164110,
  74716727692, 74657688129, 74598045480, 74537799794, 74476951117, 74415499486, 74353444933, 74290787483, 74227527154, 74163663956,
  74099197890, 74034128950, 73968457120, 73902182377, 73835304688, 73767824011, 73699740294, 73631053476, 73561763485, 73491870240,
  73421373648, 73350273606, 73278570001, 73206262706, 73133351584, 73059836485, 72985717245, 72910993689, 72835665627, 72759732856,
  72683195159, 72606052303, 72528304042, 72449950112, 72370990235, 72291424116, 72211251441, 72130471880, 72049085084, 71967090685,
  71884488295, 71801277507, 71717457892, 71633029000, 71547990357, 71462341467, 71376081808, 71289210833, 71201727968, 71113632611,
  71024924131, 70935601867, 70845665125, 70755113179, 70663945267, 70572160589, 70479758307, 70386737540, 70293097364, 70198836808,
  70103954849, 70008450412, 69912322363, 69815569504, 69718190569, 69620184216, 69521549018, 69422283454, 69322385893, 69221854572,
  69120690938, 69018896420, 68916472789, 68813421966, 68709745307, 68605444147, 68500519780, 68394973504, 68288806600, 68182020330,
  68074615937, 67966594621, 67857957587, 67748706024, 67638841100, 67528363967, 67417275729, 67305577446, 67193270213, 67080355160,
  66966833289, 66852705557, 66737973012, 66622636655, 66506697496, 66390156667, 66273015083, 66155273612, 66036933130, 65917994553,
  65798458719, 65678326448, 65557598539, 65436275772, 65314358909, 65191848721, 65068745960, 64945051329, 64820765509, 64695889194,
  64570423058, 64444367817, 64317724104, 64190492437, 64062673378, 63934267468, 63805275779, 63675698350, 63545535694, 63414788301,
  63283456643, 63151541168, 63019042305, 62885960460, 62752296020, 62618049314, 62483220684, 62347810451, 62211818914, 62075246349,
  61938093011, 61800359095, 61662044810, 61523150343, 61383675857, 61243621491, 61102987325, 60961773451, 60819979938, 60677606831,
  60534654150, 60391121891, 60247010024, 60102318495, 59957047183, 59811195982, 59664764761, 59517753361, 59370161598, 59221989259,
  59073236621, 58923904362, 58773992089, 58623499467, 58472426045, 58320771341, 58168534934, 58015716281, 57862314808, 57708330469,
  57553762624, 57398610598, 57242873685, 57086551144, 56929642200, 56772146044, 56614061932, 56455388981, 56296126273, 56136272851,
  55975827827, 55814790166, 55653158793, 55490932703, 55328110738, 55164692037, 55000675467, 54836059736, 54670843507, 54505025396,
  54338603970, 54171577872, 54003945569, 53835705477, 53666855960, 53497395327, 53327321963, 53156634063, 52985329763, 52813407137,
  52640864400, 52467699603, 52293910427, 52119494803, 51944450519, 51768775157, 51592466466, 51415521853, 51237938951, 51059714966,
  50880847247, 50701332989, 50521169279, 50340353130, 50158881428, 49976750927, 49793958290, 49610500059, 49426372653, 49241572372,
  49056095347, 48869937708, 48683095281, 48495563731, 48307338549, 48118415043, 47928788322, 47738453291, 47547404627, 47355636771,
  47163143906, 46969920004, 46775958650, 46581253101, 46385796259, 46189580634, 45992598304, 45794840872, 45596299409, 45396964414,
  45196825669, 44995872183, 44794092072, 44591472401, 44387998993, 44183656143, 43978426267, 43772289369, 43565221383, 43357765596,
  43149920268, 42941745238, 42733267752, 42524393389, 42315120346, 42105442534, 41895362378, 41684878019, 41473987577, 41262689151,
  41050976434, 40838851877, 40626313519, 40413359379, 40199987455, 39986191201, 39771963988, 39557312859, 39342244939, 39126739618,
  38910790037, 38694412744, 38477600846, 38260356883, 38042702545, 37824602056, 37606048271, 37387043683, 37167595719, 36947692175,
  36727330620, 36506508585, 36285223593, 36063473124, 35841259733, 35618580871, 35395428784, 35171800816, 34947699555, 34723122312,
  34498077007, 34272550259, 34046523080, 33820003410, 33592988365, 33365568637, 33137569923, 32909072506, 32680073372, 32450569464,
  32220557685, 31990034893, 31758997903, 31527443485, 31295362462, 31062757417, 30829624979, 30595961727, 30361764191, 30127028847,
  29891745930, 29655918008, 29419541396, 29182612365, 28945127103, 28707075283, 28468459461, 28229275668, 27989519845, 27749187879,
  27508275590, 27266778730, 27024692979, 26782007018, 26538723315, 26294837327, 26050344430, 25805239919, 25559519008, 25313264597,
  25066545058, 24819179048, 24571176173, 24322516149, 24073193469, 23823217914, 23572568390, 23321239097, 23069319145, 22816707334,
  22563397478, 22309383292, 22054658332, 21799216035, 21543049716, 21286169664, 21028551709, 20770188721, 20511073375, 20251216217,
  19990591557, 19729191596, 19467027033, 19204070920, 18940372439, 18675884721, 18410579499, 18144447757, 17877480205, 17609667334,
  17341020242, 17071508005, 16801120328, 16529846656, 16257676095, 15984619941, 15710644164, 15435736892, 15159885920, 14883112972,
  14605388879, 14326648240, 14046931583, 13766212414, 13484453598, 13201680970, 12917834347, 12632949128, 12346950891, 12059860810,
  11771650064, 11482297800, 11191788076, 10900096584, 10607197810, 10313072820, 10017697938, 9721048621, 9423101098, 9123823010,
  8823210267, 8521207481, 8217782762, 7912902486, 7606530847, 7298629573, 6989158799, 6678074877, 6365332279, 6050881553,
  5734681127, 5416658998, 5096753208, 4774896550, 4451015298, 4125028526, 3796847533, 3466373433, 3133500274, 2798096484,
  2460020502, 2119109457, 1775172741, 1427986400, 1077276625, 722708057, 363853067, 0]

private def c170_out : List Nat :=
[0, 303606696, 606613766, 909021186, 1210828933, 1512036984, 1812645316, 2112653907, 2412062734, 2710871774,
  3009081004, 3306690402, 3603699946, 3900109613, 4195919380, 4491129225, 4785739126, 5079749060, 5373159005, 5665968940,
  5958178841, 6249788687, 6540798456, 6831208126, 7121017675, 7410227081, 7698836322, 7986845376, 8274254222, 8561062838,
  8847271202, 9132879293, 9417887089, 9702294569, 9986101711, 10269308494, 10551914897, 10833920898, 11115326476, 11396131610,
  11676336279, 11955940461, 12234944136, 12513347282, 12791149879, 13068351906, 13344953342, 13620954166, 13896354357, 14171153895,
  14445352759, 14718950928, 14991948382, 15264345101, 15536141064, 15807336251, 16077930641, 16347924214, 16617316950, 16886108829,
  17154299831, 17421889936, 17688879124, 17955267375, 18221054669, 18486240986, 18750826307, 19014810612, 19278193881, 19540976095,
  19803157234, 20064737279, 20325716211, 20586094011, 20845870659, 21105046136, 21363620423, 21621593501, 21878965351, 22135735955,
  22391905293, 22647473347, 22902440099, 23156805529, 23410569620, 23663732353, 23916293709, 24168253671, 24419612220, 24670369338,
  24920525008, 25170079211, 25419031929, 25667383145, 25915132841, 26162281000, 26408827604, 26654772636, 26900116078, 27144857913,
  27388998124, 27632536694, 27875473606, 28117808844, 28359542390, 28600674228, 28841204341, 29081132713, 29320459327, 29559184168,
  29797307219, 30034828463, 30271747885, 30508065469, 30743781199, 30978895060, 31213407036, 31447317111, 31680625270, 31913331497,
  32145435778, 32376938097, 32607838439, 32838136790, 33067833134, 33296927457, 33525419744, 33753309981, 33980598153, 34207284246,
  34433368246, 34658850139, 34883729910, 35108007546, 35331683032, 35554756355, 35777227502, 35999096459, 36220363212, 36441027748,
  36661090053, 36880550115, 37099407920, 37317663455, 37535316707, 37752367664, 37968816312, 38184662639, 38399906632, 38614548278,
  38828587565, 39042024481, 39254859013, 39467091149, 39678720876, 39889748182, 40100173056, 40309995484, 40519215455, 40727832957,
  40935847978, 41143260506, 41350070528, 41556278033, 41761883009, 41966885444, 42171285326, 42375082643, 42578277383, 42780869534,
  42982859085, 43184246023, 43385030336, 43585212013, 43784791042, 43983767410, 44182141106, 44379912117, 44577080432, 44773646039,
  44969608925, 45164969079, 45359726489, 45553881142, 45747433027, 45940382131, 46132728443, 46324471950, 46515612641, 46706150503,
  46896085524, 47085417693, 47274146997, 47462273424, 47649796963, 47836717601, 48023035327, 48208750128, 48393861993, 48578370910,
  48762276867, 48945579852, 49128279854, 49310376861, 49491870861, 49672761843, 49853049795, 50032734706, 50211816564, 50390295358,
  50568171077, 50745443710, 50922113245, 51098179672, 51273642980, 51448503158, 51622760195, 51796414080, 51969464803, 52141912354,
  52313756722, 52484997898, 52655635871, 52825670631, 52995102169, 53163930474, 53332155538, 53499777351, 53666795904, 53833211187,
  53999023192, 54164231910, 54328837332, 54492839450, 54656238256, 54819033741, 54981225898, 55142814719, 55303800196, 55464182322,
  55623961090, 55783136492, 55941708522, 56099677173, 56257042438, 56413804312, 56569962788, 56725517860, 56880469523, 57034817771,
  57188562599, 57341704002, 57494241975, 57646176514, 57797507614, 57948235271, 58098359481, 58247880240, 58396797544, 58545111390,
  58692821775, 58839928696, 58986432151, 59132332137, 59277628651, 59422321692, 59566411257, 59709897345, 59852779955, 59995059085,
  60136734734, 60277806901, 60418275586, 60558140788, 60697402507, 60836060743, 60974115496, 61111566766, 61248414554, 61384658860,
  61520299685, 61655337030, 61789770896, 61923601284, 62056828196, 62189451633, 62321471597, 62452888090, 62583701113, 62713910669,
  62843516759, 62972519386, 63100918552, 63228714259, 63355906510, 63482495307, 63608480653, 63733862550, 63858641000, 63982816006,
  64106387571, 64229355697, 64351720386, 64473481641, 64594639464, 64715193858, 64835144824, 64954492365, 65073236482, 65191377178,
  65308914454, 65425848311, 65542178750, 65657905773, 65773029380, 65887549572, 66001466348, 66114779709, 66227489654, 66339596182,
  66451099292, 66561998982, 66672295250, 66781988094, 66891077510, 66999563494, 67107446042, 67214725149, 67321400809, 67427473016,
  67532941763, 67637807041, 67742068842, 67845727157, 67948781975, 68051233285, 68153081077, 68254325338, 68354966057, 68455003221,
  68554436817, 68653266832, 68751493253, 68849116067, 68946135260, 69042550818, 69138362727, 69233570974, 69328175545, 69422176427,
  69515573606, 69608367068, 69700556801, 69792142791, 69883125025, 69973503491, 70063278177, 70152449071, 70241016161, 70328979436,
  70416338885, 70503094498, 70589246266, 70674794178, 70759738226, 70844078402, 70927814698, 71010947107, 71093475622, 71175400237,
  71256720947, 71337437747, 71417550632, 71497059600, 71575964647, 71654265772, 71731962973, 71809056249, 71885545601, 71961431029,
  72036712535, 72111390121, 72185463791, 72258933548, 72331799396, 72404061341, 72475719389, 72546773547, 72617223823, 72687070225,
  72756312763, 72824951446, 72892986285, 72960417292, 73027244479, 73093467859, 73159087446, 73224103254, 73288515299, 73352323597,
  73415528165, 73478129020, 73540126181, 73601519667, 73662309497, 73722495692, 73782078273, 73841057261, 73899432679, 73957204550,
  74014372898, 74070937746, 74126899120, 74182257045, 74237011547, 74291162653, 74344710390, 74397654785, 74449995867, 74501733664,
  74552868206, 74603399522, 74653327642, 74702652597, 74751374417, 74799493133, 74847008777, 74893921380, 74940230974, 74985937591,
  75031041263, 75075542023, 75119439903, 75162734935, 75205427152, 75247516586, 75289003270, 75329887236, 75370168516, 75409847142,
  75448923146, 75487396559, 75525267412, 75562535736, 75599201561, 75635264917, 75670725834, 75705584340, 75739840463, 75773494231,
  75806545671, 75838994808, 75870841668, 75902086275, 75932728651, 75962768819, 75992206800, 76021042614, 76049276280, 76076907814,
  76103937233, 76130364551, 76156189780, 76181412932, 76206034017, 76230053042, 76253470013, 76276284934, 76298497807, 76320108632,
  76341117405, 76361524122, 76381328776, 76400531356, 76419131850, 76437130242, 76454526514, 76471320644, 76487512608, 76503102378,
  76518089922, 76532475205, 76546258189, 76559438830, 76572017082, 76583992893, 76595366207, 76606136965, 76616305101, 76625870544,
  76634833218, 76643193042, 76650949929, 76658103785, 76664654509, 76670601994, 76675946126, 76680686782, 76684823831, 76688357134,
  76691286541, 76693611912, 76695333116, 76696450034, 76696962557, 76696870585, 76696174027, 76694872800, 76692966828, 76690456044,
  76687340387, 76683619806, 76679294255, 76674363696, 76668828098, 76662687437, 76655941696, 76648590864, 76640634936, 76632073914,
  76622907806, 76613136626, 76602760394, 76591779134, 76580192878, 76568001661, 76555205527, 76541804523, 76527798701, 76513188119,
  76497972839, 76482152927, 76465728454, 76448699495, 76431066128, 76412828437, 76393986508, 76374540432, 76354490303, 76333836218,
  76312578277, 76290716585, 76268251249, 76245182380, 76221510090, 76197234494, 76172355710, 76146873861, 76120789069, 76094101459,
  76066811158, 76038918294, 76010422997, 75981325400, 75951625636, 75921323839, 75890420146, 75858914693, 75826807618, 75794099061,
  75760789160, 75726878056, 75692365888, 75657252798, 75621538926, 75585224412, 75548309397, 75510794022, 75472678426, 75433962748,
  75394647127, 75354731700, 75314216604, 75273101975, 75231387948, 75189074655, 75146162228, 75102650797, 75058540489, 75013831430,
  74968523745, 74922617558, 74876112996, 74829010185, 74781309246, 74733010298, 74684113456, 74634618831, 74584526531, 74533836659,
  74482549318, 74430664606, 74378182616, 74325103437, 74271427152, 74217153840, 74162283575, 74106816424, 74050752450, 73994091710,
  73936834255, 73878980129, 73820529372, 73761482015, 73701838084, 73641597598, 73580760571, 73519327009, 73457296911, 73394670268,
  73331447063, 73267627270, 73203210856, 73138197778, 73072587985, 73006381416, 72939578000, 72872177658, 72804180299, 72735585823,
  72666394119, 72596605066, 72526218531, 72455234369, 72383652424, 72311472527, 72238694497, 72165318139, 72091343245, 72016769593,
  71941596948, 71865825058, 71789453658, 71712482467, 71634911188, 71556739506, 71477967090, 71398593591, 71318618642, 71238041856,
  71156862827, 71075081129, 70992696315, 70909707917, 70826115443, 70741918378, 70657116182, 70571708289, 70485694107, 70399073016,
  70311844367, 70224007480, 70135561644, 70046506114, 69956840109, 69866562813, 69775673368, 69684170876, 69592054395, 69499322935,
  69405975456, 69312010865, 69217428010, 69122225675, 69026402576, 68929957353, 68832888561, 68735194661, 68636874004, 68537924811,
  68438348497, 68338146460, 68237320442, 68135872333, 68033803459, 67931115125, 67827808595, 67723885139, 67619346007, 67514192433,
  67408425631, 67302046771, 67195057031, 67087457571, 66979249531, 66870434033, 66761012155, 66650984929, 66540353422, 66429118736,
  66317281847, 66204843684, 66091805268, 65978167573, 65863931583, 65749098404, 65633668923, 65517643982, 65401024432, 65283811163,
  65166004987, 65047606698, 64928617070, 64809036858, 64688866798, 64568107637, 64446760101, 64324824869, 64202302598, 64079193957,
  63955499595, 63831220205, 63706356396, 63580908662, 63454877540, 63328263549, 63201067736, 63073290119, 62944931186, 62815991405,
  62686471224, 62556371070, 62425691348, 62294432443, 62162594718, 62030178480, 61897184049, 61763611725, 61629461784, 61494734482,
  61359430050, 61223548663, 61087090509, 60950055753, 60812444537, 60674256980, 60535493140, 60396153089, 60256236876, 60115744524,
  59974676034, 59833031381, 59690810516, 59548013364, 59404639784, 59260689651, 59116162814, 58971059095, 58825378289, 58679120166,
  58532284983, 58384873398, 58236885000, 58088319435, 57939176232, 57789454892, 57639154975, 57488275920, 57336817134, 57184778554,
  57032159520, 56878959341, 56725177292, 56570812615, 56415864517, 56260332171, 56104214816, 55947511552, 55790221443, 55632343516,
  55473876865, 55314820438, 55155173143, 54994933959, 54834101712, 54672675523, 54510654243, 54348036564, 54184821132, 54021006547,
  53856591361, 53691574200, 53525953516, 53359727709, 53192895127, 53025454063, 52857402887, 52688739779, 52519462859, 52349570186,
  52179059959, 52007930216, 51836178621, 51663803091, 51490801399, 51317171113, 51142909967, 50968015354, 50792484891, 50616315771,
  50439505329, 50262050744, 50083949091, 49905197368, 49725792447, 49545731068, 49365009881, 49183625414, 49001574072, 48818852141,
  48635455739, 48451380983, 48266623686, 48081179499, 47895043900, 47708212184, 47520679448, 47332440583, 47143490253, 46953822887,
  46763432655, 46572313517, 46380459044, 46187862482, 45994516720, 45800414255, 45605547154, 45409907007, 45213484873, 45016271239,
  44818255876, 44619427780, 44419775056, 44219284756, 44017942691, 43815733146, 43612638525, 43408638821, 43203709956, 42998393290,
  42792687083, 42586651174, 42380312809, 42173577567, 41966443645, 41758904954, 41550963919, 41342618681, 41133867360, 40924708055,
  40715134459, 40505149023, 40294749786, 40083934767, 39872701964, 39661044831, 39448956739, 39236444730, 39023515931, 38810149731,
  38596339271, 38382101098, 38167428321, 37952323479, 37736808262, 37520846893, 37304432229, 37087566762, 36870257919, 36652493495,
  36434271061, 36215588147, 35996442276, 35776830928, 35556756658, 35336216916, 35115203949, 34893715102, 34671752961, 34449314839,
  34226408655, 34003021028, 33779132970, 33554752421, 33329876496, 33104595889, 32878736296, 32652378000, 32425517986, 32198153199,
  31970280540, 31741896868, 31512998999, 31283583702, 31053641800, 30823175876, 30592182559, 30360658428, 30128600013, 29896003790,
  29662859994, 29429171193, 29194933702, 28960143792, 28724797650, 28488884951, 28252408250, 28015363578, 27777746876, 27539554031,
  27300780863, 27061423124, 26821476494, 26580929654, 26339785072, 26098038205, 25855684429, 25612719039, 25369137248, 25125021958,
  24880441540, 24635214651, 24389350897, 24142829994, 23895646435, 23647810001, 23399299598, 23150109426, 22900328595, 22649855905,
  22398685169, 22146810104, 21894224265, 21640921089, 21386893891, 21132152960, 20876674126, 20620450259, 20363474034, 20105755996,
  19847270457, 19588009617, 19327984175, 19067167183, 18805607823, 18543259226, 18280093125, 18016100504, 17751272073, 17485598323,
  17219090352, 16951717236, 16683468680, 16414334129, 16144302689, 15873385656, 15601549000, 15328780849, 15055068998, 14780435170,
  14504850198, 14228248679, 13950671143, 13672091095, 13392471399, 13111837892, 12830130390, 12547384292, 12263525176, 11978574216,
  11692502591, 11405289448, 11116918845, 10827366474, 10536606821, 10244620952, 9951385191, 9656874995, 9361066593, 9063927626,
  8765454004, 8465590339, 8164304741, 7861563586, 7557331068, 7251568915, 6944237262, 6635292461, 6324688983, 6012377378,
  5698316073, 5382433064, 5064666395, 4744948858, 4423206727, 4099359076, 3773317204, 3444982225, 3114248187, 2780983518,
  2445046657, 2106274733, 1764477138, 1419429918, 1070859264, 718429816, 361713946, 0]

private def c171_out : List Nat :=
[0, 301916660, 603236795, 903960387, 1204087419, 1503617872, 1802551728, 2100888970, 2398629579, 2695773538,
  2992320829, 3288271434, 3583625336, 3878382517, 4172542959, 4466106644, 4759073555, 5051443675, 5343216986, 5634393470,
  5924973110, 6214955889, 6504341789, 6793130793, 7081322883, 7368918043, 7655916255, 7942317502, 8228121766, 8513329031,
  8797939279, 9081952493, 9365368657, 9648187753, 9930409764, 10212034674, 10493062465, 10773493120, 11053326623, 11332562957,
  11611202105, 11889244050, 12166688776, 12443536266, 12719786503, 12995439471, 13270495153, 13544953532, 13818814592, 14092078317,
  14364744690, 14636813695, 14908285315, 15179159534, 15449436336, 15719115704, 15988197622, 16256682075, 16524569046, 16791858519,
  17058550477, 17324644905, 17590141787, 17855041107, 18119342849, 18383046998, 18646153537, 18908662451, 19170573724, 19431887341,
  19692603286, 19952721543, 20212242097, 20471164933, 20729490035, 20987217388, 21244346976, 21500878785, 21756812799, 22012149003,
  22266887382, 22521027921, 22774570605, 23027515419, 23279862349, 23531611379, 23782762495, 24033315682, 24283270926, 24532628212,
  24781387526, 25029548854, 25277112181, 25524077493, 25770444775, 26016214014, 26261385195, 26505958305, 26749933330, 26993310256,
  27236089069, 27478269755, 27719852301, 27960836693, 28201222918, 28441010962, 28680200812, 28918792455, 29156785878, 29394181067,
  29630978010, 29867176693, 30102777104, 30337779230, 30572183058, 30805988576, 31039195771, 31271804630, 31503815142, 31735227293,
  31966041072, 32196256466, 32425873464, 32654892053, 32883312221, 33111133957, 33338357249, 33564982084, 33791008452, 34016436340,
  34241265738, 34465496633, 34689129015, 34912162872, 35134598193, 35356434967, 35577673182, 35798312828, 36018353894, 36237796368,
  36456640240, 36674885499, 36892532135, 37109580136, 37326029492, 37541880193, 37757132228, 37971785586, 38185840257, 38399296231,
  38612153497, 38824412045, 39036071864, 39247132944, 39457595275, 39667458847, 39876723649, 40085389671, 40293456903, 40500925335,
  40707794956, 40914065757, 41119737726, 41324810854, 41529285130, 41733160544, 41936437086, 42139114745, 42341193510, 42542673372,
  42743554320, 42943836343, 43143519431, 43342603573, 43541088758, 43738974976, 43936262217, 44132950469, 44329039722, 44524529966,
  44719421189, 44913713381, 45107406531, 45300500628, 45492995661, 45684891619, 45876188491, 46066886267, 46256984935, 46446484485,
  46635384906, 46823686187, 47011388316, 47198491283, 47384995077, 47570899688, 47756205104, 47940911314, 48125018308, 48308526074,
  48491434602, 48673743881, 48855453901, 49036564650, 49217076118, 49396988295, 49576301170, 49755014732, 49933128971, 50110643876,
  50287559437, 50463875644, 50639592487, 50814709956, 50989228040, 51163146730, 51336466016, 51509185888, 51681306336, 51852827351,
  52023748924, 52194071045, 52363793704, 52532916893, 52701440603, 52869364825, 53036689550, 53203414769, 53369540474, 53535066657,
  53699993309, 53864320422, 54028047989, 54191176001, 54353704451, 54515633332, 54676962636, 54837692356, 54997822485, 55157353016,
  55316283943, 55474615259, 55632346957, 55789479032, 55946011478, 56101944288, 56257277458, 56412010981, 56566144853, 56719679068,
  56872613621, 57024948508, 57176683724, 57327819265, 57478355127, 57628291306, 57777627798, 57926364599, 58074501706, 58222039116,
  58368976826, 58515314833, 58661053134, 58806191726, 58950730608, 59094669777, 59238009231, 59380748969, 59522888989, 59664429289,
  59805369868, 59945710725, 60085451859, 60224593269, 60363134955, 60501076916, 60638419152, 60775161662, 60911304446, 61046847504,
  61181790837, 61316134444, 61449878326, 61583022483, 61715566916, 61847511625, 61978856611, 62109601875, 62239747418, 62369293240,
  62498239342, 62626585725, 62754332391, 62881479339, 63008026571, 63133974088, 63259321891, 63384069980, 63508218356, 63631767020,
  63754715973, 63877065215, 63998814746, 64119964567, 64240514677, 64360465077, 64479815767, 64598566746, 64716718013, 64834269567,
  64951221407, 65067573532, 65183325940, 65298478629, 65413031597, 65526984840, 65640338355, 65753092139, 65865246187, 65976800495,
  66087755058, 66198109869, 66307864923, 66417020212, 66525575729, 66633531465, 66740887410, 66847643555, 66953799889, 67059356400,
  67164313077, 67268669906, 67372426874, 67475583967, 67578141171, 67680098471, 67781455853, 67882213301, 67982370800, 68081928334,
  68180885888, 68279243445, 68377000990, 68474158507, 68570715979, 68666673391, 68762030727, 68856787971, 68950945108, 69044502123,
  69137459000, 69229815724, 69321572281, 69412728657, 69503284837, 69593240808, 69682596557, 69771352071, 69859507338, 69947062345,
  70034017082, 70120371537, 70206125701, 70291279563, 70375833114, 70459786346, 70543139251, 70625891821, 70708044049, 70789595929,
  70870547456, 70950898625, 71030649432, 71109799873, 71188349946, 71266299649, 71343648980, 71420397939, 71496546526, 71572094742,
  71647042588, 71721390067, 71795137182, 71868283938, 71940830338, 72012776389, 72084122096, 72154867467, 72225012509, 72294557231,
  72363501642, 72431845752, 72499589572, 72566733113, 72633276388, 72699219409, 72764562191, 72829304747, 72893447093, 72956989245,
  73019931219, 73082273033, 73144014704, 73205156251, 73265697693, 73325639050, 73384980342, 73443721590, 73501862816, 73559404042,
  73616345291, 73672686587, 73728427953, 73783569413, 73838110993, 73892052718, 73945394614, 73998136707, 74050279024, 74101821593,
  74152764440, 74203107594, 74252851083, 74301994935, 74350539179, 74398483844, 74445828959, 74492574553, 74538720656, 74584267297,
  74629214505, 74673562310, 74717310741, 74760459828, 74803009600, 74844960085, 74886311313, 74927063312, 74967216111, 75006769738,
  75045724220, 75084079585, 75121835859, 75158993069, 75195551240, 75231510397, 75266870565, 75301631767, 75335794026, 75369357364,
  75402321801, 75434687358, 75466454054, 75497621907, 75528190933, 75558161148, 75587532566, 75616305200, 75644479061, 75672054159,
  75699030502, 75725408096, 75751186946, 75776367055, 75800948424, 75824931051, 75848314934, 75871100066, 75893286440, 75914874045,
  75935862869, 75956252896, 75976044107, 75995236481, 76013829994, 76031824619, 76049220325, 76066017078, 76082214840, 76097813569,
  76112813220, 76127213744, 76141015087, 76154217191, 76166819993, 76178823426, 76190227417, 76201031888, 76211236755, 76220841929,
  76229847314, 76238252808, 76246058302, 76253263679, 76259868816, 76265873581, 76271277832, 76276081419, 76280284201, 76283886045,
  76286886828, 76289286437, 76291084770, 76292281734, 76292877244, 76292871222, 76292263598, 76291054311, 76289243305, 76286830533,
  76283815955, 76280199536, 76275981250, 76271161077, 76265739003, 76259715021, 76253089130, 76245861334, 76238031644, 76229600077,
  76220566654, 76210931403, 76200694356, 76189855552, 76178415035, 76166372854, 76153729062, 76140483718, 76126636884, 76112188628,
  76097139021, 76081488138, 76065236058, 76048382864, 76030928643, 76012873484, 75994217481, 75974960731, 75955103334, 75934645393,
  75913587014, 75891928306, 75869669381, 75846810352, 75823351335, 75799292452, 75774633823, 75749375571, 75723517820, 75697060697,
  75670004329, 75642348846, 75614094379, 75585241061, 75555789024, 75525738402, 75495089331, 75463841946, 75431996383, 75399552779,
  75366511271, 75332871997, 75298635093, 75263800697, 75228368945, 75192339974, 75155713920, 75118490919, 75080671105, 75042254612,
  75003241572, 74963632117, 74923426378, 74882624483, 74841226560, 74799232734, 74756643129, 74713457866, 74669677065, 74625300846,
  74580329332, 74534762644, 74488600898, 74441844209, 74394492687, 74346546438, 74298005566, 74248870169, 74199140345, 74148816187,
  74097897784, 74046385220, 73994278574, 73941577920, 73888283326, 73834394856, 73779912568, 73724836513, 73669166738, 73612903283,
  73556046183, 73498595464, 73440551148, 73381913249, 73322681776, 73262856732, 73202438110, 73141425898, 73079820073, 73017620606,
  72954827460, 72891440587, 72827459932, 72762885430, 72697717006, 72631954576, 72565598047, 72498647314, 72431102262, 72362962766,
  72294228690, 72224899886, 72154976194, 72084457442, 72013343445, 71941634005, 71869328911, 71796427940, 71722930852, 71648837393,
  71574147296, 71498860277, 71422976036, 71346494257, 71269414607, 71191736735, 71113460272, 71034584830, 70955110001, 70875035358,
  70794360454, 70713084819, 70631207961, 70548729364, 70465648489, 70381964770, 70297677615, 70212786405, 70127290491, 70041189195,
  69954481807, 69867167585, 69779245750, 69690715487, 69601575943, 69511826222, 69421465386, 69330492450, 69238906378, 69146706082,
  69053890416, 68960458171, 68866408071, 68771738763, 68676448812, 68580536688, 68484000753, 68386839241, 68289053551, 68190645067,
  68091615152, 67991965512, 67891698003, 67790813917, 67689314528, 67587201067, 67484474773, 67381136866, 67277188547, 67172631000,
  67067465366, 66961692792, 66855314407, 66748331323, 66640744633, 66532555385, 66423764583, 66314373265, 66204382506, 66093793254,
  65982606410, 65870822968, 65758443875, 65645470088, 65531902685, 65417742528, 65302990433, 65187647225, 65071713768, 64955190850,
  64838079239, 64720379685, 64602092919, 64483219653, 64363760610, 64243716493, 64123087956, 64001875634, 63880080173, 63757702199,
  63634742382, 63511201310, 63387079454, 63262377332, 63137095439, 63011234800, 62884795413, 62757777746, 62630182247, 62502009343,
  62373259441, 62243932926, 62114030164, 61983551499, 61852497219, 61720867625, 61588662998, 61455883597, 61322529658, 61188601396,
  61054098968, 60919022544, 60783372272, 60647148277, 60510350662, 60372979467, 60235034749, 60096516541, 59957424851, 59817759663,
  59677520938, 59536708610, 59395322591, 59253362725, 59110828873, 58967720869, 58824038522, 58679781614, 58534949900, 58389543621,
  58243563418, 58097008866, 57949879600, 57802175138, 57653894968, 57505038639, 57355605579, 57205595185, 57055007379, 56903841493,
  56752096824, 56599772639, 56446868169, 56293382614, 56139315137, 55984664968, 55829431199, 55673612886, 55517209047, 55360218769,
  55202640993, 55044474620, 54885718621, 54726371816, 54566433318, 54405901972, 54244776464, 54083055435, 53920737480, 53757821146,
  53594305055, 53430187654, 53265467340, 53100142458, 52934211298, 52767672227, 52600523422, 52432763001, 52264389022, 52095399682,
  51925793017, 51755566692, 51584718624, 51413246586, 51241148146, 51068421040, 50895062663, 50721070633, 50546442147, 50371174541,
  50195265000, 50018710602, 49841508349, 49663655119, 49485147659, 49305982624, 49126156550, 48945665850, 48764506819, 48582675584,
  48400168271, 48216980704, 48033108547, 47848547291, 47663292244, 47477338519, 47290681023, 47103314437, 46915233209, 46726431529,
  46536903378, 46346642351, 46155641718, 45963894396, 45771392912, 45578129363, 45384095374, 45189282040, 44993679889, 44797278736,
  44600067626, 44402034716, 44203167118, 44003450710, 43802869850, 43601407028, 43399042335, 43195751816, 42992075228, 42788010839,
  42583556909, 42378773277, 42173687189, 41968204223, 41762322577, 41556036163, 41349347405, 41142254444, 40934755399, 40726848371,
  40518527051, 40309793891, 40100646931, 39891084188, 39681103661, 39470698805, 39259862989, 39048603257, 38836926735, 38624812811,
  38412254628, 38199268732, 37985848232, 37771995666, 37557732725, 37343023633, 37127861246, 36912248056, 36696191490, 36479679343,
  36262709185, 36045278548, 35827384954, 35609025883, 35390203889, 35170916424, 34951155734, 34730919163, 34510209299, 34289023453,
  34067369546, 33845234195, 33622598414, 33399470141, 33175846493, 32951818162, 32727210845, 32502104826, 32276497089, 32050384579,
  31823764197, 31596632802, 31368987209, 31140824189, 30912134563, 30682920916, 30453179875, 30222908021, 29992101882, 29760757935,
  29528866415, 29296429890, 29063444675, 28829907041, 28595813176, 28361152753, 28125928328, 27890135933, 27653771507, 27416830938,
  27179310046, 26941204584, 26702510231, 26463215667, 26223323362, 25982828772, 25741727273, 25500014160, 25257684646, 25014821632,
  24771493491, 24527518878, 24282907401, 24037638774, 23791707491, 23545123333, 23297865206, 23049927310, 22801398755, 22552178342,
  22302259883, 22051637095, 21800303533, 21548252634, 21295477712, 21041989058, 20787762500, 20532790909, 20277066960, 20020601199,
  19763367937, 19505359374, 19246586208, 18987021492, 18726714409, 18465618088, 18203704264, 17940963919, 17677387764, 17412966291,
  17147710597, 16881589757, 16614593478, 16346711204, 16077932040, 15808267283, 15537682903, 15266167028, 14993707453, 14720325902,
  14445993206, 14170643964, 13894318704, 13616990933, 13338623514, 13059242284, 12778787058, 12497293236, 12214686397, 11930987713,
  11646168365, 11360207498, 11073089171, 10784789076, 10495281700, 10204548107, 9912564622, 9619306702, 9324750577, 9028863886,
  8731642540, 8433031151, 8132997830, 7831508951, 7528528710, 7224018833, 6917939456, 6610246931, 6300895730, 5989836401,
  5677027373, 5362396641, 5045882248, 4727416988, 4406927133, 4084331759, 3759542164, 3432459461, 3102977699, 2770965307,
  2436280722, 2098761074, 1758215755, 1414420811, 1067102434, 715925263, 360461670, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1007 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 877 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118816869 119737930 1000000 tailC_130_1024 877 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 826300971692 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    826300971692 * 921061 ^ 300 ≤ 16 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 16 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1007, (runPrimalTours 1007 130 1024 300 (gsInitList180 1007)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1007) (b := 130) (epsP := 1024) (s_sub_b := 877) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118816869) (bp := 119737930) (p := 921061) (q := 1000000)
    (D := 1000000000) (A := 826300971692) (B := 16) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 1007 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 838) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 1007 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 837) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1007 170 44000 6 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 837) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1007 170 44000 20 c169_out = c170_out := by
  have ha0 : runPrimalTours 1007 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1007 170 44000 20 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 1007 170 44000 t c169_out) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 1007 170 44000 14 6 c169_out).trans
        ((congrArg (runPrimalTours 1007 170 44000 6) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1007 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 836) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1007 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1007 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 300204610 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1007 W14_D_FIN W14_EPS_172 (runCone 1007 w14OuterCone c171_out) = 300204610 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 300204610 D24 (76833487 * 76833487) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1007 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1007 1007 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1007 1007 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1007, (gsSchedUQ24_180 1007 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1007 w14OuterStages = (runPrimalTours 1007 171 W14_EPS_172 4 (runPrimalTours 1007 170 W14_EPS_172 20 (runPrimalTours 1007 169 W14_EPS_172 3 (runPrimalTours 1007 130 W14_EPS_PRE 300 (gsInitList180 1007))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1007 w14OuterStages = (runPrimalTours 1007 171 44000 4 (runPrimalTours 1007 170 44000 20 (runPrimalTours 1007 169 44000 3 (runPrimalTours 1007 130 1024 300 (gsInitList180 1007))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1007, (runPrimalTours 1007 169 44000 3 (runPrimalTours 1007 130 1024 300 (gsInitList180 1007))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 1007, (runPrimalTours 1007 170 44000 20 (runPrimalTours 1007 169 44000 3 (runPrimalTours 1007 130 1024 300 (gsInitList180 1007)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1007 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1007) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1007) (le_refl 1007)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1007) (le_refl 1007)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 300204610 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1007 W14_D_FIN W14_EPS_172
            (runCone 1007 w14OuterCone (gsSchedUQ24_180 1007 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1007 W14_D_FIN W14_EPS_172 (runCone 1007 w14OuterCone c171_out) := hmono_n
      _ = 300204610 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((300204610 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((76833487 * 76833487 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
