import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 613` Hermite Multiplier (`gamma = 2300037 / 10000 = 230.003700`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x7 -> 171x4 -> 172x18` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `182471716` (`gamma_exact = 230.000368 <= 230.003700`).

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
def W14_GAMMA_NUM : Nat := 2300037
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 7 W14_EPS_172
  , .primal 171 4 W14_EPS_172
  , .primal 172 18 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨343, 172, W14_EPS_172⟩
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
[0, 1545843456, 3086635136, 4622375040, 6153063168, 7678699520, 9199284096, 10714816896, 12225297920, 13730727168,
  15231104640, 16726430336, 18216704256, 19701926400, 21182096768, 22657215360, 24127282176, 25592297216, 27052260480, 28507171968,
  29957031680, 31401839616, 32841595776, 34276300160, 35705952768, 37130553600, 38550102656, 39964599936, 41374045440, 42778439168,
  44177781120, 45572071296, 46961309696, 48345496320, 49724631168, 51098714240, 52467745536, 53831725056, 55190652800, 56544528768,
  57893352960, 59237125376, 60575846016, 61909514880, 63238131968, 64561697280, 65880210816, 67193672576, 68502082560, 69805440768,
  71103747200, 72397001856, 73685204736, 74968355840, 76246455168, 77519502720, 78787498496, 80050442496, 81308334720, 82561175168,
  83808963840, 85051700736, 86289385856, 87522019200, 88749600768, 89972130560, 91189608576, 92402034816, 93609409280, 94811731968,
  96009002880, 97201222016, 98388389376, 99570504960, 100747568768, 101919580800, 103086541056, 104248449536, 105405306240, 106557111168,
  107703864320, 108845565696, 109982215296, 111113813120, 112240359168, 113361853440, 114478295936, 115589686656, 116696025600, 117797312768,
  118893548160, 119984731776, 121070863616, 122151943680, 123227971968, 124298948480, 125364873216, 126425746176, 127481567360, 128532336768,
  129578054400, 130618720256, 131654334336, 132684896640, 133710407168, 134730865920, 135746272896, 136756628096, 137761931520, 138762183168,
  139757383040, 140747531136, 141732627456, 142712672000, 143687664768, 144657605760, 145622494976, 146582332416, 147537118080, 148486851968,
  149431534080, 150371164416, 151305742976, 152235269760, 153159744768, 154079168000, 154993539456, 155902859136, 156807127040, 157706343168,
  158600507520, 159489620096, 160373680896, 161252689920, 162126647168, 162995552640, 163859406336, 164718208256, 165571958400, 166420656768,
  167264303360, 168102898176, 168936441216, 169764932480, 170588371968, 171406759680, 172220095616, 173028379776, 173831612160, 174629792768,
  175422921600, 176210998656, 176994023936, 177771997440, 178544919168, 179312789120, 180075607296, 180833373696, 181586088320, 182333751168,
  183076362240, 183813921536, 184546429056, 185273884800, 185996288768, 186713640960, 187425941376, 188133190016, 188835386880, 189532531968,
  190224625280, 190911666816, 191593656576, 192270594560, 192942480768, 193609315200, 194271097856, 194927828736, 195579507840, 196226135168,
  196867710720, 197504234496, 198135706496, 198762126720, 199383495168, 199999811840, 200611076736, 201217289856, 201818451200, 202414560768,
  203005618560, 203591624576, 204172578816, 204748481280, 205319331968, 205885130880, 206445878016, 207001573376, 207552216960, 208097808768,
  208638348800, 209173837056, 209704273536, 210229658240, 210749991168, 211265272320, 211775501696, 212280679296, 212780805120, 213275879168,
  213765901440, 214250871936, 214730790656, 215205657600, 215675472768, 216140236160, 216599947776, 217054607616, 217504215680, 217948771968,
  218388276480, 218822729216, 219252130176, 219676479360, 220095776768, 220510022400, 220919216256, 221323358336, 221722448640, 222116487168,
  222505473920, 222889408896, 223268292096, 223642123520, 224010903168, 224374631040, 224733307136, 225086931456, 225435504000, 225779024768,
  226117493760, 226450910976, 226779276416, 227102590080, 227420851968, 227734062080, 228042220416, 228345326976, 228643381760, 228936384768,
  229224336000, 229507235456, 229785083136, 230057879040, 230325623168, 230588315520, 230845956096, 231098544896, 231346081920, 231588567168,
  231826000640, 232058382336, 232285712256, 232507990400, 232725216768, 232937391360, 233144514176, 233346585216, 233543604480, 233735571968,
  233922487680, 234104351616, 234281163776, 234452924160, 234619632768, 234781289600, 234937894656, 235089447936, 235235949440, 235377399168,
  235513797120, 235645143296, 235771437696, 235892680320, 236008871168, 236120010240, 236226097536, 236327133056, 236423116800, 236514048768,
  236599928960, 236680757376, 236756534016, 236827258880, 236892931968, 236953553280, 237009122816, 237059640576, 237105106560, 237145520768,
  237180883200, 237211193856, 237236452736, 237256659840, 237271815168, 237281918720, 237286970496, 237286970496, 237281918720, 237271815168,
  237256659840, 237236452736, 237211193856, 237180883200, 237145520768, 237105106560, 237059640576, 237009122816, 236953553280, 236892931968,
  236827258880, 236756534016, 236680757376, 236599928960, 236514048768, 236423116800, 236327133056, 236226097536, 236120010240, 236008871168,
  235892680320, 235771437696, 235645143296, 235513797120, 235377399168, 235235949440, 235089447936, 234937894656, 234781289600, 234619632768,
  234452924160, 234281163776, 234104351616, 233922487680, 233735571968, 233543604480, 233346585216, 233144514176, 232937391360, 232725216768,
  232507990400, 232285712256, 232058382336, 231826000640, 231588567168, 231346081920, 231098544896, 230845956096, 230588315520, 230325623168,
  230057879040, 229785083136, 229507235456, 229224336000, 228936384768, 228643381760, 228345326976, 228042220416, 227734062080, 227420851968,
  227102590080, 226779276416, 226450910976, 226117493760, 225779024768, 225435504000, 225086931456, 224733307136, 224374631040, 224010903168,
  223642123520, 223268292096, 222889408896, 222505473920, 222116487168, 221722448640, 221323358336, 220919216256, 220510022400, 220095776768,
  219676479360, 219252130176, 218822729216, 218388276480, 217948771968, 217504215680, 217054607616, 216599947776, 216140236160, 215675472768,
  215205657600, 214730790656, 214250871936, 213765901440, 213275879168, 212780805120, 212280679296, 211775501696, 211265272320, 210749991168,
  210229658240, 209704273536, 209173837056, 208638348800, 208097808768, 207552216960, 207001573376, 206445878016, 205885130880, 205319331968,
  204748481280, 204172578816, 203591624576, 203005618560, 202414560768, 201818451200, 201217289856, 200611076736, 199999811840, 199383495168,
  198762126720, 198135706496, 197504234496, 196867710720, 196226135168, 195579507840, 194927828736, 194271097856, 193609315200, 192942480768,
  192270594560, 191593656576, 190911666816, 190224625280, 189532531968, 188835386880, 188133190016, 187425941376, 186713640960, 185996288768,
  185273884800, 184546429056, 183813921536, 183076362240, 182333751168, 181586088320, 180833373696, 180075607296, 179312789120, 178544919168,
  177771997440, 176994023936, 176210998656, 175422921600, 174629792768, 173831612160, 173028379776, 172220095616, 171406759680, 170588371968,
  169764932480, 168936441216, 168102898176, 167264303360, 166420656768, 165571958400, 164718208256, 163859406336, 162995552640, 162126647168,
  161252689920, 160373680896, 159489620096, 158600507520, 157706343168, 156807127040, 155902859136, 154993539456, 154079168000, 153159744768,
  152235269760, 151305742976, 150371164416, 149431534080, 148486851968, 147537118080, 146582332416, 145622494976, 144657605760, 143687664768,
  142712672000, 141732627456, 140747531136, 139757383040, 138762183168, 137761931520, 136756628096, 135746272896, 134730865920, 133710407168,
  132684896640, 131654334336, 130618720256, 129578054400, 128532336768, 127481567360, 126425746176, 125364873216, 124298948480, 123227971968,
  122151943680, 121070863616, 119984731776, 118893548160, 117797312768, 116696025600, 115589686656, 114478295936, 113361853440, 112240359168,
  111113813120, 109982215296, 108845565696, 107703864320, 106557111168, 105405306240, 104248449536, 103086541056, 101919580800, 100747568768,
  99570504960, 98388389376, 97201222016, 96009002880, 94811731968, 93609409280, 92402034816, 91189608576, 89972130560, 88749600768,
  87522019200, 86289385856, 85051700736, 83808963840, 82561175168, 81308334720, 80050442496, 78787498496, 77519502720, 76246455168,
  74968355840, 73685204736, 72397001856, 71103747200, 69805440768, 68502082560, 67193672576, 65880210816, 64561697280, 63238131968,
  61909514880, 60575846016, 59237125376, 57893352960, 56544528768, 55190652800, 53831725056, 52467745536, 51098714240, 49724631168,
  48345496320, 46961309696, 45572071296, 44177781120, 42778439168, 41374045440, 39964599936, 38550102656, 37130553600, 35705952768,
  34276300160, 32841595776, 31401839616, 29957031680, 28507171968, 27052260480, 25592297216, 24127282176, 22657215360, 21182096768,
  19701926400, 18216704256, 16726430336, 15231104640, 13730727168, 12225297920, 10714816896, 9199284096, 7678699520, 6153063168,
  4622375040, 3086635136, 1545843456, 0]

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
[0, 221100135, 441480748, 661141835, 880083394, 1098305421, 1315807913, 1532590866, 1748654278, 1963998145,
  2178622464, 2392527232, 2605712446, 2818178103, 3029924200, 3240950735, 3451257705, 3660845108, 3869712941, 4077861203,
  4285289891, 4491999003, 4697988538, 4903258495, 5107808872, 5311639669, 5514750884, 5717142517, 5918814568, 6119767036,
  6319999922, 6519513226, 6718306949, 6916381091, 7113735654, 7310370639, 7506286048, 7701481883, 7895958146, 8089714840,
  8282751968, 8475069532, 8666667537, 8857545985, 9047704881, 9237144229, 9425864033, 9613864299, 9801145031, 9987706234,
  10173547914, 10358670077, 10543072729, 10726755876, 10909719525, 11091963683, 11273488356, 11454293551, 11634379276, 11813745538,
  11992392345, 12170319704, 12347527623, 12524016111, 12699785175, 12874834823, 13049165063, 13222775904, 13395667353, 13567839419,
  13739292109, 13910025431, 14080039394, 14249334004, 14417909269, 14585765196, 14752901792, 14919319064, 15085017018, 15249995660,
  15414254995, 15577795028, 15740615763, 15902717204, 16064099354, 16224762216, 16384705791, 16543930080, 16702435084, 16860220801,
  17017287229, 17173634364, 17329262203, 17484170740, 17638359967, 17791829876, 17944580456, 18096611696, 18247923582, 18398516099,
  18548389230, 18697542958, 18845977264, 18993692129, 19140687532, 19286963453, 19432519870, 19577356761, 19721474104, 19864871877,
  20007550057, 20149508622, 20290747550, 20431266818, 20571066404, 20710146287, 20848506446, 20986146860, 21123067509, 21259268373,
  21394749435, 21529510676, 21663552079, 21796873629, 21929475310, 22061357108, 22192519011, 22322961006, 22452683083, 22581685232,
  22709967445, 22837529715, 22964372036, 23090494404, 23215896816, 23340579270, 23464541766, 23587784304, 23710306888, 23832109521,
  23953192209, 24073554959, 24193197780, 24312120682, 24430323677, 24547806778, 24664570000, 24780613358, 24895936871, 25010540557,
  25124424437, 25237588533, 25350032868, 25461757466, 25572762354, 25683047558, 25792613107, 25901459030, 26009585358, 26116992123,
  26223679357, 26329647093, 26434895366, 26539424211, 26643233665, 26746323764, 26848694546, 26950346049, 27051278311, 27151491372,
  27250985270, 27349760046, 27447815739, 27545152389, 27641770036, 27737668720, 27832848481, 27927309358, 28021051390, 28114074615,
  28206379071, 28297964795, 28388831824, 28478980192, 28568409934, 28657121082, 28745113669, 28832387724, 28918943275, 29004780349,
  29089898971, 29174299163, 29257980945, 29340944334, 29423189346, 29504715993, 29585524284, 29665614226, 29744985820, 29823639066,
  29901573959, 29978790490, 30055288645, 30131068407, 30206129753, 30280472656, 30354097082, 30427002992, 30499190342, 30570659081,
  30641409151, 30711440487, 30780753016, 30849346659, 30917221328, 30984376925, 31050813345, 31116530471, 31181528177, 31245806326,
  31309364769, 31372203344, 31434321877, 31495720179, 31556398047, 31616355260, 31675591579, 31734106784, 31791900674, 31848973064,
  31905323785, 31960952685, 32015859627, 32070044495, 32123507184, 32176247603, 32228265676, 32279561341, 32330134549, 32379985265,
  32429113467, 32477519145, 32525202300, 32572162947, 32618401111, 32663916827, 32708710142, 32752781113, 32796129807, 32838756299,
  32880660674, 32921843026, 32962303458, 33002042078, 33041059005, 33079354363, 33116928284, 33153780906, 33189912374, 33225322839,
  33260012456, 33293981386, 33327229795, 33359757853, 33391565734, 33422653617, 33453021683, 33482670121, 33511599134, 33539808924,
  33567299697, 33594071658, 33620125013, 33645459968, 33670076729, 33693975502, 33717156496, 33739619919, 33761365977, 33782394873,
  33802706808, 33822301980, 33841180583, 33859342809, 33876788846, 33893518876, 33909533077, 33924831623, 33939414682, 33953282416,
  33966434981, 33978872527, 33990595200, 34001603139, 34011896476, 34021475333, 34030339823, 34038490050, 34045926110, 34052648087,
  34058656056, 34063950080, 34068530210, 34072396486, 34075548936, 34077987574, 34079712401, 34080723405, 34081020561, 34080603825,
  34079473140, 34077628431, 34075069607, 34071796559, 34067809160, 34063107265, 34057690707, 34051559300, 34044712837, 34037151089,
  34028873805, 34019880709, 34010171500, 33999745854, 33988603418, 33976743812, 33964166629, 33950871430, 33936857748, 33922125082,
  33906672898, 33890500627, 33873607663, 33855993362, 33837657038, 33818597965, 33798815371, 33778308440, 33757076306, 33735118052,
  33712432707, 33689019243, 33664876570, 33640003535, 33614398915, 33588061415, 33560989660, 33533182190, 33504637455, 33475353803,
  33445329473, 33414562584, 33383051119, 33350792908, 33317785607, 33284026661, 33249518194, 33214262373, 33178261246, 33141516699,
  33104030666, 33065805042, 33026842406, 32987143976, 32946711579, 32905547004, 32863652003, 32821028291, 32777677545, 32733601406,
  32688801476, 32643279274, 32597036329, 32550074131, 32502394132, 32453997747, 32404886353, 32355061241, 32304523712, 32253275028,
  32201316413, 32148649053, 32095274045, 32041192497, 31986405479, 31930914020, 31874719110, 31817821700, 31760222700, 31701922981,
  31642923319, 31583224504, 31522827285, 31461732369, 31399940422, 31337452068, 31274268563, 31210391681, 31145821787, 31080559316,
  31014604545, 30947957705, 30880619102, 30812588877, 30743867125, 30674454627, 30604351378, 30533557326, 30462072371, 30389896365,
  30317029110, 30243470358, 30169219943, 30094277514, 30018642667, 29942314946, 29865293980, 29787579202, 29709169990, 29630065810,
  29550265923, 29469769976, 29388577258, 29306686845, 29224097751, 29140808927, 29056819259, 28972127727, 28886733080, 28800633999,
  28713829093, 28626316898, 28538096049, 28449164930, 28359521846, 28269165020, 28178092857, 28086303551, 27993794805, 27900564653,
  27806610940, 27711931242, 27616523352, 27520384618, 27423512682, 27325904629, 27227557732, 27128469062, 27028635554, 26928054042,
  26826721200, 26724633530, 26621787415, 26518179086, 26413804613, 26308659915, 26202740692, 26096042648, 25988561093, 25880291129,
  25771227637, 25661365263, 25550698401, 25439221180, 25326927441, 25213810723, 25099864234, 24985080916, 24869453212, 24752973149,
  24635632299, 24517421732, 24398331969, 24278352921, 24157473819, 24035683166, 23912968544, 23789316547, 23664712624, 23539140878,
  23412583824, 23285022019, 23156433620, 23026793717, 22896072612, 22764875859, 22633211380, 22501065796, 22368420122, 22235282301,
  22101649451, 21967612268, 21832996451, 21697882286, 21562266762, 21426146825, 21289519381, 21152381291, 21014729374, 20876560403,
  20737865204, 20598646363, 20458900513, 20318624236, 20177814066, 20036466482, 19894571723, 19752132361, 19609144714, 19465605057,
  19321509582, 19176847967, 19031622771, 18885830030, 18739465688, 18592525637, 18445005702, 18296901640, 18148209134, 17998916870,
  17849027321, 17698535950, 17547438137, 17395729182, 17243404304, 17090546409, 16937223875, 16783255363, 16628650486, 16473388965,
  16317465300, 16160889278, 16003639811, 15845711105, 15687192278, 15527982136, 15368074499, 15207463091, 15046141475, 14884103095,
  14721341273, 14557866307, 14393654035, 14228697335, 14062988891, 13896539257, 13729322754, 13561331591, 13392576477, 13223030474,
  13052742775, 12881666521, 12709773457, 12537054577, 12363500603, 12189102039, 12013869995, 11837773559, 11660802451, 11482946129,
  11304193714, 11124556517, 10944000523, 10762513877, 10580084390, 10396733804, 10212432969, 10027116502, 9840824951, 9653531844,
  9465200065, 9275855475, 9085437913, 8893982803, 8701415749, 8507757953, 8312980623, 8117062936, 7919988983, 7721734490,
  7522273980, 7321588555, 7119654581, 6916447559, 6711943763, 6506110884, 6298944884, 6090390433, 5880415703, 5668987134,
  5456068993, 5241623085, 5025609631, 4807985075, 4588703992, 4367717043, 4144982782, 3920429345, 3693994933, 3465612519,
  3235208580, 3002702427, 2768005634, 2531019641, 2291638886, 2049732275, 1805158844, 1557756489, 1307335626, 1053673733,
  796499150, 535480098, 270196112, 0]

private def eVec130 : List Nat :=
[0, 7111042, 14205383, 21282867, 28343340, 35386648, 42412635, 49421151, 56412042, 63385159,
  70340351, 77277468, 84196362, 91096886, 97978893, 104842237, 111686773, 118512356, 125318844, 132106093,
  138873964, 145622313, 152351003, 159059893, 165748846, 172417725, 179066393, 185694714, 192302554, 198889780,
  205456258, 212001857, 218526445, 225029893, 231512071, 237972850, 244412104, 250829705, 257225529, 263599449,
  269951343, 276281086, 282588558, 288873637, 295136203, 301376135, 307593317, 313787629, 319958956, 326107181,
  332232191, 338333870, 344412106, 350466786, 356497800, 362505037, 368488388, 374447744, 380382997, 386294041,
  392180771, 398043080, 403880866, 409694025, 415482455, 421246055, 426984724, 432698364, 438386875, 444050161,
  449688124, 455300668, 460887700, 466449124, 471984848, 477494780, 482978829, 488436903, 493868915, 499274775,
  504654395, 510007690, 515334572, 520634959, 525908764, 531155906, 536376302, 541569871, 546736532, 551876206,
  556988815, 562074280, 567132525, 572163474, 577167051, 582143184, 587091798, 592012821, 596906181, 601771809,
  606609633, 611419587, 616201601, 620955608, 625681544, 630379341, 635048937, 639690268, 644303272, 648887886,
  653444052, 657971708, 662470798, 666941261, 671383044, 675796088, 680180340, 684535745, 688862251, 693159805,
  697428357, 701667857, 705878254, 710059502, 714211552, 718334359, 722427877, 726492061, 730526868, 734532256,
  738508183, 742454609, 746371493, 750258797, 754116483, 757944514, 761742855, 765511470, 769250325, 772959387,
  776638624, 780288005, 783907499, 787497077, 791056711, 794586372, 798086035, 801555673, 804995262, 808404777,
  811784197, 815133497, 818452659, 821741660, 825000482, 828229107, 831427516, 834595692, 837733621, 840841287,
  843918675, 846965773, 849982569, 852969050, 855925206, 858851027, 861746504, 864611630, 867446396, 870250797,
  873024827, 875768481, 878481755, 881164645, 883817151, 886439270, 889031001, 891592345, 894123302, 896623875,
  899094065, 901533876, 903943312, 906322378, 908671080, 910989423, 913277416, 915535065, 917762380, 919959369,
  922126043, 924262414, 926368491, 928444288, 930489818, 932505095, 934490132, 936444946, 938369551, 940263965,
  942128205, 943962288, 945766234, 947540061, 949283790, 950997441, 952681035, 954334595, 955958143, 957551702,
  959115296, 960648949, 962152688, 963626536, 965070522, 966484671, 967869012, 969223572, 970548381, 971843467,
  973108862, 974344594, 975550696, 976727199, 977874135, 978991538, 980079440, 981137876, 982166882, 983166495,
  984136754, 985077697, 985989365, 986871799, 987725043, 988549140, 989344135, 990110073, 990847002, 991554970,
  992234024, 992884216, 993505596, 994098214, 994662125, 995197382, 995704038, 996182149, 996631771, 997052962,
  997445778, 997810278, 998146521, 998454568, 998734480, 998986317, 999210142, 999406017, 999574008, 999714177,
  999826590, 999911312, 999968410, 999997950, 1000000000, 999974628, 999921903, 999841893, 999734669, 999600301,
  999438860, 999250417, 999035043, 998792812, 998523796, 998228068, 997905702, 997556772, 997181353, 996779520,
  996351349, 995896915, 995416294, 994909563, 994376800, 993818081, 993233484, 992623088, 991986970, 991325210,
  990637886, 989925077, 989186864, 988423327, 987634545, 986820598, 985981568, 985117536, 984228582, 983314789,
  982376237, 981413008, 980425186, 979412851, 978376086, 977314974, 976229598, 975120041, 973986385, 972828714,
  971647112, 970441662, 969212448, 967959553, 966683062, 965383058, 964059626, 962712849, 961342813, 959949602,
  958533299, 957093991, 955631760, 954146693, 952638873, 951108386, 949555316, 947979748, 946381767, 944761459,
  943118907, 941454197, 939767414, 938058643, 936327969, 934575477, 932801251, 931005377, 929187939, 927349023,
  925488714, 923607095, 921704252, 919780270, 917835234, 915869227, 913882335, 911874642, 909846232, 907797191,
  905727602, 903637549, 901527117, 899396389, 897245451, 895074385, 892883347, 890672489, 888441965, 886191927,
  883922523, 881633902, 879326214, 876999604, 874654218, 872290201, 869907695, 867506843, 865087786, 862650664,
  860195616, 857722780, 855232293, 852724291, 850198908, 847656277, 845096533, 842519806, 839926226, 837315925,
  834689029, 832045667, 829385966, 826710051, 824018047, 821310078, 818586266, 815846733, 813091601, 810320989,
  807535016, 804733801, 801917461, 799086112, 796239869, 793378848, 790503161, 787612922, 784708242, 781789234,
  778856006, 775908668, 772947329, 769972097, 766983077, 763980378, 760964103, 757934357, 754891244, 751834866,
  748765326, 745682724, 742587162, 739478739, 736357554, 733223705, 730077289, 726918404, 723747145, 720563606,
  717367884, 714160071, 710940261, 707708545, 704465015, 701209763, 697942878, 694664450, 691374568, 688073319,
  684760791, 681437072, 678102246, 674756400, 671399618, 668031985, 664653583, 661264496, 657864806, 654454594,
  651033942, 647602929, 644161636, 640710141, 637248523, 633776860, 630295229, 626803707, 623302369, 619791292,
  616270550, 612740218, 609200369, 605651076, 602092413, 598524451, 594947262, 591360917, 587765485, 584161038,
  580547645, 576925374, 573294293, 569654471, 566005974, 562348870, 558683224, 555009103, 551326570, 547635692,
  543936533, 540229155, 536513623, 532789998, 529058344, 525318722, 521571193, 517815818, 514052658, 510281772,
  506503219, 502717060, 498923352, 495122153, 491313522, 487504891, 483696260, 479887629, 476078998, 472270367,
  468461736, 464653104, 460844472, 457035840, 453227208, 449418576, 445609944, 441801312, 437992680, 434184048,
  430375416, 426566784, 422758152, 418949520, 415140888, 411332256, 407523624, 403714992, 399906360, 396097728,
  392289096, 388480464, 384671832, 380863200, 377054568, 373245936, 369437304, 365628672, 361820040, 358011408,
  354202776, 350394144, 346585512, 342776880, 338968248, 335159616, 331350984, 327542352, 323733720, 319925088,
  316116456, 312307824, 308499192, 304690560, 300881928, 297073296, 293264664, 289456032, 285647400, 281838768,
  278030136, 274221504, 270412872, 266604240, 262795608, 258986976, 255178344, 251369712, 247561080, 243752448,
  239943816, 236135184, 232326552, 228517920, 224709288, 220900656, 217092024, 213283392, 209474760, 205666128,
  201857496, 198048864, 194240232, 190431600, 186622968, 182814336, 179005704, 175197072, 171388440, 167579808,
  163771176, 159962544, 156153912, 152345280, 148536648, 144728016, 140919384, 137110752, 133302120, 129493488,
  125684856, 121876224, 118067592, 114258960, 110450328, 106641696, 102833064, 99024432, 95215800, 91407168,
  87598536, 83789904, 79981272, 76172640, 72364008, 68555376, 64746744, 60938112, 57129480, 53320848,
  49512216, 45703584, 41894952, 38086320, 34277688, 30469056, 26660424, 22851792, 19043160, 15234528,
  11425896, 7617264, 3808632, 0]

private def u130 : List Nat :=
[0, 221100136, 441480749, 661141836, 880083395, 1098305422, 1315807914, 1532590867, 1748654279, 1963998146,
  2178622465, 2392527233, 2605712447, 2818178104, 3029924201, 3240950736, 3451257706, 3660845109, 3869712942, 4077861204,
  4285289892, 4491999004, 4697988539, 4903258496, 5107808873, 5311639670, 5514750885, 5717142518, 5918814569, 6119767037,
  6319999923, 6519513227, 6718306950, 6916381092, 7113735655, 7310370640, 7506286049, 7701481884, 7895958147, 8089714841,
  8282751969, 8475069533, 8666667538, 8857545986, 9047704882, 9237144230, 9425864034, 9613864300, 9801145032, 9987706235,
  10173547915, 10358670078, 10543072730, 10726755877, 10909719526, 11091963684, 11273488357, 11454293552, 11634379277, 11813745539,
  11992392346, 12170319705, 12347527624, 12524016112, 12699785176, 12874834824, 13049165064, 13222775905, 13395667354, 13567839420,
  13739292110, 13910025432, 14080039395, 14249334005, 14417909270, 14585765197, 14752901793, 14919319065, 15085017019, 15249995661,
  15414254996, 15577795029, 15740615764, 15902717205, 16064099355, 16224762217, 16384705792, 16543930081, 16702435085, 16860220802,
  17017287230, 17173634365, 17329262204, 17484170741, 17638359968, 17791829877, 17944580457, 18096611697, 18247923583, 18398516100,
  18548389231, 18697542959, 18845977265, 18993692130, 19140687533, 19286963454, 19432519871, 19577356762, 19721474105, 19864871878,
  20007550058, 20149508623, 20290747551, 20431266819, 20571066405, 20710146288, 20848506447, 20986146861, 21123067510, 21259268374,
  21394749436, 21529510677, 21663552080, 21796873630, 21929475311, 22061357109, 22192519012, 22322961007, 22452683084, 22581685233,
  22709967446, 22837529716, 22964372037, 23090494405, 23215896817, 23340579271, 23464541767, 23587784305, 23710306889, 23832109522,
  23953192210, 24073554960, 24193197781, 24312120683, 24430323678, 24547806779, 24664570001, 24780613359, 24895936872, 25010540558,
  25124424438, 25237588534, 25350032869, 25461757467, 25572762355, 25683047559, 25792613108, 25901459031, 26009585359, 26116992124,
  26223679358, 26329647094, 26434895367, 26539424212, 26643233666, 26746323765, 26848694547, 26950346050, 27051278312, 27151491373,
  27250985271, 27349760047, 27447815740, 27545152390, 27641770037, 27737668721, 27832848482, 27927309359, 28021051391, 28114074616,
  28206379072, 28297964796, 28388831825, 28478980193, 28568409935, 28657121083, 28745113670, 28832387725, 28918943276, 29004780350,
  29089898972, 29174299164, 29257980946, 29340944335, 29423189347, 29504715994, 29585524285, 29665614227, 29744985821, 29823639067,
  29901573960, 29978790491, 30055288646, 30131068408, 30206129754, 30280472657, 30354097083, 30427002993, 30499190343, 30570659082,
  30641409152, 30711440488, 30780753017, 30849346660, 30917221329, 30984376926, 31050813346, 31116530472, 31181528178, 31245806327,
  31309364770, 31372203345, 31434321878, 31495720180, 31556398048, 31616355261, 31675591580, 31734106785, 31791900675, 31848973065,
  31905323786, 31960952686, 32015859628, 32070044496, 32123507185, 32176247604, 32228265677, 32279561342, 32330134550, 32379985266,
  32429113468, 32477519146, 32525202301, 32572162948, 32618401112, 32663916828, 32708710143, 32752781114, 32796129808, 32838756300,
  32880660675, 32921843027, 32962303459, 33002042079, 33041059006, 33079354364, 33116928285, 33153780907, 33189912375, 33225322840,
  33260012457, 33293981387, 33327229796, 33359757854, 33391565735, 33422653618, 33453021684, 33482670122, 33511599135, 33539808925,
  33567299698, 33594071659, 33620125014, 33645459969, 33670076730, 33693975503, 33717156497, 33739619920, 33761365978, 33782394874,
  33802706809, 33822301981, 33841180584, 33859342810, 33876788847, 33893518877, 33909533078, 33924831624, 33939414683, 33953282417,
  33966434982, 33978872528, 33990595201, 34001603140, 34011896477, 34021475334, 34030339824, 34038490051, 34045926111, 34052648088,
  34058656057, 34063950081, 34068530211, 34072396487, 34075548937, 34077987575, 34079712402, 34080723406, 34081020562, 34080603826,
  34079473141, 34077628432, 34075069608, 34071796560, 34067809161, 34063107266, 34057690708, 34051559301, 34044712838, 34037151090,
  34028873806, 34019880710, 34010171501, 33999745855, 33988603419, 33976743813, 33964166630, 33950871431, 33936857749, 33922125083,
  33906672899, 33890500628, 33873607664, 33855993363, 33837657039, 33818597966, 33798815372, 33778308441, 33757076307, 33735118053,
  33712432708, 33689019244, 33664876571, 33640003536, 33614398916, 33588061416, 33560989661, 33533182191, 33504637456, 33475353804,
  33445329474, 33414562585, 33383051120, 33350792909, 33317785608, 33284026662, 33249518195, 33214262374, 33178261247, 33141516700,
  33104030667, 33065805043, 33026842407, 32987143977, 32946711580, 32905547005, 32863652004, 32821028292, 32777677546, 32733601407,
  32688801477, 32643279275, 32597036330, 32550074132, 32502394133, 32453997748, 32404886354, 32355061242, 32304523713, 32253275029,
  32201316414, 32148649054, 32095274046, 32041192498, 31986405480, 31930914021, 31874719111, 31817821701, 31760222701, 31701922982,
  31642923320, 31583224505, 31522827286, 31461732370, 31399940423, 31337452069, 31274268564, 31210391682, 31145821788, 31080559317,
  31014604546, 30947957706, 30880619103, 30812588878, 30743867126, 30674454628, 30604351379, 30533557327, 30462072372, 30389896366,
  30317029111, 30243470359, 30169219944, 30094277515, 30018642668, 29942314947, 29865293981, 29787579203, 29709169991, 29630065811,
  29550265924, 29469769977, 29388577259, 29306686846, 29224097752, 29140808928, 29056819260, 28972127728, 28886733081, 28800634000,
  28713829094, 28626316899, 28538096050, 28449164931, 28359521847, 28269165021, 28178092858, 28086303552, 27993794806, 27900564654,
  27806610941, 27711931243, 27616523353, 27520384619, 27423512683, 27325904630, 27227557733, 27128469063, 27028635555, 26928054043,
  26826721201, 26724633531, 26621787416, 26518179087, 26413804614, 26308659916, 26202740693, 26096042649, 25988561094, 25880291130,
  25771227638, 25661365264, 25550698402, 25439221181, 25326927442, 25213810724, 25099864235, 24985080917, 24869453213, 24752973150,
  24635632300, 24517421733, 24398331970, 24278352922, 24157473820, 24035683167, 23912968545, 23789316548, 23664712625, 23539140879,
  23412583825, 23285022020, 23156433621, 23026793718, 22896072613, 22764875860, 22633211381, 22501065797, 22368420123, 22235282302,
  22101649452, 21967612269, 21832996452, 21697882287, 21562266763, 21426146826, 21289519382, 21152381292, 21014729375, 20876560404,
  20737865205, 20598646364, 20458900514, 20318624237, 20177814067, 20036466483, 19894571724, 19752132362, 19609144715, 19465605058,
  19321509583, 19176847968, 19031622772, 18885830031, 18739465689, 18592525638, 18445005703, 18296901641, 18148209135, 17998916871,
  17849027322, 17698535951, 17547438138, 17395729183, 17243404305, 17090546410, 16937223876, 16783255364, 16628650487, 16473388966,
  16317465301, 16160889279, 16003639812, 15845711106, 15687192279, 15527982137, 15368074500, 15207463092, 15046141476, 14884103096,
  14721341274, 14557866308, 14393654036, 14228697336, 14062988892, 13896539258, 13729322755, 13561331592, 13392576478, 13223030475,
  13052742776, 12881666522, 12709773458, 12537054578, 12363500604, 12189102040, 12013869996, 11837773560, 11660802452, 11482946130,
  11304193715, 11124556518, 10944000524, 10762513878, 10580084391, 10396733805, 10212432970, 10027116503, 9840824952, 9653531845,
  9465200066, 9275855476, 9085437914, 8893982804, 8701415750, 8507757954, 8312980624, 8117062937, 7919988984, 7721734491,
  7522273981, 7321588556, 7119654582, 6916447560, 6711943764, 6506110885, 6298944885, 6090390434, 5880415704, 5668987135,
  5456068994, 5241623086, 5025609632, 4807985076, 4588703993, 4367717044, 4144982783, 3920429346, 3693994934, 3465612520,
  3235208581, 3002702428, 2768005635, 2531019642, 2291638887, 2049732276, 1805158845, 1557756490, 1307335627, 1053673734,
  796499151, 535480099, 270196113, 0]

private def c170_out : List Nat :=
[0, 187316366, 374025316, 560126798, 745620761, 930507155, 1114785933, 1298457047, 1481520451, 1663976100,
  1845823951, 2027063961, 2207696089, 2387720294, 2567136537, 2745944780, 2924144985, 3101737117, 3278721140, 3455097020,
  3630864725, 3806024222, 3980575480, 4154518469, 4327853161, 4500579526, 4672697538, 4844207170, 5015108397, 5185401193,
  5355085535, 5524161399, 5692628763, 5860487605, 6027737904, 6194379639, 6360412790, 6525837338, 6690653264, 6854860549,
  7018459175, 7181449125, 7343830381, 7505602926, 7666766743, 7827321816, 7987268129, 8146605665, 8305334408, 8463454343,
  8620965453, 8777867722, 8934161134, 9089845672, 9244921320, 9399388061, 9553245878, 9706494753, 9859134668, 10011165604,
  10162587542, 10313400462, 10463604344, 10613199166, 10762184907, 10910561543, 11058329050, 11205487402, 11352036574, 11497976537,
  11643307263, 11788028721, 11932140880, 12075643706, 12218537164, 12360821217, 12502495827, 12643560952, 12784016550, 12923862575,
  13063098981, 13201725717, 13339742731, 13477149968, 13613947370, 13750134877, 13885712424, 14020679944, 14155037367, 14288784618,
  14421921619, 14554448289, 14686364541, 14817670285, 14948365426, 15078449864, 15207923494, 15336786206, 15465037885, 15592678409,
  15719707650, 15846125473, 15971931737, 16097126293, 16221708984, 16345679645, 16469038100, 16591784185, 16713917744, 16835438633,
  16956346722, 17076641887, 17196324015, 17315393002, 17433848750, 17551691172, 17668920188, 17785535726, 17901537722, 18016926120,
  18131700870, 18245861932, 18359409271, 18472342860, 18584662679, 18696368714, 18807460958, 18917939411, 19027804078, 19137054971,
  19245692107, 19353715511, 19461125213, 19567921249, 19674103660, 19779672493, 19884627799, 19988969635, 20092698062, 20195813145,
  20298314955, 20400203567, 20501479060, 20602141516, 20702191023, 20801627671, 20900451554, 20998662771, 21096261423, 21193247616,
  21289621457, 21385383058, 21480532531, 21575069996, 21668995573, 21762309382, 21855011548, 21947102197, 22038581457, 22129449459,
  22219706335, 22309352218, 22398387244, 22486811550, 22574625273, 22661828552, 22748421527, 22834404339, 22919777130, 23004540042,
  23088693217, 23172236797, 23255170926, 23337495746, 23419211400, 23500318031, 23580815780, 23660704789, 23739985199, 23818657149,
  23896720779, 23974176226, 24051023627, 24127263117, 24202894829, 24277918895, 24352335444, 24426144608, 24499346521, 24571941315,
  24643929118, 24715310056, 24786084250, 24856251821, 24925812883, 24994767548, 25063115927, 25130858126, 25197994248, 25264524389,
  25330448643, 25395767097, 25460479834, 25524586932, 25588088464, 25650984496, 25713275089, 25774960298, 25836040173, 25896514756,
  25956384084, 26015648188, 26074307091, 26132360812, 26189809362, 26246652743, 26302890950, 26358523969, 26413551780, 26467974352,
  26521791646, 26575003614, 26627610198, 26679611331, 26731006937, 26781796928, 26831981206, 26881559664, 26930532183, 26978898632,
  27026658868, 27073812737, 27120360071, 27166300690, 27211634401, 27256360996, 27300480254, 27343991940, 27386895802, 27429191574,
  27470878974, 27511957704, 27552427447, 27592287869, 27631538619, 27670179326, 27708209600, 27745629030, 27782437186, 27818633615,
  27854217841, 27889189366, 27923547666, 27957292192, 27990422368, 28022937590, 28054837226, 28086120613, 28116787057, 28146835830,
  28176266168, 28205077271, 28233268300, 28260838373, 28287786565, 28314111904, 28339813367, 28364889879, 28389340304, 28413163446,
  28436358037, 28458922735, 28480856114, 28502156651, 28522822717, 28542852549, 28562247609, 28581009339, 28599139525, 28616640103,
  28633512442, 28649757892, 28665377760, 28680373360, 28694745985, 28708496912, 28721627397, 28734138653, 28746031901, 28757308341,
  28767969156, 28778015510, 28787448521, 28796269262, 28804478841, 28812078401, 28819068957, 28825451479, 28831227028, 28836396617,
  28840961269, 28844922129, 28848280124, 28851036134, 28853191048, 28854745794, 28855701223, 28856058166, 28855817434, 28854979820,
  28853546097, 28851517048, 28848893438, 28845675980, 28841865367, 28837462305, 28832467480, 28826881618, 28820705365, 28813939249,
  28806583844, 28798639701, 28790107904, 28780988503, 28771282022, 28760988962, 28750109805, 28738645011, 28726595019, 28713960246,
  28700741089, 28686937887, 28672550994, 28657580741, 28642027437, 28625891369, 28609172801, 28591871938, 28573989001, 28555524185,
  28536477664, 28516849587, 28496640043, 28475849134, 28454476940, 28432523514, 28409988887, 28386873064, 28363176025, 28338897725,
  28314038052, 28288596910, 28262574177, 28235969704, 28208783315, 28181014807, 28152664466, 28123732978, 28094219960, 28064125086,
  28033447913, 28002187968, 27970344839, 27937917992, 27904906862, 27871311411, 27837131007, 27802364984, 27767012644, 27731073256,
  27694546052, 27657430232, 27619725059, 27581429660, 27542543124, 27503064503, 27462992916, 27422327336, 27381066697, 27339210001,
  27296756099, 27253704137, 27210052990, 27165801373, 27120947958, 27075491367, 27029430176, 26982763035, 26935488419, 26887604751,
  26839110403, 26790003691, 26740283007, 26689946554, 26638992474, 26587418850, 26535223902, 26482405691, 26428961902, 26374890475,
  26320189204, 26264855679, 26208887655, 26152282547, 26095037993, 26037151208, 25978619546, 25919440209, 25859610292, 25799126813,
  25737986665, 25676186610, 25613723316, 25550593332, 25486793083, 25422318876, 25357166848, 25291333135, 25224813570, 25157603824,
  25089699394, 25021095594, 24951787540, 24881770143, 24811038086, 24739585816, 24667407521, 24594497180, 24520848384, 24446454395,
  24371308122, 24295402080, 24218728354, 24141278551, 24063043748, 23984014451, 23904180447, 23823530751, 23742053484, 23659735716,
  23576563276, 23492520466, 23407589706, 23321751005, 23234980304, 23147821802, 23060273759, 22972396014, 22884215813, 22795638734,
  22706662975, 22617282448, 22527499577, 22437312503, 22346719345, 22255718204, 22164302772, 22072475499, 21980234426, 21887577570,
  21794502930, 21701003961, 21607074033, 21512720188, 21417949553, 21322741517, 21227089221, 21131009212, 21034494599, 20937547921,
  20840190867, 20742387662, 20644131162, 20545423859, 20446273180, 20346666920, 20246602649, 20146077899, 20045090192, 19943637008,
  19841720901, 19739339323, 19636484520, 19533153836, 19429349859, 19325069900, 19220321880, 19115092416, 19009362522, 18903140136,
  18796422375, 18689299931, 18581598501, 18473398369, 18364696519, 18255489896, 18145775401, 18035549893, 17924810187, 17813553054,
  17701769315, 17589461555, 17476626402, 17363260435, 17249360183, 17134922124, 17019936491, 16904405853, 16788326526, 16671694779,
  16554506801, 16436752265, 16318433727, 16199547219, 16080088680, 15960053998, 15839438994, 15718239419, 15596450953, 15474062277,
  15351075859, 15227487156, 15103291544, 14978484318, 14853060691, 14727103564, 14600681310, 14473612584, 14345906994, 14217544254,
  14088518858, 13958840587, 13828488347, 13697456338, 13565833670, 13433519144, 13300506572, 13166789671, 13032361996, 12897216984,
  12761347949, 12624765182, 12487444512, 12349378808, 12210560746, 12071000872, 11930673497, 11789570821, 11647703543, 11505044714,
  11361643518, 11217453085, 11072445148, 10926610690, 10779940422, 10632424836, 10484075029, 10334860077, 10184769685, 10033793298,
  9881920021, 9729161151, 9575482659, 9420872672, 9265318984, 9108843320, 8951416511, 8792973156, 8633553783, 8473131899,
  8311670367, 8149195024, 7985645686, 7821057751, 7655356799, 7488564003, 7320650542, 7151595562, 6981383122, 6809988914,
  6637387425, 6463559719, 6288482121, 6112130089, 5934479851, 5755499047, 5575183588, 5393478086, 5210350652, 5025767660,
  4839693306, 4652089316, 4462915826, 4272129188, 4079683874, 3885530433, 3689627292, 3491902447, 3292293942, 3090734569,
  2887150602, 2681461115, 2473577407, 2263400591, 2050824716, 1835718211, 1617939513, 1397325752, 1173686320, 946797263,
  716384773, 482113489, 243555783, 0]

private def c171_out : List Nat :=
[0, 184114211, 367631169, 550550870, 732873310, 914598487, 1095726398, 1276257043, 1456190421, 1635526533,
  1814265380, 1992406963, 2169951285, 2346898349, 2523248159, 2699000719, 2874156034, 3048714110, 3222674953, 3396038571,
  3568804971, 3740974161, 3912546150, 4083520946, 4253898560, 4423679002, 4592862282, 4761448411, 4929437401, 5096829263,
  5263624009, 5429821651, 5595422203, 5760425676, 5924832084, 6088641440, 6251853757, 6414469048, 6576487327, 6737908607,
  6898732901, 7058960222, 7218590583, 7377623998, 7536060478, 7693900037, 7851142686, 8007788437, 8163837301, 8319289290,
  8474144413, 8628402681, 8782064102, 8935128685, 9087596438, 9239467368, 9390741481, 9541418783, 9691499277, 9840982967,
  9989869855, 10138159942, 10285853227, 10432949709, 10579449385, 10725352251, 10870658300, 11015367525, 11159479916, 11302995463,
  11445914152, 11588235968, 11729960894, 11871088911, 12011619998, 12151554130, 12290891281, 12429631422, 12567774521, 12705320544,
  12842269453, 12978621208, 13114375765, 13249533077, 13384093093, 13518055758, 13651421015, 13784188801, 13916359050, 14047931691,
  14178906649, 14309283844, 14439063191, 14568244599, 14696827972, 14824813209, 14952200201, 15078988835, 15205178989, 15330770535,
  15455763337, 15580157251, 15703952125, 15827147796, 15949744111, 16071740926, 16193138106, 16313935527, 16434133076, 16553730648,
  16672728147, 16791125485, 16908922580, 17026119360, 17142715759, 17258711719, 17374107188, 17488902122, 17603096484, 17716690244,
  17829683377, 17942075866, 18053867699, 18165058871, 18275649383, 18385639241, 18495028457, 18603817049, 18712005039, 18819592456,
  18926579335, 19032965715, 19138751641, 19243937161, 19348522329, 19452507202, 19555891843, 19658676318, 19760860697, 19862445053,
  19963429464, 20063814012, 20163598781, 20262783860, 20361369339, 20459355313, 20556741880, 20653529141, 20749717198, 20845306157,
  20940296126, 21034687217, 21128479543, 21221673219, 21314268361, 21406265088, 21497663519, 21588463777, 21678665984, 21768270265,
  21857276745, 21945685551, 22033496810, 22120710651, 22207327202, 22293346593, 22378768954, 22463594414, 22547823103, 22631455152,
  22714490690, 22796929847, 22878772751, 22960019531, 23040670315, 23120725230, 23200184402, 23279047955, 23357316014, 23434988700,
  23512066134, 23588548435, 23664435721, 23739728106, 23814425704, 23888528628, 23962036996, 24034950921, 24107270515, 24178995885,
  24250127135, 24320664366, 24390607675, 24459957155, 24528712898, 24596874991, 24664443517, 24731418554, 24797800176, 24863588450,
  24928783439, 24993385202, 25057393790, 25120809251, 25183631624, 25245860945, 25307497243, 25368540539, 25428990850, 25488848184,
  25548112545, 25606783931, 25664862330, 25722347724, 25779240087, 25835539383, 25891245570, 25946358596, 26000878401, 26054804915,
  26108138058, 26160877742, 26213023868, 26264576326, 26315534998, 26365899753, 26415670451, 26464846940, 26513429054, 26561416618,
  26608809441, 26655607322, 26701810046, 26747417383, 26792429091, 26836844912, 26880664573, 26923887786, 26966514248, 27008543638,
  27049975619, 27090809836, 27131045916, 27170683466, 27209722076, 27248161314, 27286000729, 27323239847, 27359878172, 27395915185,
  27431350341, 27466183072, 27500412782, 27534038849, 27567060619, 27599477411, 27631288512, 27662493175, 27693090618, 27723080023,
  27752460532, 27781231247, 27809391226, 27836939480, 27863874971, 27890196607, 27915903238, 27940993652, 27965466570, 27989320635,
  28012554409, 28035166359, 28057154845, 28078518095, 28099257509, 28119374467, 28138870331, 28157746805, 28176005742, 28193648433,
  28210676150, 28227090122, 28242891586, 28258081759, 28272661842, 28286633017, 28299996422, 28312753202, 28324904486, 28336451382,
  28347394982, 28357736333, 28367476436, 28376616328, 28385157082, 28393099644, 28400444913, 28407193882, 28413347496, 28418906710,
  28423872601, 28428246028, 28432027806, 28435218759, 28437819748, 28439831560, 28441254961, 28442090700, 28442339506, 28442002089,
  28441079171, 28439571453, 28437479588, 28434804209, 28431545960, 28427705467, 28423283397, 28418280336, 28412696755, 28406533169,
  28399790072, 28392468487, 28384568411, 28376090311, 28367034633, 28357401803, 28347192226, 28336406286, 28325044347, 28313106751,
  28300593785, 28287505750, 28273842924, 28259605564, 28244793906, 28229408164, 28213448492, 28196915059, 28179808012, 28162127475,
  28143873549, 28125046274, 28105645704, 28085671871, 28065124782, 28044004420, 28022310744, 28000043688, 27977203161, 27953789007,
  27929801085, 27905239228, 27880103243, 27854392911, 27828107986, 27801248708, 27773815716, 27745808585, 27717226948, 27688070321,
  27658338192, 27628030109, 27597145498, 27565683755, 27533644802, 27501027968, 27467832550, 27434057813, 27399702988, 27364767272,
  27329249829, 27293149886, 27256466535, 27219198830, 27181345789, 27142906497, 27103879894, 27064264881, 27024060427, 26983265351,
  26941878765, 26899899512, 26857326278, 26814157703, 26770392381, 26726028858, 26681065754, 26635501516, 26589334539, 26542563168,
  26495185691, 26447200475, 26398605695, 26349399469, 26299579854, 26249145045, 26198093077, 26146421615, 26094128574, 26041211727,
  25987668641, 25933497050, 25878694349, 25823258155, 25767185664, 25710474211, 25653120980, 25595123048, 25536477416, 25477180962,
  25417230431, 25356622477, 25295353636, 25233420320, 25170818822, 25107545269, 25043595787, 24978966199, 24913652167, 24847649181,
  24780952549, 24713557382, 24645458587, 24576650845, 24507128602, 24436886047, 24365917161, 24294215538, 24221774447, 24148586804,
  24074645135, 23999941537, 23924467634, 23848214520, 23771172723, 23693332056, 23614681563, 23535209402, 23454902683, 23373747283,
  23291727560, 23208826003, 23125022702, 23040293702, 22955178632, 22869675761, 22783783349, 22697561235, 22611036665, 22524115218,
  22436795091, 22349070195, 22260942955, 22172411512, 22083473986, 21994128476, 21904368675, 21814197034, 21723611592, 21632610368,
  21541191360, 21449348022, 21357073725, 21264375511, 21171260507, 21077708102, 20983711437, 20889287059, 20794428077, 20699137030,
  20603435607, 20507288033, 20410687164, 20313635492, 20216140444, 20118189815, 20019781175, 19920912056, 19821579980, 19721782427,
  19621521952, 19520796005, 19419596833, 19317921780, 19215773434, 19113149107, 19010056718, 18906482886, 18802408623, 18697841869,
  18592779739, 18487312927, 18381267129, 18274722628, 18167676409, 18060125417, 17952066553, 17843496676, 17734412601, 17624811099,
  17514682991, 17404030862, 17292851340, 17181141004, 17068896384, 16956113956, 16842783954, 16728908948, 16614485252, 16499509137,
  16383976790, 16267877886, 16151214980, 16033984103, 15916181195, 15797802144, 15678842771, 15559298827, 15439165992, 15318432947,
  15197102160, 15075169088, 14952629107, 14829477512, 14705709516, 14581408020, 14456641397, 14331228303, 14205178344, 14078471235,
  13951101470, 13823078831, 13694382222, 13565005844, 13435038807, 13304379912, 13173022971, 13040961701, 12908189657, 12774700276,
  12640486873, 12505559737, 12369894698, 12233484626, 12096322195, 11958417952, 11819746208, 11680299163, 11540087516, 11399084319,
  11257338754, 11114803952, 10971451646, 10827272819, 10682258183, 10536398228, 10389704052, 10242144731, 10093709970, 9944389214,
  9794171569, 9643068331, 9491045470, 9338091114, 9184193057, 9029373024, 8873601846, 8716814122, 8559050380, 8400284127,
  8240478226, 8079658514, 7917764807, 7754832504, 7590787183, 7425650018, 7259392188, 7091992840, 6923436031, 6753697454,
  6582751596, 6410579521, 6237157554, 6062461153, 5886466546, 5709141373, 5530481545, 5350431675, 5168959872, 4986032512,
  4801613789, 4615665431, 4428147572, 4239016565, 4048226882, 3855729072, 3661481562, 3465412348, 3267459474, 3067555732,
  2865627396, 2661593540, 2455365463, 2246844278, 2035924035, 1822473161, 1606350094, 1387391965, 1165408164, 940174739,
  711417880, 478802227, 241900152, 0]

private def c172_m0 : List Nat :=
[0, 182478533, 364365087, 545659676, 726362316, 906473022, 1085991811, 1264918700, 1443253707, 1620996849,
  1798148146, 1974707616, 2150675279, 2326051155, 2500835265, 2675027630, 2848628272, 3021637213, 3194054475, 3365880081,
  3537114054, 3707756417, 3877807195, 4047266412, 4216134092, 4384410260, 4552094941, 4719188159, 4885689940, 5051600309,
  5216919292, 5381646914, 5545783200, 5709328176, 5872281867, 6034644298, 6196415495, 6357595482, 6518184284, 6678181925,
  6837588429, 6996403820, 7154628121, 7312261356, 7469303546, 7625754714, 7781614881, 7936884068, 8091562294, 8245649579,
  8399145942, 8552051399, 8704365968, 8856089664, 9007222502, 9157764496, 9307715658, 9457075999, 9605845529, 9754024257,
  9901612190, 10048609334, 10195015692, 10340831267, 10486056060, 10630690070, 10774733293, 10918185724, 11061047357, 11203318182,
  11344998187, 11486087359, 11626585681, 11766493134, 11905809697, 12044535345, 12182670051, 12320213785, 12457166512, 12593528196,
  12729298797, 12864478271, 12999066570, 13133063643, 13266469434, 13399283884, 13531506928, 13663138497, 13794178517, 13924626910,
  14054483591, 14183748471, 14312421455, 14440502441, 14567991320, 14694887978, 14821192293, 14946904135, 15072023366, 15196549839,
  15320483399, 15443823898, 15566571198, 15688725169, 15810285690, 15931252650, 16051625948, 16171405492, 16290591198, 16409182988,
  16527180793, 16644584550, 16761394203, 16877609704, 16993231011, 17108258089, 17222690909, 17336529449, 17449773692, 17562423628,
  17674479252, 17785940566, 17896807577, 18007080297, 18116758744, 18225842940, 18334332913, 18442228697, 18549530330, 18656237856,
  18762351322, 18867870780, 18972796287, 19077127903, 19180865693, 19284009725, 19386560070, 19488516804, 19589880006, 19690649758,
  19790826145, 19890409256, 19989399182, 20087796017, 20185599859, 20282810807, 20379428964, 20475454434, 20570887323, 20665727742,
  20759975803, 20853631617, 20946695299, 21039166965, 21131046732, 21222334719, 21313031045, 21403135832, 21492649202, 21581571277,
  21669902181, 21757642038, 21844790972, 21931349109, 22017316573, 22102693490, 22187479984, 22271676180, 22355282203, 22438298177,
  22520724225, 22602560469, 22683807032, 22764464034, 22844531595, 22924009834, 23002898868, 23081198812, 23158909780, 23236031884,
  23312565234, 23388509939, 23463866104, 23538633836, 23612813244, 23686404435, 23759407512, 23831822575, 23903649719, 23974889038,
  24045540621, 24115604552, 24185080915, 24253969789, 24322271249, 24389985364, 24457112199, 24523651813, 24589604261, 24654969592,
  24719747850, 24783939072, 24847543290, 24910560531, 24972990814, 25034834152, 25096090553, 25156760016, 25216842536, 25276338101,
  25335246692, 25393568281, 25451302832, 25508450301, 25565010637, 25620983779, 25676369657, 25731168192, 25785379296, 25839002872,
  25892038812, 25944486997, 25996347300, 26047619581, 26098303692, 26148399471, 26197906744, 26246825327, 26295155021, 26342895616,
  26390046888, 26436608600, 26482580500, 26527962323, 26572753788, 26616954599, 26660564444, 26703582995, 26746009907, 26787844817,
  26829087345, 26869737092, 26909793639, 26949256547, 26988125358, 27026399592, 27064078746, 27101162295, 27137649689, 27173540352,
  27208833684, 27243529055, 27277625809, 27311123258, 27344020684, 27376317336, 27408012429, 27439105140, 27469594609, 27499479934,
  27528760170, 27557434326, 27585501362, 27612960186, 27639809647, 27666048533, 27691675565, 27716689388, 27741088566, 27764871570,
  27788036764, 27810582382, 27832509792, 27853820344, 27874515370, 27894596183, 27914064437, 27932921936, 27951169923, 27968809623,
  27985842220, 28002268905, 28018090850, 28033309210, 28047925122, 28061939680, 28075353986, 28088169124, 28100386161, 28112006144,
  28123030078, 28133458923, 28143293674, 28152535361, 28161184890, 28169243121, 28176711004, 28183589445, 28189879359, 28195581782,
  28200697536, 28205227396, 28209172147, 28212532614, 28215309545, 28217503669, 28219115698, 28220146324, 28220596222, 28220466076,
  28219756553, 28218468269, 28216601823, 28214157824, 28211136863, 28207539574, 28203366507, 28198618101, 28193294838, 28187397179,
  28180926112, 28173881604, 28166264089, 28158073982, 28149311677, 28139977548, 28130071949, 28119595213, 28108547652, 28096929523,
  28084741097, 28071982623, 28058654329, 28044756422, 28030289087, 28015252450, 27999646653, 27983471816, 27966728034, 27949415382,
  27931533873, 27913083535, 27894064374, 27874476370, 27854319481, 27833593641, 27812298759, 27790434720, 27768001343, 27744998462,
  27721425888, 27697283403, 27672570766, 27647287707, 27621434442, 27595011581, 27568018677, 27540455341, 27512321070, 27483615330,
  27454337648, 27424487431, 27394064055, 27363067419, 27331496833, 27299351575, 27266630892, 27233333997, 27199460069, 27165008254,
  27129977762, 27094367667, 27058177007, 27021404784, 26984050066, 26946111777, 26907588803, 26868480097, 26828784463, 26788500997,
  26747628529, 26706165729, 26664111225, 26621463597, 26578221379, 26534383178, 26489947429, 26444912517, 26399276773, 26353038477,
  26306195983, 26258747457, 26210691006, 26162024679, 26112746661, 26062854978, 26012347289, 25961221500, 25909475376, 25857106479,
  25804112536, 25750490936, 25696239291, 25641354792, 25585834771, 25529676407, 25472876775, 25415432874, 25357341579, 25298599634,
  25239203694, 25179150293, 25118435845, 25057056645, 24995008823, 24932288506, 24868891522, 24804813538, 24740050051, 24674596376,
  24608447632, 24541598736, 24474044379, 24405779019, 24336796859, 24267091894, 24196657735, 24125487670, 24053574635, 23980911179,
  23907489423, 23833301019, 23758337092, 23682588203, 23606044203, 23528694179, 23450526334, 23371527831, 23291684607, 23210981088,
  23129399840, 23046921046, 22963520865, 22879736320, 22795565705, 22711007289, 22626059332, 22540781673, 22455201558, 22369224566,
  22282848894, 22196068453, 22108885668, 22021298680, 21933305609, 21844904554, 21756089208, 21666862022, 21577221035, 21487164266,
  21396689713, 21305790830, 21214460988, 21122707229, 21030536680, 20937928730, 20844876520, 20751396597, 20657482070, 20563135478,
  20468378511, 20373175392, 20277518978, 20181411761, 20084861168, 19987854994, 19890390810, 19792466146, 19694078525, 19595225427,
  19495909407, 19396127915, 19295873199, 19195142602, 19093938711, 18992258839, 18890110905, 18787481528, 18684351720, 18580729421,
  18476611746, 18372089389, 18266988046, 18161388000, 18055286236, 17948679699, 17841565290, 17733939868, 17625800249, 17517143202,
  17407959550, 17298251876, 17188016809, 17077250928, 16965950763, 16854112790, 16741727244, 16628796693, 16515317452, 16401285792,
  16286697900, 16171543451, 16055825000, 15939538578, 15822680126, 15705245531, 15587230613, 15468631124, 15349442744, 15229654154,
  15109267822, 14988279205, 14866683679, 14744476539, 14621652998, 14498295958, 14374473790, 14250005151, 14124899647, 13999136994,
  13872711685, 13745633501, 13617881348, 13489449426, 13360426845, 13230712405, 13100299919, 12969183104, 12837355515, 12704810589,
  12571541641, 12437558960, 12302838376, 12167372759, 12031154784, 11894194996, 11756467707, 11617965117, 11478697925, 11338639183,
  11197838073, 11056247726, 10913839875, 10770605504, 10626535323, 10481619823, 10335870102, 10189255236, 10041764930, 9893388629,
  9744115439, 9593956656, 9442878250, 9290868349, 9137914748, 8984039170, 8829212448, 8673369179, 8516549893, 8358728095,
  8199866649, 8039991392, 7879042140, 7717054292, 7553953426, 7389760716, 7224447341, 7057992448, 6890380095, 6721585974,
  6551584571, 6380356952, 6207879441, 6034127495, 5859077343, 5682696626, 5504981254, 5325875839, 5145348491, 4963365586,
  4779891318, 4594887415, 4408314012, 4220127461, 4030282233, 3838728878, 3645425823, 3450301064, 3253292645, 3054333358,
  2853349477, 2650260076, 2444976454, 2237399725, 2027423937, 1814917518, 1599738907, 1381725233, 1160685888, 936396918,
  708584514, 476913316, 240955696, 0]

private def c172_out : List Nat :=
[0, 182472745, 364353529, 545642367, 726339274, 906444266, 1085957360, 1264878572, 1443207921, 1620945424,
  1798091101, 1974644970, 2150607052, 2325977366, 2500755933, 2674942775, 2848537913, 3021541370, 3193953168, 3365773330,
  3537001879, 3707638839, 3877684233, 4047138086, 4216000423, 4384271268, 4551950646, 4719038583, 4885535103, 5051440232,
  5216753996, 5381476420, 5545607529, 5709147349, 5872095905, 6034453223, 6196219327, 6357394243, 6517977995, 6677970608,
  6837372106, 6996182513, 7154401852, 7312030146, 7469067418, 7625513689, 7781368981, 7936633315, 8091306711, 8245389188,
  8398880765, 8551781459, 8704091287, 8855810265, 9006938408, 9157475729, 9307422241, 9456777955, 9605542881, 9753717027,
  9901300401, 10048293009, 10194694855, 10340505941, 10485726268, 10630355834, 10774394637, 10917842672, 11060699932, 11202966407,
  11344642086, 11485726955, 11626220998, 11766124196, 11905436527, 12044157967, 12182288489, 12319828062, 12456776653, 12593134225,
  12728900738, 12864076148, 12998660407, 13132653464, 13266055263, 13398865745, 13531084845, 13662712495, 13793748620, 13924193142,
  14054045977, 14183307036, 14311976222, 14440053435, 14567538566, 14694431500, 14820732116, 14946440283, 15071555864, 15196078712,
  15320008671, 15443345595, 15566089344, 15688239789, 15809796809, 15930760292, 16051130138, 16170906255, 16290088559, 16408676972,
  16526671425, 16644071855, 16760878207, 16877090432, 16992708488, 17107732339, 17222161957, 17335997320, 17449238411, 17561885221,
  17673937744, 17785395982, 17896259942, 18006529636, 18116205082, 18225286302, 18333773325, 18441666183, 18548964916, 18655669566,
  18761780182, 18867296815, 18972219522, 19076548364, 19180283404, 19283424711, 19385972357, 19487926417, 19589286970, 19690054098,
  19790227886, 19889808423, 19988795800, 20087190111, 20184991454, 20282199929, 20378815637, 20474838683, 20570269173, 20665107219,
  20759352931, 20853006422, 20946067806, 21038537198, 21130414716, 21221700479, 21312394606, 21402497219, 21492008439, 21580928390,
  21669257194, 21756994976, 21844141860, 21930697972, 22016663436, 22102038377, 22186822920, 22271017190, 22354621311, 22437635407,
  22520059602, 22601894018, 22683138777, 22763793999, 22843859805, 22923336313, 23002223640, 23080521902, 23158231212, 23235351683,
  23311883424, 23387826544, 23463181148, 23537947343, 23612125239, 23685714941, 23758716553, 23831130175, 23902955903, 23974193830,
  24044844044, 24114906630, 24184381672, 24253269249, 24321569435, 24389282300, 24456407909, 24522946321, 24588897590, 24654261766,
  24719038892, 24783229006, 24846832140, 24909848319, 24972277564, 25034119888, 25095375297, 25156043792, 25216125367, 25275620010,
  25334527702, 25392848415, 25450582113, 25507728752, 25564288281, 25620260639, 25675645756, 25730443553, 25784653942, 25838276825,
  25891312094, 25943759632, 25995619310, 26046890989, 26097574520, 26147669741, 26197176479, 26246094549, 26294423753, 26342163880,
  26389314706, 26435875994, 26481847493, 26527228936, 26572020043, 26616220518, 26659830049, 26702848308, 26745274950, 26787109612,
  26828351913, 26869001454, 26909057817, 26948520563, 26987389234, 27025663349, 27063342406, 27100425879, 27136913218, 27172803848,
  27208097167, 27242792547, 27276889331, 27310386831, 27343284329, 27375581074, 27407276280, 27438369126, 27468858750, 27498744251,
  27528024684, 27556699058, 27584766332, 27612225414, 27639075154, 27665314339, 27690941690, 27715955853, 27740355392, 27764138777,
  27787304371, 27809850410, 27831778261, 27853089274, 27873784780, 27893866093, 27913334867, 27932192905, 27950441450, 27968081728,
  27985114922, 28001542222, 28017364801, 28032583814, 28047200398, 28061215647, 28074630662, 28087446528, 28099664310, 28111285057,
  28122309773, 28132739417, 28142574985, 28151817507, 28160467888, 28168526989, 28175995760, 28182875106, 28189165942, 28194869304,
  28199986014, 28204516847, 28208462588, 28211824061, 28214602015, 28216797179, 28218410264, 28219441962, 28219892948, 28219763907,
  28219055504, 28217768357, 28215903063, 28213460232, 28210440455, 28206844365, 28202672513, 28197925337, 28192603319, 28186706921,
  28180237129, 28173193911, 28165577702, 28157388915, 28148627945, 28139295166, 28129390931, 28118915574, 28107869406, 28096252685,
  28084065680, 28071308642, 28057981798, 28044085355, 28029619498, 28014584353, 27998980062, 27982806744, 27966064495, 27948753389,
  27930873440, 27912424676, 27893407101, 27873820697, 27853665421, 27832941207, 27811647964, 27789785577, 27767353864, 27744352661,
  27720781777, 27696640995, 27671930073, 27646648742, 27620797217, 27594376108, 27567384969, 27539823410, 27511690928, 27482986989,
  27453711120, 27423862728, 27393441189, 27362446401, 27330877675, 27298734289, 27266015489, 27232720489, 27198848467, 27164398570,
  27129370007, 27093761852, 27057573144, 27020802883, 26983450138, 26945513834, 26906992855, 26867886155, 26828192538, 26787911100,
  26747040670, 26705579919, 26663527474, 26620881916, 26577641779, 26533805669, 26489372021, 26444339220, 26398705598, 26352469433,
  26305629080, 26258182705, 26210128416, 26161464260, 26112188423, 26062298931, 26011793442, 25960669863, 25908925959, 25856559291,
  25803567587, 25749948236, 25695698849, 25640816617, 25585298872, 25529142794, 25472345457, 25414903860, 25356814878, 25298075255,
  25238681645, 25178630584, 25117918484, 25056541642, 24994496186, 24931778243, 24868383642, 24804308050, 24739546963, 24674095697,
  24607949370, 24541102899, 24473550976, 24405288058, 24336308349, 24266605843, 24196174151, 24125006561, 24053096009, 23980435044,
  23907015787, 23832829890, 23757868478, 23682122112, 23605580643, 23528233157, 23450067857, 23371071908, 23291231245, 23210530294,
  23128951622, 23046475412, 22963077822, 22879295868, 22795127844, 22710572019, 22625626653, 22540351585, 22454774061, 22368799660,
  22282426579, 22195648729, 22108468535, 22020884138, 21932893658, 21844495194, 21755682439, 21666457844, 21576819448, 21486765270,
  21396293308, 21305397016, 21214069765, 21122318597, 21030150639, 20937545280, 20844495661, 20751018329, 20657106393, 20562762392,
  20468008015, 20372807487, 20277153664, 20181049038, 20084501036, 19987497453, 19890035859, 19792113786, 19693728756, 19594878249,
  19495564820, 19395785919, 19295533793, 19194805786, 19093604486, 18991927205, 18889781862, 18787155076, 18684027859, 18580408151,
  18476293067, 18371773301, 18266674549, 18161077094, 18054977921, 17948373975, 17841262157, 17733639326, 17625502297, 17516847841,
  17407666779, 17297961696, 17187729220, 17076965930, 16965668356, 16853832974, 16741450018, 16628522058, 16515045408, 16401016339,
  16286431038, 16171279180, 16055563320, 15939279489, 15822423628, 15704991624, 15586979297, 15468382399, 15349196610, 15229410611,
  15109026870, 14988040844, 14866447909, 14744243360, 14621422410, 14498067960, 14374248383, 14249782335, 14124679422, 13998919359,
  13872496641, 13745421048, 13617671486, 13489242154, 13360222164, 13230510315, 13100100420, 12968986196, 12837161198, 12704618863,
  12571352506, 12437372416, 12302654423, 12167191397, 12030976013, 11894018816, 11756294118, 11617794119, 11478529518, 11338473367,
  11197674848, 11056087092, 10913681832, 10770450052, 10626382462, 10481469553, 10335722423, 10189110148, 10041622433, 9893248723,
  9743978124, 9593821932, 9442746117, 9290738807, 9137787796, 8983914809, 8829090678, 8673250000, 8516433304, 8358614097,
  8199755242, 8039882576, 7878935915, 7716950658, 7553852383, 7389662264, 7224351480, 7057899178, 6890289416, 6721497886,
  6551499074, 6380274046, 6207799126, 6034049771, 5859002210, 5682624084, 5504911302, 5325808478, 5145283721, 4963303407,
  4779831730, 4594830418, 4408259605, 4220075644, 4030233007, 3838682243, 3645381779, 3450259611, 3253253783, 3054297087,
  2853315797, 2650228987, 2444947956, 2237373817, 2027400620, 1814896792, 1599720771, 1381709688, 1160672933, 936386554,
  708576741, 476908134, 240953105, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 613 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 483 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 103058100 103857000 1000000 tailC_130_1024 483 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 334935836280 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    334935836280 * 798900 ^ 120 ≤ 1 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 613, (runPrimalTours 613 130 1024 120 (gsInitList180 613)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 613) (b := 130) (epsP := 1024) (s_sub_b := 483) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 103058100) (bp := 103857000) (p := 798900) (q := 1000000)
    (D := 1000000000) (A := 334935836280) (B := 1) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 613 170 44000 7 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 443) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 613 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 442) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 613 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 441) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 613 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 441) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 613 172 44000 18 c171_out = c172_out := by
  have ha0 : runPrimalTours 613 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 613 172 44000 18 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 613 172 44000 t c171_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 613 172 44000 14 4 c171_out).trans
        ((congrArg (runPrimalTours 613 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 613 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 613 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 182471716 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 613 W14_D_FIN W14_EPS_172 (runCone 613 w14OuterCone c172_out) = 182471716 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 182471716 D24 (2300037 * 2300037) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 613 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 613 613 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 613 613 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 613, (gsSchedUQ24_180 613 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 613 w14OuterStages = (runPrimalTours 613 172 W14_EPS_172 18 (runPrimalTours 613 171 W14_EPS_172 4 (runPrimalTours 613 170 W14_EPS_172 7 (runPrimalTours 613 130 W14_EPS_PRE 120 (gsInitList180 613))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 613 w14OuterStages = (runPrimalTours 613 172 44000 18 (runPrimalTours 613 171 44000 4 (runPrimalTours 613 170 44000 7 (runPrimalTours 613 130 1024 120 (gsInitList180 613))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 613, (runPrimalTours 613 170 44000 7 (runPrimalTours 613 130 1024 120 (gsInitList180 613))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h_stage0_le r hr
  have h2 : ∀ r ≤ 613, (runPrimalTours 613 171 44000 4 (runPrimalTours 613 170 44000 7 (runPrimalTours 613 130 1024 120 (gsInitList180 613)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 613 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 613) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 613) (le_refl 613)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 613) (le_refl 613)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 182471716 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 613 W14_D_FIN W14_EPS_172
            (runCone 613 w14OuterCone (gsSchedUQ24_180 613 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 613 W14_D_FIN W14_EPS_172 (runCone 613 w14OuterCone c172_out) := hmono_n
      _ = 182471716 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((182471716 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2300037 * 2300037 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
