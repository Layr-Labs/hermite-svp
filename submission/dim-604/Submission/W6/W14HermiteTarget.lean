import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 604` Hermite Multiplier (`gamma = 2125764 / 10000 = 212.576400`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x7 -> 171x3 -> 172x19` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `179828171` (`gamma_exact = 212.575480 <= 212.576400`).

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
def W14_GAMMA_NUM : Nat := 2125764
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 170 7 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 19 W14_EPS_172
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
[0, 1523110464, 3041169152, 4554176064, 6062131200, 7565034560, 9062886144, 10555685952, 12043433984, 13526130240,
  15003774720, 16476367424, 17943908352, 19406397504, 20863834880, 22316220480, 23763554304, 25205836352, 26643066624, 28075245120,
  29502371840, 30924446784, 32341469952, 33753441344, 35160360960, 36562228800, 37959044864, 39350809152, 40737521664, 42119182400,
  43495791360, 44867348544, 46233853952, 47595307584, 48951709440, 50303059520, 51649357824, 52990604352, 54326799104, 55657942080,
  56984033280, 58305072704, 59621060352, 60931996224, 62237880320, 63538712640, 64834493184, 66125221952, 67410898944, 68691524160,
  69967097600, 71237619264, 72503089152, 73763507264, 75018873600, 76269188160, 77514450944, 78754661952, 79989821184, 81219928640,
  82444984320, 83664988224, 84879940352, 86089840704, 87294689280, 88494486080, 89689231104, 90878924352, 92063565824, 93243155520,
  94417693440, 95587179584, 96751613952, 97910996544, 99065327360, 100214606400, 101358833664, 102498009152, 103632132864, 104761204800,
  105885224960, 107004193344, 108118109952, 109226974784, 110330787840, 111429549120, 112523258624, 113611916352, 114695522304, 115774076480,
  116847578880, 117916029504, 118979428352, 120037775424, 121091070720, 122139314240, 123182505984, 124220645952, 125253734144, 126281770560,
  127304755200, 128322688064, 129335569152, 130343398464, 131346176000, 132343901760, 133336575744, 134324197952, 135306768384, 136284287040,
  137256753920, 138224169024, 139186532352, 140143843904, 141096103680, 142043311680, 142985467904, 143922572352, 144854625024, 145781625920,
  146703575040, 147620472384, 148532317952, 149439111744, 150340853760, 151237544000, 152129182464, 153015769152, 153897304064, 154773787200,
  155645218560, 156511598144, 157372925952, 158229201984, 159080426240, 159926598720, 160767719424, 161603788352, 162434805504, 163260770880,
  164081684480, 164897546304, 165708356352, 166514114624, 167314821120, 168110475840, 168901078784, 169686629952, 170467129344, 171242576960,
  172012972800, 172778316864, 173538609152, 174293849664, 175044038400, 175789175360, 176529260544, 177264293952, 177994275584, 178719205440,
  179439083520, 180153909824, 180863684352, 181568407104, 182268078080, 182962697280, 183652264704, 184336780352, 185016244224, 185690656320,
  186360016640, 187024325184, 187683581952, 188337786944, 188986940160, 189631041600, 190270091264, 190904089152, 191533035264, 192156929600,
  192775772160, 193389562944, 193998301952, 194601989184, 195200624640, 195794208320, 196382740224, 196966220352, 197544648704, 198118025280,
  198686350080, 199249623104, 199807844352, 200361013824, 200909131520, 201452197440, 201990211584, 202523173952, 203051084544, 203573943360,
  204091750400, 204604505664, 205112209152, 205614860864, 206112460800, 206605008960, 207092505344, 207574949952, 208052342784, 208524683840,
  208991973120, 209454210624, 209911396352, 210363530304, 210810612480, 211252642880, 211689621504, 212121548352, 212548423424, 212970246720,
  213387018240, 213798737984, 214205405952, 214607022144, 215003586560, 215395099200, 215781560064, 216162969152, 216539326464, 216910632000,
  217276885760, 217638087744, 217994237952, 218345336384, 218691383040, 219032377920, 219368321024, 219699212352, 220025051904, 220345839680,
  220661575680, 220972259904, 221277892352, 221578473024, 221874001920, 222164479040, 222449904384, 222730277952, 223005599744, 223275869760,
  223541088000, 223801254464, 224056369152, 224306432064, 224551443200, 224791402560, 225026310144, 225256165952, 225480969984, 225700722240,
  225915422720, 226125071424, 226329668352, 226529213504, 226723706880, 226913148480, 227097538304, 227276876352, 227451162624, 227620397120,
  227784579840, 227943710784, 228097789952, 228246817344, 228390792960, 228529716800, 228663588864, 228792409152, 228916177664, 229034894400,
  229148559360, 229257172544, 229360733952, 229459243584, 229552701440, 229641107520, 229724461824, 229802764352, 229876015104, 229944214080,
  230007361280, 230065456704, 230118500352, 230166492224, 230209432320, 230247320640, 230280157184, 230307941952, 230330674944, 230348356160,
  230360985600, 230368563264, 230371089152, 230368563264, 230360985600, 230348356160, 230330674944, 230307941952, 230280157184, 230247320640,
  230209432320, 230166492224, 230118500352, 230065456704, 230007361280, 229944214080, 229876015104, 229802764352, 229724461824, 229641107520,
  229552701440, 229459243584, 229360733952, 229257172544, 229148559360, 229034894400, 228916177664, 228792409152, 228663588864, 228529716800,
  228390792960, 228246817344, 228097789952, 227943710784, 227784579840, 227620397120, 227451162624, 227276876352, 227097538304, 226913148480,
  226723706880, 226529213504, 226329668352, 226125071424, 225915422720, 225700722240, 225480969984, 225256165952, 225026310144, 224791402560,
  224551443200, 224306432064, 224056369152, 223801254464, 223541088000, 223275869760, 223005599744, 222730277952, 222449904384, 222164479040,
  221874001920, 221578473024, 221277892352, 220972259904, 220661575680, 220345839680, 220025051904, 219699212352, 219368321024, 219032377920,
  218691383040, 218345336384, 217994237952, 217638087744, 217276885760, 216910632000, 216539326464, 216162969152, 215781560064, 215395099200,
  215003586560, 214607022144, 214205405952, 213798737984, 213387018240, 212970246720, 212548423424, 212121548352, 211689621504, 211252642880,
  210810612480, 210363530304, 209911396352, 209454210624, 208991973120, 208524683840, 208052342784, 207574949952, 207092505344, 206605008960,
  206112460800, 205614860864, 205112209152, 204604505664, 204091750400, 203573943360, 203051084544, 202523173952, 201990211584, 201452197440,
  200909131520, 200361013824, 199807844352, 199249623104, 198686350080, 198118025280, 197544648704, 196966220352, 196382740224, 195794208320,
  195200624640, 194601989184, 193998301952, 193389562944, 192775772160, 192156929600, 191533035264, 190904089152, 190270091264, 189631041600,
  188986940160, 188337786944, 187683581952, 187024325184, 186360016640, 185690656320, 185016244224, 184336780352, 183652264704, 182962697280,
  182268078080, 181568407104, 180863684352, 180153909824, 179439083520, 178719205440, 177994275584, 177264293952, 176529260544, 175789175360,
  175044038400, 174293849664, 173538609152, 172778316864, 172012972800, 171242576960, 170467129344, 169686629952, 168901078784, 168110475840,
  167314821120, 166514114624, 165708356352, 164897546304, 164081684480, 163260770880, 162434805504, 161603788352, 160767719424, 159926598720,
  159080426240, 158229201984, 157372925952, 156511598144, 155645218560, 154773787200, 153897304064, 153015769152, 152129182464, 151237544000,
  150340853760, 149439111744, 148532317952, 147620472384, 146703575040, 145781625920, 144854625024, 143922572352, 142985467904, 142043311680,
  141096103680, 140143843904, 139186532352, 138224169024, 137256753920, 136284287040, 135306768384, 134324197952, 133336575744, 132343901760,
  131346176000, 130343398464, 129335569152, 128322688064, 127304755200, 126281770560, 125253734144, 124220645952, 123182505984, 122139314240,
  121091070720, 120037775424, 118979428352, 117916029504, 116847578880, 115774076480, 114695522304, 113611916352, 112523258624, 111429549120,
  110330787840, 109226974784, 108118109952, 107004193344, 105885224960, 104761204800, 103632132864, 102498009152, 101358833664, 100214606400,
  99065327360, 97910996544, 96751613952, 95587179584, 94417693440, 93243155520, 92063565824, 90878924352, 89689231104, 88494486080,
  87294689280, 86089840704, 84879940352, 83664988224, 82444984320, 81219928640, 79989821184, 78754661952, 77514450944, 76269188160,
  75018873600, 73763507264, 72503089152, 71237619264, 69967097600, 68691524160, 67410898944, 66125221952, 64834493184, 63538712640,
  62237880320, 60931996224, 59621060352, 58305072704, 56984033280, 55657942080, 54326799104, 52990604352, 51649357824, 50303059520,
  48951709440, 47595307584, 46233853952, 44867348544, 43495791360, 42119182400, 40737521664, 39350809152, 37959044864, 36562228800,
  35160360960, 33753441344, 32341469952, 30924446784, 29502371840, 28075245120, 26643066624, 25205836352, 23763554304, 22316220480,
  20863834880, 19406397504, 17943908352, 16476367424, 15003774720, 13526130240, 12043433984, 10555685952, 9062886144, 7565034560,
  6062131200, 4554176064, 3041169152, 1523110464, 0]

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
[0, 217875971, 435032391, 651469257, 867186567, 1082184317, 1296462505, 1510021128, 1722860183, 1934979669,
  2146379583, 2357059923, 2567020688, 2776261876, 2984783486, 3192585516, 3399667965, 3606030833, 3811674119, 4016597822,
  4220801943, 4424286481, 4627051437, 4829096812, 5030422607, 5231028823, 5430915461, 5630082523, 5828530011, 6026257927,
  6223266274, 6419555054, 6615124271, 6809973928, 7004104029, 7197514578, 7390205578, 7582177035, 7773428953, 7963961337,
  8153774193, 8342867526, 8531241342, 8718895647, 8905830447, 9092045749, 9277541559, 9462317884, 9646374732, 9829712110,
  10012330025, 10194228484, 10375407496, 10555867068, 10735607208, 10914627924, 11092929225, 11270511118, 11447373611, 11623516713,
  11798940431, 11973644774, 12147629749, 12320895364, 12493441627, 12665268545, 12836376125, 13006764374, 13176433299, 13345382905,
  13513613199, 13681124186, 13847915871, 14013988258, 14179341352, 14343975155, 14507889669, 14671084897, 14833560839, 14995317495,
  15156354864, 15316672944, 15476271732, 15635151223, 15793311412, 15950752292, 16107473853, 16263476086, 16418758979, 16573322517,
  16727166686, 16880291470, 17032696850, 17184382809, 17335349326, 17485596382, 17635123956, 17783932026, 17932020570, 18079389566,
  18226038992, 18371968825, 18517179043, 18661669623, 18805440543, 18948491782, 19090823317, 19232435128, 19373327194, 19513499495,
  19652952012, 19791684726, 19929697619, 20066990675, 20203563877, 20339417211, 20474550662, 20608964217, 20742657865, 20875631594,
  21007885396, 21139419262, 21270233184, 21400327158, 21529701179, 21658355243, 21786289349, 21913503497, 22039997688, 22165771924,
  22290826210, 22415160551, 22538774954, 22661669428, 22783843983, 22905298631, 23026033385, 23146048259, 23265343270, 23383918435,
  23501773774, 23618909306, 23735325054, 23851021041, 23965997292, 24080253832, 24193790689, 24306607891, 24418705467, 24530083448,
  24640741865, 24750680751, 24859900140, 24968400066, 25076180564, 25183241670, 25289583422, 25395205856, 25500109011, 25604292926,
  25707757639, 25810503190, 25912529618, 26013836964, 26114425267, 26214294567, 26313444904, 26411876318, 26509588847, 26606582531,
  26702857409, 26798413518, 26893250895, 26987369576, 27080769597, 27173450991, 27265413792, 27356658031, 27447183738, 27536990942,
  27626079669, 27714449943, 27802101787, 27889035221, 27975250263, 28060746928, 28145525228, 28229585172, 28312926766, 28395550013,
  28477454912, 28558641458, 28639109641, 28718859449, 28797890864, 28876203863, 28953798418, 29030674497, 29106832060, 29182271063,
  29256991454, 29330993176, 29404276164, 29476840346, 29548685642, 29619811963, 29690219213, 29759907285, 29828876064, 29897125423,
  29964655224, 30031465319, 30097555547, 30162925733, 30227575688, 30291505208, 30354714073, 30417202045, 30478968903, 30540014445,
  30600338487, 30659940860, 30718821412, 30776980006, 30834416527, 30891130868, 30947122940, 31002392665, 31056939982, 31110764843,
  31163867212, 31216247066, 31267904396, 31318839204, 31369051504, 31418541320, 31467308689, 31515353657, 31562676281, 31609276627,
  31655154772, 31700310800, 31744744805, 31788456889, 31831447162, 31873715742, 31915262753, 31956088327, 31996192602, 32035575723,
  32074237840, 32112179110, 32149399693, 32185899755, 32221679466, 32256739000, 32291078535, 32324698253, 32357598344, 32389779009,
  32421240452, 32451982877, 32482006491, 32511311498, 32539898106, 32567766520, 32594916945, 32621349591, 32647064666, 32672062376,
  32696342925, 32719906513, 32742753338, 32764883594, 32786297473, 32806995162, 32826976845, 32846242699, 32864792898, 32882627609,
  32899746995, 32916151213, 32931840412, 32946814738, 32961074330, 32974619319, 32987449828, 32999565970, 33010967850, 33021655562,
  33031629192, 33040888814, 33049434490, 33057266273, 33064384202, 33070788305, 33076478596, 33081455076, 33085717733, 33089266541,
  33092101458, 33094222425, 33095629369, 33096322198, 33096300803, 33095565057, 33094114814, 33091949908, 33089070154, 33085475344,
  33081165249, 33076139617, 33070398173, 33063940617, 33056766623, 33048875839, 33040267886, 33030942355, 33020898809, 33010136779,
  32998655766, 32986455235, 32973534617, 32959893306, 32945530657, 32930445986, 32914638565, 32898107624, 32880852345, 32862871863,
  32844165262, 32824731570, 32804569758, 32783678738, 32762057356, 32739704389, 32716618541, 32692798438, 32668242621, 32642949538,
  32616917539, 32590144862, 32562629626, 32534369813, 32505363255, 32475607607, 32445100314, 32413843499, 32381839330, 32349089856,
  32315596962, 32281362581, 32246388609, 32210677625, 32174230848, 32137050103, 32099137181, 32060493833, 32021121774, 31981022681,
  31940198194, 31898649916, 31856379367, 31813388075, 31769677530, 31725249184, 31680104452, 31634244711, 31587671252, 31540385375,
  31492388343, 31443681381, 31394265674, 31344142319, 31293312424, 31241777058, 31189537251, 31136593993, 31082948235, 31028600888,
  30973552821, 30917804812, 30861357650, 30804212083, 30746368820, 30687828525, 30628591823, 30568659971, 30508034742, 30446716500,
  30384705682, 30322002563, 30258607376, 30194520426, 30129741854, 30064271755, 29998110909, 29931259312, 29863716912, 29795483609,
  29726559255, 29656943652, 29586636553, 29515637790, 29443947013, 29371563819, 29298487751, 29224718437, 29150255311, 29075097752,
  28999245224, 28922696990, 28845452696, 28767511630, 28688872869, 28609535428, 28529498257, 28448760242, 28367320362, 28285177368,
  28202329939, 28118776685, 28034516143, 27949546947, 27863867481, 27777476049, 27690370875, 27602550365, 27514012711, 27424755618,
  27334777118, 27244075057, 27152647011, 27060490774, 26967603693, 26873983409, 26779627009, 26684531765, 26588694748, 26492112892,
  26394783033, 26296701843, 26197865825, 26098271363, 25997914687, 25896791867, 25794898821, 25692231251, 25588784859, 25484554957,
  25379536646, 25273724807, 25167114086, 25059698876, 24951473308, 24842431222, 24732566156, 24621871319, 24510339653, 24397963602,
  24284735191, 24170645993, 24055687079, 23939848968, 23823121572, 23705494123, 23586955123, 23467492154, 23347091809, 23225739539,
  23103419446, 22980114044, 22855803892, 22730467146, 22604078895, 22476609443, 22348664342, 22220251515, 22091357583, 21961963562,
  21832077393, 21701696195, 21570910664, 21439546499, 21307683987, 21175320115, 21042451831, 20909076040, 20775189603, 20640789338,
  20505872020, 20370428473, 20234461285, 20097967088, 19960942464, 19823383946, 19685288015, 19546644908, 19407457198, 19267721204,
  19127433200, 18986589378, 18845179415, 18703205872, 18560664783, 18417552094, 18273863696, 18129595414, 17984743004, 17839302151,
  17693261540, 17546623644, 17399383925, 17251537764, 17103080461, 16954007235, 16804400992, 16654330110, 16503613251, 16352260027,
  16200250159, 16047578147, 15894253777, 15740255962, 15585578909, 15430311734, 15274353245, 15117697261, 14960337506, 14802267542,
  14643480814, 14483970645, 14323747332, 14162786712, 14001081664, 13838624872, 13675426891, 13511462040, 13346722530, 13181219069,
  13014924719, 12847888673, 12680064072, 12511422660, 12341955432, 12171653110, 12000506198, 11828525806, 11655681023, 11481961567,
  11307356898, 11131856135, 10955470590, 10778166249, 10599931255, 10420753420, 10240654486, 10059605303, 9877540488, 9694500589,
  9510459134, 9325379008, 9139286070, 8952120160, 8763916702, 8574601301, 8384195158, 8192669481, 8000003447, 7806181146,
  7611178305, 7414969447, 7217535675, 7018853354, 6818897984, 6617645841, 6415064614, 6211150267, 6005847469, 5799124391,
  5590947475, 5381280987, 5170086732, 4957324930, 4742952027, 4526922596, 4309187299, 4089704690, 3868402905, 3645220146,
  3420089384, 3192937098, 2963682597, 2732237457, 2498503116, 2262374014, 2023719056, 1782397277, 1538246575, 1291077364,
  1040667123, 786744192, 528976793, 266944459, 0]

private def eVec130 : List Nat :=
[0, 7250583, 14483614, 21698931, 28896372, 36075776, 43236983, 50379834, 57504170, 64609834,
  71696670, 78764522, 85813236, 92842658, 99852634, 106843015, 113813647, 120764382, 127695071, 134605565,
  141495717, 148365381, 155214411, 162042664, 168849995, 175636263, 182401326, 189145043, 195867274, 202567881,
  209246727, 215903674, 222538586, 229151329, 235741769, 242309773, 248855209, 255377945, 261877852, 268354801,
  274808663, 281239312, 287646620, 294030464, 300390718, 306727259, 313039966, 319328715, 325593388, 331833865,
  338050026, 344241756, 350408936, 356551453, 362669190, 368762035, 374829874, 380872597, 386890092, 392882250,
  398848962, 404790120, 410705617, 416595348, 422459207, 428297091, 434108897, 439894523, 445653867, 451386831,
  457093314, 462773219, 468426448, 474052906, 479652497, 485225126, 490770702, 496289130, 501780321, 507244183,
  512680628, 518089566, 523470910, 528824574, 534150472, 539448519, 544718632, 549960728, 555174724, 560360541,
  565518098, 570647317, 575748119, 580820427, 585864165, 590879259, 595865634, 600823217, 605751937, 610651721,
  615522501, 620364206, 625176769, 629960123, 634714201, 639438940, 644134273, 648800140, 653436477, 658043223,
  662620319, 667167706, 671685325, 676173120, 680631035, 685059015, 689457006, 693824955, 698162811, 702470522,
  706748039, 710995313, 715212296, 719398942, 723555205, 727681039, 731776402, 735841250, 739875543, 743879238,
  747852297, 751794681, 755706352, 759587274, 763437410, 767256727, 771045189, 774802766, 778529424, 782225133,
  785889864, 789523587, 793126275, 796697901, 800238439, 803747864, 807226151, 810673279, 814089225, 817473968,
  820827487, 824149764, 827440779, 830700517, 833928960, 837126092, 840291900, 843426370, 846529488, 849601243,
  852641624, 855650621, 858628224, 861574426, 864489220, 867372597, 870224554, 873045085, 875834186, 878591854,
  881318087, 884012885, 886676245, 889308169, 891908658, 894477713, 897015338, 899521537, 901996313, 904439673,
  906851622, 909232167, 911581316, 913899077, 916185460, 918440474, 920664131, 922856443, 925017420, 927147078,
  929245428, 931312487, 933348269, 935352791, 937326069, 939268121, 941178966, 943058621, 944907107, 946724445,
  948510655, 950265759, 951989780, 953682740, 955344664, 956975576, 958575501, 960144466, 961682496, 963189618,
  964665861, 966111253, 967525823, 968909600, 970262615, 971584899, 972876482, 974137399, 975367680, 976567363,
  977736481, 978875074, 979983178, 981060835, 982108084, 983124968, 984111530, 985067815, 985993867, 986889734,
  987755464, 988591104, 989396704, 990172316, 990917991, 991633781, 992319741, 992975925, 993602389, 994199188,
  994766381, 995304026, 995812181, 996290906, 996740263, 997160313, 997551117, 997912740, 998245245, 998548697,
  998823161, 999068703, 999285390, 999473289, 999632468, 999762997, 999864944, 999938380, 999983375, 1000000000,
  999988328, 999948430, 999880380, 999784251, 999660118, 999508054, 999328135, 999120437, 998885035, 998622006,
  998331427, 998013376, 997667930, 997295168, 996895168, 996468010, 996013772, 995532536, 995024381, 994489388,
  993927638, 993339212, 992724193, 992082661, 991414699, 990720390, 989999817, 989253063, 988480212, 987681346,
  986856551, 986005910, 985129508, 984227429, 983299759, 982346582, 981367985, 980364051, 979334868, 978280521,
  977201096, 976096680, 974967358, 973813218, 972634345, 971430828, 970202752, 968950205, 967673274, 966372047,
  965046610, 963697051, 962323458, 960925919, 959504521, 958059351, 956590499, 955098051, 953582096, 952042721,
  950480016, 948894067, 947284963, 945652791, 943997641, 942319601, 940618757, 938895200, 937149015, 935380293,
  933589120, 931775586, 929939777, 928081783, 926201691, 924299588, 922375564, 920429705, 918462100, 916472836,
  914462001, 912429682, 910375968, 908300945, 906204702, 904087324, 901948900, 899789591, 897609559, 895408961,
  893187958, 890946705, 888685358, 886404072, 884103001, 881782295, 879442108, 877082588, 874703884, 872306143,
  869889513, 867454138, 865000163, 862527730, 860036982, 857528060, 855001103, 852456250, 849893638, 847313405,
  844715686, 842100616, 839468327, 836818952, 834152624, 831469471, 828769624, 826053211, 823320359, 820571196,
  817805845, 815024433, 812227082, 809413915, 806585053, 803740618, 800880730, 798005506, 795115065, 792209525,
  789289000, 786353608, 783403461, 780438673, 777459358, 774465626, 771457589, 768435357, 765399038, 762348742,
  759284575, 756206645, 753115057, 750009917, 746891328, 743759394, 740614219, 737455902, 734284547, 731100252,
  727903118, 724693243, 721470725, 718235662, 714988150, 711728285, 708456162, 705171874, 701875517, 698567182,
  695246961, 691914947, 688571230, 685215899, 681849044, 678470755, 675081118, 671680221, 668268151, 664844994,
  661410834, 657965757, 654509847, 651043186, 647565858, 644077945, 640579527, 637070687, 633551503, 630022056,
  626482425, 622932687, 619372922, 615803204, 612223613, 608634222, 605035108, 601426345, 597808009, 594180171,
  590542906, 586896286, 583240382, 579575267, 575901011, 572217684, 568525357, 564824098, 561113976, 557395060,
  553667417, 549931113, 546186217, 542432793, 538670908, 534900626, 531122012, 527335131, 523540045, 519736819,
  515925513, 512106192, 508278916, 504443746, 500600743, 496749969, 492899195, 489048421, 485197647, 481346873,
  477496099, 473645325, 469794550, 465943775, 462093000, 458242225, 454391450, 450540675, 446689900, 442839125,
  438988350, 435137575, 431286800, 427436025, 423585250, 419734475, 415883700, 412032925, 408182150, 404331375,
  400480600, 396629825, 392779050, 388928275, 385077500, 381226725, 377375950, 373525175, 369674400, 365823625,
  361972850, 358122075, 354271300, 350420525, 346569750, 342718975, 338868200, 335017425, 331166650, 327315875,
  323465100, 319614325, 315763550, 311912775, 308062000, 304211225, 300360450, 296509675, 292658900, 288808125,
  284957350, 281106575, 277255800, 273405025, 269554250, 265703475, 261852700, 258001925, 254151150, 250300375,
  246449600, 242598825, 238748050, 234897275, 231046500, 227195725, 223344950, 219494175, 215643400, 211792625,
  207941850, 204091075, 200240300, 196389525, 192538750, 188687975, 184837200, 180986425, 177135650, 173284875,
  169434100, 165583325, 161732550, 157881775, 154031000, 150180225, 146329450, 142478675, 138627900, 134777125,
  130926350, 127075575, 123224800, 119374025, 115523250, 111672475, 107821700, 103970925, 100120150, 96269375,
  92418600, 88567825, 84717050, 80866275, 77015500, 73164725, 69313950, 65463175, 61612400, 57761625,
  53910850, 50060075, 46209300, 42358525, 38507750, 34656975, 30806200, 26955425, 23104650, 19253875,
  15403100, 11552325, 7701550, 3850775, 0]

private def u130 : List Nat :=
[0, 217875972, 435032392, 651469258, 867186568, 1082184319, 1296462507, 1510021130, 1722860185, 1934979671,
  2146379586, 2357059926, 2567020691, 2776261879, 2984783489, 3192585520, 3399667969, 3606030837, 3811674123, 4016597827,
  4220801948, 4424286486, 4627051442, 4829096817, 5030422613, 5231028829, 5430915467, 5630082529, 5828530017, 6026257934,
  6223266281, 6419555061, 6615124278, 6809973935, 7004104037, 7197514586, 7390205586, 7582177043, 7773428961, 7963961346,
  8153774202, 8342867535, 8531241351, 8718895656, 8905830457, 9092045759, 9277541569, 9462317894, 9646374742, 9829712120,
  10012330036, 10194228495, 10375407507, 10555867079, 10735607219, 10914627936, 11092929237, 11270511130, 11447373623, 11623516725,
  11798940443, 11973644787, 12147629762, 12320895377, 12493441640, 12665268558, 12836376139, 13006764388, 13176433313, 13345382919,
  13513613213, 13681124200, 13847915886, 14013988273, 14179341367, 14343975170, 14507889684, 14671084912, 14833560855, 14995317511,
  15156354880, 15316672960, 15476271748, 15635151239, 15793311429, 15950752309, 16107473870, 16263476103, 16418758996, 16573322534,
  16727166703, 16880291488, 17032696868, 17184382827, 17335349344, 17485596400, 17635123974, 17783932045, 17932020589, 18079389585,
  18226039011, 18371968844, 18517179062, 18661669642, 18805440563, 18948491802, 19090823337, 19232435148, 19373327214, 19513499515,
  19652952032, 19791684747, 19929697640, 20066990696, 20203563898, 20339417232, 20474550683, 20608964238, 20742657886, 20875631616,
  21007885418, 21139419284, 21270233206, 21400327180, 21529701201, 21658355265, 21786289371, 21913503520, 22039997711, 22165771947,
  22290826233, 22415160574, 22538774977, 22661669451, 22783844006, 22905298655, 23026033409, 23146048283, 23265343294, 23383918459,
  23501773798, 23618909330, 23735325078, 23851021065, 23965997317, 24080253857, 24193790714, 24306607916, 24418705492, 24530083473,
  24640741890, 24750680776, 24859900165, 24968400091, 25076180590, 25183241696, 25289583448, 25395205882, 25500109037, 25604292952,
  25707757665, 25810503216, 25912529644, 26013836990, 26114425293, 26214294594, 26313444931, 26411876345, 26509588874, 26606582558,
  26702857436, 26798413545, 26893250922, 26987369603, 27080769624, 27173451018, 27265413819, 27356658058, 27447183766, 27536990970,
  27626079697, 27714449971, 27802101815, 27889035249, 27975250291, 28060746956, 28145525256, 28229585200, 28312926794, 28395550041,
  28477454940, 28558641486, 28639109670, 28718859478, 28797890893, 28876203892, 28953798447, 29030674526, 29106832089, 29182271092,
  29256991483, 29330993205, 29404276193, 29476840375, 29548685671, 29619811992, 29690219242, 29759907314, 29828876093, 29897125452,
  29964655253, 30031465348, 30097555577, 30162925763, 30227575718, 30291505238, 30354714103, 30417202075, 30478968933, 30540014475,
  30600338517, 30659940890, 30718821442, 30776980036, 30834416557, 30891130898, 30947122970, 31002392695, 31056940012, 31110764873,
  31163867242, 31216247096, 31267904426, 31318839234, 31369051534, 31418541350, 31467308719, 31515353687, 31562676311, 31609276657,
  31655154802, 31700310830, 31744744835, 31788456919, 31831447192, 31873715772, 31915262783, 31956088357, 31996192632, 32035575753,
  32074237870, 32112179140, 32149399723, 32185899785, 32221679496, 32256739030, 32291078565, 32324698283, 32357598374, 32389779039,
  32421240482, 32451982907, 32482006521, 32511311528, 32539898136, 32567766550, 32594916975, 32621349621, 32647064696, 32672062406,
  32696342955, 32719906543, 32742753368, 32764883624, 32786297503, 32806995192, 32826976875, 32846242729, 32864792928, 32882627639,
  32899747025, 32916151243, 32931840442, 32946814768, 32961074360, 32974619349, 32987449858, 32999566000, 33010967880, 33021655592,
  33031629222, 33040888844, 33049434520, 33057266303, 33064384232, 33070788335, 33076478626, 33081455106, 33085717763, 33089266571,
  33092101488, 33094222455, 33095629399, 33096322228, 33096300833, 33095565087, 33094114844, 33091949938, 33089070184, 33085475373,
  33081165278, 33076139646, 33070398202, 33063940646, 33056766652, 33048875868, 33040267915, 33030942384, 33020898838, 33010136808,
  32998655795, 32986455264, 32973534646, 32959893335, 32945530686, 32930446015, 32914638594, 32898107653, 32880852374, 32862871892,
  32844165291, 32824731598, 32804569786, 32783678766, 32762057384, 32739704417, 32716618569, 32692798466, 32668242649, 32642949566,
  32616917567, 32590144890, 32562629654, 32534369841, 32505363283, 32475607635, 32445100342, 32413843526, 32381839357, 32349089883,
  32315596989, 32281362608, 32246388636, 32210677652, 32174230875, 32137050130, 32099137208, 32060493860, 32021121801, 31981022708,
  31940198221, 31898649943, 31856379393, 31813388101, 31769677556, 31725249210, 31680104478, 31634244737, 31587671278, 31540385401,
  31492388369, 31443681407, 31394265700, 31344142345, 31293312450, 31241777083, 31189537276, 31136594018, 31082948260, 31028600913,
  30973552846, 30917804837, 30861357675, 30804212108, 30746368845, 30687828550, 30628591848, 30568659995, 30508034766, 30446716524,
  30384705706, 30322002587, 30258607400, 30194520450, 30129741878, 30064271779, 29998110933, 29931259336, 29863716935, 29795483632,
  29726559278, 29656943675, 29586636576, 29515637813, 29443947036, 29371563842, 29298487774, 29224718460, 29150255334, 29075097774,
  28999245246, 28922697012, 28845452718, 28767511652, 28688872891, 28609535450, 28529498279, 28448760264, 28367320384, 28285177389,
  28202329960, 28118776706, 28034516164, 27949546968, 27863867502, 27777476070, 27690370896, 27602550386, 27514012732, 27424755638,
  27334777138, 27244075077, 27152647031, 27060490794, 26967603713, 26873983429, 26779627029, 26684531785, 26588694768, 26492112911,
  26394783052, 26296701862, 26197865844, 26098271382, 25997914706, 25896791886, 25794898840, 25692231270, 25588784877, 25484554975,
  25379536664, 25273724825, 25167114104, 25059698894, 24951473326, 24842431240, 24732566174, 24621871336, 24510339670, 24397963619,
  24284735208, 24170646010, 24055687096, 23939848985, 23823121589, 23705494140, 23586955139, 23467492170, 23347091825, 23225739555,
  23103419462, 22980114060, 22855803908, 22730467162, 22604078911, 22476609458, 22348664357, 22220251530, 22091357598, 21961963577,
  21832077408, 21701696210, 21570910679, 21439546513, 21307684001, 21175320129, 21042451845, 20909076054, 20775189617, 20640789352,
  20505872034, 20370428487, 20234461298, 20097967101, 19960942477, 19823383959, 19685288028, 19546644921, 19407457211, 19267721217,
  19127433213, 18986589390, 18845179427, 18703205884, 18560664795, 18417552106, 18273863708, 18129595426, 17984743016, 17839302162,
  17693261551, 17546623655, 17399383936, 17251537775, 17103080472, 16954007246, 16804401003, 16654330121, 16503613261, 16352260037,
  16200250169, 16047578157, 15894253787, 15740255972, 15585578919, 15430311744, 15274353255, 15117697270, 14960337515, 14802267551,
  14643480823, 14483970654, 14323747341, 14162786721, 14001081673, 13838624880, 13675426899, 13511462048, 13346722538, 13181219077,
  13014924727, 12847888681, 12680064080, 12511422668, 12341955439, 12171653117, 12000506205, 11828525813, 11655681030, 11481961574,
  11307356905, 11131856142, 10955470597, 10778166255, 10599931261, 10420753426, 10240654492, 10059605309, 9877540494, 9694500595,
  9510459140, 9325379013, 9139286075, 8952120165, 8763916707, 8574601306, 8384195163, 8192669486, 8000003452, 7806181151,
  7611178309, 7414969451, 7217535679, 7018853358, 6818897988, 6617645845, 6415064618, 6211150271, 6005847473, 5799124394,
  5590947478, 5381280990, 5170086735, 4957324933, 4742952030, 4526922599, 4309187302, 4089704692, 3868402907, 3645220148,
  3420089386, 3192937100, 2963682599, 2732237459, 2498503118, 2262374016, 2023719057, 1782397278, 1538246576, 1291077365,
  1040667124, 786744193, 528976794, 266944460, 0]

private def c170_out : List Nat :=
[0, 184359084, 368111477, 551257138, 733796027, 915728104, 1097053331, 1277771671, 1457883087, 1637387545,
  1816285010, 1994575450, 2172258832, 2349335125, 2525804299, 2701666325, 2876921174, 3051568819, 3225609233, 3399042390,
  3571868265, 3744086834, 3915698074, 4086701961, 4257098474, 4426887590, 4596069289, 4764643551, 4932610356, 5099969684,
  5266721516, 5432865834, 5598402620, 5763331856, 5927653525, 6091367609, 6254474092, 6416972956, 6578864185, 6740147762,
  6900823671, 7060891895, 7220352417, 7379205220, 7537450288, 7695087603, 7852117147, 8008538903, 8164352852, 8319558976,
  8474157255, 8628147669, 8781530198, 8934304820, 9086471514, 9238030256, 9388981022, 9539323788, 9689058527, 9838185212,
  9986703815, 10134614306, 10281916654, 10428610826, 10574696788, 10720174503, 10865043934, 11009305041, 11152957783, 11296002115,
  11438437992, 11580265365, 11721484184, 11862094395, 12002095941, 12141488765, 12280272804, 12418447993, 12556014264, 12692971545,
  12829319761, 12965058832, 13100188676, 13234709206, 13368620330, 13501921952, 13634613971, 13766696281, 13898168770, 14029031322,
  14159283814, 14288926117, 14417958095, 14546379605, 14674190497, 14801390613, 14927979786, 15053957840, 15179324609, 15304079936,
  15428223676, 15551755696, 15674675872, 15796984090, 15918680243, 16039764233, 16160235970, 16280095374, 16399342371, 16517976895,
  16635998889, 16753408302, 16870205091, 16986389220, 17101960661, 17216919391, 17331265396, 17444998667, 17558119201, 17670627002,
  17782522081, 17893804453, 18004474140, 18114531171, 18223975581, 18332807409, 18441026699, 18548633501, 18655627870, 18762009865,
  18867779551, 18972936995, 19077482271, 19181415455, 19284736628, 19387445875, 19489543285, 19591028951, 19691902968, 19792165437,
  19891816460, 19990856144, 20089284597, 20187101931, 20284308263, 20380903710, 20476888391, 20572262429, 20667025947, 20761179072,
  20854721932, 20947654657, 21039977379, 21131690230, 21222793346, 21313286862, 21403170914, 21492445641, 21581111181, 21669167674,
  21756615259, 21843454077, 21929684268, 22015305973, 22100319332, 22184724486, 22268521575, 22351710739, 22434292116, 22516265846,
  22597632066, 22678390913, 22758542522, 22838087027, 22917024561, 22995355255, 23073079239, 23150196640, 23226707587, 23302612212,
  23377910644, 23452603009, 23526689431, 23600170029, 23673044920, 23745314218, 23816978031, 23888036468, 23958489633, 24028337626,
  24097580542, 24166218471, 24234251498, 24301679704, 24368503165, 24434721950, 24500336124, 24565345745, 24629750867, 24693551536,
  24756747793, 24819339672, 24881327200, 24942710400, 25003489288, 25063663871, 25123234150, 25182200118, 25240561758, 25298319047,
  25355471952, 25412020432, 25467964436, 25523303904, 25578038767, 25632168946, 25685694351, 25738614881, 25790930426, 25842640866,
  25893746067, 25944245884, 25994140159, 26043428723, 26092111394, 26140187975, 26187658257, 26234522016, 26280779014, 26326428998,
  26371471699, 26415906832, 26459734096, 26502953173, 26545563726, 26587565402, 26628957827, 26669740609, 26709913335, 26749475571,
  26788426863, 26826766732, 26864494678, 26901610174, 26938112669, 26974001584, 27009276314, 27043936224, 27077980648, 27111408890,
  27144220219, 27176413869, 27207989038, 27238944884, 27269280523, 27298995028, 27328087424, 27356556686, 27384401736, 27411621437,
  27438214589, 27464179922, 27489516093, 27514221671, 27538295133, 27561734847, 27584539047, 27606709191, 27628246717, 27649153407,
  27669431193, 27689081440, 27708105493, 27726504656, 27744280237, 27761433527, 27777965797, 27793878301, 27809172248, 27823848853,
  27837909314, 27851354809, 27864186498, 27876405496, 27888012872, 27899009730, 27909397210, 27919176323, 27928348034, 27936913401,
  27944873433, 27952229150, 27958981693, 27965131986, 27970680904, 27975629334, 27979978199, 27983728347, 27986880605, 27989435781,
  27991394665, 27992758026, 27993526644, 27993701279, 27993282642, 27992271423, 27990668324, 27988474027, 27985689256, 27982314653,
  27978350743, 27973798096, 27968657261, 27962929317, 27956614312, 27949712766, 27942225178, 27934152026, 27925493767, 27916250837,
  27906423651, 27896012601, 27885018024, 27873440271, 27861279669, 27848536525, 27835211122, 27821303722, 27806814528, 27791743756,
  27776091599, 27759858228, 27743043789, 27725648368, 27707672065, 27689114956, 27669977092, 27650258501, 27629959185, 27609079121,
  27587618262, 27565576493, 27542953715, 27519749803, 27495964606, 27471597945, 27446649614, 27421119897, 27395009478, 27368317970,
  27341045044, 27313190256, 27284753130, 27255733251, 27226130082, 27195943056, 27165172133, 27133816678, 27101876024, 27069349469,
  27036236279, 27002535685, 26968246884, 26933369137, 26897901567, 26861843262, 26825193271, 26787950711, 26750114553, 26711683729,
  26672657238, 26633033928, 26592812943, 26551993157, 26510573283, 26468551988, 26425927894, 26382699575, 26338865677, 26294424674,
  26249374987, 26203714986, 26157442984, 26110557372, 26063056350, 26014938058, 25966200576, 25916842124, 25866860759, 25816254165,
  25765020279, 25713156894, 25660661598, 25607532143, 25553765943, 25499360634, 25444313428, 25388621678, 25332282584, 25275293238,
  25217650657, 25159351732, 25100393223, 25040771796, 24980483998, 24919526252, 24857894863, 24795585967, 24732595698, 24668919887,
  24604554203, 24539494142, 24473735015, 24407271937, 24340099816, 24272213334, 24203606936, 24134274810, 24064210932, 23993408890,
  23921861946, 23849563006, 23776504585, 23702678764, 23628077151, 23552690820, 23476510275, 23399525302, 23321724913, 23243097229,
  23163629318, 23083307007, 23002114596, 22920034504, 22837046739, 22753127239, 22668819939, 22584123097, 22499096553, 22413767553,
  22328041676, 22241917119, 22155387793, 22068456123, 21981120250, 21893378294, 21805228354, 21716664123, 21627688052, 21538298181,
  21448492527, 21358269089, 21267621322, 21176542595, 21085039952, 20993120518, 20900763683, 20807962588, 20714733781, 20621070369,
  20526974892, 20432469040, 20337517037, 20242111739, 20146255637, 20049956160, 19953201102, 19855988033, 19758314484, 19660177978,
  19561575996, 19462511091, 19362980715, 19262977114, 19162497632, 19061544857, 18960116100, 18858219281, 18755841019, 18652962326,
  18549591142, 18445724583, 18341453341, 18236603113, 18131254182, 18025403534, 17919048112, 17812184819, 17704810513, 17596922009,
  17488516077, 17379583540, 17270126981, 17160143029, 17049628263, 16938579213, 16826992355, 16714857924, 16602178488, 16488950362,
  16375169817, 16260833041, 16145929707, 16030462371, 15914427064, 15797819727, 15680636247, 15562872444, 15444524071, 15325586806,
  15206049331, 15085914114, 14965176612, 14843832201, 14721876176, 14599303751, 14476197826, 14352626773, 14228409249, 14103554860,
  13978043322, 13851869128, 13725042059, 13597541021, 13469360214, 13340588748, 13211125423, 13080964053, 12950098353, 12818521880,
  12686228069, 12553210236, 12419478670, 12285009201, 12149794699, 12013827839, 11877119167, 11739642993, 11601391518, 11462375441,
  11322567814, 11182017819, 11040678587, 10898521851, 10755538595, 10611719529, 10467055144, 10321556538, 10175192787, 10027953596,
  9879828410, 9730806335, 9580898667, 9430071376, 9278312590, 9125610104, 8971985642, 8817410035, 8661817882, 8505249711,
  8347679028, 8189068698, 8029444556, 7868746419, 7707009686, 7544159935, 7380218340, 7215156080, 7048952302, 6881591064,
  6713048058, 6543297771, 6372321267, 6200094871, 6026594040, 5851795003, 5675665401, 5498201144, 5319346844, 5139070611,
  4957338821, 4774115668, 4589362880, 4403040592, 4215105156, 4025511044, 3834208804, 3641156864, 3446283221, 3249525917,
  3050817745, 2850084979, 2647246693, 2442214186, 2234888572, 2025163899, 1812908595, 1597981099, 1380218540, 1159430310,
  935392455, 707831167, 476411085, 240704581, 0]

private def c171_out : List Nat :=
[0, 181750091, 362902169, 543456228, 723412264, 902770273, 1081530252, 1259692199, 1437256112, 1614221990,
  1790589833, 1966359642, 2141531417, 2316105160, 2490080873, 2663458558, 2836238219, 3008419859, 3180003482, 3350989092,
  3521376694, 3691166294, 3860357896, 4028951507, 4196947132, 4364344778, 4531144451, 4697346158, 4862949906, 5027955701,
  5192363550, 5356173459, 5519385436, 5681999487, 5844015618, 6005433836, 6166254147, 6326476557, 6486101071, 6645127695,
  6803556433, 6961387290, 7118620269, 7275255374, 7431292607, 7586731970, 7741573464, 7895817090, 8049462847, 8202510733,
  8354960746, 8506812883, 8658067139, 8808723508, 8958781982, 9108242554, 9257105213, 9405369948, 9553036746, 9700105593,
  9846576471, 9992449363, 10137724248, 10282401105, 10426479908, 10569960631, 10712843246, 10855127720, 10996814020, 11137902110,
  11278391950, 11418283497, 11557576706, 11696271529, 11834367914, 11971865806, 12108765145, 12245065869, 12380767911, 12515871201,
  12650375663, 12784281217, 12917587779, 13050295260, 13182403564, 13313912592, 13444822238, 13575132390, 13704842929, 13833953731,
  13962464663, 14090375585, 14217686349, 14344396799, 14470506768, 14596016100, 14720924647, 14845232270, 14968938842, 15092044246,
  15214548375, 15336451129, 15457752416, 15578452152, 15698550261, 15818046675, 15936941333, 16055234180, 16172925170, 16290014263,
  16406501425, 16522386631, 16637669860, 16752351098, 16866430338, 16979907579, 17092782825, 17205056085, 17316727376, 17427796718,
  17538264138, 17648129669, 17757393349, 17866055220, 17974115330, 18081573731, 18188430479, 18294685635, 18400339263, 18505391433,
  18609842217, 18713691691, 18816939936, 18919587036, 19021633077, 19123078150, 19223922349, 19324165771, 19423808515, 19522850684,
  19621292383, 19719133719, 19816374804, 19913015751, 20009056673, 20104497687, 20199338911, 20293580465, 20387222470, 20480265049,
  20572708327, 20664552429, 20755797482, 20846443613, 20936490950, 21025939623, 21114789761, 21203041493, 21290694950, 21377750263,
  21464207562, 21550066977, 21635328637, 21719992673, 21804059213, 21887528386, 21970400319, 22052675139, 22134352972, 22215433942,
  22295918171, 22375805782, 22455096894, 22533791625, 22611890091, 22689392406, 22766298686, 22842609048, 22918323607, 22993442476,
  23067965763, 23141893573, 23215226009, 23287963168, 23360105145, 23431652033, 23502603921, 23572960893, 23642723028, 23711890401,
  23780463082, 23848441135, 23915824619, 23982613588, 24048808091, 24114408169, 24179413860, 24243825193, 24307642192, 24370864875,
  24433493253, 24495527331, 24556967108, 24617812574, 24678063714, 24737720502, 24796782906, 24855250884, 24913124387, 24970403356,
  25027087724, 25083177413, 25138672336, 25193572396, 25247877487, 25301587491, 25354702280, 25407221716, 25459145648, 25510473914,
  25561206340, 25611342738, 25660882909, 25709826639, 25758173702, 25805923857, 25853076848, 25899632406, 25945590244, 25990950061,
  26035711539, 26079874344, 26123438122, 26166402503, 26208767097, 26250531496, 26291695270, 26332257970, 26372219125, 26411578242,
  26450334804, 26488488270, 26526038073, 26562983620, 26599324290, 26635059433, 26670188371, 26704710392, 26738624752, 26771930673,
  26804627338, 26836713893, 26868189442, 26899053046, 26929303718, 26958940423, 26987962071, 27016367516, 27044155548, 27071324890,
  27097874189, 27123802009, 27149106820, 27173786984, 27197840733, 27221269473, 27244074591, 27266257455, 27287819777, 27308763417,
  27329089672, 27348799820, 27367895098, 27386376749, 27404245997, 27421504049, 27438152093, 27454191274, 27469622744, 27484447637,
  27498667068, 27512282136, 27525293893, 27537703347, 27549511541, 27560719554, 27571328338, 27581338799, 27590751934, 27599568696,
  27607790045, 27615417063, 27622450617, 27628891527, 27634740622, 27639998770, 27644666763, 27648745373, 27652235355, 27655137443,
  27657452353, 27659180812, 27660323527, 27660881157, 27660854340, 27660243725, 27659049944, 27657273670, 27654915493, 27651975890,
  27648455381, 27644354466, 27639674173, 27634414504, 27628575931, 27622158905, 27615163858, 27607591199, 27599441318, 27590714583,
  27581411342, 27571531887, 27561076523, 27550045534, 27538439181, 27526257705, 27513501324, 27500170198, 27486264501, 27471784385,
  27456729978, 27441101385, 27424898651, 27408121836, 27390770975, 27372846080, 27354347139, 27335274115, 27315626946, 27295405547,
  27274609765, 27253239464, 27231294482, 27208774630, 27185679693, 27162009429, 27137764083, 27112944298, 27087549653, 27061579786,
  27035034217, 27007912438, 26980214000, 26951938334, 26923084841, 26893653445, 26863643481, 26833054249, 26801885018, 26770135024,
  26737803467, 26704889515, 26671392399, 26637311215, 26602645021, 26567392839, 26531553757, 26495126720, 26458110631, 26420504464,
  26382307041, 26343517478, 26304134623, 26264157164, 26223583745, 26182412964, 26140643370, 26098273587, 26055302066, 26011727205,
  25967547352, 25922760800, 25877365918, 25831360885, 25784743822, 25737512790, 25689665988, 25641201454, 25592116856, 25542410112,
  25492078998, 25441121085, 25389534110, 25337315472, 25284462790, 25230973264, 25176844232, 25122072881, 25066656292, 25010591469,
  24953875292, 24896504510, 24838475780, 24779785641, 24720430508, 24660406677, 24599710279, 24538337441, 24476283990, 24413545591,
  24350117737, 24285995739, 24221174711, 24155649563, 24089414978, 24022465406, 23954795038, 23886397858, 23817267463, 23747397125,
  23676779762, 23605407904, 23533273650, 23460368626, 23386683930, 23312210092, 23236936927, 23160853484, 23083947921, 23006207352,
  22927617657, 22848163196, 22767826460, 22686587542, 22604422490, 22521871368, 22438932445, 22355603981, 22271945815, 22187985193,
  22103627694, 22018871515, 21933710567, 21848147275, 21762179780, 21675806202, 21589024640, 21501828787, 21414221094, 21326199600,
  21237762324, 21148907264, 21059627874, 20969917525, 20879783260, 20789232204, 20698243747, 20606811030, 20514950601, 20422655567,
  20329928468, 20236790994, 20143207369, 20049170448, 19954682724, 19859751624, 19764364944, 19668520253, 19572215082, 19475446954,
  19378213349, 19280516822, 19182354824, 19083719601, 18984608497, 18885024100, 18784963721, 18684435280, 18583425396, 18481915081,
  18379912275, 18277414094, 18174511230, 18071029380, 17967048827, 17862566557, 17757579513, 17652084598, 17546078670, 17439558544,
  17332520990, 17224956831, 17116868650, 17008253076, 16899106688, 16789426016, 16679207536, 16568441483, 16457130425, 16345270677,
  16232858510, 16119890112, 16006355156, 15892256198, 15777589269, 15662350310, 15546535208, 15430139783, 15313159787, 15195590900,
  15077421803, 14958654964, 14839285840, 14719309807, 14598722160, 14477518112, 14355780565, 14233577890, 14110728744, 13987242733,
  13863099573, 13738293757, 13612835066, 13486702406, 13359889977, 13232486889, 13104391942, 12975598950, 12846101628, 12715893532,
  12584968099, 12453318644, 12320955456, 12187854365, 12054008241, 11919409759, 11784069465, 11647961669, 11511078572, 11373430873,
  11234991624, 11095810007, 10955839153, 10815050795, 10673435917, 10530985229, 10387689222, 10243558994, 10098563621, 9952692808,
  9805936000, 9658282303, 9509743013, 9360284100, 9209893692, 9058559584, 8906303500, 8753096271, 8598872496, 8443672703,
  8287470398, 8130228446, 7971972682, 7812642923, 7652274568, 7490793195, 7328219978, 7164526096, 6999690696, 6833697836,
  6666523208, 6498141298, 6328533172, 6157675154, 5985542701, 5812112042, 5637350818, 5461254939, 5283769017, 5104861162,
  4924497750, 4742642975, 4559258565, 4374304655, 4187737597, 3999511863, 3809578001, 3617894439, 3424389174, 3229000248,
  3031660454, 2832296066, 2630826158, 2427162029, 2221204793, 2012848498, 1801961572, 1588402454, 1372008273, 1152588421,
  929918944, 703726033, 473674329, 239336203, 0]

private def c172_m0 : List Nat :=
[0, 179834965, 359078104, 537729438, 715788986, 893256769, 1070132808, 1246417125, 1422109742, 1597210681,
  1771719965, 1945637617, 2118963661, 2291698120, 2463841019, 2635392382, 2806352234, 2976720600, 3146497505, 3315682974,
  3484277032, 3652279704, 3819691016, 3986510993, 4152739661, 4318377045, 4483423170, 4647878062, 4811741745, 4975014243,
  5137695581, 5299785784, 5461284875, 5622192877, 5782509813, 5942235706, 6101370577, 6259914448, 6417867339, 6575229271,
  6732000263, 6888180333, 7043769499, 7198767777, 7353175183, 7506991732, 7660217437, 7812852311, 7964896365, 8116349609,
  8267212052, 8417483700, 8567164560, 8716254635, 8864753928, 9012662439, 9159980167, 9306707110, 9452843262, 9598388616,
  9743343163, 9887706891, 10031479786, 10174661832, 10317253010, 10459253298, 10600662672, 10741481105, 10881708566, 11021345021,
  11160390434, 11298844765, 11436707969, 11573979999, 11710660803, 11846750326, 11982248508, 12117155285, 12251470587, 12385194341,
  12518326469, 12650866886, 12782815502, 12914172222, 13044936945, 13175109562, 13304689958, 13433678012, 13562073593, 13689876564,
  13817086778, 13943704079, 14069728320, 14195159362, 14319997076, 14444241340, 14567892043, 14690949085, 14813412374, 14935281825,
  15056557361, 15177238912, 15297326415, 15416819815, 15535719064, 15654024119, 15771734945, 15888851514, 16005373803, 16121301796,
  16236635482, 16351374857, 16465519922, 16579070684, 16692027156, 16804389355, 16916157304, 17027331031, 17137910568, 17247895955,
  17357287235, 17466084456, 17574287669, 17681896932, 17788912304, 17895333850, 18001161638, 18106395740, 18211036232, 18315083192,
  18418536702, 18521396848, 18623663717, 18725337402, 18826417996, 18926905597, 19026800305, 19126102222, 19224811452, 19322928102,
  19420452283, 19517384105, 19613723681, 19709471125, 19804626553, 19899190083, 19993161833, 20086541923, 20179330474, 20271527608,
  20363133448, 20454148117, 20544571739, 20634404439, 20723646342, 20812297572, 20900358255, 20987828515, 21074708478, 21160998268,
  21246698009, 21331807824, 21416327836, 21500258167, 21583598937, 21666350266, 21748512273, 21830085075, 21911068788, 21991463525,
  22071269399, 22150486519, 22229114994, 22307154929, 22384606431, 22461469610, 22537744572, 22613431420, 22688530254, 22763041170,
  22836964261, 22910299616, 22983047319, 23055207454, 23126780101, 23197765333, 23268163221, 23337973829, 23407197217, 23475833438,
  23543882543, 23611344574, 23678219570, 23744507562, 23810208577, 23875322634, 23939849747, 24003789922, 24067143160, 24129909455,
  24192088795, 24253681161, 24314686525, 24375104851, 24434936096, 24494180208, 24552837126, 24610906780, 24668389092, 24725283973,
  24781591325, 24837311041, 24892443003, 24946987083, 25000943141, 25054311029, 25107090585, 25159281636, 25210883996, 25261897468,
  25312321841, 25362156891, 25411402381, 25460058060, 25508123661, 25555598904, 25602483493, 25648777117, 25694479447, 25739590138,
  25784108827, 25828035134, 25871368660, 25914108986, 25956255673, 25997808264, 26038766278, 26079129212, 26118896541, 26158067715,
  26196642158, 26234619270, 26271998422, 26308778956, 26344960185, 26380541392, 26415521825, 26449900698, 26483677190, 26516850439,
  26549419544, 26581383561, 26612741498, 26643492315, 26673634920, 26703168162, 26732090829, 26760401642, 26788099247, 26815182207,
  26841648992, 26867497967, 26892727367, 26917338559, 26941332893, 26964711700, 26987476295, 27009628331, 27031169612, 27052101381,
  27072424863, 27092141242, 27111251709, 27129757436, 27147659578, 27164959272, 27181657613, 27197755702, 27213254623, 27228155442,
  27242459208, 27256166925, 27269279552, 27281798085, 27293723555, 27305056867, 27315798880, 27325950546, 27335512770, 27344486467,
  27352872673, 27360672210, 27367885853, 27374514388, 27380558638, 27386019352, 27390897260, 27395193072, 27398907482, 27402041163,
  27404594801, 27406569061, 27407964561, 27408781899, 27409021684, 27408684507, 27407771001, 27406281718, 27404217096, 27401577617,
  27398363742, 27394576459, 27390215735, 27385282004, 27379775681, 27373697160, 27367046816, 27359825001, 27352032049, 27343668272,
  27334733927, 27325229285, 27315154595, 27304510086, 27293295963, 27281512412, 27269159560, 27256237548, 27242746495, 27228686498,
  27214057631, 27198859907, 27183093354, 27166757978, 27149853759, 27132380656, 27114338601, 27095727504, 27076547250, 27056797658,
  27036478563, 27015589774, 26994131075, 26972102223, 26949502950, 26926333470, 26902594394, 26878285275, 26853405725, 26827955240,
  26801933286, 26775339390, 26748172959, 26720433369, 26692120518, 26663233718, 26633772246, 26603735349, 26573122240, 26541932098,
  26510164069, 26477817363, 26444891054, 26411384180, 26377295743, 26342624811, 26307370308, 26271531120, 26235106200, 26198094352,
  26160494673, 26122305991, 26083526978, 26044156260, 26004192419, 25963633988, 25922479574, 25880727612, 25838376486, 25795424529,
  25751870019, 25707711311, 25662946571, 25617573907, 25571591367, 25524997136, 25477789240, 25429965337, 25381523335, 25332460998,
  25282775888, 25232465732, 25181527919, 25129960061, 25077759349, 25024923115, 24971448539, 24917332694, 24862572580, 24807165072,
  24751106915, 24694394762, 24637025149, 24578994488, 24520299076, 24460935041, 24400898511, 24340185314, 24278791117, 24216711417,
  24153941529, 24090476573, 24026311464, 23961440894, 23895859322, 23829560950, 23762539773, 23694789401, 23626303123, 23557073876,
  23487094207, 23416356239, 23344851623, 23272571484, 23199506383, 23125646171, 23050979935, 22975495877, 22899181162, 22822021726,
  22744001995, 22665104535, 22585309529, 22504593136, 22423492379, 22342005552, 22260130924, 22177866755, 22095272884, 22012376557,
  21929083353, 21845391469, 21761294816, 21676795819, 21591892619, 21506583336, 21420866069, 21334734511, 21248191113, 21161233914,
  21073860933, 20986070168, 20897855073, 20809209019, 20720139048, 20630652287, 20540728125, 20450359703, 20359563568, 20268332829,
  20176670025, 20084596845, 19992077514, 19899104888, 19805681459, 19711814654, 19617492268, 19522711871, 19427470995, 19331767162,
  19235597852, 19138965620, 19041867916, 18944296987, 18846250177, 18747730074, 18648733990, 18549269844, 18449324255, 18348878235,
  18247939724, 18146505837, 18044667268, 17942249713, 17839333455, 17735915479, 17631992730, 17527562109, 17422620475, 17317164643,
  17211191384, 17104691519, 16997667633, 16890116354, 16782034261, 16673417884, 16564263699, 16454561940, 16344315177, 16233519724,
  16122171852, 16010267748, 15897797087, 15784762424, 15671159790, 15556985126, 15442234319, 15326903189, 15210987488, 15094482896,
  14977378094, 14859675550, 14741370721, 14622458983, 14502935631, 14382795878, 14262122625, 14140984245, 14019199394, 13896777678,
  13773698812, 13649957291, 13525562895, 13400494530, 13274746395, 13148407602, 13021376950, 12893648252, 12765215225, 12636071424,
  12506210286, 12375625126, 12244326233, 12112289437, 11979507608, 11845973421, 11711697421, 11576653920, 11440835118, 11304251714,
  11166876760, 11028759438, 10889852879, 10750128816, 10609578233, 10468191840, 10325960128, 10182894195, 10038963117, 9894156599,
  9748464086, 9601874684, 9454399689, 9306005071, 9156678958, 9006409144, 8855217354, 8703074420, 8549914939, 8395779440,
  8240641430, 8084463772, 7927272303, 7769006839, 7609702779, 7449285701, 7287776779, 7125147192, 6961376087, 6796447522,
  6630337189, 6463019574, 6294475742, 6124682019, 5953613861, 5781247497, 5607550568, 5432518983, 5256097356, 5078253796,
  4898954679, 4718164199, 4535844084, 4351954468, 4166451704, 3979290264, 3790420697, 3599801430, 3407360459, 3213035828,
  3016760329, 2818460236, 2618054623, 2415454789, 2210561847, 2003269847, 1793447216, 1580952392, 1365622506, 1147266948,
  925661766, 700533150, 471545740, 238271908, 0]

private def c172_out : List Nat :=
[0, 179828812, 359065819, 537711040, 715764496, 893226207, 1070096194, 1246374480, 1422061086, 1597156035,
  1771659350, 1945571054, 2118891171, 2291619725, 2463756740, 2635302240, 2806256251, 2976618797, 3146389903, 3315569595,
  3484157898, 3652154838, 3819560440, 3986374729, 4152597731, 4318229471, 4483269975, 4647719268, 4811577374, 4974844319,
  5137520127, 5299604822, 5461098428, 5622000968, 5782312465, 5942032942, 6101162421, 6259700923, 6417648469, 6575005079,
  6731770773, 6887945569, 7043529484, 7198522535, 7352924739, 7506736109, 7659956660, 7812586404, 7964625352, 8116073514,
  8266930899, 8417197515, 8566873366, 8715958457, 8864452791, 9012356368, 9159669187, 9306391245, 9452522537, 9598063056,
  9743012793, 9887371736, 10031139872, 10174317184, 10316903653, 10458899258, 10600303974, 10741117774, 10881340628, 11020972502,
  11160013359, 11298463159, 11436321858, 11573589409, 11710265760, 11846350856, 11981844637, 12116747038, 12251057991, 12384777422,
  12517905253, 12650441399, 12782385771, 12913738273, 13044498804, 13174667255, 13304243512, 13433227453, 13561618948, 13689417859,
  13816624039, 13943237333, 14069257594, 14194684683, 14319518470, 14443758834, 14567405664, 14690458859, 14812918328, 14934783986,
  15056055756, 15176733568, 15296817359, 15416307074, 15535202664, 15653504088, 15771211310, 15888324301, 16004843039, 16120767508,
  16236097698, 16350833604, 16464975227, 16578522574, 16691475658, 16803834496, 16915599111, 17026769531, 17137345789, 17247327924,
  17356715979, 17465510002, 17573710045, 17681316164, 17788328420, 17894746877, 18000571603, 18105802670, 18210440154, 18314484133,
  18417934689, 18520791908, 18623055878, 18724726691, 18825804440, 18926289223, 19026181141, 19125480295, 19224186789, 19322300730,
  19419822228, 19516751395, 19613088343, 19708833186, 19803986040, 19898547022, 19992516251, 20085893847, 20178679931, 20270874625,
  20362478052, 20453490335, 20543911598, 20633741966, 20722981563, 20811630515, 20899688946, 20987156981, 21074034746, 21160322364,
  21246019960, 21331127657, 21415645577, 21499573842, 21582912574, 21665661891, 21747821913, 21829392756, 21910374536, 21990767367,
  22070571361, 22149786627, 22228413274, 22306451408, 22383901135, 22460762565, 22537035804, 22612720955, 22687818118, 22762327390,
  22836248863, 22909582625, 22982328762, 23054487357, 23126058489, 23197042233, 23267438658, 23337247829, 23406469805, 23475104641,
  23543152385, 23610613082, 23677486769, 23743773478, 23809473235, 23874586059, 23939111964, 24003050957, 24066403038, 24129168201,
  24191346435, 24252937720, 24313942028, 24374359323, 24434189562, 24493432692, 24552088653, 24610157376, 24667638781, 24724532780,
  24780839275, 24836558159, 24891689314, 24946232610, 25000187910, 25053555064, 25106333910, 25158524275, 25210125974, 25261138809,
  25311562570, 25361397032, 25410641958, 25459297097, 25507362182, 25554836933, 25601721054, 25648014233, 25693716142, 25738826436,
  25783344752, 25827270710, 25870603910, 25913343934, 25955490343, 25997042678, 26038000460, 26078363185, 26118130329, 26157301341,
  26195875645, 26233852641, 26271231700, 26308012164, 26344193346, 26379774529, 26414754961, 26449133856, 26482910392, 26516083709,
  26548652904, 26580617033, 26611975105, 26642726080, 26672868865, 26702402309, 26731325201, 26759636261, 26787334134, 26814417385,
  26840884483, 26866733793, 26891963550, 26916575121, 26940569855, 26963949084, 26986714122, 27008866623, 27030408390, 27051340666,
  27071664676, 27091381604, 27110492640, 27128998957, 27146901710, 27164202035, 27180901027, 27196999787, 27212499399, 27227400929,
  27241705426, 27255413893, 27268527290, 27281046613, 27292972892, 27304307032, 27315049892, 27325202424, 27334765533, 27343740134,
  27352127263, 27359927741, 27367142343, 27373771855, 27379817101, 27385278829, 27390157768, 27394454630, 27398170107, 27401304874,
  27403859615, 27405834996, 27407231634, 27408050127, 27408291084, 27407955096, 27407042797, 27405554737, 27403491355, 27400853132,
  27397640531, 27393854537, 27389495119, 27384562711, 27379057727, 27372980561, 27366331587, 27359111159, 27351319610, 27342957251,
  27334024340, 27324521147, 27314447922, 27303804893, 27292592266, 27280810226, 27268458900, 27255538429, 27242048932, 27227990506,
  27213363224, 27198167100, 27182402162, 27166068415, 27149165840, 27131694394, 27113654011, 27095044601, 27075866047, 27056118169,
  27035800802, 27014913755, 26993456812, 26971429730, 26948832240, 26925664557, 26901927291, 26877619996, 26852742283, 26827293648,
  26801273557, 26774681537, 26747516995, 26719779307, 26691468371, 26662583498, 26633123967, 26603089023, 26572477879, 26541289715,
  26509523676, 26477178973, 26444254679, 26410749833, 26376663435, 26341994554, 26306742115, 26270905002, 26234482170, 26197472421,
  26159874852, 26121688292, 26082911412, 26043542839, 26003581154, 25963024891, 25921872656, 25880122884, 25837773960, 25794824216,
  25751271930, 25707115457, 25662352963, 25616982556, 25571002283, 25524410330, 25477204723, 25429383120, 25380943427, 25331883410,
  25282200631, 25231892816, 25180957355, 25129391858, 25077193518, 25024359666, 24970887481, 24916774038, 24862016336, 24806611249,
  24750555523, 24693845811, 24636478648, 24578450448, 24519757506, 24460395951, 24400361910, 24339651212, 24278259523, 24216182341,
  24153414980, 24089952559, 24025789995, 23960921979, 23895342970, 23829047170, 23762028573, 23694280791, 23625797112, 23556570472,
  23486593420, 23415858077, 23344356094, 23272078597, 23199016147, 23125158594, 23050495025, 22975013643, 22898701612, 22821544868,
  22743527837, 22664633086, 22584840797, 22504127130, 22423029098, 22341544996, 22259673093, 22177411649, 22094820503, 22011926901,
  21928636422, 21844947263, 21760853335, 21676357063, 21591456588, 21506150030, 21420435488, 21334306655, 21247765982, 21160811508,
  21073441252, 20985653212, 20897440842, 20808797513, 20719730267, 20630246231, 20540324794, 20449959097, 20359165687, 20267937673,
  20176277594, 20084207140, 19991690535, 19898720634, 19805299930, 19711435850, 19617116189, 19522338518, 19427100367, 19331399259,
  19235232674, 19138603167, 19041508189, 18943939986, 18845895902, 18747378524, 18648385165, 18548923744, 18448980880, 18348537585,
  18247601799, 18146170637, 18044334793, 17941919963, 17839006430, 17735591180, 17631671156, 17527243260, 17422304352, 17316851246,
  17210880712, 17104383573, 16997362412, 16889813858, 16781734490, 16673120838, 16563969378, 16454270345, 16344026307, 16233233579,
  16121888432, 16009987053, 15897519117, 15784487179, 15670887270, 15556715331, 15441967249, 15326638844, 15210725868, 15094224001,
  14977121924, 14859422105, 14741120001, 14622210988, 14502690361, 14382553333, 14261882806, 14140747151, 14018965025, 13896546034,
  13773469894, 13649731098, 13525339427, 13400273787, 13274528378, 13148192310, 13021164383, 12893438411, 12765008109, 12635867033,
  12506008620, 12375426185, 12244130017, 12112095946, 11979316842, 11845785380, 11711512106, 11576471330, 11440655253, 11304074574,
  11166702345, 11028587748, 10889683914, 10749962576, 10609414718, 10468031050, 10325802063, 10182738855, 10038810502, 9894006709,
  9748316921, 9601730244, 9454257974, 9305866081, 9156542693, 9006275605, 8855086541, 8702946332, 8549789577, 8395656804,
  8240521519, 8084346587, 7927157843, 7768895104, 7609593769, 7449179416, 7287673219, 7125046357, 6961277977, 6796352137,
  6630244529, 6462929639, 6294388533, 6124597535, 5953532102, 5781168463, 5607474259, 5432445400, 5256026498, 5078185663,
  4898889271, 4718101516, 4535784126, 4351897236, 4166397198, 3979238484, 3790371642, 3599755100, 3407316854, 3212994948,
  3016722174, 2818424806, 2618021918, 2415424809, 2210534593, 2003245318, 1793425412, 1580933314, 1365606153, 1147253321,
  925650864, 700524973, 471540289, 238269183, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 604 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 474 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 102353631 103147070 1000000 tailC_130_1024 474 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 326211218521 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    326211218521 * 793439 ^ 100 ≤ 30 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 30 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 604, (runPrimalTours 604 130 1024 100 (gsInitList180 604)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 604) (b := 130) (epsP := 1024) (s_sub_b := 474) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 102353631) (bp := 103147070) (p := 793439) (q := 1000000)
    (D := 1000000000) (A := 326211218521) (B := 30) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 604 170 44000 7 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 434) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 604 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 433) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 604 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 432) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 604 172 44000 5 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 432) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 604 172 44000 19 c171_out = c172_out := by
  have ha0 : runPrimalTours 604 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 604 172 44000 19 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 604 172 44000 t c171_out) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 604 172 44000 14 5 c171_out).trans
        ((congrArg (runPrimalTours 604 172 44000 5) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 604 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 604 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 179828171 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 604 W14_D_FIN W14_EPS_172 (runCone 604 w14OuterCone c172_out) = 179828171 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 179828171 D24 (2125764 * 2125764) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 604 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 604 604 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 604 604 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 604, (gsSchedUQ24_180 604 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 604 w14OuterStages = (runPrimalTours 604 172 W14_EPS_172 19 (runPrimalTours 604 171 W14_EPS_172 3 (runPrimalTours 604 170 W14_EPS_172 7 (runPrimalTours 604 130 W14_EPS_PRE 100 (gsInitList180 604))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 604 w14OuterStages = (runPrimalTours 604 172 44000 19 (runPrimalTours 604 171 44000 3 (runPrimalTours 604 170 44000 7 (runPrimalTours 604 130 1024 100 (gsInitList180 604))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 604, (runPrimalTours 604 170 44000 7 (runPrimalTours 604 130 1024 100 (gsInitList180 604))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h_stage0_le r hr
  have h2 : ∀ r ≤ 604, (runPrimalTours 604 171 44000 3 (runPrimalTours 604 170 44000 7 (runPrimalTours 604 130 1024 100 (gsInitList180 604)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 604 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 604) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 604) (le_refl 604)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 604) (le_refl 604)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 179828171 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 604 W14_D_FIN W14_EPS_172
            (runCone 604 w14OuterCone (gsSchedUQ24_180 604 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 604 W14_D_FIN W14_EPS_172 (runCone 604 w14OuterCone c172_out) := hmono_n
      _ = 179828171 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((179828171 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2125764 * 2125764 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
