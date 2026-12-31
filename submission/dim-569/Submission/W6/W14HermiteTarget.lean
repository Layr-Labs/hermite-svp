import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 569` Hermite Multiplier (`gamma = 1565895 / 10000 = 156.589500`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x6 -> 171x2 -> 172x22` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `169571598` (`gamma_exact = 156.589453 <= 156.589500`).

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
def W14_GAMMA_NUM : Nat := 1565895
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 170 6 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 22 W14_EPS_172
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
[0, 1434704384, 2864356992, 4288957824, 5708506880, 7123004160, 8532449664, 9936843392, 11336185344, 12730475520,
  14119713920, 15503900544, 16883035392, 18257118464, 19626149760, 20990129280, 22349057024, 23702932992, 25051757184, 26395529600,
  27734250240, 29067919104, 30396536192, 31720101504, 33038615040, 34352076800, 35660486784, 36963844992, 38262151424, 39555406080,
  40843608960, 42126760064, 43404859392, 44677906944, 45945902720, 47208846720, 48466738944, 49719579392, 50967368064, 52210104960,
  53447790080, 54680423424, 55908004992, 57130534784, 58348012800, 59560439040, 60767813504, 61970136192, 63167407104, 64359626240,
  65546793600, 66728909184, 67905972992, 69077985024, 70244945280, 71406853760, 72563710464, 73715515392, 74862268544, 76003969920,
  77140619520, 78272217344, 79398763392, 80520257664, 81636700160, 82748090880, 83854429824, 84955716992, 86051952384, 87143136000,
  88229267840, 89310347904, 90386376192, 91457352704, 92523277440, 93584150400, 94639971584, 95690740992, 96736458624, 97777124480,
  98812738560, 99843300864, 100868811392, 101889270144, 102904677120, 103915032320, 104920335744, 105920587392, 106915787264, 107905935360,
  108891031680, 109871076224, 110846068992, 111816009984, 112780899200, 113740736640, 114695522304, 115645256192, 116589938304, 117529568640,
  118464147200, 119393673984, 120318148992, 121237572224, 122151943680, 123061263360, 123965531264, 124864747392, 125758911744, 126648024320,
  127532085120, 128411094144, 129285051392, 130153956864, 131017810560, 131876612480, 132730362624, 133579060992, 134422707584, 135261302400,
  136094845440, 136923336704, 137746776192, 138565163904, 139378499840, 140186784000, 140990016384, 141788196992, 142581325824, 143369402880,
  144152428160, 144930401664, 145703323392, 146471193344, 147234011520, 147991777920, 148744492544, 149492155392, 150234766464, 150972325760,
  151704833280, 152432289024, 153154692992, 153872045184, 154584345600, 155291594240, 155993791104, 156690936192, 157383029504, 158070071040,
  158752060800, 159428998784, 160100884992, 160767719424, 161429502080, 162086232960, 162737912064, 163384539392, 164026114944, 164662638720,
  165294110720, 165920530944, 166541899392, 167158216064, 167769480960, 168375694080, 168976855424, 169572964992, 170164022784, 170750028800,
  171330983040, 171906885504, 172477736192, 173043535104, 173604282240, 174159977600, 174710621184, 175256212992, 175796753024, 176332241280,
  176862677760, 177388062464, 177908395392, 178423676544, 178933905920, 179439083520, 179939209344, 180434283392, 180924305664, 181409276160,
  181889194880, 182364061824, 182833876992, 183298640384, 183758352000, 184213011840, 184662619904, 185107176192, 185546680704, 185981133440,
  186410534400, 186834883584, 187254180992, 187668426624, 188077620480, 188481762560, 188880852864, 189274891392, 189663878144, 190047813120,
  190426696320, 190800527744, 191169307392, 191533035264, 191891711360, 192245335680, 192593908224, 192937428992, 193275897984, 193609315200,
  193937680640, 194260994304, 194579256192, 194892466304, 195200624640, 195503731200, 195801785984, 196094788992, 196382740224, 196665639680,
  196943487360, 197216283264, 197484027392, 197746719744, 198004360320, 198256949120, 198504486144, 198746971392, 198984404864, 199216786560,
  199444116480, 199666394624, 199883620992, 200095795584, 200302918400, 200504989440, 200702008704, 200893976192, 201080891904, 201262755840,
  201439568000, 201611328384, 201778036992, 201939693824, 202096298880, 202247852160, 202394353664, 202535803392, 202672201344, 202803547520,
  202929841920, 203051084544, 203167275392, 203278414464, 203384501760, 203485537280, 203581521024, 203672452992, 203758333184, 203839161600,
  203914938240, 203985663104, 204051336192, 204111957504, 204167527040, 204218044800, 204263510784, 204303924992, 204339287424, 204369598080,
  204394856960, 204415064064, 204430219392, 204440322944, 204445374720, 204445374720, 204440322944, 204430219392, 204415064064, 204394856960,
  204369598080, 204339287424, 204303924992, 204263510784, 204218044800, 204167527040, 204111957504, 204051336192, 203985663104, 203914938240,
  203839161600, 203758333184, 203672452992, 203581521024, 203485537280, 203384501760, 203278414464, 203167275392, 203051084544, 202929841920,
  202803547520, 202672201344, 202535803392, 202394353664, 202247852160, 202096298880, 201939693824, 201778036992, 201611328384, 201439568000,
  201262755840, 201080891904, 200893976192, 200702008704, 200504989440, 200302918400, 200095795584, 199883620992, 199666394624, 199444116480,
  199216786560, 198984404864, 198746971392, 198504486144, 198256949120, 198004360320, 197746719744, 197484027392, 197216283264, 196943487360,
  196665639680, 196382740224, 196094788992, 195801785984, 195503731200, 195200624640, 194892466304, 194579256192, 194260994304, 193937680640,
  193609315200, 193275897984, 192937428992, 192593908224, 192245335680, 191891711360, 191533035264, 191169307392, 190800527744, 190426696320,
  190047813120, 189663878144, 189274891392, 188880852864, 188481762560, 188077620480, 187668426624, 187254180992, 186834883584, 186410534400,
  185981133440, 185546680704, 185107176192, 184662619904, 184213011840, 183758352000, 183298640384, 182833876992, 182364061824, 181889194880,
  181409276160, 180924305664, 180434283392, 179939209344, 179439083520, 178933905920, 178423676544, 177908395392, 177388062464, 176862677760,
  176332241280, 175796753024, 175256212992, 174710621184, 174159977600, 173604282240, 173043535104, 172477736192, 171906885504, 171330983040,
  170750028800, 170164022784, 169572964992, 168976855424, 168375694080, 167769480960, 167158216064, 166541899392, 165920530944, 165294110720,
  164662638720, 164026114944, 163384539392, 162737912064, 162086232960, 161429502080, 160767719424, 160100884992, 159428998784, 158752060800,
  158070071040, 157383029504, 156690936192, 155993791104, 155291594240, 154584345600, 153872045184, 153154692992, 152432289024, 151704833280,
  150972325760, 150234766464, 149492155392, 148744492544, 147991777920, 147234011520, 146471193344, 145703323392, 144930401664, 144152428160,
  143369402880, 142581325824, 141788196992, 140990016384, 140186784000, 139378499840, 138565163904, 137746776192, 136923336704, 136094845440,
  135261302400, 134422707584, 133579060992, 132730362624, 131876612480, 131017810560, 130153956864, 129285051392, 128411094144, 127532085120,
  126648024320, 125758911744, 124864747392, 123965531264, 123061263360, 122151943680, 121237572224, 120318148992, 119393673984, 118464147200,
  117529568640, 116589938304, 115645256192, 114695522304, 113740736640, 112780899200, 111816009984, 110846068992, 109871076224, 108891031680,
  107905935360, 106915787264, 105920587392, 104920335744, 103915032320, 102904677120, 101889270144, 100868811392, 99843300864, 98812738560,
  97777124480, 96736458624, 95690740992, 94639971584, 93584150400, 92523277440, 91457352704, 90386376192, 89310347904, 88229267840,
  87143136000, 86051952384, 84955716992, 83854429824, 82748090880, 81636700160, 80520257664, 79398763392, 78272217344, 77140619520,
  76003969920, 74862268544, 73715515392, 72563710464, 71406853760, 70244945280, 69077985024, 67905972992, 66728909184, 65546793600,
  64359626240, 63167407104, 61970136192, 60767813504, 59560439040, 58348012800, 57130534784, 55908004992, 54680423424, 53447790080,
  52210104960, 50967368064, 49719579392, 48466738944, 47208846720, 45945902720, 44677906944, 43404859392, 42126760064, 40843608960,
  39555406080, 38262151424, 36963844992, 35660486784, 34352076800, 33038615040, 31720101504, 30396536192, 29067919104, 27734250240,
  26395529600, 25051757184, 23702932992, 22349057024, 20990129280, 19626149760, 18257118464, 16883035392, 15503900544, 14119713920,
  12730475520, 11336185344, 9936843392, 8532449664, 7123004160, 5708506880, 4288957824, 2864356992, 1434704384, 0]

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
[0, 205340411, 409961278, 613862607, 817044402, 1019506668, 1221249412, 1422272638, 1622576353, 1822160564,
  2021025276, 2219170497, 2416596233, 2613302491, 2809289279, 3004556604, 3199104474, 3392932896, 3586041879, 3778431430,
  3970101557, 4161052268, 4351283571, 4540795475, 4729587987, 4917661116, 5105014869, 5291649255, 5477564281, 5662759954,
  5847236282, 6030993272, 6214030932, 6396349267, 6577948284, 6758827989, 6938988387, 7118429483, 7297151281, 7475153785,
  7652436998, 7829000923, 8004845561, 8179970914, 8354376981, 8528063761, 8701031252, 8873279451, 9044808353, 9215617953,
  9385708243, 9555079215, 9723730859, 9891663162, 10058876111, 10225369691, 10391143885, 10556198676, 10720534045, 10884149973,
  11047046439, 11209223423, 11370680903, 11531418857, 11691437264, 11850736100, 12009315344, 12167174972, 12324314963, 12480735294,
  12636435943, 12791416889, 12945678111, 13099219588, 13252041300, 13404143227, 13555525352, 13706187656, 13856130122, 14005352735,
  14153855479, 14301638340, 14448701306, 14595044364, 14740667504, 14885570716, 15029753992, 15173217325, 15315960709, 15457984140,
  15599287615, 15739871132, 15879734691, 16018878292, 16157301939, 16295005635, 16431989386, 16568253200, 16703797084, 16838621049,
  16972725107, 17106109271, 17238773556, 17370717977, 17501942553, 17632447302, 17762232245, 17891297404, 18019642802, 18147268463,
  18274174414, 18400360681, 18525827293, 18650574280, 18774601671, 18897909499, 19020497796, 19142366595, 19263515931, 19383945840,
  19503656357, 19622647519, 19740919364, 19858471930, 19975305255, 20091419379, 20206814340, 20321490179, 20435446935, 20548684648,
  20661203359, 20773003106, 20884083930, 20994445870, 21104088965, 21213013253, 21321218772, 21428705559, 21535473651, 21641523082,
  21746853887, 21851466099, 21955359749, 22058534867, 22160991481, 22262729618, 22363749303, 22464050558, 22563633403, 22662497856,
  22760643931, 22858071641, 22954780996, 23050772001, 23146044659, 23240598968, 23334434924, 23427552518, 23519951737, 23611632562,
  23702594971, 23792838937, 23882364426, 23971171400, 24059259813, 24146629615, 24233280748, 24319213147, 24404426740, 24488921446,
  24572697178, 24655753838, 24738091321, 24819709510, 24900608279, 24980787491, 25060246997, 25138986635, 25217006231, 25294305596,
  25370884527, 25446742803, 25521880185, 25596296453, 25669991406, 25742964859, 25815216643, 25886746606, 25957554611, 26027640542,
  26097004294, 26165645776, 26233564912, 26300761640, 26367235911, 26432987690, 26498016955, 26562323696, 26625907914, 26688769624,
  26750908851, 26812325630, 26873020008, 26932992042, 26992241799, 27050769354, 27108574792, 27165658207, 27222019702, 27277659386,
  27332577376, 27386773797, 27440248781, 27493002466, 27545034997, 27596346525, 27646937205, 27696807198, 27745956670, 27794385791,
  27842094736, 27889083682, 27935352811, 27980902312, 28025732388, 28069843241, 28113235077, 28155908101, 28197862519, 28239098537,
  28279616361, 28319416197, 28358498254, 28396862740, 28434509861, 28471439820, 28507652818, 28543149053, 28577928720, 28611992009,
  28645339109, 28677970202, 28709885466, 28741085075, 28771569197, 28801337994, 28830391622, 28858730231, 28886353967, 28913262970,
  28939457370, 28964937290, 28989702843, 29013754133, 29037091256, 29059714296, 29081623328, 29102818415, 29123299608, 29143066947,
  29162120460, 29180460161, 29198086051, 29214998118, 29231196337, 29246680664, 29261451042, 29275507396, 29288849635, 29301477650,
  29313391314, 29324590482, 29335074987, 29344844643, 29353899243, 29362238558, 29369862337, 29376770304, 29382962159, 29388437576,
  29393196203, 29397237660, 29400561540, 29403167404, 29405054785, 29406223182, 29406672061, 29406400853, 29405408952, 29403695714,
  29401260453, 29398102443, 29394220912, 29389615044, 29384283973, 29378226782, 29371442500, 29363930099, 29355688489, 29346716517,
  29337012961, 29326576524, 29315405832, 29303499425, 29290855753, 29277473164, 29263349897, 29248484071, 29232873669, 29216516521,
  29199410283, 29181552400, 29162944996, 29143590238, 29123490174, 29102646691, 29081061721, 29058737160, 29035675587, 29011878220,
  28987346886, 28962083374, 28936089436, 28909366787, 28881917104, 28853742028, 28824843161, 28795222023, 28764880141, 28733819006,
  28702040070, 28669544748, 28636334417, 28602410368, 28567773902, 28532426281, 28496368729, 28459602432, 28422128487, 28383948002,
  28345062047, 28305471651, 28265177804, 28224181457, 28182483520, 28140084864, 28096986265, 28053188513, 28008692357, 27963498504,
  27917607620, 27871020329, 27823737888, 27775762069, 27727093238, 27677731830, 27627678122, 27576932345, 27525494805, 27473365643,
  27420544954, 27367033519, 27312831333, 27257938344, 27202354452, 27146079509, 27089113317, 27031455628, 26973106276, 26914064910,
  26854331126, 26793904468, 26732784565, 26670970850, 26608462701, 26545259584, 26481360760, 26416765876, 26351474221, 26285484871,
  26218796840, 26151409079, 26083320474, 26014530005, 25945036421, 25874838403, 25803934560, 25732323428, 25660003643, 25586973587,
  25513231566, 25438775803, 25363604703, 25287716460, 25211108777, 25133779688, 25055727038, 24976948403, 24897441576, 24817203905,
  24736233032, 24654526042, 24572080208, 24488892602, 24404960157, 24320279708, 24234847929, 24148661322, 24061716270, 23974009004,
  23885535594, 23796291959, 23706273799, 23615476818, 23523896326, 23431527425, 23338364996, 23244403685, 23149637886, 23054061728,
  22957669052, 22860453397, 22762407971, 22663525716, 22563799075, 22463220075, 22361780288, 22259470785, 22156282085, 22052204100,
  21947226061, 21841336471, 21734522912, 21626771978, 21518069118, 21408398435, 21297742444, 21186081702, 21073394366, 20959655526,
  20844835484, 20729539794, 20613776378, 20497531857, 20380787246, 20263550488, 20145818701, 20027682581, 19908967827, 19789754725,
  19670040264, 19549821390, 19429095009, 19307857982, 19186107128, 19063839220, 18941045084, 18817727306, 18693882519, 18569507305,
  18444598198, 18319151677, 18193157981, 18066619682, 17939533098, 17811894504, 17683700092, 17554939540, 17425615407, 17295723729,
  17165260450, 17034221462, 16902602590, 16770399591, 16637608148, 16504216947, 16370228461, 16235638153, 16100441403, 15964633511,
  15828209696, 15691252864, 15553831393, 15415763944, 15277060130, 15137699672, 14997677070, 14857002111, 14715653707, 14573626064,
  14431008300, 14287699221, 14143692647, 13998982302, 13853561749, 13707424432, 13560563673, 13412989770, 13264678561, 13115622924,
  12965815543, 12815266972, 12663951532, 12511861433, 12359007382, 12205362442, 12050975806, 11895800615, 11739808614, 11582990797,
  11425337886, 11266840385, 11107509404, 10947314031, 10786243986, 10624288727, 10461437375, 10297701241, 10133046310, 9967460727,
  9800932303, 9633482780, 9465083008, 9295667604, 9125277116, 8953885072, 8781454356, 8608010829, 8433494330, 8257940283,
  8081274292, 7903517559, 7724641292, 7544624668, 7363451778, 7181098348, 6997538901, 6812754539, 6626721628, 6439415669,
  6250812936, 6060881120, 5869616183, 5676962795, 5482889128, 5287361622, 5090344544, 4891799699, 4691687308, 4489963815,
  4286583795, 4081497909, 3874664711, 3666012337, 3455478988, 3242997637, 3028494761, 2811889671, 2593093941, 2372009011,
  2148529319, 1922523771, 1693851403, 1462350111, 1227830311, 990069481, 748795961, 503677972, 254295049, 0]

private def eVec130 : List Nat :=
[0, 7847242, 15673023, 23477150, 31259433, 39019680, 46757703, 54473315, 62166328, 69836558,
  77483820, 85107932, 92708712, 100285979, 107839556, 115369263, 122874925, 130356366, 137813411, 145245889,
  152653628, 160036456, 167394206, 174726709, 182033799, 189315310, 196571078, 203800941, 211004738, 218182306,
  225333489, 232458127, 239556064, 246627146, 253671218, 260688127, 267677722, 274639852, 281574369, 288481125,
  295359974, 302210770, 309033369, 315827628, 322593407, 329330564, 336038962, 342718462, 349368928, 355990225,
  362582218, 369144776, 375677766, 382181059, 388654526, 395098038, 401511470, 407894696, 414247593, 420570038,
  426861909, 433123087, 439353454, 445552891, 451721283, 457858515, 463964474, 470039048, 476082125, 482093597,
  488073356, 494021294, 499937307, 505821290, 511673141, 517492759, 523280043, 529034895, 534757217, 540446915,
  546103892, 551728057, 557319317, 562877582, 568402762, 573894771, 579353520, 584778927, 590170906, 595529375,
  600854255, 606145464, 611402924, 616626559, 621816294, 626972053, 632093764, 637181355, 642234757, 647253900,
  652238717, 657189141, 662105108, 666986554, 671833417, 676645636, 681423151, 686165903, 690873837, 695546896,
  700185025, 704788173, 709356286, 713889314, 718387208, 722849921, 727277404, 731669613, 736026504, 740348033,
  744634160, 748884843, 753100043, 757279722, 761423844, 765532372, 769605274, 773642515, 777644063, 781609889,
  785539962, 789434254, 793292739, 797115389, 800902181, 804653090, 808368095, 812047174, 815690306, 819297473,
  822868658, 826403842, 829903011, 833366150, 836793245, 840184285, 843539258, 846858154, 850140964, 853387680,
  856598295, 859772803, 862911199, 866013481, 869079644, 872109687, 875103611, 878061414, 880983098, 883868667,
  886718123, 889531470, 892308715, 895049862, 897754921, 900423898, 903056804, 905653648, 908214441, 910739196,
  913227926, 915680644, 918097365, 920478106, 922822882, 925131711, 927404612, 929641604, 931842706, 934007941,
  936137330, 938230895, 940288661, 942310652, 944296896, 946247421, 948162258, 950041439, 951884997, 953692968,
  955465389, 957202298, 958903734, 960569740, 962200359, 963795633, 965355610, 966880336, 968369860, 969824231,
  971243501, 972627722, 973976948, 975291233, 976570633, 977815207, 979025013, 980200110, 981340559, 982446422,
  983517762, 984554643, 985557131, 986525291, 987459192, 988358900, 989224486, 990056019, 990853571, 991617213,
  992347019, 993043062, 993705417, 994334160, 994929367, 995491114, 996019481, 996514546, 996976388, 997405087,
  997800725, 998163383, 998493144, 998790091, 999054307, 999285878, 999484887, 999651421, 999785565, 999887408,
  999957036, 999994537, 1000000000, 999973514, 999915169, 999825054, 999703261, 999549880, 999365004, 999148723,
  998901132, 998622322, 998312387, 997971421, 997599518, 997196773, 996763280, 996299135, 995804433, 995279271,
  994723744, 994137950, 993521986, 992875948, 992199934, 991494043, 990758371, 989993019, 989198083, 988373663,
  987519858, 986636768, 985724492, 984783129, 983812779, 982813543, 981785521, 980728813, 979643520, 978529742,
  977387581, 976217137, 975018512, 973791807, 972537123, 971254561, 969944224, 968606213, 967240629, 965847575,
  964427151, 962979461, 961504607, 960002689, 958473811, 956918074, 955335580, 953726432, 952090732, 950428581,
  948740083, 947025339, 945284451, 943517521, 941724652, 939905945, 938061503, 936191428, 934295821, 932374784,
  930428420, 928456829, 926460207, 924438745, 922392635, 920322066, 918227226, 916108303, 913965481, 911798943,
  909608874, 907395453, 905158861, 902899275, 900616872, 898311828, 895984317, 893634512, 891262585, 888868705,
  886453041, 884015761, 881557032, 879077017, 876575882, 874053788, 871510897, 868947368, 866363361, 863759033,
  861134540, 858490037, 855825678, 853141617, 850438004, 847714990, 844972724, 842211355, 839431028, 836631891,
  833814088, 830977762, 828123055, 825250110, 822359066, 819450064, 816523240, 813578732, 810616675, 807637206,
  804640458, 801626564, 798595655, 795547863, 792483318, 789402148, 786304481, 783190444, 780060163, 776913764,
  773751369, 770573102, 767379086, 764169440, 760944287, 757703744, 754447930, 751176963, 747890959, 744590034,
  741274303, 737943879, 734598876, 731239405, 727865579, 724477507, 721075299, 717659063, 714228909, 710784942,
  707327269, 703855995, 700371226, 696873064, 693361614, 689836976, 686299253, 682748545, 679184952, 675608573,
  672019507, 668417851, 664803702, 661177156, 657538309, 653887254, 650224087, 646548899, 642861784, 639162834,
  635452139, 631729790, 627995876, 624250486, 620493709, 616725632, 612946343, 609155927, 605354469, 601542056,
  597718771, 593884698, 590039919, 586184518, 582318575, 578442173, 574555390, 570658308, 566751006, 562833562,
  558906053, 554968559, 551021154, 547063917, 543096921, 539120243, 535133956, 531138136, 527132854, 523118184,
  519094198, 515070212, 511046226, 507022240, 502998254, 498974268, 494950282, 490926296, 486902310, 482878324,
  478854338, 474830352, 470806366, 466782380, 462758394, 458734408, 454710422, 450686436, 446662450, 442638464,
  438614478, 434590492, 430566506, 426542520, 422518534, 418494548, 414470562, 410446576, 406422590, 402398604,
  398374618, 394350632, 390326646, 386302660, 382278674, 378254688, 374230702, 370206716, 366182730, 362158744,
  358134758, 354110772, 350086786, 346062800, 342038814, 338014828, 333990842, 329966856, 325942870, 321918884,
  317894898, 313870912, 309846926, 305822940, 301798954, 297774968, 293750982, 289726996, 285703010, 281679024,
  277655038, 273631052, 269607066, 265583080, 261559094, 257535108, 253511122, 249487136, 245463150, 241439164,
  237415178, 233391192, 229367206, 225343220, 221319234, 217295248, 213271262, 209247276, 205223290, 201199304,
  197175318, 193151332, 189127346, 185103360, 181079374, 177055388, 173031402, 169007416, 164983430, 160959444,
  156935458, 152911472, 148887486, 144863500, 140839514, 136815528, 132791542, 128767556, 124743570, 120719584,
  116695598, 112671612, 108647626, 104623640, 100599654, 96575668, 92551682, 88527696, 84503710, 80479724,
  76455738, 72431752, 68407766, 64383780, 60359794, 56335808, 52311822, 48287836, 44263850, 40239864,
  36215878, 32191892, 28167906, 24143920, 20119934, 16095948, 12071961, 8047974, 4023987, 0]

private def u130 : List Nat :=
[0, 205340412, 409961279, 613862608, 817044403, 1019506669, 1221249413, 1422272639, 1622576354, 1822160565,
  2021025277, 2219170498, 2416596234, 2613302492, 2809289280, 3004556605, 3199104475, 3392932897, 3586041880, 3778431431,
  3970101558, 4161052269, 4351283572, 4540795476, 4729587988, 4917661117, 5105014870, 5291649256, 5477564282, 5662759955,
  5847236283, 6030993273, 6214030933, 6396349268, 6577948285, 6758827990, 6938988388, 7118429484, 7297151282, 7475153786,
  7652436999, 7829000924, 8004845562, 8179970915, 8354376982, 8528063762, 8701031253, 8873279452, 9044808354, 9215617954,
  9385708244, 9555079216, 9723730860, 9891663163, 10058876112, 10225369692, 10391143886, 10556198677, 10720534046, 10884149974,
  11047046440, 11209223424, 11370680904, 11531418858, 11691437265, 11850736101, 12009315345, 12167174973, 12324314964, 12480735295,
  12636435944, 12791416890, 12945678112, 13099219590, 13252041302, 13404143229, 13555525354, 13706187658, 13856130124, 14005352737,
  14153855481, 14301638342, 14448701308, 14595044366, 14740667506, 14885570718, 15029753994, 15173217327, 15315960711, 15457984142,
  15599287617, 15739871134, 15879734693, 16018878294, 16157301941, 16295005637, 16431989388, 16568253202, 16703797086, 16838621051,
  16972725109, 17106109273, 17238773558, 17370717979, 17501942555, 17632447304, 17762232247, 17891297406, 18019642804, 18147268465,
  18274174416, 18400360683, 18525827295, 18650574282, 18774601673, 18897909501, 19020497798, 19142366597, 19263515933, 19383945842,
  19503656359, 19622647521, 19740919366, 19858471932, 19975305257, 20091419381, 20206814342, 20321490181, 20435446937, 20548684650,
  20661203361, 20773003108, 20884083932, 20994445872, 21104088967, 21213013255, 21321218774, 21428705561, 21535473653, 21641523084,
  21746853889, 21851466101, 21955359751, 22058534869, 22160991483, 22262729620, 22363749305, 22464050560, 22563633405, 22662497858,
  22760643933, 22858071643, 22954780998, 23050772003, 23146044661, 23240598970, 23334434926, 23427552520, 23519951739, 23611632564,
  23702594973, 23792838939, 23882364428, 23971171402, 24059259815, 24146629617, 24233280750, 24319213149, 24404426742, 24488921448,
  24572697180, 24655753840, 24738091323, 24819709512, 24900608281, 24980787493, 25060246999, 25138986637, 25217006233, 25294305598,
  25370884529, 25446742805, 25521880187, 25596296455, 25669991408, 25742964861, 25815216645, 25886746608, 25957554613, 26027640544,
  26097004296, 26165645778, 26233564914, 26300761642, 26367235913, 26432987692, 26498016957, 26562323698, 26625907916, 26688769626,
  26750908853, 26812325632, 26873020010, 26932992044, 26992241801, 27050769356, 27108574794, 27165658209, 27222019704, 27277659388,
  27332577378, 27386773799, 27440248783, 27493002468, 27545034999, 27596346527, 27646937207, 27696807200, 27745956672, 27794385793,
  27842094738, 27889083684, 27935352813, 27980902314, 28025732390, 28069843243, 28113235079, 28155908103, 28197862521, 28239098539,
  28279616363, 28319416199, 28358498256, 28396862742, 28434509863, 28471439822, 28507652820, 28543149055, 28577928722, 28611992011,
  28645339111, 28677970204, 28709885468, 28741085077, 28771569199, 28801337996, 28830391624, 28858730233, 28886353969, 28913262972,
  28939457372, 28964937292, 28989702845, 29013754135, 29037091258, 29059714298, 29081623330, 29102818417, 29123299610, 29143066949,
  29162120462, 29180460163, 29198086053, 29214998120, 29231196339, 29246680666, 29261451044, 29275507398, 29288849637, 29301477652,
  29313391316, 29324590484, 29335074989, 29344844645, 29353899245, 29362238560, 29369862339, 29376770306, 29382962161, 29388437578,
  29393196205, 29397237662, 29400561542, 29403167406, 29405054787, 29406223184, 29406672063, 29406400855, 29405408954, 29403695716,
  29401260455, 29398102445, 29394220914, 29389615046, 29384283975, 29378226784, 29371442502, 29363930101, 29355688491, 29346716519,
  29337012963, 29326576526, 29315405834, 29303499427, 29290855755, 29277473166, 29263349899, 29248484073, 29232873671, 29216516523,
  29199410285, 29181552402, 29162944998, 29143590240, 29123490176, 29102646693, 29081061723, 29058737162, 29035675589, 29011878222,
  28987346888, 28962083376, 28936089438, 28909366789, 28881917106, 28853742030, 28824843163, 28795222025, 28764880143, 28733819008,
  28702040072, 28669544750, 28636334419, 28602410370, 28567773904, 28532426283, 28496368731, 28459602434, 28422128489, 28383948004,
  28345062049, 28305471653, 28265177806, 28224181459, 28182483522, 28140084866, 28096986267, 28053188515, 28008692359, 27963498506,
  27917607622, 27871020331, 27823737890, 27775762071, 27727093240, 27677731832, 27627678124, 27576932347, 27525494807, 27473365645,
  27420544956, 27367033521, 27312831335, 27257938346, 27202354454, 27146079511, 27089113319, 27031455630, 26973106278, 26914064912,
  26854331128, 26793904470, 26732784567, 26670970852, 26608462703, 26545259586, 26481360762, 26416765878, 26351474223, 26285484873,
  26218796842, 26151409081, 26083320476, 26014530007, 25945036423, 25874838405, 25803934562, 25732323430, 25660003645, 25586973589,
  25513231568, 25438775805, 25363604705, 25287716462, 25211108779, 25133779690, 25055727040, 24976948405, 24897441578, 24817203907,
  24736233034, 24654526044, 24572080210, 24488892604, 24404960159, 24320279710, 24234847931, 24148661324, 24061716272, 23974009006,
  23885535596, 23796291961, 23706273801, 23615476820, 23523896328, 23431527427, 23338364998, 23244403687, 23149637888, 23054061730,
  22957669054, 22860453399, 22762407973, 22663525718, 22563799077, 22463220077, 22361780290, 22259470787, 22156282087, 22052204102,
  21947226063, 21841336473, 21734522914, 21626771980, 21518069120, 21408398437, 21297742446, 21186081704, 21073394368, 20959655528,
  20844835486, 20729539796, 20613776380, 20497531859, 20380787248, 20263550489, 20145818702, 20027682582, 19908967828, 19789754726,
  19670040265, 19549821391, 19429095010, 19307857983, 19186107129, 19063839221, 18941045085, 18817727307, 18693882520, 18569507306,
  18444598199, 18319151678, 18193157982, 18066619683, 17939533099, 17811894505, 17683700093, 17554939541, 17425615408, 17295723730,
  17165260451, 17034221463, 16902602591, 16770399592, 16637608149, 16504216948, 16370228462, 16235638154, 16100441404, 15964633512,
  15828209697, 15691252865, 15553831394, 15415763945, 15277060131, 15137699673, 14997677071, 14857002112, 14715653708, 14573626065,
  14431008301, 14287699222, 14143692648, 13998982303, 13853561750, 13707424433, 13560563674, 13412989771, 13264678562, 13115622925,
  12965815544, 12815266973, 12663951533, 12511861434, 12359007383, 12205362443, 12050975807, 11895800616, 11739808615, 11582990798,
  11425337887, 11266840386, 11107509405, 10947314032, 10786243987, 10624288728, 10461437376, 10297701242, 10133046311, 9967460728,
  9800932304, 9633482781, 9465083009, 9295667605, 9125277117, 8953885073, 8781454357, 8608010830, 8433494331, 8257940284,
  8081274293, 7903517560, 7724641293, 7544624669, 7363451779, 7181098349, 6997538902, 6812754540, 6626721629, 6439415670,
  6250812937, 6060881121, 5869616184, 5676962796, 5482889129, 5287361623, 5090344545, 4891799700, 4691687309, 4489963816,
  4286583796, 4081497910, 3874664712, 3666012338, 3455478989, 3242997638, 3028494762, 2811889672, 2593093942, 2372009012,
  2148529320, 1922523772, 1693851404, 1462350112, 1227830312, 990069482, 748795962, 503677973, 254295050, 0]

private def c170_out : List Nat :=
[0, 174208075, 347808281, 520800576, 693184920, 864961273, 1036129595, 1206689845, 1376641984, 1545985972,
  1714721768, 1882849332, 2050368624, 2217279603, 2383582228, 2549276457, 2714362249, 2878839561, 3042708350, 3205968573,
  3368620185, 3530663141, 3692097395, 3852922900, 4013139608, 4172747470, 4331746435, 4490136453, 4647917470, 4805089431,
  4961652281, 5117605962, 5272950415, 5427685579, 5581811391, 5735327785, 5888234694, 6040532048, 6192219775, 6343297800,
  6493766046, 6643624433, 6792872878, 6941511294, 7089539592, 7236957678, 7383765456, 7529962825, 7675549681, 7820525915,
  7964891414, 8108646060, 8251789730, 8394322296, 8536243625, 8677553578, 8818252009, 8958338766, 9097813691, 9236676617,
  9374927371, 9512565770, 9649591623, 9786004748, 9921804973, 10056992139, 10191566098, 10325526712, 10458873852, 10591607398,
  10723727239, 10855233271, 10986125400, 11116403539, 11246067610, 11375117543, 11503553275, 11631374750, 11758581921, 11885174747,
  12011153195, 12136517238, 12261266856, 12385402036, 12508922770, 12631829058, 12754120906, 12875798325, 12996861334, 13117309958,
  13237144226, 13356364173, 13474969839, 13592961270, 13710338516, 13827101632, 13943250678, 14058785718, 14173706820, 14288014058,
  14401707508, 14514787251, 14627253372, 14739105959, 14850345105, 14960970905, 15070983458, 15180382866, 15289169234, 15397342672,
  15504903291, 15611851204, 15718186526, 15823909375, 15929019872, 16033518139, 16137404300, 16240678482, 16343340812, 16445391419,
  16546830434, 16647657988, 16747874215, 16847479248, 16946473222, 17044856272, 17142628534, 17239790144, 17336341239, 17432281955,
  17527612429, 17622332797, 17716443195, 17809943759, 17902834623, 17995115922, 18086787790, 18177850358, 18268303758, 18358148119,
  18447383570, 18536010238, 18624028247, 18711437724, 18798238798, 18884431596, 18970016242, 19054992857, 19139361560, 19223122465,
  19306275683, 19388821322, 19470759488, 19552090284, 19632813808, 19712930154, 19792439411, 19871341664, 19949636991, 20027325467,
  20104407161, 20180882137, 20256750452, 20332012159, 20406667304, 20480715927, 20554158061, 20626993734, 20699222968, 20770845778,
  20841862172, 20912272151, 20982075707, 21051272824, 21119863479, 21187847639, 21255225263, 21321996301, 21388160694, 21453718372,
  21518669257, 21583013259, 21646750280, 21709880209, 21772402927, 21834318301, 21895626186, 21956326427, 22016418855, 22075903289,
  22134779534, 22193047381, 22250706608, 22307756979, 22364198241, 22420030127, 22475252354, 22529864623, 22583866616, 22637258000,
  22690038422, 22742207510, 22793764874, 22844710103, 22895042765, 22944762408, 22993868555, 23042360708, 23090238342, 23137500908,
  23184147831, 23230178506, 23275592301, 23320388553, 23364566568, 23408125618, 23451064939, 23493383732, 23535081157, 23576156333,
  23616608335, 23656436191, 23695638879, 23734215323, 23772164390, 23809484882, 23846175533, 23882235001, 23917661860, 23952454589,
  23986611558, 24020131006, 24053014402, 24085263196, 24116879181, 24147864301, 24178219932, 24207947432, 24237048114, 24265523300,
  24293374290, 24320602368, 24347208798, 24373194800, 24398561601, 24423310409, 24447442414, 24470958786, 24493860650, 24516149087,
  24537825211, 24558890172, 24579344992, 24599190647, 24618428205, 24637058686, 24655083119, 24672502656, 24689318230, 24705530728,
  24721141045, 24736150115, 24750558796, 24764367924, 24777578318, 24790190777, 24802206080, 24813625016, 24824448355, 24834676817,
  24844311103, 24853351923, 24861799968, 24869655972, 24876920585, 24883594343, 24889677824, 24895171587, 24900076719, 24904393278,
  24908121792, 24911262769, 24913816696, 24915784039, 24917165242, 24917960728, 24918170899, 24917796101, 24916836692, 24915293008,
  24913165364, 24910454052, 24907159342, 24903281445, 24898820585, 24893776964, 24888150760, 24881942129, 24875151164, 24867777972,
  24859822638, 24851285220, 24842165754, 24832464250, 24822180693, 24811315043, 24799867194, 24787837054, 24775224505, 24762029403,
  24748251577, 24733890829, 24718947450, 24703422131, 24687314493, 24670624214, 24653350856, 24635493952, 24617053093, 24598027750,
  24578417362, 24558221897, 24537440726, 24516073188, 24494118590, 24471576203, 24448445266, 24424724982, 24400414619, 24375513308,
  24350020142, 24323934177, 24297254537, 24269980199, 24242110100, 24213643248, 24184578496, 24154914995, 24124651624, 24093787103,
  24062320107, 24030249263, 23997573150, 23964290422, 23930399558, 23895898985, 23860787078, 23825062158, 23788722621, 23751766673,
  23714192460, 23675998069, 23637181724, 23597741488, 23557675052, 23516980358, 23475655204, 23433697184, 23391104057, 23347873241,
  23304002377, 23259488684, 23214329520, 23168522090, 23122063493, 23074950750, 23027180758, 22978750281, 22929655991, 22879894441,
  22829462059, 22778355155, 22726569870, 22674102343, 22620948411, 22567103747, 22512563852, 22457324043, 22401379439, 22344724954,
  22287355274, 22229264850, 22170447873, 22110898325, 22050609800, 21989575563, 21927788526, 21865241208, 21801925695, 21737833599,
  21672955999, 21607283404, 21540805604, 21473511617, 21405389567, 21336426527, 21266608328, 21195919275, 21124341792, 21051855890,
  20978437513, 20904631335, 20830435616, 20755910195, 20681082318, 20605857564, 20530234130, 20454205927, 20377775380, 20300940630,
  20223699797, 20146050980, 20067987872, 19989512924, 19910624175, 19831319644, 19751597329, 19671450684, 19590873080, 19509871559,
  19428453248, 19346597536, 19264297564, 19181569879, 19098407590, 19014813236, 18930808506, 18846357625, 18761453449, 18676098470,
  18590300115, 18504046179, 18417334232, 18330161806, 18242526423, 18154425563, 18065861781, 17976832527, 17887330048, 17797351688,
  17706900035, 17615972401, 17524576705, 17432699566, 17340321996, 17247451935, 17154086498, 17060316379, 16965967274, 16871119466,
  16775769940, 16679915641, 16583553470, 16486680286, 16389292904, 16291388095, 16192956680, 16094001244, 15994518415, 15894504772,
  15793956845, 15692871110, 15591237801, 15489059488, 15386332485, 15283053063, 15179217409, 15074815198, 14969848985, 14864314801,
  14758208586, 14651526228, 14544263548, 14436416297, 14327980155, 14218943803, 14109309709, 13999073330, 13888230042, 13776775140,
  13664703837, 13552099034, 13439029104, 13325312703, 13210959437, 13095949021, 12980275949, 12863950003, 12746950087, 12629270402,
  12511000058, 12392037856, 12272377608, 12152013031, 12030937680, 11909144992, 11786628282, 11663397839, 11539429493, 11414716114,
  11289250376, 11163042826, 11036067775, 10908317423, 10779802469, 10650495965, 10520447093, 10389608984, 10257953371, 10125471237,
  9992153294, 9857990032, 9722992549, 9587129921, 9450391853, 9312767790, 9174246838, 9034840293, 8894514125, 8753256462,
  8611055098, 8467931758, 8323857274, 8178766243, 8032699194, 7885629634, 7737520426, 7588397407, 7438200393, 7286964783,
  7134616155, 6981175683, 6826614546, 6670911891, 6514051775, 6356009891, 6196760726, 6036285344, 5874560070, 5711560362,
  5547262448, 5381633968, 5214670833, 5046317656, 4876542546, 4705311879, 4532589849, 4358338184, 4182517018, 4005082704,
  3825989714, 3645188597, 3462637780, 3278265259, 3092009078, 2903802029, 2713570386, 2521233223, 2326701839, 2129877347,
  1930653797, 1728899616, 1524473242, 1317211806, 1106924698, 893387966, 676327800, 455408840, 230203458, 0]

private def c171_out : List Nat :=
[0, 171905525, 343211843, 513918946, 684026825, 853535471, 1022444873, 1190755022, 1358465908, 1525577519,
  1692089844, 1858002872, 2023316589, 2188030982, 2352146038, 2515661741, 2678578075, 2840895024, 3002612570, 3163730694,
  3324249376, 3484168595, 3643488328, 3802208551, 3960329239, 4117850365, 4274771899, 4431093812, 4586816071, 4741938641,
  4896461487, 5050384570, 5203707849, 5356431282, 5508554822, 5660078422, 5811002031, 5961325596, 6111049060, 6260172363,
  6408695443, 6556618233, 6703940663, 6850662660, 6996784147, 7142305042, 7287225259, 7431544708, 7575263295, 7718380919,
  7860897476, 8002812856, 8144126942, 8284839613, 8424950740, 8564460188, 8703367815, 8841673471, 8979376999, 9116478232,
  9252976995, 9388873121, 9524166454, 9658856847, 9792944167, 9926428288, 10059309093, 10191586474, 10323260330, 10454330569,
  10584797106, 10714659863, 10843918772, 10972573769, 11100624800, 11228071817, 11354914779, 11481153651, 11606788405, 11731819020,
  11856245480, 11980067777, 12103285907, 12225899873, 12347909683, 12469315351, 12590116897, 12710314348, 12829907734, 12948897090,
  13067282457, 13185063880, 13302241409, 13418815098, 13534785005, 13650151192, 13764913726, 13879072677, 13992628118, 14105580127,
  14217928785, 14329674177, 14440816390, 14551355515, 14661291646, 14770624880, 14879355315, 14987483055, 15095008205, 15201930870,
  15308251160, 15413969185, 15519085058, 15623598893, 15727510806, 15830820915, 15933529338, 16035636196, 16137141610, 16238045702,
  16338348595, 16438050413, 16537151280, 16635651321, 16733550660, 16830849423, 16927547736, 17023645723, 17119143508, 17214041217,
  17308338973, 17402036899, 17495135118, 17587633751, 17679532919, 17770832741, 17861533335, 17951634817, 18041137301, 18130040901,
  18218345727, 18306051891, 18393159509, 18479668693, 18565579552, 18650892193, 18735606718, 18819723227, 18903241816, 18986162577,
  19068485602, 19150210977, 19231338785, 19311869104, 19391802007, 19471137562, 19549875832, 19628016876, 19705560746, 19782507489,
  19858857147, 19934609756, 20009765345, 20084323937, 20158285550, 20231650194, 20304417874, 20376588589, 20448162330, 20519139080,
  20589518814, 20659301500, 20728487097, 20797075556, 20865066818, 20932460817, 20999257475, 21065456706, 21131058415, 21196062495,
  21260468830, 21324277293, 21387487747, 21450100042, 21512114018, 21573529501, 21634346306, 21694564234, 21754183073, 21813202599,
  21871622573, 21929442740, 21986662833, 22043282568, 22099301645, 22154719748, 22209536545, 22263751685, 22317364799, 22370375501,
  22422783383, 22474588020, 22525788964, 22576385747, 22626377879, 22675764845, 22724546106, 22772721099, 22820289234, 22867249892,
  22913602428, 22959346164, 23004480393, 23049004374, 23092917332, 23136218453, 23178906887, 23220981740, 23262442077, 23303286914,
  23343515220, 23383125909, 23422117838, 23460489801, 23498240524, 23535368658, 23571872770, 23607751335, 23643002718, 23677625156,
  23711620069, 23744988858, 23777732907, 23809853942, 23841353837, 23872233904, 23902495436, 23932139683, 23961167902, 23989581331,
  24017381192, 24044568686, 24071144972, 24097111216, 24122468565, 24147218148, 24171361077, 24194898418, 24217831192, 24240160456,
  24261887301, 24283012692, 24303537549, 24323462882, 24342789656, 24361518845, 24379651543, 24397188629, 24414130936, 24430479306,
  24446234619, 24461397679, 24475969271, 24489950161, 24503341096, 24516142805, 24528356025, 24539981476, 24551019828, 24561471732,
  24571337849, 24580618821, 24589315333, 24597427988, 24604957273, 24611903719, 24618267839, 24624050671, 24629252228, 24633872994,
  24637913430, 24641373979, 24644255062, 24646557079, 24648280409, 24649425411, 24649992387, 24649981653, 24649393504, 24648228211,
  24646486026, 24644167177, 24641271834, 24637800181, 24633752380, 24629128569, 24623928864, 24618153320, 24611802006, 24604874968,
  24597372227, 24589293781, 24580639602, 24571409639, 24561603816, 24551221989, 24540264032, 24528729792, 24516619090, 24503931720,
  24490667450, 24476826533, 24462409622, 24447416305, 24431846228, 24415698921, 24398973884, 24381670678, 24363788743, 24345327488,
  24326286846, 24306666160, 24286464740, 24265681863, 24244316772, 24222368678, 24199836756, 24176720246, 24153018251, 24128729839,
  24103854039, 24078389948, 24052336518, 24025692662, 23998457361, 23970629444, 23942208036, 23913191993, 23883580011, 23853370741,
  23822562789, 23791154712, 23759145142, 23726532536, 23693315302, 23659491794, 23625060313, 23590019235, 23554366747, 23518100977,
  23481219993, 23443722001, 23405605047, 23366866806, 23327505204, 23287518023, 23246902842, 23205657405, 23163779116, 23121265603,
  23078114072, 23034321869, 22989886187, 22944804113, 22899072659, 22852688711, 22805649025, 22757950265, 22709588975, 22660561578,
  22610864376, 22560493506, 22509445102, 22457714998, 22405298865, 22352192202, 22298390327, 22243888359, 22188681215, 22132763584,
  22076129922, 22018774427, 21960691088, 21901873508, 21842314965, 21782008384, 21720946300, 21659120818, 21596523570, 21533145660,
  21468977624, 21404009283, 21338229690, 21271627010, 21204188363, 21135899633, 21066745187, 20996707522, 20925766736, 20853898882,
  20781644958, 20709003233, 20635971967, 20562610999, 20488947575, 20414887274, 20340428293, 20265564543, 20190298449, 20114628152,
  20038551772, 19962067408, 19885168753, 19807858258, 19730133962, 19651993884, 19573436022, 19494453830, 19415040679, 19335203611,
  19254949753, 19174258494, 19093122975, 19011559743, 18929561907, 18847132006, 18764291729, 18681005301, 18597265578, 18513075052,
  18428441150, 18343351667, 18257804173, 18171796200, 18085325270, 17998388863, 17910989534, 17823124733, 17734786707, 17645972800,
  17556685600, 17466922419, 17376691176, 17285978490, 17194765373, 17103059765, 17010858781, 16918253115, 16825068463, 16731385108,
  16637200035, 16542510189, 16447312471, 16351603740, 16255380811, 16158640455, 16061373493, 15963582510, 15865264134, 15766414944,
  15667031470, 15567110188, 15466641332, 15365627472, 15264064922, 15161949953, 15059278752, 14956040994, 14852239234, 14747869503,
  14642927741, 14537409836, 14431311609, 14324628811, 14217357122, 14109485223, 14001015582, 13891943656, 13782264821, 13671974372,
  13561067522, 13449627172, 13337721695, 13225169747, 13111980934, 12998134971, 12883626352, 12768464859, 12652629396, 12536114164,
  12419008273, 12301210524, 12182714729, 12063514605, 11943603707, 11822975472, 11701623215, 11579557225, 11456753332, 11333204406,
  11208903121, 11083860024, 10958049426, 10831463527, 10704113026, 10575970975, 10447086556, 10317412900, 10186921740, 10055604059,
  9923450569, 9790451760, 9656618730, 9521920555, 9386346940, 9249887330, 9112530831, 8974288739, 8835127024, 8695033814,
  8553996903, 8412038016, 8269127984, 8125201406, 7980298810, 7834393703, 7687448948, 7539490382, 7390457821, 7240386664,
  7089202489, 6936926470, 6783529786, 6628991584, 6473295921, 6316418490, 6158333778, 5999022849, 5838462028, 5676626773,
  5513493312, 5349029285, 5183230603, 5016041879, 4847431222, 4677365008, 4505807431, 4332720219, 4158063506, 3981793645,
  3803865108, 3624228444, 3442842080, 3259634012, 3074542284, 2887499688, 2698432498, 2507259788, 2313892857, 2118232818,
  1920173721, 1719583993, 1516322072, 1310225089, 1101102434, 888730155, 672834442, 453079935, 229039006, 0]

private def c172_m0 : List Nat :=
[0, 169575610, 338560232, 506953886, 674756593, 841968372, 1008589241, 1174619218, 1340058319, 1504906560,
  1669163956, 1832830521, 1995906267, 2158391205, 2320285345, 2481588696, 2642301265, 2802423057, 2961954077, 3120894327,
  3279243808, 3437002518, 3594170455, 3750747613, 3906733986, 4062129564, 4216934335, 4371148286, 4524771400, 4677803658,
  4830245039, 4982095518, 5133355068, 5284023658, 5434101255, 5583587822, 5732483319, 5880787702, 6028500923, 6175622931,
  6322153670, 6468093080, 6613441097, 6758197652, 6902362672, 7045936078, 7188917785, 7331307704, 7473105739, 7614311789,
  7754925746, 7894947494, 8034376912, 8173213870, 8311458230, 8449109846, 8586168561, 8722634228, 8858506709, 8993785874,
  9128471602, 9262563781, 9396062312, 9528967102, 9661278066, 9792995128, 9924118217, 10054647271, 10184582234, 10313923058,
  10442669701, 10570822127, 10698380308, 10825344222, 10951713852, 11077489188, 11202670225, 11327256964, 11451249413, 11574647584,
  11697451494, 11819661166, 11941276628, 12062297913, 12182725060, 12302558112, 12421797117, 12540442127, 12658493199, 12775950392,
  12892813772, 13009083406, 13124759366, 13239841728, 13354330570, 13468225974, 13581528026, 13694236814, 13806352429, 13917874966,
  14028804522, 14139141197, 14248885093, 14358036314, 14466594967, 14574561163, 14681935012, 14788716627, 14894906122, 15000503613,
  15105509217, 15209923053, 15313745241, 15416975902, 15519615158, 15621663131, 15723119945, 15823985724, 15924260593, 16023944676,
  16123038099, 16221540986, 16319453463, 16416775654, 16513507683, 16609649675, 16705201753, 16800164039, 16894536656, 16988319724,
  17081513362, 17174117690, 17266132824, 17357558880, 17448395972, 17538644212, 17628303710, 17717374574, 17805856910, 17893750824,
  17981056426, 18067773822, 18153903116, 18239444407, 18324397791, 18408763362, 18492541208, 18575731413, 18658334062, 18740349233,
  18821777001, 18902617435, 18982870600, 19062536556, 19141615357, 19220107052, 19298011685, 19375329294, 19452059910, 19528203559,
  19603760262, 19678730031, 19753112873, 19826908789, 19900117773, 19972739813, 20044774889, 20116222974, 20187084032, 20257358019,
  20327044883, 20396144564, 20464656992, 20532582088, 20599919764, 20666669922, 20732832454, 20798407243, 20863394159, 20927793065,
  20991603811, 21054826235, 21117460164, 21179505413, 21240961784, 21301829066, 21362107035, 21421795455, 21480894073, 21539402624,
  21597320827, 21654648387, 21711384991, 21767530311, 21823084002, 21878045702, 21932415029, 21986191585, 22039374951, 22091964688,
  22143960338, 22195361421, 22246167435, 22296377853, 22345992126, 22395009678, 22443429908, 22491252188, 22538475860, 22585100237,
  22631124601, 22676548200, 22721370249, 22765589926, 22809206370, 22852218680, 22894625911, 22936427072, 22977621122, 23018206969,
  23058183463, 23097549391, 23136303474, 23174444358, 23211970606, 23248880689, 23285172971, 23320845687, 23355900204, 23390337872,
  23424160023, 23457367970, 23489963367, 23521948018, 23553323165, 23584090035, 23614249811, 23643803683, 23672752823, 23701098387,
  23728841512, 23755983291, 23782524827, 23808467203, 23833811486, 23858558724, 23882709921, 23906266037, 23929228067, 23951597042,
  23973373866, 23994559400, 24015154595, 24035160356, 24054577598, 24073407356, 24091650453, 24109307663, 24126379773, 24142867606,
  24158771910, 24174093415, 24188832832, 24202990854, 24216568155, 24229565420, 24241983315, 24253822457, 24265083444, 24275766885,
  24285873371, 24295403536, 24304357931, 24312736993, 24320541205, 24327771029, 24334427451, 24340510439, 24346020427, 24350957830,
  24355323042, 24359116436, 24362338367, 24364989167, 24367069149, 24368578569, 24369517699, 24369886787, 24369686062, 24368915730,
  24367575976, 24365666928, 24363188726, 24360141489, 24356525314, 24352340275, 24347586385, 24342263673, 24336372143, 24329911777,
  24322882532, 24315284342, 24307117116, 24298380738, 24289075028, 24279199821, 24268754926, 24257740126, 24246155179, 24233999817,
  24221274253, 24207979099, 24194113908, 24179678291, 24164671744, 24149093734, 24132943787, 24116221311, 24098925681, 24081056796,
  24062613967, 24043596471, 24024003555, 24003834433, 23983088283, 23961764251, 23939861547, 23917379245, 23894316384, 23870671965,
  23846445056, 23821634581, 23796239425, 23770258543, 23743690738, 23716535106, 23688790476, 23660455520, 23631528864, 23602009089,
  23571894729, 23541184391, 23509876509, 23477969468, 23445461601, 23412351186, 23378636577, 23344315941, 23309387385, 23273848957,
  23237698843, 23200935069, 23163555292, 23125557420, 23086939217, 23047698246, 23007832233, 22967338568, 22926214862, 22884458306,
  22842066232, 22799035820, 22755364144, 22711048203, 22666084872, 22620470896, 22574202928, 22527277504, 22479691036, 22431439821,
  22382519987, 22332927662, 22282658674, 22231708690, 22180073207, 22127747540, 22074726808, 22021005927, 21966579589, 21911442252,
  21855588119, 21799011185, 21741705061, 21683663034, 21624878041, 21565342630, 21505048923, 21443988572, 21382152702, 21319531874,
  21256115938, 21191893981, 21126854206, 21060983777, 20994268631, 20926693193, 20858240030, 20788889324, 20718617235, 20647960781,
  20576918258, 20505487934, 20433668069, 20361518502, 20289066478, 20216217577, 20142969996, 20069317646, 19995262953, 19920804057,
  19845939077, 19770666114, 19694978859, 19618879764, 19542366869, 19465438191, 19388091729, 19310320938, 19232119187, 19153493520,
  19074451063, 18994971204, 18915047085, 18834695254, 18753908818, 18672690317, 18591061441, 18508986414, 18426458092, 18343478967,
  18260056466, 18176178384, 18091842291, 18007045718, 17921786189, 17836061183, 17749873254, 17663219854, 17576093229, 17488490723,
  17400414924, 17311863143, 17222843301, 17133342015, 17043340299, 16952846091, 16861856508, 16770462242, 16678488990, 16586017036,
  16493043364, 16399564918, 16305578601, 16211081271, 16116069743, 16020540788, 15924485227, 15827905644, 15730798668, 15633160879,
  15534988805, 15436278923, 15337021468, 15237219008, 15136867858, 15035964289, 14934504489, 14832478131, 14729887771, 14626729441,
  14522999080, 14418692576, 14313805749, 14208334352, 14102274064, 13995613565, 13888355324, 13780494798, 13672027364, 13562948316,
  13453252867, 13343023918, 13232329842, 13120989294, 13009011882, 12896377320, 12783080102, 12669130009, 12554505947, 12439202116,
  12323307626, 12206721278, 12089436884, 11971448161, 11852748664, 11733331830, 11613190973, 11492336384, 11370743891, 11248406365,
  11125316481, 11001484785, 10876885588, 10751511090, 10625371989, 10498441338, 10370768320, 10242306064, 10113026305, 9982920025,
  9851977935, 9720190527, 9587568898, 9454082123, 9319719908, 9184471699, 9048326600, 8911295908, 8773345593, 8634463783,
  8494638273, 8353890787, 8212192156, 8069476979, 7925785784, 7781092078, 7635358724, 7488611559, 7340790398, 7191930641,
  7041957866, 6890893247, 6738707964, 6585381162, 6430896900, 6275230870, 6118357559, 5960258031, 5800908611, 5640284756,
  5478362696, 5315110070, 5150522789, 4984545465, 4817146208, 4648291394, 4477945217, 4306069405, 4132624093, 3957565633,
  3780848497, 3602423233, 3422248269, 3240251602, 3056371274, 2870540079, 2682684289, 2492722980, 2300567449, 2106118811,
  1909271114, 1709892787, 1507842267, 1302956684, 1095045430, 883884551, 669200239, 450657133, 227827605, 0]

private def c172_out : List Nat :=
[0, 169571672, 338552371, 506942117, 674740930, 841948829, 1008565833, 1174591960, 1340027226, 1504871648,
  1669125240, 1832788015, 1995859986, 2158341165, 2320231561, 2481531184, 2642240040, 2802358135, 2961885473, 3120822057,
  3279167887, 3436922962, 3594087280, 3750660835, 3906643620, 4062035627, 4216836843, 4371047255, 4524666846, 4677695598,
  4830133489, 4981980494, 5133236587, 5283901737, 5433975910, 5583459070, 5732351176, 5880652185, 6028362049, 6175480716,
  6322008132, 6467944236, 6613288964, 6758042247, 6902204012, 7045774179, 7188752665, 7331139380, 7472934229, 7614137110,
  7754747915, 7894766529, 8034192830, 8173026689, 8311267967, 8448916518, 8585972187, 8722434826, 8858304296, 8993580468,
  9128263220, 9262352442, 9395848033, 9528749901, 9661057961, 9792772137, 9923892358, 10054418562, 10184350693, 10313688703,
  10442432550, 10570582199, 10698137621, 10825098793, 10951465700, 11077238331, 11202416681, 11327000752, 11450990551, 11574386090,
  11697187387, 11819394465, 11941007351, 12062026078, 12182450686, 12302281217, 12421517720, 12540160246, 12658208852, 12775663598,
  12892524549, 13008791773, 13124465342, 13239545330, 13354031817, 13467924885, 13581224619, 13693931108, 13806044443, 13917564718,
  14028492031, 14138826481, 14248568171, 14357717205, 14466273689, 14574237734, 14681609451, 14788388953, 14894576354, 15000171769,
  15105175316, 15209587113, 15313407281, 15416635940, 15519273213, 15621319222, 15722774090, 15823637942, 15923910902, 16023593095,
  16122684646, 16221185680, 16319096322, 16416416696, 16513146928, 16609287141, 16704837458, 16799798002, 16894168895, 16987950257,
  17081142208, 17173744867, 17265758351, 17357182775, 17448018253, 17538264898, 17627922819, 17716992124, 17805472919, 17893365311,
  17980669409, 18067385320, 18153513146, 18239052988, 18324004941, 18408369099, 18492145550, 18575334379, 18657935669, 18739949500,
  18821375945, 18902215075, 18982466954, 19062131642, 19141209193, 19219699656, 19297603075, 19374919487, 19451648924, 19527791412,
  19603346971, 19678315615, 19752697350, 19826492176, 19899700088, 19972321073, 20044355112, 20115802178, 20186662234, 20256935237,
  20326621135, 20395719867, 20464231364, 20532155546, 20599492325, 20666241604, 20732403275, 20797977220, 20862963310, 20927361406,
  20991171359, 21054393008, 21117026179, 21179070687, 21240526334, 21301392910, 21361670190, 21421357938, 21480455901, 21538963814,
  21596881396, 21654208351, 21710944367, 21767089116, 21822642253, 21877603415, 21931972222, 21985748274, 22038931153, 22091520420,
  22143515617, 22194916263, 22245721856, 22295931870, 22345545755, 22394562936, 22442982812, 22490804753, 22538028103, 22584652174,
  22630676248, 22676099574, 22720921366, 22765140802, 22808757022, 22851769123, 22894176161, 22935977145, 22977171035, 23017756737,
  23057733102, 23097098917, 23135852903, 23173993706, 23211519889, 23248429922, 23284722170, 23320394867, 23355449381, 23389887062,
  23423709240, 23456917230, 23489512686, 23521497410, 23552872646, 23583639619, 23613799513, 23643353517, 23672302805, 23700648531,
  23728391832, 23755533803, 23782075544, 23808018140, 23833362657, 23858110143, 23882261602, 23905817994, 23928780313, 23951149591,
  23972926732, 23994112597, 24014708136, 24034714254, 24054131866, 24072962008, 24091205502, 24108863123, 24125935656, 24142423925,
  24158328678, 24173650645, 24188390537, 24202549047, 24216126848, 24229124626, 24241543046, 24253382725, 24264644262, 24275328265,
  24285435326, 24294966077, 24303921070, 24312300743, 24320105577, 24327336035, 24333993103, 24340076748, 24345587405, 24350525488,
  24354891392, 24358685490, 24361908136, 24364559662, 24366640381, 24368150550, 24369090439, 24369460298, 24369260355, 24368490816,
  24367151866, 24365243632, 24362766255, 24359719854, 24356104525, 24351920343, 24347167320, 24341845485, 24335954843, 24329495375,
  24322467038, 24314869766, 24306703468, 24297968029, 24288663267, 24278789018, 24268345091, 24257331269, 24245747310, 24233592945,
  24220868389, 24207574252, 24193710087, 24179275506, 24164270004, 24148693048, 24132544165, 24115822762, 24098528215, 24080660422,
  24062218693, 24043202307, 24023610510, 24003442515, 23982697501, 23961374614, 23939473064, 23916991925, 23893930235, 23870286996,
  23846061275, 23821251997, 23795858047, 23769878379, 23743311796, 23716157395, 23688414004, 23660080295, 23631154894, 23601636383,
  23571523295, 23540814236, 23509507642, 23477601897, 23445095333, 23411986229, 23378272939, 23343953630, 23309026409, 23273489324,
  23237340560, 23200578143, 23163199731, 23125203231, 23086586408, 23047346824, 23007482206, 22966989943, 22925867646, 22884112507,
  22841721857, 22798692876, 22755022638, 22710708142, 22665746263, 22620133746, 22573867244, 22526943293, 22479358305, 22431108577,
  22382190237, 22332599412, 22282331931, 22231383461, 22179749499, 22127425359, 22074406161, 22020686820, 21966262029, 21911126245,
  21855273672, 21798698304, 21741393752, 21683353304, 21624569896, 21565036076, 21504743967, 21443685219, 21381850958, 21319231745,
  21255817430, 21191597101, 21126558960, 21060690171, 20993976670, 20926402883, 20857951377, 20788602334, 20718331913, 20647677128,
  20576636273, 20505207617, 20433389420, 20361241521, 20288791166, 20215943934, 20142698022, 20069047341, 19994994316, 19920537088,
  19845673777, 19770402482, 19694716896, 19618619470, 19542108243, 19465181234, 19387836441, 19310067318, 19231867236, 19153243237,
  19074202448, 18994724258, 18914801808, 18834451645, 18753666878, 18672450046, 18590822839, 18508749480, 18426222826, 18343245369,
  18259824536, 18175948122, 18091613697, 18006818793, 17921560932, 17835837594, 17749651334, 17662999602, 17575874645, 17488273807,
  17400199676, 17311649564, 17222631390, 17133131773, 17043131725, 16952639186, 16861651271, 16770258674, 16678287091, 16585816805,
  16492844801, 16399368024, 16305383375, 16210887713, 16115877853, 16020350566, 15924296674, 15827718760, 15730613453, 15632977332,
  15534806927, 15436098714, 15336842928, 15237042137, 15136692656, 15035790756, 14934332624, 14832307935, 14729719244, 14626562582,
  14522833890, 14418529055, 14313643897, 14208174168, 14102115548, 13995456718, 13888200146, 13780341289, 13671875523, 13562798143,
  13453104362, 13342877082, 13232184674, 13120845795, 13008870051, 12896237157, 12782941608, 12668993184, 12554370791, 12439068629,
  12323175808, 12206591128, 12089308402, 11971321347, 11852623518, 11733208352, 11613069164, 11492216243, 11370625419, 11248289562,
  11125201347, 11001371319, 10876773790, 10751400960, 10625263528, 10498334546, 10370663196, 10242202609, 10112924518, 9982819907,
  9851879486, 9720093746, 9587473785, 9453988679, 9319628133, 9184381592, 9048238162, 8911209139, 8773260493, 8634380352,
  8494556510, 8353810692, 8212113730, 8069400221, 7925710695, 7781018657, 7635286971, 7488541474, 7340721982, 7191863894,
  7041892788, 6890829838, 6738646223, 6585321090, 6430838497, 6275174136, 6118302493, 5960204634, 5800856883, 5640234697,
  5478314305, 5315063348, 5150477735, 4984502080, 4817104492, 4648251347, 4477906839, 4306032696, 4132589053, 3957532262,
  3780816794, 3602393199, 3422219904, 3240224905, 3056346246, 2870516719, 2682662598, 2492702957, 2300549095, 2106102126,
  1909256098, 1709879439, 1507830588, 1302946674, 1095037088, 883877878, 669195234, 450653796, 227825936, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 569 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 439 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 99337224 100107280 1000000 tailC_130_1024 439 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 293343227749 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    293343227749 * 770056 ^ 100 ≤ 2 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 569, (runPrimalTours 569 130 1024 100 (gsInitList180 569)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 569) (b := 130) (epsP := 1024) (s_sub_b := 439) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 99337224) (bp := 100107280) (p := 770056) (q := 1000000)
    (D := 1000000000) (A := 293343227749) (B := 2) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 569 170 44000 6 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 399) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 569 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 398) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 569 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 397) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 569 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 397) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 569 172 44000 22 c171_out = c172_out := by
  have ha0 : runPrimalTours 569 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 569 172 44000 22 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 569 172 44000 t c171_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 569 172 44000 14 8 c171_out).trans
        ((congrArg (runPrimalTours 569 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 569 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 569 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 169571598 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 569 W14_D_FIN W14_EPS_172 (runCone 569 w14OuterCone c172_out) = 169571598 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 169571598 D24 (1565895 * 1565895) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 569 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 569 569 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 569 569 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 569, (gsSchedUQ24_180 569 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 569 w14OuterStages = (runPrimalTours 569 172 W14_EPS_172 22 (runPrimalTours 569 171 W14_EPS_172 2 (runPrimalTours 569 170 W14_EPS_172 6 (runPrimalTours 569 130 W14_EPS_PRE 100 (gsInitList180 569))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 569 w14OuterStages = (runPrimalTours 569 172 44000 22 (runPrimalTours 569 171 44000 2 (runPrimalTours 569 170 44000 6 (runPrimalTours 569 130 1024 100 (gsInitList180 569))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 569, (runPrimalTours 569 170 44000 6 (runPrimalTours 569 130 1024 100 (gsInitList180 569))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  have h2 : ∀ r ≤ 569, (runPrimalTours 569 171 44000 2 (runPrimalTours 569 170 44000 6 (runPrimalTours 569 130 1024 100 (gsInitList180 569)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 569 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 569) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 569) (le_refl 569)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 569) (le_refl 569)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 169571598 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 569 W14_D_FIN W14_EPS_172
            (runCone 569 w14OuterCone (gsSchedUQ24_180 569 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 569 W14_D_FIN W14_EPS_172 (runCone 569 w14OuterCone c172_out) := hmono_n
      _ = 169571598 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((169571598 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1565895 * 1565895 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
