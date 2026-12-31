import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 560` Hermite Multiplier (`gamma = 1447845 / 10000 = 144.784500`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x3 -> 170x3 -> 171x3 -> 172x22` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `166940778` (`gamma_exact = 144.781091 <= 144.784500`).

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
def W14_GAMMA_NUM : Nat := 1447845
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 3 W14_EPS_172
  , .primal 171 3 W14_EPS_172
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
[0, 1411971392, 2818891008, 4220758848, 5617574912, 7009339200, 8396051712, 9777712448, 11154321408, 12525878592,
  13892384000, 15253837632, 16610239488, 17961589568, 19307887872, 20649134400, 21985329152, 23316472128, 24642563328, 25963602752,
  27279590400, 28590526272, 29896410368, 31197242688, 32493023232, 33783752000, 35069428992, 36350054208, 37625627648, 38896149312,
  40161619200, 41422037312, 42677403648, 43927718208, 45172980992, 46413192000, 47648351232, 48878458688, 50103514368, 51323518272,
  52538470400, 53748370752, 54953219328, 56153016128, 57347761152, 58537454400, 59722095872, 60901685568, 62076223488, 63245709632,
  64410144000, 65569526592, 66723857408, 67873136448, 69017363712, 70156539200, 71290662912, 72419734848, 73543755008, 74662723392,
  75776640000, 76885504832, 77989317888, 79088079168, 80181788672, 81270446400, 82354052352, 83432606528, 84506108928, 85574559552,
  86637958400, 87696305472, 88749600768, 89797844288, 90841036032, 91879176000, 92912264192, 93940300608, 94963285248, 95981218112,
  96994099200, 98001928512, 99004706048, 100002431808, 100995105792, 101982728000, 102965298432, 103942817088, 104915283968, 105882699072,
  106845062400, 107802373952, 108754633728, 109701841728, 110643997952, 111581102400, 112513155072, 113440155968, 114362105088, 115279002432,
  116190848000, 117097641792, 117999383808, 118896074048, 119787712512, 120674299200, 121555834112, 122432317248, 123303748608, 124170128192,
  125031456000, 125887732032, 126738956288, 127585128768, 128426249472, 129262318400, 130093335552, 130919300928, 131740214528, 132556076352,
  133366886400, 134172644672, 134973351168, 135769005888, 136559608832, 137345160000, 138125659392, 138901107008, 139671502848, 140436846912,
  141197139200, 141952379712, 142702568448, 143447705408, 144187790592, 144922824000, 145652805632, 146377735488, 147097613568, 147812439872,
  148522214400, 149226937152, 149926608128, 150621227328, 151310794752, 151995310400, 152674774272, 153349186368, 154018546688, 154682855232,
  155342112000, 155996316992, 156645470208, 157289571648, 157928621312, 158562619200, 159191565312, 159815459648, 160434302208, 161048092992,
  161656832000, 162260519232, 162859154688, 163452738368, 164041270272, 164624750400, 165203178752, 165776555328, 166344880128, 166908153152,
  167466374400, 168019543872, 168567661568, 169110727488, 169648741632, 170181704000, 170709614592, 171232473408, 171750280448, 172263035712,
  172770739200, 173273390912, 173770990848, 174263539008, 174751035392, 175233480000, 175710872832, 176183213888, 176650503168, 177112740672,
  177569926400, 178022060352, 178469142528, 178911172928, 179348151552, 179780078400, 180206953472, 180628776768, 181045548288, 181457268032,
  181863936000, 182265552192, 182662116608, 183053629248, 183440090112, 183821499200, 184197856512, 184569162048, 184935415808, 185296617792,
  185652768000, 186003866432, 186349913088, 186690907968, 187026851072, 187357742400, 187683581952, 188004369728, 188320105728, 188630789952,
  188936422400, 189237003072, 189532531968, 189823009088, 190108434432, 190388808000, 190664129792, 190934399808, 191199618048, 191459784512,
  191714899200, 191964962112, 192209973248, 192449932608, 192684840192, 192914696000, 193139500032, 193359252288, 193573952768, 193783601472,
  193988198400, 194187743552, 194382236928, 194571678528, 194756068352, 194935406400, 195109692672, 195278927168, 195443109888, 195602240832,
  195756320000, 195905347392, 196049323008, 196188246848, 196322118912, 196450939200, 196574707712, 196693424448, 196807089408, 196915702592,
  197019264000, 197117773632, 197211231488, 197299637568, 197382991872, 197461294400, 197534545152, 197602744128, 197665891328, 197723986752,
  197777030400, 197825022272, 197867962368, 197905850688, 197938687232, 197966472000, 197989204992, 198006886208, 198019515648, 198027093312,
  198029619200, 198027093312, 198019515648, 198006886208, 197989204992, 197966472000, 197938687232, 197905850688, 197867962368, 197825022272,
  197777030400, 197723986752, 197665891328, 197602744128, 197534545152, 197461294400, 197382991872, 197299637568, 197211231488, 197117773632,
  197019264000, 196915702592, 196807089408, 196693424448, 196574707712, 196450939200, 196322118912, 196188246848, 196049323008, 195905347392,
  195756320000, 195602240832, 195443109888, 195278927168, 195109692672, 194935406400, 194756068352, 194571678528, 194382236928, 194187743552,
  193988198400, 193783601472, 193573952768, 193359252288, 193139500032, 192914696000, 192684840192, 192449932608, 192209973248, 191964962112,
  191714899200, 191459784512, 191199618048, 190934399808, 190664129792, 190388808000, 190108434432, 189823009088, 189532531968, 189237003072,
  188936422400, 188630789952, 188320105728, 188004369728, 187683581952, 187357742400, 187026851072, 186690907968, 186349913088, 186003866432,
  185652768000, 185296617792, 184935415808, 184569162048, 184197856512, 183821499200, 183440090112, 183053629248, 182662116608, 182265552192,
  181863936000, 181457268032, 181045548288, 180628776768, 180206953472, 179780078400, 179348151552, 178911172928, 178469142528, 178022060352,
  177569926400, 177112740672, 176650503168, 176183213888, 175710872832, 175233480000, 174751035392, 174263539008, 173770990848, 173273390912,
  172770739200, 172263035712, 171750280448, 171232473408, 170709614592, 170181704000, 169648741632, 169110727488, 168567661568, 168019543872,
  167466374400, 166908153152, 166344880128, 165776555328, 165203178752, 164624750400, 164041270272, 163452738368, 162859154688, 162260519232,
  161656832000, 161048092992, 160434302208, 159815459648, 159191565312, 158562619200, 157928621312, 157289571648, 156645470208, 155996316992,
  155342112000, 154682855232, 154018546688, 153349186368, 152674774272, 151995310400, 151310794752, 150621227328, 149926608128, 149226937152,
  148522214400, 147812439872, 147097613568, 146377735488, 145652805632, 144922824000, 144187790592, 143447705408, 142702568448, 141952379712,
  141197139200, 140436846912, 139671502848, 138901107008, 138125659392, 137345160000, 136559608832, 135769005888, 134973351168, 134172644672,
  133366886400, 132556076352, 131740214528, 130919300928, 130093335552, 129262318400, 128426249472, 127585128768, 126738956288, 125887732032,
  125031456000, 124170128192, 123303748608, 122432317248, 121555834112, 120674299200, 119787712512, 118896074048, 117999383808, 117097641792,
  116190848000, 115279002432, 114362105088, 113440155968, 112513155072, 111581102400, 110643997952, 109701841728, 108754633728, 107802373952,
  106845062400, 105882699072, 104915283968, 103942817088, 102965298432, 101982728000, 100995105792, 100002431808, 99004706048, 98001928512,
  96994099200, 95981218112, 94963285248, 93940300608, 92912264192, 91879176000, 90841036032, 89797844288, 88749600768, 87696305472,
  86637958400, 85574559552, 84506108928, 83432606528, 82354052352, 81270446400, 80181788672, 79088079168, 77989317888, 76885504832,
  75776640000, 74662723392, 73543755008, 72419734848, 71290662912, 70156539200, 69017363712, 67873136448, 66723857408, 65569526592,
  64410144000, 63245709632, 62076223488, 60901685568, 59722095872, 58537454400, 57347761152, 56153016128, 54953219328, 53748370752,
  52538470400, 51323518272, 50103514368, 48878458688, 47648351232, 46413192000, 45172980992, 43927718208, 42677403648, 41422037312,
  40161619200, 38896149312, 37625627648, 36350054208, 35069428992, 33783752000, 32493023232, 31197242688, 29896410368, 28590526272,
  27279590400, 25963602752, 24642563328, 23316472128, 21985329152, 20649134400, 19307887872, 17961589568, 16610239488, 15253837632,
  13892384000, 12525878592, 11154321408, 9777712448, 8396051712, 7009339200, 5617574912, 4220758848, 2818891008, 1411971392,
  0]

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
[0, 202118570, 403517649, 604197243, 804157359, 1003398005, 1201919188, 1399720916, 1596803196, 1793166037,
  1988809446, 2183733431, 2377938000, 2571423162, 2764188924, 2956235294, 3147562281, 3338169892, 3528058136, 3717227020,
  3905676551, 4093406737, 4280417586, 4466709104, 4652281297, 4837134172, 5021267735, 5204681991, 5387376945, 5569352601,
  5750608963, 5931146034, 6110963817, 6290062313, 6468441524, 6646101449, 6823042087, 6999263436, 7174765493, 7349548253,
  7523611711, 7696955859, 7869580689, 8041486191, 8212672352, 8383139159, 8552886597, 8721914649, 8890223298, 9057812525,
  9224682311, 9390832636, 9556263478, 9720974816, 9884966629, 10048238894, 10210791588, 10372624690, 10533738176, 10694132025,
  10853806214, 11012760721, 11170995525, 11328510605, 11485305940, 11641381510, 11796737296, 11951373279, 12105289441, 12258485765,
  12410962236, 12562718838, 12713755557, 12864072381, 13013669297, 13162546295, 13310703365, 13458140499, 13604857690, 13750854932,
  13896132221, 14040689554, 14184526929, 14327644346, 14470041806, 14611719311, 14752676865, 14892914475, 15032432147, 15171229890,
  15309307714, 15446665630, 15583303652, 15719221795, 15854420074, 15988898508, 16122657115, 16255695916, 16388014933, 16519614189,
  16650493709, 16780653518, 16910093644, 17038814114, 17166814959, 17294096208, 17420657894, 17546500049, 17671622706, 17796025900,
  17919709667, 18042674042, 18164919062, 18286444765, 18407251189, 18527338372, 18646706354, 18765355174, 18883284871, 19000495485,
  19116987057, 19232759626, 19347813232, 19462147914, 19575763712, 19688660665, 19800838811, 19912298188, 20023038833, 20133060783,
  20242364072, 20350948735, 20458814805, 20565962313, 20672391289, 20778101761, 20883093756, 20987367299, 21090922412, 21193759115,
  21295877426, 21397277359, 21497958927, 21597922140, 21697167003, 21795693519, 21893501686, 21990591500, 22086962952, 22182616029,
  22277550712, 22371766980, 22465264804, 22558044151, 22650104983, 22741447254, 22832070914, 22921975905, 23011162162, 23099629613,
  23187378177, 23274407767, 23360718286, 23446309627, 23531181674, 23615334301, 23698767371, 23781480735, 23863474231, 23944747685,
  24025300909, 24105133698, 24184245832, 24262637072, 24340307198, 24417256009, 24493483320, 24568988962, 24643772783, 24717834646,
  24791174435, 24863792045, 24935687385, 25006860379, 25077310965, 25147039094, 25216044731, 25284327854, 25351888453, 25418726530,
  25484842098, 25550235183, 25614905820, 25678854057, 25742079950, 25804583565, 25866364978, 25927424275, 25987761549, 26047376902,
  26106270444, 26164442292, 26221892571, 26278621413, 26334628957, 26389915346, 26444480732, 26498325270, 26551449121, 26603852451,
  26655535430, 26706498233, 26756741037, 26806264024, 26855067383, 26903151317, 26950516028, 26997161722, 27043088604, 27088296880,
  27132786756, 27176558439, 27219612133, 27261948048, 27303566392, 27344467371, 27384651188, 27424118044, 27462868137, 27500901662,
  27538218810, 27574819768, 27610704719, 27645873841, 27680327308, 27714065288, 27747087943, 27779395429, 27810987896, 27841865490,
  27872028351, 27901476609, 27930210387, 27958229798, 27985534946, 28012125927, 28038002825, 28063165715, 28087614660, 28111349711,
  28134370908, 28156678279, 28178271839, 28199151587, 28219317512, 28238769589, 28257507774, 28275532010, 28292842223, 28309438320,
  28325320194, 28340487716, 28354940742, 28368679105, 28381702619, 28394011077, 28405604250, 28416481887, 28426643712, 28436089425,
  28444818700, 28452831185, 28460126501, 28466704239, 28472563961, 28477705200, 28482127455, 28485830193, 28488812844, 28491074801,
  28492615421, 28493434018, 28493529866, 28492902194, 28491550184, 28489472971, 28486669638, 28483139214, 28478880671, 28473892920,
  28468174806, 28461725108, 28454542529, 28446625695, 28437973147, 28428583333, 28418454602, 28407585194, 28395973226, 28383616682,
  28370513392, 28356661012, 28342056988, 28326703442, 28310602542, 28293756336, 28276166711, 28257835599, 28238764896, 28218957181,
  28198413672, 28177136196, 28155126542, 28132386462, 28108917671, 28084721847, 28059800629, 28034155620, 28007788340, 27980700316,
  27952893039, 27924367962, 27895126499, 27865170026, 27834499835, 27803117227, 27771023464, 27738219771, 27704707333, 27670487246,
  27635560620, 27599928523, 27563591985, 27526551996, 27488809507, 27450365428, 27411220630, 27371375889, 27330831995, 27289589697,
  27247649702, 27205012676, 27161679243, 27117650660, 27072928700, 27027513727, 26981406177, 26934606327, 26887114408, 26838930726,
  26790055422, 26740488592, 26690231015, 26639282687, 26587643556, 26535313522, 26482292437, 26428580103, 26374176272, 26319080778,
  26263293270, 26206813344, 26149640544, 26091774499, 26033214642, 25973960351, 25914011092, 25853366127, 25792025102, 25729987305,
  25667251813, 25603817640, 25539683738, 25474848991, 25409312380, 25343072654, 25276128494, 25208478509, 25140121236, 25071055309,
  25001279111, 24930790948, 24859589043, 24787671802, 24715037417, 24641683592, 24567608361, 24492809569, 24417284792, 24341031823,
  24264048011, 24186330996, 24107877864, 24028685888, 23948752140, 23868073553, 23786646963, 23704469042, 23621536293, 23537845100,
  23453391692, 23368172141, 23282182364, 23195418062, 23107874939, 23019548305, 22930433262, 22840524692, 22749817240, 22658305299,
  22565982999, 22472844182, 22378882385, 22284090817, 22188462420, 22091989637, 21994664495, 21896478566, 21797422921, 21697488079,
  21596663952, 21494939772, 21392304040, 21288744340, 21184247264, 21078798262, 20972381438, 20864979305, 20756572422, 20647138944,
  20536653962, 20425087778, 20313045946, 20200536388, 20087545725, 19974054972, 19860072072, 19745594143, 19630711881, 19515250985,
  19399291741, 19282831138, 19165866123, 19048393600, 18930410432, 18811913436, 18692899387, 18573359109, 18453295190, 18332704261,
  18211582906, 18089927657, 17967734994, 17844995156, 17721710715, 17597877989, 17473493253, 17348552699, 17223046005, 17096975730,
  16970337910, 16843128489, 16715343359, 16586978345, 16458029204, 16328491619, 16198354276, 16067619649, 15936283199, 15804340307,
  15671786273, 15538616316, 15404913342, 15270745729, 15135932139, 15000482184, 14864375584, 14727606840, 14590185739, 14452091193,
  14313317409, 14173953503, 14033898283, 13893145568, 13751689082, 13609522387, 13466638928, 13323032027, 13178711982, 13033654631,
  12887852852, 12741299329, 12594004616, 12445943034, 12297106793, 12147506601, 11997115520, 11845982742, 11694061409, 11541323266,
  11387759307, 11233360254, 11078116611, 10922039488, 10765097974, 10607281787, 10448580387, 10288982893, 10128500617, 9967099544,
  9804767819, 9641493253, 9477297588, 9312151674, 9145990128, 8978853498, 8810715312, 8641538455, 8471348786, 8300086145,
  8127785956, 7954373824, 7779870949, 7604248540, 7427485775, 7249566743, 7070467171, 6890161582, 6708631078, 6525852025,
  6341799924, 6156451050, 5969773092, 5781762014, 5592362485, 5401542676, 5209269028, 5015505808, 4820214822, 4623356289,
  4424886654, 4224760492, 4022928464, 3819349124, 3613950608, 3406671117, 3197443624, 2986194606, 2772843374, 2557301502,
  2339470430, 2119244596, 1896492907, 1671074397, 1442826963, 1211561021, 977054049, 739034387, 497170256, 251041191,
  0]

private def eVec130 : List Nat :=
[0, 8016181, 16009714, 23980397, 31928031, 39852417, 47753356, 55630654, 63484115, 71313546,
  79118755, 86899550, 94655744, 102387146, 110093572, 117774834, 125430750, 133061136, 140665811, 148244595,
  155797309, 163323775, 170823819, 178297265, 185743940, 193163671, 200556288, 207921623, 215259506, 222569772,
  229852254, 237106790, 244333216, 251531372, 258701097, 265842234, 272954624, 280038112, 287092544, 294117766,
  301113626, 308079975, 315016663, 321923542, 328800466, 335647290, 342463870, 349250063, 356005730, 362730729,
  369424923, 376088175, 382720350, 389321314, 395890933, 402429078, 408935617, 415410423, 421853369, 428264329,
  434643180, 440989798, 447304062, 453585854, 459835054, 466051546, 472235214, 478385945, 484503626, 490588147,
  496639397, 502657269, 508641656, 514592453, 520509556, 526392864, 532242275, 538057690, 543839012, 549586145,
  555298992, 560977462, 566621461, 572230901, 577805691, 583345743, 588850973, 594321295, 599756626, 605156885,
  610521990, 615851864, 621146428, 626405608, 631629327, 636817513, 641970094, 647087001, 652168164, 657213515,
  662222989, 667196520, 672134047, 677035506, 681900837, 686729982, 691522882, 696279482, 700999726, 705683560,
  710330933, 714941793, 719516092, 724053780, 728554811, 733019140, 737446722, 741837514, 746191475, 750508565,
  754788745, 759031976, 763238224, 767407452, 771539627, 775634716, 779692689, 783713514, 787697164, 791643611,
  795552828, 799424791, 803259476, 807056860, 810816922, 814539642, 818225000, 821872980, 825483564, 829056737,
  832592484, 836090793, 839551652, 842975050, 846360977, 849709424, 853020386, 856293854, 859529824, 862728292,
  865889255, 869012711, 872098659, 875147100, 878158034, 881131465, 884067396, 886965831, 889826775, 892650236,
  895436221, 898184738, 900895797, 903569409, 906205585, 908804338, 911365681, 913889629, 916376197, 918825402,
  921237261, 923611792, 925949015, 928248949, 930511617, 932737043, 934925252, 937076272, 939190132, 941266863,
  943306499, 945309073, 947274621, 949203182, 951094795, 952949501, 954767343, 956548363, 958292609, 960000127,
  961670965, 963305174, 964902805, 966463910, 967988544, 969476762, 970928620, 972344177, 973723492, 975066626,
  976373639, 977644595, 978879559, 980078594, 981241768, 982369148, 983460802, 984516801, 985537214, 986522113,
  987471571, 988385662, 989264460, 990108040, 990916480, 991689856, 992428247, 993131732, 993800391, 994434305,
  995033555, 995598224, 996128395, 996624152, 997085580, 997512764, 997905790, 998264746, 998589718, 998880796,
  999138068, 999361623, 999551552, 999707946, 999830895, 999920492, 999976829, 1000000000, 999990098, 999947216,
  999871450, 999762895, 999621646, 999447800, 999241452, 999002701, 998731642, 998428375, 998092997, 997725607,
  997326304, 996895188, 996432357, 995937912, 995411954, 994854583, 994265901, 993646008, 992995007, 992312999,
  991600086, 990856372, 990081958, 989276948, 988441444, 987575551, 986679372, 985753010, 984796571, 983810157,
  982793874, 981747826, 980672117, 979566853, 978432138, 977268079, 976074779, 974852345, 973600881, 972320494,
  971011289, 969673372, 968306849, 966911826, 965488408, 964036702, 962556814, 961048850, 959512916, 957949118,
  956357563, 954738357, 953091606, 951417416, 949715893, 947987144, 946231276, 944448393, 942638603, 940802011,
  938938723, 937048847, 935132486, 933189846, 931221128, 929226534, 927206261, 925160508, 923089470, 920993343,
  918872318, 916726589, 914556343, 912361772, 910143060, 907900394, 905633959, 903343937, 901030509, 898693856,
  896334156, 893951587, 891546324, 889118542, 886668415, 884196114, 881701809, 879185670, 876647866, 874088562,
  871507923, 868906115, 866283300, 863639639, 860975294, 858290422, 855585182, 852859730, 850114223, 847348814,
  844563656, 841758902, 838934701, 836091205, 833228560, 830346915, 827446415, 824527205, 821589431, 818633233,
  815658755, 812666136, 809655516, 806627034, 803580827, 800517031, 797435782, 794337214, 791221460, 788088652,
  784938922, 781772400, 778589214, 775389494, 772173365, 768940956, 765692389, 762427791, 759147285, 755850991,
  752539033, 749211531, 745868604, 742510370, 739136949, 735748455, 732345006, 728926717, 725493700, 722046071,
  718583941, 715107422, 711616624, 708111657, 704592631, 701059653, 697512831, 693952272, 690378080, 686790361,
  683189219, 679574757, 675947077, 672306282, 668652472, 664985747, 661306206, 657613949, 653909073, 650191675,
  646461851, 642719697, 638965308, 635198778, 631420201, 627629668, 623827272, 620013105, 616187256, 612349816,
  608500873, 604640517, 600768835, 596885914, 592991841, 589086701, 585170580, 581243561, 577305730, 573357168,
  569397960, 565428185, 561447926, 557457264, 553456278, 549445048, 545423653, 541392170, 537350678, 533299253,
  529237972, 525166911, 521095850, 517024789, 512953728, 508882667, 504811606, 500740545, 496669484, 492598423,
  488527362, 484456301, 480385240, 476314179, 472243118, 468172057, 464100996, 460029935, 455958874, 451887813,
  447816752, 443745691, 439674630, 435603569, 431532508, 427461447, 423390386, 419319325, 415248264, 411177203,
  407106142, 403035081, 398964020, 394892959, 390821898, 386750837, 382679776, 378608715, 374537654, 370466593,
  366395532, 362324471, 358253410, 354182349, 350111288, 346040227, 341969166, 337898105, 333827044, 329755983,
  325684922, 321613861, 317542800, 313471739, 309400678, 305329617, 301258556, 297187495, 293116434, 289045373,
  284974312, 280903251, 276832190, 272761129, 268690068, 264619007, 260547946, 256476885, 252405824, 248334763,
  244263702, 240192641, 236121580, 232050519, 227979458, 223908397, 219837336, 215766275, 211695214, 207624153,
  203553092, 199482031, 195410970, 191339909, 187268848, 183197787, 179126726, 175055665, 170984604, 166913542,
  162842480, 158771418, 154700356, 150629294, 146558232, 142487170, 138416108, 134345046, 130273984, 126202922,
  122131860, 118060798, 113989736, 109918674, 105847612, 101776550, 97705488, 93634426, 89563364, 85492302,
  81421240, 77350178, 73279116, 69208054, 65136992, 61065930, 56994868, 52923806, 48852744, 44781682,
  40710620, 36639558, 32568496, 28497434, 24426372, 20355310, 16284248, 12213186, 8142124, 4071062,
  0]

private def u130 : List Nat :=
[0, 202118571, 403517650, 604197244, 804157360, 1003398006, 1201919189, 1399720917, 1596803197, 1793166038,
  1988809447, 2183733432, 2377938001, 2571423163, 2764188925, 2956235295, 3147562282, 3338169893, 3528058137, 3717227021,
  3905676552, 4093406738, 4280417587, 4466709105, 4652281298, 4837134173, 5021267736, 5204681992, 5387376946, 5569352602,
  5750608964, 5931146035, 6110963818, 6290062314, 6468441525, 6646101450, 6823042088, 6999263437, 7174765494, 7349548254,
  7523611712, 7696955860, 7869580690, 8041486192, 8212672353, 8383139160, 8552886598, 8721914650, 8890223299, 9057812526,
  9224682312, 9390832637, 9556263479, 9720974817, 9884966630, 10048238895, 10210791589, 10372624691, 10533738177, 10694132026,
  10853806215, 11012760722, 11170995526, 11328510606, 11485305941, 11641381511, 11796737297, 11951373280, 12105289442, 12258485766,
  12410962237, 12562718839, 12713755558, 12864072382, 13013669298, 13162546296, 13310703366, 13458140500, 13604857691, 13750854933,
  13896132222, 14040689555, 14184526930, 14327644347, 14470041807, 14611719312, 14752676866, 14892914476, 15032432148, 15171229891,
  15309307715, 15446665631, 15583303653, 15719221796, 15854420075, 15988898509, 16122657116, 16255695917, 16388014934, 16519614190,
  16650493710, 16780653519, 16910093645, 17038814115, 17166814960, 17294096209, 17420657895, 17546500050, 17671622707, 17796025901,
  17919709668, 18042674043, 18164919063, 18286444766, 18407251190, 18527338373, 18646706355, 18765355175, 18883284872, 19000495486,
  19116987058, 19232759627, 19347813233, 19462147915, 19575763713, 19688660666, 19800838812, 19912298189, 20023038834, 20133060784,
  20242364073, 20350948736, 20458814806, 20565962314, 20672391290, 20778101762, 20883093757, 20987367300, 21090922413, 21193759116,
  21295877427, 21397277360, 21497958928, 21597922141, 21697167004, 21795693520, 21893501687, 21990591501, 22086962953, 22182616030,
  22277550713, 22371766981, 22465264805, 22558044152, 22650104984, 22741447255, 22832070915, 22921975906, 23011162163, 23099629614,
  23187378178, 23274407768, 23360718287, 23446309628, 23531181675, 23615334302, 23698767372, 23781480736, 23863474232, 23944747686,
  24025300910, 24105133699, 24184245833, 24262637073, 24340307199, 24417256010, 24493483321, 24568988963, 24643772784, 24717834647,
  24791174436, 24863792046, 24935687386, 25006860380, 25077310966, 25147039095, 25216044732, 25284327855, 25351888454, 25418726531,
  25484842099, 25550235184, 25614905821, 25678854058, 25742079951, 25804583566, 25866364979, 25927424276, 25987761550, 26047376903,
  26106270445, 26164442293, 26221892572, 26278621414, 26334628958, 26389915347, 26444480733, 26498325271, 26551449122, 26603852452,
  26655535431, 26706498234, 26756741038, 26806264025, 26855067384, 26903151318, 26950516029, 26997161723, 27043088605, 27088296881,
  27132786757, 27176558440, 27219612134, 27261948049, 27303566393, 27344467372, 27384651189, 27424118045, 27462868138, 27500901663,
  27538218811, 27574819769, 27610704720, 27645873842, 27680327309, 27714065289, 27747087944, 27779395430, 27810987897, 27841865491,
  27872028352, 27901476610, 27930210388, 27958229799, 27985534947, 28012125928, 28038002826, 28063165716, 28087614661, 28111349712,
  28134370909, 28156678280, 28178271840, 28199151588, 28219317513, 28238769590, 28257507775, 28275532011, 28292842224, 28309438321,
  28325320195, 28340487717, 28354940743, 28368679106, 28381702620, 28394011078, 28405604251, 28416481888, 28426643713, 28436089426,
  28444818701, 28452831186, 28460126502, 28466704240, 28472563962, 28477705201, 28482127456, 28485830194, 28488812845, 28491074802,
  28492615422, 28493434019, 28493529867, 28492902195, 28491550185, 28489472972, 28486669639, 28483139215, 28478880672, 28473892921,
  28468174807, 28461725109, 28454542530, 28446625696, 28437973148, 28428583334, 28418454603, 28407585195, 28395973227, 28383616683,
  28370513393, 28356661013, 28342056989, 28326703443, 28310602543, 28293756337, 28276166712, 28257835600, 28238764897, 28218957182,
  28198413673, 28177136197, 28155126543, 28132386463, 28108917672, 28084721848, 28059800630, 28034155621, 28007788341, 27980700317,
  27952893040, 27924367963, 27895126500, 27865170027, 27834499836, 27803117228, 27771023465, 27738219772, 27704707334, 27670487247,
  27635560621, 27599928524, 27563591986, 27526551997, 27488809508, 27450365429, 27411220631, 27371375890, 27330831996, 27289589698,
  27247649703, 27205012677, 27161679244, 27117650661, 27072928701, 27027513728, 26981406178, 26934606328, 26887114409, 26838930727,
  26790055423, 26740488593, 26690231016, 26639282688, 26587643557, 26535313523, 26482292438, 26428580104, 26374176273, 26319080779,
  26263293271, 26206813345, 26149640545, 26091774500, 26033214643, 25973960352, 25914011093, 25853366128, 25792025103, 25729987306,
  25667251814, 25603817641, 25539683739, 25474848992, 25409312381, 25343072655, 25276128495, 25208478510, 25140121237, 25071055310,
  25001279112, 24930790949, 24859589044, 24787671803, 24715037418, 24641683593, 24567608362, 24492809570, 24417284793, 24341031824,
  24264048012, 24186330997, 24107877865, 24028685889, 23948752141, 23868073554, 23786646964, 23704469043, 23621536294, 23537845101,
  23453391693, 23368172142, 23282182365, 23195418063, 23107874940, 23019548306, 22930433263, 22840524693, 22749817241, 22658305300,
  22565983000, 22472844183, 22378882386, 22284090818, 22188462421, 22091989638, 21994664496, 21896478567, 21797422922, 21697488080,
  21596663953, 21494939773, 21392304041, 21288744341, 21184247265, 21078798263, 20972381439, 20864979306, 20756572423, 20647138945,
  20536653963, 20425087779, 20313045947, 20200536389, 20087545726, 19974054973, 19860072073, 19745594144, 19630711882, 19515250986,
  19399291742, 19282831139, 19165866124, 19048393601, 18930410433, 18811913437, 18692899388, 18573359110, 18453295191, 18332704262,
  18211582907, 18089927658, 17967734995, 17844995157, 17721710716, 17597877990, 17473493254, 17348552700, 17223046006, 17096975731,
  16970337911, 16843128490, 16715343360, 16586978346, 16458029205, 16328491620, 16198354277, 16067619650, 15936283200, 15804340308,
  15671786274, 15538616317, 15404913343, 15270745730, 15135932140, 15000482185, 14864375585, 14727606841, 14590185740, 14452091194,
  14313317410, 14173953504, 14033898284, 13893145569, 13751689083, 13609522388, 13466638929, 13323032028, 13178711983, 13033654632,
  12887852853, 12741299330, 12594004617, 12445943035, 12297106794, 12147506602, 11997115521, 11845982743, 11694061410, 11541323267,
  11387759308, 11233360255, 11078116612, 10922039489, 10765097975, 10607281788, 10448580388, 10288982894, 10128500618, 9967099545,
  9804767820, 9641493254, 9477297589, 9312151675, 9145990129, 8978853499, 8810715313, 8641538456, 8471348787, 8300086146,
  8127785957, 7954373825, 7779870950, 7604248541, 7427485776, 7249566744, 7070467172, 6890161583, 6708631079, 6525852026,
  6341799925, 6156451051, 5969773093, 5781762015, 5592362486, 5401542677, 5209269029, 5015505809, 4820214823, 4623356290,
  4424886655, 4224760493, 4022928465, 3819349125, 3613950609, 3406671118, 3197443625, 2986194607, 2772843375, 2557301503,
  2339470431, 2119244597, 1896492908, 1671074398, 1442826964, 1211561022, 977054050, 739034388, 497170257, 251041192,
  0]

private def c169_out : List Nat :=
[0, 180566200, 360496643, 539791066, 718449206, 896470803, 1073855596, 1250603325, 1426713730, 1602186553,
  1777021535, 1951218418, 2124776945, 2297696858, 2469977901, 2641619817, 2812622349, 2982985241, 3152708236, 3321791078,
  3490233510, 3658035275, 3825196116, 3991715775, 4157593994, 4322830514, 4487425076, 4651377420, 4814687284, 4977354407,
  5139378526, 5300759377, 5461496694, 5621590210, 5781039656, 5939844763, 6098005258, 6255520868, 6412391316, 6568616324,
  6724195610, 6879128892, 7033415882, 7187056292, 7340049828, 7492396194, 7644095090, 7795146212, 7945549252, 8095303897,
  8244409829, 8392866724, 8540674254, 8687832083, 8834339869, 8980197264, 9125403910, 9269959463, 9413863595, 9557115993,
  9699716357, 9841664400, 9982959847, 10123602434, 10263591910, 10402928034, 10541610579, 10679639326, 10817014070, 10953734615,
  11089800776, 11225212378, 11359969257, 11494071259, 11627518239, 11760310063, 11892446605, 12023927749, 12154753387, 12284923422,
  12414437764, 12543296333, 12671499059, 12799045878, 12925936735, 13052171582, 13177750380, 13302673096, 13426939706, 13550550191,
  13673504540, 13795802749, 13917444820, 14038430763, 14158760592, 14278434329, 14397452001, 14515813641, 14633519289, 14750568989,
  14866962791, 14982700749, 15097782926, 15212209387, 15325980201, 15439095442, 15551555188, 15663359522, 15774508530, 15885002304,
  15994840937, 16104024527, 16212553176, 16320426988, 16427646070, 16534210533, 16640120490, 16745376057, 16849977352, 16953924496,
  17057217611, 17159856822, 17261842255, 17363174037, 17463852298, 17563877169, 17663248782, 17761967269, 17860032764, 17957445401,
  18054205315, 18150312641, 18245767514, 18340570068, 18434720439, 18528218762, 18621065173, 18713259815, 18804802828, 18895694351,
  18985934522, 19075523477, 19164461350, 19252748272, 19340384372, 19427369779, 19513704620, 19599389019, 19684423096, 19768806967,
  19852540745, 19935624539, 20018058454, 20099842591, 20180977047, 20261461914, 20341297279, 20420483224, 20499019826, 20576907158,
  20654145285, 20730734270, 20806674169, 20881965032, 20956606902, 21030599815, 21103943800, 21176638879, 21248685066, 21320082367,
  21390830780, 21460930294, 21530380889, 21599182537, 21667335200, 21734838830, 21801693371, 21867898755, 21933454904, 21998361729,
  22062619128, 22126226989, 22189185187, 22251493584, 22313152031, 22374160362, 22434518400, 22494225953, 22553282814, 22611688760,
  22669443552, 22726546936, 22782998639, 22838798372, 22893945826, 22948440673, 23002282567, 23055471141, 23108006006, 23159886751,
  23211112943, 23261684123, 23311599808, 23360859489, 23409462628, 23457408659, 23504696987, 23551326984, 23597297990, 23642609309,
  23687260208, 23731249916, 23774577619, 23817242460, 23859243535, 23900579890, 23941250516, 23981254346, 24020590251, 24059257031,
  24097253411, 24134578030, 24171229432, 24207206053, 24242506194, 24277131553, 24311084172, 24344366242, 24376979382, 24408925192,
  24440205225, 24470821039, 24500774174, 24530066147, 24558698457, 24586672556, 24613989901, 24640651931, 24666660062, 24692015692,
  24716720170, 24740774800, 24764180919, 24786939897, 24809052976, 24830521349, 24851346299, 24871529063, 24891070884, 24909973126,
  24928236933, 24945863401, 24962853634, 24979208773, 24994929881, 25010017998, 25024474146, 25038299324, 25051494512, 25064060699,
  25075998852, 25087309887, 25097994699, 25108054193, 25117489252, 25126300802, 25134489684, 25142056621, 25149002378, 25155327700,
  25161033864, 25166121108, 25170590143, 25174441658, 25177676320, 25180294774, 25182297643, 25183685526, 25184459001, 25184618588,
  25184164818, 25183098200, 25181419219, 25179128337, 25176225992, 25172712563, 25168588441, 25163853992, 25158509559, 25152555461,
  25145991952, 25138819301, 25131037752, 25122647522, 25113648805, 25104041767, 25093826548, 25083003263, 25071571958, 25059532694,
  25046885504, 25033630395, 25019767345, 25005296303, 24990217711, 24974532411, 24958240168, 24941340804, 24923834024, 24905719501,
  24886996968, 24867666034, 24847726278, 24827177806, 24806020127, 24784252715, 24761875011, 24738886419, 24715286310, 24691074019,
  24666248944, 24640810345, 24614757444, 24588089424, 24560805535, 24532904880, 24504386521, 24475249588, 24445493059, 24415116206,
  24384118031, 24352497372, 24320253022, 24287383726, 24253888180, 24219765153, 24185013239, 24149630979, 24113616861, 24076969316,
  24039686852, 24001767785, 23963210369, 23924012798, 23884173404, 23843690357, 23802561450, 23760784730, 23718358098, 23675279248,
  23631546040, 23587155991, 23542106843, 23496395909, 23450020645, 23402978350, 23355266217, 23306881360, 23257820768, 23208081295,
  23157659702, 23106552630, 23054756594, 23002267989, 22949083040, 22895197970, 22840608696, 22785310972, 22729300377, 22672572304,
  22615121948, 22556944295, 22498034104, 22438385895, 22377993927, 22316852248, 22254954515, 22192294056, 22128863840, 22064656442,
  21999664003, 21933878184, 21867290110, 21799890334, 21731668684, 21662614211, 21592715068, 21521958349, 21450329901, 21377814033,
  21304393162, 21230047281, 21154752288, 21079067754, 21003053518, 20926736826, 20850023256, 20772911006, 20695393988, 20617474626,
  20539151061, 20460421412, 20381283780, 20301731857, 20221768094, 20141390530, 20060597183, 19979386052, 19897750592, 19815684173,
  19733193837, 19650286711, 19566942184, 19483153397, 19398936897, 19314285793, 19229202624, 19143709079, 19057769383, 18971376392,
  18884532598, 18797245428, 18709502677, 18621301915, 18532640674, 18443516476, 18353926801, 18263874204, 18173356135, 18082364841,
  17990897666, 17898957198, 17806540748, 17713656237, 17620290282, 17526423897, 17432065020, 17337210768, 17241951833, 17146113912,
  17049777289, 16952938948, 16855595834, 16757744848, 16659382849, 16560506652, 16461113028, 16361192798, 16260748547, 16159776903,
  16058274445, 15956237702, 15853663152, 15750541028, 15646873899, 15542658081, 15437889843, 15332565374, 15226674347, 15120219318,
  15013196319, 14905601289, 14797430116, 14688678621, 14579342555, 14469417598, 14358892431, 14247769522, 14136044328, 14023712225,
  13910768508, 13797208390, 13683114772, 13568556027, 13453350810, 13337508729, 13221009498, 13103847611, 12986032849, 12867544118,
  12748375618, 12628616459, 12508165442, 12387016379, 12265162987, 12142598821, 12019317318, 11895311792, 11770592534, 11645135373,
  11518933178, 11391978625, 11264282260, 11135818394, 11006579227, 10876575458, 10745780138, 10614242451, 10481915527, 10348771099,
  10214800150, 10079993391, 9944341314, 9807855016, 9670503573, 9532276690, 9393163812, 9253154044, 9112258683, 8970443700,
  8827697222, 8684007043, 8539394888, 8393831588, 8247251742, 8099695878, 7951137503, 7801539480, 7650927646, 7499241817,
  7346517391, 7192679948, 7037750661, 6881700709, 6724509238, 6566160307, 6406629608, 6245891628, 6083927431, 5920713342,
  5756224819, 5590438090, 5423320795, 5254868845, 5085026852, 4913762927, 4741043444, 4566832599, 4391092118, 4213782137,
  4034859008, 3854277203, 3671987271, 3487947639, 3302086303, 3114341307, 2924645443, 2732924985, 2539099007, 2343078808,
  2144765501, 1944053135, 1740810139, 1534894950, 1326144698, 1114368775, 899343227, 680794246, 458386471, 231692274,
  0]

private def c170_out : List Nat :=
[0, 171474197, 342340732, 512599559, 682250632, 851293903, 1019729326, 1187556852, 1354776434, 1521388022,
  1687391568, 1852787021, 2017574330, 2181753443, 2345324308, 2508286871, 2670641077, 2832386870, 2993524194, 3154052989,
  3313973195, 3473284751, 3631987594, 3790081659, 3947566879, 4104443185, 4260710506, 4416368770, 4571417901, 4725857822,
  4879688452, 5032909709, 5185521507, 5337523758, 5488916369, 5639699246, 5789872290, 5939435399, 6088388468, 6236731386,
  6384464040, 6531586311, 6678098075, 6823999205, 6969289568, 7113969025, 7258037431, 7401494637, 7544340485, 7686574811,
  7828197444, 7969208205, 8109606907, 8249393353, 8388567356, 8527128740, 8665077340, 8802413004, 8939135589, 9075244962,
  9210740997, 9345623578, 9479892598, 9613547958, 9746589566, 9879017340, 10010831205, 10142031093, 10272616945, 10402588709,
  10531946341, 10660689802, 10788819061, 10916334095, 11043234886, 11169521423, 11295193701, 11420251722, 11544695494, 11668525032,
  11791740356, 11914341492, 12036328471, 12157701330, 12278460110, 12398604858, 12518135626, 12637052470, 12755355450, 12873044631,
  12990120083, 13106581879, 13222430097, 13337664818, 13452286127, 13566294113, 13679688869, 13792470490, 13904639075, 14016194725,
  14127137548, 14237467651, 14347185145, 14456290141, 14564782755, 14672663105, 14779931309, 14886587489, 14992631768, 15098064271,
  15202885125, 15307094457, 15410692396, 15513679073, 15616054618, 15717819164, 15818972843, 15919515788, 16019448133, 16118770012,
  16217481559, 16315582908, 16413074193, 16509955548, 16606227105, 16701888997, 16796941357, 16891384315, 16985218001, 17078442545,
  17171058073, 17263064712, 17354462586, 17445251818, 17535432532, 17625004856, 17713968914, 17802324828, 17890072718, 17977212699,
  18063744884, 18149669383, 18234986300, 18319695741, 18403797807, 18487292593, 18570180192, 18652460691, 18734134172, 18815200713,
  18895660386, 18975513259, 19054759393, 19133398845, 19211431665, 19288857898, 19365677582, 19441890749, 19517497424, 19592497629,
  19666891377, 19740678674, 19813859520, 19886433905, 19958401812, 20029763216, 20100518083, 20170666370, 20240208026, 20309142990,
  20377471192, 20445192551, 20512306977, 20578814369, 20644714617, 20710007599, 20774693181, 20838771218, 20902241553, 20965104015,
  21027358422, 21089004578, 21150042273, 21210471284, 21270291373, 21329502287, 21388103758, 21446095501, 21503477216, 21560248585,
  21616409272, 21671958924, 21726897169, 21781223614, 21834937848, 21888039439, 21940527932, 21992402851, 22043663695, 22094309940,
  22144341036, 22193756406, 22242555445, 22290737520, 22338301966, 22385248089, 22431575160, 22477282415, 22522369053, 22566834234,
  22610677076, 22653896653, 22696491992, 22738462071, 22779805814, 22820522085, 22860609687, 22900067353, 22938893740, 22977087422,
  23014646876, 23051570473, 23087856450, 23123506277, 23158521405, 23192903627, 23226654888, 23259776564, 23292270014, 23324136552,
  23355377499, 23385994158, 23415987812, 23445359726, 23474111120, 23502243222, 23529757240, 23556654364, 23582935766, 23608602572,
  23633655861, 23658096749, 23681926387, 23705145797, 23727755956, 23749757931, 23771152744, 23791941424, 23812125123, 23831704776,
  23850681269, 23869055498, 23886828398, 23904000826, 23920573621, 23936547600, 23951923563, 23966702290, 23980884571, 23994471176,
  24007462825, 24019860219, 24031664070, 24042875069, 24053493950, 24063521364, 24072957847, 24081803977, 24090060313, 24097727945,
  24104806929, 24111297795, 24117201050, 24122517182, 24127246657, 24131389921, 24134947396, 24137919485, 24140306534, 24142108901,
  24143326924, 24143960918, 24144011175, 24143477965, 24142361499, 24140662003, 24138379678, 24135514703, 24132067234, 24128037364,
  24123425202, 24118230832, 24112454314, 24106095683, 24099154949, 24091632098, 24083527091, 24074839821, 24065570197, 24055718101,
  24045283390, 24034265894, 24022665415, 24010482243, 23997717071, 23984369519, 23970439266, 23955925875, 23940828878, 23925147867,
  23908882314, 23892031658, 23874595866, 23856574311, 23837966332, 23818771236, 23798988295, 23778616747, 23757655796, 23736104711,
  23713962622, 23691228624, 23667901772, 23643981190, 23619465856, 23594354708, 23568646754, 23542340847, 23515436138, 23487931507,
  23459825674, 23431117314, 23401805054, 23371887474, 23341363228, 23310230796, 23278488605, 23246135030, 23213168392, 23179587088,
  23145389324, 23110573246, 23075136941, 23039078634, 23002396388, 22965087894, 22927151095, 22888583789, 22849383570, 22809548197,
  22769075089, 22727961888, 22686205811, 22643804218, 22600754314, 22557053198, 22512697891, 22467685291, 22422012162, 22375675176,
  22328670886, 22280995721, 22232645991, 22183617837, 22133907398, 22083510512, 22032422852, 21980639919, 21928157030, 21874969305,
  21821071658, 21766458776, 21711125109, 21655064849, 21598271977, 21540740088, 21482462448, 21423431968, 21363641167, 21303082133,
  21241746477, 21179625278, 21116709046, 21052987571, 20988449871, 20923084070, 20856877242, 20789815218, 20721882303, 20653060921,
  20583331084, 20512668735, 20441618585, 20370178894, 20298409501, 20226337652, 20153868926, 20081001520, 20007729345, 19934054826,
  19859976104, 19785491299, 19710598510, 19635291430, 19559572510, 19483439789, 19406891286, 19329924999, 19252534382, 19174712806,
  19096467313, 19017805030, 18938705346, 18859161402, 18779189746, 18698783485, 18617945159, 18536696458, 18455001606, 18372853458,
  18290254507, 18207212180, 18123714273, 18039758355, 17955341957, 17870462602, 17785117770, 17699310016, 17613036791, 17526290341,
  17439068010, 17351372385, 17263200779, 17174561111, 17085440000, 16995818458, 16905704425, 16815095016, 16724080925, 16632487848,
  16540396068, 16447802571, 16354704300, 16261098158, 16166981003, 16072349650, 15977200869, 15881525483, 15785326075, 15688599274,
  15591341659, 15493549760, 15395220053, 15296342773, 15196920488, 15096949513, 14996426119, 14895346494, 14793700311, 14691490126,
  14588711970, 14485361784, 14381435455, 14276928803, 14171837580, 14066157466, 13959877142, 13852999076, 13745518725, 13637431465,
  13528732591, 13419417316, 13309568542, 13199254640, 13088294267, 12976697029, 12864442642, 12751525599, 12637955681, 12523711794,
  12408788138, 12293273823, 12177067649, 12060163430, 11942554881, 11824235558, 11705198898, 11585438216, 11464963801, 11343751483,
  11221794132, 11099084423, 10975632902, 10851413879, 10726419555, 10600660629, 10474110153, 10346817309, 10218735228, 10089835643,
  9960109538, 9829547623, 9698140389, 9565898934, 9432792334, 9298810294, 9163942259, 9028177335, 8891526818, 8753956678,
  8615455043, 8476009708, 8335642397, 8194323941, 8051988939, 7908677919, 7764364387, 7619011208, 7472644217, 7325203231,
  7176723649, 7027131049, 6876446605, 6724641496, 6571694869, 6417590782, 6262304927, 6105811790, 5948092437, 5789123192,
  5628879512, 5467337626, 5304465175, 5140258069, 4974660920, 4807641838, 4639167199, 4469201197, 4297705560, 4124640423,
  3949962138, 3773625177, 3595580088, 3415785299, 3234168806, 3050668653, 2865217632, 2677742017, 2488160882, 2296385526,
  2102317063, 1905849541, 1706851388, 1505181043, 1300675635, 1093144556, 882363852, 668059714, 449896783, 227447430,
  0]

private def c171_out : List Nat :=
[0, 168611114, 336625241, 504042375, 670862511, 837085642, 1002711761, 1167740859, 1332172926, 1496007951,
  1659245922, 1821886825, 1983930645, 2145377366, 2306226970, 2466479437, 2626134746, 2785192873, 2943653793, 3101517479,
  3258783902, 3415453030, 3571524829, 3726999263, 3881876294, 4036155879, 4189837975, 4342922535, 4495409508, 4647298841,
  4798590478, 4949284359, 5099380419, 5248878592, 5397778806, 5546080986, 5693785052, 5840890919, 5987398499, 6133307697,
  6278618414, 6423330546, 6567443982, 6710958606, 6853874295, 6996190919, 7137908342, 7279026420, 7419545000, 7559463921,
  7698783012, 7837502113, 7975621071, 8113139744, 8250057999, 8386375716, 8522092783, 8657209097, 8791724561, 8925639088,
  9058952597, 9191665016, 9323776279, 9455286329, 9586195115, 9716502593, 9846208726, 9975313483, 10103816841, 10231718782,
  10359019295, 10485718374, 10611816020, 10737312240, 10862207045, 10986500452, 11110192485, 11233283172, 11355772548, 11477660652,
  11598947528, 11719633224, 11839717793, 11959201292, 12078083783, 12196365331, 12314046005, 12431125878, 12547605027, 12663483533,
  12778761479, 12893438952, 13007516043, 13120992845, 13233869455, 13346145972, 13457822498, 13568899136, 13679375996, 13789253187,
  13898530820, 14007209008, 14115287866, 14222767511, 14329648061, 14435929636, 14541612358, 14646696349, 14751181732, 14855068632,
  14958357175, 15061047486, 15163139693, 15264633922, 15365530300, 15465828955, 15565530015, 15664633607, 15763139858, 15861048895,
  15958360844, 16055075831, 16151193981, 16246715417, 16341640263, 16435968640, 16529700669, 16622836468, 16715376155, 16807319845,
  16898667651, 16989419685, 17079576060, 17169136891, 17258102290, 17346472367, 17434247229, 17521426978, 17608011714, 17694001533,
  17779396526, 17864196784, 17948402393, 18032013436, 18115029989, 18197452125, 18279279911, 18360513409, 18441152676, 18521197764,
  18600648719, 18679505581, 18757768384, 18835437156, 18912511919, 18988992688, 19064879472, 19140172274, 19214871090, 19288975910,
  19362486715, 19435403478, 19507726164, 19579454730, 19650589124, 19721129286, 19791075145, 19860426622, 19929183629, 19997346067,
  20064913827, 20131886789, 20198264824, 20264047791, 20329235538, 20393827900, 20457824702, 20521225754, 20584030855, 20646239789,
  20707852328, 20768868229, 20829287236, 20889109076, 20948333461, 21006960089, 21064988640, 21122418776, 21179250144, 21235482371,
  21291115066, 21346147818, 21400580196, 21454411750, 21507642007, 21560270472, 21612296626, 21663719926, 21714539805, 21764755667,
  21814366890, 21863372823, 21911772785, 21959566063, 22006751912, 22053329552, 22099298165, 22144656894, 22189404843, 22233541070,
  22277064587, 22319974358, 22362269292, 22403948240, 22445009992, 22485453268, 22525276715, 22564478895, 22603058276, 22641013219,
  22678341955, 22715045889, 22751126406, 22786584874, 22821423002, 22855642650, 22889245113, 22922231669, 22954603553, 22986362007,
  23017508254, 23048043500, 23077968931, 23107285692, 23135994933, 23164097787, 23191595369, 23218488775, 23244779057, 23270467222,
  23295554312, 23320041404, 23343929450, 23367219354, 23389912113, 23412008678, 23433510009, 23454417187, 23474731077, 23494452498,
  23513582278, 23532121284, 23550070307, 23567430119, 23584201472, 23600385101, 23615981720, 23630992055, 23645416813, 23659256650,
  23672512204, 23685184125, 23697273041, 23708779625, 23719704467, 23730048043, 23739810871, 23748993451, 23757596810, 23765620949,
  23773066339, 23779933430, 23786222652, 23791934415, 23797069107, 23801627096, 23805608728, 23809014295, 23811844101, 23814098428,
  23815777538, 23816881670, 23817411042, 23817365813, 23816746155, 23815552219, 23813784133, 23811442002, 23808525870, 23805035795,
  23800971812, 23796333932, 23791122142, 23785336404, 23778976656, 23772042811, 23764534717, 23756452236, 23747795205, 23738563435,
  23728756710, 23718374787, 23707417911, 23695886724, 23683780803, 23671099786, 23657843193, 23644010514, 23629601300, 23614614982,
  23599050959, 23582909155, 23566188904, 23548889505, 23531010227, 23512550305, 23493508939, 23473885295, 23453678604, 23432887961,
  23411512424, 23389551013, 23367002817, 23343866779, 23320141802, 23295826860, 23270920773, 23245422657, 23219331359, 23192645567,
  23165363924, 23137485027, 23109007425, 23079929741, 23050250425, 23019967875, 22989080438, 22957586407, 22925484150, 22892771845,
  22859447613, 22825509514, 22790955746, 22755784347, 22719992984, 22683579576, 22646541897, 22608877518, 22570584175, 22531659266,
  22492100410, 22451904806, 22411069792, 22369592555, 22327470174, 22284699653, 22241277872, 22197201579, 22152467430, 22107071964,
  22061011595, 22014282620, 21966881167, 21918803364, 21870045037, 21820601851, 21770469299, 21719642690, 21668117139, 21615887554,
  21562948619, 21509294782, 21454920234, 21399818959, 21343984553, 21287410287, 21230089080, 21172013460, 21113175526, 21053566905,
  20993178693, 20932001419, 20870024899, 20807238180, 20743629421, 20679185735, 20613893001, 20547735579, 20480695960, 20412754237,
  20343886456, 20274632605, 20204990953, 20134959760, 20064598865, 19993935514, 19922875286, 19851416378, 19779552701, 19707286680,
  19634616456, 19561540149, 19488055858, 19414157276, 19339846854, 19265122631, 19189982626, 19114424837, 19038442718, 18962029640,
  18885192645, 18807938860, 18730247674, 18652112228, 18573549069, 18494551306, 18415121478, 18335281274, 18254994919, 18174255269,
  18093064816, 18011430987, 17929341577, 17846794156, 17763786256, 17680315399, 17596379065, 17511979809, 17427115081, 17341777128,
  17255963294, 17169676167, 17082913059, 16995681889, 16907969276, 16819756232, 16731050697, 16641849786, 16552244193, 16462059614,
  16371376332, 16280191332, 16188501559, 16096303914, 16003595256, 15910372400, 15816632117, 15722365229, 15627574319, 15532256016,
  15436406899, 15340023498, 15243102289, 15145633506, 15047619719, 14949057242, 14849942346, 14750271218, 14650033533, 14549231846,
  14447862188, 14345920500, 14243402669, 14140304515, 14036621790, 13932350174, 13827478348, 13722008780, 13615936927, 13509258165,
  13401967789, 13294061012, 13185620735, 13076715331, 12967163456, 12856974716, 12746128826, 12634620281, 12522458861, 12409623472,
  12296108313, 12182002496, 12067204820, 11951709098, 11835509047, 11718598222, 11600970060, 11482617876, 11363551959, 11243748139,
  11123199286, 11001898075, 10879855051, 10757044526, 10633458700, 10509108272, 10383966294, 10258081948, 10131408365, 10003917278,
  9875599671, 9746446254, 9616447518, 9485614561, 9353916459, 9221342917, 9087883380, 8953526954, 8818284935, 8682123293,
  8545030156, 8406993318, 8268034504, 8128124546, 7987198041, 7845295518, 7702390484, 7558445802, 7413487309, 7267454821,
  7120383737, 6972199635, 6822923689, 6672527078, 6520988949, 6368293360, 6214416003, 6059331364, 5903020509, 5745459762,
  5586624580, 5426491192, 5265027239, 5102228630, 4938039979, 4772429395, 4605363254, 4436805750, 4266718611, 4095061971,
  3921792183, 3746863719, 3570227128, 3391840837, 3211632842, 3029541187, 2845498664, 2659431547, 2471258910, 2280892052,
  2088232087, 1893173063, 1695583408, 1495321560, 1292224650, 1086102068, 876729862, 663834222, 447079788, 226038932,
  0]

private def c172_m0 : List Nat :=
[0, 166943165, 333295505, 499057032, 664227758, 828807693, 992796845, 1156195221, 1319002827, 1481219667,
  1642845744, 1803881058, 1964325608, 2124179392, 2283442404, 2442114637, 2600196082, 2757686727, 2914586558, 3070895559,
  3226613711, 3381740993, 3536277380, 3690222844, 3843577356, 3996340881, 4148513383, 4300094822, 4451085154, 4601484331,
  4751292302, 4900509011, 5049134398, 5197168400, 5344610947, 5491461965, 5637721376, 5783389096, 5928465035, 6072949097,
  6216841181, 6360141179, 6502848976, 6644964450, 6786487471, 6927417901, 7067755594, 7207500394, 7346652153, 7485210733,
  7623176005, 7760547847, 7897326147, 8033510806, 8169101731, 8304098838, 8438502050, 8572311297, 8705526516, 8838147652,
  8970174656, 9101607486, 9232446107, 9362690490, 9492340613, 9621396460, 9749858020, 9877725289, 10004998268, 10131676964,
  10257761389, 10383251561, 10508147503, 10632449242, 10756156812, 10879270251, 11001789603, 11123714915, 11245046240, 11365783633,
  11485927156, 11605476873, 11724432852, 11842795164, 11960563885, 12077739094, 12194320873, 12310309307, 12425704485, 12540506497,
  12654715439, 12768331407, 12881354502, 12993784825, 13105622481, 13216867576, 13327520222, 13437580529, 13547048609, 13655924577,
  13764208548, 13871900640, 13979000971, 14085509662, 14191426833, 14296752606, 14401487104, 14505630451, 14609182770, 14712144186,
  14814514824, 14916294809, 15017484266, 15118083320, 15218092095, 15317510717, 15416339309, 15514577994, 15612226895, 15709286133,
  15805755830, 15901636105, 15996927077, 16091628863, 16185741578, 16279265336, 16372200250, 16464546429, 16556303981, 16647473013,
  16738053630, 16828045943, 16917450057, 17006266076, 17094494099, 17182134223, 17269186541, 17355651141, 17441528108, 17526817525,
  17611519472, 17695634023, 17779161248, 17862101211, 17944453972, 18026219585, 18107398100, 18187989560, 18267994002, 18347411459,
  18426241956, 18504485514, 18582142145, 18659211857, 18735694649, 18811590516, 18886899446, 18961621420, 19035756410, 19109304380,
  19182265286, 19254639076, 19326425690, 19397625058, 19468237101, 19538261731, 19607698850, 19676548350, 19744810114, 19812484012,
  19879569906, 19946067647, 20011977073, 20077298011, 20142030276, 20206173670, 20269727982, 20332692988, 20395068451, 20456854120,
  20518049728, 20578654995, 20638669625, 20698093306, 20756925710, 20815166492, 20872815289, 20929871721, 20986335388, 21042205871,
  21097482733, 21152165514, 21206253735, 21259746893, 21312644462, 21364945892, 21416650608, 21467758008, 21518267464, 21568178319,
  21617489885, 21666201445, 21714312247, 21761821506, 21808728399, 21855032065, 21900731603, 21945826069, 21990314471, 22034195769,
  22077468870, 22120132624, 22162185819, 22203627175, 22244455338, 22284668872, 22324266247, 22363245827, 22401605847, 22439347674,
  22476472658, 22512982131, 22548877407, 22584160139, 22618832130, 22652894624, 22686348846, 22719195980, 22751437216, 22783073726,
  22814106666, 22844537172, 22874366339, 22903595268, 22932225043, 22960256730, 22987691378, 23014529991, 23040773528, 23066422984,
  23091479391, 23115943653, 23139816630, 23163099273, 23185792487, 23207897188, 23229414410, 23250344976, 23270689661, 23290449250,
  23309624568, 23328216362, 23346225362, 23363652280, 23380497808, 23396762620, 23412447400, 23427552815, 23442079482, 23456027999,
  23469398975, 23482193001, 23494410710, 23506052654, 23517119271, 23527611042, 23537528429, 23546872419, 23555642980, 23563840546,
  23571465531, 23578518329, 23584999315, 23590908842, 23596247243, 23601014830, 23605211860, 23608838603, 23611895309, 23614382206,
  23616299501, 23617647378, 23618425965, 23618635402, 23618275809, 23617347282, 23615849895, 23613783662, 23611148610, 23607944745,
  23604172048, 23599830476, 23594919963, 23589440417, 23583391724, 23576773703, 23569586188, 23561828989, 23553501890, 23544604648,
  23535136994, 23525099143, 23514491705, 23503314234, 23491566341, 23479247521, 23466357242, 23452895030, 23438860292, 23424252404,
  23409071265, 23393316185, 23376986442, 23360081283, 23342599920, 23324541533, 23305905268, 23286690335, 23266895807, 23246520723,
  23225564084, 23204024959, 23181902271, 23159194906, 23135901818, 23112021810, 23087553979, 23062497153, 23036850004, 23010611159,
  22983779198, 22956352655, 22928330137, 22899710079, 22870490865, 22840670828, 22810248246, 22779221473, 22747588676, 22715347962,
  22682497380, 22649035114, 22614959191, 22580267269, 22544957254, 22509026912, 22472473804, 22435295657, 22397489861, 22359054027,
  22319985346, 22280281150, 22239938619, 22198954827, 22157326772, 22115051330, 22072125245, 22028545172, 21984307645, 21939409078,
  21893845766, 21847613838, 21800709421, 21753128344, 21704866274, 21655918707, 21606280959, 21555948149, 21504915192, 21453176781,
  21400727374, 21347561173, 21293672173, 21239053985, 21183699897, 21127602846, 21070755380, 21013149620, 20954777218, 20895629300,
  20835696426, 20774968446, 20713434448, 20651082635, 20587900170, 20523872989, 20458985519, 20393220327, 20326557594, 20258973480,
  20191005001, 20122650453, 20053908104, 19984776214, 19915314622, 19845550574, 19775389648, 19704830042, 19633865668, 19562498950,
  19490728029, 19418551024, 19345966036, 19272966756, 19199555636, 19125730716, 19051490013, 18976831526, 18901748710, 18826234935,
  18750297243, 18673942761, 18597150878, 18519914735, 18442250879, 18364152419, 18285621893, 18206680992, 18127293940, 18047453593,
  17967162443, 17886427917, 17805237810, 17723589692, 17641481095, 17558909541, 17475872510, 17392372556, 17308407131, 17223968481,
  17139053950, 17053666126, 16967802320, 16881470453, 16794657142, 16707343401, 16619537168, 16531235560, 16442529269, 16353243992,
  16263460013, 16173174316, 16082383846, 15991085504, 15899276149, 15806952596, 15714111616, 15620744030, 15526852423, 15432433423,
  15337483609, 15241999510, 15145977604, 15049408124, 14952293639, 14854630465, 14756414871, 14657643046, 14558304663, 14458402278,
  14357931923, 14256889537, 14155271008, 14053072157, 13950288735, 13846916422, 13742943899, 13638373634, 13533201084, 13427421625,
  13321030552, 13214023078, 13106482104, 12998476003, 12889823430, 12780533993, 12670587406, 12559978163, 12448716045, 12336779958,
  12224164102, 12110957587, 11997059214, 11882462795, 11767162047, 11651150525, 11534421666, 11416968784, 11298802170, 11179897653,
  11060248102, 10939846193, 10818702472, 10696791250, 10574104727, 10450653602, 10326410926, 10201425883, 10075651603, 9949059819,
  9821641514, 9693387399, 9564287966, 9434354312, 9303555513, 9171881274, 9039321040, 8905863916, 8771521199, 8636258860,
  8500065025, 8362927490, 8224867979, 8085857323, 7945830121, 7804826901, 7662821170, 7519775791, 7375716601, 7230583415,
  7084411633, 6937126834, 6788750190, 6639252882, 6488614055, 6336817768, 6183839713, 6029654377, 5874242824, 5717581379,
  5559645499, 5400411414, 5239846763, 5077947457, 4914658108, 4749946827, 4583779988, 4416121787, 4246933950, 4076176613,
  3903806128, 3729776967, 3554039679, 3376552691, 3197243999, 3016051647, 2832908427, 2647740613, 2460467279, 2270999724,
  2079239061, 1885079339, 1688388987, 1489026442, 1286828834, 1081605555, 873132651, 661136314, 445281183, 225139630,
  0]

private def c172_out : List Nat :=
[0, 166940818, 333290819, 499050017, 664218422, 828796045, 992782894, 1156178977, 1318984299, 1481198865,
  1642822676, 1803855734, 1964298037, 2124149583, 2283410367, 2442080381, 2600159616, 2757648061, 2914545702, 3070852523,
  3226568504, 3381693625, 3536227860, 3690171183, 3843523563, 3996284967, 4148455358, 4300034695, 4451022935, 4601420030,
  4751225929, 4900440576, 5049063912, 5197095872, 5344536387, 5491385384, 5637642784, 5783308503, 5928382451, 6072864533,
  6216754647, 6360052686, 6502758534, 6644872069, 6786393162, 6927321675, 7067657461, 7207400365, 7346550239, 7485106945,
  7623070353, 7760440341, 7897216799, 8033399626, 8168988730, 8303984027, 8438385439, 8572192897, 8705406338, 8838025707,
  8970050955, 9101482040, 9232318927, 9362561587, 9492209998, 9621264143, 9749724013, 9877589603, 10004860913, 10131537952,
  10257620731, 10383109268, 10508003586, 10632303712, 10756009680, 10879121528, 11001639300, 11123563044, 11244892812, 11365628660,
  11485770648, 11605318841, 11724273307, 11842634118, 11960401349, 12077575079, 12194155390, 12310142368, 12425536101, 12540336680,
  12654544199, 12768158756, 12881180451, 12993609386, 13105445665, 13216689394, 13327340685, 13437399648, 13546866396, 13655741043,
  13764023704, 13871714497, 13978813541, 14085320956, 14191236863, 14296561383, 14401294639, 14505436755, 14608987855, 14711948063,
  14814317505, 14916096305, 15017284588, 15117882479, 15217890103, 15317307584, 15416135046, 15514372613, 15612020407, 15709078550,
  15805547163, 15901426365, 15996716275, 16091417010, 16185528686, 16279051416, 16371985312, 16464330485, 16556087042, 16647255090,
  16737834735, 16827826086, 16917229250, 17006044330, 17094271425, 17181910632, 17268962044, 17355425749, 17441301832, 17526590377,
  17611291462, 17695405162, 17778931547, 17861870682, 17944222625, 18025987431, 18107165150, 18187755825, 18267759493, 18347176187,
  18426005932, 18504248748, 18581904649, 18658973641, 18735455724, 18811350893, 18886659136, 18961380434, 19035514758, 19109062073,
  19182022335, 19254395492, 19326181483, 19397380239, 19467991681, 19538015720, 19607452259, 19676301190, 19744562395, 19812235745,
  19879321102, 19945818317, 20011727227, 20077047660, 20141779430, 20205922339, 20269476177, 20332440719, 20394815729, 20456600955,
  20517796131, 20578400976, 20638415194, 20697838474, 20756670487, 20814910888, 20872559314, 20929615385, 20986078702, 21041948846,
  21097225378, 21151907840, 21205995751, 21259488609, 21312385889, 21364687040, 21416391487, 21467498629, 21518007837, 21567918453,
  21617229791, 21665941132, 21714051725, 21761560785, 21808467489, 21854770976, 21900470345, 21945564651, 21990052903, 22033934061,
  22077207032, 22119870665, 22161923749, 22203365004, 22244193076, 22284406528, 22324003831, 22362983349, 22401343316, 22439085100,
  22476210051, 22512719500, 22548614761, 22583897487, 22618569482, 22652631989, 22686086233, 22718933398, 22751174674, 22782811234,
  22813844232, 22844274806, 22874104049, 22903333063, 22931962932, 22959994722, 22987429481, 23014268213, 23040511878, 23066161471,
  23091218022, 23115682437, 23139555575, 23162838388, 23185531780, 23207636667, 23229154084, 23250084853, 23270429749, 23290189557,
  23309365101, 23327957130, 23345966373, 23363393541, 23380239327, 23396504404, 23412189458, 23427295154, 23441822109, 23455770922,
  23469142202, 23481936539, 23494154567, 23505796837, 23516863787, 23527355898, 23537273633, 23546617978, 23555388901, 23563586836,
  23571212197, 23578265379, 23584746755, 23590656679, 23595995484, 23600763482, 23604960930, 23608588098, 23611645236, 23614132572,
  23616050312, 23617398641, 23618177686, 23618387588, 23618028466, 23617100417, 23615603515, 23613537772, 23610903217, 23607699855,
  23603927667, 23599586611, 23594676620, 23589197603, 23583149444, 23576531963, 23569344995, 23561588349, 23553261809, 23544365132,
  23534898049, 23524860774, 23514253919, 23503077036, 23491329737, 23479011517, 23466121844, 23452660243, 23438626122, 23424018857,
  23408838346, 23393083900, 23376754797, 23359850283, 23342369571, 23324311841, 23305676237, 23286461970, 23266668114, 23246293708,
  23225337752, 23203799315, 23181677321, 23158970655, 23135678271, 23111798972, 23087331855, 23062275748, 23036629323, 23010391207,
  22983559980, 22956134176, 22928112402, 22899493093, 22870274633, 22840455354, 22810033535, 22779007531, 22747375507, 22715135571,
  22682285771, 22648824292, 22614749161, 22580058035, 22544748821, 22508819284, 22472266986, 22435089654, 22397284677, 22358849666,
  22319781813, 22280078450, 22239736756, 22198753805, 22157126596, 22114852004, 22071926774, 22028347559, 21984110895, 21939213195,
  21893650754, 21847419701, 21800516164, 21752935971, 21704674789, 21655728114, 21606091262, 21555759351, 21504727298, 21452989795,
  21400541299, 21347376014, 21293487934, 21238870670, 21183517510, 21127421390, 21070574859, 21012970038, 20954598579, 20895451607,
  20835519683, 20774792657, 20713259616, 20650908764, 20587727264, 20523701052, 20458814554, 20393050337, 20326388583, 20258805452,
  20190837956, 20122484390, 20053743024, 19984612116, 19915151506, 19845388440, 19775228497, 19704669874, 19633706482, 19562340746,
  19490570807, 19418394785, 19345810779, 19272812482, 19199402345, 19125578408, 19051338688, 18976681184, 18901599351, 18826086558,
  18750149849, 18673796350, 18597005449, 18519770288, 18442107415, 18364009937, 18285480394, 18206540476, 18127154407, 18047315043,
  17967024875, 17886291332, 17805102208, 17723455073, 17641347458, 17558776886, 17475740838, 17392241867, 17308277425, 17223839758,
  17138926210, 17053539369, 16967676546, 16881345661, 16794533333, 16707220574, 16619415324, 16531114699, 16442409391, 16353125097,
  16263342100, 16173057386, 16082267898, 15990970539, 15899162167, 15806839597, 15713999599, 15620632996, 15526742371, 15432324353,
  15337375521, 15241892405, 15145871481, 15049302984, 14952189482, 14854527290, 14756312679, 14657541837, 14558204437, 14458303035,
  14357833662, 14256792259, 14155174713, 14052976844, 13950194405, 13846823074, 13742851533, 13638282250, 13533110682, 13427332205,
  13320942114, 13213935623, 13106395632, 12998390513, 12889738923, 12780450468, 12670504864, 12559896604, 12448635469, 12336700365,
  12224085492, 12110879960, 11996982570, 11882387134, 11767087368, 11651076829, 11534348952, 11416897053, 11298731421, 11179827886,
  11060179318, 10939778392, 10818635654, 10696725414, 10574039873, 10450589730, 10326348037, 10201363976, 10075590678, 9948999876,
  9821582554, 9693329422, 9564230971, 9434298300, 9303500483, 9171827226, 9039267974, 8905811833, 8771470099, 8636208742,
  8500015890, 8362879338, 8224820810, 8085811137, 7945784918, 7804782681, 7662777932, 7519733536, 7375675328, 7230543125,
  7084372326, 6937088509, 6788712848, 6639216522, 6488578678, 6336783374, 6183806302, 6029621949, 5874211379, 5717550917,
  5559616020, 5400382917, 5239819249, 5077920926, 4914632560, 4749922261, 4583756405, 4416099186, 4246912332, 4076155978,
  3903786476, 3729758298, 3554021992, 3376535986, 3197228277, 3016036907, 2832894669, 2647727837, 2460455485, 2270988912,
  2079229232, 1885070493, 1688381123, 1489019561, 1286822936, 1081600640, 873128719, 661133365, 445279217, 225138647,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 560 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 430 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 98483244 99246680 1000000 tailC_130_1024 430 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 285166426107 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    285166426107 * 763436 ^ 100 ≤ 1 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 560, (runPrimalTours 560 130 1024 100 (gsInitList180 560)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 560) (b := 130) (epsP := 1024) (s_sub_b := 430) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 98483244) (bp := 99246680) (p := 763436) (q := 1000000)
    (D := 1000000000) (A := 285166426107) (B := 1) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 560 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 391) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 560 170 44000 3 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 390) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 560 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 389) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 560 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 388) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 560 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 388) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 560 172 44000 22 c171_out = c172_out := by
  have ha0 : runPrimalTours 560 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 560 172 44000 22 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 560 172 44000 t c171_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 560 172 44000 14 8 c171_out).trans
        ((congrArg (runPrimalTours 560 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 560 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 560 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 166940778 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 560 W14_D_FIN W14_EPS_172 (runCone 560 w14OuterCone c172_out) = 166940778 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 166940778 D24 (1447845 * 1447845) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 560 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 560 560 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 560 560 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 560, (gsSchedUQ24_180 560 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 560 w14OuterStages = (runPrimalTours 560 172 W14_EPS_172 22 (runPrimalTours 560 171 W14_EPS_172 3 (runPrimalTours 560 170 W14_EPS_172 3 (runPrimalTours 560 169 W14_EPS_172 3 (runPrimalTours 560 130 W14_EPS_PRE 100 (gsInitList180 560)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 560 w14OuterStages = (runPrimalTours 560 172 44000 22 (runPrimalTours 560 171 44000 3 (runPrimalTours 560 170 44000 3 (runPrimalTours 560 169 44000 3 (runPrimalTours 560 130 1024 100 (gsInitList180 560)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 560, (runPrimalTours 560 169 44000 3 (runPrimalTours 560 130 1024 100 (gsInitList180 560))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 560, (runPrimalTours 560 170 44000 3 (runPrimalTours 560 169 44000 3 (runPrimalTours 560 130 1024 100 (gsInitList180 560)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  have h3 : ∀ r ≤ 560, (runPrimalTours 560 171 44000 3 (runPrimalTours 560 170 44000 3 (runPrimalTours 560 169 44000 3 (runPrimalTours 560 130 1024 100 (gsInitList180 560))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 560 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 560) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 560) (le_refl 560)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 560) (le_refl 560)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 166940778 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 560 W14_D_FIN W14_EPS_172
            (runCone 560 w14OuterCone (gsSchedUQ24_180 560 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 560 W14_D_FIN W14_EPS_172 (runCone 560 w14OuterCone c172_out) := hmono_n
      _ = 166940778 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((166940778 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1447845 * 1447845 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
