import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 543` Hermite Multiplier (`gamma = 1248693 / 10000 = 124.869300`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x7 -> 171x2 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `161976136` (`gamma_exact = 124.868980 <= 124.869300`).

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
def W14_GAMMA_NUM : Nat := 1248693
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 7 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 23 W14_EPS_172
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
[0, 1369031296, 2733010816, 4091938560, 5445814528, 6794638720, 8138411136, 9477131776, 10810800640, 12139417728,
  13462983040, 14781496576, 16094958336, 17403368320, 18706726528, 20005032960, 21298287616, 22586490496, 23869641600, 25147740928,
  26420788480, 27688784256, 28951728256, 30209620480, 31462460928, 32710249600, 33952986496, 35190671616, 36423304960, 37650886528,
  38873416320, 40090894336, 41303320576, 42510695040, 43713017728, 44910288640, 46102507776, 47289675136, 48471790720, 49648854528,
  50820866560, 51987826816, 53149735296, 54306592000, 55458396928, 56605150080, 57746851456, 58883501056, 60015098880, 61141644928,
  62263139200, 63379581696, 64490972416, 65597311360, 66698598528, 67794833920, 68886017536, 69972149376, 71053229440, 72129257728,
  73200234240, 74266158976, 75327031936, 76382853120, 77433622528, 78479340160, 79520006016, 80555620096, 81586182400, 82611692928,
  83632151680, 84647558656, 85657913856, 86663217280, 87663468928, 88658668800, 89648816896, 90633913216, 91613957760, 92588950528,
  93558891520, 94523780736, 95483618176, 96438403840, 97388137728, 98332819840, 99272450176, 100207028736, 101136555520, 102061030528,
  102980453760, 103894825216, 104804144896, 105708412800, 106607628928, 107501793280, 108390905856, 109274966656, 110153975680, 111027932928,
  111896838400, 112760692096, 113619494016, 114473244160, 115321942528, 116165589120, 117004183936, 117837726976, 118666218240, 119489657728,
  120308045440, 121121381376, 121929665536, 122732897920, 123531078528, 124324207360, 125112284416, 125895309696, 126673283200, 127446204928,
  128214074880, 128976893056, 129734659456, 130487374080, 131235036928, 131977648000, 132715207296, 133447714816, 134175170560, 134897574528,
  135614926720, 136327227136, 137034475776, 137736672640, 138433817728, 139125911040, 139812952576, 140494942336, 141171880320, 141843766528,
  142510600960, 143172383616, 143829114496, 144480793600, 145127420928, 145768996480, 146405520256, 147036992256, 147663412480, 148284780928,
  148901097600, 149512362496, 150118575616, 150719736960, 151315846528, 151906904320, 152492910336, 153073864576, 153649767040, 154220617728,
  154786416640, 155347163776, 155902859136, 156453502720, 156999094528, 157539634560, 158075122816, 158605559296, 159130944000, 159651276928,
  160166558080, 160676787456, 161181965056, 161682090880, 162177164928, 162667187200, 163152157696, 163632076416, 164106943360, 164576758528,
  165041521920, 165501233536, 165955893376, 166405501440, 166850057728, 167289562240, 167724014976, 168153415936, 168577765120, 168997062528,
  169411308160, 169820502016, 170224644096, 170623734400, 171017772928, 171406759680, 171790694656, 172169577856, 172543409280, 172912188928,
  173275916800, 173634592896, 173988217216, 174336789760, 174680310528, 175018779520, 175352196736, 175680562176, 176003875840, 176322137728,
  176635347840, 176943506176, 177246612736, 177544667520, 177837670528, 178125621760, 178408521216, 178686368896, 178959164800, 179226908928,
  179489601280, 179747241856, 179999830656, 180247367680, 180489852928, 180727286400, 180959668096, 181186998016, 181409276160, 181626502528,
  181838677120, 182045799936, 182247870976, 182444890240, 182636857728, 182823773440, 183005637376, 183182449536, 183354209920, 183520918528,
  183682575360, 183839180416, 183990733696, 184137235200, 184278684928, 184415082880, 184546429056, 184672723456, 184793966080, 184910156928,
  185021296000, 185127383296, 185228418816, 185324402560, 185415334528, 185501214720, 185582043136, 185657819776, 185728544640, 185794217728,
  185854839040, 185910408576, 185960926336, 186006392320, 186046806528, 186082168960, 186112479616, 186137738496, 186157945600, 186173100928,
  186183204480, 186188256256, 186188256256, 186183204480, 186173100928, 186157945600, 186137738496, 186112479616, 186082168960, 186046806528,
  186006392320, 185960926336, 185910408576, 185854839040, 185794217728, 185728544640, 185657819776, 185582043136, 185501214720, 185415334528,
  185324402560, 185228418816, 185127383296, 185021296000, 184910156928, 184793966080, 184672723456, 184546429056, 184415082880, 184278684928,
  184137235200, 183990733696, 183839180416, 183682575360, 183520918528, 183354209920, 183182449536, 183005637376, 182823773440, 182636857728,
  182444890240, 182247870976, 182045799936, 181838677120, 181626502528, 181409276160, 181186998016, 180959668096, 180727286400, 180489852928,
  180247367680, 179999830656, 179747241856, 179489601280, 179226908928, 178959164800, 178686368896, 178408521216, 178125621760, 177837670528,
  177544667520, 177246612736, 176943506176, 176635347840, 176322137728, 176003875840, 175680562176, 175352196736, 175018779520, 174680310528,
  174336789760, 173988217216, 173634592896, 173275916800, 172912188928, 172543409280, 172169577856, 171790694656, 171406759680, 171017772928,
  170623734400, 170224644096, 169820502016, 169411308160, 168997062528, 168577765120, 168153415936, 167724014976, 167289562240, 166850057728,
  166405501440, 165955893376, 165501233536, 165041521920, 164576758528, 164106943360, 163632076416, 163152157696, 162667187200, 162177164928,
  161682090880, 161181965056, 160676787456, 160166558080, 159651276928, 159130944000, 158605559296, 158075122816, 157539634560, 156999094528,
  156453502720, 155902859136, 155347163776, 154786416640, 154220617728, 153649767040, 153073864576, 152492910336, 151906904320, 151315846528,
  150719736960, 150118575616, 149512362496, 148901097600, 148284780928, 147663412480, 147036992256, 146405520256, 145768996480, 145127420928,
  144480793600, 143829114496, 143172383616, 142510600960, 141843766528, 141171880320, 140494942336, 139812952576, 139125911040, 138433817728,
  137736672640, 137034475776, 136327227136, 135614926720, 134897574528, 134175170560, 133447714816, 132715207296, 131977648000, 131235036928,
  130487374080, 129734659456, 128976893056, 128214074880, 127446204928, 126673283200, 125895309696, 125112284416, 124324207360, 123531078528,
  122732897920, 121929665536, 121121381376, 120308045440, 119489657728, 118666218240, 117837726976, 117004183936, 116165589120, 115321942528,
  114473244160, 113619494016, 112760692096, 111896838400, 111027932928, 110153975680, 109274966656, 108390905856, 107501793280, 106607628928,
  105708412800, 104804144896, 103894825216, 102980453760, 102061030528, 101136555520, 100207028736, 99272450176, 98332819840, 97388137728,
  96438403840, 95483618176, 94523780736, 93558891520, 92588950528, 91613957760, 90633913216, 89648816896, 88658668800, 87663468928,
  86663217280, 85657913856, 84647558656, 83632151680, 82611692928, 81586182400, 80555620096, 79520006016, 78479340160, 77433622528,
  76382853120, 75327031936, 74266158976, 73200234240, 72129257728, 71053229440, 69972149376, 68886017536, 67794833920, 66698598528,
  65597311360, 64490972416, 63379581696, 62263139200, 61141644928, 60015098880, 58883501056, 57746851456, 56605150080, 55458396928,
  54306592000, 53149735296, 51987826816, 50820866560, 49648854528, 48471790720, 47289675136, 46102507776, 44910288640, 43713017728,
  42510695040, 41303320576, 40090894336, 38873416320, 37650886528, 36423304960, 35190671616, 33952986496, 32710249600, 31462460928,
  30209620480, 28951728256, 27688784256, 26420788480, 25147740928, 23869641600, 22586490496, 21298287616, 20005032960, 18706726528,
  17403368320, 16094958336, 14781496576, 13462983040, 12139417728, 10810800640, 9477131776, 8138411136, 6794638720, 5445814528,
  4091938560, 2733010816, 1369031296, 0]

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
[0, 196035886, 391352412, 585949586, 779827415, 972985906, 1165425066, 1357144902, 1548145420, 1738426625,
  1927988523, 2116831119, 2304954418, 2492358423, 2679043137, 2865008563, 3050254702, 3234781555, 3418589122, 3601677402,
  3784046393, 3965696092, 4146626495, 4326837595, 4506329386, 4685101859, 4863155003, 5040488807, 5217103257, 5392998337,
  5568174032, 5742630324, 5916367194, 6089384623, 6261682590, 6433261075, 6604120056, 6774259511, 6943679418, 7112379755,
  7280360499, 7447621628, 7614163119, 7779984951, 7945087101, 8109469548, 8273132270, 8436075247, 8598298459, 8759801887,
  8920585512, 9080649317, 9239993284, 9398617397, 9556521642, 9713706004, 9870170470, 10025915029, 10180939669, 10335244382,
  10488829159, 10641693993, 10793838878, 10945263810, 11095968785, 11245953803, 11395218862, 11543763964, 11691589112, 11838694309,
  11985079561, 12130744875, 12275690260, 12419915726, 12563421285, 12706206950, 12848272735, 12989618657, 13130244733, 13270150983,
  13409337427, 13547804086, 13685550985, 13822578147, 13958885599, 14094473367, 14229341480, 14363489967, 14496918859, 14629628187,
  14761617984, 14892888284, 15023439121, 15153270530, 15282382548, 15410775211, 15538448557, 15665402623, 15791637449, 15917153073,
  16041949535, 16166026875, 16289385132, 16412024346, 16533944557, 16655145805, 16775628130, 16895391571, 17014436166, 17132761955,
  17250368975, 17367257263, 17483426855, 17598877787, 17713610093, 17827623805, 17940918955, 18053495573, 18165353688, 18276493326,
  18386914511, 18496617266, 18605601611, 18713867564, 18821415140, 18928244351, 19034355206, 19139747711, 19244421869, 19348377679,
  19451615136, 19554134231, 19655934950, 19757017276, 19857381186, 19957026652, 20055953642, 20154162116, 20251652030, 20348423332,
  20444475965, 20539809864, 20634424957, 20728321164, 20821498397, 20913956558, 21005695541, 21096715231, 21187015501, 21276596214,
  21365457220, 21453598359, 21541019456, 21627720322, 21713700753, 21798960529, 21883499412, 21967317181, 22050413634, 22132788587,
  22214441872, 22295373335, 22375582841, 22455070273, 22533835526, 22611878509, 22689199146, 22765797374, 22841673146, 22916826426,
  22991257191, 23064965432, 23137951151, 23210214362, 23281755089, 23352573369, 23422669248, 23492042783, 23560694041, 23628623097,
  23695830036, 23762314952, 23828077947, 23893119131, 23957438622, 24021036544, 24083913029, 24146068215, 24207502247, 24268215275,
  24328207456, 24387478950, 24446029923, 24503860545, 24560970990, 24617361437, 24673032066, 24727983068, 24782214644, 24835726998,
  24888520335, 24940594860, 24991950779, 25042588298, 25092507623, 25141708960, 25190192518, 25237958504, 25285007125, 25331338585,
  25376953084, 25421850820, 25466031987, 25509496777, 25552245377, 25594277971, 25635594736, 25676195846, 25716081469, 25755251766,
  25793706895, 25831447005, 25868472242, 25904782745, 25940378645, 25975260065, 26009427118, 26042879909, 26075618532, 26107643073,
  26138953606, 26169550194, 26199432888, 26228601728, 26257056742, 26284797944, 26311825335, 26338138903, 26363738622, 26388624450,
  26412796328, 26436254183, 26458997923, 26481027439, 26502342604, 26522943272, 26542829278, 26562000435, 26580456536, 26598197352,
  26615222631, 26631532098, 26647125453, 26662002370, 26676162498, 26689605456, 26702330836, 26714338201, 26725627082, 26736196980,
  26746047360, 26755177653, 26763587253, 26771275515, 26778241755, 26784485245, 26790005215, 26794800847, 26798871277, 26802215587,
  26804832806, 26806721906, 26807881797, 26808311326, 26808009270, 26806974334, 26805205143, 26802700237, 26799458066, 26795476978,
  26790755212, 26785290887, 26779081985, 26772126338, 26764421601, 26755965219, 26746759316, 26736806059, 26726107496, 26714665513,
  26702482043, 26689558983, 26675898911, 26661503045, 26646373212, 26630511201, 26613918764, 26596597616, 26578549434, 26559775858,
  26540278491, 26520058853, 26499118472, 26477458838, 26455081403, 26431987582, 26408178752, 26383656204, 26358421238, 26332475118,
  26305819067, 26278454271, 26250381827, 26221602843, 26192118388, 26161929492, 26131037146, 26099442299, 26067145863, 26034148708,
  26000451610, 25966055359, 25930960704, 25895168352, 25858678969, 25821493178, 25783612237, 25745037919, 25705770588, 25665810681,
  25625158473, 25583814197, 25541778158, 25499050497, 25455631309, 25411521374, 25366720688, 25321229199, 25275046808, 25228173365,
  25180608673, 25132352485, 25083404634, 25033764768, 24983432485, 24932407328, 24880688925, 24828276711, 24775170063, 24721368446,
  24666871123, 24611677740, 24555787585, 24499199735, 24441913205, 24383926945, 24325239841, 24265850872, 24205758789, 24144962272,
  24083459930, 24021250299, 23958332014, 23894703459, 23830362938, 23765308676, 23699539077, 23633052334, 23565846152, 23497918564,
  23429267414, 23359890279, 23289784953, 23218948783, 23147379410, 23075073921, 23002029588, 22928243482, 22853712538, 22778433590,
  22702403312, 22625618205, 22548074654, 22469768889, 22390696980, 22310854845, 22230238186, 22148842706, 22066663715, 21983696315,
  21899935387, 21815375577, 21730011278, 21643836621, 21556845446, 21469031291, 21380387365, 21290906610, 21200581470, 21109403971,
  21017365684, 20924457681, 20830670481, 20735993997, 20640417459, 20543929370, 20446517312, 20348167879, 20248866520, 20148597338,
  20047342847, 19945083606, 19841797771, 19737460431, 19632041890, 19526147700, 19419785785, 19312942764, 19205599654, 19097764396,
  18989434109, 18880699489, 18771386236, 18661574635, 18551261675, 18440444302, 18329119422, 18217283896, 18104934543, 17992068136,
  17878675500, 17764759223, 17650315937, 17535342224, 17419834617, 17303789597, 17187197401, 17070060602, 16952375519, 16834138426,
  16715345515, 16595986464, 16476063832, 16355573655, 16234511877, 16112874390, 15990657019, 15867855520, 15744465578, 15620475878,
  15495888893, 15370700085, 15244904835, 15118498444, 14991476129, 14863920797, 14735900827, 14607234879, 14477932566, 14347973609,
  14217352508, 14086079050, 13954132147, 13821506005, 13688289741, 13554382163, 13419777090, 13284468246, 13148449194, 13011713378,
  12874254120, 12736081718, 12597172010, 12457517874, 12317111993, 12175964923, 12034050984, 11891362385, 11747909835, 11603666396,
  11458681261, 11312907571, 11166317070, 11018900753, 10870649343, 10721553343, 10571623862, 10420829990, 10269161446, 10116607688,
  9963157837, 9808823203, 9653569773, 9497385691, 9340258768, 9182210746, 9023212474, 8863198570, 8702209583, 8540219039,
  8377189824, 8213147797, 8048032798, 7881880252, 7714615762, 7546260530, 7376785764, 7206170641, 7034399252, 6861447323,
  6687289376, 6511906515, 6335275105, 6157370646, 5978169414, 5797639099, 5615775663, 5432523776, 5247851609, 5061725604,
  4874110027, 4684966683, 4494255792, 4301933800, 4107955280, 3912270895, 3714839197, 3515588324, 3314456476, 3111376625,
  2906275250, 2699071661, 2489677432, 2277994002, 2063915811, 1847311764, 1628040897, 1405941106, 1180822807, 952463478,
  720591459, 484874971, 244893548, 0]

private def eVec130 : List Nat :=
[0, 8355108, 16685076, 24989685, 33268716, 41521953, 49749182, 57950187, 66124758, 74272684,
  82393756, 90487768, 98554512, 106593785, 114605385, 122589109, 130544759, 138472136, 146371044, 154241287,
  162082673, 169895009, 177678105, 185431772, 193155822, 200850071, 208514333, 216148426, 223752169, 231325383,
  238867888, 246379509, 253860072, 261309401, 268727327, 276113679, 283468288, 290790988, 298081613, 305340001,
  312565988, 319759416, 326920124, 334047957, 341142759, 348204377, 355232658, 362227452, 369188612, 376115989,
  383009439, 389868819, 396693986, 403484801, 410241124, 416962820, 423649753, 430301790, 436918800, 443500651,
  450047218, 456558372, 463033988, 469473945, 475878120, 482246394, 488578648, 494874766, 501134634, 507358139,
  513545169, 519695615, 525809369, 531886325, 537926378, 543929425, 549895365, 555824098, 561715527, 567569556,
  573386089, 579165035, 584906301, 590609798, 596275438, 601903135, 607492804, 613044361, 618557727, 624032819,
  629469561, 634867876, 640227688, 645548924, 650831513, 656075383, 661280466, 666446695, 671574005, 676662331,
  681711611, 686721783, 691692789, 696624570, 701517070, 706370235, 711184010, 715958344, 720693186, 725388489,
  730044203, 734660284, 739236686, 743773367, 748270285, 752727400, 757144673, 761522067, 765859547, 770157076,
  774414624, 778632157, 782809645, 786947060, 791044374, 795101561, 799118596, 803095456, 807032118, 810928561,
  814784766, 818600715, 822376390, 826111777, 829806861, 833461628, 837076068, 840650168, 844183921, 847677318,
  851130353, 854543019, 857915312, 861247229, 864538769, 867789930, 871000713, 874171119, 877301151, 880390813,
  883440110, 886449048, 889417635, 892345879, 895233789, 898081376, 900888651, 903655629, 906382327, 909068761,
  911714952, 914320923, 916886698, 919412304, 921897769, 924343123, 926748399, 929113630, 931438854, 933724107,
  935969429, 938174861, 940340448, 942466232, 944552262, 946598584, 948605248, 950572307, 952499812, 954387819,
  956236382, 958045559, 959815410, 961545993, 963237372, 964889609, 966502767, 968076914, 969612116, 971108441,
  972565958, 973984739, 975364855, 976706380, 978009388, 979273954, 980500154, 981688067, 982837772, 983949347,
  985022874, 986058435, 987056112, 988015989, 988938151, 989822684, 990669674, 991479209, 992251378, 992986268,
  993683971, 994344577, 994968178, 995554866, 996104735, 996617879, 997094392, 997534370, 997937909, 998305105,
  998636057, 998930862, 999189619, 999412427, 999599388, 999750600, 999866165, 999946185, 999990763, 1000000000,
  999974001, 999912868, 999816707, 999685623, 999519719, 999319103, 999083879, 998814156, 998510039, 998171636,
  997799054, 997392403, 996951789, 996477323, 995969113, 995427268, 994851898, 994243115, 993601026, 992925745,
  992217380, 991476045, 990701849, 989894905, 989055324, 988183218, 987278701, 986341884, 985372880, 984371802,
  983338763, 982273876, 981177254, 980049012, 978889262, 977698118, 976475695, 975222105, 973937464, 972621885,
  971275483, 969898371, 968490665, 967052478, 965583926, 964085122, 962556181, 960997218, 959408347, 957789683,
  956141341, 954463435, 952756079, 951019389, 949253479, 947458464, 945634567, 943782010, 941901015, 939991799,
  938054580, 936089574, 934096993, 932077051, 930029957, 927955921, 925855149, 923727848, 921574221, 919394471,
  917188799, 914957404, 912700485, 910418237, 908110855, 905778533, 903421463, 901039834, 898633836, 896203657,
  893749482, 891271495, 888769881, 886244820, 883696494, 881125080, 878530758, 875913702, 873274088, 870612089,
  867927878, 865221625, 862493500, 859743672, 856972306, 854179569, 851365626, 848530638, 845674769, 842798179,
  839901027, 836983471, 834045668, 831087775, 828109945, 825112332, 822095089, 819058365, 816002312, 812927077,
  809832808, 806719652, 803587754, 800437259, 797268308, 794081044, 790875609, 787652141, 784410780, 781151662,
  777874926, 774580706, 771269136, 767940351, 764594482, 761231662, 757852020, 754455685, 751042787, 747613453,
  744167808, 740705980, 737228091, 733734266, 730224627, 726699295, 723158393, 719602038, 716030351, 712443449,
  708841449, 705224467, 701592619, 697946018, 694284779, 690609014, 686918835, 683214352, 679495676, 675762916,
  672016180, 668255575, 664481209, 660693187, 656891614, 653076595, 649248232, 645406629, 641551887, 637684108,
  633803392, 629909838, 626003544, 622084610, 618153132, 614209207, 610252930, 606284397, 602303702, 598310937,
  594306197, 590289574, 586261158, 582221040, 578169311, 574106059, 570031374, 565945343, 561848054, 557739593,
  553620046, 549489498, 545348035, 541195740, 537032696, 532869652, 528706608, 524543564, 520380520, 516217476,
  512054432, 507891388, 503728344, 499565300, 495402256, 491239212, 487076168, 482913124, 478750080, 474587036,
  470423992, 466260948, 462097904, 457934860, 453771816, 449608772, 445445728, 441282684, 437119640, 432956596,
  428793552, 424630508, 420467464, 416304420, 412141376, 407978332, 403815288, 399652244, 395489200, 391326156,
  387163112, 383000068, 378837024, 374673980, 370510936, 366347892, 362184848, 358021804, 353858760, 349695716,
  345532672, 341369628, 337206584, 333043540, 328880496, 324717452, 320554408, 316391364, 312228320, 308065276,
  303902232, 299739188, 295576144, 291413100, 287250056, 283087012, 278923968, 274760924, 270597880, 266434836,
  262271792, 258108748, 253945704, 249782660, 245619616, 241456572, 237293528, 233130484, 228967440, 224804396,
  220641352, 216478308, 212315264, 208152220, 203989176, 199826132, 195663088, 191500044, 187337000, 183173956,
  179010912, 174847868, 170684824, 166521780, 162358736, 158195692, 154032648, 149869604, 145706560, 141543516,
  137380472, 133217428, 129054384, 124891340, 120728296, 116565252, 112402208, 108239164, 104076120, 99913076,
  95750032, 91586988, 87423944, 83260900, 79097855, 74934810, 70771765, 66608720, 62445675, 58282630,
  54119585, 49956540, 45793495, 41630450, 37467405, 33304360, 29141315, 24978270, 20815225, 16652180,
  12489135, 8326090, 4163045, 0]

private def u130 : List Nat :=
[0, 196035887, 391352413, 585949587, 779827416, 972985908, 1165425068, 1357144904, 1548145422, 1738426628,
  1927988526, 2116831122, 2304954421, 2492358426, 2679043141, 2865008567, 3050254706, 3234781559, 3418589127, 3601677407,
  3784046398, 3965696097, 4146626500, 4326837601, 4506329392, 4685101865, 4863155009, 5040488814, 5217103264, 5392998344,
  5568174039, 5742630331, 5916367202, 6089384631, 6261682598, 6433261083, 6604120064, 6774259520, 6943679427, 7112379764,
  7280360508, 7447621637, 7614163129, 7779984961, 7945087111, 8109469558, 8273132280, 8436075258, 8598298470, 8759801898,
  8920585523, 9080649328, 9239993296, 9398617409, 9556521654, 9713706016, 9870170482, 10025915042, 10180939682, 10335244395,
  10488829172, 10641694006, 10793838891, 10945263824, 11095968799, 11245953817, 11395218876, 11543763978, 11691589127, 11838694324,
  11985079576, 12130744890, 12275690275, 12419915741, 12563421301, 12706206966, 12848272751, 12989618673, 13130244749, 13270150999,
  13409337444, 13547804103, 13685551002, 13822578164, 13958885616, 14094473384, 14229341498, 14363489985, 14496918877, 14629628205,
  14761618002, 14892888302, 15023439139, 15153270549, 15282382567, 15410775230, 15538448576, 15665402642, 15791637468, 15917153092,
  16041949555, 16166026895, 16289385152, 16412024366, 16533944577, 16655145825, 16775628150, 16895391592, 17014436187, 17132761976,
  17250368996, 17367257284, 17483426876, 17598877808, 17713610114, 17827623827, 17940918977, 18053495595, 18165353710, 18276493348,
  18386914533, 18496617288, 18605601633, 18713867587, 18821415163, 18928244374, 19034355229, 19139747734, 19244421892, 19348377702,
  19451615159, 19554134254, 19655934974, 19757017300, 19857381210, 19957026676, 20055953666, 20154162140, 20251652054, 20348423356,
  20444475989, 20539809888, 20634424982, 20728321189, 20821498422, 20913956583, 21005695566, 21096715256, 21187015526, 21276596239,
  21365457245, 21453598384, 21541019481, 21627720347, 21713700779, 21798960555, 21883499438, 21967317207, 22050413660, 22132788613,
  22214441898, 22295373361, 22375582867, 22455070299, 22533835552, 22611878535, 22689199172, 22765797401, 22841673173, 22916826453,
  22991257218, 23064965459, 23137951178, 23210214389, 23281755116, 23352573396, 23422669275, 23492042810, 23560694068, 23628623124,
  23695830063, 23762314979, 23828077974, 23893119158, 23957438649, 24021036572, 24083913057, 24146068243, 24207502275, 24268215303,
  24328207484, 24387478978, 24446029951, 24503860573, 24560971018, 24617361465, 24673032094, 24727983096, 24782214672, 24835727026,
  24888520363, 24940594888, 24991950807, 25042588326, 25092507651, 25141708988, 25190192546, 25237958532, 25285007153, 25331338613,
  25376953112, 25421850848, 25466032015, 25509496805, 25552245405, 25594277999, 25635594764, 25676195874, 25716081497, 25755251794,
  25793706923, 25831447033, 25868472270, 25904782773, 25940378673, 25975260093, 26009427146, 26042879937, 26075618560, 26107643101,
  26138953634, 26169550222, 26199432916, 26228601756, 26257056770, 26284797972, 26311825363, 26338138931, 26363738650, 26388624478,
  26412796356, 26436254211, 26458997951, 26481027467, 26502342632, 26522943300, 26542829306, 26562000463, 26580456564, 26598197380,
  26615222659, 26631532126, 26647125481, 26662002398, 26676162526, 26689605484, 26702330864, 26714338229, 26725627110, 26736197008,
  26746047388, 26755177681, 26763587281, 26771275543, 26778241783, 26784485273, 26790005243, 26794800875, 26798871305, 26802215615,
  26804832834, 26806721934, 26807881825, 26808311354, 26808009298, 26806974361, 26805205170, 26802700264, 26799458093, 26795477005,
  26790755239, 26785290914, 26779082012, 26772126365, 26764421628, 26755965246, 26746759343, 26736806086, 26726107523, 26714665540,
  26702482070, 26689559010, 26675898938, 26661503072, 26646373239, 26630511227, 26613918790, 26596597642, 26578549460, 26559775884,
  26540278517, 26520058879, 26499118498, 26477458864, 26455081429, 26431987608, 26408178778, 26383656230, 26358421264, 26332475144,
  26305819093, 26278454296, 26250381852, 26221602868, 26192118413, 26161929517, 26131037171, 26099442324, 26067145888, 26034148733,
  26000451635, 25966055384, 25930960729, 25895168377, 25858678993, 25821493202, 25783612261, 25745037943, 25705770612, 25665810705,
  25625158497, 25583814221, 25541778182, 25499050521, 25455631333, 25411521398, 25366720712, 25321229222, 25275046831, 25228173388,
  25180608696, 25132352508, 25083404657, 25033764791, 24983432508, 24932407351, 24880688948, 24828276734, 24775170085, 24721368468,
  24666871145, 24611677762, 24555787607, 24499199757, 24441913227, 24383926967, 24325239863, 24265850894, 24205758811, 24144962293,
  24083459951, 24021250320, 23958332035, 23894703480, 23830362959, 23765308697, 23699539098, 23633052355, 23565846173, 23497918584,
  23429267434, 23359890299, 23289784973, 23218948803, 23147379430, 23075073941, 23002029608, 22928243502, 22853712558, 22778433609,
  22702403331, 22625618224, 22548074673, 22469768908, 22390696999, 22310854864, 22230238205, 22148842725, 22066663733, 21983696333,
  21899935405, 21815375595, 21730011296, 21643836639, 21556845464, 21469031309, 21380387383, 21290906627, 21200581487, 21109403988,
  21017365701, 20924457698, 20830670498, 20735994014, 20640417476, 20543929387, 20446517328, 20348167895, 20248866536, 20148597354,
  20047342863, 19945083622, 19841797787, 19737460447, 19632041906, 19526147715, 19419785800, 19312942779, 19205599669, 19097764411,
  18989434124, 18880699504, 18771386251, 18661574649, 18551261689, 18440444316, 18329119436, 18217283910, 18104934557, 17992068150,
  17878675514, 17764759237, 17650315950, 17535342237, 17419834630, 17303789610, 17187197414, 17070060615, 16952375532, 16834138439,
  16715345528, 16595986476, 16476063844, 16355573667, 16234511889, 16112874402, 15990657031, 15867855532, 15744465590, 15620475889,
  15495888904, 15370700096, 15244904846, 15118498455, 14991476140, 14863920808, 14735900838, 14607234890, 14477932576, 14347973619,
  14217352518, 14086079060, 13954132157, 13821506015, 13688289751, 13554382173, 13419777099, 13284468255, 13148449203, 13011713387,
  12874254129, 12736081727, 12597172019, 12457517883, 12317112002, 12175964931, 12034050992, 11891362393, 11747909843, 11603666404,
  11458681269, 11312907579, 11166317078, 11018900760, 10870649350, 10721553350, 10571623869, 10420829997, 10269161453, 10116607695,
  9963157844, 9808823210, 9653569779, 9497385697, 9340258774, 9182210752, 9023212480, 8863198576, 8702209589, 8540219045,
  8377189830, 8213147802, 8048032803, 7881880257, 7714615767, 7546260535, 7376785769, 7206170646, 7034399257, 6861447327,
  6687289380, 6511906519, 6335275109, 6157370650, 5978169418, 5797639103, 5615775667, 5432523780, 5247851612, 5061725607,
  4874110030, 4684966686, 4494255795, 4301933803, 4107955283, 3912270898, 3714839199, 3515588326, 3314456478, 3111376627,
  2906275252, 2699071663, 2489677434, 2277994004, 2063915813, 1847311765, 1628040898, 1405941107, 1180822808, 952463479,
  720591460, 484874972, 244893549, 0]

private def c170_out : List Nat :=
[0, 164755839, 328910105, 492462762, 655413774, 817763101, 979510702, 1140656534, 1301200551, 1461142705,
  1620482946, 1779221222, 1937357476, 2094891651, 2251823685, 2408153514, 2563881071, 2719006285, 2873529081, 3027449381,
  3180767104, 3333482163, 3485594468, 3637103924, 3788010432, 3938313888, 4088014182, 4237111199, 4385604819, 4533494915,
  4680781355, 4827463998, 4973542699, 5119017302, 5263887646, 5408153559, 5551814861, 5694871381, 5837322958, 5979169441,
  6120410693, 6261046585, 6401076997, 6540501817, 6679320942, 6817534276, 6955141731, 7092143229, 7228538697, 7364328071,
  7499511294, 7634088317, 7768059096, 7901423597, 8034181789, 8166333651, 8297879166, 8428818325, 8559151123, 8688877563,
  8817997653, 8946511407, 9074418845, 9201719994, 9328414884, 9454503551, 9579986037, 9704862387, 9829132652, 9952796887,
  10075855151, 10198307508, 10320154025, 10441394773, 10562029828, 10682059270, 10801483180, 10920301645, 11038514755, 11156122604,
  11273125286, 11389522901, 11505315549, 11620503337, 11735086372, 11849064763, 11962438621, 12075208059, 12187373192, 12298934138,
  12409891016, 12520243946, 12629993051, 12739138453, 12847680277, 12955618648, 13062953692, 13169685537, 13275814310, 13381340140,
  13486263154, 13590583482, 13694301252, 13797416593, 13899929633, 14001840500, 14103149322, 14203856225, 14303961336, 14403464780,
  14502366682, 14600667164, 14698366348, 14795464355, 14891961302, 14987857307, 15083152484, 15177846949, 15271940822, 15365434218,
  15458327251, 15550620032, 15642312667, 15733405260, 15823897911, 15913790715, 16003083769, 16091777163, 16179870983, 16267365311,
  16354260225, 16440555796, 16526252091, 16611349173, 16695847097, 16779745915, 16863045672, 16945746407, 17027848154, 17109350939,
  17190254783, 17270559699, 17350265696, 17429372777, 17507880935, 17585790157, 17663100422, 17739811700, 17815923953, 17891437135,
  17966351191, 18040666056, 18114381656, 18187497908, 18260014719, 18331931984, 18403249590, 18473967412, 18544085316, 18613603153,
  18682520765, 18750837980, 18818554615, 18885670473, 18952185343, 19018099002, 19083411213, 19148121722, 19212230263, 19275736552,
  19338640291, 19400941164, 19462638839, 19523732965, 19584223174, 19644109079, 19703390272, 19762066327, 19820136796, 19877601210,
  19934459077, 19990709881, 20046353082, 20101388114, 20155814385, 20209631275, 20262838135, 20315434284, 20367419012, 20418791575,
  20469551192, 20519697047, 20569228283, 20618144002, 20666443263, 20714125077, 20761188405, 20807632154, 20853455173, 20898656248,
  20943234095, 20987187356, 21030514588, 21073214252, 21115284701, 21156724157, 21197534050, 21237715793, 21277271140, 21316201998,
  21354509705, 21392195582, 21429260905, 21465706958, 21501535006, 21536746296, 21571342056, 21605323470, 21638691728, 21671448004,
  21703593452, 21735129207, 21766056359, 21796375954, 21826089072, 21855196828, 21883700211, 21911600162, 21938897715, 21965593857,
  21991689584, 22017186015, 22042084049, 22066384541, 22090088354, 22113196389, 22135709471, 22157628406, 22178953980, 22199686960,
  22219828094, 22239378140, 22258337837, 22276707874, 22294488920, 22311681656, 22328286743, 22344304884, 22359736700, 22374582696,
  22388843421, 22402519403, 22415611702, 22428120346, 22440045834, 22451388646, 22462149239, 22472328051, 22481925498, 22490941976,
  22499377858, 22507233461, 22514509117, 22521205135, 22527321802, 22532859383, 22537818121, 22542198199, 22545999816, 22549223147,
  22551868344, 22553935536, 22555424790, 22556336188, 22556669789, 22556425626, 22555603709, 22554204023, 22552226527, 22549671157,
  22546537781, 22542826283, 22538536521, 22533668326, 22528221503, 22522195831, 22515591575, 22508409403, 22500648912, 22492309758,
  22483391479, 22473893583, 22463815640, 22453157097, 22441917370, 22430096404, 22417693549, 22404708121, 22391139404, 22376986647,
  22362249067, 22346925845, 22331016228, 22314519324, 22297434205, 22279759906, 22261495529, 22242640030, 22223192326, 22203151403,
  22182516094, 22161285529, 22139458566, 22117033905, 22094010200, 22070386058, 22046160039, 22021330776, 21995896728, 21969856304,
  21943207858, 21915949692, 21888080182, 21859597515, 21830499819, 21800785160, 21770451744, 21739497615, 21707920446, 21675718160,
  21642888537, 21609429151, 21575337744, 21540611716, 21505248690, 21469245866, 21432600585, 21395310034, 21357371295, 21318781371,
  21279537141, 21239635353, 21199072661, 21157845601, 21115950584, 21073383903, 21030141682, 20986220043, 20941614807, 20896321630,
  20850335998, 20803653210, 20756268370, 20708176375, 20659371896, 20609849366, 20559602962, 20508626650, 20456914007, 20404458284,
  20351252377, 20297288789, 20242559592, 20187056382, 20130770223, 20073691609, 20015810315, 19957115344, 19897594805, 19837235757,
  19776024016, 19713943873, 19650977737, 19587105605, 19522303406, 19457113406, 19391533865, 19325624622, 19259412923, 19192804347,
  19125797091, 19058385066, 18990570697, 18922352125, 18853727470, 18784694831, 18715247901, 18645389131, 18575116560, 18504428207,
  18433322070, 18361791603, 18289830177, 18217444834, 18144642701, 18071403167, 17997719373, 17923607866, 17849061755, 17774083579,
  17698695028, 17622860325, 17546572327, 17469833526, 17392651349, 17315013591, 17236917823, 17158361575, 17079342370, 16999857688,
  16919910084, 16839497008, 16758610707, 16677248525, 16595413050, 16513101594, 16430322076, 16347061115, 16263299723, 16179045840,
  16094296581, 16009142640, 15923409713, 15837178083, 15750444735, 15663206614, 15575460621, 15487203615, 15398432412, 15309143781,
  15219328545, 15128989287, 15038122636, 14946725171, 14854793422, 14762323865, 14669306735, 14575744600, 14481633775, 14386970531,
  14291751055, 14195965022, 14099614987, 14002696981, 13905206945, 13807140766, 13708494264, 13609263191, 13509443227, 13409023053,
  13308005137, 13206384936, 13104157826, 13001319102, 12897863977, 12793875353, 12689421601, 12584321378, 12478584290, 12372190052,
  12265133159, 12157423391, 12049039654, 11939976148, 11830321983, 11719975959, 11608931889, 11497183490, 11384724317, 11271547807,
  11157647275, 11043033010, 10927680842, 10811583641, 10694734082, 10577142710, 10458783837, 10339649663, 10219750887, 10099060561,
  9977627867, 9855405936, 9732366501, 9608500546, 9483798781, 9358251697, 9231870392, 9104623942, 8976502052, 8847494167,
  8717589393, 8586799026, 8455089036, 8322447551, 8188862365, 8054355203, 7918896897, 7782422044, 7644971174, 7506517792,
  7367024762, 7226517921, 7084937085, 6942317653, 6798585203, 6653760909, 6507815950, 6360729473, 6212485536, 6063059831,
  5912426844, 5760567641, 5607458546, 5453075016, 5297393280, 5140380979, 4982034023, 4822297024, 4661138092, 4498523603,
  4334417751, 4168782264, 4001577277, 3832759142, 3662282330, 3490097391, 3316162752, 3140406409, 2962766406, 2783175535,
  2601560070, 2417839085, 2231923879, 2043715566, 1853108194, 1659970191, 1464159996, 1265514738, 1063843808, 858923254,
  650479266, 438176484, 221587280, 0]

private def c171_out : List Nat :=
[0, 163473998, 326351700, 488633079, 650318107, 811406753, 971898984, 1131794765, 1291094057, 1449796820,
  1607903011, 1765412583, 1922325487, 2078641670, 2234361075, 2389483644, 2544009313, 2697938015, 2851269679, 3004004230,
  3156141589, 3307681671, 3458624387, 3608969644, 3758717343, 3907867379, 4056419641, 4204374014, 4351730374, 4498488591,
  4644648529, 4790210043, 4935172980, 5079537179, 5223302469, 5366468688, 5509035684, 5651003315, 5792371451, 5933139971,
  6073308762, 6212877719, 6351846744, 6490215749, 6627984651, 6765153377, 6901721860, 7037690040, 7173057864, 7307825287,
  7441992270, 7575558781, 7708524793, 7840890286, 7972655247, 8103819669, 8234383549, 8364346891, 8493709705, 8622472005,
  8750633813, 8878195155, 9005156062, 9131516570, 9257276720, 9382436557, 9506996131, 9630955496, 9754314709, 9877073832,
  9999232932, 10120792077, 10241751341, 10362110801, 10481870536, 10601030630, 10719591169, 10837552244, 10954913946, 11071676370,
  11187839614, 11303403780, 11418368970, 11532735289, 11646502843, 11759671741, 11872242093, 11984214012, 12095587611, 12206363005,
  12316540310, 12426119643, 12535101123, 12643484869, 12751271002, 12858459642, 12965050910, 13071044927, 13176441815, 13281241696,
  13385444692, 13489050924, 13592060513, 13694473580, 13796290245, 13897510627, 13998134845, 14098163016, 14197595257, 14296431682,
  14394672405, 14492317538, 14589367192, 14685821474, 14781680492, 14876944352, 14971613165, 15065687038, 15159166076, 15252050381,
  15344340050, 15436035179, 15527135858, 15617642174, 15707554213, 15796872057, 15885595783, 15973725464, 16061261168, 16148202957,
  16234550889, 16320305016, 16405465386, 16490032040, 16574005014, 16657384338, 16740170036, 16822362125, 16903960617, 16984965516,
  17065376821, 17145194524, 17224418611, 17303049059, 17381085837, 17458528905, 17535378218, 17611633719, 17687295344, 17762363019,
  17836836661, 17910716177, 17984001466, 18056692414, 18128788898, 18200290786, 18271197933, 18341510183, 18411227368, 18480349309,
  18548875812, 18616806673, 18684141674, 18750880582, 18817023152, 18882569123, 18947518219, 19011870150, 19075624610, 19138781275,
  19201339806, 19263299845, 19324661016, 19385422925, 19445585159, 19505147283, 19564108844, 19622469366, 19680228351, 19737385278,
  19793939601, 19849890748, 19905238122, 19959981098, 20014119022, 20067651210, 20120576947, 20172895484, 20224606039, 20275707791,
  20326199881, 20376081409, 20425351432, 20474008959, 20522052951, 20569482314, 20616295898, 20662492489, 20708070806, 20753029492,
  20797367107, 20841082117, 20884172881, 20926637626, 20968477756, 21009694656, 21050289693, 21090264575, 21129621160, 21168360743,
  21206484601, 21243993967, 21280890082, 21317174168, 21352847430, 21387911054, 21422366182, 21456213964, 21489455533, 21522092001,
  21554124465, 21585553975, 21616381537, 21646608191, 21676235015, 21705262959, 21733692926, 21761525913, 21788762869, 21815404753,
  21841452644, 21866907408, 21891769862, 21916040834, 21939721190, 21962811719, 21985313193, 22007226363, 22028551963, 22049290706,
  22069443317, 22089010502, 22107992917, 22126391198, 22144205994, 22161437934, 22178087688, 22194155846, 22209642883, 22224549317,
  22238875646, 22252622896, 22265791068, 22278380632, 22290392037, 22301825713, 22312682068, 22322961490, 22332664346, 22341790981,
  22350341686, 22358316764, 22365716498, 22372541147, 22378790951, 22384466126, 22389566830, 22394093235, 22398045492, 22401423727,
  22404228044, 22406458487, 22408115113, 22409197956, 22409707027, 22409642311, 22409003771, 22407791343, 22406004940, 22403644409,
  22400709611, 22397200383, 22393116534, 22388457849, 22383224084, 22377415482, 22371032685, 22364075270, 22356542874, 22348435015,
  22339751184, 22330490931, 22320653686, 22310238848, 22299246340, 22287675494, 22275525611, 22262795957, 22249485767, 22235594240,
  22221120543, 22206063905, 22190423421, 22174198148, 22157387106, 22139989383, 22122003921, 22103429623, 22084265461, 22064510256,
  22044163123, 22023222908, 22001688299, 21979557938, 21956830421, 21933504298, 21909578190, 21885050546, 21859919765, 21834184193,
  21807842122, 21780891919, 21753331763, 21725159773, 21696374009, 21666972668, 21636953788, 21606315036, 21575054329, 21543169441,
  21510657943, 21477517570, 21443745720, 21409340011, 21374297642, 21338615951, 21302292122, 21265323236, 21227706295, 21189438179,
  21150515636, 21110935322, 21070693774, 21029787406, 20988212514, 20945965227, 20903041671, 20859437673, 20815148896, 20770170833,
  20724498794, 20678127891, 20631053033, 20583268904, 20534769951, 20485550365, 20435604128, 20384924837, 20333505763, 20281339823,
  20228419546, 20174737029, 20120283899, 20065051252, 20009029617, 19952208809, 19894577875, 19836124973, 19776837216, 19716700482,
  19655699131, 19593815654, 19531030142, 19467318642, 19403221072, 19338735701, 19273860789, 19208656175, 19143149105, 19077245158,
  19010942531, 18944235135, 18877125395, 18809611452, 18741691426, 18673363416, 18604621115, 18535466974, 18465899033, 18395915309,
  18325513801, 18254687963, 18183431166, 18111750453, 18039652949, 17967118044, 17894138879, 17820732002, 17746890520, 17672616973,
  17597933051, 17522802978, 17447219610, 17371185438, 17294707891, 17217774763, 17140383624, 17062532005, 16984217429, 16905437377,
  16826194402, 16746485956, 16666304285, 16585646733, 16504515888, 16422909061, 16340834172, 16258277840, 16175221077, 16091671823,
  16007627194, 15923177882, 15838149584, 15752622583, 15666593865, 15580060373, 15493019010, 15405466634, 15317400060, 15228816058,
  15139705451, 15050070822, 14959908800, 14869215964, 14777988844, 14686223916, 14593911415, 14501053909, 14407647713, 14313689098,
  14219174252, 14124092848, 14028447442, 13932234065, 13835448658, 13738087108, 13640145235, 13541618792, 13442503457, 13342787912,
  13242474625, 13141559053, 13040036572, 12937902477, 12835151982, 12731867987, 12628118864, 12523723270, 12418690811, 12313001203,
  12206648939, 12099643800, 11991964692, 11883605815, 11774656279, 11665014884, 11554675444, 11443631674, 11331877131, 11219405250,
  11106209347, 10992299711, 10877652172, 10762259600, 10646114670, 10529227928, 10411573684, 10293144139, 10173949992, 10053964295,
  9933236230, 9811718928, 9689384122, 9566222796, 9442225660, 9317383205, 9191706529, 9065164708, 8937747447, 8809444191,
  8680244046, 8550158308, 8419152947, 8287216091, 8154335535, 8020533003, 7885779326, 7750009103, 7613262862, 7475514109,
  7336725709, 7196923497, 7056047290, 6914132487, 6771104666, 6626985001, 6481744671, 6335362823, 6187823515, 6039102439,
  5889174082, 5738019508, 5585615042, 5431936141, 5276959034, 5120651362, 4963009035, 4803976665, 4643522362, 4481612502,
  4318211279, 4153280421, 3986780063, 3818666557, 3648894375, 3477414065, 3304184055, 3129132342, 2952196968, 2773310726,
  2592399890, 2409383534, 2224172957, 2036669273, 1846766530, 1654333156, 1459227590, 1261286961, 1060320661, 856104736,
  648365377, 436767225, 220882651, 0]

private def c172_m0 : List Nat :=
[0, 161977577, 323364328, 484160234, 644365274, 803979423, 963002653, 1121434935, 1279276235, 1436526516,
  1593185738, 1749253856, 1904730824, 2059616590, 2213911098, 2367614288, 2520726097, 2673246455, 2825175289, 2976512520,
  3127258063, 3277411830, 3426973724, 3575943644, 3724321482, 3872107124, 4019300447, 4165901321, 4311909609, 4457325164,
  4602147830, 4746377459, 4890013914, 5033057064, 5175506789, 5317362977, 5458625528, 5599294349, 5739369356, 5878850472,
  6017737628, 6156030760, 6293729813, 6430834739, 6567345495, 6703262047, 6838584365, 6973312427, 7107446217, 7240985725,
  7373930946, 7506281881, 7638038538, 7769200928, 7899769070, 8029742985, 8159122702, 8287908254, 8416099680, 8543697023,
  8670700331, 8797109656, 8922925054, 9048146586, 9172774316, 9296808312, 9420248646, 9543095393, 9665348632, 9787008446,
  9908074919, 10028548140, 10148428201, 10267715195, 10386409220, 10504510376, 10622018765, 10738934491, 10855257660, 10970988384,
  11086126773, 11200672940, 11314626999, 11427989066, 11540759258, 11652937694, 11764524494, 11875519778, 11985923669, 12095736289,
  12204957762, 12313588212, 12421627763, 12529076541, 12635934670, 12742202275, 12847879481, 12952966413, 13057463195, 13161369952,
  13264686806, 13367413880, 13469551296, 13571099175, 13672057637, 13772426800, 13872206781, 13971397696, 14069999658, 14168012780,
  14265437171, 14362272940, 14458520192, 14554179034, 14649249576, 14743731923, 14837626179, 14930932444, 15023650814, 15115781382,
  15207324236, 15298279461, 15388647141, 15478427355, 15567620177, 15656225677, 15744243920, 15831674965, 15918518866, 16004775673,
  16090445429, 16175528171, 16260023932, 16343932738, 16427254608, 16509989556, 16592137588, 16673698705, 16754672901, 16835060164,
  16914860475, 16994073806, 17072700121, 17150739376, 17228191519, 17305056490, 17381334219, 17457024627, 17532127626, 17606643118,
  17680570995, 17753911140, 17826663423, 17898827707, 17970403842, 18041391666, 18111791005, 18181601675, 18250823478, 18319456203,
  18387499626, 18454953510, 18521817603, 18588091640, 18653775340, 18718868406, 18783370527, 18847281375, 18910600605, 18973327854,
  19035462741, 19097004867, 19157953814, 19218309142, 19278070394, 19337237089, 19395808725, 19453784776, 19511164692, 19567947897,
  19624133791, 19679721744, 19734711100, 19789101171, 19842891239, 19896080553, 19948668327, 20000653739, 20052035928, 20102813993,
  20152986989, 20202553925, 20251513760, 20299865402, 20347607701, 20394739444, 20441259352, 20487166071, 20532458164, 20577134102,
  20621192248, 20664630838, 20707451239, 20749654800, 20791242854, 20832216714, 20872578033, 20912328615, 20951469703, 20990002523,
  21027928258, 21065248098, 21101963216, 21138074767, 21173583888, 21208491673, 21242799223, 21276507622, 21309617937, 21342131216,
  21374048462, 21405370636, 21436098733, 21466233783, 21495776691, 21524728317, 21553089612, 21580861482, 21608044841, 21634640725,
  21660649956, 21686073309, 21710911569, 21735165560, 21758836031, 21781923711, 21804429311, 21826353524, 21847697024, 21868460495,
  21888644604, 21908249967, 21927277183, 21945726861, 21963599592, 21980896009, 21997616663, 22013761993, 22029332480, 22044328586,
  22058751297, 22072600581, 22085876873, 22098580587, 22110712117, 22122271837, 22133260101, 22143677241, 22153523570, 22162799344,
  22171504834, 22179640290, 22187205940, 22194201990, 22200628624, 22206485970, 22211774169, 22216493340, 22220643580, 22224224962,
  22227237500, 22229681222, 22231556133, 22232862214, 22233599423, 22233767693, 22233366933, 22232397028, 22230857797, 22228749075,
  22226070671, 22222822369, 22219003926, 22214615073, 22209656025, 22204127393, 22198028729, 22191359646, 22184119639, 22176308174,
  22167924778, 22158968858, 22149439791, 22139337474, 22128661219, 22117410303, 22105583973, 22093181441, 22080201887, 22066644457,
  22052508360, 22037792671, 22022496428, 22006618632, 21990158352, 21973114511, 21955485995, 21937271758, 21918470603, 21899081626,
  21879103657, 21858535366, 21837375381, 21815622282, 21793274603, 21770330951, 21746789760, 21722649415, 21697908249, 21672564540,
  21646616642, 21620062721, 21592900886, 21565129183, 21536745799, 21507748759, 21478135722, 21447904594, 21417053140, 21385578922,
  21353479667, 21320752765, 21287395826, 21253406042, 21218780745, 21183517114, 21147612223, 21111063072, 21073866535, 21036019357,
  20997518192, 20958359575, 20918539919, 20878055519, 20836902505, 20795077004, 20752574844, 20709391693, 20665523047, 20620964221,
  20575710334, 20529756302, 20483096817, 20435726337, 20387639065, 20338828996, 20289289740, 20239014586, 20187996470, 20136227940,
  20083701118, 20030407655, 19976338677, 19921484745, 19865835709, 19809380656, 19752107789, 19694004271, 19635056039, 19575247519,
  19514561278, 19452977498, 19390472338, 19327582813, 19264307219, 19200643824, 19136590888, 19072208250, 19007523156, 18942441184,
  18876960532, 18811075112, 18744787348, 18678095381, 18610997330, 18543491296, 18475570971, 18407238806, 18338492840, 18269331091,
  18199751558, 18129747696, 18059312875, 17988454137, 17917178609, 17845465680, 17773308491, 17700723589, 17627704083, 17554252512,
  17480390565, 17406082467, 17331321074, 17256108878, 17180453306, 17104342153, 17027772989, 16950743346, 16873250746, 16795292669,
  16716871670, 16637985199, 16558625503, 16478789926, 16398481056, 16317696204, 16236443291, 16154708934, 16072474147, 15989746868,
  15906524214, 15822896877, 15738690554, 15653985529, 15568778786, 15483067270, 15396847882, 15310117481, 15222872882, 15135110856,
  15046822224, 14958009571, 14868669525, 14778798665, 14688393520, 14597450568, 14505960042, 14413924511, 14321340291, 14228203651,
  14134510780, 14040251351, 13945427920, 13850036519, 13754073087, 13657533512, 13560413615, 13462709147, 13364415788, 13265522219,
  13166030908, 13065937312, 12965236807, 12863924688, 12761996168, 12659534148, 12556607001, 12453033382, 12348822899, 12243955266,
  12138424977, 12032241813, 11925384680, 11817847778, 11709720217, 11600900798, 11491383333, 11381161539, 11270228971, 11158579066,
  11046205138, 10933117478, 10819291915, 10704721318, 10589398363, 10473333596, 10356501328, 10238893759, 10120521588, 10001357866,
  9881451777, 9760756451, 9639243621, 9516904270, 9393729109, 9269708630, 9144853930, 9019134085, 8892538800, 8765057520,
  8636679350, 8507415587, 8377232202, 8246117322, 8114058741, 7981078184, 7847146482, 7712198234, 7576273968, 7439347191,
  7301380766, 7162400530, 7022346299, 6881253471, 6739047626, 6595749937, 6451331583, 6305771710, 6159054377, 6011155276,
  5862048894, 5711716295, 5560133804, 5407276879, 5253121748, 5097636051, 4940815699, 4782605304, 4622972977, 4461885092,
  4299305845, 4135196962, 3969518579, 3802227048, 3633276841, 3462618507, 3290210473, 3115980735, 2939867337, 2761803071,
  2581714211, 2399519831, 2215131230, 2028449521, 1839368753, 1647757355, 1453473764, 1256355110, 1056210785, 852816835,
  645899452, 435123275, 220060676, 0]

private def c172_out : List Nat :=
[0, 161976147, 323361474, 484155962, 644359589, 803972331, 962994161, 1121425048, 1279264959, 1436513857,
  1593171702, 1749238450, 1904714053, 2059598460, 2213891616, 2367593460, 2520703929, 2673222953, 2825150459, 2976486368,
  3127230596, 3277383054, 3426943646, 3575912270, 3724288819, 3872073177, 4019265223, 4165864827, 4311871851, 4457286148,
  4602107563, 4746335948, 4889971165, 5033013084, 5175461584, 5317316553, 5458577892, 5599245508, 5739319317, 5878799242,
  6017685213, 6155977167, 6293675049, 6430778810, 6567288409, 6703203810, 6838524984, 6973251909, 7107384569, 7240922953,
  7373867057, 7506216882, 7637972435, 7769133729, 7899700781, 8029673614, 8159052256, 8287836740, 8416027104, 8543623392,
  8670625652, 8797033936, 8922848300, 9048068805, 9172695515, 9296728498, 9420167826, 9543013575, 9665265823, 9786924652,
  9907990148, 10028462399, 10148341496, 10267627534, 10386320610, 10504420824, 10621928278, 10738843076, 10855165324, 10970895134,
  11086032617, 11200577885, 11314531052, 11427892234, 11540661548, 11652839113, 11764425048, 11875419475, 11985822516, 12095634294,
  12204854932, 12313484554, 12421523284, 12528971247, 12635828569, 12742095374, 12847771787, 12952857933, 13057353937, 13161259922,
  13264576012, 13367302329, 13469438995, 13570986131, 13671943857, 13772312291, 13872091550, 13971281750, 14069883005, 14167895426,
  14265319124, 14362154207, 14458400780, 14554058950, 14649128827, 14743610516, 14837504122, 14930809743, 15023527476, 15115657414,
  15207199646, 15298154256, 15388521328, 15478300940, 15567493168, 15656098081, 15744115743, 15831546214, 15918389548, 16004645795,
  16090314998, 16175397195, 16259892417, 16343800691, 16427122036, 16509856466, 16592003987, 16673564600, 16754538299, 16834925072,
  16914724900, 16993937754, 17072563599, 17150602392, 17228054080, 17304918602, 17381195889, 17456885862, 17531988433, 17606503504,
  17680430967, 17753770704, 17826522586, 17898686475, 17970262222, 18041249665, 18111648630, 18181458933, 18250680375, 18319312746,
  18387355822, 18454809365, 18521673124, 18587946834, 18653630213, 18718722965, 18783224779, 18847135326, 18910454262, 18973181223,
  19035315829, 19096857681, 19157806360, 19218161427, 19277922424, 19337088871, 19395660265, 19453636081, 19511015768, 19567798751,
  19623984429, 19679572173, 19734561326, 19788951201, 19842741079, 19895930209, 19948517806, 20000503047, 20051885072, 20102662979,
  20152835823, 20202402613, 20251362309, 20299713818, 20347455990, 20394587613, 20441107407, 20487014018, 20532306009, 20576981851,
  20621039908, 20664478415, 20707298739, 20749502230, 20791090219, 20832064020, 20872425287, 20912175823, 20951316871, 20989849656,
  21027775362, 21065095179, 21101810280, 21137921819, 21173430934, 21208338718, 21242646274, 21276354685, 21309465017, 21341978318,
  21373895592, 21405217799, 21435945934, 21466081028, 21495623986, 21524575667, 21552937023, 21580708959, 21607892389, 21634488349,
  21660497661, 21685921100, 21710759452, 21735013540, 21758684113, 21781771900, 21804277612, 21826201942, 21847545564, 21868309162,
  21888493403, 21908098903, 21927126261, 21945576086, 21963448969, 21980745542, 21997466358, 22013611854, 22029182511, 22044178792,
  22058601683, 22072451152, 22085727633, 22098431541, 22110563269, 22122123192, 22133111663, 22143529015, 22153375560, 22162651555,
  22171357270, 22179492955, 22187058838, 22194055125, 22200482002, 22206339595, 22211628045, 22216347471, 22220497970, 22224079616,
  22227092421, 22229536415, 22231411601, 22232717962, 22233455454, 22233624011, 22233223543, 22232253933, 22230715001, 22228606582,
  22225928485, 22222680494, 22218862366, 22214473832, 22209515107, 22203986801, 22197888468, 22191219719, 22183980049, 22176168926,
  22167785875, 22158830304, 22149301589, 22139199628, 22128523732, 22117273179, 22105447215, 22093045054, 22080065874, 22066508821,
  22052373105, 22037657800, 22022361945, 22006484540, 21990024654, 21972981211, 21955353096, 21937139263, 21918338516, 21898949950,
  21878972395, 21858404522, 21837244958, 21815492283, 21793145031, 21770201809, 21746661052, 21722521144, 21697780417, 21672437151,
  21646489699, 21619936228, 21592774845, 21565003598, 21536620672, 21507624094, 21478011521, 21447780860, 21416929876, 21385456131,
  21353357352, 21320630928, 21287274471, 21253285172, 21218660362, 21183397221, 21147492823, 21110944167, 21073748128, 21035901451,
  20997400790, 20958242680, 20918423533, 20877939646, 20836787147, 20794962164, 20752460525, 20709277897, 20665409776, 20620851478,
  20575598122, 20529644624, 20482985675, 20435615734, 20387529003, 20338719477, 20289180768, 20238906163, 20187888598, 20136120622,
  20083594356, 20030301452, 19976233035, 19921379666, 19865731195, 19809276710, 19752004413, 19693901468, 19634953811, 19575145869,
  19514460208, 19452877010, 19390372434, 19327483494, 19264208484, 19200545673, 19136493321, 19072111267, 19007426757, 18942345370,
  18876865303, 18810980467, 18744693287, 18678001904, 18610904438, 18543398988, 18475479247, 18407147666, 18338402284, 18269241120,
  18199662172, 18129658894, 18059224657, 17988366503, 17917091559, 17845379214, 17773222609, 17700638291, 17627619369, 17554168382,
  17480307019, 17405999505, 17331238696, 17256027084, 17180372096, 17104261527, 17027692947, 16950663888, 16873171872, 16795214379,
  16716793964, 16637908077, 16558548965, 16478713972, 16398405686, 16317621419, 16236369090, 16154635318, 16072401115, 15989674421,
  15906452351, 15822825599, 15738619861, 15653915420, 15568709261, 15482998329, 15396779525, 15310049708, 15222805693, 15135044251,
  15046756203, 14957944134, 14868604672, 14778734396, 14688329836, 14597387468, 14505897526, 14413862580, 14321278944, 14228142889,
  14134450602, 14040191758, 13945368912, 13849978095, 13754015248, 13657476258, 13560356945, 13462653061, 13364360286, 13265467301,
  13165976574, 13065883562, 12965183641, 12863872106, 12761944170, 12659482734, 12556556171, 12452983137, 12348773238, 12243906189,
  12138376485, 12032193906, 11925337357, 11817801039, 11709674063, 11600855228, 11491338347, 11381117137, 11270185153, 11158535832,
  11046162489, 10933075413, 10819250434, 10704680422, 10589358051, 10473293868, 10356462184, 10238855199, 10120483612, 10001320475,
  9881414970, 9760720228, 9639207982, 9516869216, 9393694640, 9269674745, 9144820629, 9019101368, 8892506667, 8765025971,
  8636648386, 8507385208, 8377202407, 8246088111, 8114030114, 7981050141, 7847119024, 7712171360, 7576247678, 7439321485,
  7301355644, 7162375992, 7022322345, 6881230102, 6739024841, 6595727736, 6451309966, 6305750678, 6159033929, 6011135413,
  5862029615, 5711697600, 5560115693, 5407259352, 5253104805, 5097619692, 4940799924, 4782590114, 4622958371, 4461871071,
  4299292408, 4135184110, 3969506311, 3802215364, 3633265741, 3462607991, 3290200541, 3115971387, 2939858573, 2761794891,
  2581706615, 2399512819, 2215124802, 2028443677, 1839363494, 1647752680, 1453469673, 1256351604, 1056207863, 852814498,
  645897699, 435122106, 220060091, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 543 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 413 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 96772446 97522620 1000000 tailC_130_1024 413 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 270027767656 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    270027767656 * 750174 ^ 80 ≤ 28 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 28 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 543, (runPrimalTours 543 130 1024 80 (gsInitList180 543)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 543) (b := 130) (epsP := 1024) (s_sub_b := 413) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 96772446) (bp := 97522620) (p := 750174) (q := 1000000)
    (D := 1000000000) (A := 270027767656) (B := 28) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 543 170 44000 7 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 373) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 543 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 372) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 543 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 371) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 543 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 371) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 543 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 543 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 543 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 543 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 543 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 543 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 543 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 543 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 161976136 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 543 W14_D_FIN W14_EPS_172 (runCone 543 w14OuterCone c172_out) = 161976136 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 161976136 D24 (1248693 * 1248693) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 543 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 543 543 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 543 543 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 543, (gsSchedUQ24_180 543 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 543 w14OuterStages = (runPrimalTours 543 172 W14_EPS_172 23 (runPrimalTours 543 171 W14_EPS_172 2 (runPrimalTours 543 170 W14_EPS_172 7 (runPrimalTours 543 130 W14_EPS_PRE 80 (gsInitList180 543))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 543 w14OuterStages = (runPrimalTours 543 172 44000 23 (runPrimalTours 543 171 44000 2 (runPrimalTours 543 170 44000 7 (runPrimalTours 543 130 1024 80 (gsInitList180 543))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 543, (runPrimalTours 543 170 44000 7 (runPrimalTours 543 130 1024 80 (gsInitList180 543))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h_stage0_le r hr
  have h2 : ∀ r ≤ 543, (runPrimalTours 543 171 44000 2 (runPrimalTours 543 170 44000 7 (runPrimalTours 543 130 1024 80 (gsInitList180 543)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 543 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 543) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 543) (le_refl 543)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 543) (le_refl 543)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 161976136 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 543 W14_D_FIN W14_EPS_172
            (runCone 543 w14OuterCone (gsSchedUQ24_180 543 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 543 W14_D_FIN W14_EPS_172 (runCone 543 w14OuterCone c172_out) := hmono_n
      _ = 161976136 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((161976136 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1248693 * 1248693 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
