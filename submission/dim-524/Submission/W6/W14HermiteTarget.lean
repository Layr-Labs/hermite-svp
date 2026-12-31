import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 524` Hermite Multiplier (`gamma = 1058280 / 10000 = 105.828000`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x6 -> 171x1 -> 172x25` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `156424532` (`gamma_exact = 105.827915 <= 105.828000`).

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
def W14_GAMMA_NUM : Nat := 1058280
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 6 W14_EPS_172
  , .primal 171 1 W14_EPS_172
  , .primal 172 25 W14_EPS_172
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
[0, 1321039424, 2637027072, 3947962944, 5253847040, 6554679360, 7850459904, 9141188672, 10426865664, 11707490880,
  12983064320, 14253585984, 15519055872, 16779473984, 18034840320, 19285154880, 20530417664, 21770628672, 23005787904, 24235895360,
  25460951040, 26680954944, 27895907072, 29105807424, 30310656000, 31510452800, 32705197824, 33894891072, 35079532544, 36259122240,
  37433660160, 38603146304, 39767580672, 40926963264, 42081294080, 43230573120, 44374800384, 45513975872, 46648099584, 47777171520,
  48901191680, 50020160064, 51134076672, 52242941504, 53346754560, 54445515840, 55539225344, 56627883072, 57711489024, 58790043200,
  59863545600, 60931996224, 61995395072, 63053742144, 64107037440, 65155280960, 66198472704, 67236612672, 68269700864, 69297737280,
  70320721920, 71338654784, 72351535872, 73359365184, 74362142720, 75359868480, 76352542464, 77340164672, 78322735104, 79300253760,
  80272720640, 81240135744, 82202499072, 83159810624, 84112070400, 85059278400, 86001434624, 86938539072, 87870591744, 88797592640,
  89719541760, 90636439104, 91548284672, 92455078464, 93356820480, 94253510720, 95145149184, 96031735872, 96913270784, 97789753920,
  98661185280, 99527564864, 100388892672, 101245168704, 102096392960, 102942565440, 103783686144, 104619755072, 105450772224, 106276737600,
  107097651200, 107913513024, 108724323072, 109530081344, 110330787840, 111126442560, 111917045504, 112702596672, 113483096064, 114258543680,
  115028939520, 115794283584, 116554575872, 117309816384, 118060005120, 118805142080, 119545227264, 120280260672, 121010242304, 121735172160,
  122455050240, 123169876544, 123879651072, 124584373824, 125284044800, 125978664000, 126668231424, 127352747072, 128032210944, 128706623040,
  129375983360, 130040291904, 130699548672, 131353753664, 132002906880, 132647008320, 133286057984, 133920055872, 134549001984, 135172896320,
  135791738880, 136405529664, 137014268672, 137617955904, 138216591360, 138810175040, 139398706944, 139982187072, 140560615424, 141133992000,
  141702316800, 142265589824, 142823811072, 143376980544, 143925098240, 144468164160, 145006178304, 145539140672, 146067051264, 146589910080,
  147107717120, 147620472384, 148128175872, 148630827584, 149128427520, 149620975680, 150108472064, 150590916672, 151068309504, 151540650560,
  152007939840, 152470177344, 152927363072, 153379497024, 153826579200, 154268609600, 154705588224, 155137515072, 155564390144, 155986213440,
  156402984960, 156814704704, 157221372672, 157622988864, 158019553280, 158411065920, 158797526784, 159178935872, 159555293184, 159926598720,
  160292852480, 160654054464, 161010204672, 161361303104, 161707349760, 162048344640, 162384287744, 162715179072, 163041018624, 163361806400,
  163677542400, 163988226624, 164293859072, 164594439744, 164889968640, 165180445760, 165465871104, 165746244672, 166021566464, 166291836480,
  166557054720, 166817221184, 167072335872, 167322398784, 167567409920, 167807369280, 168042276864, 168272132672, 168496936704, 168716688960,
  168931389440, 169141038144, 169345635072, 169545180224, 169739673600, 169929115200, 170113505024, 170292843072, 170467129344, 170636363840,
  170800546560, 170959677504, 171113756672, 171262784064, 171406759680, 171545683520, 171679555584, 171808375872, 171932144384, 172050861120,
  172164526080, 172273139264, 172376700672, 172475210304, 172568668160, 172657074240, 172740428544, 172818731072, 172891981824, 172960180800,
  173023328000, 173081423424, 173134467072, 173182458944, 173225399040, 173263287360, 173296123904, 173323908672, 173346641664, 173364322880,
  173376952320, 173384529984, 173387055872, 173384529984, 173376952320, 173364322880, 173346641664, 173323908672, 173296123904, 173263287360,
  173225399040, 173182458944, 173134467072, 173081423424, 173023328000, 172960180800, 172891981824, 172818731072, 172740428544, 172657074240,
  172568668160, 172475210304, 172376700672, 172273139264, 172164526080, 172050861120, 171932144384, 171808375872, 171679555584, 171545683520,
  171406759680, 171262784064, 171113756672, 170959677504, 170800546560, 170636363840, 170467129344, 170292843072, 170113505024, 169929115200,
  169739673600, 169545180224, 169345635072, 169141038144, 168931389440, 168716688960, 168496936704, 168272132672, 168042276864, 167807369280,
  167567409920, 167322398784, 167072335872, 166817221184, 166557054720, 166291836480, 166021566464, 165746244672, 165465871104, 165180445760,
  164889968640, 164594439744, 164293859072, 163988226624, 163677542400, 163361806400, 163041018624, 162715179072, 162384287744, 162048344640,
  161707349760, 161361303104, 161010204672, 160654054464, 160292852480, 159926598720, 159555293184, 159178935872, 158797526784, 158411065920,
  158019553280, 157622988864, 157221372672, 156814704704, 156402984960, 155986213440, 155564390144, 155137515072, 154705588224, 154268609600,
  153826579200, 153379497024, 152927363072, 152470177344, 152007939840, 151540650560, 151068309504, 150590916672, 150108472064, 149620975680,
  149128427520, 148630827584, 148128175872, 147620472384, 147107717120, 146589910080, 146067051264, 145539140672, 145006178304, 144468164160,
  143925098240, 143376980544, 142823811072, 142265589824, 141702316800, 141133992000, 140560615424, 139982187072, 139398706944, 138810175040,
  138216591360, 137617955904, 137014268672, 136405529664, 135791738880, 135172896320, 134549001984, 133920055872, 133286057984, 132647008320,
  132002906880, 131353753664, 130699548672, 130040291904, 129375983360, 128706623040, 128032210944, 127352747072, 126668231424, 125978664000,
  125284044800, 124584373824, 123879651072, 123169876544, 122455050240, 121735172160, 121010242304, 120280260672, 119545227264, 118805142080,
  118060005120, 117309816384, 116554575872, 115794283584, 115028939520, 114258543680, 113483096064, 112702596672, 111917045504, 111126442560,
  110330787840, 109530081344, 108724323072, 107913513024, 107097651200, 106276737600, 105450772224, 104619755072, 103783686144, 102942565440,
  102096392960, 101245168704, 100388892672, 99527564864, 98661185280, 97789753920, 96913270784, 96031735872, 95145149184, 94253510720,
  93356820480, 92455078464, 91548284672, 90636439104, 89719541760, 88797592640, 87870591744, 86938539072, 86001434624, 85059278400,
  84112070400, 83159810624, 82202499072, 81240135744, 80272720640, 79300253760, 78322735104, 77340164672, 76352542464, 75359868480,
  74362142720, 73359365184, 72351535872, 71338654784, 70320721920, 69297737280, 68269700864, 67236612672, 66198472704, 65155280960,
  64107037440, 63053742144, 61995395072, 60931996224, 59863545600, 58790043200, 57711489024, 56627883072, 55539225344, 54445515840,
  53346754560, 52242941504, 51134076672, 50020160064, 48901191680, 47777171520, 46648099584, 45513975872, 44374800384, 43230573120,
  42081294080, 40926963264, 39767580672, 38603146304, 37433660160, 36259122240, 35079532544, 33894891072, 32705197824, 31510452800,
  30310656000, 29105807424, 27895907072, 26680954944, 25460951040, 24235895360, 23005787904, 21770628672, 20530417664, 19285154880,
  18034840320, 16779473984, 15519055872, 14253585984, 12983064320, 11707490880, 10426865664, 9141188672, 7850459904, 6554679360,
  5253847040, 3947962944, 2637027072, 1321039424, 0]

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
[0, 189242422, 377765551, 565569384, 752653914, 939019135, 1124665038, 1309591612, 1493798846, 1677286726,
  1860055237, 2042104362, 2223434084, 2404044384, 2583935243, 2763106640, 2941558555, 3119290966, 3296303851, 3472597188,
  3648170955, 3823025129, 3997159688, 4170574610, 4343269872, 4515245452, 4686501329, 4857037481, 5026853889, 5195950532,
  5364327390, 5531984445, 5698921680, 5865139077, 6030636621, 6195414296, 6359472088, 6522809984, 6685427973, 6847326044,
  7008504187, 7168962394, 7328700658, 7487718973, 7646017335, 7803595741, 7960454189, 8116592678, 8272011210, 8426709788,
  8580688415, 8733947097, 8886485841, 9038304656, 9189403552, 9339782541, 9489441636, 9638380851, 9786600203, 9934099710,
  10080879390, 10226939264, 10372279354, 10516899683, 10660800275, 10803981157, 10946442355, 11088183898, 11229205815, 11369508137,
  11509090896, 11647954124, 11786097854, 11923522121, 12060226960, 12196212408, 12331478501, 12466025277, 12599852774, 12732961030,
  12865350084, 12997019976, 13127970746, 13258202433, 13387715077, 13516508718, 13644583396, 13771939151, 13898576022, 14024494048,
  14149693267, 14274173717, 14397935435, 14520978457, 14643302819, 14764908555, 14885795697, 15005964278, 15125414327, 15244145872,
  15362158940, 15479453556, 15596029742, 15711887518, 15827026901, 15941447907, 16055150548, 16168134833, 16280400769, 16391948357,
  16502777597, 16612888484, 16722281009, 16830955158, 16938910914, 17046148254, 17152667151, 17258467571, 17363549475, 17467912819,
  17571557552, 17674483615, 17776690945, 17878179468, 17978949105, 18078999768, 18178331359, 18276943773, 18374836893, 18472010593,
  18568464736, 18664199173, 18759213742, 18853508269, 18947082565, 19039936427, 19132069633, 19223481946, 19314173145, 19404143029,
  19493391413, 19581918128, 19669723022, 19756805958, 19843166820, 19928805503, 20013721916, 20097915983, 20181387642, 20264136844,
  20346163554, 20427467750, 20508049421, 20587908570, 20667045211, 20745459368, 20823151078, 20900120387, 20976367352, 21051892040,
  21126694526, 21200774895, 21274133241, 21346769666, 21418684280, 21489877201, 21560348553, 21630098468, 21699127084, 21767434546,
  21835021005, 21901886616, 21968031540, 22033455943, 22098159995, 22162143870, 22225407747, 22287951807, 22349776239, 22410881246,
  22471267030, 22530933797, 22589881752, 22648111101, 22705622050, 22762414805, 22818489572, 22873846560, 22928485977, 22982408028,
  23035612918, 23088100847, 23139872013, 23190926610, 23241264830, 23290886861, 23339792885, 23387983080, 23435457620, 23482216673,
  23528260401, 23573588960, 23618202500, 23662101167, 23705285100, 23747754431, 23789509281, 23830549765, 23870875986, 23910488040,
  23949386011, 23987569974, 24025039992, 24061796116, 24097838386, 24133166830, 24167781462, 24201682283, 24234869281, 24267342430,
  24299101688, 24330146997, 24360478282, 24390095452, 24418998398, 24447186993, 24474661091, 24501420527, 24527465114, 24552794645,
  24577408891, 24601307600, 24624490498, 24646957283, 24668707631, 24689741189, 24710057577, 24729656388, 24748537183, 24766699495,
  24784142823, 24800866633, 24816870356, 24832153386, 24846715078, 24860554748, 24873671669, 24886065069, 24897734132, 24908677992,
  24918895732, 24928386381, 24937148911, 24945182232, 24952485191, 24959056565, 24964895059, 24969999298, 24974367822, 24977999081,
  24980891423, 24983043087, 24984452192, 24985116721, 24985034504, 24984203197, 24982620245, 24980287772, 24977207945, 24973382812,
  24968814259, 24963504220, 24957454590, 24950667948, 24943145512, 24934889109, 24925900528, 24916181521, 24905733803, 24894559051,
  24882658906, 24870034970, 24856688762, 24842621811, 24827835607, 24812331602, 24796111211, 24779175811, 24761526693, 24743165158,
  24724092468, 24704309847, 24683818481, 24662619467, 24640713913, 24618102888, 24594787422, 24570768506, 24546047090, 24520624084,
  24494500359, 24467676691, 24440153870, 24411932645, 24383013723, 24353397770, 24323085410, 24292077899, 24260377011, 24227983111,
  24194896634, 24161117856, 24126647010, 24091484401, 24055630170, 24019084412, 23981847908, 23943920652, 23905302594, 23865993633,
  23825993621, 23785302359, 23743919601, 23701845180, 23659078744, 23615619891, 23571468164, 23526623192, 23481084408, 23434851190,
  23387923004, 23340299111, 23291979158, 23242962434, 23193248015, 23142834915, 23091722085, 23039908411, 22987392873, 22934174220,
  22880251133, 22825622221, 22770286020, 22714241165, 22657486040, 22600018949, 22541838117, 22482941948, 22423328636, 22362995884,
  22301941726, 22240164006, 22177660301, 22114428405, 22050465665, 21985769722, 21920337663, 21854166760, 21787254084, 21719596570,
  21651191052, 21582034204, 21512122527, 21441452406, 21370020071, 21297821592, 21224852888, 21151109659, 21076587609, 21001282048,
  20925188078, 20848300580, 20770614200, 20692123331, 20612822104, 20532704359, 20451763635, 20369993140, 20287385816, 20203934106,
  20119630037, 20034465180, 19948430607, 19861516838, 19773713784, 19685010676, 19595396017, 19504857389, 19413381386, 19320953457,
  19227557705, 19133176644, 19037790833, 18941378428, 18843914518, 18745369407, 18646348647, 18546860162, 18446890571, 18346420891,
  18245459063, 18144002207, 18042141017, 17939701194, 17836763023, 17733323493, 17629379550, 17524928100, 17419966004, 17314490081,
  17208497104, 17101977899, 16994935052, 16887365196, 16779264913, 16670630737, 16561459147, 16451740382, 16341477013, 16230665360,
  16119301697, 16007382216, 15894896595, 15781847393, 15668230646, 15554042298, 15439278241, 15323934300, 15208006231, 15091489719,
  14974373449, 14856659894, 14738344516, 14619422697, 14499889736, 14379740852, 14259058951, 14137912411, 14016119893, 13893691010,
  13770605483, 13646857812, 13522457784, 13397384311, 13271631599, 13145288765, 13018254617, 12890522974, 12762087560, 12632941938,
  12503079552, 12372493724, 12241194752, 12109158474, 11976377768, 11842845318, 11708571678, 11573531169, 11437716000, 11301136880,
  11163766871, 11025655166, 10886754906, 10747037835, 10606494948, 10465116968, 10322894398, 10179838348, 10035917906, 9891122792,
  9745442464, 9598866043, 9451404839, 9303024839, 9153714187, 9003460694, 8852286102, 8700161260, 8547020786, 8392905229,
  8237788115, 8081632330, 7924463734, 7766222166, 7606943050, 7446551990, 7285070188, 7122468852, 6958727159, 6793829200,
  6627750701, 6460466184, 6291956753, 6122198773, 5951167744, 5778839942, 5605183057, 5430193051, 5253814594, 5076015857,
  4896763282, 4716021135, 4533751221, 4349913760, 4164465198, 3977360109, 3788549154, 3597990886, 3405613443, 3211355025,
  3015148604, 2816920659, 2616590500, 2414069701, 2209259701, 2002054940, 1792324323, 1579926886, 1364700525, 1146455656,
  924969757, 699971168, 471128110, 238020118, 0]

private def eVec130 : List Nat :=
[0, 8767842, 17507300, 26218132, 34900096, 43552953, 52176465, 60770397, 69334514, 77868584,
  86372378, 94845666, 103288221, 111699820, 120080239, 128429257, 136746654, 145032214, 153285722, 161506963,
  169695726, 177851802, 185974984, 194065064, 202121841, 210145111, 218134676, 226090337, 234011898, 241899167,
  249751950, 257570059, 265353304, 273101501, 280814466, 288492016, 296133972, 303740157, 311310393, 318844508,
  326342330, 333803689, 341228417, 348616348, 355967319, 363281168, 370557736, 377796864, 384998398, 392162183,
  399288067, 406375902, 413425540, 420436834, 427409642, 434343821, 441239233, 448095738, 454913203, 461691493,
  468430476, 475130023, 481790006, 488410300, 494990779, 501531323, 508031812, 514492128, 520912154, 527291777,
  533630884, 539929366, 546187113, 552404020, 558579982, 564714896, 570808662, 576861181, 582872356, 588842091,
  594770295, 600656874, 606501741, 612304806, 618065985, 623785193, 629462348, 635097370, 640690180, 646240702,
  651748860, 657214581, 662637794, 668018428, 673356417, 678651694, 683904194, 689113855, 694280616, 699404417,
  704485200, 709522911, 714517494, 719468897, 724377069, 729241961, 734063525, 738841715, 743576488, 748267799,
  752915608, 757519876, 762080564, 766597636, 771071058, 775500795, 779886817, 784229092, 788527593, 792782293,
  796993165, 801160185, 805283331, 809362582, 813397917, 817389320, 821336772, 825240258, 829099765, 832915280,
  836686792, 840414290, 844097768, 847737217, 851332632, 854884009, 858391345, 861854639, 865273890, 868649104,
  871980286, 875267445, 878510592, 881709740, 884864906, 887976108, 891043367, 894066705, 897046149, 899981724,
  902873461, 905721392, 908525550, 911285972, 914002694, 916675758, 919305205, 921891079, 924433426, 926932293,
  929387730, 931799788, 934168520, 936493982, 938776229, 941015319, 943211314, 945364273, 947474262, 949541343,
  951565583, 953547051, 955485815, 957381946, 959235516, 961046599, 962815270, 964541605, 966225682, 967867580,
  969467379, 971025160, 972541007, 974015003, 975447233, 976837784, 978186744, 979494200, 980760243, 981984963,
  983168452, 984310803, 985412110, 986472468, 987491972, 988470720, 989408808, 990306336, 991163404, 991980110,
  992756557, 993492847, 994189083, 994845368, 995461806, 996038503, 996575565, 997073099, 997531211, 997950010,
  998329604, 998670103, 998971618, 999234257, 999458134, 999643359, 999790045, 999898304, 999968251, 1000000000,
  999993664, 999949360, 999867202, 999747306, 999589789, 999394768, 999162360, 998892682, 998585854, 998241993,
  997861218, 997443649, 996989405, 996498607, 995971373, 995407825, 994808085, 994172272, 993500508, 992792916,
  992049617, 991270732, 990456386, 989606700, 988721797, 987801801, 986846834, 985857020, 984832483, 983773346,
  982679734, 981551770, 980389578, 979193284, 977963010, 976698883, 975401026, 974069564, 972704623, 971306326,
  969874799, 968410167, 966912554, 965382086, 963818889, 962223086, 960594803, 958934290, 957241795, 955517564,
  953761841, 951974869, 950156887, 948308134, 946428847, 944519261, 942579608, 940610121, 938611028, 936582558,
  934524936, 932438386, 930323132, 928179394, 926007390, 923807339, 921579456, 919323955, 917041049, 914730949,
  912393863, 910030000, 907639565, 905222762, 902779795, 900310865, 897816171, 895295912, 892750284, 890179483,
  887583702, 884963133, 882317967, 879648393, 876954599, 874236771, 871495094, 868729752, 865940926, 863128798,
  860293546, 857435348, 854554381, 851650820, 848724839, 845776610, 842806305, 839814093, 836800142, 833764621,
  830707694, 827629527, 824530282, 821410123, 818269210, 815107702, 811925758, 808723536, 805501190, 802258877,
  798996749, 795714959, 792413659, 789092998, 785753125, 782394188, 779016333, 775619707, 772204454, 768770716,
  765318637, 761848356, 758360015, 754853752, 751329705, 747788010, 744228804, 740652222, 737058396, 733447460,
  729819544, 726174781, 722513299, 718835227, 715140692, 711429822, 707702741, 703959575, 700200448, 696425481,
  692634798, 688828518, 685006762, 681169648, 677317296, 673449822, 669567342, 665669973, 661757827, 657831020,
  653889664, 649933871, 645963751, 641979416, 637980974, 633968534, 629942203, 625902090, 621848298, 617780934,
  613700103, 609605907, 605498450, 601377833, 597244158, 593097525, 588938034, 584765784, 580580873, 576383398,
  572173456, 567951143, 563716554, 559469783, 555210925, 550940072, 546669219, 542398366, 538127513, 533856660,
  529585807, 525314954, 521044101, 516773248, 512502395, 508231542, 503960689, 499689836, 495418983, 491148130,
  486877277, 482606424, 478335571, 474064718, 469793865, 465523012, 461252159, 456981306, 452710453, 448439600,
  444168747, 439897894, 435627041, 431356188, 427085335, 422814482, 418543629, 414272776, 410001923, 405731070,
  401460217, 397189364, 392918511, 388647658, 384376805, 380105952, 375835099, 371564246, 367293393, 363022540,
  358751687, 354480834, 350209981, 345939128, 341668275, 337397422, 333126569, 328855716, 324584863, 320314010,
  316043157, 311772304, 307501451, 303230598, 298959745, 294688892, 290418039, 286147186, 281876333, 277605480,
  273334627, 269063774, 264792921, 260522068, 256251215, 251980362, 247709509, 243438656, 239167803, 234896950,
  230626097, 226355244, 222084391, 217813538, 213542685, 209271832, 205000979, 200730126, 196459273, 192188420,
  187917567, 183646714, 179375861, 175105008, 170834155, 166563302, 162292449, 158021596, 153750743, 149479890,
  145209036, 140938182, 136667328, 132396474, 128125620, 123854766, 119583912, 115313058, 111042204, 106771350,
  102500496, 98229642, 93958788, 89687934, 85417080, 81146226, 76875372, 72604518, 68333664, 64062810,
  59791956, 55521102, 51250248, 46979394, 42708540, 38437686, 34166832, 29895978, 25625124, 21354270,
  17083416, 12812562, 8541708, 4270854, 0]

private def u130 : List Nat :=
[0, 189242423, 377765552, 565569385, 752653915, 939019136, 1124665039, 1309591613, 1493798847, 1677286727,
  1860055238, 2042104363, 2223434085, 2404044385, 2583935244, 2763106641, 2941558556, 3119290967, 3296303852, 3472597189,
  3648170956, 3823025130, 3997159689, 4170574611, 4343269874, 4515245454, 4686501331, 4857037483, 5026853891, 5195950534,
  5364327392, 5531984447, 5698921682, 5865139079, 6030636623, 6195414298, 6359472090, 6522809986, 6685427975, 6847326046,
  7008504189, 7168962396, 7328700660, 7487718975, 7646017337, 7803595743, 7960454191, 8116592680, 8272011212, 8426709790,
  8580688417, 8733947100, 8886485844, 9038304659, 9189403555, 9339782544, 9489441639, 9638380854, 9786600206, 9934099713,
  10080879393, 10226939267, 10372279357, 10516899686, 10660800278, 10803981160, 10946442358, 11088183901, 11229205818, 11369508140,
  11509090899, 11647954127, 11786097857, 11923522124, 12060226963, 12196212411, 12331478504, 12466025280, 12599852777, 12732961033,
  12865350087, 12997019980, 13127970750, 13258202437, 13387715081, 13516508722, 13644583400, 13771939155, 13898576026, 14024494052,
  14149693271, 14274173721, 14397935439, 14520978461, 14643302823, 14764908559, 14885795701, 15005964282, 15125414331, 15244145876,
  15362158944, 15479453560, 15596029746, 15711887522, 15827026905, 15941447911, 16055150552, 16168134837, 16280400773, 16391948361,
  16502777601, 16612888488, 16722281013, 16830955162, 16938910918, 17046148258, 17152667155, 17258467575, 17363549479, 17467912823,
  17571557556, 17674483620, 17776690950, 17878179473, 17978949110, 18078999773, 18178331364, 18276943778, 18374836898, 18472010598,
  18568464741, 18664199178, 18759213747, 18853508274, 18947082570, 19039936432, 19132069638, 19223481951, 19314173150, 19404143034,
  19493391418, 19581918133, 19669723027, 19756805963, 19843166825, 19928805508, 20013721921, 20097915988, 20181387647, 20264136849,
  20346163559, 20427467755, 20508049426, 20587908575, 20667045216, 20745459373, 20823151083, 20900120392, 20976367357, 21051892045,
  21126694531, 21200774900, 21274133246, 21346769671, 21418684285, 21489877206, 21560348558, 21630098473, 21699127089, 21767434551,
  21835021010, 21901886621, 21968031545, 22033455948, 22098160000, 22162143875, 22225407752, 22287951812, 22349776244, 22410881251,
  22471267035, 22530933802, 22589881757, 22648111106, 22705622055, 22762414810, 22818489577, 22873846565, 22928485982, 22982408033,
  23035612923, 23088100852, 23139872018, 23190926615, 23241264835, 23290886866, 23339792890, 23387983085, 23435457625, 23482216678,
  23528260406, 23573588965, 23618202505, 23662101172, 23705285105, 23747754436, 23789509286, 23830549770, 23870875991, 23910488045,
  23949386016, 23987569979, 24025039997, 24061796121, 24097838391, 24133166835, 24167781467, 24201682288, 24234869286, 24267342435,
  24299101693, 24330147002, 24360478287, 24390095457, 24418998403, 24447186998, 24474661096, 24501420532, 24527465119, 24552794650,
  24577408896, 24601307605, 24624490503, 24646957288, 24668707636, 24689741194, 24710057582, 24729656393, 24748537188, 24766699500,
  24784142828, 24800866638, 24816870361, 24832153391, 24846715083, 24860554753, 24873671674, 24886065074, 24897734137, 24908677997,
  24918895737, 24928386386, 24937148916, 24945182237, 24952485196, 24959056570, 24964895064, 24969999303, 24974367827, 24977999086,
  24980891428, 24983043092, 24984452197, 24985116726, 24985034509, 24984203202, 24982620250, 24980287777, 24977207950, 24973382817,
  24968814264, 24963504225, 24957454595, 24950667953, 24943145517, 24934889114, 24925900533, 24916181526, 24905733808, 24894559056,
  24882658911, 24870034975, 24856688767, 24842621816, 24827835612, 24812331607, 24796111216, 24779175816, 24761526698, 24743165163,
  24724092473, 24704309852, 24683818486, 24662619472, 24640713918, 24618102893, 24594787427, 24570768511, 24546047095, 24520624089,
  24494500364, 24467676696, 24440153875, 24411932650, 24383013728, 24353397775, 24323085415, 24292077904, 24260377016, 24227983116,
  24194896639, 24161117861, 24126647015, 24091484406, 24055630175, 24019084417, 23981847913, 23943920657, 23905302599, 23865993638,
  23825993626, 23785302364, 23743919606, 23701845185, 23659078749, 23615619896, 23571468169, 23526623197, 23481084413, 23434851195,
  23387923008, 23340299115, 23291979162, 23242962438, 23193248019, 23142834919, 23091722089, 23039908415, 22987392877, 22934174224,
  22880251137, 22825622225, 22770286024, 22714241169, 22657486044, 22600018953, 22541838121, 22482941952, 22423328640, 22362995888,
  22301941730, 22240164010, 22177660305, 22114428409, 22050465669, 21985769726, 21920337667, 21854166764, 21787254088, 21719596574,
  21651191056, 21582034208, 21512122531, 21441452410, 21370020075, 21297821596, 21224852892, 21151109663, 21076587613, 21001282052,
  20925188082, 20848300584, 20770614204, 20692123335, 20612822108, 20532704363, 20451763639, 20369993144, 20287385820, 20203934110,
  20119630041, 20034465184, 19948430611, 19861516842, 19773713787, 19685010679, 19595396020, 19504857392, 19413381389, 19320953460,
  19227557708, 19133176647, 19037790836, 18941378431, 18843914521, 18745369410, 18646348650, 18546860165, 18446890574, 18346420894,
  18245459066, 18144002210, 18042141020, 17939701197, 17836763026, 17733323496, 17629379553, 17524928103, 17419966007, 17314490084,
  17208497107, 17101977902, 16994935055, 16887365199, 16779264916, 16670630740, 16561459150, 16451740385, 16341477016, 16230665363,
  16119301700, 16007382219, 15894896598, 15781847396, 15668230649, 15554042301, 15439278244, 15323934303, 15208006234, 15091489722,
  14974373452, 14856659896, 14738344518, 14619422699, 14499889738, 14379740854, 14259058953, 14137912413, 14016119895, 13893691012,
  13770605485, 13646857814, 13522457786, 13397384313, 13271631601, 13145288767, 13018254619, 12890522976, 12762087562, 12632941940,
  12503079554, 12372493726, 12241194754, 12109158476, 11976377770, 11842845320, 11708571680, 11573531171, 11437716002, 11301136882,
  11163766873, 11025655168, 10886754908, 10747037837, 10606494950, 10465116970, 10322894400, 10179838350, 10035917908, 9891122794,
  9745442466, 9598866045, 9451404841, 9303024841, 9153714189, 9003460696, 8852286104, 8700161262, 8547020787, 8392905230,
  8237788116, 8081632331, 7924463735, 7766222167, 7606943051, 7446551991, 7285070189, 7122468853, 6958727160, 6793829201,
  6627750702, 6460466185, 6291956754, 6122198774, 5951167745, 5778839943, 5605183058, 5430193052, 5253814595, 5076015858,
  4896763283, 4716021136, 4533751222, 4349913761, 4164465199, 3977360110, 3788549155, 3597990887, 3405613444, 3211355026,
  3015148605, 2816920660, 2616590501, 2414069702, 2209259702, 2002054941, 1792324324, 1579926887, 1364700526, 1146455657,
  924969758, 699971169, 471128111, 238020119, 0]

private def c170_out : List Nat :=
[0, 159598952, 318593426, 476983315, 634768508, 791948889, 948524336, 1104494724, 1259859923, 1414619795,
  1568774198, 1722322983, 1875265995, 2027603072, 2179334045, 2330458735, 2480976957, 2630888515, 2780193224, 2928890908,
  3076981402, 3224464555, 3371340225, 3517608277, 3663268587, 3808321037, 3952765520, 4096601936, 4239830193, 4382450207,
  4524461902, 4665865209, 4806660067, 4946846422, 5086424228, 5225393444, 5363754037, 5501505980, 5638649254, 5775183845,
  5911109745, 6046426952, 6181135471, 6315235313, 6448726496, 6581609041, 6713882975, 6845548332, 6976605148, 7107053467,
  7236893335, 7366124803, 7494747928, 7622762769, 7750169391, 7876967862, 8003158254, 8128740644, 8253715111, 8378081738,
  8501840612, 8624991823, 8747535463, 8869471628, 8990800419, 9111521936, 9231636284, 9351143568, 9470043897, 9588337381,
  9706024133, 9823104267, 9939577899, 10055445147, 10170706130, 10285360968, 10399409782, 10512852695, 10625689831, 10737921314,
  10849547268, 10960567819, 11070983092, 11180793213, 11289998308, 11398598502, 11506593920, 11613984688, 11720770930, 11826952771,
  11932530333, 12037503739, 12141873109, 12245638564, 12348800222, 12451358200, 12553312613, 12654663574, 12755411199, 12855555605,
  12955096907, 13054035218, 13152370648, 13250103302, 13347233284, 13443760693, 13539685624, 13635008173, 13729728430, 13823846482,
  13917362410, 14010276291, 14102588197, 14194298196, 14285406349, 14375912714, 14465817342, 14555120279, 14643821565, 14731921233,
  14819419312, 14906315822, 14992610779, 15078304192, 15163396064, 15247886391, 15331775161, 15415062353, 15497747940, 15579831885,
  15661314143, 15742194661, 15822473376, 15902150216, 15981225099, 16059697934, 16137568619, 16214837042, 16291503081, 16367566603,
  16443027462, 16517885502, 16592140554, 16665792437, 16738840956, 16811285904, 16883127060, 16954364189, 17024997041, 17095025351,
  17164448840, 17233267211, 17301480152, 17369087333, 17436088408, 17502483011, 17568270757, 17633451243, 17698024046, 17761988721,
  17825344802, 17888091801, 17950229205, 18011756478, 18072673057, 18132978354, 18192671753, 18251752607, 18310220241, 18368073948,
  18425312987, 18481936582, 18537943920, 18593334148, 18648106373, 18702259657, 18755793015, 18808705413, 18860995762, 18912662915,
  18963705661, 19014122723, 19063912745, 19113074288, 19161605819, 19209505695, 19256772142, 19303406605, 19349410510, 19394785626,
  19439533874, 19483656606, 19527155156, 19570030816, 19612284882, 19653918633, 19694933330, 19735330214, 19775110482, 19814275339,
  19852825971, 19890763545, 19928089209, 19964804068, 20000909179, 20036405635, 20071294565, 20105576969, 20139253802, 20172326110,
  20204794893, 20236661160, 20267926040, 20298590447, 20328655246, 20358121313, 20386989562, 20415260829, 20442935932, 20470015669,
  20496500819, 20522392142, 20547690407, 20572396365, 20596510716, 20620034141, 20642967332, 20665310962, 20687065744, 20708232311,
  20728811179, 20748802908, 20768208038, 20787027639, 20805261749, 20822910879, 20839975519, 20856456138, 20872353183, 20887667082,
  20902398240, 20916547041, 20930113813, 20943098898, 20955502614, 20967325259, 20978567109, 20989228416, 20999309374, 21008810191,
  21017731052, 21026072119, 21033833531, 21041015365, 21047617712, 21053640640, 21059084193, 21063948389, 21068233223, 21071938664,
  21075064656, 21077611078, 21079577822, 21080964755, 21081771718, 21081998525, 21081644963, 21080711307, 21079198234, 21077105349,
  21074432316, 21071178683, 21067343967, 21062927745, 21057929474, 21052348579, 21046185012, 21039438132, 21032107263, 21024191698,
  21015690695, 21006603478, 20996929236, 20986667224, 20975816559, 20964376321, 20952345553, 20939723364, 20926508719, 20912700542,
  20898297827, 20883299415, 20867704444, 20851511780, 20834720129, 20817328154, 20799334469, 20780737641, 20761536311, 20741728946,
  20721313961, 20700289719, 20678654527, 20656406770, 20633544642, 20610066278, 20585969751, 20561253274, 20535914899, 20509952304,
  20483363420, 20456146034, 20428297727, 20399816247, 20370699001, 20340943619, 20310547308, 20279507416, 20247821136, 20215485556,
  20182497686, 20148854412, 20114552488, 20079588574, 20043959213, 20007660823, 19970689702, 19933041981, 19894713788, 19855700950,
  19815999130, 19775603819, 19734510323, 19692713751, 19650209007, 19606990767, 19563053472, 19518391303, 19472998232, 19426867843,
  19379993392, 19332367781, 19283983518, 19234832681, 19184906872, 19134197161, 19082694047, 19030387311, 18977265961, 18923318113,
  18868530830, 18812889934, 18756379721, 18698982605, 18640678589, 18581443608, 18521820826, 18461808503, 18401466478, 18340821997,
  18279780639, 18218340600, 18156495793, 18094248642, 18031597288, 17968539850, 17905074429, 17841194717, 17776903165, 17712197812,
  17647076677, 17581537758, 17515574509, 17449180301, 17382362176, 17315127261, 17247454945, 17179338369, 17110794080, 17041815187,
  16972404229, 16902582895, 16832315410, 16761594630, 16690423047, 16618808088, 16546737548, 16474208997, 16401219967, 16327767980,
  16253850516, 16179470130, 16104624272, 16029305189, 15953510225, 15877241968, 15800497729, 15723285429, 15645591685, 15567397511,
  15488710845, 15409528804, 15329942081, 15249776372, 15169111960, 15087945830, 15006274927, 14924096152, 14841406364, 14758202378,
  14674480965, 14590232946, 14505460906, 14420161473, 14334331226, 14247966694, 14161064355, 14073614442, 13985619525, 13897075918,
  13807979892, 13718327634, 13628108819, 13537326002, 13445975214, 13354052395, 13261553433, 13168474149, 13074810294, 12980557548,
  12885704592, 12790253894, 12694200911, 12597541019, 12500269513, 12402381606, 12303960199, 12205073665, 12105540659, 12005370789,
  11904543769, 11803054093, 11700911542, 11598095022, 11494598733, 11390511785, 11285732979, 11180256127, 11074074946, 10967182991,
  10859573699, 10751240385, 10642193338, 10532408388, 10421878404, 10310596062, 10198571908, 10085780253, 9972213297, 9857881739,
  9742758630, 9626893154, 9510238441, 9392766224, 9274467486, 9155332938, 9035353072, 8914538985, 8792859753, 8670305081,
  8546864414, 8422526858, 8297303708, 8171160936, 8044086669, 7916068701, 7787128757, 7657237668, 7526330033, 7394446380,
  7261560216, 7127634404, 6992694781, 6856681163, 6719628949, 6581463717, 6442206641, 6301828900, 6160309640, 6017632920,
  5873774432, 5728708663, 5582416677, 5434874799, 5286058487, 5135943969, 4984498885, 4831719146, 4677549365, 4521957651,
  4364910379, 4206371745, 4046303475, 3884665705, 3721414787, 3556505193, 3389887472, 3221520051, 3051330926, 2879258141,
  2705234488, 2529186241, 2351032474, 2170684486, 1988043390, 1803003235, 1615432450, 1425189472, 1232111431, 1036007719,
  836654383, 633777613, 427042049, 216020063, 0]

private def c171_out : List Nat :=
[0, 158586551, 316573224, 473959917, 630746526, 786932940, 942519044, 1097504717, 1251889832, 1405674257,
  1558857854, 1711440477, 1863421974, 2014802184, 2165580940, 2315758065, 2465333373, 2614306688, 2762677843, 2910446682,
  3057613061, 3204176846, 3350137910, 3495496135, 3640251412, 3784403639, 3927952723, 4070898578, 4213241125, 4354980294,
  4496116021, 4636648250, 4776576932, 4915902024, 5054623491, 5192741303, 5330255437, 5467165877, 5603472611, 5739175635,
  5874274950, 6008770563, 6142662488, 6275950743, 6408635352, 6540716344, 6672193752, 6803067616, 6933337978, 7063004886,
  7192068392, 7320528552, 7448385426, 7575639078, 7702289577, 7828336993, 7953781402, 8078622883, 8202861517, 8326497391,
  8449530592, 8571961212, 8693789343, 8815015085, 8935638537, 9055659800, 9175078978, 9293896176, 9412111501, 9529725064,
  9646736975, 9763147348, 9878956296, 9994163935, 10108770381, 10222775752, 10336180167, 10448983745, 10561186606, 10672788870,
  10783790658, 10894192091, 11003993290, 11113194376, 11221795469, 11329796690, 11437198159, 11543999994, 11650202315, 11755805239,
  11860808883, 11965213362, 12069018789, 12172225278, 12274832939, 12376841882, 12478252214, 12579064043, 12679277481, 12778892636,
  12877909614, 12976328519, 13074149449, 13171372501, 13267997768, 13364025338, 13459455299, 13554287734, 13648522723, 13742160341,
  13835200657, 13927643736, 14019489637, 14110738416, 14201390122, 14291444799, 14380902485, 14469763213, 14558027009, 14645693893,
  14732763879, 14819236974, 14905113179, 14990392490, 15075074895, 15159160374, 15242648899, 15325540433, 15407834933, 15489532346,
  15570632611, 15651135656, 15731041402, 15810349759, 15889060628, 15967173899, 16044689452, 16121607156, 16197926872, 16273648445,
  16348771712, 16423296495, 16497222605, 16570549841, 16643277986, 16715406812, 16786936076, 16857865520, 16928194872, 16997923845,
  17067052134, 17135579420, 17203505366, 17270829617, 17337551800, 17403671523, 17469188376, 17534101927, 17598411725, 17662117297,
  17725218148, 17787713758, 17849603584, 17910887057, 17971563581, 18031632533, 18091093262, 18149945085, 18208187288, 18265819125,
  18322839814, 18379248537, 18435044435, 18490226610, 18544794118, 18598745970, 18652081126, 18704798493, 18756896921, 18808375195,
  18859232033, 18909466077, 18959075886, 19008059923, 19056416545, 19104143976, 19151243628, 19197716894, 19243565509, 19288791358,
  19333395761, 19377380021, 19420745398, 19463493158, 19505624548, 19547140799, 19588043122, 19628332685, 19668010662, 19707078210,
  19745536468, 19783386555, 19820629547, 19857266473, 19893298399, 19928726425, 19963551525, 19997774627, 20031396750, 20064418867,
  20096841961, 20128667134, 20159895274, 20190527221, 20220563826, 20250005977, 20278854487, 20307110149, 20334773736, 20361846004,
  20388327689, 20414219537, 20439522276, 20464236583, 20488363117, 20511902547, 20534855523, 20557222737, 20579004799, 20600202205,
  20620815493, 20640845183, 20660292321, 20679156927, 20697439492, 20715140486, 20732260358, 20748799536, 20764758428, 20780137420,
  20794936877, 20809157109, 20822798439, 20835861168, 20848345576, 20860251920, 20871580435, 20882331298, 20892504701, 20902100811,
  20911119774, 20919561713, 20927426688, 20934714775, 20941426027, 20947560471, 20953118112, 20958098929, 20962502876, 20966329884,
  20969579816, 20972252551, 20974347943, 20975865819, 20976805979, 20977168197, 20976952733, 20976160245, 20974790327, 20972842632,
  20970316695, 20967212023, 20963528182, 20959264618, 20954420745, 20948996503, 20942991240, 20936404272, 20929234882, 20921482319,
  20913145799, 20904224502, 20894717674, 20884624425, 20873943826, 20862674913, 20850816788, 20838368408, 20825328692, 20811696626,
  20797471045, 20782651079, 20767235588, 20751223274, 20734612794, 20717402758, 20699591728, 20681178341, 20662161061, 20642538299,
  20622308414, 20601469713, 20580020576, 20557959196, 20535283705, 20511992177, 20488082822, 20463553690, 20438402462, 20412627068,
  20386225295, 20359194726, 20331533110, 20303237857, 20274306598, 20244736544, 20214525045, 20183669299, 20152166398, 20120013358,
  20087207070, 20053744294, 20019621698, 19984835831, 19949383119, 19913259870, 19876462225, 19838986322, 19800827998, 19761982930,
  19722446621, 19682214392, 19641281367, 19599642466, 19557292384, 19514225580, 19470436256, 19425918405, 19380665634, 19334671225,
  19287928107, 19240428819, 19192165470, 19143129696, 19093312604, 19042704734, 18991295911, 18939075193, 18886030748, 18832149699,
  18777417935, 18721819826, 18665337872, 18607952175, 18549638792, 18490939339, 18431852085, 18372375290, 18312568793, 18252459840,
  18191954010, 18131049500, 18069740221, 18008028598, 17945912772, 17883390863, 17820460970, 17757116786, 17693360762, 17629190937,
  17564605330, 17499601939, 17434174218, 17368315538, 17302032941, 17235333554, 17168196766, 17100615718, 17032606957, 16964163592,
  16895288162, 16826002356, 16756270399, 16686085147, 16615449092, 16544369661, 16472834649, 16400841626, 16328388124, 16255471665,
  16182089729, 16108244871, 16033934541, 15959150986, 15883891550, 15808158821, 15731950111, 15655273339, 15578115124, 15500456478,
  15422305341, 15343658828, 15264607633, 15184977452, 15104848568, 15024217966, 14943082591, 14861439344, 14779285084, 14696616626,
  14613430741, 14529718251, 14445481739, 14360717834, 14275423115, 14189594112, 14103227301, 14016312917, 13928853528, 13840845449,
  13752284951, 13663168221, 13573484934, 13483237645, 13392422385, 13301035095, 13209071662, 13116527906, 13023399579, 12929682361,
  12835364933, 12740449763, 12644932308, 12548807944, 12452071966, 12354719587, 12256833708, 12158482702, 12059485225, 11959850883,
  11859559391, 11758605244, 11656998222, 11554717231, 11451756470, 11348205051, 11243961773, 11139020449, 11033374796, 10927018369,
  10819944605, 10712146819, 10603635300, 10494385878, 10384391423, 10273644610, 10162155984, 10049899857, 9936868429, 9823072399,
  9708484819, 9593154871, 9477035686, 9360098997, 9242335788, 9123736769, 9004292431, 8884013872, 8762870168, 8640851024,
  8517945885, 8394143857, 8269456236, 8143848992, 8017310253, 7889827813, 7761423397, 7632067837, 7501695730, 7370347606,
  7237996970, 7104606686, 6970202591, 6834724501, 6698207815, 6560578111, 6421856563, 6282014350, 6141030619, 5998889428,
  5855566469, 5711036228, 5565279771, 5418273422, 5269992638, 5120413648, 4969504093, 4817259882, 4663625629, 4508569443,
  4352057700, 4194054594, 4034521853, 3873419612, 3710704223, 3546330157, 3380247964, 3212416071, 3042762474, 2871225217,
  2697737092, 2522224373, 2344606134, 2164793674, 1982688107, 1798183481, 1611148224, 1421440774, 1228898262, 1033330078,
  834512270, 632171028, 425970992, 215484534, 0]

private def c172_m0 : List Nat :=
[0, 156425715, 312259655, 467501723, 622151819, 776209834, 929675653, 1082549155, 1234830209, 1386518678,
  1537614415, 1688117264, 1838027078, 1987343719, 2136067057, 2284196970, 2431733347, 2578676088, 2725025101, 2870780302,
  3015941613, 3160508964, 3304482293, 3447861544, 3590646669, 3732837625, 3874434378, 4015436899, 4155845165, 4295659160,
  4434878874, 4573504302, 4711535445, 4848972311, 4985814912, 5122063265, 5257717393, 5392777324, 5527243091, 5661114733,
  5794392293, 5927075819, 6059165363, 6190660981, 6321562734, 6451870687, 6581584907, 6710705466, 6839232439, 6967165906,
  7094505948, 7221252651, 7347406103, 7472966395, 7597933622, 7722307881, 7846089272, 7969277897, 8091873860, 8213877268,
  8335288231, 8456106861, 8576333270, 8695967572, 8815009883, 8933460320, 9051319002, 9168586048, 9285261580, 9401345720,
  9516838590, 9631740314, 9746051016, 9859770821, 9972899853, 10085438237, 10197386098, 10308743562, 10419510753, 10529687795,
  10639274812, 10748271928, 10856679265, 10964496945, 11071725089, 11178363817, 11284413247, 11389873496, 11494744679, 11599026911,
  11702720303, 11805824966, 11908341008, 12010268534, 12111607651, 12212358469, 12312521093, 12412095627, 12511082171, 12609480821,
  12707291670, 12804514806, 12901150314, 12997198278, 13092658777, 13187531885, 13281817672, 13375516202, 13468627535, 13561151726,
  13653088823, 13744438870, 13835201905, 13925377960, 14014967060, 14103969226, 14192384470, 14280212800, 14367454215, 14454108710,
  14540176273, 14625656885, 14710550518, 14794857136, 14878576695, 14961709143, 15044254420, 15126212456, 15207583172, 15288366479,
  15368562280, 15448170468, 15527190924, 15605623519, 15683468116, 15760724564, 15837392702, 15913472357, 15988963344, 16063865464,
  16138178507, 16211902249, 16285036453, 16357580867, 16429535226, 16500899248, 16571672638, 16641855084, 16711446257, 16780445813,
  16848853389, 16916668604, 16983891059, 17050520335, 17116555994, 17181997577, 17246844604, 17311096573, 17374752958, 17437813208,
  17500276749, 17562142979, 17623411270, 17684080964, 17744151374, 17803621782, 17862491436, 17920759551, 17978425305, 18035487837,
  18091946246, 18147799586, 18203046867, 18257687049, 18311719038, 18365141684, 18417953776, 18470154033, 18521741102, 18572713546,
  18623069835, 18672808334, 18721927277, 18770428032, 18818311948, 18865580357, 18912234573, 18958276250, 19003707190, 19048528637,
  19092741816, 19136347911, 19179348112, 19221743592, 19263535505, 19304724989, 19345313137, 19385301051, 19424689815, 19463480496,
  19501674141, 19539271755, 19576274297, 19612682762, 19648498181, 19683721459, 19718353456, 19752395123, 19785847365, 19818711097,
  19850987354, 19882676959, 19913780686, 19944299321, 19974233688, 20003584535, 20032352592, 20060538570, 20088143161, 20115167040,
  20141610891, 20167475380, 20192761124, 20217468722, 20241598783, 20265151897, 20288128697, 20310529735, 20332355449, 20353606321,
  20374282813, 20394385911, 20413915582, 20432872261, 20451256363, 20469068282, 20486308391, 20502977044, 20519074574, 20534601294,
  20549557460, 20563943342, 20577759190, 20591005233, 20603681676, 20615788705, 20627326446, 20638295041, 20648694608, 20658525244,
  20667787023, 20676479959, 20684604079, 20692159388, 20699145868, 20705563476, 20711412146, 20716691786, 20721402282, 20725543452,
  20729115131, 20732117129, 20734549229, 20736411189, 20737702740, 20738424096, 20738575869, 20738157611, 20737168933, 20735609332,
  20733478274, 20730775285, 20727499773, 20723651114, 20719229206, 20714233359, 20708662852, 20702516931, 20695794810, 20688495667,
  20680618648, 20672162963, 20663127686, 20653511856, 20643314473, 20632534606, 20621171179, 20609223077, 20596689254, 20583568514,
  20569859953, 20555562399, 20540674525, 20525194956, 20509122274, 20492455012, 20475191777, 20457331005, 20438871079, 20419810332,
  20400147042, 20379879564, 20359006064, 20337524649, 20315433367, 20292730404, 20269413786, 20245481171, 20220930465, 20195759434,
  20169965640, 20143546809, 20116500331, 20088823816, 20060514457, 20031569585, 20001986379, 19971761914, 19940893189, 19909377078,
  19877210327, 19844389589, 19810911399, 19776772171, 19741968199, 19706495613, 19670350541, 19633528811, 19596026089, 19557837873,
  19518959477, 19479386020, 19439112419, 19398133365, 19356443317, 19314036477, 19270906840, 19227048017, 19182453296, 19137115613,
  19091027516, 19044181128, 18996568099, 18948179555, 18899006057, 18849037456, 18798262838, 18746670406, 18694247324, 18640979528,
  18586851445, 18531845641, 18475942298, 18419117575, 18361908488, 18304313331, 18246330373, 18187957874, 18129255673, 18070251016,
  18010849482, 17951049268, 17890844285, 17830236958, 17769225428, 17707807815, 17645982218, 17583742330, 17521090602, 17458025073,
  17394543762, 17330644667, 17266321242, 17201566858, 17136388557, 17070793466, 17004760974, 16938284222, 16871379757, 16804040688,
  16736269554, 16668088044, 16599460383, 16530379427, 16460847668, 16390872533, 16320441817, 16249553090, 16178203884, 16106391721,
  16034114081, 15961373519, 15888167485, 15814488226, 15740333086, 15665704653, 15590600239, 15515027763, 15438973844, 15362419494,
  15285372653, 15207830436, 15129883537, 15051357652, 14972333064, 14892806758, 14812775679, 14732236728, 14651186764, 14569622602,
  14487541013, 14404932818, 14321800602, 14238140993, 14153950570, 14069225863, 13983963348, 13898153259, 13811798166, 13724894383,
  13637438181, 13549425747, 13460846756, 13371703763, 13281992799, 13191709805, 13100850668, 13009411208, 12917387177, 12824774255,
  12731561123, 12637750249, 12543337090, 12448317022, 12352685340, 12256437257, 12159655674, 12062408964, 11964515783, 11865985737,
  11766798541, 11666948689, 11566445963, 11465269267, 11363412802, 11260965678, 11157826696, 11053989668, 10949448311, 10844196180,
  10738226712, 10631533222, 10524125999, 10415980873, 10307090714, 10197448196, 10087063866, 9975912035, 9863984903, 9751293169,
  9637809885, 9523584233, 9408569344, 9292736951, 9176078037, 9058583314, 8940243272, 8821069009, 8701029601, 8580114753,
  8458313910, 8335616178, 8212032853, 8087529905, 7962095462, 7835717318, 7708417198, 7580165934, 7450898123, 7320654294,
  7189407954, 7057121966, 6923822167, 6789448373, 6654035983, 6517510575, 6379893323, 6241155406, 6101275971, 5960239075,
  5818020411, 5674594466, 5529942304, 5384040250, 5236863762, 5088389068, 4938583808, 4787443893, 4634913936, 4480962046,
  4325554599, 4168655789, 4010227344, 3850229398, 3688618304, 3525348534, 3360370637, 3193643040, 3025093739, 2854660778,
  2682276949, 2507868526, 2331354583, 2152646419, 1971645147, 1788244817, 1602313856, 1413710702, 1222272486, 1027808598,
  830095086, 628858140, 423762400, 214380238, 0]

private def c172_out : List Nat :=
[0, 156424535, 312257299, 467498197, 622147128, 776203983, 929668648, 1082541000, 1234820910, 1386508240,
  1537602844, 1688104566, 1838013258, 1987328782, 2136051008, 2284179815, 2431715092, 2578656738, 2725004662, 2870758779,
  3015919011, 3160485289, 3304457551, 3447835741, 3590619810, 3732809716, 3874405424, 4015406906, 4155814139, 4295627107,
  4434845799, 4573470211, 4711500344, 4848936206, 4985777808, 5122025168, 5257678309, 5392737259, 5527202051, 5661072724,
  5794349321, 5927031890, 6059120483, 6190615156, 6321515970, 6451822989, 6581536281, 6710655918, 6839181976, 6967114533,
  7094453671, 7221199476, 7347352036, 7472911442, 7597877789, 7722251174, 7846031697, 7969219460, 8091814568, 8213817126,
  8335227246, 8456045039, 8576270616, 8695904093, 8814945585, 8933395209, 9051253084, 9168519330, 9285194068, 9401277419,
  9516769507, 9631670455, 9745980387, 9859699428, 9972827702, 10085365334, 10197312450, 10308669174, 10419435631, 10529611946,
  10639198242, 10748194643, 10856601271, 10964418248, 11071645695, 11178283732, 11284332477, 11389792048, 11494662559, 11598944125,
  11702636858, 11805740867, 11908256261, 12010183146, 12111521628, 12212271816, 12312433817, 12412007734, 12510993667, 12609391712,
  12707201962, 12804424506, 12901059428, 12997106812, 13092566737, 13187439277, 13281724502, 13375422477, 13468533261, 13561056908,
  13652993468, 13744342984, 13835105494, 13925281029, 14014869616, 14103871274, 14192286017, 14280113851, 14367354777, 14454008789,
  14540075875, 14625556016, 14710449184, 14794755343, 14878474449, 14961606450, 15044151286, 15126108887, 15207479174, 15288262058,
  15368457442, 15448065218, 15527085269, 15605517465, 15683361668, 15760617729, 15837285486, 15913364765, 15988855382, 16063757138,
  16138069823, 16211793213, 16284927071, 16357471145, 16429425169, 16500788863, 16571561930, 16641744059, 16711334921, 16780334171,
  16848741447, 16916556368, 16983778535, 17050407529, 17116442911, 17181884223, 17246730985, 17310982694, 17374638825, 17437698827,
  17500162126, 17562028119, 17623296179, 17683965647, 17744035837, 17803506031, 17862375477, 17920643390, 17978308947, 18035371288,
  18091829511, 18147682671, 18202929777, 18257569789, 18311601614, 18365024102, 18417836041, 18470036151, 18521623078, 18572595386,
  18622951545, 18672689919, 18721808742, 18770309383, 18818193190, 18865461496, 18912115614, 18958157198, 19003588050, 19048409414,
  19092622516, 19136228539, 19179228673, 19221624091, 19263415947, 19304605379, 19345193481, 19385181354, 19424570082, 19463360731,
  19501554349, 19539151941, 19576154466, 19612562919, 19648378331, 19683601606, 19718233605, 19752275278, 19785727531, 19818591279,
  19850867557, 19882557187, 19913660944, 19944179614, 19974114020, 20003464911, 20032233016, 20060419046, 20088023694, 20115047634,
  20141491550, 20167356109, 20192641928, 20217349604, 20241479747, 20265032948, 20288009840, 20310410974, 20332236788, 20353487764,
  20374164363, 20394267573, 20413797360, 20432754160, 20451138386, 20468950433, 20486190674, 20502859464, 20518957134, 20534483997,
  20549440311, 20563826345, 20577642349, 20590888551, 20603565157, 20615672353, 20627210265, 20638179034, 20648578779, 20658409597,
  20667671562, 20676364687, 20684489000, 20692044506, 20699031186, 20705448998, 20711297875, 20716577726, 20721288436, 20725429824,
  20729001725, 20732003948, 20734436276, 20736298468, 20737590254, 20738311848, 20738463862, 20738045848, 20737057418, 20735498068,
  20733367264, 20730664533, 20727389282, 20723540887, 20719119246, 20714123670, 20708553437, 20702407793, 20695685952, 20688387092,
  20680510359, 20672054963, 20663019979, 20653404444, 20643207359, 20632427793, 20621064670, 20609116875, 20596583363, 20583462936,
  20569754691, 20555457456, 20540569903, 20525090659, 20509018305, 20492351374, 20475088473, 20457228036, 20438768449, 20419708043,
  20400045097, 20379777966, 20358904815, 20337423752, 20315332825, 20292630220, 20269313963, 20245381711, 20220831371, 20195660708,
  20169867284, 20143448826, 20116402723, 20088726587, 20060417609, 20031473120, 20001890300, 19971666223, 19940797889, 19909282172,
  19877115816, 19844295476, 19810817687, 19776678862, 19741875296, 19706403118, 19670258456, 19633437138, 19595934831, 19557747032,
  19518869055, 19479296020, 19439022843, 19398044216, 19356354596, 19313948187, 19270818983, 19226960595, 19182366311, 19137029067,
  19090941412, 19044095468, 18996482885, 18948094790, 18898921742, 18848953593, 18798179429, 18746587454, 18694164831, 18640897496,
  18586769875, 18531764535, 18475861658, 18419037404, 18361828785, 18304234097, 18246251608, 18187879578, 18129177846, 18070173658,
  18010772593, 17950972847, 17890768333, 17830161475, 17769150414, 17707733269, 17645908141, 17583668722, 17521017463, 17457952403,
  17394471561, 17330572934, 17266249978, 17201496063, 17136318231, 17070723609, 17004691586, 16938215303, 16871311307, 16803972707,
  16736202042, 16668021001, 16599393809, 16530313322, 16460782032, 16390807366, 16320377119, 16249488861, 16178140124, 16106328430,
  16034051259, 15961311166, 15888105601, 15814426811, 15740272140, 15665644176, 15590540230, 15514968223, 15438914772, 15362360891,
  15285314518, 15207772770, 15129826339, 15051300923, 14972276804, 14892750967, 14812720357, 14732181875, 14651132380, 14569568687,
  14487487567, 14404879841, 14321748094, 14238088954, 14153899000, 14069174761, 13983912715, 13898103095, 13811748471, 13724845157,
  13637389423, 13549377458, 13460798936, 13371656411, 13281945916, 13191663390, 13100804721, 13009365730, 12917342168, 12824729715,
  12731517052, 12637706647, 12543293957, 12448274358, 12352643145, 12256395531, 12159614417, 12062368176, 11964475463, 11865945886,
  11766759159, 11666909776, 11566407518, 11465231291, 11363375295, 11260928640, 11157790127, 11053953568, 10949412680, 10844161018,
  10738192019, 10631498998, 10524092244, 10415947587, 10307057896, 10197415847, 10087031986, 9975880624, 9863953961, 9751262696,
  9637779880, 9523554697, 9408540277, 9292708353, 9176049908, 9058555653, 8940216080, 8821042286, 8701003347, 8580088968,
  8458288594, 8335591331, 8212008474, 8087505995, 7962072021, 7835694346, 7708394695, 7580143899, 7450876557, 7320633197,
  7189387326, 7057101807, 6923802477, 6789429152, 6654017231, 6517492292, 6379875509, 6241138061, 6101259094, 5960222667,
  5818004472, 5674578996, 5529927303, 5384025718, 5236849699, 5088375474, 4938570683, 4787431237, 4634901748, 4480950327,
  4325543348, 4168645007, 4010217030, 3850219553, 3688608928, 3525339627, 3360362199, 3193635071, 3025086239, 2854653747,
  2682270387, 2507862433, 2331348959, 2152641264, 1971640461, 1788240599, 1602310107, 1413707422, 1222269674, 1027806255,
  830093211, 628856734, 423761463, 214379770, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 524 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 394 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 94696062 95430140 1000000 tailC_130_1024 394 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 253583781137 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    253583781137 * 734078 ^ 80 ≤ 5 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 5 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 524, (runPrimalTours 524 130 1024 80 (gsInitList180 524)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 524) (b := 130) (epsP := 1024) (s_sub_b := 394) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 94696062) (bp := 95430140) (p := 734078) (q := 1000000)
    (D := 1000000000) (A := 253583781137) (B := 5) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 524 170 44000 6 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 354) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 524 171 44000 1 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 353) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 524 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 352) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 524 172 44000 11 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 352) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 524 172 44000 25 c171_out = c172_out := by
  have ha0 : runPrimalTours 524 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 524 172 44000 25 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 524 172 44000 t c171_out) (show (25 : Nat) = 14 + 11 from rfl)).trans
      ((runPrimalTours_add 524 172 44000 14 11 c171_out).trans
        ((congrArg (runPrimalTours 524 172 44000 11) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 524 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 524 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 156424532 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 524 W14_D_FIN W14_EPS_172 (runCone 524 w14OuterCone c172_out) = 156424532 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 156424532 D24 (1058280 * 1058280) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 524 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 524 524 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 524 524 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 524, (gsSchedUQ24_180 524 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 524 w14OuterStages = (runPrimalTours 524 172 W14_EPS_172 25 (runPrimalTours 524 171 W14_EPS_172 1 (runPrimalTours 524 170 W14_EPS_172 6 (runPrimalTours 524 130 W14_EPS_PRE 80 (gsInitList180 524))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 524 w14OuterStages = (runPrimalTours 524 172 44000 25 (runPrimalTours 524 171 44000 1 (runPrimalTours 524 170 44000 6 (runPrimalTours 524 130 1024 80 (gsInitList180 524))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 524, (runPrimalTours 524 170 44000 6 (runPrimalTours 524 130 1024 80 (gsInitList180 524))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  have h2 : ∀ r ≤ 524, (runPrimalTours 524 171 44000 1 (runPrimalTours 524 170 44000 6 (runPrimalTours 524 130 1024 80 (gsInitList180 524)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 25 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 524 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 524) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 524) (le_refl 524)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 524) (le_refl 524)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 156424532 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 524 W14_D_FIN W14_EPS_172
            (runCone 524 w14OuterCone (gsSchedUQ24_180 524 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 524 W14_D_FIN W14_EPS_172 (runCone 524 w14OuterCone c172_out) := hmono_n
      _ = 156424532 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((156424532 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1058280 * 1058280 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
