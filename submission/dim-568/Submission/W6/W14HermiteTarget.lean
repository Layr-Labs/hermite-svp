import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 568` Hermite Multiplier (`gamma = 1552307 / 10000 = 155.230700`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x6 -> 171x2 -> 172x22` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `169279165` (`gamma_exact = 155.230677 <= 155.230700`).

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
def W14_GAMMA_NUM : Nat := 1552307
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
[0, 1432178496, 2859305216, 4281380160, 5698403328, 7110374720, 8517294336, 9919162176, 11315978240, 12707742528,
  14094455040, 15476115776, 16852724736, 18224281920, 19590787328, 20952240960, 22308642816, 23659992896, 25006291200, 26347537728,
  27683732480, 29014875456, 30340966656, 31662006080, 32977993728, 34288929600, 35594813696, 36895646016, 38191426560, 39482155328,
  40767832320, 42048457536, 43324030976, 44594552640, 45860022528, 47120440640, 48375806976, 49626121536, 50871384320, 52111595328,
  53346754560, 54576862016, 55801917696, 57021921600, 58236873728, 59446774080, 60651622656, 61851419456, 63046164480, 64235857728,
  65420499200, 66600088896, 67774626816, 68944112960, 70108547328, 71267929920, 72422260736, 73571539776, 74715767040, 75854942528,
  76989066240, 78118138176, 79242158336, 80361126720, 81475043328, 82583908160, 83687721216, 84786482496, 85880192000, 86968849728,
  88052455680, 89131009856, 90204512256, 91272962880, 92336361728, 93394708800, 94448004096, 95496247616, 96539439360, 97577579328,
  98610667520, 99638703936, 100661688576, 101679621440, 102692502528, 103700331840, 104703109376, 105700835136, 106693509120, 107681131328,
  108663701760, 109641220416, 110613687296, 111581102400, 112543465728, 113500777280, 114453037056, 115400245056, 116342401280, 117279505728,
  118211558400, 119138559296, 120060508416, 120977405760, 121889251328, 122796045120, 123697787136, 124594477376, 125486115840, 126372702528,
  127254237440, 128130720576, 129002151936, 129868531520, 130729859328, 131586135360, 132437359616, 133283532096, 134124652800, 134960721728,
  135791738880, 136617704256, 137438617856, 138254479680, 139065289728, 139871048000, 140671754496, 141467409216, 142258012160, 143043563328,
  143824062720, 144599510336, 145369906176, 146135250240, 146895542528, 147650783040, 148400971776, 149146108736, 149886193920, 150621227328,
  151351208960, 152076138816, 152796016896, 153510843200, 154220617728, 154925340480, 155625011456, 156319630656, 157009198080, 157693713728,
  158373177600, 159047589696, 159716950016, 160381258560, 161040515328, 161694720320, 162343873536, 162987974976, 163627024640, 164261022528,
  164889968640, 165513862976, 166132705536, 166746496320, 167355235328, 167958922560, 168557558016, 169151141696, 169739673600, 170323153728,
  170901582080, 171474958656, 172043283456, 172606556480, 173164777728, 173717947200, 174266064896, 174809130816, 175347144960, 175880107328,
  176408017920, 176930876736, 177448683776, 177961439040, 178469142528, 178971794240, 179469394176, 179961942336, 180449438720, 180931883328,
  181409276160, 181881617216, 182348906496, 182811144000, 183268329728, 183720463680, 184167545856, 184609576256, 185046554880, 185478481728,
  185905356800, 186327180096, 186743951616, 187155671360, 187562339328, 187963955520, 188360519936, 188752032576, 189138493440, 189519902528,
  189896259840, 190267565376, 190633819136, 190995021120, 191351171328, 191702269760, 192048316416, 192389311296, 192725254400, 193056145728,
  193381985280, 193702773056, 194018509056, 194329193280, 194634825728, 194935406400, 195230935296, 195521412416, 195806837760, 196087211328,
  196362533120, 196632803136, 196898021376, 197158187840, 197413302528, 197663365440, 197908376576, 198148335936, 198383243520, 198613099328,
  198837903360, 199057655616, 199272356096, 199482004800, 199686601728, 199886146880, 200080640256, 200270081856, 200454471680, 200633809728,
  200808096000, 200977330496, 201141513216, 201300644160, 201454723328, 201603750720, 201747726336, 201886650176, 202020522240, 202149342528,
  202273111040, 202391827776, 202505492736, 202614105920, 202717667328, 202816176960, 202909634816, 202998040896, 203081395200, 203159697728,
  203232948480, 203301147456, 203364294656, 203422390080, 203475433728, 203523425600, 203566365696, 203604254016, 203637090560, 203664875328,
  203687608320, 203705289536, 203717918976, 203725496640, 203728022528, 203725496640, 203717918976, 203705289536, 203687608320, 203664875328,
  203637090560, 203604254016, 203566365696, 203523425600, 203475433728, 203422390080, 203364294656, 203301147456, 203232948480, 203159697728,
  203081395200, 202998040896, 202909634816, 202816176960, 202717667328, 202614105920, 202505492736, 202391827776, 202273111040, 202149342528,
  202020522240, 201886650176, 201747726336, 201603750720, 201454723328, 201300644160, 201141513216, 200977330496, 200808096000, 200633809728,
  200454471680, 200270081856, 200080640256, 199886146880, 199686601728, 199482004800, 199272356096, 199057655616, 198837903360, 198613099328,
  198383243520, 198148335936, 197908376576, 197663365440, 197413302528, 197158187840, 196898021376, 196632803136, 196362533120, 196087211328,
  195806837760, 195521412416, 195230935296, 194935406400, 194634825728, 194329193280, 194018509056, 193702773056, 193381985280, 193056145728,
  192725254400, 192389311296, 192048316416, 191702269760, 191351171328, 190995021120, 190633819136, 190267565376, 189896259840, 189519902528,
  189138493440, 188752032576, 188360519936, 187963955520, 187562339328, 187155671360, 186743951616, 186327180096, 185905356800, 185478481728,
  185046554880, 184609576256, 184167545856, 183720463680, 183268329728, 182811144000, 182348906496, 181881617216, 181409276160, 180931883328,
  180449438720, 179961942336, 179469394176, 178971794240, 178469142528, 177961439040, 177448683776, 176930876736, 176408017920, 175880107328,
  175347144960, 174809130816, 174266064896, 173717947200, 173164777728, 172606556480, 172043283456, 171474958656, 170901582080, 170323153728,
  169739673600, 169151141696, 168557558016, 167958922560, 167355235328, 166746496320, 166132705536, 165513862976, 164889968640, 164261022528,
  163627024640, 162987974976, 162343873536, 161694720320, 161040515328, 160381258560, 159716950016, 159047589696, 158373177600, 157693713728,
  157009198080, 156319630656, 155625011456, 154925340480, 154220617728, 153510843200, 152796016896, 152076138816, 151351208960, 150621227328,
  149886193920, 149146108736, 148400971776, 147650783040, 146895542528, 146135250240, 145369906176, 144599510336, 143824062720, 143043563328,
  142258012160, 141467409216, 140671754496, 139871048000, 139065289728, 138254479680, 137438617856, 136617704256, 135791738880, 134960721728,
  134124652800, 133283532096, 132437359616, 131586135360, 130729859328, 129868531520, 129002151936, 128130720576, 127254237440, 126372702528,
  125486115840, 124594477376, 123697787136, 122796045120, 121889251328, 120977405760, 120060508416, 119138559296, 118211558400, 117279505728,
  116342401280, 115400245056, 114453037056, 113500777280, 112543465728, 111581102400, 110613687296, 109641220416, 108663701760, 107681131328,
  106693509120, 105700835136, 104703109376, 103700331840, 102692502528, 101679621440, 100661688576, 99638703936, 98610667520, 97577579328,
  96539439360, 95496247616, 94448004096, 93394708800, 92336361728, 91272962880, 90204512256, 89131009856, 88052455680, 86968849728,
  85880192000, 84786482496, 83687721216, 82583908160, 81475043328, 80361126720, 79242158336, 78118138176, 76989066240, 75854942528,
  74715767040, 73571539776, 72422260736, 71267929920, 70108547328, 68944112960, 67774626816, 66600088896, 65420499200, 64235857728,
  63046164480, 61851419456, 60651622656, 59446774080, 58236873728, 57021921600, 55801917696, 54576862016, 53346754560, 52111595328,
  50871384320, 49626121536, 48375806976, 47120440640, 45860022528, 44594552640, 43324030976, 42048457536, 40767832320, 39482155328,
  38191426560, 36895646016, 35594813696, 34288929600, 32977993728, 31662006080, 30340966656, 29014875456, 27683732480, 26347537728,
  25006291200, 23659992896, 22308642816, 20952240960, 19590787328, 18224281920, 16852724736, 15476115776, 14094455040, 12707742528,
  11315978240, 9919162176, 8517294336, 7110374720, 5698403328, 4281380160, 2859305216, 1432178496, 0]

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
[0, 204982382, 409245225, 612788535, 815612316, 1017716574, 1219101315, 1419766545, 1619712270, 1818938497,
  2017445232, 2215232483, 2412300256, 2608648559, 2804277399, 2999186784, 3193376721, 3386847218, 3579598284, 3771629926,
  3962942152, 4153534970, 4343408389, 4532562416, 4720997060, 4908712328, 5095708228, 5281984768, 5467541956, 5652379799,
  5836498304, 6019897478, 6202577328, 6384537860, 6565779079, 6746300991, 6926103601, 7105186914, 7283550933, 7461195661,
  7638121101, 7814327254, 7989814121, 8164581702, 8338629997, 8511959003, 8684568716, 8856459133, 9027630247, 9198082052,
  9367814539, 9536827697, 9705121515, 9872695979, 10039551074, 10205686783, 10371103089, 10535799973, 10699777416, 10863035397,
  11025573896, 11187392891, 11348492360, 11508872281, 11668532632, 11827473390, 11985694533, 12143196039, 12299977885, 12456040049,
  12611382510, 12766005246, 12919908237, 13073091464, 13225554906, 13377298545, 13528322364, 13678626345, 13828210473, 13977074732,
  14125219108, 14272643588, 14419348161, 14565332816, 14710597543, 14855142334, 14998967182, 15142072081, 15284457027, 15426122017,
  15567067049, 15707292122, 15846797238, 15985582400, 16123647611, 16260992877, 16397618205, 16533523604, 16668709084, 16803174657,
  16936920336, 17069946135, 17202252071, 17333838161, 17464704425, 17594850883, 17724277557, 17852984470, 17980971646, 18108239112,
  18234786894, 18360615021, 18485723522, 18610112428, 18733781770, 18856731581, 18978961895, 19100472746, 19221264169, 19341336201,
  19460688878, 19579322238, 19697236319, 19814431159, 19930906797, 20046663273, 20161700627, 20276018898, 20389618126, 20502498351,
  20614659613, 20726101952, 20836825407, 20946830017, 21056115820, 21164682854, 21272531156, 21379660762, 21486071708, 21591764028,
  21696737754, 21800992918, 21904529551, 22007347680, 22109447332, 22210828532, 22311491301, 22411435661, 22510661628, 22609169218,
  22706958443, 22804029312, 22900381832, 22996016004, 23090931828, 23185129299, 23278608408, 23371369141, 23463411481, 23554735405,
  23645340886, 23735227890, 23824396378, 23912846306, 24000577623, 24087590270, 24173884184, 24259459291, 24344315512, 24428452759,
  24511870934, 24594569932, 24676549636, 24757809920, 24838350647, 24918171668, 24997272821, 25075653932, 25153314812, 25230255258,
  25306475048, 25381973945, 25456751728, 25530808196, 25604143163, 25676756462, 25748647940, 25819817460, 25890264906, 25959990173,
  26028993170, 26097273821, 26164832064, 26231667850, 26297781144, 26363171924, 26427840179, 26491785912, 26555009137, 26617509878,
  26679288172, 26740344065, 26800677614, 26860288886, 26919177956, 26977344909, 27034789839, 27091512848, 27147514046, 27202793551,
  27257351487, 27311187986, 27364303186, 27416697232, 27468370275, 27519322470, 27569553978, 27619064965, 27667855601, 27715926060,
  27763276521, 27809907164, 27855818180, 27901009770, 27945482138, 27989235489, 28032270028, 28074585961, 28116183494, 28157062833,
  28197224184, 28236667756, 28275393757, 28313402392, 28350693866, 28387268379, 28423126129, 28458267310, 28492692114, 28526400729,
  28559393337, 28591670116, 28623231240, 28654076877, 28684207189, 28713622332, 28742322456, 28770307707, 28797578224, 28824134139,
  28849975573, 28875102641, 28899515446, 28923214084, 28946198639, 28968469186, 28990025788, 29010868496, 29030997350, 29050412378,
  29069113594, 29087100999, 29104374581, 29120934314, 29136780156, 29151912049, 29166329918, 29180033672, 29193023202, 29205298381,
  29216859063, 29227705083, 29237836254, 29247252369, 29255953199, 29263938492, 29271207974, 29277761343, 29283598275, 29288718417,
  29293121389, 29296806784, 29299774163, 29302023059, 29303552971, 29304363365, 29304453672, 29303823286, 29302471562, 29300397816,
  29297601321, 29294081305, 29289836952, 29284867396, 29279171720, 29272748953, 29265598067, 29257717972, 29249107515, 29239765473,
  29229690551, 29218881374, 29207336482, 29195054325, 29182033251, 29168271499, 29153767188, 29138518301, 29122522668, 29105777945,
  29088281577, 29070035688, 29051042445, 29031303896, 29010821927, 28989598472, 28967635426, 28944935368, 28921499516, 28897329697,
  28872427700, 28846795277, 28820434143, 28793345975, 28765532414, 28736995062, 28707735438, 28677755071, 28647055451, 28615638030,
  28583504223, 28550655407, 28517092873, 28482817922, 28447831816, 28412135779, 28375730997, 28338618567, 28300799597, 28262275156,
  28223046274, 28183113942, 28142479110, 28101142688, 28059105547, 28016368463, 27972932226, 27928797585, 27883965247, 27838435878,
  27792210102, 27745289175, 27697674871, 27649367555, 27600367662, 27550675468, 27500291206, 27449215181, 27397447534, 27344988360,
  27291838440, 27237997768, 27183466293, 27128243916, 27072330488, 27015725810, 26958429636, 26900441799, 26841761947, 26782389678,
  26722324535, 26661566147, 26600113947, 26537967313, 26475125711, 26411588402, 26347355033, 26282424893, 26216797058, 26150470542,
  26083444296, 26015717206, 25947288252, 25878156183, 25808319680, 25737777352, 25666527735, 25594569464, 25521900923, 25448520416,
  25374426168, 25299616583, 25224089855, 25147843687, 25070876113, 24993184977, 24914767856, 24835622544, 24755746388, 24675137029,
  24593791554, 24511707235, 24428881143, 24345310213, 24260991279, 24175921015, 24090095922, 24003512385, 23916166634, 23828054739,
  23739172619, 23649515974, 23559080508, 23467861531, 23375854145, 23283053231, 23189453435, 23095049150, 22999834507, 22903803346,
  22806949206, 22709265295, 22610744555, 22511379429, 22411161944, 22310083671, 22208135682, 22105308496, 22001592026, 21896975502,
  21791447427, 21684995383, 21577605964, 21469264619, 21359955451, 21249660974, 21138361747, 21026035926, 20912658600, 20798200073,
  20683265897, 20567863996, 20451980989, 20335597893, 20218722649, 20101352377, 19983577771, 19865224532, 19746372945, 19627019999,
  19507162640, 19386797774, 19265922262, 19144532923, 19022626530, 18900193908, 18777237645, 18653754373, 18529740674, 18405193082,
  18280108076, 18154475895, 18028299110, 17901574041, 17774296962, 17646464065, 17518065028, 17389102410, 17259572247, 17129470483,
  16998793010, 16867535653, 16735694168, 16603264240, 16470234554, 16336607583, 16202378789, 16067543554, 15932097177, 15796034877,
  15659439560, 15522379604, 15384673670, 15246331371, 15107332428, 14967671341, 14827357897, 14686371008, 14544704880, 14402448630,
  14259501066, 14115856007, 13971507177, 13826448139, 13680672337, 13534173093, 13386960705, 13239011011, 13090316889, 12940871022,
  12790683966, 12639730041, 12488001456, 12335508920, 12182225495, 12028200374, 11873386698, 11717756211, 11561299908, 11404008512,
  11245872526, 11086903060, 10927069202, 10766360672, 10604766928, 10442277091, 10278902471, 10114609055, 9949384987, 9783218078,
  9616130070, 9448091812, 9279037922, 9109008949, 8937978419, 8765909218, 8592827206, 8418672222, 8243479690, 8067175214,
  7889779996, 7711265244, 7531610135, 7350798760, 7168806845, 6985608912, 6801186065, 6615514669, 6428570224, 6240329006,
  6050758705, 5859855283, 5667563410, 5473851257, 5278685266, 5082029703, 4883846373, 4684095496, 4482733518, 4279715013,
  4074990642, 3868518958, 3660228099, 3450056265, 3237936428, 3023795067, 2807551492, 2589117277, 2368393861, 2145275684,
  1919631651, 1691320798, 1460181021, 1226022736, 988623421, 747711416, 502954942, 253933534, 0]

private def eVec130 : List Nat :=
[0, 7865665, 15709742, 23532036, 31332356, 39110510, 46866309, 54599563, 62310086, 69997691,
  77662193, 85303409, 92921157, 100515255, 108085523, 115631782, 123153856, 130651568, 138124743, 145573208,
  152996790, 160395318, 167768623, 175116535, 182438888, 189735516, 197006253, 204250936, 211469403, 218661493,
  225827046, 232965905, 240077910, 247162908, 254220742, 261251260, 268254310, 275229740, 282177402, 289097146,
  295988827, 302852297, 309687413, 316494031, 323272009, 330021207, 336741485, 343432706, 350094731, 356727425,
  363330655, 369904286, 376448187, 382962227, 389446277, 395900209, 402323896, 408717212, 415080034, 421412238,
  427713703, 433984308, 440223935, 446432466, 452609784, 458755776, 464870326, 470953323, 477004656, 483024216,
  489011893, 494967582, 500891176, 506782572, 512641667, 518468359, 524262548, 530024136, 535753026, 541449120,
  547112326, 552742549, 558339697, 563903681, 569434411, 574931799, 580395759, 585826206, 591223057, 596586228,
  601915639, 607211211, 612472866, 617700525, 622894115, 628053561, 633178790, 638269730, 643326312, 648348467,
  653336127, 658289227, 663207702, 668091487, 672940522, 677754745, 682534098, 687278521, 691987958, 696662354,
  701301654, 705905806, 710474758, 715008459, 719506861, 723969916, 728397577, 732789799, 737146539, 741467754,
  745753401, 750003442, 754217837, 758396548, 762539539, 766646776, 770718223, 774753848, 778753620, 782717508,
  786645483, 790537517, 794393583, 798213657, 801997712, 805745727, 809457678, 813133546, 816773310, 820376952,
  823944454, 827475800, 830970975, 834429964, 837852755, 841239335, 844589694, 847903823, 851181712, 854423353,
  857628742, 860797871, 863930737, 867027337, 870087667, 873111728, 876099518, 879051039, 881966293, 884845281,
  887688009, 890494481, 893264702, 895998680, 898696423, 901357938, 903983237, 906572328, 909125225, 911641940,
  914122486, 916566877, 918975129, 921347258, 923683281, 925983216, 928247083, 930474900, 932666688, 934822470,
  936942266, 939026102, 941074000, 943085989, 945062097, 947002353, 948906790, 950775442, 952608342, 954405528,
  956167037, 957892910, 959583188, 961237913, 962857130, 964440884, 965989222, 967502191, 968979843, 970422228,
  971829398, 973201407, 974538309, 975840162, 977107021, 978338946, 979535996, 980698231, 981825715, 982918510,
  983976680, 985000290, 985989406, 986944097, 987864429, 988750473, 989602298, 990419976, 991203579, 991953179,
  992668852, 993350670, 993998711, 994613051, 995193767, 995740936, 996254639, 996734954, 997181962, 997595744,
  997976383, 998323960, 998638559, 998920264, 999169159, 999385330, 999568863, 999719844, 999838360, 999924499,
  999978350, 1000000000, 999989540, 999947059, 999872647, 999766397, 999628398, 999458743, 999257524, 999024835,
  998760768, 998465416, 998138875, 997781238, 997392601, 996973058, 996522705, 996041639, 995529955, 994987751,
  994415123, 993812168, 993178985, 992515671, 991822324, 991099042, 990345925, 989563072, 988750581, 987908552,
  987037085, 986136280, 985206236, 984247054, 983258835, 982241679, 981195687, 980120959, 979017598, 977885704,
  976725379, 975536725, 974319842, 973074833, 971801799, 970500844, 969172067, 967815573, 966431463, 965019839,
  963580804, 962114460, 960620909, 959100255, 957552599, 955978044, 954376693, 952748648, 951094012, 949412888,
  947705377, 945971583, 944211609, 942425556, 940613527, 938775625, 936911952, 935022611, 933107704, 931167332,
  929201600, 927210700, 925194828, 923154175, 921088932, 918999287, 916885430, 914747545, 912585818, 910400432,
  908191569, 905959410, 903704133, 901425918, 899124940, 896801374, 894455394, 892087172, 889696880, 887284688,
  884850763, 882395273, 879918384, 877420260, 874901066, 872360962, 869800109, 867218669, 864616797, 861994653,
  859352392, 856690168, 854008135, 851306445, 848585251, 845844701, 843084944, 840306129, 837508402, 834691909,
  831856793, 829003198, 826131266, 823241139, 820332956, 817406856, 814462977, 811501455, 808522427, 805526027,
  802512389, 799481645, 796433927, 793369365, 790288089, 787190228, 784075909, 780945259, 777798403, 774635467,
  771456573, 768261844, 765051403, 761825370, 758583865, 755327007, 752054914, 748767704, 745465493, 742148395,
  738816526, 735470000, 732108928, 728733423, 725343596, 721939557, 718521416, 715089280, 711643258, 708183456,
  704709980, 701222936, 697722428, 694208560, 690681433, 687141151, 683587814, 680021523, 676442377, 672850476,
  669245917, 665628798, 661999216, 658357266, 654703043, 651036642, 647358157, 643667680, 639965304, 636251120,
  632525219, 628787692, 625038627, 621278114, 617506240, 613723093, 609928759, 606123326, 602306877, 598479498,
  594641273, 590792285, 586932617, 583062351, 579181569, 575290352, 571388780, 567476932, 563554888, 559622726,
  555680523, 551728358, 547766307, 543794445, 539812848, 535821592, 531820750, 527810396, 523790604, 519761446,
  515732288, 511703130, 507673972, 503644814, 499615656, 495586498, 491557340, 487528182, 483499024, 479469866,
  475440708, 471411550, 467382392, 463353234, 459324076, 455294918, 451265760, 447236602, 443207444, 439178286,
  435149128, 431119970, 427090812, 423061654, 419032496, 415003338, 410974180, 406945022, 402915864, 398886706,
  394857548, 390828390, 386799232, 382770074, 378740916, 374711758, 370682600, 366653442, 362624284, 358595126,
  354565968, 350536810, 346507652, 342478494, 338449336, 334420178, 330391020, 326361862, 322332704, 318303546,
  314274388, 310245230, 306216072, 302186914, 298157756, 294128598, 290099440, 286070282, 282041124, 278011966,
  273982808, 269953650, 265924492, 261895334, 257866176, 253837017, 249807858, 245778699, 241749540, 237720381,
  233691222, 229662063, 225632904, 221603745, 217574586, 213545427, 209516268, 205487109, 201457950, 197428791,
  193399632, 189370473, 185341314, 181312155, 177282996, 173253837, 169224678, 165195519, 161166360, 157137201,
  153108042, 149078883, 145049724, 141020565, 136991406, 132962247, 128933088, 124903929, 120874770, 116845611,
  112816452, 108787293, 104758134, 100728975, 96699816, 92670657, 88641498, 84612339, 80583180, 76554021,
  72524862, 68495703, 64466544, 60437385, 56408226, 52379067, 48349908, 44320749, 40291590, 36262431,
  32233272, 28204113, 24174954, 20145795, 16116636, 12087477, 8058318, 4029159, 0]

private def u130 : List Nat :=
[0, 204982383, 409245226, 612788536, 815612317, 1017716575, 1219101316, 1419766546, 1619712271, 1818938498,
  2017445233, 2215232484, 2412300257, 2608648560, 2804277400, 2999186785, 3193376722, 3386847219, 3579598285, 3771629927,
  3962942153, 4153534971, 4343408390, 4532562417, 4720997061, 4908712329, 5095708229, 5281984769, 5467541957, 5652379800,
  5836498305, 6019897479, 6202577329, 6384537861, 6565779080, 6746300992, 6926103602, 7105186915, 7283550934, 7461195662,
  7638121102, 7814327255, 7989814122, 8164581703, 8338629998, 8511959004, 8684568717, 8856459134, 9027630248, 9198082053,
  9367814540, 9536827698, 9705121516, 9872695980, 10039551075, 10205686784, 10371103090, 10535799974, 10699777417, 10863035398,
  11025573897, 11187392892, 11348492361, 11508872282, 11668532633, 11827473391, 11985694534, 12143196040, 12299977886, 12456040050,
  12611382511, 12766005247, 12919908239, 13073091466, 13225554908, 13377298547, 13528322366, 13678626347, 13828210475, 13977074734,
  14125219110, 14272643590, 14419348163, 14565332818, 14710597545, 14855142336, 14998967184, 15142072083, 15284457029, 15426122019,
  15567067051, 15707292124, 15846797240, 15985582402, 16123647613, 16260992879, 16397618207, 16533523606, 16668709086, 16803174659,
  16936920338, 17069946137, 17202252073, 17333838163, 17464704427, 17594850885, 17724277559, 17852984472, 17980971648, 18108239114,
  18234786896, 18360615023, 18485723524, 18610112430, 18733781772, 18856731583, 18978961897, 19100472748, 19221264171, 19341336203,
  19460688880, 19579322240, 19697236321, 19814431161, 19930906799, 20046663275, 20161700629, 20276018900, 20389618128, 20502498353,
  20614659615, 20726101954, 20836825409, 20946830019, 21056115822, 21164682856, 21272531158, 21379660764, 21486071710, 21591764030,
  21696737756, 21800992920, 21904529553, 22007347682, 22109447334, 22210828534, 22311491303, 22411435663, 22510661630, 22609169220,
  22706958445, 22804029314, 22900381834, 22996016006, 23090931830, 23185129301, 23278608410, 23371369143, 23463411483, 23554735407,
  23645340888, 23735227892, 23824396380, 23912846308, 24000577625, 24087590272, 24173884186, 24259459293, 24344315514, 24428452761,
  24511870936, 24594569934, 24676549638, 24757809922, 24838350649, 24918171670, 24997272823, 25075653934, 25153314814, 25230255260,
  25306475050, 25381973947, 25456751730, 25530808198, 25604143165, 25676756464, 25748647942, 25819817462, 25890264908, 25959990175,
  26028993172, 26097273823, 26164832066, 26231667852, 26297781146, 26363171926, 26427840181, 26491785914, 26555009139, 26617509880,
  26679288174, 26740344067, 26800677616, 26860288888, 26919177958, 26977344911, 27034789841, 27091512850, 27147514048, 27202793553,
  27257351489, 27311187988, 27364303188, 27416697234, 27468370277, 27519322472, 27569553980, 27619064967, 27667855603, 27715926062,
  27763276523, 27809907166, 27855818182, 27901009772, 27945482140, 27989235491, 28032270030, 28074585963, 28116183496, 28157062835,
  28197224186, 28236667758, 28275393759, 28313402394, 28350693868, 28387268381, 28423126131, 28458267312, 28492692116, 28526400731,
  28559393339, 28591670118, 28623231242, 28654076879, 28684207191, 28713622334, 28742322458, 28770307709, 28797578226, 28824134141,
  28849975575, 28875102643, 28899515448, 28923214086, 28946198641, 28968469188, 28990025790, 29010868498, 29030997352, 29050412380,
  29069113596, 29087101001, 29104374583, 29120934316, 29136780158, 29151912051, 29166329920, 29180033674, 29193023204, 29205298383,
  29216859065, 29227705085, 29237836256, 29247252371, 29255953201, 29263938494, 29271207976, 29277761345, 29283598277, 29288718419,
  29293121391, 29296806786, 29299774165, 29302023061, 29303552973, 29304363367, 29304453674, 29303823288, 29302471564, 29300397818,
  29297601323, 29294081307, 29289836954, 29284867398, 29279171722, 29272748955, 29265598069, 29257717974, 29249107517, 29239765475,
  29229690553, 29218881376, 29207336484, 29195054327, 29182033253, 29168271501, 29153767190, 29138518303, 29122522670, 29105777947,
  29088281579, 29070035690, 29051042447, 29031303898, 29010821929, 28989598474, 28967635428, 28944935370, 28921499518, 28897329699,
  28872427702, 28846795279, 28820434145, 28793345977, 28765532416, 28736995064, 28707735440, 28677755073, 28647055453, 28615638032,
  28583504225, 28550655409, 28517092875, 28482817924, 28447831818, 28412135781, 28375730999, 28338618569, 28300799599, 28262275158,
  28223046276, 28183113944, 28142479112, 28101142690, 28059105549, 28016368465, 27972932228, 27928797587, 27883965249, 27838435880,
  27792210104, 27745289177, 27697674873, 27649367557, 27600367664, 27550675470, 27500291208, 27449215183, 27397447536, 27344988362,
  27291838442, 27237997770, 27183466295, 27128243918, 27072330490, 27015725812, 26958429638, 26900441801, 26841761949, 26782389680,
  26722324537, 26661566149, 26600113949, 26537967315, 26475125713, 26411588404, 26347355035, 26282424895, 26216797060, 26150470544,
  26083444298, 26015717208, 25947288254, 25878156185, 25808319682, 25737777354, 25666527737, 25594569466, 25521900925, 25448520418,
  25374426170, 25299616585, 25224089857, 25147843689, 25070876115, 24993184979, 24914767858, 24835622546, 24755746390, 24675137031,
  24593791556, 24511707237, 24428881145, 24345310215, 24260991281, 24175921017, 24090095924, 24003512387, 23916166636, 23828054741,
  23739172621, 23649515976, 23559080510, 23467861533, 23375854147, 23283053233, 23189453437, 23095049152, 22999834509, 22903803348,
  22806949208, 22709265297, 22610744557, 22511379431, 22411161946, 22310083673, 22208135684, 22105308498, 22001592028, 21896975504,
  21791447429, 21684995385, 21577605966, 21469264621, 21359955453, 21249660976, 21138361749, 21026035928, 20912658602, 20798200075,
  20683265899, 20567863998, 20451980991, 20335597895, 20218722650, 20101352378, 19983577772, 19865224533, 19746372946, 19627020000,
  19507162641, 19386797775, 19265922263, 19144532924, 19022626531, 18900193909, 18777237646, 18653754374, 18529740675, 18405193083,
  18280108077, 18154475896, 18028299111, 17901574042, 17774296963, 17646464066, 17518065029, 17389102411, 17259572248, 17129470484,
  16998793011, 16867535654, 16735694169, 16603264241, 16470234555, 16336607584, 16202378790, 16067543555, 15932097178, 15796034878,
  15659439561, 15522379605, 15384673671, 15246331372, 15107332429, 14967671342, 14827357898, 14686371009, 14544704881, 14402448631,
  14259501067, 14115856008, 13971507178, 13826448140, 13680672338, 13534173094, 13386960706, 13239011012, 13090316890, 12940871023,
  12790683967, 12639730042, 12488001457, 12335508921, 12182225496, 12028200375, 11873386699, 11717756212, 11561299909, 11404008513,
  11245872527, 11086903061, 10927069203, 10766360673, 10604766929, 10442277092, 10278902472, 10114609056, 9949384988, 9783218079,
  9616130071, 9448091813, 9279037923, 9109008950, 8937978420, 8765909219, 8592827207, 8418672223, 8243479691, 8067175215,
  7889779997, 7711265245, 7531610136, 7350798761, 7168806846, 6985608913, 6801186066, 6615514670, 6428570225, 6240329007,
  6050758706, 5859855284, 5667563411, 5473851258, 5278685267, 5082029704, 4883846374, 4684095497, 4482733519, 4279715014,
  4074990643, 3868518959, 3660228100, 3450056266, 3237936429, 3023795068, 2807551493, 2589117278, 2368393862, 2145275685,
  1919631652, 1691320799, 1460181022, 1226022737, 988623422, 747711417, 502954943, 253933535, 0]

private def c170_out : List Nat :=
[0, 173878683, 347149602, 519812717, 691867988, 863315374, 1034154835, 1204386331, 1374009822, 1543025268,
  1711432628, 1879231862, 2046422930, 2213005790, 2378980400, 2544346719, 2709104704, 2873254312, 3036795499, 3199728221,
  3362052433, 3523768088, 3684875140, 3845373540, 4005263239, 4164544187, 4323216333, 4481279623, 4638734003, 4795579416,
  4951815805, 5107443111, 5262461272, 5416870225, 5570669905, 5723860244, 5876441172, 6028412618, 6179774506, 6330526759,
  6480669296, 6630202035, 6779124888, 6927437766, 7075140576, 7222233221, 7368715600, 7514587609, 7659849139, 7804500076,
  7948540303, 8091969697, 8234788129, 8376995466, 8518591568, 8659576290, 8799949480, 8939710980, 9078860623, 9217398235,
  9355323633, 9492636626, 9629337032, 9765424679, 9900899407, 10035761068, 10170009525, 10303644648, 10436666317, 10569074420,
  10700868854, 10832049524, 10962616344, 11092569235, 11221908126, 11350632954, 11478743664, 11606240209, 11733122547, 11859390644,
  11985044474, 12110084016, 12234509258, 12358320191, 12481516815, 12604099135, 12726067163, 12847420917, 12968160422, 13088285706,
  13207796805, 13326693759, 13444976613, 13562645417, 13679700225, 13796141098, 13911968099, 14027181296, 14141780762, 14255766574,
  14369138812, 14481897561, 14594042909, 14705574948, 14816493774, 14926799485, 15036492182, 15145571971, 15254038961, 15361893263,
  15469134989, 15575764255, 15681781178, 15787185879, 15891978480, 15996159104, 16099727878, 16202684929, 16305030386, 16406764379,
  16507887039, 16608398500, 16708298894, 16807588357, 16906267023, 17004335027, 17101792506, 17198639596, 17294876433, 17390503153,
  17485519892, 17579926786, 17673723970, 17766911580, 17859489749, 17951458610, 18042818295, 18133568935, 18223710659, 18313243596,
  18402167872, 18490483611, 18578190940, 18665289987, 18751780880, 18837663742, 18922938694, 19007605853, 19091665334, 19175117248,
  19257961702, 19340198803, 19421828653, 19502851349, 19583266986, 19663075651, 19742277429, 19820872399, 19898860635, 19976242206,
  20053017175, 20129185599, 20204747531, 20279703016, 20354052094, 20427794799, 20500931157, 20573461190, 20645384913, 20716702334,
  20787413453, 20857518262, 20927016745, 20995908878, 21064194628, 21131873954, 21198946806, 21265413123, 21331272836, 21396525867,
  21461172126, 21525211512, 21588643917, 21651469220, 21713687287, 21775297975, 21836301127, 21896696574, 21956484134, 22015663612,
  22074234800, 22132197475, 22189551400, 22246296322, 22302431974, 22357958073, 22412874319, 22467180394, 22520875964, 22573960676,
  22626434159, 22678296021, 22729545851, 22780183218, 22830207668, 22879618725, 22928415890, 22976598638, 23024166420, 23071118659,
  23117454752, 23163174065, 23208275935, 23252759668, 23296624535, 23339869773, 23382494582, 23424498121, 23465879510, 23506637823,
  23546772087, 23586281281, 23625164329, 23663420096, 23701047384, 23738044928, 23774411385, 23810145328, 23845245236, 23879709480,
  23913536297, 23946727156, 23979283507, 24011207142, 24042500004, 24073163469, 24103198894, 24132607593, 24161390885, 24189550072,
  24217086436, 24244001241, 24270295706, 24295971057, 24321028503, 24345469232, 24369294414, 24392505174, 24415102592, 24437087782,
  24458461893, 24479225947, 24499380919, 24518927876, 24537867838, 24556201834, 24573931015, 24591056314, 24607578617, 24623498819,
  24638817854, 24653536578, 24667655828, 24681176422, 24694099158, 24706424815, 24718154182, 24729288028, 24739827073, 24749772016,
  24759123568, 24767882420, 24776049305, 24783624873, 24790609658, 24797004239, 24802809173, 24808025549, 24812653423, 24816693323,
  24820145757, 24823011211, 24825290150, 24826983018, 24828090238, 24828612212, 24828549284, 24827901813, 24826670135, 24824854564,
  24822455391, 24819472886, 24815907260, 24811758736, 24807027516, 24801713778, 24795817676, 24789339304, 24782278769, 24774636154,
  24766411519, 24757604898, 24748216301, 24738245712, 24727693091, 24716558332, 24704841342, 24692542003, 24679660171, 24666195675,
  24652148316, 24637518385, 24622306572, 24606512497, 24590135840, 24573176161, 24555632992, 24537505925, 24518794431, 24499497948,
  24479616443, 24459149288, 24438095821, 24416455348, 24394227141, 24371410438, 24348004442, 24324008420, 24299421503, 24274242784,
  24248471319, 24222106230, 24195146495, 24167591051, 24139438905, 24110688911, 24081340218, 24051391706, 24020842094, 23989690056,
  23957934219, 23925573163, 23892605540, 23859029830, 23824844460, 23790047804, 23754638182, 23718613991, 23681973436, 23644714663,
  23606835758, 23568334946, 23529210289, 23489459478, 23449080454, 23408071016, 23366428757, 23324151435, 23281236469, 23237681499,
  23193483744, 23148640562, 23103149157, 23057006628, 23010209996, 22962756158, 22914641877, 22865863826, 22816418557, 22766302498,
  22715511958, 22664043078, 22611891997, 22559054551, 22505526414, 22451303086, 22396379884, 22340751927, 22284414129, 22227361176,
  22169587517, 22111087344, 22051854639, 21991882995, 21931165678, 21869695598, 21807465274, 21744466793, 21680691767, 21616131274,
  21550775822, 21484615202, 21417638431, 21349833634, 21281187883, 21211687009, 21141315316, 21070055228, 20997886757, 20924785846,
  20851297134, 20777418881, 20703210926, 20628700514, 20553793225, 20478487256, 20402776518, 20326663437, 20250146153, 20173222785,
  20095891433, 20018145790, 19939988307, 19861417024, 19782429958, 19703025108, 19623195929, 19542935790, 19462251735, 19381150890,
  19299612643, 19217630136, 19135219917, 19052375093, 18969098204, 18885410940, 18801277525, 18716690815, 18631653301, 18546172412,
  18460235942, 18373841461, 18286986500, 18199668582, 18111885188, 18023638871, 17934927083, 17845742070, 17756081176, 17665946989,
  17575336820, 17484258590, 17392698916, 17300638812, 17208086216, 17115038245, 17021585591, 16927553951, 16833023608, 16737991548,
  16642454714, 16546410009, 16449854291, 16352784375, 16255197031, 16157083082, 16058445111, 15959279747, 15859583569, 15759353107,
  15658584837, 15557268994, 15455408146, 15352998608, 15250036651, 15146518463, 15042433717, 14937784969, 14832568250, 14726779501,
  14620414609, 14513469394, 14405939609, 14297820933, 14189102046, 14079785417, 13969866503, 13859340680, 13748203243, 13636449406,
  13524162069, 13411409605, 13298010669, 13183974868, 13069281918, 12953926312, 12837917831, 12721235381, 12603873162, 12485920284,
  12367275548, 12247932766, 12127885655, 12007127770, 11885652548, 11763453303, 11640540326, 11516889445, 11392493531, 11267345259,
  11141455175, 11014797589, 10887364702, 10759167213, 10630178174, 10500446768, 10369926124, 10238587977, 10106423309, 9973422831,
  9839577035, 9704897018, 9569351855, 9432931252, 9295624655, 9157421168, 9018332088, 8878323385, 8737383187, 8595499289,
  8452693415, 8308936396, 8164162831, 8018413248, 7871661153, 7723869411, 7575063857, 7425184308, 7274266163, 7122235000,
  6969111993, 6814868321, 6659483131, 6502940481, 6345216063, 6186284364, 6026126448, 5864718640, 5702036397, 5538055949,
  5372744935, 5206099266, 5038063554, 4868605909, 4697692707, 4525288142, 4351353942, 4175850242, 3998733394, 3819957870,
  3639474218, 3457240866, 3273185811, 3087247095, 2899357511, 2709443333, 2517423636, 2323209717, 2126702691, 1927796606,
  1726359891, 1522250983, 1315307012, 1105337370, 892118103, 675375403, 454773909, 229885993, 0]

private def c171_out : List Nat :=
[0, 171592432, 342585730, 512979885, 682774887, 851970727, 1020567395, 1188564881, 1355963174, 1522762262,
  1688962134, 1854562777, 2019564178, 2183966322, 2347769195, 2510972781, 2673577063, 2835582024, 2996987645, 3157793905,
  3318000784, 3477608258, 3636616304, 3795024897, 3952834009, 4110043611, 4266653673, 4422664163, 4578075046, 4732886287,
  4887097846, 5040709683, 5193721755, 5346134017, 5497946420, 5649158914, 5799771445, 5949783957, 6099196390, 6248008681,
  6396220764, 6543832569, 6690844023, 6837255048, 6983065563, 7128275482, 7272884715, 7416893166, 7560300737, 7703107322,
  7845312811, 7986917088, 8127920031, 8268321511, 8408121394, 8547319537, 8685915791, 8823909998, 8961301992, 9098091597,
  9234278646, 9369862983, 9504844461, 9639222947, 9772998315, 9906170448, 10038739238, 10170704584, 10302066393, 10432824581,
  10562979071, 10692529792, 10821476683, 10949819688, 11077558759, 11204693855, 11331224942, 11457151991, 11582474981, 11707193897,
  11831308729, 11954819474, 12077726135, 12200028719, 12321727241, 12442821721, 12563312185, 12683198664, 12802481193, 12921159812,
  13039234566, 13156705505, 13273572683, 13389836158, 13505495992, 13620552251, 13735005005, 13848854328, 13962100297, 14074742994,
  14186782502, 14298218909, 14409052306, 14519282787, 14628910448, 14737935388, 14846357711, 14954177520, 15061394922, 15168010026,
  15274022942, 15379433782, 15484242661, 15588449695, 15692055001, 15795058698, 15897460906, 15999261745, 16100461338, 16201059808,
  16301057279, 16400453874, 16499249718, 16597444936, 16695039653, 16792033994, 16888428084, 16984222048, 17079416009, 17174010092,
  17268004419, 17361399113, 17454194295, 17546390086, 17637986604, 17728983968, 17819382293, 17909181694, 17998382283, 18086984172,
  18174987472, 18262392298, 18349198762, 18435406973, 18521017038, 18606029059, 18690443136, 18774259365, 18857477838, 18940098645,
  19022121874, 19103547607, 19184375921, 19264606890, 19344240582, 19423277059, 19501716380, 19579558597, 19656803758, 19733451903,
  19809503068, 19884957283, 19959814571, 20034074948, 20107738425, 20180805007, 20253274692, 20325147471, 20396423328, 20467102237,
  20537184166, 20606669074, 20675556911, 20743847619, 20811541130, 20878637368, 20945136246, 21011037668, 21076341528, 21141047709,
  21205156084, 21268666517, 21331578857, 21393892943, 21455608602, 21516725647, 21577243881, 21637163091, 21696483053, 21755203527,
  21813324259, 21870844981, 21927765409, 21984085243, 22039804167, 22094921848, 22149437936, 22203352061, 22256663837, 22309372856,
  22361478692, 22412980898, 22463879006, 22514172525, 22563860940, 22612943712, 22661420277, 22709290045, 22756552399, 22803206691,
  22849252245, 22894688352, 22939514272, 22983729229, 23027332410, 23070322963, 23112699995, 23154462571, 23195609707, 23236140371,
  23276053477, 23315347882, 23354022380, 23392075696, 23429506482, 23466313305, 23502494638, 23538048848, 23572974170, 23607272024,
  23640943812, 23673990917, 23706415064, 23738218127, 23769401418, 23799966229, 23829913810, 23859245418, 23887962291, 23916065650,
  23943556696, 23970436588, 23996706490, 24022367551, 24047420899, 24071867645, 24095708855, 24118945549, 24141578784, 24163609652,
  24185039117, 24205868098, 24226097606, 24245728605, 24264762068, 24283199089, 24301040548, 24318287276, 24334940115, 24350999946,
  24366467572, 24381343777, 24395629328, 24409324971, 24422431434, 24434949455, 24446879754, 24458223000, 24468979843, 24479150944,
  24488736946, 24497738533, 24506156307, 24513990755, 24521242409, 24527911780, 24533999907, 24539506803, 24544432950, 24548778811,
  24552544827, 24555731419, 24558338988, 24560367912, 24561818549, 24562691202, 24562986186, 24562703795, 24561844301, 24560407955,
  24558394985, 24555805561, 24552639867, 24548898065, 24544580292, 24539686664, 24534217236, 24528172077, 24521551232, 24514354722,
  24506582544, 24498234672, 24489311053, 24479811611, 24469736203, 24459084701, 24447856953, 24436052779, 24423671973, 24410714303,
  24397180022, 24383069782, 24368383171, 24353119835, 24337279304, 24320861078, 24303864718, 24286289663, 24268135322, 24249401628,
  24230087924, 24210193519, 24189717690, 24168659681, 24147018701, 24124793926, 24101984595, 24078589812, 24054608644, 24030040120,
  24004883337, 23979137247, 23952800762, 23925872863, 23898352380, 23870238436, 23841529887, 23812225430, 23782323716, 23751823350,
  23720722889, 23689020964, 23656716033, 23623806503, 23590290729, 23556167011, 23521433725, 23486089057, 23450131136, 23413558030,
  23376367944, 23338558924, 23300128645, 23261075033, 23221395869, 23181088733, 23140151368, 23098581178, 23056375791, 23013532413,
  22970048389, 22925920913, 22881147071, 22835723875, 22789648211, 22742916835, 22695526411, 22647473483, 22598754473, 22549365684,
  22499303252, 22448563311, 22397141694, 22345034073, 22292235947, 22238742633, 22184549250, 22129650715, 22074041718, 22017716713,
  21960669899, 21902895264, 21844386412, 21785136621, 21725138815, 21664385528, 21602868866, 21540580461, 21477511417, 21413652269,
  21348992838, 21283522178, 21217228453, 21150098782, 21082119051, 21013273626, 20943545003, 20872913280, 20801354510, 20729409671,
  20657077031, 20584354850, 20511302967, 20437948627, 20364197410, 20290047513, 20215492847, 20140535838, 20065174626, 19989407330,
  19913232051, 19836642480, 19759641069, 19682225858, 19604394864, 19526146086, 19447472979, 19368368912, 19288840929, 19208896156,
  19128513981, 19047687546, 18966433399, 18884744647, 18802623830, 18720092638, 18637115295, 18553684657, 18469803215, 18385478398,
  18300698000, 18215459591, 18129760702, 18043598857, 17956971535, 17869881290, 17782325574, 17694296633, 17605791811, 17516813696,
  17427359599, 17337437441, 17247033839, 17156129807, 17064733283, 16972841384, 16880544802, 16787669234, 16694294963, 16600418975,
  16506038213, 16411149580, 16315749934, 16219836090, 16123404819, 16026446942, 15928965043, 15830955751, 15732415646, 15633341256,
  15533729058, 15433569287, 15332864511, 15231611045, 15129805160, 15027443044, 14924514370, 14821021694, 14716961047, 14612328370,
  14507119550, 14401330407, 14294956694, 14187994090, 14080431275, 13972270718, 13863507876, 13754138125, 13644156760, 13533558995,
  13422427730, 13310831338, 13198588474, 13085708745, 12972171867, 12857972333, 12743119924, 12627593546, 12511387399, 12394590593,
  12277101929, 12158915219, 12040024180, 11920422367, 11800103217, 11679060044, 11557303139, 11434808330, 11311568488, 11187576288,
  11062842276, 10937340762, 10811063948, 10684022531, 10556189564, 10427614230, 10298249658, 10168067583, 10037058987, 9905214581,
  9772524857, 9639000912, 9504611821, 9369347290, 9233196765, 9096149350, 8958216342, 8819363711, 8679579585, 8538851759,
  8397201957, 8254601010, 8110983517, 7966390006, 7820793983, 7674158313, 7526508832, 7377785355, 7228023282, 7077148191,
  6925181256, 6772093656, 6617864538, 6462477960, 6305909614, 6148133987, 5989132143, 5828880407, 5667354236, 5504529860,
  5340374918, 5174885321, 5008005681, 4839704108, 4669946978, 4498698485, 4325920357, 4151572729, 3975611953, 3797992501,
  3618664921, 3437587641, 3254688658, 3069906014, 2883172503, 2694414397, 2503550772, 2310492925, 2115141971, 1917391958,
  1717111315, 1514158479, 1308370580, 1099557010, 887493815, 671907187, 452461765, 228729921, 0]

private def c172_m0 : List Nat :=
[0, 169283054, 337975141, 506076281, 673586493, 840505796, 1006834207, 1172571743, 1337718420, 1502274253,
  1666239255, 1829613438, 1992396814, 2154589393, 2316191183, 2477202191, 2637622423, 2797451883, 2956690574, 3115338496,
  3273395648, 3430862027, 3587737628, 3744022444, 3899716465, 4054819680, 4209332076, 4363253635, 4516584339, 4669324166,
  4821473092, 4973031089, 5123998127, 5274374173, 5424159189, 5573353135, 5721955968, 5869967640, 6017388099, 6164217290,
  6310455152, 6456101622, 6601156631, 6745620105, 6889491965, 7032772127, 7175460501, 7317556992, 7459061498, 7599973912,
  7740294118, 7880021994, 8019157411, 8157700230, 8295650305, 8433007480, 8569771608, 8705942551, 8841520178, 8976504368,
  9110895010, 9244692004, 9377895258, 9510504687, 9642520214, 9773941769, 9904769289, 10035002719, 10164642010, 10293687121,
  10422138016, 10549994666, 10677257049, 10803925149, 10929998955, 11055478463, 11180363674, 11304654595, 11428351239, 11551453622,
  11673961768, 11795875705, 11917195465, 12037921088, 12158052616, 12277590098, 12396533585, 12514883134, 12632638806, 12749800664,
  12866368777, 12982343217, 13097724059, 13212511382, 13326705268, 13440305802, 13553313073, 13665727172, 13777548193, 13888776233,
  13999411393, 14109453774, 14218903481, 14327760620, 14436025303, 14543697640, 14650777743, 14757265727, 14863161707, 14968465801,
  15073178128, 15177298807, 15280827959, 15383765707, 15486112173, 15587867480, 15689031753, 15789605116, 15889587694, 15988979612,
  16087780995, 16185991968, 16283612656, 16380643183, 16477083673, 16572934249, 16668195034, 16762866150, 16856947718, 16950439857,
  17043342686, 17135656322, 17227380881, 17318516476, 17409063219, 17499021221, 17588390589, 17677171430, 17765363850, 17852967958,
  17939983861, 18026411662, 18112251460, 18197503352, 18282167431, 18366243786, 18449732501, 18532633660, 18614947342, 18696673621,
  18777812567, 18858364245, 18938328714, 19017706028, 19096496237, 19174699384, 19252315507, 19329344638, 19405786803, 19481642022,
  19556910308, 19631591668, 19705686101, 19779193603, 19852114162, 19924447757, 19996194362, 20067353940, 20137926448, 20207911834,
  20277310037, 20346120987, 20414344606, 20481980805, 20549029487, 20615490544, 20681363858, 20746649300, 20811346732, 20875456004,
  20938976955, 21001909411, 21064253188, 21126008087, 21187173898, 21247750397, 21307737347, 21367134496, 21425941578, 21484158313,
  21541784404, 21598819540, 21655263393, 21711115617, 21766375850, 21821043712, 21875118803, 21928600704, 21981488977, 22033783163,
  22085482783, 22136587334, 22187096290, 22237009101, 22286325192, 22335043961, 22383164780, 22430686992, 22477609909, 22523932813,
  22569654954, 22614775545, 22659293764, 22703208751, 22746519604, 22789225378, 22831325083, 22872817678, 22913702070, 22953977109,
  22993641583, 23032694212, 23071133643, 23108958439, 23146167070, 23182757900, 23218729164, 23254082230, 23288818447, 23322939147,
  23356445644, 23389339592, 23421622794, 23453296493, 23484361915, 23514820243, 23544672667, 23573920360, 23602564478, 23630606157,
  23658046491, 23684886582, 23711127514, 23736770353, 23761816147, 23786265900, 23810120573, 23833381160, 23856048692, 23878124074,
  23899608166, 23920501919, 23940806239, 23960522040, 23979650358, 23998192015, 24016147786, 24033518457, 24050304851, 24066507717,
  24082127784, 24097165764, 24111622349, 24125498213, 24138794041, 24151510500, 24163648206, 24175207757, 24186189763, 24196594815,
  24206423545, 24215676505, 24224354134, 24232456913, 24239985304, 24246940293, 24253321848, 24259130404, 24264366375, 24269030155,
  24273122118, 24276642618, 24279591988, 24281970540, 24283778531, 24285016231, 24285683890, 24285781736, 24285309976, 24284268794,
  24282658318, 24280478688, 24277730024, 24274412422, 24270525956, 24266070640, 24261046502, 24255453546, 24249291754, 24242561084,
  24235261469, 24227392818, 24218955016, 24209947882, 24200371251, 24190224932, 24179508709, 24168222339, 24156365554, 24143938568,
  24130941992, 24117375379, 24103238341, 24088530373, 24073250942, 24057399574, 24040975677, 24023978627, 24006408322, 23988264073,
  23969545158, 23950250823, 23930380281, 23909932712, 23888907261, 23867303139, 23845119419, 23822355140, 23799009303, 23775080976,
  23750569084, 23725472512, 23699790213, 23673520991, 23646663943, 23619217897, 23591181525, 23562553454, 23533332264, 23503516489,
  23473104736, 23442095440, 23410486985, 23378277704, 23345465875, 23312049853, 23278027803, 23243397834, 23208157993, 23172306466,
  23135841279, 23098760090, 23061060806, 23022741191, 22983798808, 22944231384, 22904036308, 22863211191, 22821753224, 22779659740,
  22736927918, 22693554832, 22649537481, 22604872740, 22559557354, 22513587976, 22466961142, 22419673265, 22371720641, 22323099398,
  22273805664, 22223835268, 22173183876, 22121846985, 22069819910, 22017097770, 21963675482, 21909547737, 21854708993, 21799153453,
  21742875112, 21685867581, 21628124148, 21569637749, 21510400933, 21450405821, 21389644065, 21328106789, 21265784555, 21202667214,
  21138743852, 21074002673, 21008430840, 20942014289, 20874737447, 20806582880, 20737530770, 20667557277, 20597199419, 20526455492,
  20455323764, 20383802495, 20311951524, 20239798097, 20167247792, 20094298807, 20020945054, 19947188957, 19873028657, 19798462273,
  19723487906, 19648099248, 19572298750, 19496084451, 19419454369, 19342406503, 19264934308, 19187031154, 19108704083, 19029960222,
  18950778960, 18871153438, 18791100203, 18710612364, 18629692460, 18548362180, 18466585749, 18384356023, 18301675494, 18218551589,
  18134972103, 18050934606, 17966436630, 17881475697, 17796049287, 17710159955, 17623805151, 17536977122, 17449673212, 17361896009,
  17273642824, 17184921578, 17095718888, 17006015768, 16915820156, 16825129169, 16734033499, 16642358843, 16550185485, 16457510409,
  16364330560, 16270642839, 16176444105, 16081731173, 15986500814, 15890743849, 15794462863, 15697654484, 15600315291, 15502441813,
  15404030528, 15305071669, 15205567806, 15105515253, 15004910280, 14903749076, 14802021315, 14699729551, 14596869817, 14493438052,
  14389430144, 14284841914, 14179669113, 14073907421, 13967545519, 13860585875, 13753023946, 13644855108, 13536074656, 13426677803,
  13316747450, 13206351970, 13095310018, 12983631202, 12871295236, 12758296614, 12644645117, 12530319651, 12415314416, 12299718522,
  12183430770, 12066444972, 11948754845, 11830353944, 11711235706, 11591393446, 11470837453, 11349543557, 11227504627, 11104713339,
  10981180239, 10856879638, 10731803736, 10605963232, 10479331177, 10351956755, 10223793096, 10094811933, 9965004249, 9834360755,
  9702871943, 9570548910, 9437360732, 9303297114, 9168347501, 9032500999, 8895768903, 8758117185, 8619533972, 8480007058,
  8339558168, 8198158133, 8055741552, 7912348953, 7767953843, 7622519085, 7476070516, 7328547952, 7179986791, 7030312613,
  6879546591, 6727659904, 6574631698, 6420446032, 6265078598, 6108503883, 5950702951, 5791652127, 5631326869, 5469703405,
  5306749375, 5142460690, 4976781962, 4809681302, 4641125084, 4471077504, 4299500288, 4126353572, 3951593708, 3775175168,
  3597048501, 3417172134, 3235474063, 3051892332, 2866359733, 2678802540, 2489139827, 2297282893, 2103132851, 1906583750,
  1707504019, 1505752095, 1301165108, 1093552450, 882690167, 668304451, 450059941, 227529009, 0]

private def c172_out : List Nat :=
[0, 169279236, 337967519, 506064869, 673571306, 840486848, 1006811513, 1172545317, 1337688276, 1502240405,
  1666201718, 1829572227, 1992351944, 2154540878, 2316139038, 2477146432, 2637563065, 2797388941, 2956624063, 3115268431,
  3273322044, 3430784900, 3587656993, 3743938316, 3899628861, 4054728615, 4209237565, 4363155694, 4516482984, 4669219413,
  4821364957, 4972919588, 5123883276, 5274255987, 5424037685, 5573228329, 5721827876, 5869836278, 6017253484, 6164079438,
  6310314080, 6455957346, 6601009167, 6745469470, 6889338176, 7032615200, 7175300454, 7317393841, 7458895260, 7599804603,
  7740121756, 7879846596, 8018978993, 8157518810, 8295465900, 8432820107, 8569581284, 8705749293, 8841324004, 8976305295,
  9110693055, 9244487184, 9377687590, 9510294189, 9642306903, 9773725663, 9904550406, 10034781076, 10164417625, 10293460011,
  10421908199, 10549762160, 10677021871, 10803687317, 10929758487, 11055235376, 11180117986, 11304406324, 11428100402, 11551200238,
  11673705855, 11795617280, 11916934546, 12037657693, 12157786763, 12277321805, 12396262870, 12514610015, 12632363300, 12749522790,
  12866088553, 12982060661, 13097439189, 13212224215, 13326415822, 13440014096, 13553019124, 13665430998, 13777249813, 13888475665,
  13999108655, 14109148885, 14218596458, 14327451481, 14435714066, 14543384323, 14650462364, 14756948304, 14862842259, 14968144346,
  15072854683, 15176973391, 15280500590, 15383436402, 15485780951, 15587534359, 15688696751, 15789268251, 15889248984, 15988639075,
  16087438649, 16185647831, 16283266745, 16380295516, 16476734268, 16572583125, 16667842209, 16762511641, 16856591543, 16950082034,
  17042983233, 17135295257, 17227018221, 17318152240, 17408697425, 17498653886, 17588021731, 17676801067, 17764991999, 17852594637,
  17939609088, 18026035454, 18111873836, 18197124330, 18281787028, 18365862019, 18449349388, 18532249218, 18614561589, 18696286575,
  18777424245, 18857974665, 18937937893, 19017313984, 19096102987, 19174304946, 19251919898, 19328947876, 19405388905, 19481243005,
  19556510189, 19631190464, 19705283830, 19778790282, 19851709808, 19924042388, 19995787994, 20066946591, 20137518135, 20207502574,
  20276899847, 20345709885, 20413932608, 20481567928, 20548615748, 20615075960, 20680948445, 20746233075, 20810929712, 20875038206,
  20938558396, 21001490108, 21063833157, 21125587345, 21186752462, 21247328283, 21307314572, 21366711076, 21425517530, 21483733653,
  21541359149, 21598393706, 21654836996, 21710688674, 21765948378, 21820615726, 21874690319, 21928171739, 21981059547, 22033353285,
  22085052472, 22136156606, 22186665161, 22236577587, 22285893309, 22334611726, 22382732209, 22430254100, 22477176712, 22523499328,
  22569221196, 22614341530, 22658859508, 22702774269, 22746084912, 22788790492, 22830890017, 22872382448, 22913266692, 22953541598,
  22993205955, 23032258483, 23070697827, 23108522552, 23145731127, 23182321917, 23218293156, 23253646212, 23288382434, 23322503154,
  23356009686, 23388903683, 23421186949, 23452860727, 23483926242, 23514384677, 23544237223, 23573485053, 23602129321, 23630171164,
  23657611676, 23684451959, 23710693097, 23736336156, 23761382184, 23785832185, 23809687119, 23832947980, 23855615800, 23877691483,
  23899175890, 23920069971, 23940374631, 23960090785, 23979219469, 23997761505, 24015717668, 24033088743, 24049875554, 24066078850,
  24081699360, 24096737795, 24111194847, 24125071191, 24138367511, 24151084473, 24163222694, 24174782773, 24185765319, 24196170922,
  24206000215, 24215253750, 24223931965, 24232035342, 24239564342, 24246519952, 24252902140, 24258711339, 24263947965, 24268612411,
  24272705051, 24276226239, 24279176308, 24281555570, 24283364281, 24284602713, 24285271114, 24285369713, 24284898716, 24283858308,
  24282248616, 24280069781, 24277321922, 24274005136, 24270119496, 24265665016, 24260641724, 24255049625, 24248888699, 24242158905,
  24234860176, 24226992421, 24218555524, 24209549305, 24199973599, 24189828215, 24179112936, 24167827520, 24155971698, 24143545684,
  24130550090, 24116984468, 24102848430, 24088141471, 24072863058, 24057012718, 24040589857, 24023593852, 24006024601, 23987881415,
  23969163572, 23949870318, 23930000866, 23909554395, 23888530051, 23866927044, 23844744448, 23821981301, 23798636604, 23774709426,
  23750198691, 23725103284, 23699422159, 23673154119, 23646298260, 23618853412, 23590818246, 23562191388, 23532971420, 23503156875,
  23472746359, 23441738308, 23410131106, 23377923085, 23345112524, 23311697777, 23277677011, 23243048333, 23207809791, 23171959570,
  23135495696, 23098415828, 23060717871, 23022399591, 22983458550, 22943892475, 22903698755, 22862875001, 22821418405, 22779326299,
  22736595861, 22693224166, 22649208213, 22604544877, 22559230903, 22513262944, 22466637536, 22419351092, 22371399907, 22322780110,
  22273487829, 22223518891, 22172868964, 22121533545, 22069507948, 22016787293, 21963366496, 21909240248, 21854403008, 21798848978,
  21742572153, 21685566144, 21627824239, 21569339374, 21510104098, 21450110532, 21389350328, 21327814611, 21265493941, 21202378170,
  21138456384, 21073716786, 21008146540, 20941731582, 20874456338, 20806303375, 20737252875, 20667280998, 20596924756, 20526182445,
  20455052333, 20383532680, 20311683325, 20239531513, 20166982824, 20094035455, 20020683317, 19946928836, 19872770152, 19798205384,
  19723232633, 19647845590, 19572046707, 19495834024, 19419205558, 19342159308, 19264688729, 19186787190, 19108461735, 19029719490,
  18950539843, 18870915936, 18790864317, 18710378093, 18629459804, 18548131140, 18466356325, 18384128215, 18301449301, 18218327012,
  18134749142, 18050713261, 17966216900, 17881257582, 17795832788, 17709945071, 17623591883, 17536765470, 17449463176, 17361687589,
  17273436020, 17184716390, 17095515316, 17005813812, 16915619816, 16824930445, 16733836391, 16642163351, 16549991608, 16457318148,
  16364139914, 16270453809, 16176256691, 16081545375, 15986316631, 15890561282, 15794281911, 15697475147, 15600137569, 15502265707,
  15403856037, 15304898794, 15205396546, 15105345608, 15004742251, 14903582663, 14801856517, 14699566369, 14596708250, 14493278101,
  14389271809, 14284685194, 14179514009, 14073753933, 13967393646, 13860435617, 13752875303, 13644708080, 13535929243, 13426534006,
  13316605269, 13206211405, 13095171069, 12983493868, 12871159518, 12758162512, 12644512631, 12530188781, 12415185162, 12299590884,
  12183304748, 12066320566, 11948632055, 11830232770, 11711116148, 11591275503, 11470721126, 11349428845, 11227391531, 11104601859,
  10981070375, 10856771389, 10731697102, 10605858213, 10479227774, 10351854968, 10223692924, 10094713377, 9964907309, 9834265431,
  9702778235, 9570456818, 9437270255, 9303208252, 9168260255, 9032415368, 8895684888, 8758034785, 8619453187, 8479927889,
  8339480615, 8198082196, 8055667231, 7912276248, 7767882753, 7622449611, 7476002657, 7328481708, 7179922163, 7030249600,
  6879485193, 6727600121, 6574573531, 6420389481, 6265023663, 6108450564, 5950651248, 5791602040, 5631278397, 5469656549,
  5306704135, 5142417066, 4976739954, 4809640909, 4641086307, 4471040342, 4299464742, 4126319642, 3951561394, 3775144470,
  3597019418, 3417144666, 3235448211, 3051868095, 2866337111, 2678781533, 2489120436, 2297265117, 2103116691, 1906569206,
  1707491091, 1505740783, 1301155412, 1093544370, 882683703, 668299603, 450056709, 227527393, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 568 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 438 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 99243957 100013290 1000000 tailC_130_1024 438 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 292429502534 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    292429502534 * 769333 ^ 100 ≤ 2 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 568, (runPrimalTours 568 130 1024 100 (gsInitList180 568)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 568) (b := 130) (epsP := 1024) (s_sub_b := 438) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 99243957) (bp := 100013290) (p := 769333) (q := 1000000)
    (D := 1000000000) (A := 292429502534) (B := 2) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 568 170 44000 6 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 398) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 568 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 397) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 568 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 396) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 568 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 396) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 568 172 44000 22 c171_out = c172_out := by
  have ha0 : runPrimalTours 568 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 568 172 44000 22 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 568 172 44000 t c171_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 568 172 44000 14 8 c171_out).trans
        ((congrArg (runPrimalTours 568 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 568 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 568 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 169279165 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 568 W14_D_FIN W14_EPS_172 (runCone 568 w14OuterCone c172_out) = 169279165 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 169279165 D24 (1552307 * 1552307) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 568 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 568 568 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 568 568 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 568, (gsSchedUQ24_180 568 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 568 w14OuterStages = (runPrimalTours 568 172 W14_EPS_172 22 (runPrimalTours 568 171 W14_EPS_172 2 (runPrimalTours 568 170 W14_EPS_172 6 (runPrimalTours 568 130 W14_EPS_PRE 100 (gsInitList180 568))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 568 w14OuterStages = (runPrimalTours 568 172 44000 22 (runPrimalTours 568 171 44000 2 (runPrimalTours 568 170 44000 6 (runPrimalTours 568 130 1024 100 (gsInitList180 568))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 568, (runPrimalTours 568 170 44000 6 (runPrimalTours 568 130 1024 100 (gsInitList180 568))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  have h2 : ∀ r ≤ 568, (runPrimalTours 568 171 44000 2 (runPrimalTours 568 170 44000 6 (runPrimalTours 568 130 1024 100 (gsInitList180 568)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 568 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 568) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 568) (le_refl 568)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 568) (le_refl 568)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 169279165 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 568 W14_D_FIN W14_EPS_172
            (runCone 568 w14OuterCone (gsSchedUQ24_180 568 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 568 W14_D_FIN W14_EPS_172 (runCone 568 w14OuterCone c172_out) := hmono_n
      _ = 169279165 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((169279165 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1552307 * 1552307 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
