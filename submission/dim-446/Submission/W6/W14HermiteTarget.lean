import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 446` Hermite Multiplier (`gamma = 535051 / 10000 = 53.505100`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x22` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `133538276` (`gamma_exact = 53.503697 <= 53.505100`).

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
def W14_GAMMA_NUM : Nat := 535051
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 22 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨172, 172, W14_EPS_172⟩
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
[0, 1124020160, 2242988544, 3356905152, 4465769984, 5569583040, 6668344320, 7762053824, 8850711552, 9934317504,
  11012871680, 12086374080, 13154824704, 14218223552, 15276570624, 16329865920, 17378109440, 18421301184, 19459441152, 20492529344,
  21520565760, 22543550400, 23561483264, 24574364352, 25582193664, 26584971200, 27582696960, 28575370944, 29562993152, 30545563584,
  31523082240, 32495549120, 33462964224, 34425327552, 35382639104, 36334898880, 37282106880, 38224263104, 39161367552, 40093420224,
  41020421120, 41942370240, 42859267584, 43771113152, 44677906944, 45579648960, 46476339200, 47367977664, 48254564352, 49136099264,
  50012582400, 50884013760, 51750393344, 52611721152, 53467997184, 54319221440, 55165393920, 56006514624, 56842583552, 57673600704,
  58499566080, 59320479680, 60136341504, 60947151552, 61752909824, 62553616320, 63349271040, 64139873984, 64925425152, 65705924544,
  66481372160, 67251768000, 68017112064, 68777404352, 69532644864, 70282833600, 71027970560, 71768055744, 72503089152, 73233070784,
  73958000640, 74677878720, 75392705024, 76102479552, 76807202304, 77506873280, 78201492480, 78891059904, 79575575552, 80255039424,
  80929451520, 81598811840, 82263120384, 82922377152, 83576582144, 84225735360, 84869836800, 85508886464, 86142884352, 86771830464,
  87395724800, 88014567360, 88628358144, 89237097152, 89840784384, 90439419840, 91033003520, 91621535424, 92205015552, 92783443904,
  93356820480, 93925145280, 94488418304, 95046639552, 95599809024, 96147926720, 96690992640, 97229006784, 97761969152, 98289879744,
  98812738560, 99330545600, 99843300864, 100351004352, 100853656064, 101351256000, 101843804160, 102331300544, 102813745152, 103291137984,
  103763479040, 104230768320, 104693005824, 105150191552, 105602325504, 106049407680, 106491438080, 106928416704, 107360343552, 107787218624,
  108209041920, 108625813440, 109037533184, 109444201152, 109845817344, 110242381760, 110633894400, 111020355264, 111401764352, 111778121664,
  112149427200, 112515680960, 112876882944, 113233033152, 113584131584, 113930178240, 114271173120, 114607116224, 114938007552, 115263847104,
  115584634880, 115900370880, 116211055104, 116516687552, 116817268224, 117112797120, 117403274240, 117688699584, 117969073152, 118244394944,
  118514664960, 118779883200, 119040049664, 119295164352, 119545227264, 119790238400, 120030197760, 120265105344, 120494961152, 120719765184,
  120939517440, 121154217920, 121363866624, 121568463552, 121768008704, 121962502080, 122151943680, 122336333504, 122515671552, 122689957824,
  122859192320, 123023375040, 123182505984, 123336585152, 123485612544, 123629588160, 123768512000, 123902384064, 124031204352, 124154972864,
  124273689600, 124387354560, 124495967744, 124599529152, 124698038784, 124791496640, 124879902720, 124963257024, 125041559552, 125114810304,
  125183009280, 125246156480, 125304251904, 125357295552, 125405287424, 125448227520, 125486115840, 125518952384, 125546737152, 125569470144,
  125587151360, 125599780800, 125607358464, 125609884352, 125607358464, 125599780800, 125587151360, 125569470144, 125546737152, 125518952384,
  125486115840, 125448227520, 125405287424, 125357295552, 125304251904, 125246156480, 125183009280, 125114810304, 125041559552, 124963257024,
  124879902720, 124791496640, 124698038784, 124599529152, 124495967744, 124387354560, 124273689600, 124154972864, 124031204352, 123902384064,
  123768512000, 123629588160, 123485612544, 123336585152, 123182505984, 123023375040, 122859192320, 122689957824, 122515671552, 122336333504,
  122151943680, 121962502080, 121768008704, 121568463552, 121363866624, 121154217920, 120939517440, 120719765184, 120494961152, 120265105344,
  120030197760, 119790238400, 119545227264, 119295164352, 119040049664, 118779883200, 118514664960, 118244394944, 117969073152, 117688699584,
  117403274240, 117112797120, 116817268224, 116516687552, 116211055104, 115900370880, 115584634880, 115263847104, 114938007552, 114607116224,
  114271173120, 113930178240, 113584131584, 113233033152, 112876882944, 112515680960, 112149427200, 111778121664, 111401764352, 111020355264,
  110633894400, 110242381760, 109845817344, 109444201152, 109037533184, 108625813440, 108209041920, 107787218624, 107360343552, 106928416704,
  106491438080, 106049407680, 105602325504, 105150191552, 104693005824, 104230768320, 103763479040, 103291137984, 102813745152, 102331300544,
  101843804160, 101351256000, 100853656064, 100351004352, 99843300864, 99330545600, 98812738560, 98289879744, 97761969152, 97229006784,
  96690992640, 96147926720, 95599809024, 95046639552, 94488418304, 93925145280, 93356820480, 92783443904, 92205015552, 91621535424,
  91033003520, 90439419840, 89840784384, 89237097152, 88628358144, 88014567360, 87395724800, 86771830464, 86142884352, 85508886464,
  84869836800, 84225735360, 83576582144, 82922377152, 82263120384, 81598811840, 80929451520, 80255039424, 79575575552, 78891059904,
  78201492480, 77506873280, 76807202304, 76102479552, 75392705024, 74677878720, 73958000640, 73233070784, 72503089152, 71768055744,
  71027970560, 70282833600, 69532644864, 68777404352, 68017112064, 67251768000, 66481372160, 65705924544, 64925425152, 64139873984,
  63349271040, 62553616320, 61752909824, 60947151552, 60136341504, 59320479680, 58499566080, 57673600704, 56842583552, 56006514624,
  55165393920, 54319221440, 53467997184, 52611721152, 51750393344, 50884013760, 50012582400, 49136099264, 48254564352, 47367977664,
  46476339200, 45579648960, 44677906944, 43771113152, 42859267584, 41942370240, 41020421120, 40093420224, 39161367552, 38224263104,
  37282106880, 36334898880, 35382639104, 34425327552, 33462964224, 32495549120, 31523082240, 30545563584, 29562993152, 28575370944,
  27582696960, 26584971200, 25582193664, 24574364352, 23561483264, 22543550400, 21520565760, 20492529344, 19459441152, 18421301184,
  17378109440, 16329865920, 15276570624, 14218223552, 13154824704, 12086374080, 11012871680, 9934317504, 8850711552, 7762053824,
  6668344320, 5569583040, 4465769984, 3356905152, 2242988544, 1124020160, 0]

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
[0, 161359047, 321998892, 481919575, 641121136, 799603614, 957367049, 1114411481, 1270736950, 1426343496,
  1581231158, 1735399975, 1888849985, 2041581226, 2193593735, 2344887548, 2495462701, 2645319228, 2794457161, 2942876532,
  3090577372, 3237559708, 3383823567, 3529368974, 3674195950, 3818304517, 3961694691, 4104366488, 4246319920, 4387554996,
  4528071723, 4667870102, 4806950133, 4945311811, 5082955127, 5219880067, 5356086614, 5491574745, 5626344433, 5760395644,
  5893728339, 6026342474, 6158237998, 6289414852, 6419872973, 6549612287, 6678632715, 6806934169, 6934516551, 7061379756,
  7187523667, 7312948158, 7437653092, 7561638320, 7684903680, 7807448998, 7929274085, 8050378738, 8170762735, 8290425839,
  8409367829, 8527588504, 8645087678, 8761865184, 8877920869, 8993254596, 9107866249, 9221755723, 9334922927, 9447367785,
  9559090235, 9670090228, 9780367729, 9889922716, 9998755178, 10106865118, 10214252550, 10320917498, 10426859999, 10532080099,
  10636577855, 10740353334, 10843406611, 10945737771, 11047346908, 11148234124, 11248399529, 11347843241, 11446565384, 11544566090,
  11641845497, 11738403750, 11834241000, 11929357402, 12023753117, 12117428311, 12210383154, 12302617820, 12394132488, 12484927338,
  12575002561, 12664358358, 12752994933, 12840912491, 12928111237, 13014591377, 13100353117, 13185396663, 13269722221, 13353330000,
  13436220208, 13518393050, 13599848731, 13680587451, 13760609408, 13839914796, 13918503807, 13996376629, 14073533444, 14149974430,
  14225699761, 14300709605, 14375004124, 14448583474, 14521447805, 14593597263, 14665031987, 14735752109, 14805757750, 14875049025,
  14943626037, 15011488882, 15078637644, 15145072398, 15210793207, 15275800122, 15340093183, 15403672418, 15466537841, 15528689453,
  15590127242, 15650851182, 15710861231, 15770157331, 15828739407, 15886607368, 15943761105, 16000200491, 16055925380, 16110935607,
  16165230985, 16218811307, 16271676344, 16323825844, 16375259533, 16425977109, 16475978248, 16525262597, 16573829776, 16621679378,
  16668810964, 16715224067, 16760918186, 16805892787, 16850147301, 16893681122, 16936493605, 16978584066, 17019951778, 17060595969,
  17100515823, 17139710474, 17178179005, 17215920445, 17252933766, 17289217878, 17324771628, 17359593793, 17393683078, 17427038108,
  17459657423, 17491539473, 17522682606, 17553085061, 17582744957, 17611660277, 17639828851, 17667248335, 17693916174, 17719834492,
  17745005456, 17769431114, 17793113352, 17816054104, 17838255265, 17859719414, 17880447769, 17900442157, 17919704367, 17938236151,
  17956039224, 17973115263, 17989465909, 18005092764, 18019997347, 18034181187, 18047645774, 18060392560, 18072422960, 18083738351,
  18094340024, 18104229280, 18113407381, 18121875551, 18129634976, 18136686753, 18143031990, 18148671756, 18153607081, 18157838956,
  18161368331, 18164196116, 18166323182, 18167750305, 18168478275, 18168507841, 18167839710, 18166474548, 18164412979, 18161656259,
  18158206162, 18154063053, 18149227367, 18143699380, 18137479325, 18130567507, 18122964067, 18114669100, 18105683387, 18096006922,
  18085639654, 18074581484, 18062832262, 18050391791, 18037259824, 18023436194, 18008920549, 17993712487, 17977811551, 17961217370,
  17943929377, 17925946950, 17907269555, 17887896453, 17867827291, 17847061358, 17825597730, 17803435421, 17780573382, 17757010499,
  17732745752, 17707777890, 17682105594, 17655727473, 17628642063, 17600847999, 17572343665, 17543127365, 17513197324, 17482551946,
  17451189425, 17419107464, 17386304097, 17352777168, 17318524254, 17283543149, 17247831200, 17211386048, 17174204780, 17136284668,
  17097622783, 17058216060, 17018061333, 16977155276, 16935494390, 16893075060, 16849893516, 16805945828, 16761227915, 16715735477,
  16669464218, 16622409448, 16574566269, 16525929562, 16476493973, 16426253895, 16375203459, 16323336505, 16270646572, 16217126868,
  16162770334, 16107569415, 16051516137, 15994602071, 15936818289, 15878155310, 15818603047, 15758150730, 15696786862, 15634499025,
  15571273813, 15507096675, 15441951714, 15375821444, 15308686424, 15240524810, 15171311691, 15101017371, 15030247402, 14959009708,
  14887290908, 14815072019, 14742360982, 14669154917, 14595544518, 14521355486, 14446668106, 14371479367, 14295786215, 14219585556,
  14142874251, 14065649119, 13987906933, 13909638518, 13830846462, 13751527397, 13671677905, 13591294520, 13510373721, 13428905747,
  13346893169, 13264332307, 13181219435, 13097550745, 13013315915, 12928517504, 12843151548, 12757213991, 12670700725, 12583607575,
  12495930297, 12407664576, 12318799097, 12229336333, 12139271746, 12048600718, 11957318548, 11865420455, 11772989345, 11680093596,
  11586551869, 11492373777, 11397539041, 11302042161, 11205892924, 11109070242, 11011568321, 10913476278, 10814692921, 10715212069,
  10615027446, 10514132615, 10412521020, 10310185983, 10207137802, 10103352315, 9998822400, 9893540740, 9787517891, 9680728173,
  9573163795, 9464835466, 9355716248, 9245855334, 9135205865, 9023739585, 8911447489, 8798320300, 8684348521, 8569543262,
  8453873611, 8337329288, 8219899751, 8101574121, 7982363708, 7862234499, 7741174638, 7619171936, 7496248135, 7372374084,
  7247484401, 7121619635, 6994753312, 6866848318, 6737930513, 6607939735, 6476911410, 6344771141, 6211540130, 6077189585,
  5941698683, 5805051515, 5667223807, 5528190081, 5387931441, 5246424252, 5103644014, 4959567003, 4814160909, 4667421694,
  4519294028, 4369746082, 4218744298, 4066252942, 3912233819, 3756647149, 3599449378, 3440595080, 3280034916, 3117727439,
  2953600787, 2787593160, 2619637530, 2449660376, 2277581008, 2103311000, 1926751791, 1747797821, 1566317995, 1382171349,
  1195195779, 1005201701, 811966593, 615218795, 414626528, 209769327, 0]

private def eVec130 : List Nat :=
[0, 10960058, 21870677, 32731495, 43542155, 54302303, 65011590, 75669670, 86276203, 96830852,
  107333284, 117783172, 128180190, 138524018, 148814341, 159050847, 169233227, 179361178, 189434400, 199452597,
  209415478, 219322756, 229174145, 238969368, 248708147, 258390211, 268015293, 277583128, 287093456, 296546021,
  305940571, 315276858, 324554635, 333773664, 342933706, 352034529, 361075902, 370057601, 378979402, 387841089,
  396642444, 405383259, 414063325, 422682439, 431240400, 439737013, 448172082, 456545421, 464856841, 473106161,
  481293203, 489417789, 497479749, 505478914, 513415118, 521288200, 529098001, 536844366, 544527143, 552146183,
  559701345, 567192492, 574619492, 581982222, 589280562, 596514399, 603683624, 610788136, 617827837, 624802635,
  631712445, 638557185, 645336778, 652051153, 658700245, 665283991, 671802336, 678255227, 684642617, 690964465,
  697220731, 703411382, 709536389, 715595727, 721589377, 727517320, 733379546, 739176045, 744906815, 750571854,
  756171166, 761704759, 767172645, 772574838, 777911356, 783182224, 788387465, 793527109, 798601190, 803609743,
  808552808, 813430428, 818242647, 822989517, 827671088, 832287416, 836838560, 841324580, 845745541, 850101510,
  854392557, 858618754, 862780177, 866876903, 870909014, 874876593, 878779725, 882618499, 886393005, 890103337,
  893749590, 897331863, 900850254, 904304868, 907695807, 911023180, 914287094, 917487661, 920624994, 923699208,
  926710420, 929658749, 932544315, 935367242, 938127654, 940825677, 943461439, 946035070, 948546702, 950996467,
  953384501, 955710940, 957975921, 960179584, 962322071, 964403522, 966424083, 968383898, 970283115, 972121880,
  973900343, 975618654, 977276966, 978875432, 980414204, 981893440, 983313295, 984673926, 985975494, 987218156,
  988402075, 989527412, 990594329, 991602991, 992553562, 993446208, 994281095, 995058390, 995778263, 996440881,
  997046415, 997595035, 998086913, 998522220, 998901130, 999223815, 999490451, 999701212, 999856273, 999955810,
  1000000000, 999989020, 999923048, 999802263, 999626842, 999396965, 999112812, 998774563, 998382399, 997936734,
  997437981, 996886547, 996282837, 995627254, 994920197, 994162061, 993353241, 992494124, 991585100, 990626550,
  989618857, 988562398, 987457548, 986304680, 985104163, 983856364, 982561646, 981220370, 979832894, 978399574,
  976920763, 975396810, 973828062, 972214864, 970557559, 968856485, 967111978, 965324374, 963494004, 961621196,
  959706277, 957749571, 955751399, 953712081, 951631933, 949511268, 947350399, 945149635, 942909283, 940629647,
  938311030, 935953731, 933558048, 931124276, 928652708, 926143635, 923597345, 921014125, 918394259, 915738029,
  913045713, 910317591, 907553937, 904755025, 901921125, 899052508, 896149440, 893212186, 890241009, 887236170,
  884197928, 881126540, 878022260, 874885343, 871716038, 868514596, 865281263, 862016285, 858719904, 855392363,
  852033902, 848644757, 845225166, 841775362, 838295578, 834786044, 831246990, 827678641, 824081225, 820454963,
  816800079, 813116792, 809405321, 805665883, 801898692, 798103962, 794281906, 790432732, 786556651, 782653868,
  778724590, 774769019, 770787359, 766779810, 762746571, 758687840, 754603812, 750494683, 746360645, 742201891,
  738018610, 733810990, 729579220, 725323485, 721043969, 716740855, 712414324, 708064558, 703691734, 699296030,
  694877622, 690436685, 685973391, 681487913, 676980422, 672451087, 667900075, 663327554, 658733689, 654118644,
  649482583, 644825666, 640148054, 635449907, 630731383, 625992637, 621233826, 616455105, 611676384, 606897663,
  602118942, 597340221, 592561500, 587782779, 583004058, 578225337, 573446616, 568667895, 563889174, 559110453,
  554331732, 549553011, 544774290, 539995569, 535216848, 530438127, 525659406, 520880685, 516101964, 511323243,
  506544522, 501765801, 496987080, 492208359, 487429638, 482650917, 477872196, 473093475, 468314754, 463536033,
  458757312, 453978590, 449199868, 444421146, 439642424, 434863702, 430084980, 425306258, 420527536, 415748814,
  410970092, 406191370, 401412648, 396633926, 391855204, 387076482, 382297760, 377519038, 372740316, 367961594,
  363182872, 358404150, 353625428, 348846706, 344067984, 339289262, 334510540, 329731818, 324953096, 320174374,
  315395652, 310616930, 305838208, 301059486, 296280764, 291502042, 286723320, 281944598, 277165876, 272387154,
  267608432, 262829710, 258050988, 253272266, 248493544, 243714822, 238936100, 234157378, 229378656, 224599934,
  219821212, 215042490, 210263768, 205485046, 200706324, 195927602, 191148880, 186370158, 181591436, 176812714,
  172033992, 167255270, 162476548, 157697826, 152919104, 148140382, 143361660, 138582938, 133804216, 129025494,
  124246772, 119468050, 114689328, 109910606, 105131884, 100353162, 95574440, 90795718, 86016996, 81238274,
  76459552, 71680830, 66902108, 62123386, 57344664, 52565942, 47787220, 43008498, 38229776, 33451054,
  28672332, 23893610, 19114888, 14336166, 9557444, 4778722, 0]

private def u130 : List Nat :=
[0, 161359048, 321998893, 481919576, 641121137, 799603615, 957367050, 1114411482, 1270736951, 1426343497,
  1581231159, 1735399976, 1888849986, 2041581227, 2193593736, 2344887549, 2495462702, 2645319229, 2794457162, 2942876533,
  3090577373, 3237559709, 3383823568, 3529368975, 3674195951, 3818304518, 3961694692, 4104366489, 4246319921, 4387554997,
  4528071724, 4667870103, 4806950134, 4945311812, 5082955128, 5219880068, 5356086615, 5491574746, 5626344434, 5760395645,
  5893728340, 6026342475, 6158237999, 6289414853, 6419872974, 6549612288, 6678632716, 6806934170, 6934516552, 7061379757,
  7187523668, 7312948159, 7437653093, 7561638322, 7684903682, 7807449000, 7929274087, 8050378740, 8170762737, 8290425841,
  8409367831, 8527588506, 8645087680, 8761865186, 8877920871, 8993254598, 9107866251, 9221755725, 9334922929, 9447367787,
  9559090237, 9670090230, 9780367731, 9889922718, 9998755180, 10106865120, 10214252552, 10320917500, 10426860001, 10532080101,
  10636577857, 10740353336, 10843406613, 10945737773, 11047346910, 11148234126, 11248399531, 11347843243, 11446565386, 11544566092,
  11641845499, 11738403752, 11834241002, 11929357404, 12023753119, 12117428313, 12210383156, 12302617822, 12394132490, 12484927340,
  12575002563, 12664358360, 12752994935, 12840912493, 12928111239, 13014591379, 13100353119, 13185396665, 13269722223, 13353330002,
  13436220210, 13518393052, 13599848733, 13680587453, 13760609410, 13839914798, 13918503809, 13996376631, 14073533446, 14149974432,
  14225699763, 14300709607, 14375004126, 14448583476, 14521447807, 14593597265, 14665031989, 14735752111, 14805757752, 14875049027,
  14943626039, 15011488884, 15078637646, 15145072400, 15210793209, 15275800124, 15340093185, 15403672420, 15466537843, 15528689455,
  15590127244, 15650851184, 15710861233, 15770157333, 15828739409, 15886607370, 15943761107, 16000200493, 16055925382, 16110935609,
  16165230987, 16218811309, 16271676346, 16323825846, 16375259535, 16425977111, 16475978250, 16525262599, 16573829778, 16621679380,
  16668810966, 16715224069, 16760918188, 16805892789, 16850147303, 16893681124, 16936493607, 16978584068, 17019951780, 17060595971,
  17100515825, 17139710476, 17178179007, 17215920447, 17252933768, 17289217880, 17324771630, 17359593795, 17393683080, 17427038110,
  17459657425, 17491539475, 17522682608, 17553085063, 17582744959, 17611660279, 17639828853, 17667248337, 17693916176, 17719834494,
  17745005458, 17769431116, 17793113354, 17816054106, 17838255267, 17859719416, 17880447771, 17900442159, 17919704369, 17938236153,
  17956039226, 17973115265, 17989465911, 18005092766, 18019997349, 18034181189, 18047645776, 18060392562, 18072422962, 18083738353,
  18094340026, 18104229282, 18113407383, 18121875553, 18129634978, 18136686755, 18143031992, 18148671758, 18153607083, 18157838958,
  18161368333, 18164196118, 18166323184, 18167750307, 18168478277, 18168507843, 18167839712, 18166474550, 18164412981, 18161656261,
  18158206164, 18154063055, 18149227369, 18143699382, 18137479327, 18130567509, 18122964069, 18114669102, 18105683389, 18096006924,
  18085639656, 18074581486, 18062832264, 18050391793, 18037259826, 18023436196, 18008920551, 17993712489, 17977811553, 17961217372,
  17943929379, 17925946952, 17907269557, 17887896455, 17867827293, 17847061360, 17825597732, 17803435423, 17780573384, 17757010501,
  17732745754, 17707777892, 17682105596, 17655727475, 17628642065, 17600848001, 17572343667, 17543127367, 17513197326, 17482551948,
  17451189427, 17419107466, 17386304099, 17352777170, 17318524256, 17283543151, 17247831202, 17211386050, 17174204782, 17136284670,
  17097622785, 17058216062, 17018061335, 16977155278, 16935494392, 16893075062, 16849893518, 16805945830, 16761227917, 16715735479,
  16669464220, 16622409450, 16574566271, 16525929564, 16476493975, 16426253897, 16375203461, 16323336507, 16270646574, 16217126870,
  16162770336, 16107569417, 16051516139, 15994602073, 15936818291, 15878155312, 15818603049, 15758150732, 15696786864, 15634499027,
  15571273815, 15507096677, 15441951716, 15375821446, 15308686426, 15240524812, 15171311693, 15101017373, 15030247404, 14959009710,
  14887290910, 14815072021, 14742360984, 14669154919, 14595544520, 14521355488, 14446668108, 14371479369, 14295786217, 14219585558,
  14142874253, 14065649121, 13987906935, 13909638520, 13830846464, 13751527399, 13671677907, 13591294522, 13510373723, 13428905749,
  13346893171, 13264332309, 13181219436, 13097550746, 13013315916, 12928517505, 12843151549, 12757213992, 12670700726, 12583607576,
  12495930298, 12407664577, 12318799098, 12229336334, 12139271747, 12048600719, 11957318549, 11865420456, 11772989346, 11680093597,
  11586551870, 11492373778, 11397539042, 11302042162, 11205892925, 11109070243, 11011568322, 10913476279, 10814692922, 10715212070,
  10615027447, 10514132616, 10412521021, 10310185984, 10207137803, 10103352316, 9998822401, 9893540741, 9787517892, 9680728174,
  9573163796, 9464835467, 9355716249, 9245855335, 9135205866, 9023739586, 8911447490, 8798320301, 8684348522, 8569543263,
  8453873612, 8337329289, 8219899752, 8101574122, 7982363709, 7862234500, 7741174639, 7619171937, 7496248136, 7372374085,
  7247484402, 7121619636, 6994753313, 6866848319, 6737930514, 6607939736, 6476911411, 6344771142, 6211540131, 6077189586,
  5941698684, 5805051516, 5667223808, 5528190082, 5387931442, 5246424253, 5103644015, 4959567004, 4814160910, 4667421695,
  4519294029, 4369746083, 4218744299, 4066252943, 3912233820, 3756647150, 3599449379, 3440595081, 3280034917, 3117727440,
  2953600788, 2787593161, 2619637531, 2449660377, 2277581009, 2103311001, 1926751792, 1747797822, 1566317996, 1382171350,
  1195195780, 1005201702, 811966594, 615218796, 414626529, 209769328, 0]

private def c172_m0 : List Nat :=
[0, 133539303, 266488581, 398847958, 530617556, 661797497, 792387902, 922388890, 1051800580, 1180623089,
  1308856532, 1436501024, 1563556676, 1690023598, 1815901898, 1941191683, 2065893058, 2190006133, 2313531015, 2436467806,
  2558816607, 2680577513, 2801750618, 2922336010, 3042333773, 3161743992, 3280566745, 3398802107, 3516450147, 3633510930,
  3749984516, 3865870958, 3981170306, 4095882604, 4210007889, 4323546193, 4436497542, 4548861956, 4660639448, 4771830025,
  4882433687, 4992450428, 5101880237, 5210723094, 5318978971, 5426647832, 5533729634, 5640224324, 5746131842, 5851452119,
  5956185075, 6060330622, 6163888662, 6266859087, 6369241780, 6471036612, 6572243444, 6672862127, 6772892499, 6872334387,
  6971187606, 7069451958, 7167127232, 7264213204, 7360709637, 7456616279, 7551932865, 7646659114, 7740794729, 7834339399,
  7927292796, 8019654575, 8111424373, 8202601809, 8293186484, 8383177979, 8472575856, 8561379657, 8649588901, 8737203085,
  8824221684, 8910644148, 8996469902, 9081698344, 9166328845, 9250360749, 9333793368, 9416625984, 9498857845, 9580488166,
  9661516125, 9741940861, 9821761473, 9900977015, 9979586497, 10057588879, 10134983067, 10211767911, 10287942199, 10363504652,
  10438453916, 10512788554, 10586507036, 10659607726, 10732088860, 10803951805, 10875197910, 10945828507, 11015844909, 11085248771,
  11154041895, 11222225525, 11289800887, 11356769163, 11423131545, 11488889204, 11554043296, 11618594957, 11682545282, 11745895372,
  11808646311, 11870799165, 11932354983, 11993314768, 12053679481, 12113450116, 12172627704, 12231213150, 12289207314, 12346611147,
  12403425554, 12459651450, 12515289871, 12570341638, 12624807527, 12678688323, 12731984850, 12784697856, 12836828071, 12888376206,
  12939342954, 12989728988, 13039534994, 13088761637, 13137409535, 13185479285, 13232971497, 13279886762, 13326225712, 13371988900,
  13417176763, 13461789782, 13505828420, 13549293664, 13592185481, 13634504305, 13676250551, 13717424612, 13758026863, 13798057658,
  13837517329, 13876406188, 13914724493, 13952472514, 13989650500, 14026258679, 14062297258, 14097766422, 14132666298, 14166997027,
  14200758727, 14233951496, 14266575407, 14298630474, 14330116724, 14361034163, 14391382772, 14421162508, 14450373305, 14479015072,
  14507087694, 14534590990, 14561524794, 14587888916, 14613683140, 14638907223, 14663560896, 14687644374, 14711158267, 14734102129,
  14756475571, 14778278089, 14799509149, 14820168278, 14840254883, 14859768340, 14878708548, 14897074817, 14914866425, 14932082619,
  14948722611, 14964785581, 14980270674, 14995177101, 15009503935, 15023250215, 15036414942, 15048997184, 15060995866, 15072409872,
  15083238157, 15093479524, 15103133069, 15112197621, 15120671852, 15128554388, 15135843810, 15142538652, 15148637521, 15154138851,
  15159041027, 15163342381, 15167041192, 15170135814, 15172624414, 15174505099, 15175775916, 15176435052, 15176480532, 15175910014,
  15174721405, 15172912470, 15170480772, 15167424036, 15163739653, 15159425233, 15154477968, 15148895189, 15142674076, 15135811703,
  15128305070, 15120151051, 15111346391, 15101887743, 15091771643, 15080994504, 15069552622, 15057442125, 15044659141, 15031199498,
  15017058864, 15002232735, 14986716425, 14970505054, 14953593539, 14935976571, 14917648608, 14898603852, 14878836299, 14858339559,
  14837106921, 14815131320, 14792405306, 14768921000, 14744670053, 14719643590, 14693832173, 14667225652, 14639813114, 14611582762,
  14582521759, 14552616042, 14521850037, 14490206310, 14457665044, 14424202398, 14390355388, 14356122308, 14321501427, 14286491005,
  14251150881, 14215508301, 14179468844, 14143030707, 14106187801, 14068942551, 14031293098, 13993237562, 13954774042, 13915896231,
  13876606580, 13836903128, 13796783894, 13756246876, 13715285528, 13673893221, 13632076997, 13589843983, 13547173568, 13504058893,
  13460516505, 13416539513, 13372130456, 13327311023, 13282045439, 13236326560, 13190156878, 13143543820, 13096475181, 13048948531,
  13000961402, 12952511316, 12903595753, 12854217268, 12804373311, 12754056129, 12703263066, 12651996710, 12600254373, 12548043974,
  12495352132, 12442159859, 12388475095, 12334294955, 12279710133, 12224546325, 12168883814, 12112719585, 12056050583, 11998873709,
  11941185822, 11882983737, 11824264225, 11765018107, 11705247968, 11644950436, 11584122090, 11522759460, 11460859022, 11398411010,
  11335417994, 11271876288, 11207782163, 11143131806, 11077914892, 11012133976, 10945785089, 10878864172, 10811367112, 10743289729,
  10674627775, 10605376930, 10535525875, 10465077078, 10394025996, 10322368005, 10250098400, 10177212394, 10103792888, 10029908255,
  9955377151, 9880209182, 9804384063, 9727896289, 9650755640, 9572941022, 9494446634, 9415361588, 9335584683, 9255109732,
  9173930452, 9092040398, 9009433007, 8926101594, 8842056448, 8757273399, 8671745317, 8585464877, 8498442624, 8410652870,
  8322087815, 8232758158, 8142636951, 8051773376, 7960120564, 7867650248, 7774353412, 7680220766, 7585242801, 7489430615,
  7392753284, 7295200513, 7196761747, 7097426092, 6997204844, 6896063973, 6793991607, 6690975540, 6587037497, 6482148310,
  6376242576, 6269360824, 6161476561, 6052552650, 5942614928, 5831603211, 5719552898, 5606389567, 5492134392, 5376758552,
  5260241194, 5142566376, 5023709790, 4903645922, 4782355838, 4659815862, 4536001451, 4410888834, 4284445652, 4156667814,
  4027499934, 3896910121, 3764864751, 3631328018, 3496261650, 3359625781, 3221376764, 3081469071, 2939853251, 2796487731,
  2651300507, 2504229623, 2355207871, 2204161525, 2051009659, 1895663572, 1738024377, 1577986124, 1415417240, 1250176163,
  1082100024, 910998213, 736646778, 558771909, 377038246, 191018161, 0]

private def c172_out : List Nat :=
[0, 133538278, 266486538, 398844902, 530613494, 661792435, 792381846, 922381846, 1051792555, 1180614089,
  1308846564, 1436490093, 1563544789, 1690010762, 1815888120, 1941176968, 2065877413, 2189989565, 2313513530, 2436449411,
  2558797308, 2680557317, 2801729530, 2922314037, 3042310922, 3161720269, 3280542157, 3398776660, 3516423848, 3633483786,
  3749956533, 3865842143, 3981140666, 4095852145, 4209976618, 4323514117, 4436464667, 4548828289, 4660604995, 4771794793,
  4882397682, 4992413658, 5101842708, 5210684812, 5318939943, 5426608065, 5533689134, 5640183099, 5746089898, 5851409462,
  5956141712, 6060286560, 6163843908, 6266813648, 6369195662, 6470989821, 6572195987, 6672814011, 6772843731, 6872284974,
  6971137554, 7069401274, 7167075923, 7264161276, 7360657097, 7456563134, 7551879121, 7646604778, 7740739808, 7834283900,
  7927236725, 8019597939, 8111367178, 8202544062, 8293128192, 8383119149, 8472516495, 8561319771, 8649528496, 8737142169,
  8824160263, 8910582229, 8996407491, 9081635448, 9166265471, 9250296903, 9333729056, 9416561213, 9498792622, 9580422498,
  9661450018, 9741874322, 9821694508, 9900909631, 9979518701, 10057520677, 10134914466, 10211698917, 10287872819, 10363434892,
  10438383783, 10512718054, 10586436176, 10659536513, 10732017300, 10803879904, 10875125675, 10945755944, 11015772025, 11085175572,
  11153968388, 11222151716, 11289726781, 11356694767, 11423056864, 11488814245, 11553968065, 11618519460, 11682469525, 11745819361,
  11808570052, 11870722664, 11932278246, 11993237801, 12053602289, 12113372705, 12172550080, 12231135319, 12289129281, 12346532918,
  12403347134, 12459572845, 12515211086, 12570262679, 12624728400, 12678609033, 12731905403, 12784618257, 12836748325, 12888296319,
  12939262931, 12989648834, 13039454714, 13088681236, 13137329018, 13185398658, 13232890765, 13279805929, 13326144784, 13371907881,
  13417095658, 13461708597, 13505747160, 13549212333, 13592104084, 13634422847, 13676169036, 13717343046, 13757945251, 13797976004,
  13837435638, 13876324465, 13914642742, 13952390739, 13989568706, 14026176871, 14062215441, 14097684600, 14132584475, 14166915207,
  14200676916, 14233869697, 14266493625, 14298548713, 14330034989, 14360952458, 14391301101, 14421080876, 14450291716, 14478933530,
  14507006203, 14534509554, 14561443418, 14587807604, 14613601896, 14638826051, 14663479800, 14687563358, 14711077335, 14734021285,
  14756394819, 14778197432, 14799428592, 14820087825, 14840174537, 14859688105, 14878628428, 14896994815, 14914786545, 14932002865,
  14948642987, 14964706091, 14980191322, 14995097890, 15009424869, 15023171297, 15036336176, 15048918573, 15060917413, 15072331582,
  15083160033, 15093401569, 15103055287, 15112120016, 15120594427, 15128477146, 15135766755, 15142461787, 15148560849, 15154062376,
  15158964752, 15163266309, 15166965326, 15170060158, 15172548970, 15174429871, 15175700908, 15176360266, 15176405972, 15175835683,
  15174647306, 15172838606, 15170407146, 15167350651, 15163666512, 15159352339, 15154405324, 15148822798, 15142601941, 15135739828,
  15128233457, 15120079703, 15111275311, 15101816934, 15091701108, 15080924246, 15069482643, 15057372428, 15044589729, 15031130374,
  15016990030, 15002164194, 14986648180, 14970437108, 14953525894, 14935909230, 14917581574, 14898537128, 14878769887, 14858273462,
  14837041141, 14815065861, 14792340169, 14768856188, 14744605569, 14719579437, 14693768353, 14667162167, 14639749966, 14611519954,
  14582459294, 14552553922, 14521788265, 14490144889, 14457603976, 14424141685, 14390295030, 14356062305, 14321441779, 14286431712,
  14251091943, 14215449718, 14179410616, 14142972834, 14106130283, 14068885388, 14031236290, 13993181109, 13954717944, 13915840488,
  13876551192, 13836848095, 13796729216, 13756192553, 13715231560, 13673839608, 13632023739, 13589791080, 13547121020, 13504006700,
  13460464667, 13416488030, 13372079328, 13327260250, 13281995021, 13236276497, 13190107170, 13143494467, 13096426183, 13048899888,
  13000913114, 12952463383, 12903548175, 12854170045, 12804326443, 12754009616, 12703216908, 12651950907, 12600208925, 12547998881,
  12495307394, 12442115476, 12388431067, 12334251282, 12279666815, 12224503362, 12168841206, 12112677332, 12056008685, 11998832166,
  11941144634, 11882942904, 11824223747, 11764977985, 11705208201, 11644911024, 11584083033, 11522720758, 11460820675, 11398373019,
  11335380358, 11271839007, 11207745237, 11143095235, 11077878676, 11012098115, 10945749583, 10878829021, 10811332316, 10743255288,
  10674593689, 10605343199, 10535492499, 10465044057, 10393993330, 10322335694, 10250066444, 10177180793, 10103761643, 10029877365,
  9955346616, 9880179002, 9804354238, 9727866819, 9650726525, 9572912262, 9494418229, 9415333538, 9335556988, 9255082392,
  9173903467, 9092013768, 9009406732, 8926075674, 8842030883, 8757248189, 8671720462, 8585440377, 8498418479, 8410629080,
  8322064380, 8232735078, 8142614226, 8051751006, 7960098549, 7867628588, 7774332107, 7680199816, 7585222206, 7489410375,
  7392733399, 7295180983, 7196742572, 7097407272, 6997186379, 6896045863, 6793973852, 6690958140, 6587020452, 6482131620,
  6376226241, 6269344845, 6161460937, 6052537381, 5942600014, 5831588652, 5719538694, 5606375718, 5492120898, 5376745413,
  5260228410, 5142553947, 5023697716, 4903634203, 4782344474, 4659804853, 4535990797, 4410878535, 4284435708, 4156658225,
  4027490700, 3896901242, 3764856227, 3631319849, 3496253836, 3359618323, 3221369662, 3081462324, 2939846859, 2796481694,
  2651294825, 2504224296, 2355202899, 2204156908, 2051005397, 1895659665, 1738020826, 1577982928, 1415414399, 1250173678,
  1082097894, 910996438, 736645358, 558770844, 377037536, 191017806, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 446 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 316 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 83906244 84556680 1000000 tailC_130_1024 316 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 191317015931 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    191317015931 * 650436 ^ 60 ≤ 2 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 446, (runPrimalTours 446 130 1024 60 (gsInitList180 446)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 446) (b := 130) (epsP := 1024) (s_sub_b := 316) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 83906244) (bp := 84556680) (p := 650436) (q := 1000000)
    (D := 1000000000) (A := 191317015931) (B := 2) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 446 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 274) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 446 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 274) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 446 172 44000 22 u130 = c172_out := by
  have ha0 : runPrimalTours 446 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 446 172 44000 22 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 446 172 44000 t u130) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 446 172 44000 14 8 u130).trans
        ((congrArg (runPrimalTours 446 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 446 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 446 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 133538276 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 446 W14_D_FIN W14_EPS_172 (runCone 446 w14OuterCone c172_out) = 133538276 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 133538276 D24 (535051 * 535051) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 446 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 446 446 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 446 446 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 446, (gsSchedUQ24_180 446 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 446 w14OuterStages = (runPrimalTours 446 172 W14_EPS_172 22 (runPrimalTours 446 130 W14_EPS_PRE 60 (gsInitList180 446))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 446 w14OuterStages = (runPrimalTours 446 172 44000 22 (runPrimalTours 446 130 1024 60 (gsInitList180 446))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 446 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 446) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 446) (le_refl 446)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 446) (le_refl 446)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 133538276 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 446 W14_D_FIN W14_EPS_172
            (runCone 446 w14OuterCone (gsSchedUQ24_180 446 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 446 W14_D_FIN W14_EPS_172 (runCone 446 w14OuterCone c172_out) := hmono_n
      _ = 133538276 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((133538276 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((535051 * 535051 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
