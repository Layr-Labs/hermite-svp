import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 430` Hermite Multiplier (`gamma = 466194 / 10000 = 46.619400`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x20` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `128916516` (`gamma_exact = 46.619158 <= 46.619400`).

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
def W14_GAMMA_NUM : Nat := 466194
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 20 W14_EPS_172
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
[0, 1083605952, 2162160128, 3235662528, 4304113152, 5367512000, 6425859072, 7479154368, 8527397888, 9570589632,
  10608729600, 11641817792, 12669854208, 13692838848, 14710771712, 15723652800, 16731482112, 17734259648, 18731985408, 19724659392,
  20712281600, 21694852032, 22672370688, 23644837568, 24612252672, 25574616000, 26531927552, 27484187328, 28431395328, 29373551552,
  30310656000, 31242708672, 32169709568, 33091658688, 34008556032, 34920401600, 35827195392, 36728937408, 37625627648, 38517266112,
  39403852800, 40285387712, 41161870848, 42033302208, 42899681792, 43761009600, 44617285632, 45468509888, 46314682368, 47155803072,
  47991872000, 48822889152, 49648854528, 50469768128, 51285629952, 52096440000, 52902198272, 53702904768, 54498559488, 55289162432,
  56074713600, 56855212992, 57630660608, 58401056448, 59166400512, 59926692800, 60681933312, 61432122048, 62177259008, 62917344192,
  63652377600, 64382359232, 65107289088, 65827167168, 66541993472, 67251768000, 67956490752, 68656161728, 69350780928, 70040348352,
  70724864000, 71404327872, 72078739968, 72748100288, 73412408832, 74071665600, 74725870592, 75375023808, 76019125248, 76658174912,
  77292172800, 77921118912, 78545013248, 79163855808, 79777646592, 80386385600, 80990072832, 81588708288, 82182291968, 82770823872,
  83354304000, 83932732352, 84506108928, 85074433728, 85637706752, 86195928000, 86749097472, 87297215168, 87840281088, 88378295232,
  88911257600, 89439168192, 89962027008, 90479834048, 90992589312, 91500292800, 92002944512, 92500544448, 92993092608, 93480588992,
  93963033600, 94440426432, 94912767488, 95380056768, 95842294272, 96299480000, 96751613952, 97198696128, 97640726528, 98077705152,
  98509632000, 98936507072, 99358330368, 99775101888, 100186821632, 100593489600, 100995105792, 101391670208, 101783182848, 102169643712,
  102551052800, 102927410112, 103298715648, 103664969408, 104026171392, 104382321600, 104733420032, 105079466688, 105420461568, 105756404672,
  106087296000, 106413135552, 106733923328, 107049659328, 107360343552, 107665976000, 107966556672, 108262085568, 108552562688, 108837988032,
  109118361600, 109393683392, 109663953408, 109929171648, 110189338112, 110444452800, 110694515712, 110939526848, 111179486208, 111414393792,
  111644249600, 111869053632, 112088805888, 112303506368, 112513155072, 112717752000, 112917297152, 113111790528, 113301232128, 113485621952,
  113664960000, 113839246272, 114008480768, 114172663488, 114331794432, 114485873600, 114634900992, 114778876608, 114917800448, 115051672512,
  115180492800, 115304261312, 115422978048, 115536643008, 115645256192, 115748817600, 115847327232, 115940785088, 116029191168, 116112545472,
  116190848000, 116264098752, 116332297728, 116395444928, 116453540352, 116506584000, 116554575872, 116597515968, 116635404288, 116668240832,
  116696025600, 116718758592, 116736439808, 116749069248, 116756646912, 116759172800, 116756646912, 116749069248, 116736439808, 116718758592,
  116696025600, 116668240832, 116635404288, 116597515968, 116554575872, 116506584000, 116453540352, 116395444928, 116332297728, 116264098752,
  116190848000, 116112545472, 116029191168, 115940785088, 115847327232, 115748817600, 115645256192, 115536643008, 115422978048, 115304261312,
  115180492800, 115051672512, 114917800448, 114778876608, 114634900992, 114485873600, 114331794432, 114172663488, 114008480768, 113839246272,
  113664960000, 113485621952, 113301232128, 113111790528, 112917297152, 112717752000, 112513155072, 112303506368, 112088805888, 111869053632,
  111644249600, 111414393792, 111179486208, 110939526848, 110694515712, 110444452800, 110189338112, 109929171648, 109663953408, 109393683392,
  109118361600, 108837988032, 108552562688, 108262085568, 107966556672, 107665976000, 107360343552, 107049659328, 106733923328, 106413135552,
  106087296000, 105756404672, 105420461568, 105079466688, 104733420032, 104382321600, 104026171392, 103664969408, 103298715648, 102927410112,
  102551052800, 102169643712, 101783182848, 101391670208, 100995105792, 100593489600, 100186821632, 99775101888, 99358330368, 98936507072,
  98509632000, 98077705152, 97640726528, 97198696128, 96751613952, 96299480000, 95842294272, 95380056768, 94912767488, 94440426432,
  93963033600, 93480588992, 92993092608, 92500544448, 92002944512, 91500292800, 90992589312, 90479834048, 89962027008, 89439168192,
  88911257600, 88378295232, 87840281088, 87297215168, 86749097472, 86195928000, 85637706752, 85074433728, 84506108928, 83932732352,
  83354304000, 82770823872, 82182291968, 81588708288, 80990072832, 80386385600, 79777646592, 79163855808, 78545013248, 77921118912,
  77292172800, 76658174912, 76019125248, 75375023808, 74725870592, 74071665600, 73412408832, 72748100288, 72078739968, 71404327872,
  70724864000, 70040348352, 69350780928, 68656161728, 67956490752, 67251768000, 66541993472, 65827167168, 65107289088, 64382359232,
  63652377600, 62917344192, 62177259008, 61432122048, 60681933312, 59926692800, 59166400512, 58401056448, 57630660608, 56855212992,
  56074713600, 55289162432, 54498559488, 53702904768, 52902198272, 52096440000, 51285629952, 50469768128, 49648854528, 48822889152,
  47991872000, 47155803072, 46314682368, 45468509888, 44617285632, 43761009600, 42899681792, 42033302208, 41161870848, 40285387712,
  39403852800, 38517266112, 37625627648, 36728937408, 35827195392, 34920401600, 34008556032, 33091658688, 32169709568, 31242708672,
  30310656000, 29373551552, 28431395328, 27484187328, 26531927552, 25574616000, 24612252672, 23644837568, 22672370688, 21694852032,
  20712281600, 19724659392, 18731985408, 17734259648, 16731482112, 15723652800, 14710771712, 13692838848, 12669854208, 11641817792,
  10608729600, 9570589632, 8527397888, 7479154368, 6425859072, 5367512000, 4304113152, 3235662528, 2162160128, 1083605952,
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
[0, 155659928, 310601263, 464824036, 618328277, 771114015, 923181276, 1074530084, 1225160462, 1375072430,
  1524266006, 1672741205, 1820498039, 1967536517, 2113856645, 2259458426, 2404341859, 2548506939, 2691953656, 2834681998,
  2976691947, 3117983480, 3258556569, 3398411182, 3537547279, 3675964816, 3813663741, 3950643997, 4086905519, 4222448235,
  4357272065, 4491376920, 4624762704, 4757429310, 4889376623, 5020604516, 5151112851, 5280901480, 5409970242, 5538318962,
  5665947451, 5792855505, 5919042904, 6044509410, 6169254802, 6293278878, 6416581454, 6539162361, 6661021447, 6782158575,
  6902573630, 7022266505, 7141237111, 7259485370, 7377011221, 7493814615, 7609895517, 7725253905, 7839889769, 7953803111,
  8066993945, 8179462295, 8291208198, 8402231700, 8512532858, 8622111738, 8730968417, 8839102979, 8946515518, 9053206136,
  9159174943, 9264422056, 9368947601, 9472751709, 9575834518, 9678196173, 9779836824, 9880756628, 9980955745, 10080434341,
  10179192586, 10277230654, 10374548723, 10471146975, 10567025600, 10662184799, 10756624776, 10850345735, 10943347882, 11035631423,
  11127196565, 11218043513, 11308172472, 11397583652, 11486277261, 11574253505, 11661512587, 11748054709, 11833880068, 11918988858,
  12003381271, 12087057494, 12170017710, 12252262098, 12333790830, 12414604075, 12494701995, 12574084747, 12652752480, 12730705340,
  12807943466, 12884466989, 12960276032, 13035370708, 13109751122, 13183417368, 13256369532, 13328607688, 13400131898, 13470942214,
  13541038677, 13610421314, 13679090139, 13747045153, 13814286344, 13880813686, 13946627136, 14011726637, 14076112115, 14139783478,
  14202740617, 14264983405, 14326511696, 14387325324, 14447424104, 14506807828, 14565476267, 14623429169, 14680666259, 14737187237,
  14792991777, 14848079527, 14902450108, 14956103111, 15009038099, 15061254603, 15112752123, 15163530126, 15213588042, 15262925265,
  15311541150, 15359435013, 15406606126, 15453053719, 15498776974, 15543775026, 15588046959, 15631591801, 15674408523, 15716496037,
  15757853189, 15798478756, 15838371442, 15877529873, 15915952590, 15953638041, 15990584576, 16026790433, 16062253730, 16096972451,
  16130944427, 16164167313, 16196638554, 16228360273, 16259334638, 16289563698, 16319049338, 16347793491, 16375798053, 16403065603,
  16429597360, 16455395149, 16480460761, 16504795947, 16528402422, 16551281863, 16573435910, 16594866166, 16615574151, 16635561393,
  16654829381, 16673379569, 16691213371, 16708332164, 16724737238, 16740429895, 16755411397, 16769682969, 16783245796, 16796100975,
  16808249614, 16819692782, 16830431509, 16840466785, 16849799561, 16858430748, 16866361215, 16873591740, 16880123112, 16885956079,
  16891091350, 16895529589, 16899271421, 16902318103, 16904671408, 16906331700, 16907299415, 16907574830, 16907158177, 16906049761,
  16904249723, 16901758158, 16898575846, 16894702783, 16890138917, 16884884148, 16878938328, 16872301259, 16864972693, 16856952464,
  16848240221, 16838835561, 16828738027, 16817947247, 16806462655, 16794283630, 16781409636, 16767839936, 16753574176, 16738611644,
  16722951417, 16706592510, 16689533873, 16671774392, 16653313046, 16634148586, 16614279691, 16593704971, 16572422963, 16550432301,
  16527731369, 16504318471, 16480191831, 16455349855, 16429790735, 16403512175, 16376512209, 16348788682, 16320339170, 16291161467,
  16261252920, 16230611170, 16199233304, 16167116594, 16134258111, 16100654789, 16066303464, 16031200808, 15995343324, 15958727396,
  15921349254, 15883204968, 15844290456, 15804601420, 15764133562, 15722882194, 15680842416, 15638009111, 15594376924, 15549940248,
  15504693214, 15458629662, 15411743130, 15364026827, 15315473695, 15266076178, 15215826301, 15164715637, 15112735257, 15059875680,
  15006126818, 14951477903, 14895917437, 14839433002, 14782011191, 14723637454, 14664295895, 14603969027, 14542637409, 14480279197,
  14416869480, 14352378561, 14287411994, 14221977701, 14156062303, 14089646816, 14022739181, 13955336517, 13887529520, 13819143889,
  13750259911, 13680874573, 13610984823, 13540587565, 13469679662, 13398257931, 13326319147, 13253854134, 13180865480, 13107349817,
  13033303727, 12958723743, 12883606346, 12807941773, 12731732597, 12654975137, 12577665667, 12499800379, 12421368950, 12342373941,
  12262811386, 12182677231, 12101967367, 12020677619, 11938803743, 11856341423, 11773279346, 11689619984, 11605358799, 11520491172,
  11435012403, 11348917711, 11262290002, 11175197654, 11087459329, 10999084639, 10910053305, 10820359827, 10730013991, 10638994710,
  10547296191, 10455007550, 10362027595, 10268350145, 10173968924, 10078877494, 9983069300, 9886537665, 9789292886, 9691310800,
  9592584286, 9493106028, 9392886581, 9291900264, 9190139288, 9087614361, 8984298545, 8880241033, 8775394966, 8669732088,
  8563243394, 8455919606, 8347751228, 8238749370, 8128883121, 8018142199, 7906516064, 7793993835, 7680586824, 7566261017,
  7451004557, 7334805256, 7217684856, 7099614207, 6980527926, 6860466561, 6739403640, 6617302048, 6494187644, 6370000268,
  6244775344, 6118438477, 5991010868, 5862463725, 5732776225, 5601932458, 5469908151, 5336677827, 5202222589, 5066518802,
  4929541966, 4791268357, 4651665664, 4510729851, 4368405587, 4224661043, 4079462661, 3932774707, 3784558986, 3634775718,
  3483381348, 3330330451, 3175573688, 3019069613, 2860746362, 2700542137, 2538389909, 2374216156, 2207940189, 2039473583,
  1868717776, 1695567208, 1519890784, 1341547539, 1160375371, 976184694, 788752987, 597808590, 403019725, 203965925,
  0]

private def eVec130 : List Nat :=
[0, 11546484, 23036856, 34470718, 45847680, 57167355, 68429361, 79633321, 90778864, 101865623,
  112893234, 123861340, 134769589, 145617632, 156405125, 167131730, 177797113, 188400944, 198942898, 209422655,
  219839900, 230194321, 240485612, 250713471, 260877600, 270977706, 281013501, 290984700, 300891023, 310732196,
  320507947, 330218010, 339862123, 349440027, 358951468, 368396198, 377773970, 387084545, 396327685, 405503157,
  414610732, 423650188, 432621302, 441523860, 450357651, 459122475, 467818137, 476444449, 485001231, 493488310,
  501905519, 510252698, 518529693, 526736358, 534872552, 542938140, 550932995, 558856995, 566710024, 574491973,
  582202737, 589842218, 597410325, 604906969, 612332071, 619685554, 626967348, 634177389, 641315615, 648381974,
  655376414, 662298893, 669149369, 675927809, 682634183, 689268466, 695830636, 702320679, 708738582, 715084339,
  721357947, 727559408, 733688728, 739745917, 745730989, 751643963, 757484860, 763253707, 768950535, 774575376,
  780128269, 785609255, 791018379, 796355689, 801621237, 806815079, 811937273, 816987882, 821966971, 826874609,
  831710867, 836475821, 841169549, 845792131, 850343653, 854824200, 859233862, 863572733, 867840907, 872038483,
  876165561, 880222245, 884208641, 888124858, 891971006, 895747199, 899453553, 903090186, 906657218, 910154773,
  913582975, 916941952, 920231833, 923452750, 926604836, 929688226, 932703059, 935649473, 938527610, 941337614,
  944079630, 946753804, 949360285, 951899224, 954370772, 956775084, 959112315, 961382622, 963586163, 965723098,
  967793590, 969797800, 971735894, 973608037, 975414397, 977155141, 978830440, 980440464, 981985387, 983465381,
  984880622, 986231284, 987517546, 988739585, 989897581, 990991713, 992022162, 992989112, 993892745, 994733245,
  995510798, 996225589, 996877804, 997467633, 997995262, 998460882, 998864682, 999206853, 999487587, 999707075,
  999865511, 999963088, 1000000000, 999976714, 999893693, 999751396, 999550279, 999290796, 998973394, 998598519,
  998166614, 997678117, 997133464, 996533086, 995877412, 995166867, 994401874, 993582851, 992710214, 991784376,
  990805745, 989774727, 988691727, 987557143, 986371372, 985134809, 983847843, 982510863, 981124252, 979688394,
  978203667, 976670447, 975089106, 973460015, 971783542, 970060050, 968289901, 966473455, 964611068, 962703092,
  960749878, 958751776, 956709128, 954622280, 952491570, 950317335, 948099912, 945839631, 943536822, 941191814,
  938804930, 936376492, 933906820, 931396231, 928845041, 926253560, 923622100, 920950968, 918240469, 915490905,
  912702578, 909875785, 907010822, 904107984, 901167561, 898189842, 895175114, 892123662, 889035769, 885911715,
  882751778, 879556233, 876325356, 873059417, 869758686, 866423432, 863053919, 859650411, 856213170, 852742455,
  849238523, 845701631, 842132031, 838529975, 834895713, 831229493, 827531561, 823802160, 820041532, 816249918,
  812427556, 808574682, 804691532, 800778338, 796835331, 792862741, 788860795, 784829719, 780769737, 776681071,
  772563942, 768418570, 764245170, 760043960, 755815152, 751558959, 747275592, 742965260, 738628170, 734264528,
  729874538, 725458403, 721016324, 716548501, 712055132, 707536412, 702992538, 698423702, 693830097, 689211913,
  684569340, 679902564, 675211772, 670497150, 665758879, 660997142, 656212120, 651403991, 646572934, 641719124,
  636842738, 631943948, 627045158, 622146368, 617247578, 612348788, 607449998, 602551208, 597652418, 592753628,
  587854838, 582956048, 578057258, 573158468, 568259678, 563360888, 558462098, 553563308, 548664518, 543765728,
  538866938, 533968148, 529069358, 524170568, 519271778, 514372988, 509474198, 504575408, 499676618, 494777828,
  489879038, 484980248, 480081458, 475182668, 470283878, 465385088, 460486298, 455587508, 450688718, 445789928,
  440891138, 435992348, 431093558, 426194768, 421295978, 416397188, 411498398, 406599608, 401700818, 396802028,
  391903238, 387004448, 382105658, 377206868, 372308078, 367409288, 362510498, 357611708, 352712918, 347814128,
  342915338, 338016548, 333117758, 328218968, 323320178, 318421388, 313522598, 308623808, 303725018, 298826228,
  293927438, 289028648, 284129858, 279231068, 274332278, 269433488, 264534698, 259635908, 254737118, 249838328,
  244939538, 240040748, 235141958, 230243168, 225344378, 220445588, 215546798, 210648008, 205749218, 200850428,
  195951638, 191052848, 186154058, 181255267, 176356476, 171457685, 166558894, 161660103, 156761312, 151862521,
  146963730, 142064939, 137166148, 132267357, 127368566, 122469775, 117570984, 112672193, 107773402, 102874611,
  97975820, 93077029, 88178238, 83279447, 78380656, 73481865, 68583074, 63684283, 58785492, 53886701,
  48987910, 44089119, 39190328, 34291537, 29392746, 24493955, 19595164, 14696373, 9797582, 4898791,
  0]

private def u130 : List Nat :=
[0, 155659929, 310601264, 464824037, 618328278, 771114016, 923181277, 1074530085, 1225160463, 1375072431,
  1524266007, 1672741206, 1820498040, 1967536518, 2113856646, 2259458427, 2404341860, 2548506940, 2691953657, 2834681999,
  2976691948, 3117983481, 3258556570, 3398411183, 3537547280, 3675964817, 3813663742, 3950643998, 4086905520, 4222448236,
  4357272066, 4491376921, 4624762705, 4757429311, 4889376624, 5020604517, 5151112852, 5280901481, 5409970243, 5538318963,
  5665947452, 5792855506, 5919042905, 6044509411, 6169254803, 6293278879, 6416581455, 6539162362, 6661021448, 6782158576,
  6902573631, 7022266506, 7141237112, 7259485371, 7377011222, 7493814616, 7609895518, 7725253906, 7839889770, 7953803112,
  8066993946, 8179462296, 8291208199, 8402231701, 8512532859, 8622111739, 8730968418, 8839102980, 8946515519, 9053206137,
  9159174944, 9264422057, 9368947602, 9472751710, 9575834519, 9678196174, 9779836825, 9880756629, 9980955746, 10080434342,
  10179192587, 10277230655, 10374548724, 10471146976, 10567025601, 10662184800, 10756624777, 10850345736, 10943347883, 11035631424,
  11127196566, 11218043514, 11308172473, 11397583653, 11486277262, 11574253506, 11661512588, 11748054710, 11833880069, 11918988859,
  12003381272, 12087057495, 12170017711, 12252262099, 12333790831, 12414604076, 12494701996, 12574084748, 12652752481, 12730705341,
  12807943467, 12884466990, 12960276033, 13035370709, 13109751123, 13183417369, 13256369533, 13328607689, 13400131899, 13470942215,
  13541038678, 13610421315, 13679090140, 13747045154, 13814286345, 13880813687, 13946627137, 14011726638, 14076112116, 14139783479,
  14202740618, 14264983406, 14326511697, 14387325325, 14447424105, 14506807829, 14565476268, 14623429170, 14680666260, 14737187238,
  14792991778, 14848079528, 14902450109, 14956103112, 15009038100, 15061254604, 15112752124, 15163530127, 15213588043, 15262925266,
  15311541151, 15359435014, 15406606127, 15453053720, 15498776975, 15543775027, 15588046960, 15631591802, 15674408524, 15716496038,
  15757853190, 15798478757, 15838371443, 15877529874, 15915952591, 15953638042, 15990584577, 16026790434, 16062253731, 16096972452,
  16130944428, 16164167314, 16196638555, 16228360274, 16259334639, 16289563699, 16319049339, 16347793492, 16375798054, 16403065604,
  16429597361, 16455395150, 16480460762, 16504795948, 16528402423, 16551281864, 16573435911, 16594866167, 16615574152, 16635561394,
  16654829382, 16673379570, 16691213372, 16708332165, 16724737239, 16740429896, 16755411398, 16769682970, 16783245797, 16796100976,
  16808249615, 16819692783, 16830431510, 16840466786, 16849799562, 16858430749, 16866361216, 16873591741, 16880123113, 16885956080,
  16891091351, 16895529590, 16899271422, 16902318104, 16904671409, 16906331701, 16907299416, 16907574831, 16907158178, 16906049762,
  16904249724, 16901758159, 16898575847, 16894702784, 16890138918, 16884884149, 16878938329, 16872301260, 16864972694, 16856952465,
  16848240222, 16838835562, 16828738028, 16817947248, 16806462656, 16794283631, 16781409637, 16767839937, 16753574177, 16738611645,
  16722951418, 16706592511, 16689533874, 16671774393, 16653313047, 16634148587, 16614279692, 16593704972, 16572422964, 16550432302,
  16527731370, 16504318472, 16480191832, 16455349856, 16429790736, 16403512176, 16376512210, 16348788683, 16320339171, 16291161468,
  16261252921, 16230611171, 16199233305, 16167116595, 16134258112, 16100654790, 16066303465, 16031200809, 15995343325, 15958727397,
  15921349255, 15883204969, 15844290457, 15804601421, 15764133563, 15722882195, 15680842417, 15638009112, 15594376925, 15549940249,
  15504693215, 15458629663, 15411743131, 15364026828, 15315473696, 15266076179, 15215826302, 15164715638, 15112735258, 15059875681,
  15006126819, 14951477904, 14895917438, 14839433003, 14782011192, 14723637455, 14664295896, 14603969028, 14542637410, 14480279198,
  14416869481, 14352378562, 14287411995, 14221977702, 14156062304, 14089646817, 14022739182, 13955336518, 13887529521, 13819143890,
  13750259912, 13680874574, 13610984824, 13540587566, 13469679663, 13398257932, 13326319148, 13253854135, 13180865481, 13107349818,
  13033303728, 12958723744, 12883606347, 12807941774, 12731732598, 12654975138, 12577665668, 12499800380, 12421368951, 12342373942,
  12262811387, 12182677232, 12101967368, 12020677620, 11938803744, 11856341424, 11773279347, 11689619985, 11605358800, 11520491173,
  11435012404, 11348917712, 11262290003, 11175197655, 11087459330, 10999084640, 10910053306, 10820359828, 10730013992, 10638994711,
  10547296192, 10455007551, 10362027596, 10268350146, 10173968925, 10078877495, 9983069301, 9886537666, 9789292887, 9691310801,
  9592584287, 9493106029, 9392886582, 9291900265, 9190139289, 9087614362, 8984298546, 8880241034, 8775394967, 8669732089,
  8563243395, 8455919607, 8347751229, 8238749371, 8128883122, 8018142200, 7906516065, 7793993836, 7680586825, 7566261018,
  7451004558, 7334805257, 7217684857, 7099614208, 6980527927, 6860466562, 6739403641, 6617302049, 6494187645, 6370000269,
  6244775345, 6118438478, 5991010869, 5862463726, 5732776226, 5601932459, 5469908152, 5336677828, 5202222590, 5066518803,
  4929541967, 4791268358, 4651665665, 4510729852, 4368405588, 4224661044, 4079462662, 3932774708, 3784558987, 3634775719,
  3483381349, 3330330452, 3175573689, 3019069614, 2860746363, 2700542138, 2538389910, 2374216157, 2207940190, 2039473584,
  1868717777, 1695567209, 1519890785, 1341547540, 1160375372, 976184695, 788752988, 597808591, 403019726, 203965926,
  0]

private def c172_m0 : List Nat :=
[0, 128916952, 257245714, 384986390, 512139079, 638703877, 764680877, 890070167, 1014871833, 1139085958,
  1262712621, 1385751896, 1508203853, 1630068557, 1751346067, 1872036438, 1992139718, 2111655951, 2230585175, 2348927422,
  2466682718, 2583851082, 2700432528, 2816427063, 2931834686, 3046655392, 3160889170, 3274535999, 3387595852, 3500068693,
  3611954478, 3723253155, 3833964664, 3944088935, 4053625889, 4162575438, 4270937484, 4378711919, 4485898625, 4592497473,
  4698508325, 4803931032, 4908765432, 5013011352, 5116668606, 5219736997, 5322216313, 5424106331, 5525406814, 5626117510,
  5726238153, 5825768463, 5924708143, 6023056882, 6120814351, 6217980205, 6314554082, 6410535601, 6505924363, 6600719949,
  6694921920, 6788529818, 6881543163, 6973961452, 7065784160, 7157010736, 7247640605, 7337673166, 7427107790, 7515943820,
  7604180569, 7691817318, 7778853317, 7865287780, 7951119884, 8036348769, 8120973533, 8204993231, 8288406872, 8371213416,
  8453411770, 8535000784, 8615979246, 8696345876, 8776099320, 8855238142, 8933760812, 9011665694, 9088951022, 9165618165,
  9241668471, 9317103273, 9391923884, 9466131958, 9539729298, 9612717147, 9685096731, 9756869233, 9828035843, 9898597734,
  9968556061, 10037911961, 10106666528, 10174820863, 10242376050, 10309333156, 10375693228, 10441457271, 10506626245, 10571201144,
  10635182999, 10698572716, 10761371153, 10823579262, 10885197949, 10946228128, 11006670834, 11066526890, 11125797071, 11184482162,
  11242582987, 11300100294, 11357034812, 11413387253, 11469158310, 11524348656, 11578958976, 11632989937, 11686442155, 11739316228,
  11791612766, 11843332359, 11894475641, 11945043162, 11995035361, 12044452720, 12093295700, 12141565288, 12189261452, 12236384626,
  12282935224, 12328913641, 12374320250, 12419155405, 12463419439, 12507112664, 12550235337, 12592787728, 12634770087, 12676182642,
  12717025599, 12757299143, 12797003401, 12836138515, 12874704603, 12912701762, 12950130065, 12986989526, 13023280173, 13059002011,
  13094155022, 13128739162, 13162754365, 13196200541, 13229077574, 13261385283, 13293123503, 13324292043, 13354890687, 13384919192,
  13414377289, 13443265193, 13471583515, 13499331808, 13526509683, 13553116636, 13579152133, 13604615701, 13629506747, 13653824648,
  13677569301, 13700740017, 13723336075, 13745356720, 13766801166, 13787668591, 13807958142, 13827669028, 13846800324, 13865351068,
  13883320260, 13900706969, 13917510120, 13933728598, 13949361356, 13964407198, 13978865220, 13992734251, 14006012962, 14018699981,
  14030793888, 14042293216, 14053196573, 14063502393, 14073209061, 14082314908, 14090818214, 14098717333, 14106010431, 14112695616,
  14118770935, 14124234574, 14129084560, 14133318550, 14136934450, 14139930026, 14142302840, 14144050618, 14145170750, 14145660847,
  14145518101, 14144739843, 14143323252, 14141265403, 14138563295, 14135213803, 14131213671, 14126559553, 14121247985, 14115275379,
  14108638031, 14101332070, 14093353624, 14084698521, 14075362427, 14065340840, 14054629074, 14043222249, 14031115280, 14018302860,
  14004779446, 13990539242, 13975576241, 13959884055, 13943455972, 13926284928, 13908363472, 13889683725, 13870237339, 13850015439,
  13829008585, 13807206629, 13784598657, 13761172872, 13736916438, 13711815291, 13685853858, 13659014705, 13631278014, 13602619944,
  13573577509, 13544149005, 13514332700, 13484126854, 13453591306, 13422753302, 13391518420, 13359884858, 13327846528, 13295405854,
  13262560977, 13229310016, 13195651072, 13161577837, 13127092762, 13092193886, 13056879227, 13021146784, 12984990012, 12948402281,
  12911390633, 12873962195, 12836096356, 12797786257, 12759048445, 12719876029, 12680271548, 12640256691, 12599795683, 12558881380,
  12517516274, 12475707792, 12433443729, 12390721655, 12347539102, 12303893592, 12259782605, 12215208696, 12170169315, 12124656709,
  12078668222, 12032206442, 11985268680, 11937862857, 11889975590, 11841587893, 11792707704, 11743332140, 11693551893, 11643192660,
  11592334725, 11540975072, 11489110646, 11436738348, 11383855037, 11330457528, 11276542592, 11222101050, 11167135487, 11111642531,
  11055618761, 10999060706, 10941964844, 10884321408, 10826132968, 10767395838, 10708106288, 10648260507, 10587848169, 10526871828,
  10465327517, 10403211175, 10340518690, 10277245883, 10213388505, 10148942236, 10083895757, 10018251536, 9952005030, 9885151615,
  9817686586, 9749605156, 9680990226, 9611910169, 9542183640, 9471820247, 9400799704, 9329116505, 9256780431, 9183770388,
  9110080576, 9035800105, 8960827776, 8885157401, 8808782697, 8731697219, 8653894404, 8575367567, 8496126997, 8416148524,
  8335425017, 8253949152, 8171731475, 8088746297, 8004985818, 7920460737, 7835144105, 7749085106, 7662236870, 7574571130,
  7486078869, 7396750798, 7306577409, 7215569799, 7123697044, 7030948849, 6937314659, 6842783580, 6747366907, 6651030612,
  6553762822, 6455551331, 6356417864, 6256333252, 6155232094, 6053154918, 5950075231, 5845955896, 5740822750, 5634615609,
  5527369871, 5419011116, 5309560517, 5198989253, 5087276470, 4974406227, 4860354216, 4745094924, 4628609415, 4510874014,
  4391864179, 4271556138, 4149917531, 4026944269, 3902580964, 3776795727, 3649554932, 3520822775, 3390560982, 3258729689,
  3125285248, 2990182131, 2853370887, 2714809943, 2574427295, 2432160987, 2287943811, 2141702041, 1993354751, 1842813240,
  1689978621, 1534744943, 1376980635, 1216544134, 1053272570, 886975335, 717428475, 544358182, 367429095, 186213586,
  0]

private def c172_out : List Nat :=
[0, 128916519, 257244851, 384985099, 512137363, 638701739, 764678319, 890067193, 1014868445, 1139082159,
  1262708414, 1385747284, 1508198839, 1630063144, 1751340258, 1872030235, 1992133125, 2111648971, 2230577811, 2348919677,
  2466674594, 2583842583, 2700423656, 2816417821, 2931825077, 3046645419, 3160878836, 3274525307, 3387584805, 3500057294,
  3611942730, 3723241061, 3833952227, 3944076158, 4053612775, 4162561990, 4270923704, 4378697811, 4485884192, 4592482718,
  4698493251, 4803915642, 4908749729, 5012995339, 5116652286, 5219720372, 5322199387, 5424089107, 5525389295, 5626099699,
  5726220053, 5825750077, 5924689474, 6023037933, 6120795125, 6217960705, 6314534311, 6410515562, 6505904059, 6600699383,
  6694901095, 6788508737, 6881521829, 6973939868, 7065762329, 7156988661, 7247618290, 7337650613, 7427085003, 7515920801,
  7604157321, 7691793845, 7778829621, 7865263864, 7951095751, 8036324422, 8120948975, 8204968465, 8288381901, 8371188243,
  8453386398, 8534975216, 8615953485, 8696319925, 8776073182, 8855211820, 8933734309, 9011639012, 9088924165, 9165591135,
  9241641272, 9317075907, 9391896354, 9466104267, 9539701449, 9612689143, 9685068575, 9756840928, 9828007392, 9898569140,
  9968527326, 10037883088, 10106637519, 10174791721, 10242346778, 10309303757, 10375663705, 10441427626, 10506596480, 10571171263,
  10635153004, 10698542609, 10761340938, 10823548941, 10885167524, 10946197601, 11006640209, 11066496169, 11125766256, 11184451255,
  11242551991, 11300069211, 11357003646, 11413356006, 11469126984, 11524317254, 11578927500, 11632958389, 11686410537, 11739284543,
  11791581016, 11843300547, 11894443768, 11945011231, 11995003375, 12044420680, 12093263609, 12141533148, 12189229265, 12236352394,
  12282902950, 12328881326, 12374287897, 12419123016, 12463387016, 12507080209, 12550202852, 12592755216, 12634737550, 12676150081,
  12716993017, 12757266542, 12796970783, 12836105882, 12874671957, 12912669105, 12950097399, 12986956853, 13023247495, 13058969330,
  13094122339, 13128706480, 13162721686, 13196167866, 13229044905, 13261352622, 13293090852, 13324259404, 13354858062, 13384886583,
  13414344698, 13443232622, 13471550965, 13499299281, 13526477181, 13553084160, 13579119686, 13604583285, 13629474363, 13653792297,
  13677536986, 13700707739, 13723303835, 13745324521, 13766769009, 13787636479, 13807926075, 13827637009, 13846768354, 13865319148,
  13883288393, 13900675156, 13917478362, 13933696897, 13949329714, 13964375616, 13978833700, 13992702795, 14005981572, 14018668657,
  14030762632, 14042262030, 14053165458, 14063471351, 14073178093, 14082284016, 14090787399, 14098686597, 14105979775, 14112665042,
  14118740445, 14124204169, 14129054241, 14133288318, 14136904307, 14139899973, 14142272878, 14144020749, 14145140976, 14145631169,
  14145488520, 14144710360, 14143293869, 14141236121, 14138534116, 14135184728, 14131184702, 14126530691, 14121219231, 14115246735,
  14108609498, 14101303649, 14093325316, 14084670327, 14075334349, 14065312879, 14054601231, 14043194525, 14031087677, 14018275379,
  14004752088, 13990512008, 13975549133, 13959857074, 13943429119, 13926258204, 13908336878, 13889657263, 13870211009, 13849989243,
  13828982524, 13807180704, 13784572869, 13761147223, 13736890929, 13711789923, 13685828631, 13658989620, 13631253072, 13602595147,
  13573552857, 13544124498, 13514308338, 13484102637, 13453567234, 13422729375, 13391494638, 13359861221, 13327823036, 13295382507,
  13262537775, 13229286959, 13195628160, 13161555070, 13127070140, 13092171409, 13056856896, 13021124598, 12984967971, 12948380385,
  12911368882, 12873940589, 12836074895, 12797764941, 12759027274, 12719855003, 12680250667, 12640235955, 12599775092, 12558860934,
  12517495973, 12475687636, 12433423718, 12390701789, 12347519381, 12303874016, 12259763174, 12215189410, 12170150174, 12124637713,
  12078649371, 12032187736, 11985250119, 11937844441, 11889957319, 11841569767, 11792689723, 11743314304, 11693534202, 11643175114,
  11592317324, 11540957816, 11489093535, 11436721382, 11383838216, 11330440852, 11276526061, 11222084664, 11167119246, 11111626435,
  11055602810, 10999044900, 10941949183, 10884305892, 10826117597, 10767380612, 10708091207, 10648245571, 10587833378, 10526857182,
  10465313016, 10403196819, 10340504479, 10277231817, 10213374584, 10148928460, 10083882126, 10018238050, 9951991689, 9885138419,
  9817673535, 9749592250, 9680977465, 9611897553, 9542171169, 9471807921, 9400787523, 9329104469, 9256768540, 9183758642,
  9110068975, 9035788649, 8960816465, 8885146235, 8808771676, 8731686343, 8653883673, 8575356981, 8496116556, 8416138228,
  8335414866, 8253939146, 8171721614, 8088736581, 8004976247, 7920451311, 7835134824, 7749075970, 7662227879, 7574562284,
  7486070168, 7396742242, 7306568998, 7215561533, 7123688923, 7030940873, 6937306828, 6842775894, 6747359366, 6651023216,
  6553755571, 6455544225, 6356410903, 6256326436, 6155225423, 6053148392, 5950068850, 5845949660, 5740816659, 5634609663,
  5527364071, 5419005461, 5309555007, 5198983888, 5087271250, 4974401152, 4860349286, 4745090139, 4628604775, 4510869519,
  4391859829, 4271551933, 4149913471, 4026940354, 3902577194, 3776792102, 3649551452, 3520819440, 3390557792, 3258726644,
  3125282348, 2990179376, 2853368277, 2714807478, 2574424975, 2432158812, 2287941781, 2141700156, 1993353011, 1842811645,
  1689977171, 1534743638, 1376979475, 1216543119, 1053271700, 886974610, 717427895, 544357747, 367428805, 186213441,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 430 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 300 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 81137775 81766750 1000000 tailC_130_1024 300 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 179562677200 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    179562677200 * 628975 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 430, (runPrimalTours 430 130 1024 60 (gsInitList180 430)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 430) (b := 130) (epsP := 1024) (s_sub_b := 300) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 81137775) (bp := 81766750) (p := 628975) (q := 1000000)
    (D := 1000000000) (A := 179562677200) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 430 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 258) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 430 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 258) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 430 172 44000 20 u130 = c172_out := by
  have ha0 : runPrimalTours 430 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 430 172 44000 20 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 430 172 44000 t u130) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 430 172 44000 14 6 u130).trans
        ((congrArg (runPrimalTours 430 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 430 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 430 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 128916516 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 430 W14_D_FIN W14_EPS_172 (runCone 430 w14OuterCone c172_out) = 128916516 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 128916516 D24 (466194 * 466194) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 430 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 430 430 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 430 430 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 430, (gsSchedUQ24_180 430 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 430 w14OuterStages = (runPrimalTours 430 172 W14_EPS_172 20 (runPrimalTours 430 130 W14_EPS_PRE 60 (gsInitList180 430))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 430 w14OuterStages = (runPrimalTours 430 172 44000 20 (runPrimalTours 430 130 1024 60 (gsInitList180 430))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 430 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 430) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 430) (le_refl 430)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 430) (le_refl 430)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 128916516 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 430 W14_D_FIN W14_EPS_172
            (runCone 430 w14OuterCone (gsSchedUQ24_180 430 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 430 W14_D_FIN W14_EPS_172 (runCone 430 w14OuterCone c172_out) := hmono_n
      _ = 128916516 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((128916516 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((466194 * 466194 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
