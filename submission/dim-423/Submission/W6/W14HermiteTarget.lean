import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 423` Hermite Multiplier (`gamma = 439072 / 10000 = 43.907200`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x20` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `126905427` (`gamma_exact = 43.907118 <= 43.907200`).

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
def W14_GAMMA_NUM : Nat := 439072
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
[0, 1065924736, 2126797696, 3182618880, 4233388288, 5279105920, 6319771776, 7355385856, 8385948160, 9411458688,
  10431917440, 11447324416, 12457679616, 13462983040, 14463234688, 15458434560, 16448582656, 17433678976, 18413723520, 19388716288,
  20358657280, 21323546496, 22283383936, 23238169600, 24187903488, 25132585600, 26072215936, 27006794496, 27936321280, 28860796288,
  29780219520, 30694590976, 31603910656, 32508178560, 33407394688, 34301559040, 35190671616, 36074732416, 36953741440, 37827698688,
  38696604160, 39560457856, 40419259776, 41273009920, 42121708288, 42965354880, 43803949696, 44637492736, 45465984000, 46289423488,
  47107811200, 47921147136, 48729431296, 49532663680, 50330844288, 51123973120, 51912050176, 52695075456, 53473048960, 54245970688,
  55013840640, 55776658816, 56534425216, 57287139840, 58034802688, 58777413760, 59514973056, 60247480576, 60974936320, 61697340288,
  62414692480, 63126992896, 63834241536, 64536438400, 65233583488, 65925676800, 66612718336, 67294708096, 67971646080, 68643532288,
  69310366720, 69972149376, 70628880256, 71280559360, 71927186688, 72568762240, 73205286016, 73836758016, 74463178240, 75084546688,
  75700863360, 76312128256, 76918341376, 77519502720, 78115612288, 78706670080, 79292676096, 79873630336, 80449532800, 81020383488,
  81586182400, 82146929536, 82702624896, 83253268480, 83798860288, 84339400320, 84874888576, 85405325056, 85930709760, 86451042688,
  86966323840, 87476553216, 87981730816, 88481856640, 88976930688, 89466952960, 89951923456, 90431842176, 90906709120, 91376524288,
  91841287680, 92300999296, 92755659136, 93205267200, 93649823488, 94089328000, 94523780736, 94953181696, 95377530880, 95796828288,
  96211073920, 96620267776, 97024409856, 97423500160, 97817538688, 98206525440, 98590460416, 98969343616, 99343175040, 99711954688,
  100075682560, 100434358656, 100787982976, 101136555520, 101480076288, 101818545280, 102151962496, 102480327936, 102803641600, 103121903488,
  103435113600, 103743271936, 104046378496, 104344433280, 104637436288, 104925387520, 105208286976, 105486134656, 105758930560, 106026674688,
  106289367040, 106547007616, 106799596416, 107047133440, 107289618688, 107527052160, 107759433856, 107986763776, 108209041920, 108426268288,
  108638442880, 108845565696, 109047636736, 109244656000, 109436623488, 109623539200, 109805403136, 109982215296, 110153975680, 110320684288,
  110482341120, 110638946176, 110790499456, 110937000960, 111078450688, 111214848640, 111346194816, 111472489216, 111593731840, 111709922688,
  111821061760, 111927149056, 112028184576, 112124168320, 112215100288, 112300980480, 112381808896, 112457585536, 112528310400, 112593983488,
  112654604800, 112710174336, 112760692096, 112806158080, 112846572288, 112881934720, 112912245376, 112937504256, 112957711360, 112972866688,
  112982970240, 112988022016, 112988022016, 112982970240, 112972866688, 112957711360, 112937504256, 112912245376, 112881934720, 112846572288,
  112806158080, 112760692096, 112710174336, 112654604800, 112593983488, 112528310400, 112457585536, 112381808896, 112300980480, 112215100288,
  112124168320, 112028184576, 111927149056, 111821061760, 111709922688, 111593731840, 111472489216, 111346194816, 111214848640, 111078450688,
  110937000960, 110790499456, 110638946176, 110482341120, 110320684288, 110153975680, 109982215296, 109805403136, 109623539200, 109436623488,
  109244656000, 109047636736, 108845565696, 108638442880, 108426268288, 108209041920, 107986763776, 107759433856, 107527052160, 107289618688,
  107047133440, 106799596416, 106547007616, 106289367040, 106026674688, 105758930560, 105486134656, 105208286976, 104925387520, 104637436288,
  104344433280, 104046378496, 103743271936, 103435113600, 103121903488, 102803641600, 102480327936, 102151962496, 101818545280, 101480076288,
  101136555520, 100787982976, 100434358656, 100075682560, 99711954688, 99343175040, 98969343616, 98590460416, 98206525440, 97817538688,
  97423500160, 97024409856, 96620267776, 96211073920, 95796828288, 95377530880, 94953181696, 94523780736, 94089328000, 93649823488,
  93205267200, 92755659136, 92300999296, 91841287680, 91376524288, 90906709120, 90431842176, 89951923456, 89466952960, 88976930688,
  88481856640, 87981730816, 87476553216, 86966323840, 86451042688, 85930709760, 85405325056, 84874888576, 84339400320, 83798860288,
  83253268480, 82702624896, 82146929536, 81586182400, 81020383488, 80449532800, 79873630336, 79292676096, 78706670080, 78115612288,
  77519502720, 76918341376, 76312128256, 75700863360, 75084546688, 74463178240, 73836758016, 73205286016, 72568762240, 71927186688,
  71280559360, 70628880256, 69972149376, 69310366720, 68643532288, 67971646080, 67294708096, 66612718336, 65925676800, 65233583488,
  64536438400, 63834241536, 63126992896, 62414692480, 61697340288, 60974936320, 60247480576, 59514973056, 58777413760, 58034802688,
  57287139840, 56534425216, 55776658816, 55013840640, 54245970688, 53473048960, 52695075456, 51912050176, 51123973120, 50330844288,
  49532663680, 48729431296, 47921147136, 47107811200, 46289423488, 45465984000, 44637492736, 43803949696, 42965354880, 42121708288,
  41273009920, 40419259776, 39560457856, 38696604160, 37827698688, 36953741440, 36074732416, 35190671616, 34301559040, 33407394688,
  32508178560, 31603910656, 30694590976, 29780219520, 28860796288, 27936321280, 27006794496, 26072215936, 25132585600, 24187903488,
  23238169600, 22283383936, 21323546496, 20358657280, 19388716288, 18413723520, 17433678976, 16448582656, 15458434560, 14463234688,
  13462983040, 12457679616, 11447324416, 10431917440, 9411458688, 8385948160, 7355385856, 6319771776, 5279105920, 4233388288,
  3182618880, 2126797696, 1065924736, 0]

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
[0, 153170638, 305622866, 457356702, 608372161, 758669255, 908247993, 1057108381, 1205250422, 1352674115,
  1499379455, 1645366433, 1790635035, 1935185244, 2079017037, 2222130386, 2364525259, 2506201616, 2647159413, 2787398598,
  2926919114, 3065720896, 3203803872, 3341167962, 3477813078, 3613739122, 3748945988, 3883433561, 4017201714, 4150250310,
  4282579199, 4414188221, 4545077201, 4675245950, 4804694264, 4933421923, 5061428689, 5188714341, 5315278677, 5441121513,
  5566242681, 5690642027, 5814319416, 5937274731, 6059507867, 6181018733, 6301807253, 6421873364, 6541217019, 6659838182,
  6777736830, 6894912954, 7011366556, 7127097650, 7242106260, 7356392423, 7469956185, 7582797603, 7694916744, 7806313683,
  7916988505, 8026941304, 8136172182, 8244681249, 8352468623, 8459534428, 8565878796, 8671501865, 8776403780, 8880584691,
  8984044755, 9086784132, 9188802988, 9290101493, 9390679821, 9490538151, 9589676663, 9688095548, 9785795007, 9882775244,
  9979036464, 10074578872, 10169402674, 10263508076, 10356895284, 10449564504, 10541515945, 10632749815, 10723266319, 10813065662,
  10902148044, 10990513663, 11078162713, 11165095386, 11251311870, 11336812347, 11421596995, 11505665988, 11589019494, 11671657674,
  11753580686, 11834788679, 11915281799, 11995060185, 12074123968, 12152473271, 12230108207, 12307028881, 12383235387, 12458727811,
  12533506227, 12607570698, 12680921275, 12753557998, 12825480895, 12896689980, 12967185254, 13036966705, 13106034307, 13174388018,
  13242027779, 13308953517, 13375165140, 13440662539, 13505445587, 13569514138, 13632868027, 13695507067, 13757431051, 13818639750,
  13879132912, 13938910262, 13997971500, 14056316300, 14113944311, 14170855152, 14227048415, 14282523663, 14337280427, 14391318208,
  14444636471, 14497234647, 14549112130, 14600268275, 14650702398, 14700413771, 14749401624, 14797665139, 14845203452, 14892015645,
  14938100747, 14983457730, 15028085504, 15071982916, 15115148743, 15157581690, 15199280382, 15240243359, 15280469071, 15319955866,
  15358701983, 15396705541, 15433964522, 15470476758, 15506239904, 15541251405, 15575513385, 15609028011, 15641797331, 15673823231,
  15705107644, 15735652467, 15765460278, 15794532295, 15822870345, 15850476217, 15877351663, 15903498398, 15928918099, 15953612406,
  15977582922, 16000831167, 16023358669, 16045166918, 16066257366, 16086631428, 16106290481, 16125235816, 16143468733, 16160990496,
  16177802328, 16193905415, 16209300854, 16223989753, 16237973181, 16251252168, 16263827705, 16275700741, 16286872188, 16297342916,
  16307113701, 16316185333, 16324558561, 16332234092, 16339212592, 16345494684, 16351081626, 16355975191, 16360175743, 16363683719,
  16366499394, 16368623001, 16370054845, 16370795067, 16370843762, 16370201710, 16368868907, 16366845301, 16364130793, 16360725233,
  16356628424, 16351840119, 16346360151, 16340188168, 16333323768, 16325766494, 16317515974, 16308571643, 16298932878, 16288599144,
  16277569704, 16265844204, 16253421932, 16240301965, 16226483318, 16211964941, 16196745720, 16180824634, 16164200434, 16146871800,
  16128837341, 16110095593, 16090645191, 16070484519, 16049611881, 16028025502, 16005723786, 15982704926, 15958966627, 15934506922,
  15909323655, 15883414403, 15856776960, 15829408673, 15801307183, 15772469577, 15742893127, 15712574904, 15681511843, 15649700778,
  15617138383, 15583821159, 15549745491, 15514907609, 15479303583, 15442929331, 15405780555, 15367852958, 15329141850, 15289642333,
  15249349288, 15208257361, 15166360945, 15123654171, 15080130879, 15035784607, 14990608564, 14944595692, 14897738435, 14850028819,
  14801458415, 14752018295, 14701698978, 14650490377, 14598381722, 14545361516, 14491417341, 14436535791, 14380702315, 14323901016,
  14266114408, 14207323050, 14147505098, 14086635641, 14024684983, 13962258676, 13899364644, 13835989506, 13772114279, 13707746904,
  13642884500, 13577617763, 13511772393, 13445428675, 13378583598, 13311234108, 13243377111, 13175009468, 13106127998, 13036729474,
  12966804721, 12896356327, 12825380924, 12753875094, 12681835370, 12609258233, 12536133920, 12462465004, 12388247804, 12313478594,
  12238153566, 12162262398, 12085807649, 12008785355, 11931191460, 11853021856, 11774272368, 11694938752, 11615016693, 11534494876,
  11453375774, 11371654849, 11289327482, 11206388974, 11122834542, 11038747093, 10954195006, 10868996941, 10783162511, 10696671437,
  10609518219, 10521712644, 10433233624, 10344075365, 10254326984, 10163887289, 10072750099, 9980909138, 9888357969, 9795090036,
  9701098661, 9606394142, 9510952317, 9414766064, 9317828066, 9220148879, 9121702823, 9022482107, 8922497440, 8821721884,
  8720204632, 8617898825, 8514776207, 8410827773, 8306044246, 8200416129, 8093954531, 7986628542, 7878427881, 7769342006,
  7659360038, 7548493287, 7436707740, 7323991541, 7210332501, 7095752362, 6980221973, 6863675952, 6746154848, 6627632187,
  6508070855, 6387496711, 6265849595, 6143164932, 6019368325, 5894480976, 5768474093, 5641326853, 5513023347, 5383539301,
  5252849237, 5120934259, 4987770732, 4853334156, 4717600807, 4580538375, 4442142822, 4302358818, 4161154534, 4018496412,
  3874348718, 3728673257, 3581430249, 3432576140, 3282065503, 3129849001, 2975885186, 2820102196, 2662438231, 2502826263,
  2341192771, 2177457065, 2011530719, 1843315172, 1672704864, 1499568700, 1323765716, 1145133808, 963483392, 778591946,
  590187810, 397939205, 201425665, 0]

private def eVec130 : List Nat :=
[0, 11822999, 23586564, 35290283, 46933747, 58516553, 70038302, 81498603, 92897067, 104233311,
  115506959, 126717637, 137864979, 148948622, 159968209, 170923386, 181813807, 192639130, 203399016, 214093133,
  224721153, 235282752, 245777614, 256205423, 266565873, 276858657, 287083479, 297240042, 307328057, 317347240,
  327297308, 337177987, 346989005, 356730095, 366400995, 376001446, 385531196, 394990000, 404377619, 413693824,
  422938394, 432111115, 441211780, 450240189, 459196151, 468079482, 476890003, 485627545, 494291943, 502883042,
  511400691, 519844747, 528215073, 536511539, 544734021, 552882402, 560956569, 568956418, 576881849, 584732768,
  592509089, 600210729, 607837613, 615389669, 622866832, 630269043, 637596249, 644848398, 652025449, 659127362,
  666154103, 673105644, 679981961, 686783035, 693508852, 700159402, 706734680, 713234686, 719659423, 726008901,
  732283132, 738482133, 744605925, 750654533, 756627987, 762526320, 768349569, 774097777, 779770986, 785369247,
  790892612, 796341136, 801714880, 807013907, 812238282, 817388077, 822463364, 827464220, 832390724, 837242961,
  842021015, 846724977, 851354938, 855910993, 860393242, 864801783, 869136722, 873398166, 877586222, 881701003,
  885742624, 889711202, 893606856, 897429709, 901179884, 904857510, 908462715, 911995631, 915456392, 918845134,
  922161995, 925407116, 928580638, 931682707, 934713470, 937673074, 940561670, 943379410, 946126450, 948802944,
  951409050, 953944929, 956410741, 958806649, 961132818, 963389414, 965576606, 967694561, 969743451, 971723449,
  973634727, 975477462, 977251829, 978958006, 980596173, 982166510, 983669198, 985104421, 986472362, 987773207,
  989007142, 990174355, 991275033, 992309368, 993277548, 994179766, 995016215, 995787088, 996492579, 997132884,
  997708199, 998218720, 998664646, 999046176, 999363508, 999616843, 999806673, 999933487, 999997769, 1000000000,
  999940658, 999820216, 999639145, 999397910, 999096975, 998736798, 998317836, 997840541, 997305361, 996712741,
  996063124, 995356948, 994594647, 993776655, 992903398, 991975303, 990992790, 989956280, 988866186, 987722921,
  986526895, 985278512, 983978177, 982626288, 981223241, 979769432, 978265249, 976711080, 975107311, 973454322,
  971752492, 970002198, 968203810, 966357701, 964464236, 962523779, 960536694, 958503337, 956424066, 954299232,
  952129188, 949914280, 947654853, 945351250, 943003812, 940612874, 938178772, 935701838, 933182401, 930620788,
  928017323, 925372329, 922686125, 919959028, 917191352, 914383410, 911535511, 908647964, 905721071, 902755138,
  899750462, 896707344, 893626078, 890506958, 887350275, 884156318, 880925374, 877657727, 874353659, 871013451,
  867637381, 864225725, 860778756, 857296746, 853779964, 850228678, 846643154, 843023655, 839370442, 835683774,
  831963909, 828211102, 824425607, 820607674, 816757555, 812875495, 808961741, 805016537, 801040124, 797032743,
  792994632, 788926027, 784827163, 780698273, 776539587, 772351334, 768133743, 763887039, 759611445, 755307184,
  750974477, 746613543, 742224597, 737807857, 733363535, 728891845, 724392996, 719867197, 715314656, 710735578,
  706130168, 701498627, 696841158, 692157959, 687449229, 682715164, 677955958, 673171805, 668362898, 663529426,
  658671578, 653789542, 648883504, 643953649, 639000160, 634046671, 629093182, 624139693, 619186204, 614232715,
  609279226, 604325737, 599372248, 594418759, 589465270, 584511781, 579558292, 574604803, 569651314, 564697825,
  559744336, 554790847, 549837358, 544883869, 539930380, 534976891, 530023402, 525069913, 520116424, 515162935,
  510209446, 505255957, 500302468, 495348979, 490395490, 485442001, 480488512, 475535023, 470581534, 465628045,
  460674556, 455721067, 450767578, 445814089, 440860600, 435907111, 430953622, 426000133, 421046644, 416093155,
  411139666, 406186177, 401232688, 396279199, 391325710, 386372220, 381418730, 376465240, 371511750, 366558260,
  361604770, 356651280, 351697790, 346744300, 341790810, 336837320, 331883830, 326930340, 321976850, 317023360,
  312069870, 307116380, 302162890, 297209400, 292255910, 287302420, 282348930, 277395440, 272441950, 267488460,
  262534970, 257581480, 252627990, 247674500, 242721010, 237767520, 232814030, 227860540, 222907050, 217953560,
  213000070, 208046580, 203093090, 198139600, 193186110, 188232620, 183279130, 178325640, 173372150, 168418660,
  163465170, 158511680, 153558190, 148604700, 143651210, 138697720, 133744230, 128790740, 123837250, 118883760,
  113930270, 108976780, 104023290, 99069800, 94116310, 89162820, 84209330, 79255840, 74302350, 69348860,
  64395370, 59441880, 54488390, 49534900, 44581410, 39627920, 34674430, 29720940, 24767450, 19813960,
  14860470, 9906980, 4953490, 0]

private def u130 : List Nat :=
[0, 153170639, 305622867, 457356703, 608372162, 758669256, 908247994, 1057108382, 1205250423, 1352674116,
  1499379456, 1645366434, 1790635036, 1935185245, 2079017038, 2222130387, 2364525260, 2506201617, 2647159414, 2787398599,
  2926919115, 3065720897, 3203803873, 3341167963, 3477813079, 3613739123, 3748945989, 3883433562, 4017201715, 4150250311,
  4282579200, 4414188222, 4545077202, 4675245951, 4804694265, 4933421924, 5061428690, 5188714342, 5315278678, 5441121514,
  5566242682, 5690642028, 5814319417, 5937274732, 6059507868, 6181018734, 6301807254, 6421873365, 6541217020, 6659838183,
  6777736831, 6894912955, 7011366557, 7127097651, 7242106261, 7356392424, 7469956186, 7582797604, 7694916745, 7806313684,
  7916988506, 8026941305, 8136172183, 8244681250, 8352468624, 8459534429, 8565878797, 8671501866, 8776403781, 8880584692,
  8984044756, 9086784133, 9188802989, 9290101494, 9390679822, 9490538152, 9589676664, 9688095549, 9785795008, 9882775245,
  9979036465, 10074578873, 10169402675, 10263508077, 10356895285, 10449564505, 10541515946, 10632749816, 10723266320, 10813065663,
  10902148045, 10990513664, 11078162714, 11165095387, 11251311871, 11336812348, 11421596996, 11505665989, 11589019495, 11671657675,
  11753580687, 11834788680, 11915281800, 11995060186, 12074123969, 12152473272, 12230108208, 12307028882, 12383235388, 12458727812,
  12533506228, 12607570699, 12680921276, 12753557999, 12825480896, 12896689981, 12967185255, 13036966706, 13106034308, 13174388019,
  13242027780, 13308953518, 13375165141, 13440662540, 13505445588, 13569514139, 13632868028, 13695507068, 13757431052, 13818639751,
  13879132913, 13938910263, 13997971501, 14056316301, 14113944312, 14170855153, 14227048416, 14282523664, 14337280428, 14391318209,
  14444636472, 14497234648, 14549112131, 14600268276, 14650702399, 14700413772, 14749401625, 14797665140, 14845203453, 14892015646,
  14938100748, 14983457731, 15028085505, 15071982917, 15115148744, 15157581691, 15199280383, 15240243360, 15280469072, 15319955867,
  15358701984, 15396705542, 15433964523, 15470476759, 15506239905, 15541251406, 15575513386, 15609028012, 15641797332, 15673823232,
  15705107645, 15735652468, 15765460279, 15794532296, 15822870346, 15850476218, 15877351664, 15903498399, 15928918100, 15953612407,
  15977582923, 16000831168, 16023358670, 16045166919, 16066257367, 16086631429, 16106290482, 16125235817, 16143468734, 16160990497,
  16177802329, 16193905416, 16209300855, 16223989754, 16237973182, 16251252169, 16263827706, 16275700742, 16286872189, 16297342917,
  16307113702, 16316185334, 16324558562, 16332234093, 16339212593, 16345494685, 16351081627, 16355975192, 16360175744, 16363683720,
  16366499395, 16368623002, 16370054846, 16370795068, 16370843763, 16370201711, 16368868908, 16366845302, 16364130794, 16360725234,
  16356628425, 16351840120, 16346360152, 16340188169, 16333323769, 16325766495, 16317515975, 16308571644, 16298932879, 16288599145,
  16277569705, 16265844205, 16253421933, 16240301966, 16226483319, 16211964942, 16196745721, 16180824635, 16164200435, 16146871801,
  16128837342, 16110095594, 16090645192, 16070484520, 16049611882, 16028025503, 16005723787, 15982704927, 15958966628, 15934506923,
  15909323656, 15883414404, 15856776961, 15829408674, 15801307184, 15772469578, 15742893128, 15712574905, 15681511844, 15649700779,
  15617138384, 15583821160, 15549745492, 15514907610, 15479303584, 15442929332, 15405780556, 15367852959, 15329141851, 15289642334,
  15249349289, 15208257362, 15166360946, 15123654172, 15080130880, 15035784608, 14990608565, 14944595693, 14897738436, 14850028820,
  14801458416, 14752018296, 14701698979, 14650490378, 14598381723, 14545361517, 14491417342, 14436535792, 14380702316, 14323901017,
  14266114409, 14207323051, 14147505099, 14086635642, 14024684984, 13962258677, 13899364645, 13835989507, 13772114280, 13707746905,
  13642884501, 13577617764, 13511772394, 13445428676, 13378583599, 13311234109, 13243377112, 13175009469, 13106127999, 13036729475,
  12966804722, 12896356328, 12825380925, 12753875095, 12681835371, 12609258234, 12536133921, 12462465005, 12388247805, 12313478595,
  12238153567, 12162262399, 12085807650, 12008785356, 11931191461, 11853021857, 11774272369, 11694938753, 11615016694, 11534494877,
  11453375775, 11371654850, 11289327483, 11206388975, 11122834543, 11038747094, 10954195007, 10868996942, 10783162512, 10696671438,
  10609518220, 10521712645, 10433233625, 10344075366, 10254326985, 10163887290, 10072750100, 9980909139, 9888357970, 9795090037,
  9701098662, 9606394143, 9510952318, 9414766065, 9317828067, 9220148880, 9121702824, 9022482108, 8922497441, 8821721885,
  8720204633, 8617898826, 8514776208, 8410827774, 8306044247, 8200416130, 8093954532, 7986628543, 7878427882, 7769342007,
  7659360039, 7548493288, 7436707741, 7323991542, 7210332502, 7095752363, 6980221974, 6863675953, 6746154849, 6627632188,
  6508070856, 6387496712, 6265849596, 6143164933, 6019368326, 5894480977, 5768474094, 5641326854, 5513023348, 5383539302,
  5252849238, 5120934260, 4987770733, 4853334157, 4717600808, 4580538376, 4442142823, 4302358819, 4161154535, 4018496413,
  3874348719, 3728673258, 3581430250, 3432576141, 3282065504, 3129849002, 2975885187, 2820102197, 2662438232, 2502826264,
  2341192772, 2177457066, 2011530720, 1843315173, 1672704865, 1499568701, 1323765717, 1145133809, 963483393, 778591947,
  590187811, 397939206, 201425666, 0]

private def c172_m0 : List Nat :=
[0, 126905718, 253223896, 378954613, 504097943, 628653956, 752622717, 876004285, 998798714, 1121006054,
  1242626348, 1363659634, 1484105944, 1603965303, 1723237732, 1841923243, 1960021844, 2077533534, 2194458309, 2310796156,
  2426547055, 2541710979, 2656287892, 2770277750, 2883680501, 2996496085, 3108724432, 3220365463, 3331419089, 3441885213,
  3551763727, 3661054514, 3769757444, 3877872379, 3985399170, 4092337654, 4198687659, 4304449000, 4409621478, 4514204883,
  4618198990, 4721603563, 4824418350, 4926643085, 5028277488, 5129321262, 5229774096, 5329635661, 5428905612, 5527583587,
  5625669205, 5723162066, 5820061752, 5916367825, 6012079826, 6107197275, 6201719669, 6295646482, 6388977164, 6481711141,
  6573847811, 6665386545, 6756326685, 6846667545, 6936408406, 7025548518, 7114087094, 7202023313, 7289356313, 7376085193,
  7462209008, 7547726768, 7632637432, 7716939907, 7800633042, 7883715626, 7966186379, 8048043947, 8129286894, 8209913690,
  8289922699, 8369312155, 8448083426, 8526237862, 8603776794, 8680701536, 8757013742, 8832715215, 8907807198, 8982290917,
  9056167555, 9129438302, 9202104331, 9274166797, 9345626836, 9416485543, 9486744019, 9556403348, 9625464597, 9693928813,
  9761797001, 9829070120, 9895749165, 9961835167, 10027329031, 10092231617, 10156543876, 10220266713, 10283401043, 10345947901,
  10407908110, 10469282444, 10530071689, 10590276669, 10649898131, 10708936806, 10767393405, 10825268620, 10882563125, 10939277605,
  10995412726, 11050969105, 11105947340, 11160348040, 11214171796, 11267419241, 11320090927, 11372187292, 11423708817, 11474655964,
  11525029720, 11574830052, 11624057394, 11672712162, 11720794749, 11768305529, 11815244855, 11861613061, 11907410458, 11952637304,
  11997293869, 12041380403, 12084897133, 12127844266, 12170221987, 12212030423, 12253269715, 12293939981, 12334041319, 12373573802,
  12412537444, 12450932272, 12488758292, 12526015485, 12562703808, 12598823195, 12634373555, 12669354772, 12703766666, 12737609072,
  12770881798, 12803584629, 12835717322, 12867279608, 12898271701, 12928694212, 12958546695, 12987828760, 13016539904, 13044679593,
  13072247353, 13099242592, 13125664686, 13151513533, 13176788443, 13201488695, 13225613535, 13249162176, 13272133798, 13294527546,
  13316342630, 13337578124, 13358233066, 13378306457, 13397797366, 13416704717, 13435027395, 13452764354, 13469914397, 13486476621,
  13502449855, 13517832769, 13532623991, 13546822102, 13560425635, 13573433196, 13585843221, 13597654094, 13608864148, 13619471661,
  13629474987, 13638872293, 13647661686, 13655841214, 13663409063, 13670363258, 13676701458, 13682421569, 13687521356, 13691998381,
  13695850371, 13699074715, 13701669024, 13703630491, 13704956446, 13705644069, 13705690435, 13705092542, 13703847265, 13701951349,
  13699401447, 13696194095, 13692325706, 13687792576, 13682590833, 13676716605, 13670165720, 13662933845, 13655016477, 13646408931,
  13637106326, 13627103578, 13616395379, 13604976186, 13592840203, 13579981424, 13566393461, 13552069601, 13537002780, 13521185547,
  13504610024, 13487267862, 13469150186, 13450247557, 13430549826, 13410046080, 13388724521, 13366572314, 13343575394, 13319718188,
  13294983262, 13269350798, 13242796956, 13215858749, 13188534473, 13160822396, 13132720778, 13104289458, 13075555682, 13046425028,
  13016895694, 12986961592, 12956625146, 12925884497, 12894737764, 12863183048, 12831214041, 12798833194, 12766038546, 12732828115,
  12699199900, 12665147356, 12630663853, 12595756433, 12560432223, 12524670612, 12488464741, 12451831157, 12414762969, 12377262716,
  12339352087, 12300995307, 12262185232, 12222924354, 12183220100, 12143060265, 12102442419, 12061364094, 12019822812, 11977816053,
  11935346372, 11892411219, 11849002841, 11805118582, 11760761030, 11715927496, 11670625901, 11624842862, 11578559393, 11531783432,
  11484512096, 11436836077, 11388581072, 11339827365, 11290571940, 11240811742, 11190543672, 11139764589, 11088471308, 11036660600,
  10984323286, 10931461951, 10878073223, 10824153681, 10769699854, 10714708220, 10659169012, 10603084800, 10546451898, 10489266576,
  10431525023, 10373216913, 10314344800, 10254904717, 10194892603, 10134304346, 10073135767, 10011382617, 9949040576, 9886098325,
  9822558332, 9758416054, 9693666867, 9628306066, 9562328864, 9495818162, 9428842333, 9361220032, 9292960867, 9224044552,
  9154465581, 9084233735, 9013327920, 8941742336, 8869566093, 8796697992, 8723131845, 8648861369, 8573880119, 8498181532,
  8421758923, 8344622581, 8266748336, 8188129057, 8108757420, 8028643971, 7947763021, 7866106770, 7783685917, 7700473513,
  7616518742, 7531774734, 7446213222, 7359825189, 7272601346, 7184532185, 7095628803, 7005860276, 6915216309, 6823686347,
  6731259496, 6637947051, 6543714984, 6448551422, 6352444159, 6255414920, 6157434536, 6058437606, 5958464658, 5857489199,
  5755474092, 5652445174, 5548342261, 5443200751, 5336946224, 5229599853, 5121132817, 5011524262, 4900758247, 4788810464,
  4675655400, 4561274119, 4445642946, 4328737339, 4210533526, 4090999147, 3970130113, 3847871036, 3724190027, 3599053460,
  3472425531, 3344267966, 3214540901, 3083200688, 2950201799, 2815494783, 2679038067, 2540759647, 2400597567, 2258484619,
  2114347077, 1968104015, 1819666732, 1668936341, 1515806891, 1360146811, 1201814538, 1040647202, 876454195, 709011563,
  538045498, 363220639, 184109358, 0]

private def c172_out : List Nat :=
[0, 126905429, 253223320, 378953752, 504096799, 628652531, 752621013, 876002304, 998796458, 1121003524,
  1242623547, 1363656563, 1484102605, 1603961699, 1723233864, 1841919114, 1960017455, 2077528888, 2194453407, 2310791000,
  2426541648, 2541705323, 2656281989, 2770271602, 2883674110, 2996489453, 3108717561, 3220358355, 3331411746, 3441877637,
  3551755920, 3661046478, 3769749181, 3877863891, 3985390459, 4092328723, 4198678509, 4304439633, 4409611896, 4514195088,
  4618188985, 4721593350, 4824407931, 4926632462, 5028266663, 5129310237, 5229762873, 5329624242, 5428893999, 5527571782,
  5625657210, 5723149884, 5820049385, 5916355274, 6012067093, 6107184362, 6201706578, 6295633216, 6388963725, 6481697531,
  6573834031, 6665372598, 6756312573, 6846653270, 6936393971, 7025533924, 7114072344, 7202008408, 7289341256, 7376069986,
  7462193653, 7547711266, 7632621785, 7716924117, 7800617112, 7883699558, 7966170175, 8048027609, 8129270424, 8209897090,
  8289905971, 8369295301, 8448066449, 8526220763, 8603759576, 8680684201, 8756996292, 8832697651, 8907789522, 8982273131,
  9056149661, 9129420302, 9202086227, 9274148590, 9345608529, 9416467138, 9486725518, 9556384753, 9625445909, 9693910034,
  9761778133, 9829051165, 9895730125, 9961816044, 10027309826, 10092212332, 10156524512, 10220247272, 10283381527, 10345928312,
  10407888449, 10469262713, 10530051890, 10590256803, 10649878201, 10708916813, 10767373350, 10825248505, 10882542952, 10939257376,
  10995392442, 11050948768, 11105926951, 11160327602, 11214151310, 11267398709, 11320070350, 11372166671, 11423688154, 11474635261,
  11525008978, 11574809273, 11624036580, 11672691313, 11720773867, 11768284616, 11815223913, 11861592091, 11907389462, 11952616283,
  11997272824, 12041359335, 12084876044, 12127823157, 12170200860, 12212009279, 12253248555, 12293918807, 12334020132, 12373552604,
  12412516236, 12450911056, 12488737069, 12525994256, 12562682575, 12598801959, 12634352317, 12669333534, 12703745429, 12737587837,
  12770860567, 12803563402, 12835696101, 12867258394, 12898250495, 12928673016, 12958525510, 12987807587, 13016518744, 13044658447,
  13072226223, 13099221479, 13125643591, 13151492457, 13176767388, 13201467662, 13225592526, 13249141192, 13272112839, 13294506613,
  13316321724, 13337557247, 13358212219, 13378285642, 13397776583, 13416683967, 13435006680, 13452743675, 13469893755, 13486456017,
  13502429289, 13517812243, 13532603506, 13546801659, 13560405235, 13573412841, 13585822912, 13597633832, 13608843933, 13619451494,
  13629454870, 13638852226, 13647641671, 13655821252, 13663389154, 13670343404, 13676681659, 13682401826, 13687501670, 13691978753,
  13695830802, 13699055207, 13701649578, 13703611107, 13704937125, 13705624812, 13705671242, 13705073415, 13703828205, 13701932357,
  13699382524, 13696175242, 13692306924, 13687773865, 13682572194, 13676698039, 13670147228, 13662915428, 13654998136, 13646390666,
  13637088138, 13627085468, 13616377348, 13604958236, 13592822334, 13579963637, 13566375756, 13552051979, 13536985242, 13521168094,
  13504592657, 13487250582, 13469132994, 13450230454, 13430532812, 13410029155, 13388707687, 13366555571, 13343558743, 13319701629,
  13294966797, 13269334428, 13242780681, 13215842570, 13188518389, 13160806407, 13132704884, 13104273659, 13075539978, 13046409420,
  13016880182, 12986946175, 12956609824, 12925869270, 12894722633, 12863168012, 12831199100, 12798818348, 12766023795, 12732813460,
  12699185341, 12665132892, 12630649484, 12595742159, 12560418044, 12524656528, 12488450752, 12451817263, 12414749170, 12377249012,
  12339338478, 12300981793, 12262171813, 12222911030, 12183206871, 12143047131, 12102429380, 12061351150, 12019809963, 11977803299,
  11935333713, 11892398655, 11848990372, 11805106208, 11760748751, 11715915313, 11670613813, 11624830870, 11578547496, 11531771631,
  11484500390, 11436824467, 11388569558, 11339815946, 11290560616, 11240800513, 11190532538, 11139753550, 11088460364, 11036649751,
  10984312532, 10931451292, 10878062659, 10824143212, 10769689481, 10714697942, 10659158829, 10603074712, 10546441905, 10489256679,
  10431515221, 10373207206, 10314335189, 10254895201, 10194883182, 10134295020, 10073126536, 10011373481, 9949031535, 9886089379,
  9822549481, 9758407298, 9693658206, 9628297500, 9562320393, 9495809786, 9428834052, 9361211847, 9292952777, 9224036557,
  9154457681, 9084225931, 9013320211, 8941734722, 8869558574, 8796690568, 8723124516, 8648854135, 8573872980, 8498174488,
  8421751974, 8344615727, 8266741577, 8188122394, 8108750852, 8028637498, 7947756643, 7866100487, 7783679729, 7700467421,
  7616512745, 7531768832, 7446207415, 7359819477, 7272595730, 7184526664, 7095623377, 7005854945, 6915211073, 6823681206,
  6731254450, 6637942101, 6543710129, 6448546662, 6352439494, 6255410350, 6157430062, 6058433227, 5958460374, 5857485010,
  5755469998, 5652441175, 5548338357, 5443196943, 5336942511, 5229596235, 5121129294, 5011520835, 4900754915, 4788807227,
  4675652258, 4561271072, 4445639994, 4328734482, 4210530764, 4090996480, 3970127541, 3847868560, 3724187646, 3599051175,
  3472423341, 3344265872, 3214538902, 3083198784, 2950199990, 2815493069, 2679036448, 2540758123, 2400596138, 2258483285,
  2114345838, 1968102871, 1819665683, 1668935387, 1515806033, 1360146048, 1201813870, 1040646630, 876453718, 709011182,
  538045212, 363220448, 184109262, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 423 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 293 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 79855386 80474420 1000000 tailC_130_1024 293 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 174523229279 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    174523229279 * 619034 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 423, (runPrimalTours 423 130 1024 60 (gsInitList180 423)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 423) (b := 130) (epsP := 1024) (s_sub_b := 293) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 79855386) (bp := 80474420) (p := 619034) (q := 1000000)
    (D := 1000000000) (A := 174523229279) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 423 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 251) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 423 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 251) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 423 172 44000 20 u130 = c172_out := by
  have ha0 : runPrimalTours 423 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 423 172 44000 20 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 423 172 44000 t u130) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 423 172 44000 14 6 u130).trans
        ((congrArg (runPrimalTours 423 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 423 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 423 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 126905427 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 423 W14_D_FIN W14_EPS_172 (runCone 423 w14OuterCone c172_out) = 126905427 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 126905427 D24 (439072 * 439072) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 423 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 423 423 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 423 423 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 423, (gsSchedUQ24_180 423 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 423 w14OuterStages = (runPrimalTours 423 172 W14_EPS_172 20 (runPrimalTours 423 130 W14_EPS_PRE 60 (gsInitList180 423))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 423 w14OuterStages = (runPrimalTours 423 172 44000 20 (runPrimalTours 423 130 1024 60 (gsInitList180 423))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 423 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 423) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 423) (le_refl 423)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 423) (le_refl 423)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 126905427 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 423 W14_D_FIN W14_EPS_172
            (runCone 423 w14OuterCone (gsSchedUQ24_180 423 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 423 W14_D_FIN W14_EPS_172 (runCone 423 w14OuterCone c172_out) := hmono_n
      _ = 126905427 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((126905427 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((439072 * 439072 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
