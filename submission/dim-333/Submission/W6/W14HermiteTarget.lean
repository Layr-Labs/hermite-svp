import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 333` Hermite Multiplier (`gamma = 19968538 / 1000000 = 19.968538`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x12` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `100466285` (`gamma_exact = 19.967953 <= 19.968538`).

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
def W14_GAMMA_NUM : Nat := 19968538
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 12 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  []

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
[0, 838594816, 1672137856, 2500629120, 3324068608, 4142456320, 4955792256, 5764076416, 6567308800, 7365489408,
  8158618240, 8946695296, 9729720576, 10507694080, 11280615808, 12048485760, 12811303936, 13569070336, 14321784960, 15069447808,
  15812058880, 16549618176, 17282125696, 18009581440, 18731985408, 19449337600, 20161638016, 20868886656, 21571083520, 22268228608,
  22960321920, 23647363456, 24329353216, 25006291200, 25678177408, 26345011840, 27006794496, 27663525376, 28315204480, 28961831808,
  29603407360, 30239931136, 30871403136, 31497823360, 32119191808, 32735508480, 33346773376, 33952986496, 34554147840, 35150257408,
  35741315200, 36327321216, 36908275456, 37484177920, 38055028608, 38620827520, 39181574656, 39737270016, 40287913600, 40833505408,
  41374045440, 41909533696, 42439970176, 42965354880, 43485687808, 44000968960, 44511198336, 45016375936, 45516501760, 46011575808,
  46501598080, 46986568576, 47466487296, 47941354240, 48411169408, 48875932800, 49335644416, 49790304256, 50239912320, 50684468608,
  51123973120, 51558425856, 51987826816, 52412176000, 52831473408, 53245719040, 53654912896, 54059054976, 54458145280, 54852183808,
  55241170560, 55625105536, 56003988736, 56377820160, 56746599808, 57110327680, 57469003776, 57822628096, 58171200640, 58514721408,
  58853190400, 59186607616, 59514973056, 59838286720, 60156548608, 60469758720, 60777917056, 61081023616, 61379078400, 61672081408,
  61960032640, 62242932096, 62520779776, 62793575680, 63061319808, 63324012160, 63581652736, 63834241536, 64081778560, 64324263808,
  64561697280, 64794078976, 65021408896, 65243687040, 65460913408, 65673088000, 65880210816, 66082281856, 66279301120, 66471268608,
  66658184320, 66840048256, 67016860416, 67188620800, 67355329408, 67516986240, 67673591296, 67825144576, 67971646080, 68113095808,
  68249493760, 68380839936, 68507134336, 68628376960, 68744567808, 68855706880, 68961794176, 69062829696, 69158813440, 69249745408,
  69335625600, 69416454016, 69492230656, 69562955520, 69628628608, 69689249920, 69744819456, 69795337216, 69840803200, 69881217408,
  69916579840, 69946890496, 69972149376, 69992356480, 70007511808, 70017615360, 70022667136, 70022667136, 70017615360, 70007511808,
  69992356480, 69972149376, 69946890496, 69916579840, 69881217408, 69840803200, 69795337216, 69744819456, 69689249920, 69628628608,
  69562955520, 69492230656, 69416454016, 69335625600, 69249745408, 69158813440, 69062829696, 68961794176, 68855706880, 68744567808,
  68628376960, 68507134336, 68380839936, 68249493760, 68113095808, 67971646080, 67825144576, 67673591296, 67516986240, 67355329408,
  67188620800, 67016860416, 66840048256, 66658184320, 66471268608, 66279301120, 66082281856, 65880210816, 65673088000, 65460913408,
  65243687040, 65021408896, 64794078976, 64561697280, 64324263808, 64081778560, 63834241536, 63581652736, 63324012160, 63061319808,
  62793575680, 62520779776, 62242932096, 61960032640, 61672081408, 61379078400, 61081023616, 60777917056, 60469758720, 60156548608,
  59838286720, 59514973056, 59186607616, 58853190400, 58514721408, 58171200640, 57822628096, 57469003776, 57110327680, 56746599808,
  56377820160, 56003988736, 55625105536, 55241170560, 54852183808, 54458145280, 54059054976, 53654912896, 53245719040, 52831473408,
  52412176000, 51987826816, 51558425856, 51123973120, 50684468608, 50239912320, 49790304256, 49335644416, 48875932800, 48411169408,
  47941354240, 47466487296, 46986568576, 46501598080, 46011575808, 45516501760, 45016375936, 44511198336, 44000968960, 43485687808,
  42965354880, 42439970176, 41909533696, 41374045440, 40833505408, 40287913600, 39737270016, 39181574656, 38620827520, 38055028608,
  37484177920, 36908275456, 36327321216, 35741315200, 35150257408, 34554147840, 33952986496, 33346773376, 32735508480, 32119191808,
  31497823360, 30871403136, 30239931136, 29603407360, 28961831808, 28315204480, 27663525376, 27006794496, 26345011840, 25678177408,
  25006291200, 24329353216, 23647363456, 22960321920, 22268228608, 21571083520, 20868886656, 20161638016, 19449337600, 18731985408,
  18009581440, 17282125696, 16549618176, 15812058880, 15069447808, 14321784960, 13569070336, 12811303936, 12048485760, 11280615808,
  10507694080, 9729720576, 8946695296, 8158618240, 7365489408, 6567308800, 5764076416, 4955792256, 4142456320, 3324068608,
  2500629120, 1672137856, 838594816, 0]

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
[0, 121104802, 241493036, 361164892, 480120559, 598360219, 715884050, 832692226, 948784915, 1064162279,
  1178824474, 1292771650, 1406003953, 1518521523, 1630324490, 1741412977, 1851787097, 1961446954, 2070392644, 2178624251,
  2286141850, 2392945504, 2499035264, 2604411170, 2709073250, 2813021518, 2916255975, 3018776609, 3120583395, 3221676289,
  3322055234, 3421720155, 3520670961, 3618907544, 3716429775, 3813237510, 3909330582, 4004708805, 4099371972, 4193319854,
  4286552200, 4379068734, 4470869156, 4561953140, 4652320334, 4741970358, 4830902805, 4919117236, 5006613184, 5093390148,
  5179447594, 5264784953, 5349401619, 5433296948, 5516470254, 5598920811, 5680647847, 5761650546, 5841928042, 5921479418,
  6000303703, 6078399869, 6155766826, 6232403421, 6308308432, 6383480562, 6457918437, 6531620598, 6604585493, 6676811471,
  6748296771, 6819039512, 6889037677, 6958289096, 7026791425, 7094542110, 7161543273, 7227797082, 7293305585, 7358070669,
  7422094266, 7485378272, 7547925266, 7609736466, 7670813699, 7731158754, 7790773383, 7849659301, 7907818185, 7965251676,
  8021961376, 8077948805, 8133215490, 8187762922, 8241592553, 8294705798, 8347104034, 8398788552, 8449760653, 8500021599,
  8549572614, 8598414884, 8646549506, 8693977588, 8740700200, 8786718371, 8832033091, 8876645311, 8920555941, 8963765852,
  9006275820, 9048086635, 9089199046, 9129613760, 9169331443, 9208352719, 9246678845, 9284311593, 9321251329, 9357498488,
  9393053347, 9427916137, 9462087164, 9495566569, 9528354448, 9560451580, 9591857961, 9622573539, 9652598214, 9681931838,
  9710574213, 9738525091, 9765784306, 9792351507, 9818226290, 9843408199, 9867896863, 9891691715, 9914792133, 9937197583,
  9958907326, 9979921009, 10000237921, 10019857138, 10038777674, 10056998480, 10074518442, 10091336540, 10107451523, 10122862072,
  10137566796, 10151564231, 10164853013, 10177431524, 10189298070, 10200450874, 10210888341, 10220608665, 10229609549, 10237889027,
  10245444944, 10252274876, 10258376616, 10263747512, 10268385206, 10272286783, 10275449516, 10277870477, 10279546599, 10280474718,
  10280651506, 10280073466, 10278736981, 10276638282, 10273773439, 10270138371, 10265728778, 10260540364, 10254568439, 10247808105,
  10240254243, 10231901499, 10222744267, 10212776676, 10201992567, 10190385479, 10177948620, 10164674932, 10150556858, 10135586425,
  10119755205, 10103054269, 10085474136, 10067004718, 10047635246, 10027354223, 10006149231, 9984006864, 9960912571, 9936850455,
  9911803031, 9885750856, 9858672087, 9830541814, 9801330339, 9771643216, 9741488367, 9710852413, 9679716369, 9648088178,
  9615964958, 9583437405, 9550331218, 9516726683, 9482620789, 9448010483, 9412892669, 9377264209, 9341121922, 9304462581,
  9267277012, 9229567801, 9191331581, 9152564934, 9113264394, 9073426440, 9033041311, 8992111579, 8950633562, 8908603535,
  8866017690, 8822865705, 8779150139, 8734867028, 8690012316, 8644581895, 8598571590, 8551977158, 8504794282, 8457011648,
  8408631729, 8359649988, 8310061805, 8259862480, 8209047232, 8157698967, 8105886063, 8053427181, 8000331934, 7946580043,
  7892166008, 7837099616, 7781359779, 7724940703, 7667931506, 7610230994, 7551832987, 7492731209, 7432919223, 7372390473,
  7311138281, 7249172945, 7186470303, 7123023233, 7058824419, 6993884415, 6928177542, 6861696010, 6794450526, 6726414153,
  6657636084, 6588069460, 6517686026, 6446476776, 6374432432, 6301543498, 6227821084, 6153234278, 6077772800, 6001426108,
  5924183323, 5846055756, 5767009392, 5687032376, 5606112519, 5524271563, 5441480358, 5357673521, 5272891600, 5187108123,
  5100285974, 5012451014, 4923543082, 4833597602, 4742540178, 4650392012, 4557124312, 4462716256, 4367151933, 4270407070,
  4172456190, 4073280395, 3972856051, 3871158659, 3768164493, 3663841244, 3558184874, 3451140053, 3342674953, 3232756014,
  3121347503, 3008411225, 2893907401, 2777792475, 2660021022, 2540543703, 2419319072, 2296275265, 2171350483, 2044477699,
  1915583390, 1784586867, 1651399704, 1515923341, 1378052216, 1237655235, 1094591434, 948698709, 799787476, 647635213,
  491970260, 332460838, 168686482, 0]

private def eVec130 : List Nat :=
[0, 16868164, 33597326, 50186975, 66636617, 82945774, 99113981, 115140794, 131025778, 146768516,
  162368608, 177825664, 193139311, 208309191, 223334958, 238216281, 252952842, 267544338, 281990476, 296290979,
  310445582, 324454033, 338316091, 352031530, 365600134, 379021699, 392296035, 405422960, 418402307, 431233919,
  443917650, 456453364, 468840938, 481080258, 493171222, 505113736, 516907718, 528553095, 540049807, 551397799,
  562597028, 573647462, 584549075, 595301853, 605905789, 616360887, 626667157, 636824621, 646833306, 656693251,
  666404499, 675967106, 685381131, 694646644, 703763723, 712732451, 721552921, 730225232, 738749491, 747125812,
  755354315, 763435128, 771368386, 779154230, 786792807, 794284271, 801628784, 808826511, 815877626, 822782307,
  829540740, 836153115, 842619628, 848940481, 855115882, 861146043, 867032083, 872775109, 878376222, 883836513,
  889157065, 894338954, 899383246, 904290999, 909063265, 913701084, 918205491, 922577513, 926818168, 930928466,
  934909410, 938761996, 942487209, 946086031, 949559434, 952908382, 956133832, 959236735, 962218033, 965078662,
  967819550, 970441618, 972945780, 975332943, 977604006, 979759864, 981801402, 983729500, 985545030, 987248858,
  988841843, 990324839, 991698690, 992964237, 994122313, 995173745, 996119352, 996959949, 997696344, 998329338,
  998859726, 999288298, 999615838, 999843121, 999970920, 1000000000, 999931120, 999765033, 999502488, 999144226,
  998690983, 998143491, 997502474, 996768652, 995942738, 995025441, 994017464, 992919505, 991732255, 990456401,
  989092626, 987641605, 986104009, 984480505, 982771753, 980978409, 979101123, 977140543, 975097307, 972972052,
  970765409, 968478004, 966110458, 963663388, 961137405, 958533117, 955851125, 953092028, 950256418, 947344884,
  944358011, 941296377, 938160558, 934951125, 931668643, 928313675, 924886778, 921388505, 917819407, 914180026,
  910470904, 906692578, 902845580, 898930438, 894947676, 890897814, 886781369, 882598852, 878350773, 874037635,
  869659938, 865218180, 860712853, 856144446, 851513445, 846820330, 842065580, 837249669, 832373067, 827436241,
  822439654, 817383766, 812269034, 807095909, 801864842, 796576277, 791230657, 785828421, 780370005, 774855840,
  769286355, 763661976, 757983126, 752250223, 746463683, 740677143, 734890603, 729104063, 723317523, 717530983,
  711744443, 705957903, 700171363, 694384823, 688598283, 682811743, 677025203, 671238663, 665452123, 659665583,
  653879043, 648092503, 642305963, 636519423, 630732883, 624946343, 619159803, 613373263, 607586723, 601800183,
  596013643, 590227103, 584440563, 578654023, 572867483, 567080943, 561294403, 555507863, 549721323, 543934783,
  538148243, 532361703, 526575163, 520788623, 515002083, 509215543, 503429003, 497642463, 491855923, 486069383,
  480282843, 474496303, 468709763, 462923223, 457136683, 451350143, 445563603, 439777063, 433990523, 428203983,
  422417443, 416630903, 410844363, 405057823, 399271283, 393484743, 387698203, 381911663, 376125123, 370338583,
  364552043, 358765503, 352978963, 347192423, 341405883, 335619343, 329832803, 324046263, 318259723, 312473183,
  306686643, 300900103, 295113563, 289327023, 283540483, 277753943, 271967403, 266180863, 260394323, 254607783,
  248821243, 243034703, 237248163, 231461623, 225675083, 219888543, 214102003, 208315463, 202528923, 196742383,
  190955843, 185169303, 179382763, 173596223, 167809683, 162023143, 156236603, 150450063, 144663523, 138876983,
  133090443, 127303902, 121517361, 115730820, 109944279, 104157738, 98371197, 92584656, 86798115, 81011574,
  75225033, 69438492, 63651951, 57865410, 52078869, 46292328, 40505787, 34719246, 28932705, 23146164,
  17359623, 11573082, 5786541, 0]

private def u130 : List Nat :=
[0, 121104803, 241493037, 361164893, 480120560, 598360220, 715884051, 832692227, 948784916, 1064162280,
  1178824475, 1292771651, 1406003954, 1518521524, 1630324491, 1741412978, 1851787098, 1961446955, 2070392645, 2178624252,
  2286141851, 2392945505, 2499035265, 2604411171, 2709073251, 2813021519, 2916255976, 3018776610, 3120583396, 3221676290,
  3322055235, 3421720156, 3520670962, 3618907545, 3716429776, 3813237511, 3909330583, 4004708806, 4099371973, 4193319855,
  4286552201, 4379068735, 4470869157, 4561953141, 4652320335, 4741970359, 4830902806, 4919117237, 5006613185, 5093390149,
  5179447595, 5264784954, 5349401620, 5433296949, 5516470255, 5598920812, 5680647848, 5761650547, 5841928043, 5921479419,
  6000303704, 6078399870, 6155766827, 6232403422, 6308308433, 6383480563, 6457918438, 6531620599, 6604585494, 6676811472,
  6748296772, 6819039513, 6889037678, 6958289097, 7026791426, 7094542111, 7161543274, 7227797083, 7293305586, 7358070670,
  7422094267, 7485378273, 7547925267, 7609736467, 7670813700, 7731158755, 7790773384, 7849659302, 7907818186, 7965251677,
  8021961377, 8077948806, 8133215491, 8187762923, 8241592554, 8294705799, 8347104035, 8398788553, 8449760654, 8500021600,
  8549572615, 8598414885, 8646549507, 8693977589, 8740700201, 8786718372, 8832033092, 8876645312, 8920555942, 8963765853,
  9006275821, 9048086636, 9089199047, 9129613761, 9169331444, 9208352720, 9246678846, 9284311594, 9321251330, 9357498489,
  9393053348, 9427916138, 9462087165, 9495566570, 9528354449, 9560451581, 9591857962, 9622573540, 9652598215, 9681931839,
  9710574214, 9738525092, 9765784307, 9792351508, 9818226291, 9843408200, 9867896864, 9891691716, 9914792134, 9937197584,
  9958907327, 9979921010, 10000237922, 10019857139, 10038777675, 10056998481, 10074518443, 10091336541, 10107451524, 10122862073,
  10137566797, 10151564232, 10164853014, 10177431525, 10189298071, 10200450875, 10210888342, 10220608666, 10229609550, 10237889028,
  10245444945, 10252274877, 10258376617, 10263747513, 10268385207, 10272286784, 10275449517, 10277870478, 10279546600, 10280474719,
  10280651507, 10280073467, 10278736982, 10276638283, 10273773440, 10270138372, 10265728779, 10260540365, 10254568440, 10247808106,
  10240254244, 10231901500, 10222744268, 10212776677, 10201992568, 10190385480, 10177948621, 10164674933, 10150556859, 10135586426,
  10119755206, 10103054270, 10085474137, 10067004719, 10047635247, 10027354224, 10006149232, 9984006865, 9960912572, 9936850456,
  9911803032, 9885750857, 9858672088, 9830541815, 9801330340, 9771643217, 9741488368, 9710852414, 9679716370, 9648088179,
  9615964959, 9583437406, 9550331219, 9516726684, 9482620790, 9448010484, 9412892670, 9377264210, 9341121923, 9304462582,
  9267277013, 9229567802, 9191331582, 9152564935, 9113264395, 9073426441, 9033041312, 8992111580, 8950633563, 8908603536,
  8866017691, 8822865706, 8779150140, 8734867029, 8690012317, 8644581896, 8598571591, 8551977159, 8504794283, 8457011649,
  8408631730, 8359649989, 8310061806, 8259862481, 8209047233, 8157698968, 8105886064, 8053427182, 8000331935, 7946580044,
  7892166009, 7837099617, 7781359780, 7724940704, 7667931507, 7610230995, 7551832988, 7492731210, 7432919224, 7372390474,
  7311138282, 7249172946, 7186470304, 7123023234, 7058824420, 6993884416, 6928177543, 6861696011, 6794450527, 6726414154,
  6657636085, 6588069461, 6517686027, 6446476777, 6374432433, 6301543499, 6227821085, 6153234279, 6077772801, 6001426109,
  5924183324, 5846055757, 5767009393, 5687032377, 5606112520, 5524271564, 5441480359, 5357673522, 5272891601, 5187108124,
  5100285975, 5012451015, 4923543083, 4833597603, 4742540179, 4650392013, 4557124313, 4462716257, 4367151934, 4270407071,
  4172456191, 4073280396, 3972856052, 3871158660, 3768164494, 3663841245, 3558184875, 3451140054, 3342674954, 3232756015,
  3121347504, 3008411226, 2893907402, 2777792476, 2660021023, 2540543704, 2419319073, 2296275266, 2171350484, 2044477700,
  1915583391, 1784586868, 1651399705, 1515923342, 1378052217, 1237655236, 1094591435, 948698710, 799787477, 647635214,
  491970261, 332460839, 168686483, 0]

private def c172_out : List Nat :=
[0, 100466287, 200327858, 299585867, 398241452, 496295706, 593749731, 690604611, 786861412, 882521183,
  977584927, 1072053604, 1165928209, 1259209773, 1351899201, 1443997352, 1535505178, 1626423584, 1716753484, 1806495915,
  1895651698, 1984221608, 2072206430, 2159606989, 2246424032, 2332658289, 2418310472, 2503381273, 2587871365, 2671781434,
  2755112145, 2837864116, 2920037945, 3001634241, 3082653594, 3163096638, 3242963924, 3322255890, 3400973018, 3479115770,
  3556685132, 3633681072, 3710104024, 3785954402, 3861232601, 3935938995, 4010073937, 4083637760, 4156630776, 4229053242,
  4300905428, 4372187584, 4442899938, 4513042697, 4582616045, 4651620109, 4720055030, 4787920928, 4855217898, 4921946015,
  4988105292, 5053695757, 5118717415, 5183170247, 5247054211, 5310369240, 5373115243, 5435292105, 5496899645, 5557937698,
  5618406073, 5678304553, 5737632897, 5796390835, 5854578581, 5912196747, 5969244885, 6025722607, 6081629409, 6136964757,
  6191728178, 6245919079, 6299536836, 6352581347, 6405051923, 6456947842, 6508268350, 6559012661, 6609179953, 6658769372,
  6707780128, 6756211295, 6804061912, 6851330979, 6898017565, 6944120594, 6989638951, 7034571591, 7078917316, 7122675223,
  7165844140, 7208422739, 7250409647, 7291803444, 7332602665, 7372805915, 7412411630, 7451418194, 7489823940, 7527627146,
  7564826167, 7601419168, 7637404257, 7672779482, 7707543029, 7741692923, 7775226823, 7808142635, 7840438124, 7872110852,
  7903158546, 7933578595, 7963368610, 7992525783, 8021047446, 8048930778, 8076172853, 8102770670, 8128721104, 8154020900,
  8178666712, 8202655075, 8225982401, 8248644987, 8270638961, 8291960451, 8312605285, 8332569130, 8351847482, 8370435657,
  8388328774, 8405521749, 8422009273, 8437785805, 8452845547, 8467182495, 8480790259, 8493662127, 8505791035, 8517169532,
  8527789739, 8537643308, 8546721364, 8555014468, 8562512471, 8569204459, 8575078635, 8580122163, 8584320980, 8587659511,
  8590120323, 8591683598, 8592325496, 8592583029, 8592454492, 8591938155, 8591032276, 8589796695, 8588258658, 8586323744,
  8583990150, 8581251787, 8578111080, 8574566170, 8570615177, 8566256200, 8561482932, 8556297824, 8550698916, 8544684225,
  8538251750, 8531394946, 8524107182, 8516395502, 8508267031, 8499701159, 8490691027, 8481253183, 8471380734, 8461076220,
  8450361331, 8439200291, 8427585956, 8415520817, 8403012303, 8390048208, 8376626102, 8362743516, 8348397973, 8333586954,
  8318313012, 8302573599, 8286360961, 8269672442, 8252510630, 8234872836, 8216766980, 8198179681, 8179091951, 8159511730,
  8139436134, 8118955855, 8097896590, 8076338622, 8054278937, 8031714478, 8008642148, 7985058805, 7960961264, 7936346295,
  7911204721, 7885539125, 7859346136, 7832622333, 7805364246, 7777568351, 7749224883, 7720336410, 7690899247, 7660909665,
  7630363852, 7599251481, 7567575108, 7535330764, 7502514390, 7469121873, 7435149033, 7400591623, 7365445321, 7329698809,
  7293354555, 7256408016, 7218854568, 7180689506, 7141908044, 7102593082, 7062812992, 7022386431, 6981323005, 6939602430,
  6897219199, 6854183093, 6810473018, 6766083174, 6721102671, 6675430309, 6629059902, 6581985165, 6534199655, 6485696807,
  6436469937, 6386529334, 6335850828, 6284427289, 6232251392, 6179333683, 6125648472, 6071187960, 6015962846, 5959946182,
  5903187150, 5845638881, 5787273108, 5728080815, 5668052712, 5607179290, 5545471647, 5482898859, 5419450631, 5355116408,
  5289885296, 5223768591, 5156732263, 5088764440, 5019852917, 4950019418, 4879234774, 4807433584, 4734656376, 4660876656,
  4586057289, 4510224110, 4433316936, 4355371166, 4276312378, 4196161746, 4114890449, 4032477634, 3948907359, 3864155316,
  3778195992, 3691010451, 3602575018, 3512865150, 3421857076, 3329518437, 3235845143, 3140781806, 3044296536, 2946355709,
  2846923519, 2745961694, 2643430369, 2539285896, 2433482747, 2325971470, 2216710493, 2105627813, 1992661472, 1877744263,
  1760802460, 1641755137, 1520513593, 1396978942, 1271045232, 1142580891, 1011444358, 877472762, 740475495, 600228603,
  456458278, 308829159, 156913618, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 333 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 203 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 58753566 59209020 1000000 tailC_130_1024 203 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 115770083372 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    115770083372 * 455454 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 333, (runPrimalTours 333 130 1024 40 (gsInitList180 333)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 333) (b := 130) (epsP := 1024) (s_sub_b := 203) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 58753566) (bp := 59209020) (p := 455454) (q := 1000000)
    (D := 1000000000) (A := 115770083372) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 333 172 44000 12 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 161) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 333 W14_D_FIN W14_EPS_172 (runCone 333 w14OuterCone c172_out) = 100466285 := by
  change gsClosingVal 333 172 44000 c172_out = 100466285
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 100466285 D24 (19968538 * 19968538) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 333 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 333 333 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 333 333 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 333, (gsSchedUQ24_180 333 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 333 w14OuterStages = (runPrimalTours 333 172 W14_EPS_172 12 (runPrimalTours 333 130 W14_EPS_PRE 40 (gsInitList180 333))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 333 w14OuterStages = (runPrimalTours 333 172 44000 12 (runPrimalTours 333 130 1024 40 (gsInitList180 333))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 12 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 333 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 333) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 333) (le_refl 333)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 333) (le_refl 333)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 100466285 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 333 W14_D_FIN W14_EPS_172
            (runCone 333 w14OuterCone (gsSchedUQ24_180 333 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 333 W14_D_FIN W14_EPS_172 (runCone 333 w14OuterCone c172_out) := hmono_n
      _ = 100466285 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((100466285 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((19968538 * 19968538 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
