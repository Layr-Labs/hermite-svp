import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 342` Hermite Multiplier (`gamma = 21690499 / 1000000 = 21.690499`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x14` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `103242770` (`gamma_exact = 21.690499 <= 21.690499`).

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
def W14_GAMMA_NUM : Nat := 21690499
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 14 W14_EPS_172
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
[0, 861327808, 1717603840, 2568828096, 3415000576, 4256121280, 5092190208, 5923207360, 6749172736, 7570086336,
  8385948160, 9196758208, 10002516480, 10803222976, 11598877696, 12389480640, 13175031808, 13955531200, 14730978816, 15501374656,
  16266718720, 17027011008, 17782251520, 18532440256, 19277577216, 20017662400, 20752695808, 21482677440, 22207607296, 22927485376,
  23642311680, 24352086208, 25056808960, 25756479936, 26451099136, 27140666560, 27825182208, 28504646080, 29179058176, 29848418496,
  30512727040, 31171983808, 31826188800, 32475342016, 33119443456, 33758493120, 34392491008, 35021437120, 35645331456, 36264174016,
  36877964800, 37486703808, 38090391040, 38689026496, 39282610176, 39871142080, 40454622208, 41033050560, 41606427136, 42174751936,
  42738024960, 43296246208, 43849415680, 44397533376, 44940599296, 45478613440, 46011575808, 46539486400, 47062345216, 47580152256,
  48092907520, 48600611008, 49103262720, 49600862656, 50093410816, 50580907200, 51063351808, 51540744640, 52013085696, 52480374976,
  52942612480, 53399798208, 53851932160, 54299014336, 54741044736, 55178023360, 55609950208, 56036825280, 56458648576, 56875420096,
  57287139840, 57693807808, 58095424000, 58491988416, 58883501056, 59269961920, 59651371008, 60027728320, 60399033856, 60765287616,
  61126489600, 61482639808, 61833738240, 62179784896, 62520779776, 62856722880, 63187614208, 63513453760, 63834241536, 64149977536,
  64460661760, 64766294208, 65066874880, 65362403776, 65652880896, 65938306240, 66218679808, 66494001600, 66764271616, 67029489856,
  67289656320, 67544771008, 67794833920, 68039845056, 68279804416, 68514712000, 68744567808, 68969371840, 69189124096, 69403824576,
  69613473280, 69818070208, 70017615360, 70212108736, 70401550336, 70585940160, 70765278208, 70939564480, 71108798976, 71272981696,
  71432112640, 71586191808, 71735219200, 71879194816, 72018118656, 72151990720, 72280811008, 72404579520, 72523296256, 72636961216,
  72745574400, 72849135808, 72947645440, 73041103296, 73129509376, 73212863680, 73291166208, 73364416960, 73432615936, 73495763136,
  73553858560, 73606902208, 73654894080, 73697834176, 73735722496, 73768559040, 73796343808, 73819076800, 73836758016, 73849387456,
  73856965120, 73859491008, 73856965120, 73849387456, 73836758016, 73819076800, 73796343808, 73768559040, 73735722496, 73697834176,
  73654894080, 73606902208, 73553858560, 73495763136, 73432615936, 73364416960, 73291166208, 73212863680, 73129509376, 73041103296,
  72947645440, 72849135808, 72745574400, 72636961216, 72523296256, 72404579520, 72280811008, 72151990720, 72018118656, 71879194816,
  71735219200, 71586191808, 71432112640, 71272981696, 71108798976, 70939564480, 70765278208, 70585940160, 70401550336, 70212108736,
  70017615360, 69818070208, 69613473280, 69403824576, 69189124096, 68969371840, 68744567808, 68514712000, 68279804416, 68039845056,
  67794833920, 67544771008, 67289656320, 67029489856, 66764271616, 66494001600, 66218679808, 65938306240, 65652880896, 65362403776,
  65066874880, 64766294208, 64460661760, 64149977536, 63834241536, 63513453760, 63187614208, 62856722880, 62520779776, 62179784896,
  61833738240, 61482639808, 61126489600, 60765287616, 60399033856, 60027728320, 59651371008, 59269961920, 58883501056, 58491988416,
  58095424000, 57693807808, 57287139840, 56875420096, 56458648576, 56036825280, 55609950208, 55178023360, 54741044736, 54299014336,
  53851932160, 53399798208, 52942612480, 52480374976, 52013085696, 51540744640, 51063351808, 50580907200, 50093410816, 49600862656,
  49103262720, 48600611008, 48092907520, 47580152256, 47062345216, 46539486400, 46011575808, 45478613440, 44940599296, 44397533376,
  43849415680, 43296246208, 42738024960, 42174751936, 41606427136, 41033050560, 40454622208, 39871142080, 39282610176, 38689026496,
  38090391040, 37486703808, 36877964800, 36264174016, 35645331456, 35021437120, 34392491008, 33758493120, 33119443456, 32475342016,
  31826188800, 31171983808, 30512727040, 29848418496, 29179058176, 28504646080, 27825182208, 27140666560, 26451099136, 25756479936,
  25056808960, 24352086208, 23642311680, 22927485376, 22207607296, 21482677440, 20752695808, 20017662400, 19277577216, 18532440256,
  17782251520, 17027011008, 16266718720, 15501374656, 14730978816, 13955531200, 13175031808, 12389480640, 11598877696, 10803222976,
  10002516480, 9196758208, 8385948160, 7570086336, 6749172736, 5923207360, 5092190208, 4256121280, 3415000576, 2568828096,
  1717603840, 861327808, 0]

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
[0, 124281635, 247844870, 370689911, 492816964, 614226238, 734917940, 854892277, 974149453, 1092689668,
  1210513120, 1327620003, 1444010509, 1559684825, 1674643135, 1788885616, 1902412442, 2015223781, 2127319794, 2238700639,
  2349366465, 2459317418, 2568553637, 2677075253, 2784882389, 2891975158, 2998353665, 3104018004, 3208968261, 3313204510,
  3416726814, 3519535224, 3621629780, 3723010510, 3823677428, 3923630535, 4022869819, 4121395254, 4219206798, 4316304392,
  4412687963, 4508357419, 4603312651, 4697553532, 4791079916, 4883891638, 4975988511, 5067370328, 5158036860, 5247987855,
  5337223038, 5425742109, 5513544742, 5600630586, 5686999260, 5772650356, 5857583437, 5941798034, 6025293648, 6108069744,
  6190125753, 6271461069, 6352075047, 6431967003, 6511136209, 6589581895, 6667303243, 6744299388, 6820569414, 6896112349,
  6970927165, 7045012772, 7118368017, 7190991677, 7262882457, 7334038982, 7404459792, 7474143337, 7543087965, 7611291915,
  7678753306, 7745470120, 7811440189, 7876661168, 7941130502, 8004850315, 8067822774, 8130049927, 8191533660, 8252275906,
  8312278562, 8371544206, 8430074056, 8487869939, 8544933644, 8601266923, 8656871491, 8711749025, 8765901165, 8819329514,
  8872035592, 8924020927, 8975287009, 9025835290, 9075667185, 9124784071, 9173187239, 9220877989, 9267857585, 9314127250,
  9359688170, 9404541442, 9448688174, 9492129435, 9534866255, 9576899625, 9618230494, 9658859774, 9698788334, 9738016952,
  9776546417, 9814377478, 9851510842, 9887947175, 9923687100, 9958731875, 9993083273, 10026741658, 10059707467, 10091980975,
  10123562415, 10154452092, 10184650147, 10214156675, 10242972456, 10271097486, 10298531713, 10325275038, 10351327311, 10376688335,
  10401357863, 10425335727, 10448621577, 10471215010, 10493115569, 10514322882, 10534836384, 10554655452, 10573779551, 10592207944,
  10609940277, 10626975838, 10643313704, 10658952890, 10673892346, 10688130958, 10701667705, 10714501338, 10726630537, 10738053911,
  10748769996, 10758777427, 10768074588, 10776659783, 10784531237, 10791687354, 10798126327, 10803845861, 10808843989, 10813118555,
  10816667136, 10819487526, 10821577072, 10822933415, 10823553642, 10823435025, 10822574635, 10820969407, 10818616175, 10815511613,
  10811652222, 10807034387, 10801654338, 10795508145, 10788591726, 10780900783, 10772431019, 10763177744, 10753136060, 10742300848,
  10730666754, 10718228171, 10704979230, 10690913771, 10676025332, 10660307122, 10643752083, 10626352659, 10608100876, 10588988305,
  10569006018, 10548144534, 10526393766, 10503742944, 10480180571, 10455694229, 10430270512, 10403894869, 10376551403, 10348222628,
  10318889103, 10288528984, 10257117360, 10224624535, 10191656061, 10158219862, 10124302557, 10089885163, 10054975621, 10019571050,
  9983762146, 9947374609, 9910488724, 9873101479, 9835209822, 9796810658, 9757900848, 9718477211, 9678536520, 9638069600,
  9597079039, 9555561469, 9513513472, 9470931581, 9427812277, 9384145797, 9339934714, 9295175347, 9249863970, 9203996775,
  9157563439, 9110566523, 9063002062, 9014866000, 8966154229, 8916862574, 8866986791, 8816522565, 8765458581, 8713797312,
  8661534220, 8608664686, 8555184011, 8501087412, 8446457796, 8391363542, 8335623310, 8279246713, 8222213472, 8164518087,
  8106170345, 8047149158, 7987448732, 7927158184, 7866176322, 7804496965, 7742113837, 7679020501, 7615210400, 7550676858,
  7485430172, 7419446180, 7352717760, 7285237595, 7217016241, 7148028018, 7078265135, 7007738301, 6936420578, 6864361159,
  6791513185, 6717848400, 6643357799, 6568032104, 6491861819, 6414858054, 6336989898, 6258247070, 6178619028, 6098094893,
  6016685975, 5934358261, 5851099895, 5766898688, 5681776382, 5595703826, 5508615638, 5420552367, 5331487539, 5241384040,
  5150267729, 5058078446, 4964851615, 4870512841, 4775083325, 4678534275, 4580844868, 4481999195, 4381972982, 4280740751,
  4178283606, 4074577912, 3969599169, 3863323653, 3755719053, 3646781333, 3536455162, 3424708711, 3311508422, 3196818561,
  3080600933, 2962815758, 2843419482, 2722366678, 2599608009, 2475102027, 2348776870, 2220570738, 2090416603, 1958240944,
  1823963071, 1687494558, 1548736844, 1407584369, 1263906038, 1117560887, 968386812, 816194228, 660760615, 501814311,
  339023539, 171967832, 0]

private def eVec130 : List Nat :=
[0, 16189811, 32252894, 48188748, 63996888, 79676844, 95228161, 110650398, 125943128, 141105939,
  156138434, 171040227, 185810949, 200450241, 214957760, 229333175, 243576167, 257686432, 271663676, 285507619,
  299217993, 312794542, 326237020, 339545196, 352718847, 365757765, 378661750, 391430616, 404064184, 416562289,
  428924775, 441151498, 453242322, 465197122, 477015785, 488698204, 500244286, 511653942, 522927099, 534063688,
  545063651, 555926939, 566653512, 577243339, 587696396, 598012669, 608192153, 618234848, 628140765, 637909922,
  647542345, 657038068, 666397131, 675619583, 684705479, 693654884, 702467867, 711144506, 719684884, 728089093,
  736357230, 744489399, 752485710, 760346281, 768071235, 775660701, 783114815, 790433717, 797617554, 804666480,
  811580653, 818360237, 825005401, 831516321, 837893176, 844136151, 850245438, 856221230, 862063729, 867773140,
  873349672, 878793539, 884104962, 889284162, 894331369, 899247597, 904033854, 908691140, 913220446, 917622758,
  921899052, 926050298, 930077457, 933981484, 937763326, 941423923, 944964207, 948385105, 951687535, 954872407,
  957940626, 960893089, 963730688, 966454305, 969064817, 971563094, 973950000, 976226391, 978393117, 980451023,
  982400944, 984243713, 985980152, 987611080, 989137308, 990559643, 991878882, 993095820, 994211242, 995225931,
  996140660, 996956199, 997673311, 998292752, 998815275, 999241625, 999572541, 999808757, 999951003, 1000000000,
  999956467, 999821114, 999594649, 999277772, 998871179, 998375559, 997791598, 997119975, 996361364, 995516435,
  994585852, 993570273, 992470352, 991286738, 990020075, 988671002, 987240152, 985728155, 984135634, 982463210,
  980711497, 978881105, 976972639, 974986699, 972923882, 970784779, 968569976, 966280057, 963915598, 961477174,
  958965352, 956380699, 953723774, 950995132, 948195327, 945324904, 942384408, 939374377, 936295346, 933147846,
  929932403, 926649541, 923299778, 919883628, 916401603, 912854208, 909241947, 905565319, 901824819, 898020938,
  894154163, 890224979, 886233866, 882181300, 878067753, 873893695, 869659591, 865365904, 861013091, 856601607,
  852131904, 847604429, 843019627, 838377939, 833679802, 828925651, 824115916, 819251025, 814331403, 809357470,
  804329644, 799248340, 794113969, 788926939, 783687655, 778396520, 773053931, 767660286, 762215977, 756721392,
  751176920, 745582944, 739939845, 734248001, 728556157, 722864313, 717172469, 711480625, 705788780, 700096935,
  694405090, 688713245, 683021400, 677329555, 671637710, 665945865, 660254020, 654562175, 648870330, 643178485,
  637486640, 631794795, 626102950, 620411105, 614719260, 609027415, 603335570, 597643725, 591951880, 586260035,
  580568190, 574876345, 569184500, 563492655, 557800810, 552108965, 546417120, 540725275, 535033430, 529341585,
  523649740, 517957895, 512266050, 506574205, 500882360, 495190515, 489498670, 483806825, 478114980, 472423135,
  466731290, 461039445, 455347600, 449655755, 443963910, 438272065, 432580220, 426888375, 421196530, 415504685,
  409812840, 404120995, 398429150, 392737305, 387045460, 381353615, 375661770, 369969925, 364278080, 358586235,
  352894390, 347202545, 341510700, 335818855, 330127010, 324435165, 318743320, 313051475, 307359630, 301667785,
  295975940, 290284095, 284592250, 278900405, 273208560, 267516715, 261824870, 256133025, 250441180, 244749335,
  239057490, 233365645, 227673800, 221981955, 216290110, 210598265, 204906420, 199214575, 193522730, 187830885,
  182139040, 176447195, 170755350, 165063505, 159371660, 153679815, 147987970, 142296125, 136604280, 130912435,
  125220590, 119528745, 113836900, 108145055, 102453210, 96761365, 91069520, 85377675, 79685830, 73993985,
  68302140, 62610295, 56918450, 51226605, 45534760, 39842915, 34151070, 28459225, 22767380, 17075535,
  11383690, 5691845, 0]

private def u130 : List Nat :=
[0, 124281636, 247844871, 370689912, 492816965, 614226239, 734917941, 854892278, 974149454, 1092689669,
  1210513121, 1327620004, 1444010510, 1559684826, 1674643136, 1788885617, 1902412443, 2015223782, 2127319795, 2238700640,
  2349366466, 2459317419, 2568553638, 2677075254, 2784882390, 2891975159, 2998353666, 3104018005, 3208968262, 3313204511,
  3416726815, 3519535225, 3621629781, 3723010511, 3823677429, 3923630536, 4022869820, 4121395255, 4219206799, 4316304393,
  4412687964, 4508357420, 4603312652, 4697553533, 4791079917, 4883891639, 4975988512, 5067370329, 5158036861, 5247987856,
  5337223039, 5425742110, 5513544743, 5600630587, 5686999261, 5772650357, 5857583438, 5941798035, 6025293649, 6108069745,
  6190125754, 6271461070, 6352075048, 6431967004, 6511136210, 6589581896, 6667303244, 6744299389, 6820569415, 6896112350,
  6970927166, 7045012773, 7118368018, 7190991678, 7262882458, 7334038983, 7404459793, 7474143338, 7543087966, 7611291916,
  7678753307, 7745470121, 7811440190, 7876661169, 7941130503, 8004850316, 8067822775, 8130049928, 8191533661, 8252275907,
  8312278563, 8371544207, 8430074057, 8487869940, 8544933645, 8601266924, 8656871492, 8711749026, 8765901166, 8819329515,
  8872035593, 8924020928, 8975287010, 9025835291, 9075667186, 9124784072, 9173187240, 9220877990, 9267857586, 9314127251,
  9359688171, 9404541443, 9448688175, 9492129436, 9534866256, 9576899626, 9618230495, 9658859775, 9698788335, 9738016953,
  9776546418, 9814377479, 9851510843, 9887947176, 9923687101, 9958731876, 9993083274, 10026741659, 10059707468, 10091980976,
  10123562416, 10154452093, 10184650148, 10214156676, 10242972457, 10271097487, 10298531714, 10325275039, 10351327312, 10376688336,
  10401357864, 10425335728, 10448621578, 10471215011, 10493115570, 10514322883, 10534836385, 10554655453, 10573779552, 10592207945,
  10609940278, 10626975839, 10643313705, 10658952891, 10673892347, 10688130959, 10701667706, 10714501339, 10726630538, 10738053912,
  10748769997, 10758777428, 10768074589, 10776659784, 10784531238, 10791687355, 10798126328, 10803845862, 10808843990, 10813118556,
  10816667137, 10819487527, 10821577073, 10822933416, 10823553643, 10823435026, 10822574636, 10820969408, 10818616176, 10815511614,
  10811652223, 10807034388, 10801654339, 10795508146, 10788591727, 10780900784, 10772431020, 10763177745, 10753136061, 10742300849,
  10730666755, 10718228172, 10704979231, 10690913772, 10676025333, 10660307123, 10643752084, 10626352660, 10608100877, 10588988306,
  10569006019, 10548144535, 10526393767, 10503742945, 10480180572, 10455694230, 10430270513, 10403894870, 10376551404, 10348222629,
  10318889104, 10288528985, 10257117361, 10224624536, 10191656062, 10158219863, 10124302558, 10089885164, 10054975622, 10019571051,
  9983762147, 9947374610, 9910488725, 9873101480, 9835209823, 9796810659, 9757900849, 9718477212, 9678536521, 9638069601,
  9597079040, 9555561470, 9513513473, 9470931582, 9427812278, 9384145798, 9339934715, 9295175348, 9249863971, 9203996776,
  9157563440, 9110566524, 9063002063, 9014866001, 8966154230, 8916862575, 8866986792, 8816522566, 8765458582, 8713797313,
  8661534221, 8608664687, 8555184012, 8501087413, 8446457797, 8391363543, 8335623311, 8279246714, 8222213473, 8164518088,
  8106170346, 8047149159, 7987448733, 7927158185, 7866176323, 7804496966, 7742113838, 7679020502, 7615210401, 7550676859,
  7485430173, 7419446181, 7352717761, 7285237596, 7217016242, 7148028019, 7078265136, 7007738302, 6936420579, 6864361160,
  6791513186, 6717848401, 6643357800, 6568032105, 6491861820, 6414858055, 6336989899, 6258247071, 6178619029, 6098094894,
  6016685976, 5934358262, 5851099896, 5766898689, 5681776383, 5595703827, 5508615639, 5420552368, 5331487540, 5241384041,
  5150267730, 5058078447, 4964851616, 4870512842, 4775083326, 4678534276, 4580844869, 4481999196, 4381972983, 4280740752,
  4178283607, 4074577913, 3969599170, 3863323654, 3755719054, 3646781334, 3536455163, 3424708712, 3311508423, 3196818562,
  3080600934, 2962815759, 2843419483, 2722366679, 2599608010, 2475102028, 2348776871, 2220570739, 2090416604, 1958240945,
  1823963072, 1687494559, 1548736845, 1407584370, 1263906039, 1117560888, 968386813, 816194229, 660760616, 501814312,
  339023540, 171967833, 0]

private def c172_out : List Nat :=
[0, 103242771, 205868708, 307879144, 409275392, 510059106, 610232088, 709795583, 808750815, 907098968,
  1004841232, 1101978780, 1198512767, 1294444329, 1389774561, 1484504564, 1578635422, 1672168201, 1765103949, 1857443671,
  1949188326, 2040338909, 2130896451, 2220861857, 2310235986, 2399019790, 2487214173, 2574820051, 2661838459, 2748270219,
  2834116107, 2919376907, 3004053444, 3088146465, 3171656700, 3254584861, 3336931640, 3418697710, 3499883757, 3580490446,
  3660518395, 3739968202, 3818840476, 3897135807, 3974854829, 4051998093, 4128566037, 4204559143, 4279977873, 4354823213,
  4429095131, 4502794061, 4575920418, 4648474595, 4720456967, 4791867887, 4862707688, 4932976682, 5002675126, 5071803291,
  5140361426, 5208349758, 5275768495, 5342617821, 5408897863, 5474608763, 5539750639, 5604323588, 5668327683, 5731762938,
  5794629381, 5856927017, 5918655828, 5979815770, 6040406777, 6100428759, 6159881599, 6218765117, 6277079148, 6334823501,
  6391997960, 6448602282, 6504636198, 6560099923, 6614994068, 6669318185, 6723071886, 6776254667, 6828865994, 6880905394,
  6932372274, 6983266010, 7033586500, 7083333055, 7132504953, 7181101440, 7229121729, 7276565000, 7323430398, 7369717133,
  7415424279, 7460550875, 7505095921, 7549058486, 7592437494, 7635231830, 7677440448, 7719062152, 7760096038, 7800540934,
  7840395512, 7879658399, 7918328175, 7956403375, 7993882604, 8030764298, 8067046841, 8102728566, 8137807751, 8172282751,
  8206151731, 8239412799, 8272064003, 8304103529, 8335529402, 8366339281, 8396531072, 8426102540, 8455051247, 8483374920,
  8511070948, 8538136942, 8564570095, 8590367737, 8615527048, 8640045102, 8663918898, 8687145312, 8709721087, 8731642878,
  8752907220, 8773510526, 8793449091, 8812719044, 8831316513, 8849237326, 8866477150, 8883031482, 8898895636, 8914064732,
  8928533686, 8942297190, 8955349701, 8967685423, 8979298350, 8990182093, 9000329940, 9009734827, 9018389303, 9026285490,
  9033415038, 9039769074, 9045338157, 9050112139, 9054080106, 9057230262, 9059549770, 9061024566, 9061639076, 9061375867,
  9060215121, 9058132998, 9055666510, 9052813953, 9049573595, 9045943696, 9041984095, 9037722038, 9033063104, 9028005489,
  9022543106, 9016678379, 9010409449, 9003734435, 8996651438, 8989154150, 8981245022, 8972922093, 8964183382, 8955026886,
  8945446061, 8935434277, 8924998576, 8914146085, 8902856193, 8891122041, 8878960176, 8866363707, 8853335173, 8839896263,
  8826011202, 8811672846, 8796883687, 8781651152, 8765963036, 8749816909, 8733210303, 8716140740, 8698605700, 8680607738,
  8662144304, 8643207645, 8623795105, 8603909272, 8583547457, 8562717581, 8541406261, 8519594511, 8497290269, 8474490652,
  8451286353, 8427503068, 8403221080, 8378437374, 8353148895, 8327352544, 8301045180, 8274223618, 8246884629, 8219019034,
  8190629418, 8161712409, 8132264586, 8102282478, 8071762563, 8040695074, 8009082581, 7976921398, 7944207796, 7910937962,
  7877101571, 7842701178, 7807732814, 7772192419, 7736075881, 7699379021, 7662097590, 7624227268, 7585756736, 7546688462,
  7507017903, 7466740435, 7425851353, 7384345870, 7342306887, 7299802777, 7256652195, 7212864749, 7168420153, 7123312901,
  7077552774, 7031118678, 6984004813, 6936300289, 6887903907, 6838809479, 6789010722, 6738501191, 6687274323, 6635323433,
  6582658810, 6529256284, 6475108724, 6420208806, 6364567076, 6308157845, 6250973313, 6193024179, 6134283494, 6074800442,
  6014528153, 5953438360, 5891522046, 5828769922, 5765172480, 5700740817, 5635444009, 5569271761, 5502213518, 5434258386,
  5365417660, 5295657312, 5224965469, 5153329925, 5080772405, 5007263740, 4932738529, 4857237300, 4780733560, 4703190172,
  4624632973, 4545001779, 4464331989, 4382549181, 4299674529, 4215679212, 4130542376, 4044248080, 3956772016, 3868088671,
  3778179109, 3687019655, 3594585767, 3500853673, 3405791013, 3309393698, 3211606341, 3112397051, 3011732203, 2909575993,
  2805890147, 2700634801, 2593766307, 2485239137, 2375003840, 2263018843, 2149212142, 2033521781, 1915880552, 1796214729,
  1674443386, 1550477822, 1424219150, 1295561419, 1164373058, 1030512504, 893816887, 754095599, 611124687, 464630341,
  314277201, 159637639, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 342 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 212 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 61292673 61767810 1000000 tailC_130_1024 212 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 121113624142 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    121113624142 * 475137 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 342, (runPrimalTours 342 130 1024 40 (gsInitList180 342)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 342) (b := 130) (epsP := 1024) (s_sub_b := 212) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 61292673) (bp := 61767810) (p := 475137) (q := 1000000)
    (D := 1000000000) (A := 121113624142) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 342 172 44000 14 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 170) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 342 W14_D_FIN W14_EPS_172 (runCone 342 w14OuterCone c172_out) = 103242770 := by
  change gsClosingVal 342 172 44000 c172_out = 103242770
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 103242770 D24 (21690499 * 21690499) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 342 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 342 342 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 342 342 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 342, (gsSchedUQ24_180 342 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 342 w14OuterStages = (runPrimalTours 342 172 W14_EPS_172 14 (runPrimalTours 342 130 W14_EPS_PRE 40 (gsInitList180 342))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 342 w14OuterStages = (runPrimalTours 342 172 44000 14 (runPrimalTours 342 130 1024 40 (gsInitList180 342))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 14 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 342 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 342) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 342) (le_refl 342)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 342) (le_refl 342)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 103242770 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 342 W14_D_FIN W14_EPS_172
            (runCone 342 w14OuterCone (gsSchedUQ24_180 342 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 342 W14_D_FIN W14_EPS_172 (runCone 342 w14OuterCone c172_out) := hmono_n
      _ = 103242770 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((103242770 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((21690499 * 21690499 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
