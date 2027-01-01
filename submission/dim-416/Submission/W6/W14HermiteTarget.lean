import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 416` Hermite Multiplier (`gamma = 413598 / 10000 = 41.359800`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x19` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `124899927` (`gamma_exact = 41.359738 <= 41.359800`).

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
def W14_GAMMA_NUM : Nat := 413598
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 19 W14_EPS_172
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
[0, 1048243520, 2091435264, 3129575232, 4162663424, 5190699840, 6213684480, 7231617344, 8244498432, 9252327744,
  10255105280, 11252831040, 12245505024, 13233127232, 14215697664, 15193216320, 16165683200, 17133098304, 18095461632, 19052773184,
  20005032960, 20952240960, 21894397184, 22831501632, 23763554304, 24690555200, 25612504320, 26529401664, 27441247232, 28348041024,
  29249783040, 30146473280, 31038111744, 31924698432, 32806233344, 33682716480, 34554147840, 35420527424, 36281855232, 37138131264,
  37989355520, 38835528000, 39676648704, 40512717632, 41343734784, 42169700160, 42990613760, 43806475584, 44617285632, 45423043904,
  46223750400, 47019405120, 47810008064, 48595559232, 49376058624, 50151506240, 50921902080, 51687246144, 52447538432, 53202778944,
  53952967680, 54698104640, 55438189824, 56173223232, 56903204864, 57628134720, 58348012800, 59062839104, 59772613632, 60477336384,
  61177007360, 61871626560, 62561193984, 63245709632, 63925173504, 64599585600, 65268945920, 65933254464, 66592511232, 67246716224,
  67895869440, 68539970880, 69179020544, 69813018432, 70441964544, 71065858880, 71684701440, 72298492224, 72907231232, 73510918464,
  74109553920, 74703137600, 75291669504, 75875149632, 76453577984, 77026954560, 77595279360, 78158552384, 78716773632, 79269943104,
  79818060800, 80361126720, 80899140864, 81432103232, 81960013824, 82482872640, 83000679680, 83513434944, 84021138432, 84523790144,
  85021390080, 85513938240, 86001434624, 86483879232, 86961272064, 87433613120, 87900902400, 88363139904, 88820325632, 89272459584,
  89719541760, 90161572160, 90598550784, 91030477632, 91457352704, 91879176000, 92295947520, 92707667264, 93114335232, 93515951424,
  93912515840, 94304028480, 94690489344, 95071898432, 95448255744, 95819561280, 96185815040, 96547017024, 96903167232, 97254265664,
  97600312320, 97941307200, 98277250304, 98608141632, 98933981184, 99254768960, 99570504960, 99881189184, 100186821632, 100487402304,
  100782931200, 101073408320, 101358833664, 101639207232, 101914529024, 102184799040, 102450017280, 102710183744, 102965298432, 103215361344,
  103460372480, 103700331840, 103935239424, 104165095232, 104389899264, 104609651520, 104824352000, 105034000704, 105238597632, 105438142784,
  105632636160, 105822077760, 106006467584, 106185805632, 106360091904, 106529326400, 106693509120, 106852640064, 107006719232, 107155746624,
  107299722240, 107438646080, 107572518144, 107701338432, 107825106944, 107943823680, 108057488640, 108166101824, 108269663232, 108368172864,
  108461630720, 108550036800, 108633391104, 108711693632, 108784944384, 108853143360, 108916290560, 108974385984, 109027429632, 109075421504,
  109118361600, 109156249920, 109189086464, 109216871232, 109239604224, 109257285440, 109269914880, 109277492544, 109280018432, 109277492544,
  109269914880, 109257285440, 109239604224, 109216871232, 109189086464, 109156249920, 109118361600, 109075421504, 109027429632, 108974385984,
  108916290560, 108853143360, 108784944384, 108711693632, 108633391104, 108550036800, 108461630720, 108368172864, 108269663232, 108166101824,
  108057488640, 107943823680, 107825106944, 107701338432, 107572518144, 107438646080, 107299722240, 107155746624, 107006719232, 106852640064,
  106693509120, 106529326400, 106360091904, 106185805632, 106006467584, 105822077760, 105632636160, 105438142784, 105238597632, 105034000704,
  104824352000, 104609651520, 104389899264, 104165095232, 103935239424, 103700331840, 103460372480, 103215361344, 102965298432, 102710183744,
  102450017280, 102184799040, 101914529024, 101639207232, 101358833664, 101073408320, 100782931200, 100487402304, 100186821632, 99881189184,
  99570504960, 99254768960, 98933981184, 98608141632, 98277250304, 97941307200, 97600312320, 97254265664, 96903167232, 96547017024,
  96185815040, 95819561280, 95448255744, 95071898432, 94690489344, 94304028480, 93912515840, 93515951424, 93114335232, 92707667264,
  92295947520, 91879176000, 91457352704, 91030477632, 90598550784, 90161572160, 89719541760, 89272459584, 88820325632, 88363139904,
  87900902400, 87433613120, 86961272064, 86483879232, 86001434624, 85513938240, 85021390080, 84523790144, 84021138432, 83513434944,
  83000679680, 82482872640, 81960013824, 81432103232, 80899140864, 80361126720, 79818060800, 79269943104, 78716773632, 78158552384,
  77595279360, 77026954560, 76453577984, 75875149632, 75291669504, 74703137600, 74109553920, 73510918464, 72907231232, 72298492224,
  71684701440, 71065858880, 70441964544, 69813018432, 69179020544, 68539970880, 67895869440, 67246716224, 66592511232, 65933254464,
  65268945920, 64599585600, 63925173504, 63245709632, 62561193984, 61871626560, 61177007360, 60477336384, 59772613632, 59062839104,
  58348012800, 57628134720, 56903204864, 56173223232, 55438189824, 54698104640, 53952967680, 53202778944, 52447538432, 51687246144,
  50921902080, 50151506240, 49376058624, 48595559232, 47810008064, 47019405120, 46223750400, 45423043904, 44617285632, 43806475584,
  42990613760, 42169700160, 41343734784, 40512717632, 39676648704, 38835528000, 37989355520, 37138131264, 36281855232, 35420527424,
  34554147840, 33682716480, 32806233344, 31924698432, 31038111744, 30146473280, 29249783040, 28348041024, 27441247232, 26529401664,
  25612504320, 24690555200, 23763554304, 22831501632, 21894397184, 20952240960, 20005032960, 19052773184, 18095461632, 17133098304,
  16165683200, 15193216320, 14215697664, 13233127232, 12245505024, 11252831040, 10255105280, 9252327744, 8244498432, 7231617344,
  6213684480, 5190699840, 4162663424, 3129575232, 2091435264, 1048243520, 0]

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
[0, 150683167, 300647986, 449894452, 598422556, 746232284, 893323619, 1039696538, 1185351013, 1330287012,
  1474504495, 1618003418, 1760783729, 1902845371, 2044188279, 2184812381, 2324717597, 2463903839, 2602371009, 2740119001,
  2877147700, 3013456979, 3149046701, 3283916716, 3418066864, 3551496970, 3684206845, 3816196285, 3947465070, 4078012962,
  4207839740, 4336945202, 4465329164, 4592991458, 4719931930, 4846150444, 4971646885, 5096421147, 5220473139, 5343802785,
  5466410022, 5588294803, 5709457092, 5829896866, 5949614116, 6068608844, 6186881064, 6304430800, 6421258089, 6537362977,
  6652745521, 6767405788, 6881343853, 6994559801, 7107053726, 7218825730, 7329875923, 7440204423, 7549811354, 7658696848,
  7766861043, 7874304084, 7981026121, 8087027311, 8192307814, 8296867796, 8400707427, 8503826881, 8606226336, 8707905974,
  8808865985, 8909106570, 9008627933, 9107430279, 9205513813, 9302878740, 9399525268, 9495453602, 9590663948, 9685156515,
  9778931510, 9871989140, 9964329609, 10055953117, 10146859862, 10237050038, 10326523837, 10415281446, 10503323049, 10590648823,
  10677258942, 10763153574, 10848332880, 10932797018, 11016546137, 11099580383, 11181899895, 11263504804, 11344395233, 11424571295,
  11504033095, 11582780727, 11660814277, 11738133819, 11814739416, 11890631119, 11965808968, 12040272991, 12114023202, 12187059602,
  12259382179, 12330990907, 12401885744, 12472066631, 12541533495, 12610286244, 12678324769, 12745648943, 12812258620, 12878153634,
  12943333800, 13007798910, 13071548735, 13134583023, 13196901499, 13258503863, 13319389789, 13379558926, 13439010893, 13497745282,
  13555761656, 13613059546, 13669638453, 13725497842, 13780637144, 13835055753, 13888753024, 13941728273, 13993980772, 14045509751,
  14096314392, 14146393830, 14195747149, 14244373377, 14292271486, 14339440386, 14385878924, 14431585877, 14476559949, 14520799766,
  14564303869, 14607070706, 14649098627, 14690385870, 14730930554, 14770730661, 14809784023, 14848088295, 14885640922, 14922444027,
  14958499779, 14993810225, 15028377251, 15062202790, 15095288738, 15127637674, 15159250817, 15190129993, 15220276991, 15249693563,
  15278381424, 15306342251, 15333577684, 15360089326, 15385878697, 15410947325, 15435296700, 15458928274, 15481843462, 15504043641,
  15525530102, 15546304145, 15566367034, 15585719992, 15604364205, 15622300770, 15639530795, 15656055349, 15671875462, 15686992125,
  15701406287, 15715118860, 15728130713, 15740442624, 15752055382, 15762969736, 15773186393, 15782706019, 15791529237, 15799657305,
  15807091996, 15813833674, 15819882776, 15825239577, 15829904310, 15833877280, 15837158628, 15839748449, 15841647523, 15842855846,
  15843373366, 15843199984, 15842335550, 15840779867, 15838532688, 15835593845, 15831962988, 15827639714, 15822623566, 15816914172,
  15810510967, 15803413328, 15795620720, 15787132406, 15777948032, 15768066886, 15757488045, 15746210524, 15734233273, 15721555178,
  15708175218, 15694092144, 15679304635, 15663811302, 15647610680, 15630701404, 15613081858, 15594750346, 15575705093, 15555944503,
  15535466769, 15514269596, 15492351016, 15469708875, 15446340749, 15422244432, 15397417271, 15371856907, 15345560427, 15318525103,
  15290748006, 15262226071, 15232956132, 15202934862, 15172158764, 15140624222, 15108327466, 15075264566, 15041431440, 15006823790,
  14971437319, 14935267337, 14898308946, 14860557027, 14822006226, 14782650936, 14742485288, 14701503122, 14659697976, 14617063059,
  14573591313, 14529275182, 14484106691, 14438077413, 14391178419, 14343400228, 14294732752, 14245165223, 14194686143, 14143283094,
  14090942670, 14037650320, 13983390147, 13928144665, 13871894433, 13814617607, 13756289276, 13696879744, 13636994563, 13576641656,
  13515807644, 13454473543, 13392647294, 13330326016, 13267600405, 13204296160, 13140493568, 13076189616, 13011381252, 12946065381,
  12880238864, 12813898520, 12747041122, 12679657495, 12611750227, 12543315950, 12474351246, 12404852648, 12334816637, 12264233450,
  12193105660, 12121429586, 12049201502, 11976417600, 11903067557, 11829153934, 11754672766, 11679619997, 11603991519, 11527783157,
  11450990667, 11373609734, 11295629043, 11217051067, 11137871268, 11058085027, 10977687645, 10896674339, 10815128016, 10733117054,
  10650460115, 10567166811, 10483216863, 10398604771, 10313340322, 10227402428, 10140785295, 10053578040, 9965679471, 9877083407,
  9787783572, 9697773529, 9607046721, 9515596472, 9423433079, 9330532379, 9236887251, 9142490379, 9047352318, 8951447388,
  8854767798, 8757324257, 8659089827, 8560113701, 8460349020, 8359767528, 8258360220, 8156117818, 8053030826, 7949110354,
  7844325491, 7738665956, 7632121207, 7524680365, 7416354740, 7307110319, 7196935246, 7085817332, 6973778318, 6860789055,
  6746784160, 6631804182, 6515822647, 6398802441, 6280769423, 6161663433, 6041519895, 5920264414, 5797918191, 5674452434,
  5549846320, 5424083940, 5297141020, 5168992082, 5039618230, 4908995829, 4777100379, 4643908156, 4509386849, 4373532422,
  4236289544, 4097626386, 3957509390, 3815902822, 3672768487, 3528066605, 3381753622, 3233784111, 3084108735, 2932686046,
  2779444182, 2624321343, 2467250501, 2308158135, 2146963555, 1983578335, 1817903914, 1649834732, 1479239694, 1305977836,
  1129887054, 950777763, 768427443, 582564432, 392856953, 198884539, 0]

private def eVec130 : List Nat :=
[0, 12112517, 24161992, 36147991, 48070088, 59927862, 71720896, 83448780, 95111109, 106707484,
  118237511, 129700800, 141096969, 152425638, 163686437, 174878997, 186002956, 197057957, 208043648, 218959683,
  229805721, 240581425, 251286463, 261920511, 272483247, 282974355, 293393524, 303740448, 314014826, 324216362,
  334344768, 344399766, 354381087, 364288468, 374121656, 383880407, 393564485, 403173659, 412707711, 422166427,
  431549601, 440857037, 450088545, 459243941, 468323051, 477325706, 486251745, 495101015, 503873369, 512568665,
  521186772, 529727560, 538190911, 546576710, 554884850, 563115228, 571267750, 579342327, 587338876, 595257318,
  603097583, 610859604, 618543322, 626148682, 633675635, 641124137, 648494150, 655785640, 662998579, 670132945,
  677188719, 684165889, 691064446, 697884387, 704625713, 711288430, 717872548, 724378084, 730805055, 737153485,
  743423404, 749614842, 755727837, 761762429, 767718662, 773596585, 779396250, 785117713, 790761035, 796326279,
  801813511, 807222804, 812554232, 817807871, 822983805, 828082117, 833102894, 838046230, 842912217, 847700953,
  852412539, 857047078, 861604678, 866085446, 870489497, 874816944, 879067906, 883242504, 887340860, 891363101,
  895309356, 899179754, 902974431, 906693521, 910337163, 913905498, 917398669, 920816821, 924160102, 927428660,
  930622649, 933742221, 936787532, 939758742, 942656008, 945479494, 948229362, 950905779, 953508911, 956038929,
  958496001, 960880302, 963192005, 965431287, 967598324, 969693295, 971716381, 973667764, 975547628, 977356157,
  979093538, 980759957, 982355605, 983880670, 985335346, 986719824, 988034298, 989278963, 990454016, 991559654,
  992596075, 993563479, 994462067, 995292039, 996053598, 996746948, 997372293, 997929838, 998419789, 998842667,
  999198986, 999489260, 999713996, 999873699, 999968868, 1000000000, 999967588, 999872120, 999714081, 999493954,
  999212214, 998869337, 998465793, 998002047, 997478565, 996895804, 996254221, 995554268, 994796394, 993981046,
  993108664, 992179688, 991194553, 990153692, 989057532, 987906499, 986701015, 985441499, 984128367, 982762031,
  981342900, 979871381, 978347876, 976772786, 975146507, 973469432, 971741954, 969964458, 968137331, 966260954,
  964335705, 962361962, 960340096, 958270477, 956153474, 953989451, 951778769, 949521788, 947218863, 944870348,
  942476593, 940037947, 937554755, 935027359, 932456100, 929841315, 927183339, 924482504, 921739140, 918953573,
  916126129, 913257130, 910346895, 907395741, 904403984, 901371935, 898299905, 895188201, 892037128, 888846990,
  885618086, 882350714, 879045172, 875701752, 872320745, 868902441, 865447127, 861955088, 858426605, 854861960,
  851261430, 847625291, 843953818, 840247282, 836505953, 832730098, 828919984, 825075873, 821198028, 817286707,
  813342168, 809364667, 805354457, 801311790, 797236916, 793130081, 788991533, 784821515, 780620269, 776388036,
  772125053, 767831557, 763507784, 759153965, 754770332, 750357115, 745914541, 741442835, 736942222, 732412924,
  727855162, 723269155, 718655120, 714013273, 709343827, 704646995, 699922987, 695172014, 690394281, 685589995,
  680759360, 675902579, 671019853, 666111382, 661177363, 656217993, 651233467, 646223979, 641214491, 636205003,
  631195515, 626186027, 621176539, 616167051, 611157563, 606148075, 601138587, 596129099, 591119611, 586110123,
  581100635, 576091147, 571081659, 566072171, 561062683, 556053195, 551043707, 546034219, 541024731, 536015243,
  531005755, 525996267, 520986779, 515977291, 510967803, 505958315, 500948827, 495939339, 490929851, 485920363,
  480910875, 475901387, 470891899, 465882411, 460872923, 455863435, 450853947, 445844459, 440834971, 435825483,
  430815995, 425806507, 420797019, 415787531, 410778043, 405768555, 400759067, 395749579, 390740091, 385730603,
  380721115, 375711627, 370702139, 365692651, 360683163, 355673675, 350664187, 345654699, 340645211, 335635723,
  330626235, 325616747, 320607259, 315597771, 310588283, 305578795, 300569307, 295559819, 290550331, 285540843,
  280531355, 275521867, 270512379, 265502891, 260493403, 255483915, 250474427, 245464939, 240455451, 235445963,
  230436475, 225426987, 220417499, 215408011, 210398523, 205389035, 200379547, 195370059, 190360571, 185351083,
  180341595, 175332107, 170322619, 165313131, 160303643, 155294155, 150284667, 145275179, 140265691, 135256203,
  130246714, 125237225, 120227736, 115218247, 110208758, 105199269, 100189780, 95180291, 90170802, 85161313,
  80151824, 75142335, 70132846, 65123357, 60113868, 55104379, 50094890, 45085401, 40075912, 35066423,
  30056934, 25047445, 20037956, 15028467, 10018978, 5009489, 0]

private def u130 : List Nat :=
[0, 150683168, 300647987, 449894453, 598422557, 746232285, 893323620, 1039696539, 1185351014, 1330287013,
  1474504496, 1618003419, 1760783730, 1902845372, 2044188280, 2184812382, 2324717598, 2463903840, 2602371010, 2740119002,
  2877147701, 3013456980, 3149046702, 3283916717, 3418066865, 3551496971, 3684206846, 3816196286, 3947465071, 4078012963,
  4207839741, 4336945203, 4465329165, 4592991459, 4719931931, 4846150445, 4971646886, 5096421148, 5220473140, 5343802786,
  5466410023, 5588294804, 5709457093, 5829896867, 5949614117, 6068608845, 6186881065, 6304430801, 6421258090, 6537362978,
  6652745522, 6767405789, 6881343854, 6994559802, 7107053727, 7218825731, 7329875924, 7440204424, 7549811355, 7658696849,
  7766861044, 7874304085, 7981026122, 8087027312, 8192307815, 8296867797, 8400707428, 8503826882, 8606226337, 8707905975,
  8808865986, 8909106571, 9008627934, 9107430280, 9205513814, 9302878741, 9399525269, 9495453603, 9590663949, 9685156516,
  9778931511, 9871989141, 9964329610, 10055953118, 10146859863, 10237050039, 10326523838, 10415281447, 10503323050, 10590648824,
  10677258943, 10763153575, 10848332881, 10932797019, 11016546138, 11099580384, 11181899896, 11263504805, 11344395234, 11424571296,
  11504033096, 11582780728, 11660814278, 11738133820, 11814739417, 11890631120, 11965808969, 12040272992, 12114023203, 12187059603,
  12259382180, 12330990908, 12401885745, 12472066632, 12541533496, 12610286245, 12678324770, 12745648944, 12812258621, 12878153635,
  12943333801, 13007798911, 13071548736, 13134583024, 13196901500, 13258503864, 13319389790, 13379558927, 13439010894, 13497745283,
  13555761657, 13613059547, 13669638454, 13725497843, 13780637145, 13835055754, 13888753025, 13941728274, 13993980773, 14045509752,
  14096314393, 14146393831, 14195747150, 14244373378, 14292271487, 14339440387, 14385878925, 14431585878, 14476559950, 14520799767,
  14564303870, 14607070707, 14649098628, 14690385871, 14730930555, 14770730662, 14809784024, 14848088296, 14885640923, 14922444028,
  14958499780, 14993810226, 15028377252, 15062202791, 15095288739, 15127637675, 15159250818, 15190129994, 15220276992, 15249693564,
  15278381425, 15306342252, 15333577685, 15360089327, 15385878698, 15410947326, 15435296701, 15458928275, 15481843463, 15504043642,
  15525530103, 15546304146, 15566367035, 15585719993, 15604364206, 15622300771, 15639530796, 15656055350, 15671875463, 15686992126,
  15701406288, 15715118861, 15728130714, 15740442625, 15752055383, 15762969737, 15773186394, 15782706020, 15791529238, 15799657306,
  15807091997, 15813833675, 15819882777, 15825239578, 15829904311, 15833877281, 15837158629, 15839748450, 15841647524, 15842855847,
  15843373367, 15843199985, 15842335551, 15840779868, 15838532689, 15835593846, 15831962989, 15827639715, 15822623567, 15816914173,
  15810510968, 15803413329, 15795620721, 15787132407, 15777948033, 15768066887, 15757488046, 15746210525, 15734233274, 15721555179,
  15708175219, 15694092145, 15679304636, 15663811303, 15647610681, 15630701405, 15613081859, 15594750347, 15575705094, 15555944504,
  15535466770, 15514269597, 15492351017, 15469708876, 15446340750, 15422244433, 15397417272, 15371856908, 15345560428, 15318525104,
  15290748007, 15262226072, 15232956133, 15202934863, 15172158765, 15140624223, 15108327467, 15075264567, 15041431441, 15006823791,
  14971437320, 14935267338, 14898308947, 14860557028, 14822006227, 14782650937, 14742485289, 14701503123, 14659697977, 14617063060,
  14573591314, 14529275183, 14484106692, 14438077414, 14391178420, 14343400229, 14294732753, 14245165224, 14194686144, 14143283095,
  14090942671, 14037650321, 13983390148, 13928144666, 13871894434, 13814617608, 13756289277, 13696879745, 13636994564, 13576641657,
  13515807645, 13454473544, 13392647295, 13330326017, 13267600406, 13204296161, 13140493569, 13076189617, 13011381253, 12946065382,
  12880238865, 12813898521, 12747041123, 12679657496, 12611750228, 12543315951, 12474351247, 12404852649, 12334816638, 12264233451,
  12193105661, 12121429587, 12049201503, 11976417601, 11903067558, 11829153935, 11754672767, 11679619998, 11603991520, 11527783158,
  11450990668, 11373609735, 11295629044, 11217051068, 11137871269, 11058085028, 10977687646, 10896674340, 10815128017, 10733117055,
  10650460116, 10567166812, 10483216864, 10398604772, 10313340323, 10227402429, 10140785296, 10053578041, 9965679472, 9877083408,
  9787783573, 9697773530, 9607046722, 9515596473, 9423433080, 9330532380, 9236887252, 9142490380, 9047352319, 8951447389,
  8854767799, 8757324258, 8659089828, 8560113702, 8460349021, 8359767529, 8258360221, 8156117819, 8053030827, 7949110355,
  7844325492, 7738665957, 7632121208, 7524680366, 7416354741, 7307110320, 7196935247, 7085817333, 6973778319, 6860789056,
  6746784161, 6631804183, 6515822648, 6398802442, 6280769424, 6161663434, 6041519896, 5920264415, 5797918192, 5674452435,
  5549846321, 5424083941, 5297141021, 5168992083, 5039618231, 4908995830, 4777100380, 4643908157, 4509386850, 4373532423,
  4236289545, 4097626387, 3957509391, 3815902823, 3672768488, 3528066606, 3381753623, 3233784112, 3084108736, 2932686047,
  2779444183, 2624321344, 2467250502, 2308158136, 2146963556, 1983578336, 1817903915, 1649834733, 1479239695, 1305977837,
  1129887055, 950777764, 768427444, 582564433, 392856954, 198884540, 0]

private def c172_m0 : List Nat :=
[0, 124900117, 249213145, 372939128, 496078103, 618630103, 740595153, 861973273, 982764476, 1102968770,
  1222586154, 1341616623, 1460060165, 1577916760, 1695186380, 1811868990, 1927964546, 2043472996, 2158394279, 2272728326,
  2386475057, 2499634384, 2612206210, 2724190427, 2835586917, 2946395551, 3056616190, 3166248686, 3275292876, 3383748587,
  3491615635, 3598893821, 3705582934, 3811682751, 3917193034, 4022113532, 4126443979, 4230184094, 4333333581, 4435892128,
  4537859407, 4639235073, 4740018763, 4840210097, 4939808675, 5038814079, 5137225870, 5235043589, 5332266757, 5428894871,
  5524927405, 5620363809, 5715203508, 5809445900, 5903090357, 5996136222, 6088582807, 6180429394, 6271675232, 6362319535,
  6452361481, 6541800210, 6630634819, 6718864364, 6806487854, 6893504249, 6979912455, 7065711323, 7150899640, 7235476127,
  7319439430, 7402788112, 7485520643, 7567635388, 7649130581, 7730007590, 7810267764, 7889912435, 7968942917, 8047360864,
  8125168078, 8202365803, 8278955264, 8354937645, 8430314136, 8505085909, 8579254119, 8652819904, 8725784357, 8798148580,
  8869913657, 8941080653, 9011650618, 9081624555, 9151003424, 9219788219, 9287979972, 9355579588, 9422587926, 9489005937,
  9554834527, 9620074610, 9684727222, 9748793185, 9812273274, 9875168275, 9937479011, 9999206230, 10060350662, 10120913019,
  10180893992, 10240294256, 10299114495, 10357355376, 10415017515, 10472101511, 10528607973, 10584537492, 10639890700, 10694668149,
  10748870277, 10802497566, 10855550478, 10908029999, 10959936097, 11011269206, 11062029740, 11112218094, 11161834642, 11210879737,
  11259353712, 11307256879, 11354589495, 11401351830, 11447544134, 11493166635, 11538219540, 11582703033, 11626617241, 11669962306,
  11712738346, 11754945458, 11796583715, 11837653131, 11878153735, 11918085531, 11957448500, 11996242600, 12034467764, 12072123901,
  12109210896, 12145728568, 12181676752, 12217055257, 12251863867, 12286102340, 12319770406, 12352868280, 12385396572, 12417354836,
  12448742683, 12479559609, 12509805081, 12539478625, 12568579647, 12597107525, 12625062156, 12652442851, 12679248889, 12705479515,
  12731133942, 12756211350, 12780710884, 12804631755, 12827973036, 12850733766, 12872912946, 12894509644, 12915522784, 12935951251,
  12955794000, 12975049833, 12993717847, 13011796871, 13029285577, 13046182591, 13062486493, 13078195818, 13093309172, 13107824990,
  13121741657, 13135057504, 13147770811, 13159879932, 13171383032, 13182278220, 13192563543, 13202237187, 13211297178, 13219741174,
  13227567081, 13234772665, 13241355487, 13247313274, 13252643416, 13257343523, 13261410788, 13264842542, 13267635964, 13269788129,
  13271296035, 13272156558, 13272366442, 13271922341, 13270820790, 13269058202, 13266630873, 13263534932, 13259766506, 13255321423,
  13250195351, 13244383786, 13237882043, 13230685241, 13222788296, 13214185900, 13204872512, 13194842333, 13184089359, 13172607201,
  13160389146, 13147428131, 13133716704, 13119246987, 13104010631, 13087998762, 13071201940, 13053610016, 13035212077, 13015996326,
  12995949926, 12975058814, 12953307416, 12930678298, 12907151643, 12882703610, 12857871212, 12832652745, 12807046477, 12781050668,
  12754725157, 12728097190, 12701072346, 12673648821, 12645820528, 12617589891, 12588955051, 12559914127, 12530465220, 12500602022,
  12470326984, 12439638145, 12408533524, 12377011118, 12345064383, 12312686689, 12279885078, 12246666677, 12213010875, 12178910813,
  12144383038, 12109420659, 12074026215, 12038221395, 12001970424, 11965266158, 11928111089, 11890512644, 11852458618, 11813946581,
  11774974065, 11735538592, 11695637642, 11655273770, 11614444426, 11573141857, 11531363407, 11489111664, 11446383939, 11403188153,
  11359510923, 11315333263, 11270663111, 11225497584, 11179927374, 11133778179, 11087130281, 11039980665, 10992326276, 10944164015,
  10895490741, 10846303269, 10796598370, 10746366865, 10695611339, 10644328420, 10592514687, 10540166669, 10487280844, 10433847445,
  10379869042, 10325341949, 10270262437, 10214626693, 10158424392, 10101658088, 10044323814, 9986417509, 9927935061, 9868872291,
  9809224950, 9748988718, 9688152276, 9626718092, 9564681623, 9502038245, 9438783253, 9374911860, 9310506967, 9245636947,
  9180120455, 9113967099, 9047156593, 8979683431, 8911557394, 8842757388, 8773277613, 8703207179, 8632444887, 8560984549,
  8488819882, 8415944441, 8342351663, 8268034863, 8193004330, 8117235894, 8040722424, 7963456596, 7885448956, 7806673815,
  7727123373, 7646808329, 7565701734, 7483852772, 7401214573, 7317758870, 7233476646, 7148358612, 7062395260, 6975597687,
  6887934969, 6799396811, 6709972658, 6619651616, 6528444980, 6436318722, 6343260969, 6249259515, 6154336085, 6058461510,
  5961570389, 5863703250, 5764833600, 5664924302, 5564001193, 5462004089, 5358968389, 5254819671, 5149579109, 5043217882,
  4935715136, 4827054930, 4717212956, 4606163701, 4493888229, 4380362865, 4265563067, 4149465063, 4032036493, 3913273268,
  3793120001, 3671544801, 3548514043, 3423991923, 3297940167, 3170318911, 3041084507, 2910191427, 2777590220, 2643239313,
  2507066702, 2369010431, 2229003292, 2086971559, 1942834306, 1796502832, 1647878250, 1496854609, 1343300338, 1187073874,
  1028012347, 865925149, 700588327, 531728071, 359009021, 182003549, 0]

private def c172_out : List Nat :=
[0, 124899929, 249212771, 372938569, 496077361, 618629178, 740594047, 861971988, 982763013, 1102967130,
  1222584338, 1341614632, 1460058001, 1577914424, 1695183874, 1811866315, 1927961703, 2043469986, 2158391104, 2272724987,
  2386471556, 2499630723, 2612202389, 2724186448, 2835582781, 2946391259, 3056611744, 3166244087, 3275288126, 3383743688,
  3491610587, 3598888625, 3705577592, 3811677264, 3917187404, 4022107760, 4126438066, 4230178042, 4333327391, 4435885802,
  4537852946, 4639228479, 4740012037, 4840203240, 4939801689, 5038806965, 5137218629, 5235036223, 5332259267, 5428887259,
  5524919672, 5620355956, 5715195537, 5809437813, 5903082155, 5996127906, 6088574378, 6180420854, 6271666582, 6362310777,
  6452352616, 6541791239, 6630625744, 6718855186, 6806478574, 6893494868, 6979902975, 7065701745, 7150889966, 7235466358,
  7319429567, 7402778157, 7485510598, 7567625254, 7649120360, 7729997283, 7810257372, 7889901960, 7968932360, 8047350226,
  8125157360, 8202355007, 8278944391, 8354926696, 8430303112, 8505074812, 8579242951, 8652808665, 8725773049, 8798137204,
  8869902214, 8941069145, 9011639045, 9081612919, 9150991726, 9219776461, 9287968155, 9355567713, 9422575994, 9488993949,
  9554822484, 9620062514, 9684715074, 9748780986, 9812261025, 9875155977, 9937466665, 9999193838, 10060338225, 10120900537,
  10180881467, 10240281689, 10299101888, 10357342729, 10415004830, 10472088788, 10528595213, 10584524696, 10639877870, 10694655286,
  10748857382, 10802484640, 10855537521, 10908017013, 10959923082, 11011256164, 11062016672, 11112205001, 11161821524, 11210866595,
  11259340547, 11307243692, 11354576288, 11401338604, 11447530890, 11493153374, 11538206262, 11582689740, 11626603934, 11669948985,
  11712725012, 11754932112, 11796570359, 11837639766, 11878140361, 11918072149, 11957435111, 11996229205, 12034454364, 12072110497,
  12109197489, 12145715159, 12181663341, 12217041846, 12251850456, 12286088929, 12319756997, 12352854873, 12385383169, 12417341437,
  12448729289, 12479546221, 12509791699, 12539465250, 12568566281, 12597094168, 12625048809, 12652429515, 12679235564, 12705466202,
  12731120642, 12756198064, 12780697613, 12804618499, 12827959796, 12850720543, 12872899740, 12894496456, 12915509615, 12935938102,
  12955780871, 12975036726, 12993704763, 13011783810, 13029272539, 13046169577, 13062473504, 13078182855, 13093296235, 13107812080,
  13121728774, 13135044650, 13147757986, 13159867137, 13171370268, 13182265487, 13192550842, 13202224519, 13211284543, 13219728573,
  13227554515, 13234760134, 13241342992, 13247300816, 13252630995, 13257331140, 13261398443, 13264830236, 13267623698, 13269775903,
  13271283850, 13272144414, 13272354340, 13271910282, 13270808775, 13269046231, 13266618947, 13263523051, 13259754671, 13255309635,
  13250183610, 13244372093, 13237870398, 13230673645, 13222776750, 13214174404, 13204861066, 13194830939, 13184078017, 13172595911,
  13160377909, 13147416947, 13133705574, 13119235911, 13103999610, 13087987796, 13071191030, 13053599163, 13035201281, 13015985587,
  12995939245, 12975048192, 12953296853, 12930667795, 12907141200, 12882693228, 12857860891, 12832642485, 12807036278, 12781040530,
  12754715080, 12728087173, 12701062389, 12673638925, 12645810692, 12617580116, 12588945337, 12559904474, 12530455628, 12500592490,
  12470317512, 12439628734, 12408524173, 12377001828, 12345055154, 12312677520, 12279875970, 12246657630, 12213001888, 12178901886,
  12144374172, 12109411853, 12074017469, 12038212710, 12001961800, 11965257595, 11928102587, 11890504203, 11852450238, 11813938262,
  11774965806, 11735530394, 11695629505, 11655265693, 11614436410, 11573133902, 11531355513, 11489103831, 11446376167, 11403180442,
  11359503273, 11315325674, 11270655583, 11225490117, 11179919968, 11133770833, 11087122996, 11039973441, 10992319112, 10944156912,
  10895483699, 10846296288, 10796591450, 10746360006, 10695604540, 10644321681, 10592508009, 10540160052, 10487274287, 10433840949,
  10379862606, 10325335573, 10270256121, 10214620438, 10158418197, 10101651954, 10044317741, 9986411497, 9927929110, 9868866400,
  9809219120, 9748982949, 9688146567, 9626712443, 9564676034, 9502032717, 9438777786, 9374906454, 9310501622, 9245631663,
  9180115232, 9113961937, 9047151492, 8979678391, 8911552415, 8842752470, 8773272756, 8703202383, 8632440152, 8560979875,
  8488815269, 8415939889, 8342347172, 8268030432, 8192999960, 8117231584, 8040718175, 7963452408, 7885444829, 7806669749,
  7727119368, 7646804384, 7565697850, 7483848949, 7401210810, 7317755168, 7233473005, 7148355032, 7062391741, 6975594229,
  6887931571, 6799393473, 6709969381, 6619648399, 6528441824, 6436315626, 6343257933, 6249256540, 6154333171, 6058458657,
  5961567597, 5863700519, 5764830930, 5664921693, 5563998645, 5462001601, 5358965961, 5254817303, 5149576801, 5043215635,
  4935712950, 4827052805, 4717210892, 4606161698, 4493886287, 4380360984, 4265561246, 4149463303, 4032034794, 3913271630,
  3793118423, 3671543283, 3548512586, 3423990526, 3297938831, 3170317636, 3041083293, 2910190274, 2777589127, 2643238280,
  2507065730, 2369009519, 2229002441, 2086970768, 1942833576, 1796502162, 1647877641, 1496854061, 1343299851, 1187073448,
  1028011982, 865924845, 700588083, 531727888, 359008899, 182003488, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 416 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 286 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 78527202 79135940 1000000 tailC_130_1024 286 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 169550024165 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    169550024165 * 608738 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 416, (runPrimalTours 416 130 1024 60 (gsInitList180 416)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 416) (b := 130) (epsP := 1024) (s_sub_b := 286) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 78527202) (bp := 79135940) (p := 608738) (q := 1000000)
    (D := 1000000000) (A := 169550024165) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 416 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 244) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 416 172 44000 5 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 244) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 416 172 44000 19 u130 = c172_out := by
  have ha0 : runPrimalTours 416 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 416 172 44000 19 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 416 172 44000 t u130) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 416 172 44000 14 5 u130).trans
        ((congrArg (runPrimalTours 416 172 44000 5) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 416 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 416 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 124899927 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 416 W14_D_FIN W14_EPS_172 (runCone 416 w14OuterCone c172_out) = 124899927 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 124899927 D24 (413598 * 413598) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 416 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 416 416 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 416 416 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 416, (gsSchedUQ24_180 416 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 416 w14OuterStages = (runPrimalTours 416 172 W14_EPS_172 19 (runPrimalTours 416 130 W14_EPS_PRE 60 (gsInitList180 416))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 416 w14OuterStages = (runPrimalTours 416 172 44000 19 (runPrimalTours 416 130 1024 60 (gsInitList180 416))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 416 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 416) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 416) (le_refl 416)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 416) (le_refl 416)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 124899927 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 416 W14_D_FIN W14_EPS_172
            (runCone 416 w14OuterCone (gsSchedUQ24_180 416 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 416 W14_D_FIN W14_EPS_172 (runCone 416 w14OuterCone c172_out) := hmono_n
      _ = 124899927 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((124899927 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((413598 * 413598 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
