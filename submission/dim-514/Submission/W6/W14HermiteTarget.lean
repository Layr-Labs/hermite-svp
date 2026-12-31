import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 514` Hermite Multiplier (`gamma = 969750 / 10000 = 96.975000`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x6 -> 171x1 -> 172x25` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `153493164` (`gamma_exact = 96.974956 <= 96.975000`).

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
def W14_GAMMA_NUM : Nat := 969750
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 6 W14_EPS_172
  , .primal 171 1 W14_EPS_172
  , .primal 172 25 W14_EPS_172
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
[0, 1295780544, 2586509312, 3872186304, 5152811520, 6428384960, 7698906624, 8964376512, 10224794624, 11480160960,
  12730475520, 13975738304, 15215949312, 16451108544, 17681216000, 18906271680, 20126275584, 21341227712, 22551128064, 23755976640,
  24955773440, 26150518464, 27340211712, 28524853184, 29704442880, 30878980800, 32048466944, 33212901312, 34372283904, 35526614720,
  36675893760, 37820121024, 38959296512, 40093420224, 41222492160, 42346512320, 43465480704, 44579397312, 45688262144, 46792075200,
  47890836480, 48984545984, 50073203712, 51156809664, 52235363840, 53308866240, 54377316864, 55440715712, 56499062784, 57552358080,
  58600601600, 59643793344, 60681933312, 61715021504, 62743057920, 63766042560, 64783975424, 65796856512, 66804685824, 67807463360,
  68805189120, 69797863104, 70785485312, 71768055744, 72745574400, 73718041280, 74685456384, 75647819712, 76605131264, 77557391040,
  78504599040, 79446755264, 80383859712, 81315912384, 82242913280, 83164862400, 84081759744, 84993605312, 85900399104, 86802141120,
  87698831360, 88590469824, 89477056512, 90358591424, 91235074560, 92106505920, 92972885504, 93834213312, 94690489344, 95541713600,
  96387886080, 97229006784, 98065075712, 98896092864, 99722058240, 100542971840, 101358833664, 102169643712, 102975401984, 103776108480,
  104571763200, 105362366144, 106147917312, 106928416704, 107703864320, 108474260160, 109239604224, 109999896512, 110755137024, 111505325760,
  112250462720, 112990547904, 113725581312, 114455562944, 115180492800, 115900370880, 116615197184, 117324971712, 118029694464, 118729365440,
  119423984640, 120113552064, 120798067712, 121477531584, 122151943680, 122821304000, 123485612544, 124144869312, 124799074304, 125448227520,
  126092328960, 126731378624, 127365376512, 127994322624, 128618216960, 129237059520, 129850850304, 130459589312, 131063276544, 131661912000,
  132255495680, 132844027584, 133427507712, 134005936064, 134579312640, 135147637440, 135710910464, 136269131712, 136822301184, 137370418880,
  137913484800, 138451498944, 138984461312, 139512371904, 140035230720, 140553037760, 141065793024, 141573496512, 142076148224, 142573748160,
  143066296320, 143553792704, 144036237312, 144513630144, 144985971200, 145453260480, 145915497984, 146372683712, 146824817664, 147271899840,
  147713930240, 148150908864, 148582835712, 149009710784, 149431534080, 149848305600, 150260025344, 150666693312, 151068309504, 151464873920,
  151856386560, 152242847424, 152624256512, 153000613824, 153371919360, 153738173120, 154099375104, 154455525312, 154806623744, 155152670400,
  155493665280, 155829608384, 156160499712, 156486339264, 156807127040, 157122863040, 157433547264, 157739179712, 158039760384, 158335289280,
  158625766400, 158911191744, 159191565312, 159466887104, 159737157120, 160002375360, 160262541824, 160517656512, 160767719424, 161012730560,
  161252689920, 161487597504, 161717453312, 161942257344, 162162009600, 162376710080, 162586358784, 162790955712, 162990500864, 163184994240,
  163374435840, 163558825664, 163738163712, 163912449984, 164081684480, 164245867200, 164404998144, 164559077312, 164708104704, 164852080320,
  164991004160, 165124876224, 165253696512, 165377465024, 165496181760, 165609846720, 165718459904, 165822021312, 165920530944, 166013988800,
  166102394880, 166185749184, 166264051712, 166337302464, 166405501440, 166468648640, 166526744064, 166579787712, 166627779584, 166670719680,
  166708608000, 166741444544, 166769229312, 166791962304, 166809643520, 166822272960, 166829850624, 166832376512, 166829850624, 166822272960,
  166809643520, 166791962304, 166769229312, 166741444544, 166708608000, 166670719680, 166627779584, 166579787712, 166526744064, 166468648640,
  166405501440, 166337302464, 166264051712, 166185749184, 166102394880, 166013988800, 165920530944, 165822021312, 165718459904, 165609846720,
  165496181760, 165377465024, 165253696512, 165124876224, 164991004160, 164852080320, 164708104704, 164559077312, 164404998144, 164245867200,
  164081684480, 163912449984, 163738163712, 163558825664, 163374435840, 163184994240, 162990500864, 162790955712, 162586358784, 162376710080,
  162162009600, 161942257344, 161717453312, 161487597504, 161252689920, 161012730560, 160767719424, 160517656512, 160262541824, 160002375360,
  159737157120, 159466887104, 159191565312, 158911191744, 158625766400, 158335289280, 158039760384, 157739179712, 157433547264, 157122863040,
  156807127040, 156486339264, 156160499712, 155829608384, 155493665280, 155152670400, 154806623744, 154455525312, 154099375104, 153738173120,
  153371919360, 153000613824, 152624256512, 152242847424, 151856386560, 151464873920, 151068309504, 150666693312, 150260025344, 149848305600,
  149431534080, 149009710784, 148582835712, 148150908864, 147713930240, 147271899840, 146824817664, 146372683712, 145915497984, 145453260480,
  144985971200, 144513630144, 144036237312, 143553792704, 143066296320, 142573748160, 142076148224, 141573496512, 141065793024, 140553037760,
  140035230720, 139512371904, 138984461312, 138451498944, 137913484800, 137370418880, 136822301184, 136269131712, 135710910464, 135147637440,
  134579312640, 134005936064, 133427507712, 132844027584, 132255495680, 131661912000, 131063276544, 130459589312, 129850850304, 129237059520,
  128618216960, 127994322624, 127365376512, 126731378624, 126092328960, 125448227520, 124799074304, 124144869312, 123485612544, 122821304000,
  122151943680, 121477531584, 120798067712, 120113552064, 119423984640, 118729365440, 118029694464, 117324971712, 116615197184, 115900370880,
  115180492800, 114455562944, 113725581312, 112990547904, 112250462720, 111505325760, 110755137024, 109999896512, 109239604224, 108474260160,
  107703864320, 106928416704, 106147917312, 105362366144, 104571763200, 103776108480, 102975401984, 102169643712, 101358833664, 100542971840,
  99722058240, 98896092864, 98065075712, 97229006784, 96387886080, 95541713600, 94690489344, 93834213312, 92972885504, 92106505920,
  91235074560, 90358591424, 89477056512, 88590469824, 87698831360, 86802141120, 85900399104, 84993605312, 84081759744, 83164862400,
  82242913280, 81315912384, 80383859712, 79446755264, 78504599040, 77557391040, 76605131264, 75647819712, 74685456384, 73718041280,
  72745574400, 71768055744, 70785485312, 69797863104, 68805189120, 67807463360, 66804685824, 65796856512, 64783975424, 63766042560,
  62743057920, 61715021504, 60681933312, 59643793344, 58600601600, 57552358080, 56499062784, 55440715712, 54377316864, 53308866240,
  52235363840, 51156809664, 50073203712, 48984545984, 47890836480, 46792075200, 45688262144, 44579397312, 43465480704, 42346512320,
  41222492160, 40093420224, 38959296512, 37820121024, 36675893760, 35526614720, 34372283904, 33212901312, 32048466944, 30878980800,
  29704442880, 28524853184, 27340211712, 26150518464, 24955773440, 23755976640, 22551128064, 21341227712, 20126275584, 18906271680,
  17681216000, 16451108544, 15215949312, 13975738304, 12730475520, 11480160960, 10224794624, 8964376512, 7698906624, 6428384960,
  5152811520, 3872186304, 2586509312, 1295780544, 0]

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
[0, 185667910, 370616416, 554845501, 738355144, 921145326, 1103216025, 1284567221, 1465198891, 1645111013,
  1824303565, 2002776524, 2180529868, 2357563574, 2533877620, 2709471985, 2884346646, 3058501583, 3231936775, 3404652202,
  3576647845, 3747923685, 3918479704, 4088315886, 4257432214, 4425828673, 4593505250, 4760461931, 4926698704, 5092215559,
  5257012486, 5421089477, 5584446525, 5747083625, 5909000771, 6070197961, 6230675193, 6390432467, 6549469784, 6707787146,
  6865384558, 7022262025, 7178419554, 7333857154, 7488574835, 7642572608, 7795850487, 7948408487, 8100246624, 8251364915,
  8401763379, 8551442037, 8700400911, 8848640024, 8996159401, 9142959067, 9289039050, 9434399378, 9579040080, 9722961187,
  9866162730, 10008644742, 10150407257, 10291450309, 10431773933, 10571378165, 10710263043, 10848428603, 10985874884, 11122601925,
  11258609764, 11393898441, 11528467995, 11662318467, 11795449896, 11927862322, 12059555785, 12190530324, 12320785979, 12450322789,
  12579140792, 12707240026, 12834620529, 12961282336, 13087225483, 13212450003, 13336955930, 13460743295, 13583812128, 13706162458,
  13827794311, 13948707711, 14068902681, 14188379241, 14307137409, 14425177200, 14542498626, 14659101696, 14774986416, 14890152789,
  15004600814, 15118330485, 15231341794, 15343634728, 15455209269, 15566065394, 15676203075, 15785622279, 15894322968, 16002305097,
  16109568614, 16216113462, 16321939576, 16427046884, 16531435306, 16635104753, 16738055129, 16840286327, 16941798231, 17042590715,
  17142663642, 17242016863, 17340650217, 17438563529, 17535756610, 17632229256, 17727981247, 17823012344, 17917322328, 18010910996,
  18103778164, 18195923663, 18287347341, 18378049061, 18468028707, 18557286174, 18645821371, 18733634222, 18820724665, 18907092651,
  18992738145, 19077661125, 19161861581, 19245339515, 19328094940, 19410127882, 19491438377, 19572026471, 19651892221, 19731035693,
  19809456964, 19887156118, 19964133249, 20040388459, 20115921858, 20190733563, 20264823699, 20338192398, 20410839799, 20482766046,
  20553971289, 20624455684, 20694219393, 20763262581, 20831585418, 20899188078, 20966070739, 21032233583, 21097676799, 21162400590,
  21226405159, 21289690710, 21352257449, 21414105582, 21475235315, 21535646855, 21595340406, 21654316178, 21712574379, 21770115215,
  21826938889, 21883045603, 21938435554, 21993108936, 22047065941, 22100306756, 22152831564, 22204640543, 22255733867, 22306111704,
  22355774216, 22404721560, 22452953885, 22500471337, 22547274055, 22593362170, 22638735805, 22683395073, 22727340078, 22770570916,
  22813087672, 22854890420, 22895979222, 22936354130, 22976015185, 23014962414, 23053195831, 23090715436, 23127521218, 23163613152,
  23198991194, 23233655287, 23267605357, 23300841311, 23333363042, 23365170421, 23396263304, 23426641524, 23456304895, 23485253211,
  23513486242, 23541003736, 23567805418, 23593890988, 23619260120, 23643912462, 23667847635, 23691065230, 23713564809, 23735345905,
  23756408017, 23776750612, 23796373120, 23815274935, 23833455412, 23850913866, 23867649571, 23883661756, 23898949603, 23913512247,
  23927348771, 23940458205, 23952839519, 23964491625, 23975413369, 23985603528, 23995060806, 24003783829, 24011771138, 24019021181,
  24025532307, 24031302756, 24036330645, 24040613958, 24044150525, 24046938003, 24048973836, 24050260147, 24050799104, 24050592755,
  24049642987, 24047951732, 24045520886, 24042353028, 24038449377, 24033811758, 24028441961, 24022341739, 24015512805, 24007956838,
  23999675477, 23990670325, 23980942902, 23970494736, 23959327316, 23947442096, 23934840490, 23921523875, 23907493541, 23892750790,
  23877296884, 23861133048, 23844260467, 23826680238, 23808393469, 23789401229, 23769704548, 23749304416, 23728201784, 23706397563,
  23683892622, 23660687739, 23636783703, 23612181262, 23586881124, 23560883955, 23534190379, 23506801653, 23478719550, 23449944434,
  23420476741, 23390316748, 23359464687, 23327920863, 23295685417, 23262758444, 23229140724, 23194832253, 23159832979, 23124142802,
  23087761574, 23050689097, 23012925123, 22974469486, 22935321835, 22895481766, 22854948824, 22813722636, 22771802636, 22729188203,
  22685878801, 22641873693, 22597172525, 22551774585, 22505678950, 22458884635, 22411390590, 22363195701, 22314298947, 22264699079,
  22214394776, 22163384648, 22111667232, 22059241162, 22006104822, 21952256516, 21897694468, 21842417084, 21786422556, 21729708588,
  21672273214, 21614114279, 21555229359, 21495616247, 21435272292, 21374195134, 21312381860, 21249829741, 21186535850, 21122497120,
  21057710387, 20992172323, 20925879431, 20858828095, 20791014544, 20722434850, 20653084930, 20582960486, 20512057220, 20440370443,
  20367895257, 20294626544, 20220558949, 20145686865, 20070004423, 19993505463, 19916183523, 19838031812, 19759043272, 19679210347,
  19598525062, 19516978990, 19434563202, 19351268217, 19267083947, 19181999624, 19096003750, 19009083907, 18921226688, 18832417543,
  18742640576, 18651878300, 18560111274, 18467317654, 18373472529, 18278546202, 18183144227, 18087274526, 17990923720, 17894072825,
  17796729782, 17698891710, 17600649305, 17501828266, 17402508880, 17302688134, 17202362976, 17101530310, 17000186999, 16898329860,
  16795955668, 16693055247, 16589631185, 16485680113, 16381198615, 16276183223, 16170630418, 16064530437, 15957885853, 15850692985,
  15742948107, 15634647410, 15525780573, 15416350155, 15306352192, 15195782629, 15084637357, 14972912200, 14860602916, 14747705188,
  14634207703, 14520112933, 14405416340, 14290113305, 14174199128, 14057669028, 13940605911, 13823078155, 13704904422, 13586094324,
  13466627582, 13346498695, 13225717451, 13104262762, 12982128835, 12859404786, 12735989423, 12611876565, 12487059936, 12361533098,
  12235289496, 12108322453, 11980642266, 11852224772, 11723062850, 11593149184, 11462494329, 11331072604, 11198876220, 11065915885,
  10932164661, 10797671741, 10662390266, 10526291980, 10389367878, 10251608682, 10113004896, 9973567630, 9833265973, 9692089643,
  9550028100, 9407070463, 9263228044, 9118466829, 8972774961, 8826140252, 8678584444, 8530078387, 8380556698, 8230059925,
  8078561596, 7926024596, 7772474784, 7617852000, 7462191668, 7305419393, 7147556375, 6988573824, 6828450916, 6667171741,
  6504712026, 6341046294, 6176155647, 6010016451, 5842604207, 5673895190, 5503857089, 5332485868, 5159726196, 4985546244,
  4809912454, 4632789092, 4454137963, 4273919287, 4092089509, 3908603204, 3723411033, 3536471550, 3347712891, 3157073258,
  2964485622, 2769876461, 2573165086, 2374263072, 2173071857, 1969485881, 1763374049, 1554595396, 1342987820, 1128361735,
  910494620, 689114815, 463890542, 234401334, 0]

private def eVec130 : List Nat :=
[0, 9000997, 17971669, 26911758, 35821011, 44699175, 53545998, 62361234, 71144635, 79895957,
  88614958, 97301397, 105955038, 114575643, 123162980, 131716817, 140236924, 148723075, 157175044, 165592608,
  173975546, 182323641, 190636676, 198914436, 207156710, 215363287, 223533962, 231668527, 239766780, 247828520,
  255853548, 263841668, 271792685, 279706407, 287582645, 295421210, 303221918, 310984585, 318709030, 326395074,
  334042540, 341651254, 349221044, 356751740, 364243174, 371695181, 379107596, 386480259, 393813011, 401105694,
  408358154, 415570239, 422741798, 429872683, 436962748, 444011849, 451019845, 457986595, 464911962, 471795811,
  478638009, 485438425, 492196929, 498913396, 505587699, 512219717, 518809329, 525356416, 531860862, 538322552,
  544741375, 551117221, 557449979, 563739546, 569985816, 576188687, 582348060, 588463836, 594535919, 600564214,
  606548630, 612489077, 618385465, 624237710, 630045726, 635809431, 641528744, 647203588, 652833884, 658419559,
  663960538, 669456753, 674908132, 680314609, 685676118, 690992595, 696263979, 701490209, 706671227, 711806977,
  716897404, 721942455, 726942079, 731896226, 736804849, 741667902, 746485340, 751257121, 755983204, 760663550,
  765298122, 769886882, 774429799, 778926838, 783377969, 787783162, 792142390, 796455627, 800722849, 804944031,
  809119154, 813248197, 817331141, 821367971, 825358670, 829303225, 833201625, 837053857, 840859915, 844619793,
  848333488, 852001003, 855622339, 859197504, 862726505, 866209353, 869646063, 873036651, 876381136, 879679538,
  882931882, 886138193, 889298500, 892412833, 895481225, 898503712, 901480330, 904411119, 907296120, 910135377,
  912928936, 915676844, 918379151, 921035907, 923647168, 926212987, 928733423, 931208533, 933638380, 936023024,
  938362531, 940656967, 942906398, 945110894, 947270526, 949385367, 951455489, 953480969, 955461883, 957398309,
  959290328, 961138021, 962941469, 964700758, 966415972, 968087198, 969714523, 971298037, 972837830, 974333993,
  975786620, 977195803, 978561639, 979884222, 981163650, 982400022, 983593437, 984743994, 985851796, 986916944,
  987939541, 988919693, 989857503, 990753078, 991606525, 992417952, 993187466, 993915178, 994601197, 995245634,
  995848601, 996410211, 996930577, 997409811, 997848030, 998245349, 998601882, 998917747, 999193061, 999427941,
  999622506, 999776874, 999891166, 999965501, 1000000000, 999994783, 999949973, 999865691, 999742059, 999579202,
  999377241, 999136301, 998856506, 998537980, 998180849, 997785238, 997351272, 996879078, 996368782, 995820511,
  995234391, 994610550, 993949115, 993250215, 992513978, 991740531, 990930003, 990082524, 989198221, 988277225,
  987319665, 986325670, 985295370, 984228896, 983126376, 981987942, 980813723, 979603850, 978358454, 977077665,
  975761614, 974410432, 973024250, 971603199, 970147409, 968657013, 967132140, 965573057, 963980026, 962353308,
  960693163, 958999848, 957273618, 955514726, 953723423, 951899959, 950044581, 948157534, 946239063, 944289408,
  942308811, 940297508, 938255736, 936183729, 934081721, 931949941, 929788619, 927597981, 925378255, 923129662,
  920852426, 918546766, 916212902, 913851050, 911461425, 909044242, 906599712, 904128045, 901629450, 899104135,
  896552305, 893974163, 891369913, 888739755, 886083888, 883402511, 880695819, 877964007, 875207268, 872425795,
  869619777, 866789403, 863934860, 861056335, 858154012, 855228074, 852278703, 849306078, 846310379, 843291784,
  840250468, 837186606, 834100371, 830991936, 827861472, 824709148, 821535131, 818339590, 815122689, 811884593,
  808625465, 805345466, 802044758, 798723499, 795381847, 792019961, 788637994, 785236101, 781814437, 778373152,
  774912399, 771432325, 767933081, 764414814, 760877670, 757321794, 753747330, 750154422, 746543211, 742913837,
  739266442, 735601162, 731918137, 728217502, 724499393, 720763944, 717011288, 713241559, 709454887, 705651403,
  701831236, 697994514, 694141364, 690271914, 686386288, 682484611, 678567006, 674633596, 670684503, 666719846,
  662739747, 658744323, 654733692, 650707972, 646667278, 642611726, 638541430, 634456504, 630357059, 626243208,
  622115061, 617972729, 613816320, 609645943, 605461705, 601263713, 597052073, 592826889, 588588267, 584336308,
  580071116, 575792793, 571501439, 567197156, 562880041, 558550195, 554220349, 549890503, 545560657, 541230811,
  536900965, 532571119, 528241273, 523911427, 519581581, 515251735, 510921889, 506592043, 502262197, 497932351,
  493602505, 489272659, 484942813, 480612967, 476283121, 471953275, 467623429, 463293583, 458963737, 454633891,
  450304045, 445974199, 441644353, 437314507, 432984661, 428654815, 424324969, 419995123, 415665277, 411335431,
  407005585, 402675739, 398345893, 394016047, 389686201, 385356355, 381026509, 376696663, 372366817, 368036971,
  363707125, 359377279, 355047433, 350717587, 346387741, 342057895, 337728049, 333398203, 329068357, 324738511,
  320408665, 316078819, 311748973, 307419127, 303089281, 298759435, 294429589, 290099743, 285769897, 281440051,
  277110205, 272780359, 268450513, 264120667, 259790820, 255460973, 251131126, 246801279, 242471432, 238141585,
  233811738, 229481891, 225152044, 220822197, 216492350, 212162503, 207832656, 203502809, 199172962, 194843115,
  190513268, 186183421, 181853574, 177523727, 173193880, 168864033, 164534186, 160204339, 155874492, 151544645,
  147214798, 142884951, 138555104, 134225257, 129895410, 125565563, 121235716, 116905869, 112576022, 108246175,
  103916328, 99586481, 95256634, 90926787, 86596940, 82267093, 77937246, 73607399, 69277552, 64947705,
  60617858, 56288011, 51958164, 47628317, 43298470, 38968623, 34638776, 30308929, 25979082, 21649235,
  17319388, 12989541, 8659694, 4329847, 0]

private def u130 : List Nat :=
[0, 185667911, 370616417, 554845502, 738355145, 921145327, 1103216026, 1284567222, 1465198892, 1645111014,
  1824303566, 2002776525, 2180529869, 2357563575, 2533877621, 2709471986, 2884346647, 3058501584, 3231936776, 3404652203,
  3576647846, 3747923686, 3918479705, 4088315887, 4257432215, 4425828674, 4593505251, 4760461932, 4926698705, 5092215560,
  5257012487, 5421089478, 5584446526, 5747083626, 5909000772, 6070197962, 6230675194, 6390432468, 6549469785, 6707787147,
  6865384559, 7022262026, 7178419555, 7333857155, 7488574836, 7642572609, 7795850488, 7948408488, 8100246625, 8251364916,
  8401763380, 8551442038, 8700400912, 8848640025, 8996159402, 9142959068, 9289039051, 9434399379, 9579040081, 9722961188,
  9866162731, 10008644743, 10150407258, 10291450310, 10431773935, 10571378167, 10710263045, 10848428605, 10985874886, 11122601927,
  11258609766, 11393898443, 11528467997, 11662318469, 11795449898, 11927862324, 12059555787, 12190530326, 12320785981, 12450322791,
  12579140794, 12707240028, 12834620531, 12961282338, 13087225485, 13212450005, 13336955932, 13460743297, 13583812130, 13706162460,
  13827794313, 13948707713, 14068902683, 14188379243, 14307137411, 14425177202, 14542498628, 14659101698, 14774986418, 14890152791,
  15004600816, 15118330487, 15231341796, 15343634730, 15455209271, 15566065396, 15676203077, 15785622281, 15894322970, 16002305099,
  16109568616, 16216113464, 16321939578, 16427046886, 16531435308, 16635104755, 16738055131, 16840286329, 16941798233, 17042590717,
  17142663644, 17242016865, 17340650219, 17438563531, 17535756612, 17632229258, 17727981249, 17823012346, 17917322330, 18010910998,
  18103778166, 18195923665, 18287347343, 18378049063, 18468028709, 18557286176, 18645821373, 18733634224, 18820724667, 18907092653,
  18992738147, 19077661127, 19161861583, 19245339517, 19328094942, 19410127884, 19491438379, 19572026473, 19651892223, 19731035695,
  19809456966, 19887156120, 19964133251, 20040388461, 20115921860, 20190733565, 20264823701, 20338192400, 20410839801, 20482766048,
  20553971291, 20624455686, 20694219395, 20763262583, 20831585420, 20899188080, 20966070741, 21032233585, 21097676801, 21162400592,
  21226405161, 21289690712, 21352257451, 21414105584, 21475235317, 21535646857, 21595340408, 21654316180, 21712574381, 21770115217,
  21826938891, 21883045605, 21938435556, 21993108938, 22047065943, 22100306758, 22152831566, 22204640545, 22255733869, 22306111706,
  22355774218, 22404721562, 22452953887, 22500471339, 22547274057, 22593362172, 22638735807, 22683395075, 22727340080, 22770570918,
  22813087674, 22854890422, 22895979224, 22936354132, 22976015187, 23014962416, 23053195833, 23090715438, 23127521220, 23163613154,
  23198991196, 23233655289, 23267605359, 23300841313, 23333363044, 23365170423, 23396263306, 23426641526, 23456304897, 23485253213,
  23513486244, 23541003738, 23567805420, 23593890990, 23619260122, 23643912464, 23667847637, 23691065232, 23713564811, 23735345907,
  23756408019, 23776750614, 23796373122, 23815274937, 23833455414, 23850913868, 23867649573, 23883661758, 23898949605, 23913512249,
  23927348773, 23940458207, 23952839521, 23964491627, 23975413371, 23985603530, 23995060808, 24003783831, 24011771140, 24019021183,
  24025532309, 24031302758, 24036330647, 24040613960, 24044150527, 24046938005, 24048973838, 24050260149, 24050799106, 24050592757,
  24049642989, 24047951734, 24045520888, 24042353030, 24038449379, 24033811760, 24028441963, 24022341741, 24015512807, 24007956840,
  23999675479, 23990670327, 23980942904, 23970494738, 23959327318, 23947442098, 23934840492, 23921523877, 23907493543, 23892750792,
  23877296886, 23861133050, 23844260469, 23826680240, 23808393471, 23789401231, 23769704550, 23749304418, 23728201786, 23706397565,
  23683892624, 23660687741, 23636783705, 23612181264, 23586881126, 23560883957, 23534190381, 23506801655, 23478719552, 23449944436,
  23420476743, 23390316750, 23359464689, 23327920865, 23295685419, 23262758446, 23229140726, 23194832255, 23159832981, 23124142804,
  23087761576, 23050689099, 23012925125, 22974469488, 22935321837, 22895481768, 22854948826, 22813722638, 22771802638, 22729188205,
  22685878803, 22641873695, 22597172527, 22551774587, 22505678952, 22458884637, 22411390592, 22363195703, 22314298949, 22264699081,
  22214394778, 22163384650, 22111667234, 22059241164, 22006104824, 21952256518, 21897694470, 21842417086, 21786422558, 21729708590,
  21672273216, 21614114281, 21555229361, 21495616249, 21435272294, 21374195136, 21312381862, 21249829743, 21186535852, 21122497122,
  21057710389, 20992172325, 20925879433, 20858828097, 20791014546, 20722434852, 20653084932, 20582960488, 20512057222, 20440370445,
  20367895259, 20294626546, 20220558951, 20145686867, 20070004425, 19993505465, 19916183525, 19838031814, 19759043274, 19679210349,
  19598525064, 19516978992, 19434563204, 19351268219, 19267083949, 19181999626, 19096003752, 19009083909, 18921226690, 18832417545,
  18742640578, 18651878302, 18560111276, 18467317656, 18373472531, 18278546204, 18183144229, 18087274528, 17990923722, 17894072827,
  17796729784, 17698891712, 17600649307, 17501828268, 17402508882, 17302688136, 17202362978, 17101530312, 17000187001, 16898329861,
  16795955669, 16693055248, 16589631186, 16485680114, 16381198616, 16276183224, 16170630419, 16064530438, 15957885854, 15850692986,
  15742948108, 15634647411, 15525780574, 15416350156, 15306352193, 15195782630, 15084637358, 14972912201, 14860602917, 14747705189,
  14634207704, 14520112934, 14405416341, 14290113306, 14174199129, 14057669029, 13940605912, 13823078156, 13704904423, 13586094325,
  13466627583, 13346498696, 13225717452, 13104262763, 12982128836, 12859404787, 12735989424, 12611876566, 12487059937, 12361533099,
  12235289497, 12108322454, 11980642267, 11852224773, 11723062851, 11593149185, 11462494330, 11331072605, 11198876221, 11065915886,
  10932164662, 10797671742, 10662390267, 10526291981, 10389367879, 10251608683, 10113004897, 9973567631, 9833265974, 9692089644,
  9550028101, 9407070464, 9263228045, 9118466830, 8972774962, 8826140253, 8678584445, 8530078388, 8380556699, 8230059926,
  8078561597, 7926024597, 7772474785, 7617852001, 7462191669, 7305419394, 7147556376, 6988573825, 6828450917, 6667171742,
  6504712027, 6341046295, 6176155648, 6010016452, 5842604208, 5673895191, 5503857090, 5332485869, 5159726197, 4985546245,
  4809912455, 4632789093, 4454137964, 4273919288, 4092089510, 3908603205, 3723411034, 3536471551, 3347712892, 3157073259,
  2964485623, 2769876462, 2573165087, 2374263073, 2173071858, 1969485882, 1763374050, 1554595397, 1342987821, 1128361736,
  910494621, 689114816, 463890543, 234401335, 0]

private def c170_out : List Nat :=
[0, 156402564, 312200504, 467393659, 621981859, 775964926, 929342674, 1082114908, 1234281442, 1385842100,
  1536796718, 1687145144, 1836887235, 1986022857, 2134551885, 2282474202, 2429789699, 2576498276, 2722599841, 2868094310,
  3012981605, 3157261658, 3300934407, 3443999797, 3586457781, 3728308318, 3869551374, 4010186922, 4150214942, 4289635418,
  4428448342, 4566653712, 4704251531, 4841241810, 4977624565, 5113399817, 5248567592, 5383127922, 5517080843, 5650426397,
  5783164629, 5915295590, 6046819334, 6177735921, 6308045413, 6437747878, 6566843387, 6695332014, 6823213837, 6950488939,
  7077157405, 7203219323, 7328674785, 7453523884, 7577766721, 7701403394, 7824434006, 7946858662, 8068677468, 8189890533,
  8310497968, 8430499886, 8549896401, 8668687630, 8786873689, 8904454698, 9021430776, 9137802044, 9253568623, 9368730637,
  9483288208, 9597241459, 9710590514, 9823335498, 9935476534, 10047013746, 10157947257, 10268277191, 10378003670, 10487126817,
  10595646753, 10703563598, 10810877471, 10917588490, 11023696772, 11129202431, 11234105581, 11338406333, 11442104800, 11545201098,
  11647695339, 11749587635, 11850878093, 11951566817, 12051653907, 12151139462, 12250023574, 12348306337, 12445987839, 12543068164,
  12639547391, 12735425596, 12830702848, 12925379213, 13019454750, 13112929514, 13205803555, 13298076916, 13389749634, 13480821742,
  13571293264, 13661164220, 13750434623, 13839104479, 13927173790, 14014642549, 14101510741, 14187778344, 14273445328, 14358511654,
  14442977275, 14526842135, 14610106168, 14692769300, 14774831448, 14856292517, 14937152404, 15017410994, 15097068162, 15176123774,
  15254577681, 15332429724, 15409679733, 15486327523, 15562372898, 15637815647, 15712655548, 15786892363, 15860525839, 15933555710,
  16005981693, 16077803490, 16149020786, 16219633249, 16289640529, 16359042259, 16427838051, 16496027500, 16563610180, 16630585644,
  16696953423, 16762713027, 16827863940, 16892405624, 16956337514, 17019659019, 17082369520, 17144468369, 17205954887, 17266828365,
  17327088059, 17386733191, 17445762946, 17504176468, 17561972862, 17619151187, 17675710456, 17731649632, 17786967623, 17841663280,
  17895735391, 17949182674, 18002003772, 18054197243, 18105761552, 18156695053, 18206995970, 18256665742, 18305705791, 18354117882,
  18401903929, 18449065280, 18495603265, 18541519170, 18586814287, 18631489890, 18675547235, 18718987559, 18761812054, 18804021920,
  18845618338, 18886602472, 18926975465, 18966738416, 19005892379, 19044438442, 19082377730, 19119711238, 19156439917, 19192564809,
  19228086909, 19263007221, 19297326871, 19331046769, 19364167775, 19396690761, 19428616636, 19459946233, 19490680365, 19520819827,
  19550365393, 19579317818, 19607677869, 19635446292, 19662623783, 19689211019, 19715208688, 19740617459, 19765438042, 19789671065,
  19813317041, 19836376525, 19858850054, 19880738694, 19902042480, 19922761919, 19942897496, 19962449677, 19981418906, 19999805607,
  20017610181, 20034833009, 20051474415, 20067534737, 20083014290, 20097913369, 20112232245, 20125971168, 20139130328, 20151709929,
  20163710154, 20175131160, 20185973083, 20196235997, 20205919990, 20215025126, 20223551445, 20231498964, 20238867673, 20245657538,
  20251868500, 20257500434, 20262553230, 20267026752, 20270920837, 20274235296, 20276969912, 20279124958, 20280701107, 20281697962,
  20282115184, 20281952318, 20281208877, 20279884436, 20277978448, 20275490336, 20272420049, 20268766942, 20264530338, 20259709525,
  20254303759, 20248312262, 20241734219, 20234568883, 20226815368, 20218472751, 20209540072, 20200016438, 20189900810, 20179192111,
  20167889331, 20155991309, 20143497179, 20130405805, 20116715892, 20102426098, 20087535036, 20072041270, 20055943438, 20039240005,
  20021929383, 20004009932, 19985479958, 19966337842, 19946581776, 19926209892, 19905220261, 19883611094, 19861380440, 19838525975,
  19815045628, 19790937183, 19766198219, 19740826481, 19714819374, 19688174526, 19660889141, 19632960565, 19604385988, 19575162497,
  19545287099, 19514756678, 19483567985, 19451717679, 19419202300, 19386018264, 19352161867, 19317629237, 19282416501, 19246519484,
  19209933846, 19172655075, 19134678477, 19095999158, 19056612019, 19016511735, 18975692745, 18934149228, 18891875153, 18848864102,
  18805109330, 18760603736, 18715339827, 18669309679, 18622504891, 18574916532, 18526535098, 18477350369, 18427351351, 18376526157,
  18324861849, 18272344248, 18218957647, 18164684458, 18109504683, 18053394254, 17996896024, 17940008253, 17882790780, 17825270851,
  17767354045, 17709038559, 17650318304, 17591195705, 17531668903, 17471736018, 17411395149, 17350639989, 17289472989, 17227892188,
  17165895605, 17103481238, 17040642541, 16977372885, 16913679312, 16849568949, 16785021185, 16720029161, 16654609425, 16588755084,
  16522468678, 16455771897, 16388628965, 16321032737, 16252985706, 16184495299, 16115549312, 16046145314, 15976280836, 15905953401,
  15835160489, 15763904655, 15692183350, 15619988820, 15547318409, 15474174705, 15400555019, 15326467271, 15251898080, 15176828458,
  15101266345, 15025208856, 14948746685, 14871705528, 14794165668, 14716124091, 14637577740, 14558523518, 14478958283, 14398878850,
  14318281989, 14237158523, 14155511035, 14073336154, 13990630459, 13907390480, 13823612693, 13739287333, 13654416968, 13568997913,
  13483026439, 13396498734, 13309404471, 13221746206, 13133519970, 13044721704, 12955347295, 12865392563, 12774853260, 12683725066,
  12591996662, 12499670516, 12406742085, 12313206745, 12219059791, 12124296436, 12028999582, 11933237600, 11836829147, 11739783829,
  11642081362, 11543716239, 11444698241, 11345006274, 11244634538, 11143672143, 11042017889, 10939665590, 10836608961, 10732841558,
  10628356818, 10523148056, 10417225561, 10310565163, 10203159732, 10095001943, 9986102342, 9876435239, 9765992835, 9654785829,
  9542787273, 9430046349, 9316516188, 9202168523, 9086994338, 8970984343, 8854129029, 8736439494, 8617884814, 8498454694,
  8378138579, 8256925575, 8134826978, 8011808758, 7887859043, 7762965628, 7637150237, 7510383701, 7382600619, 7253841519,
  7124079907, 6993278648, 6861463577, 6728574511, 6594646849, 6459606169, 6323473645, 6186220456, 6047825749, 5908273582,
  5767539647, 5625598430, 5482430997, 5338013672, 5192321912, 5045331946, 4897011415, 4747356229, 4596311000, 4443843838,
  4289921119, 4134507037, 3977563320, 3819050103, 3658923738, 3497138697, 3333645528, 3168402659, 3001338086, 2832389853,
  2661490752, 2488567057, 2313537842, 2136314406, 1956797863, 1774882261, 1590436028, 1403317603, 1213364115, 1020384956,
  824156172, 624403954, 420792943, 212895510, 0]

private def c171_out : List Nat :=
[0, 155471031, 310341770, 464612057, 618281724, 771350595, 923818484, 1075685214, 1226950619, 1377614542,
  1527676840, 1677137378, 1825996030, 1974252678, 2121907212, 2268959530, 2415409538, 2561257150, 2706502288, 2851144880,
  2995184863, 3138622180, 3281456782, 3423688626, 3565317675, 3706343900, 3846767277, 3986587789, 4125805425, 4264420179,
  4402432052, 4539841051, 4676647188, 4812850482, 4948450955, 5083448636, 5217843558, 5351635759, 5484825281, 5617412171,
  5749396480, 5880778263, 6011557580, 6141734494, 6271309073, 6400281386, 6528651508, 6656419517, 6783585495, 6910149525,
  7036111695, 7161472095, 7286230818, 7410387961, 7533943623, 7656897903, 7779250904, 7901002731, 8022153490, 8142703290,
  8262652240, 8382000453, 8500748041, 8618895119, 8736441802, 8853388207, 8969734451, 9085480652, 9200626929, 9315173401,
  9429120187, 9542467407, 9655215181, 9767363628, 9878912868, 9989863019, 10100214201, 10209966531, 10319120126, 10427675103,
  10535631577, 10642989662, 10749749470, 10855911113, 10961474700, 11066440339, 11170808136, 11274578197, 11377750633, 11480325551,
  11582303055, 11683683247, 11784466225, 11884652084, 11984240914, 12083232803, 12181627837, 12279426099, 12376627666, 12473232610,
  12569241001, 12664652901, 12759468369, 12853687458, 12947310216, 13040336685, 13132766902, 13224600897, 13315838696, 13406480316,
  13496525770, 13585975063, 13674828196, 13763085162, 13850745948, 13937810532, 14024278884, 14110150966, 14195426733, 14280106130,
  14364189094, 14447675553, 14530565425, 14612858618, 14694555032, 14775654555, 14856157066, 14936062432, 15015370512, 15094081150,
  15172194180, 15249709423, 15326626689, 15402945773, 15478666459, 15553788516, 15628311699, 15702235749, 15775560392, 15848285338,
  15920410282, 15991934902, 16062858859, 16133181797, 16202903342, 16272023100, 16340540658, 16408455583, 16475767422, 16542475701,
  16608579922, 16674079564, 16738974082, 16803262905, 16866945436, 16930021050, 16992489093, 17054348881, 17115599699, 17176240799,
  17236271396, 17295690671, 17354497763, 17412691772, 17470271753, 17527236714, 17583585615, 17639317360, 17694430796, 17748924708,
  17802797812, 17856048748, 17908676073, 17960678249, 18012053630, 18062800439, 18112920084, 18162413954, 18211283781, 18259531446,
  18307158266, 18354165540, 18400554525, 18446326483, 18491482659, 18536024279, 18579952551, 18623268639, 18665973715, 18708068932,
  18749555425, 18790434311, 18830706661, 18870373502, 18909435896, 18947894941, 18985751607, 19023006819, 19059661592, 19095716897,
  19131173712, 19166033138, 19200296059, 19233963312, 19267035745, 19299514243, 19331399616, 19362692653, 19393394126, 19423504786,
  19453025367, 19481956612, 19510299246, 19538053943, 19565221359, 19591802160, 19617796993, 19643206548, 19668031432, 19692272138,
  19715929201, 19739003138, 19761494993, 19783404783, 19804732997, 19825480101, 19845646541, 19865232743, 19884239112, 19902666032,
  19920513866, 19937782920, 19954473515, 19970585949, 19986120500, 20001077422, 20015456948, 20029259252, 20042484523, 20055132927,
  20067204606, 20078699681, 20089618210, 20099960266, 20109725900, 20118915136, 20127527977, 20135564399, 20143024355, 20149907772,
  20156214512, 20161944451, 20167097441, 20171673306, 20175671845, 20179092829, 20181936515, 20184203560, 20185893555, 20187006151,
  20187540881, 20187497249, 20186874820, 20185673037, 20183891313, 20181529585, 20178587199, 20175063468, 20170957673, 20166269062,
  20160996848, 20155140210, 20148698391, 20141670499, 20134055603, 20125852737, 20117061002, 20107679352, 20097706704, 20087142042,
  20075984199, 20064232303, 20051885212, 20038941627, 20025400202, 20011259546, 19996518219, 19981174856, 19965227918, 19948675815,
  19931516905, 19913749492, 19895371955, 19876382484, 19856779210, 19836560204, 19815723676, 19794267674, 19772189876, 19749488211,
  19726160464, 19702204217, 19677617217, 19652396872, 19626540811, 19600046244, 19572910519, 19545130832, 19516704274, 19487627858,
  19457898475, 19427512882, 19396467746, 19364759615, 19332384913, 19299339946, 19265620853, 19231223771, 19196144536, 19160378822,
  19123922132, 19086769784, 19048916902, 19010358404, 18971088983, 18931103096, 18890394944, 18848958519, 18806787427, 18763874948,
  18720214009, 18675797147, 18630616471, 18584663615, 18537929684, 18490405217, 18442080038, 18392943203, 18342982879, 18292186187,
  18240539015, 18188025732, 18134628836, 18080328428, 18025100564, 17969486630, 17913484895, 17857093619, 17800372641, 17743349207,
  17685928896, 17628109905, 17569886145, 17511260041, 17452229734, 17392793344, 17332948970, 17272690305, 17212019800, 17150935494,
  17089435406, 17027517534, 16965175332, 16902402171, 16839205093, 16775591225, 16711539956, 16647044427, 16582121185, 16516763339,
  16450973428, 16384773141, 16318126703, 16251026970, 16183476434, 16115482522, 16047033029, 15978125525, 15908757542, 15838926602,
  15768630185, 15697870846, 15626646035, 15554947999, 15482774082, 15410126872, 15337003681, 15263412428, 15189339732, 15114766605,
  15039700987, 14964139993, 14888174317, 14811629655, 14734586290, 14657041207, 14578991351, 14500433623, 14421364882, 14341781943,
  14261681577, 14181054606, 14099903613, 14018225227, 13936016027, 13853272543, 13769991251, 13686162386, 13601788516, 13516865956,
  13431390977, 13345359766, 13258761998, 13171600228, 13083870487, 12995568716, 12906690802, 12817232565, 12727189757, 12636558058,
  12545326149, 12453496498, 12361064562, 12268025717, 12174375258, 12080108398, 11985308038, 11890042551, 11794130593, 11697581770,
  11600375797, 11502507169, 11403985666, 11304790194, 11204914952, 11104449052, 11003291293, 10901435488, 10798875354, 10695604446,
  10591616201, 10486903934, 10381477934, 10275314031, 10168405095, 10060743801, 9952340694, 9843170086, 9733224177, 9622513666,
  9511011605, 9398767176, 9285733510, 9171882340, 9057204650, 8941691150, 8825332331, 8708139291, 8590081106, 8471147481,
  8351327861, 8230611352, 8109009250, 7986487525, 7863034305, 7738637384, 7613318487, 7487048446, 7359761858, 7231499252,
  7102234135, 6971929370, 6840610794, 6708218223, 6574787056, 6440242871, 6304606842, 6167850148, 6029951936, 5890896264,
  5750658824, 5609214102, 5466543164, 5322622334, 5177427069, 5030933598, 4883109562, 4733950870, 4583402136, 4431431469,
  4278005245, 4123087658, 3966640436, 3808623713, 3648993843, 3487705296, 3324708622, 3159962248, 2993394170, 2824942432,
  2654539826, 2482112626, 2307579906, 2130852965, 1951832917, 1770413810, 1586464072, 1399842141, 1210385148, 1017902483,
  822170194, 622914471, 419799954, 212399015, 0]

private def c172_m0 : List Nat :=
[0, 153493967, 306394901, 458702664, 610417125, 761538163, 912065667, 1061999537, 1211339681, 1360086014,
  1508238459, 1655796946, 1802761412, 1949131802, 2094908068, 2240090167, 2384678065, 2528671732, 2672071146, 2814876291,
  2957087157, 3098703739, 3239726038, 3380154061, 3519987821, 3659227335, 3797872626, 3935923722, 4073380656, 4210243467,
  4346512198, 4482186896, 4617267614, 4751754409, 4885647340, 5018946472, 5151651874, 5283763617, 5415281776, 5546206430,
  5676537661, 5806275555, 5935420200, 6063971687, 6191930110, 6319295567, 6446068158, 6572247985, 6697835152, 6822829766,
  6947231937, 7071041777, 7194259397, 7316884912, 7438918438, 7560360092, 7681209993, 7801468260, 7921135015, 8040210380,
  8158694477, 8276587430, 8393889363, 8510600400, 8626720666, 8742250286, 8857189385, 8971538088, 9085296520, 9198464806,
  9311043069, 9423031432, 9534430018, 9645238949, 9755458346, 9865088328, 9974129014, 10082580522, 10190442966, 10297716460,
  10404401117, 10510497046, 10616004356, 10720923152, 10825253541, 10928995632, 11032149532, 11134715344, 11236693167, 11338083098,
  11438885230, 11539099651, 11638726446, 11737765698, 11836217487, 11934081887, 12031358968, 12128048794, 12224151425, 12319666915,
  12414595314, 12508936664, 12602691004, 12695858365, 12788438774, 12880432250, 12971838807, 13062658451, 13152891182, 13242536995,
  13331595878, 13420067811, 13507952767, 13595250710, 13681961596, 13768085373, 13853621980, 13938571348, 14022933398, 14106708041,
  14189895180, 14272494707, 14354506504, 14435930443, 14516766384, 14597014179, 14676673666, 14755744671, 14834227010, 14912120484,
  14989424883, 15066139982, 15142265545, 15217801320, 15292747041, 15367102428, 15440867184, 15514040997, 15586623540, 15658614467,
  15730013416, 15800820005, 15871033836, 15940654490, 16009681529, 16078114494, 16145952904, 16213196258, 16279844029, 16345895668,
  16411350599, 16476208221, 16540467905, 16604128994, 16667190800, 16729652606, 16791513660, 16852773177, 16913430335, 16973484272,
  17032934088, 17091778837, 17150017528, 17207649121, 17264672523, 17321086584, 17376890092, 17432081768, 17486660257, 17540624122,
  17593971835, 17646701759, 17698812129, 17750304312, 17801179658, 17851439498, 17901085147, 17950118258, 17998540634, 18046353518,
  18093558136, 18140155672, 18186147315, 18231534238, 18276317596, 18320498526, 18364078122, 18407057486, 18449437701, 18491219834,
  18532404933, 18572994002, 18612988001, 18652387924, 18691194803, 18729409542, 18767033001, 18804066132, 18840509839, 18876365037,
  18911632762, 18946313836, 18980409034, 19013919141, 19046844982, 19079187304, 19110946837, 19142124292, 19172720362, 19202735721,
  19232171053, 19261027025, 19289304253, 19317003336, 19344124883, 19370669485, 19396637774, 19422030303, 19446847509, 19471089874,
  19494757859, 19517852452, 19540373620, 19562321797, 19583697398, 19604500817, 19624732427, 19644392583, 19663481617, 19681999841,
  19699947513, 19717324902, 19734132259, 19750369811, 19766037765, 19781136305, 19795665559, 19809625667, 19823016749, 19835838901,
  19848092197, 19859776651, 19870892290, 19881439120, 19891417121, 19900826251, 19909666444, 19917937609, 19925639630, 19932772327,
  19939335534, 19945329061, 19950752691, 19955606182, 19959889264, 19963602153, 19966745459, 19969318735, 19971321593, 19972753528,
  19973614007, 19973902557, 19973618584, 19972761465, 19971331098, 19969326794, 19966747831, 19963593455, 19959862879, 19955555282,
  19950669810, 19945205673, 19939161945, 19932537664, 19925331832, 19917543516, 19909171641, 19900215092, 19890672823, 19880543638,
  19869826632, 19858520635, 19846624318, 19834136308, 19821055185, 19807379483, 19793107809, 19778238598, 19762770234, 19746701050,
  19730029324, 19712753411, 19694871476, 19676381628, 19657281914, 19637570519, 19617245470, 19596304424, 19574745289, 19552565829,
  19529763606, 19506336347, 19482281442, 19457596501, 19432278717, 19406325420, 19379733791, 19352500903, 19324623755, 19296099223,
  19266924051, 19237094893, 19206608284, 19175460637, 19143648248, 19111167245, 19078013756, 19044183610, 19009672473, 18974475842,
  18938589032, 18902007162, 18864725149, 18826737684, 18788039225, 18748623975, 18708485928, 18667618696, 18626015566, 18583669475,
  18540572971, 18496718176, 18452096742, 18406699793, 18360517891, 18313540886, 18265757865, 18217157031, 18167725547, 18117449350,
  18066312866, 18014298661, 17961386918, 17907553796, 17853336310, 17798732754, 17743741397, 17688360499, 17632649899, 17576636843,
  17520226910, 17463418297, 17406204915, 17348589189, 17290569260, 17232143248, 17173309252, 17114060965, 17054400838, 16994326910,
  16933837200, 16872929706, 16811597882, 16749835099, 16687648399, 16625044909, 16562004018, 16498518867, 16434606003, 16370258535,
  16305479002, 16240289093, 16174653033, 16108563678, 16042023520, 15975039986, 15907600871, 15839703745, 15771346140, 15702525578,
  15633239539, 15563490578, 15493276145, 15422588487, 15351424948, 15279788116, 15207675303, 15135094428, 15062032110, 14988469361,
  14914414121, 14839863505, 14764908207, 14689373923, 14613340936, 14536806231, 14459766753, 14382219403, 14304161040, 14225588479,
  14146498491, 14066881897, 13986741282, 13906073274, 13824874452, 13743141346, 13660870432, 13578051944, 13494688452, 13410776270,
  13326311669, 13241290836, 13155703446, 13069552054, 12982832691, 12895541298, 12807673762, 12719225903, 12630193473, 12540572152,
  12450350621, 12359531348, 12268109790, 12176081323, 12083441242, 11990184760, 11896394778, 11802139669, 11707238089, 11611699644,
  11515504049, 11418645799, 11321134674, 11222949580, 11124084716, 11024629194, 10924481813, 10823636386, 10722086630, 10619826100,
  10516848233, 10413146344, 10308730722, 10203577197, 10097678639, 9991027723, 9883634994, 9775474764, 9666539233, 9556839100,
  9446347417, 9335113366, 9223090078, 9110249286, 8996581974, 8882078852, 8766730411, 8650547749, 8533499942, 8415576695,
  8296767453, 8177061322, 8056469598, 7934958251, 7812515409, 7689128866, 7564820347, 7439560684, 7313284474, 7186032246,
  7057777507, 6928483120, 6798174922, 6666792729, 6534371940, 6400838133, 6266212482, 6130466166, 5993578332, 5855533037,
  5716305975, 5575871631, 5434211070, 5291300618, 5147115731, 5001632638, 4854818980, 4706670666, 4557132310, 4406172021,
  4253756175, 4099848966, 3944412122, 3787405777, 3628786284, 3468508115, 3306521819, 3142785823, 2977228123, 2809786763,
  2640394535, 2468977713, 2295455371, 2119738808, 1941729137, 1761320408, 1578381048, 1392769495, 1204322880, 1012850593,
  818128682, 619883337, 417779198, 211388637, 0]

private def c172_out : List Nat :=
[0, 153493165, 306393301, 458700269, 610413939, 761534190, 912060911, 1061994001, 1211333369, 1360078930,
  1508230606, 1655788328, 1802752034, 1949121668, 2094897181, 2240078531, 2384665683, 2528658609, 2672057286, 2814861698,
  2957071834, 3098687690, 3239709267, 3380136573, 3519969619, 3659208424, 3797853009, 3935903403, 4073359639, 4210221756,
  4346489797, 4482163810, 4617243847, 4751729964, 4885622222, 5018920685, 5151625421, 5283736502, 5415254004, 5546178005,
  5676508587, 5806245836, 5935389840, 6063940691, 6191898482, 6319263311, 6446035279, 6572214487, 6697801039, 6822795041,
  6947196605, 7071005842, 7194222864, 7316847785, 7438880721, 7560321789, 7681171108, 7801428798, 7921094980, 8040169776,
  8158653308, 8276545700, 8393847076, 8510557561, 8626677279, 8742206356, 8857144916, 8971493084, 9085250986, 9198418745,
  9310996486, 9422984331, 9534382404, 9645190826, 9755409718, 9865039200, 9974079390, 10082530405, 10190392361, 10297665371,
  10404349548, 10510445002, 10615951841, 10720870170, 10825200096, 10928941729, 11032095175, 11134660537, 11236637915, 11338027405,
  11438829100, 11539043088, 11638669454, 11737708282, 11836159651, 11934023636, 12031300306, 12127989725, 12224091953, 12319607045,
  12414535049, 12508876009, 12602629963, 12695796943, 12788376975, 12880370078, 12971776266, 13062595545, 13152827916, 13242473373,
  13331531904, 13420003489, 13507888101, 13595185704, 13681896255, 13768019701, 13853555982, 13938505028, 14022866760, 14106641089,
  14189827918, 14272427139, 14354438634, 14435862275, 14516697923, 14596945429, 14676604630, 14755675354, 14834157416, 14912050617,
  14989354747, 15066069582, 15142194885, 15217730404, 15292675873, 15367031011, 15440795523, 15513969096, 15586551403, 15658542098,
  15729940819, 15800747185, 15870960796, 15940581235, 16009608062, 16078040819, 16145879026, 16213122180, 16279769756, 16345821203,
  16411275946, 16476133384, 16540392889, 16604053802, 16667115437, 16729577076, 16791437967, 16852697325, 16913354327, 16973408113,
  17032857781, 17091702386, 17149940937, 17207572394, 17264595664, 17321009597, 17376812981, 17432004536, 17486582908, 17540546661,
  17593894265, 17646624084, 17698734352, 17750226438, 17801101690, 17851361441, 17901007004, 17950040033, 17998462330, 18046275140,
  18093479687, 18140077155, 18186068734, 18231455597, 18276238899, 18320419776, 18363999323, 18406978641, 18449358814, 18491140908,
  18532325971, 18572915008, 18612908978, 18652308876, 18691115733, 18729330454, 18766953898, 18803987017, 18840430715, 18876285908,
  18911553631, 18946234706, 18980329908, 19013840023, 19046765874, 19079108210, 19110867760, 19142045236, 19172641329, 19202656714,
  19232092076, 19260948080, 19289225344, 19316924466, 19344046055, 19370590701, 19396559038, 19421951617, 19446768876, 19471011297,
  19494679342, 19517773997, 19540295230, 19562243475, 19583619146, 19604422638, 19624654325, 19644314560, 19663403676, 19681921985,
  19699869744, 19717247223, 19734054672, 19750292319, 19765960371, 19781059012, 19795588369, 19809548584, 19822939775, 19835762039,
  19848015449, 19859700019, 19870815777, 19881362728, 19891340853, 19900750110, 19909590432, 19917861728, 19925563883, 19932696716,
  19939260062, 19945253730, 19950677504, 19955531141, 19959814372, 19963527412, 19966670871, 19969244303, 19971247319, 19972679415,
  19973540057, 19973828772, 19973544966, 19972688017, 19971257822, 19969253692, 19966674905, 19963520707, 19959790311, 19955482897,
  19950597610, 19945133660, 19939090121, 19932466031, 19925260392, 19917472272, 19909100595, 19900144246, 19890602179, 19880473198,
  19869756398, 19858450609, 19846554502, 19834066704, 19820985795, 19807310309, 19793038853, 19778169862, 19762701720, 19746632760,
  19729961260, 19712685574, 19694803869, 19676314252, 19657214771, 19637503611, 19617178799, 19596237992, 19574679098, 19552499881,
  19529697903, 19506270891, 19482216234, 19457531543, 19432214010, 19406260967, 19379669593, 19352436962, 19324560073, 19296035801,
  19266860891, 19237031997, 19206545653, 19175398273, 19143586153, 19111105421, 19077952205, 19044122333, 19009611472, 18974415118,
  18938528587, 18901946998, 18864665267, 18826678085, 18787979911, 18748564947, 18708427189, 18667560247, 18625957409, 18583611611,
  18540515402, 18496660903, 18452039766, 18406643116, 18360461514, 18313484811, 18265702093, 18217101563, 18167670385, 18117394496,
  18066258321, 18014244427, 17961332996, 17907500188, 17853283015, 17798679773, 17743688730, 17688308146, 17632597860, 17576585117,
  17520175497, 17463367197, 17406154128, 17348538716, 17290519101, 17232093402, 17173259720, 17114011746, 17054351932, 16994278318,
  16933788921, 16872881740, 16811550230, 16749787760, 16687601374, 16624998198, 16561957620, 16498472782, 16434560232, 16370213077,
  16305433857, 16240244262, 16174608516, 16108519475, 16041979631, 15974996411, 15907557610, 15839660798, 15771303506, 15702483258,
  15633197533, 15563448885, 15493234766, 15422547422, 15351384197, 15279747679, 15207635179, 15135054618, 15061992613, 14988430178,
  14914375251, 14839824949, 14764869964, 14689335993, 14613303319, 14536768928, 14459729763, 14382182727, 14304124678, 14225552431,
  14146462757, 14066846477, 13986706175, 13906038480, 13824839972, 13743107179, 13660836578, 13578018404, 13494655225, 13410743356,
  13326279068, 13241258549, 13155671472, 13069520393, 12982801343, 12895510263, 12807643040, 12719195494, 12630163378, 12540542371,
  12450321153, 12359502193, 12268080948, 12176052795, 12083413028, 11990156860, 11896367192, 11802112397, 11707211130, 11611672999,
  11515477718, 11418619781, 11321108969, 11222924188, 11124059638, 11024604429, 10924457362, 10823612249, 10722062807, 10619802591,
  10516825038, 10413123462, 10308708154, 10203554942, 10097656697, 9991006094, 9883613679, 9775453763, 9666518546, 9556818726,
  9446327356, 9335093619, 9223070644, 9110230166, 8996563167, 8882060358, 8766712231, 8650529883, 8533482389, 8415559455,
  8296750527, 8177044709, 8056453298, 7934942264, 7812499735, 7689113506, 7564805301, 7439545951, 7313270055, 7186018141,
  7057763715, 6928469642, 6798161758, 6666779878, 6534359402, 6400825908, 6266200570, 6130454567, 5993567046, 5855522065,
  5716295316, 5575861286, 5434201039, 5291290900, 5147106326, 5001623547, 4854810202, 4706662202, 4557124159, 4406164183,
  4253748650, 4099841754, 3944405223, 3787399192, 3628780013, 3468502158, 3306516175, 3142780492, 2977223106, 2809782059,
  2640390145, 2468973636, 2295451608, 2119735358, 1941726001, 1761317585, 1578378539, 1392767300, 1204320998, 1012849025,
  818127427, 619882396, 417778571, 211388324, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 514 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 384 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 93527193 94252210 1000000 tailC_130_1024 384 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 245130881069 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    245130881069 * 725017 ^ 80 ≤ 2 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 514, (runPrimalTours 514 130 1024 80 (gsInitList180 514)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 514) (b := 130) (epsP := 1024) (s_sub_b := 384) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 93527193) (bp := 94252210) (p := 725017) (q := 1000000)
    (D := 1000000000) (A := 245130881069) (B := 2) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 514 170 44000 6 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 344) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 514 171 44000 1 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 343) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 514 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 342) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 514 172 44000 11 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 342) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 514 172 44000 25 c171_out = c172_out := by
  have ha0 : runPrimalTours 514 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 514 172 44000 25 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 514 172 44000 t c171_out) (show (25 : Nat) = 14 + 11 from rfl)).trans
      ((runPrimalTours_add 514 172 44000 14 11 c171_out).trans
        ((congrArg (runPrimalTours 514 172 44000 11) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 514 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 514 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 153493164 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 514 W14_D_FIN W14_EPS_172 (runCone 514 w14OuterCone c172_out) = 153493164 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 153493164 D24 (969750 * 969750) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 514 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 514 514 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 514 514 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 514, (gsSchedUQ24_180 514 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 514 w14OuterStages = (runPrimalTours 514 172 W14_EPS_172 25 (runPrimalTours 514 171 W14_EPS_172 1 (runPrimalTours 514 170 W14_EPS_172 6 (runPrimalTours 514 130 W14_EPS_PRE 80 (gsInitList180 514))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 514 w14OuterStages = (runPrimalTours 514 172 44000 25 (runPrimalTours 514 171 44000 1 (runPrimalTours 514 170 44000 6 (runPrimalTours 514 130 1024 80 (gsInitList180 514))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 514, (runPrimalTours 514 170 44000 6 (runPrimalTours 514 130 1024 80 (gsInitList180 514))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  have h2 : ∀ r ≤ 514, (runPrimalTours 514 171 44000 1 (runPrimalTours 514 170 44000 6 (runPrimalTours 514 130 1024 80 (gsInitList180 514)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 25 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 514 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 514) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 514) (le_refl 514)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 514) (le_refl 514)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 153493164 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 514 W14_D_FIN W14_EPS_172
            (runCone 514 w14OuterCone (gsSchedUQ24_180 514 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 514 W14_D_FIN W14_EPS_172 (runCone 514 w14OuterCone c172_out) := hmono_n
      _ = 153493164 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((153493164 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((969750 * 969750 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
