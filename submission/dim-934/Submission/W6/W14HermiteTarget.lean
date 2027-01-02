import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 934` Hermite Multiplier (`gamma = 39536982 / 10000 = 3953.698200`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 170x20 -> 171x6 -> 172x1` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `277911419` (`gamma_exact = 3953.694370 <= 3953.698200`).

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
def W14_GAMMA_NUM : Nat := 39536982
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 250 W14_EPS_PRE
  , .primal 170 20 W14_EPS_172
  , .primal 171 6 W14_EPS_172
  , .primal 172 1 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨685, 172, W14_EPS_172⟩
  , ⟨514, 172, W14_EPS_172⟩
  , ⟨343, 172, W14_EPS_172⟩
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
[0, 2356653504, 4708255232, 7054805184, 9396303360, 11732749760, 14064144384, 16390487232, 18711778304, 21028017600,
  23339205120, 25645340864, 27946424832, 30242457024, 32533437440, 34819366080, 37100242944, 39376068032, 41646841344, 43912562880,
  46173232640, 48428850624, 50679416832, 52924931264, 55165393920, 57400804800, 59631163904, 61856471232, 64076726784, 66291930560,
  68502082560, 70707182784, 72907231232, 75102227904, 77292172800, 79477065920, 81656907264, 83831696832, 86001434624, 88166120640,
  90325754880, 92480337344, 94629868032, 96774346944, 98913774080, 101048149440, 103177473024, 105301744832, 107420964864, 109535133120,
  111644249600, 113748314304, 115847327232, 117941288384, 120030197760, 122114055360, 124192861184, 126266615232, 128335317504, 130398968000,
  132457566720, 134511113664, 136559608832, 138603052224, 140641443840, 142674783680, 144703071744, 146726308032, 148744492544, 150757625280,
  152765706240, 154768735424, 156766712832, 158759638464, 160747512320, 162730334400, 164708104704, 166680823232, 168648489984, 170611104960,
  172568668160, 174521179584, 176468639232, 178411047104, 180348403200, 182280707520, 184207960064, 186130160832, 188047309824, 189959407040,
  191866452480, 193768446144, 195665388032, 197557278144, 199444116480, 201325903040, 203202637824, 205074320832, 206940952064, 208802531520,
  210659059200, 212510535104, 214356959232, 216198331584, 218034652160, 219865920960, 221692137984, 223513303232, 225329416704, 227140478400,
  228946488320, 230747446464, 232543352832, 234334207424, 236120010240, 237900761280, 239676460544, 241447108032, 243212703744, 244973247680,
  246728739840, 248479180224, 250224568832, 251964905664, 253700190720, 255430424000, 257155605504, 258875735232, 260590813184, 262300839360,
  264005813760, 265705736384, 267400607232, 269090426304, 270775193600, 272454909120, 274129572864, 275799184832, 277463745024, 279123253440,
  280777710080, 282427114944, 284071468032, 285710769344, 287345018880, 288974216640, 290598362624, 292217456832, 293831499264, 295440489920,
  297044428800, 298643315904, 300237151232, 301825934784, 303409666560, 304988346560, 306561974784, 308130551232, 309694075904, 311252548800,
  312805969920, 314354339264, 315897656832, 317435922624, 318969136640, 320497298880, 322020409344, 323538468032, 325051474944, 326559430080,
  328062333440, 329560185024, 331052984832, 332540732864, 334023429120, 335501073600, 336973666304, 338441207232, 339903696384, 341361133760,
  342813519360, 344260853184, 345703135232, 347140365504, 348572544000, 349999670720, 351421745664, 352838768832, 354250740224, 355657659840,
  357059527680, 358456343744, 359848108032, 361234820544, 362616481280, 363993090240, 365364647424, 366731152832, 368092606464, 369449008320,
  370800358400, 372146656704, 373487903232, 374824097984, 376155240960, 377481332160, 378802371584, 380118359232, 381429295104, 382735179200,
  384036011520, 385331792064, 386622520832, 387908197824, 389188823040, 390464396480, 391734918144, 393000388032, 394260806144, 395516172480,
  396766487040, 398011749824, 399251960832, 400487120064, 401717227520, 402942283200, 404162287104, 405377239232, 406587139584, 407791988160,
  408991784960, 410186529984, 411376223232, 412560864704, 413740454400, 414914992320, 416084478464, 417248912832, 418408295424, 419562626240,
  420711905280, 421856132544, 422995308032, 424129431744, 425258503680, 426382523840, 427501492224, 428615408832, 429724273664, 430828086720,
  431926848000, 433020557504, 434109215232, 435192821184, 436271375360, 437344877760, 438413328384, 439476727232, 440535074304, 441588369600,
  442636613120, 443679804864, 444717944832, 445751033024, 446779069440, 447802054080, 448819986944, 449832868032, 450840697344, 451843474880,
  452841200640, 453833874624, 454821496832, 455804067264, 456781585920, 457754052800, 458721467904, 459683831232, 460641142784, 461593402560,
  462540610560, 463482766784, 464419871232, 465351923904, 466278924800, 467200873920, 468117771264, 469029616832, 469936410624, 470838152640,
  471734842880, 472626481344, 473513068032, 474394602944, 475271086080, 476142517440, 477008897024, 477870224832, 478726500864, 479577725120,
  480423897600, 481265018304, 482101087232, 482932104384, 483758069760, 484578983360, 485394845184, 486205655232, 487011413504, 487812120000,
  488607774720, 489398377664, 490183928832, 490964428224, 491739875840, 492510271680, 493275615744, 494035908032, 494791148544, 495541337280,
  496286474240, 497026559424, 497761592832, 498491574464, 499216504320, 499936382400, 500651208704, 501360983232, 502065705984, 502765376960,
  503459996160, 504149563584, 504834079232, 505513543104, 506187955200, 506857315520, 507521624064, 508180880832, 508835085824, 509484239040,
  510128340480, 510767390144, 511401388032, 512030334144, 512654228480, 513273071040, 513886861824, 514495600832, 515099288064, 515697923520,
  516291507200, 516880039104, 517463519232, 518041947584, 518615324160, 519183648960, 519746921984, 520305143232, 520858312704, 521406430400,
  521949496320, 522487510464, 523020472832, 523548383424, 524071242240, 524589049280, 525101804544, 525609508032, 526112159744, 526609759680,
  527102307840, 527589804224, 528072248832, 528549641664, 529021982720, 529489272000, 529951509504, 530408695232, 530860829184, 531307911360,
  531749941760, 532186920384, 532618847232, 533045722304, 533467545600, 533884317120, 534296036864, 534702704832, 535104321024, 535500885440,
  535892398080, 536278858944, 536660268032, 537036625344, 537407930880, 537774184640, 538135386624, 538491536832, 538842635264, 539188681920,
  539529676800, 539865619904, 540196511232, 540522350784, 540843138560, 541158874560, 541469558784, 541775191232, 542075771904, 542371300800,
  542661777920, 542947203264, 543227576832, 543502898624, 543773168640, 544038386880, 544298553344, 544553668032, 544803730944, 545048742080,
  545288701440, 545523609024, 545753464832, 545978268864, 546198021120, 546412721600, 546622370304, 546826967232, 547026512384, 547221005760,
  547410447360, 547594837184, 547774175232, 547948461504, 548117696000, 548281878720, 548441009664, 548595088832, 548744116224, 548888091840,
  549027015680, 549160887744, 549289708032, 549413476544, 549532193280, 549645858240, 549754471424, 549858032832, 549956542464, 550050000320,
  550138406400, 550221760704, 550300063232, 550373313984, 550441512960, 550504660160, 550562755584, 550615799232, 550663791104, 550706731200,
  550744619520, 550777456064, 550805240832, 550827973824, 550845655040, 550858284480, 550865862144, 550868388032, 550865862144, 550858284480,
  550845655040, 550827973824, 550805240832, 550777456064, 550744619520, 550706731200, 550663791104, 550615799232, 550562755584, 550504660160,
  550441512960, 550373313984, 550300063232, 550221760704, 550138406400, 550050000320, 549956542464, 549858032832, 549754471424, 549645858240,
  549532193280, 549413476544, 549289708032, 549160887744, 549027015680, 548888091840, 548744116224, 548595088832, 548441009664, 548281878720,
  548117696000, 547948461504, 547774175232, 547594837184, 547410447360, 547221005760, 547026512384, 546826967232, 546622370304, 546412721600,
  546198021120, 545978268864, 545753464832, 545523609024, 545288701440, 545048742080, 544803730944, 544553668032, 544298553344, 544038386880,
  543773168640, 543502898624, 543227576832, 542947203264, 542661777920, 542371300800, 542075771904, 541775191232, 541469558784, 541158874560,
  540843138560, 540522350784, 540196511232, 539865619904, 539529676800, 539188681920, 538842635264, 538491536832, 538135386624, 537774184640,
  537407930880, 537036625344, 536660268032, 536278858944, 535892398080, 535500885440, 535104321024, 534702704832, 534296036864, 533884317120,
  533467545600, 533045722304, 532618847232, 532186920384, 531749941760, 531307911360, 530860829184, 530408695232, 529951509504, 529489272000,
  529021982720, 528549641664, 528072248832, 527589804224, 527102307840, 526609759680, 526112159744, 525609508032, 525101804544, 524589049280,
  524071242240, 523548383424, 523020472832, 522487510464, 521949496320, 521406430400, 520858312704, 520305143232, 519746921984, 519183648960,
  518615324160, 518041947584, 517463519232, 516880039104, 516291507200, 515697923520, 515099288064, 514495600832, 513886861824, 513273071040,
  512654228480, 512030334144, 511401388032, 510767390144, 510128340480, 509484239040, 508835085824, 508180880832, 507521624064, 506857315520,
  506187955200, 505513543104, 504834079232, 504149563584, 503459996160, 502765376960, 502065705984, 501360983232, 500651208704, 499936382400,
  499216504320, 498491574464, 497761592832, 497026559424, 496286474240, 495541337280, 494791148544, 494035908032, 493275615744, 492510271680,
  491739875840, 490964428224, 490183928832, 489398377664, 488607774720, 487812120000, 487011413504, 486205655232, 485394845184, 484578983360,
  483758069760, 482932104384, 482101087232, 481265018304, 480423897600, 479577725120, 478726500864, 477870224832, 477008897024, 476142517440,
  475271086080, 474394602944, 473513068032, 472626481344, 471734842880, 470838152640, 469936410624, 469029616832, 468117771264, 467200873920,
  466278924800, 465351923904, 464419871232, 463482766784, 462540610560, 461593402560, 460641142784, 459683831232, 458721467904, 457754052800,
  456781585920, 455804067264, 454821496832, 453833874624, 452841200640, 451843474880, 450840697344, 449832868032, 448819986944, 447802054080,
  446779069440, 445751033024, 444717944832, 443679804864, 442636613120, 441588369600, 440535074304, 439476727232, 438413328384, 437344877760,
  436271375360, 435192821184, 434109215232, 433020557504, 431926848000, 430828086720, 429724273664, 428615408832, 427501492224, 426382523840,
  425258503680, 424129431744, 422995308032, 421856132544, 420711905280, 419562626240, 418408295424, 417248912832, 416084478464, 414914992320,
  413740454400, 412560864704, 411376223232, 410186529984, 408991784960, 407791988160, 406587139584, 405377239232, 404162287104, 402942283200,
  401717227520, 400487120064, 399251960832, 398011749824, 396766487040, 395516172480, 394260806144, 393000388032, 391734918144, 390464396480,
  389188823040, 387908197824, 386622520832, 385331792064, 384036011520, 382735179200, 381429295104, 380118359232, 378802371584, 377481332160,
  376155240960, 374824097984, 373487903232, 372146656704, 370800358400, 369449008320, 368092606464, 366731152832, 365364647424, 363993090240,
  362616481280, 361234820544, 359848108032, 358456343744, 357059527680, 355657659840, 354250740224, 352838768832, 351421745664, 349999670720,
  348572544000, 347140365504, 345703135232, 344260853184, 342813519360, 341361133760, 339903696384, 338441207232, 336973666304, 335501073600,
  334023429120, 332540732864, 331052984832, 329560185024, 328062333440, 326559430080, 325051474944, 323538468032, 322020409344, 320497298880,
  318969136640, 317435922624, 315897656832, 314354339264, 312805969920, 311252548800, 309694075904, 308130551232, 306561974784, 304988346560,
  303409666560, 301825934784, 300237151232, 298643315904, 297044428800, 295440489920, 293831499264, 292217456832, 290598362624, 288974216640,
  287345018880, 285710769344, 284071468032, 282427114944, 280777710080, 279123253440, 277463745024, 275799184832, 274129572864, 272454909120,
  270775193600, 269090426304, 267400607232, 265705736384, 264005813760, 262300839360, 260590813184, 258875735232, 257155605504, 255430424000,
  253700190720, 251964905664, 250224568832, 248479180224, 246728739840, 244973247680, 243212703744, 241447108032, 239676460544, 237900761280,
  236120010240, 234334207424, 232543352832, 230747446464, 228946488320, 227140478400, 225329416704, 223513303232, 221692137984, 219865920960,
  218034652160, 216198331584, 214356959232, 212510535104, 210659059200, 208802531520, 206940952064, 205074320832, 203202637824, 201325903040,
  199444116480, 197557278144, 195665388032, 193768446144, 191866452480, 189959407040, 188047309824, 186130160832, 184207960064, 182280707520,
  180348403200, 178411047104, 176468639232, 174521179584, 172568668160, 170611104960, 168648489984, 166680823232, 164708104704, 162730334400,
  160747512320, 158759638464, 156766712832, 154768735424, 152765706240, 150757625280, 148744492544, 146726308032, 144703071744, 142674783680,
  140641443840, 138603052224, 136559608832, 134511113664, 132457566720, 130398968000, 128335317504, 126266615232, 124192861184, 122114055360,
  120030197760, 117941288384, 115847327232, 113748314304, 111644249600, 109535133120, 107420964864, 105301744832, 103177473024, 101048149440,
  98913774080, 96774346944, 94629868032, 92480337344, 90325754880, 88166120640, 86001434624, 83831696832, 81656907264, 79477065920,
  77292172800, 75102227904, 72907231232, 70707182784, 68502082560, 66291930560, 64076726784, 61856471232, 59631163904, 57400804800,
  55165393920, 52924931264, 50679416832, 48428850624, 46173232640, 43912562880, 41646841344, 39376068032, 37100242944, 34819366080,
  32533437440, 30242457024, 27946424832, 25645340864, 23339205120, 21028017600, 18711778304, 16390487232, 14064144384, 11732749760,
  9396303360, 7054805184, 4708255232, 2356653504, 0]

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
[0, 336260001, 671800496, 1006621486, 1340722971, 1674104950, 2006767424, 2338710393, 2669933856, 3000437814,
  3330222267, 3659287214, 3987632656, 4315258592, 4642165023, 4968351949, 5293819369, 5618567284, 5942595693, 6265904597,
  6588493995, 6910363888, 7231514275, 7551945157, 7871656533, 8190648404, 8508920769, 8826473629, 9143306983, 9459420832,
  9774815175, 10089490013, 10403445345, 10716681172, 11029197493, 11340994309, 11652071620, 11962429425, 12272067725, 12580986520,
  12889185809, 13196665593, 13503425872, 13809466646, 14114787915, 14419389678, 14723271936, 15026434689, 15328877937, 15630601680,
  15931605918, 16231890652, 16531455881, 16830301605, 17128427824, 17425834539, 17722521749, 18018489454, 18313737655, 18608266351,
  18902075543, 19195165230, 19487535413, 19779186091, 20070117265, 20360328935, 20649821100, 20938593761, 21226646918, 21513980571,
  21800594720, 22086489365, 22371664505, 22656120141, 22939856273, 23222872901, 23505170025, 23786747645, 24067605761, 24347744373,
  24627163481, 24905863085, 25183843185, 25461103780, 25737644871, 26013466458, 26288568541, 26562951120, 26836614194, 27109557764,
  27381781830, 27653286391, 27924071448, 28194137000, 28463483048, 28732109591, 29000016629, 29267204163, 29533672192, 29799420716,
  30064449735, 30328759249, 30592349257, 30855219760, 31117370758, 31378802250, 31639514237, 31899506718, 32158779693, 32417333162,
  32675167125, 32932281582, 33188676533, 33444351978, 33699307917, 33953544349, 34207061275, 34459858694, 34711936606, 34963295011,
  35213933909, 35463853301, 35713053185, 35961533562, 36209294432, 36456335795, 36702657651, 36948259999, 37193142840, 37437306173,
  37680749999, 37923474317, 38165479128, 38406764431, 38647330227, 38887176515, 39126303296, 39364710569, 39602398335, 39839366594,
  40075615345, 40311144589, 40545954326, 40780044556, 41013415279, 41246066495, 41477998204, 41709210406, 41939703102, 42169476291,
  42398529974, 42626864151, 42854478822, 43081373988, 43307549648, 43533005803, 43757742453, 43981759598, 44205057239, 44427635376,
  44649494009, 44870633138, 45091052763, 45310752885, 45529733504, 45747994620, 45965536234, 46182358346, 46398460956, 46613844064,
  46828507671, 47042451777, 47255676382, 47468181486, 47679967090, 47891033193, 48101379796, 48311006899, 48519914503, 48728102607,
  48935571211, 49142320316, 49348349922, 49553660029, 49758250637, 49962121745, 50165273354, 50367705464, 50569418075, 50770411187,
  50970684800, 51170238913, 51369073527, 51567188641, 51764584256, 51961260371, 52157216985, 52352454099, 52546971712, 52740769824,
  52933848435, 53126207544, 53317847151, 53508767256, 53698967858, 53888448957, 54077210552, 54265252643, 54452575230, 54639178312,
  54825061888, 55010225958, 55194670521, 55378395577, 55561401126, 55743687167, 55925253699, 56106100722, 56286228235, 56465636237,
  56644324728, 56822293708, 56999543176, 57176073131, 57351883573, 57526974502, 57701345916, 57874997816, 58047930201, 58220143070,
  58391636423, 58562410260, 58732464580, 58901799383, 59070414668, 59238310436, 59405486686, 59571943417, 59737680630, 59902698324,
  60066996500, 60230575157, 60393434295, 60555573914, 60716994014, 60877694596, 61037675659, 61196937204, 61355479231, 61513301740,
  61670404732, 61826788207, 61982452166, 62137396609, 62291621536, 62445126949, 62597912848, 62749979233, 62901326106, 63051953467,
  63201861318, 63351049659, 63499518491, 63647267816, 63794297635, 63940607948, 64086198757, 64231070064, 64375221869, 64518654174,
  64661366981, 64803360290, 64944634104, 65085188423, 65225023250, 65364138585, 65502534431, 65640210789, 65777167660, 65913405046,
  66048922949, 66183721370, 66317800310, 66451159771, 66583799754, 66715720261, 66846921293, 66977402851, 67107164937, 67236207551,
  67364530694, 67492134367, 67619018571, 67745183306, 67870628573, 67995354371, 68119360701, 68242647563, 68365214956, 68487062880,
  68608191335, 68728600319, 68848289832, 68967259872, 69085510439, 69203041531, 69319853146, 69435945282, 69551317938, 69665971112,
  69779904801, 69893119003, 70005613716, 70117388937, 70228444663, 70338780892, 70448397621, 70557294847, 70665472567, 70772930778,
  70879669476, 70985688659, 71090988323, 71195568465, 71299429082, 71402570170, 71504991726, 71606693747, 71707676229, 71807939170,
  71907482566, 72006306414, 72104410711, 72201795454, 72298460640, 72394406266, 72489632330, 72584138829, 72677925761, 72770993123,
  72863340914, 72954969131, 73045877773, 73136066838, 73225536324, 73314286230, 73402316556, 73489627300, 73576218462, 73662090042,
  73747242039, 73831674454, 73915387287, 73998380539, 74080654210, 74162208302, 74243042816, 74323157754, 74402553118, 74481228911,
  74559185134, 74636421791, 74712938885, 74788736419, 74863814396, 74938172821, 75011811698, 75084731032, 75156930827, 75228411088,
  75299171820, 75369213030, 75438534722, 75507136903, 75575019580, 75642182758, 75708626445, 75774350647, 75839355371, 75903640625,
  75967206416, 76030052752, 76092179640, 76153587089, 76214275106, 76274243699, 76333492876, 76392022645, 76449833015, 76506923993,
  76563295588, 76618947807, 76673880659, 76728094151, 76781588290, 76834363084, 76886418541, 76937754667, 76988371468, 77038268951,
  77087447122, 77135905986, 77183645548, 77230665812, 77276966782, 77322548461, 77367410852, 77411553956, 77454977775, 77497682308,
  77539667554, 77580933511, 77621480176, 77661307544, 77700415610, 77738804366, 77776473804, 77813423914, 77849654683, 77885166098,
  77919958144, 77954030804, 77987384061, 78020017896, 78051932290, 78083127223, 78113602673, 78143358619, 78172395040, 78200711913,
  78228309215, 78255186925, 78281345019, 78306783476, 78331502273, 78355501388, 78378780800, 78401340488, 78423180431, 78444300609,
  78464701003, 78484381594, 78503342364, 78521583296, 78539104375, 78555905585, 78571986912, 78587348344, 78601989868, 78615911474,
  78629113152, 78641594894, 78653356693, 78664398543, 78674720440, 78684322381, 78693204364, 78701366389, 78708808457, 78715530570,
  78721532732, 78726814949, 78731377229, 78735219579, 78738342010, 78740744534, 78742427164, 78743389915, 78743632802, 78743155844,
  78741959059, 78740042468, 78737406093, 78734049957, 78729974085, 78725178502, 78719663235, 78713428313, 78706473766, 78698799623,
  78690405917, 78681292680, 78671459945, 78660907747, 78649636122, 78637645105, 78624934733, 78611505044, 78597356076, 78582487867,
  78566900457, 78550593885, 78533568190, 78515823412, 78497359591, 78478176768, 78458274982, 78437654272, 78416314678, 78394256239,
  78371478993, 78347982978, 78323768231, 78298834789, 78273182686, 78246811957, 78219722635, 78191914751, 78163388335, 78134143415,
  78104180018, 78073498169, 78042097890, 78009979201, 77977142120, 77943586661, 77909312837, 77874320658, 77838610129, 77802181253,
  77765034028, 77727168450, 77688584510, 77649282195, 77609261486, 77568522361, 77527064793, 77484888748, 77441994188, 77398381067,
  77354049335, 77308998934, 77263229799, 77216741858, 77169535030, 77121609228, 77072964354, 77023600303, 76973516958, 76922714193,
  76871191871, 76818949843, 76765987947, 76712306009, 76657903841, 76602781238, 76546937980, 76490373828, 76433088562, 76375081981,
  76316353900, 76256904150, 76196732579, 76135839050, 76074223447, 76011885665, 75948825613, 75885043215, 75820538409, 75755311146,
  75689361391, 75622689122, 75555294329, 75487177014, 75418337190, 75348774883, 75278490128, 75207482972, 75135753473, 75063301696,
  74990127717, 74916231621, 74841613502, 74766273463, 74690211613, 74613428069, 74535922956, 74457696406, 74378748557, 74299079554,
  74218689548, 74137578694, 74055747153, 73973195091, 73889922678, 73805930089, 73721217501, 73635785096, 73549633063, 73462761605,
  73375170924, 73286861226, 73197832716, 73108085600, 73017620084, 72926436374, 72834534676, 72741915199, 72648578151, 72554523738,
  72459752163, 72364263627, 72268058328, 72171136461, 72073498216, 71975143782, 71876073341, 71776287071, 71675785146, 71574567734,
  71472634997, 71369987091, 71266624166, 71162546368, 71057753837, 70952246703, 70846025089, 70739089108, 70631438864, 70523074453,
  70413995959, 70304203457, 70193697010, 70082476669, 69970542474, 69857894453, 69744532620, 69630456976, 69515667509, 69400164194,
  69283946987, 69167015831, 69049370651, 68931011356, 68811937838, 68692149968, 68571647602, 68450430573, 68328498695, 68205851761,
  68082489542, 67958411787, 67833618220, 67708108541, 67581882424, 67454939517, 67327279440, 67198901786, 67069806116, 66939991963,
  66809458826, 66678206171, 66546233429, 66413539994, 66280125222, 66145988427, 66011128883, 65875545818, 65739238416, 65602205811,
  65464447086, 65325961270, 65186747335, 65046804191, 64906130685, 64764725595, 64622587624, 64479715398, 64336107458, 64191762252,
  64046678129, 63900853328, 63754285968, 63606974032, 63458915350, 63310107578, 63160548162, 63010239224, 62859182932, 62707381334,
  62554836317, 62401549813, 62247523718, 62092760611, 61937261710, 61781028842, 61624063796, 61466368324, 61307944141, 61148792924,
  60988916314, 60828315913, 60666993241, 60504949825, 60342187156, 60178706686, 60014509831, 59849597966, 59683972383, 59517634383,
  59350585228, 59182826142, 59014358311, 58845182832, 58675300813, 58504713324, 58333421394, 58161426013, 57988728132, 57815328661,
  57641228471, 57466428338, 57290929052, 57114731362, 56937835975, 56760243557, 56581954732, 56402970757, 56223293404, 56042923039,
  55861860097, 55680104855, 55497657544, 55314518470, 55130687774, 54946165552, 54760952583, 54575048863, 54388454340, 54201168914,
  54013192437, 53824524711, 53635165488, 53445114602, 53254371702, 53062936384, 52870808192, 52677986755, 52484471506, 52290261823,
  52095357172, 51899756814, 51703460396, 51506467207, 51308776323, 51110386758, 50911297463, 50711507324, 50511015321, 50309820203,
  50107920651, 49905315274, 49702002608, 49497981289, 49293249699, 49087806144, 48881648847, 48674776213, 48467186436, 48258877219,
  48049846596, 47840092412, 47629612243, 47418403882, 47206464677, 46993792270, 46780383746, 46566236378, 46351347238, 46135713259,
  45919331277, 45702197964, 45484309823, 45265663237, 45046254437, 44826079493, 44605134324, 44383414630, 44160916115, 43937634089,
  43713563654, 43488699691, 43263036846, 43036569513, 42809291821, 42581197611, 42352280422, 42122533462, 41891949673, 41660521498,
  41428240964, 41195099643, 40961088606, 40726198372, 40490418853, 40253739280, 40016148156, 39777633063, 39538180595, 39297776201,
  39056403984, 38814046459, 38570684183, 38326295313, 38080854939, 37834333363, 37587336139, 37339871189, 37091925134, 36843478989,
  36594540697, 36345107376, 36095269722, 35844853434, 35593938798, 35342522803, 35090602396, 34838174481, 34585235920, 34331783532,
  34077814090, 33823318420, 33568299109, 33312752788, 33056676041, 32800065400, 32542917345, 32285222115, 32026982282, 31768194164,
  31508854036, 31248958090, 30988496004, 30727470337, 30465877125, 30203712312, 29940971790, 29677651384, 29413746851, 29149253874,
  28884161139, 28618471119, 28352179277, 28085280993, 27817771567, 27549646218, 27280987852, 27011864847, 26742095864, 26471690516,
  26200628524, 25928904388, 25656527895, 25383477957, 25109748780, 24835429482, 24560418869, 24284710761, 24008298882, 23731176795,
  23453337944, 23174775651, 22895500214, 22615487471, 22334730300, 22053221385, 21770971280, 21487954306, 21204162673, 20919607088,
  20634260614, 20348172444, 20061295719, 19773602184, 19485082833, 19195728388, 18905529353, 18614496838, 18322599932, 18029828353,
  17736171561, 17441618675, 17146181007, 16849824542, 16552537425, 16254307467, 15955156410, 15655055104, 15353938166, 15051846144,
  14748752566, 14444620317, 14139475256, 13833257223, 13526001642, 13217634117, 12908175850, 12597598049, 12285879892, 11973005468,
  11658950504, 11343689523, 11027203627, 10709469182, 10390461689, 10070157422, 9748524072, 9425557601, 9101202679, 8775427478,
  8448198438, 8119479826, 7789233447, 7457419522, 7123994495, 6788912941, 6452125521, 6113590789, 5773236881, 5431001998,
  5086819113, 4740614703, 4392308079, 4041810815, 3689024351, 3333843125, 2976136043, 2615762141, 2252559315, 1886337981,
  1516875617, 1143900563, 767081040, 385996583, 0]

private def eVec130 : List Nat :=
[0, 4186200, 8368218, 12546012, 16719536, 20888746, 25053600, 29214053, 33370061, 37521581,
  41668570, 45810984, 49948780, 54081914, 58210344, 62334027, 66452920, 70566980, 74676164, 78780430,
  82879735, 86974037, 91063294, 95147463, 99226502, 103300370, 107369024, 111432423, 115490525, 119543289,
  123590672, 127632634, 131669134, 135700129, 139725580, 143745444, 147759683, 151768253, 155771116, 159768230,
  163759554, 167745050, 171724676, 175698392, 179666159, 183627935, 187583683, 191533362, 195476931, 199414353,
  203345588, 207270596, 211189338, 215101775, 219007869, 222907580, 226800870, 230687700, 234568032, 238441828,
  242309049, 246169657, 250023614, 253870882, 257711424, 261545202, 265372178, 269192315, 273005576, 276811923,
  280611319, 284403727, 288189111, 291967434, 295738659, 299502750, 303259670, 307009382, 310751852, 314487043,
  318214919, 321935443, 325648582, 329354298, 333052557, 336743324, 340426562, 344102238, 347770316, 351430761,
  355083538, 358728614, 362365954, 365995523, 369617287, 373231212, 376837264, 380435409, 384025615, 387607846,
  391182070, 394748253, 398306362, 401856364, 405398226, 408931916, 412457400, 415974646, 419483621, 422984294,
  426476632, 429960603, 433436175, 436903317, 440361996, 443812181, 447253841, 450686944, 454111459, 457527356,
  460934603, 464333170, 467723025, 471104139, 474476482, 477840022, 481194729, 484540575, 487877528, 491205560,
  494524640, 497834739, 501135829, 504427879, 507710861, 510984745, 514249503, 517505107, 520751528, 523988737,
  527216706, 530435407, 533644812, 536844894, 540035624, 543216975, 546388920, 549551431, 552704481, 555848043,
  558982090, 562106596, 565221533, 568326876, 571422598, 574508672, 577585074, 580651776, 583708753, 586755979,
  589793429, 592821078, 595838900, 598846870, 601844963, 604833154, 607811419, 610779732, 613738071, 616686410,
  619624725, 622552992, 625471188, 628379288, 631277270, 634165109, 637042782, 639910267, 642767540, 645614578,
  648451359, 651277860, 654094058, 656899931, 659695458, 662480615, 665255382, 668019736, 670773656, 673517120,
  676250107, 678972596, 681684566, 684385996, 687076864, 689757152, 692426837, 695085900, 697734320, 700372078,
  702999154, 705615527, 708221179, 710816089, 713400239, 715973609, 718536180, 721087934, 723628851, 726158913,
  728678101, 731186397, 733683784, 736170242, 738645754, 741110303, 743563870, 746006438, 748437991, 750858510,
  753267978, 755666380, 758053697, 760429914, 762795014, 765148981, 767491798, 769823450, 772143920, 774453193,
  776751254, 779038086, 781313675, 783578006, 785831063, 788072832, 790303297, 792522445, 794730261, 796926730,
  799111839, 801285573, 803447919, 805598863, 807738392, 809866491, 811983148, 814088350, 816182084, 818264336,
  820335095, 822394347, 824442080, 826478283, 828502942, 830516047, 832517584, 834507543, 836485912, 838452680,
  840407835, 842351366, 844283263, 846203514, 848112110, 850009038, 851894290, 853767855, 855629722, 857479883,
  859318326, 861145044, 862960025, 864763260, 866554742, 868334459, 870102405, 871858569, 873602943, 875335519,
  877056288, 878765242, 880462374, 882147674, 883821136, 885482752, 887132515, 888770416, 890396450, 892010608,
  893612884, 895203271, 896781763, 898348353, 899903035, 901445803, 902976650, 904495571, 906002559, 907497610,
  908980718, 910451878, 911911084, 913358331, 914793614, 916216930, 917628272, 919027637, 920415020, 921790417,
  923153824, 924505237, 925844653, 927172067, 928487477, 929790878, 931082268, 932361644, 933629002, 934884341,
  936127656, 937358947, 938578210, 939785443, 940980645, 942163813, 943334945, 944494040, 945641097, 946776113,
  947899089, 949010022, 950108912, 951195757, 952270559, 953333314, 954384025, 955422689, 956449308, 957463881,
  958466408, 959456890, 960435327, 961401720, 962356069, 963298376, 964228641, 965146865, 966053051, 966947199,
  967829310, 968699388, 969557432, 970403447, 971237433, 972059392, 972869329, 973667244, 974453140, 975227021,
  975988889, 976738748, 977476600, 978202449, 978916299, 979618153, 980308015, 980985889, 981651779, 982305689,
  982947623, 983577587, 984195584, 984801619, 985395697, 985977823, 986548002, 987106240, 987652542, 988186912,
  988709358, 989219885, 989718499, 990205205, 990680010, 991142920, 991593943, 992033083, 992460348, 992875745,
  993279281, 993670963, 994050797, 994418792, 994774955, 995119294, 995451815, 995772527, 996081439, 996378557,
  996663891, 996937448, 997199238, 997449268, 997687547, 997914085, 998128890, 998331971, 998523338, 998702999,
  998870965, 999027245, 999171847, 999304784, 999426063, 999535696, 999633692, 999720062, 999794816, 999857964,
  999909517, 999949487, 999977883, 999994717, 1000000000, 999993743, 999975957, 999946655, 999905846, 999853544,
  999789760, 999714506, 999627794, 999529637, 999420046, 999299034, 999166613, 999022797, 998867598, 998701030,
  998523104, 998333835, 998133236, 997921319, 997698100, 997463591, 997217806, 996960760, 996692466, 996412938,
  996122191, 995820240, 995507098, 995182781, 994847303, 994500680, 994142926, 993774056, 993394086, 993003032,
  992600908, 992187731, 991763515, 991328279, 990882036, 990424803, 989956597, 989477434, 988987330, 988486303,
  987974368, 987451542, 986917843, 986373288, 985817893, 985251676, 984674655, 984086846, 983488268, 982878938,
  982258874, 981628094, 980986616, 980334458, 979671639, 978998176, 978314089, 977619395, 976914114, 976198264,
  975471864, 974734933, 973987490, 973229554, 972461145, 971682282, 970892984, 970093271, 969283163, 968462678,
  967631838, 966790662, 965939170, 965077382, 964205318, 963322998, 962430443, 961527674, 960614711, 959691574,
  958758284, 957814862, 956861329, 955897705, 954924012, 953940271, 952946503, 951942729, 950928970, 949905249,
  948871586, 947828002, 946774521, 945711162, 944637948, 943554901, 942462043, 941359395, 940246980, 939124820,
  937992937, 936851352, 935700089, 934539169, 933368616, 932188451, 930998697, 929799377, 928590512, 927372127,
  926144243, 924906884, 923660072, 922403830, 921138181, 919863148, 918578754, 917285023, 915981977, 914669640,
  913348035, 912017187, 910677119, 909327856, 907969423, 906601843, 905225141, 903839342, 902444472, 901040556,
  899627618, 898205684, 896774781, 895334933, 893886167, 892428508, 890961984, 889486619, 888002441, 886509476,
  885007750, 883497291, 881978126, 880450280, 878913782, 877368658, 875814935, 874252642, 872681805, 871102452,
  869514611, 867918308, 866313573, 864700433, 863078915, 861449047, 859810859, 858164377, 856509630, 854846646,
  853175453, 851496080, 849808555, 848112907, 846409163, 844697353, 842977505, 841249647, 839513809, 837770018,
  836018304, 834258695, 832491220, 830715908, 828932787, 827141886, 825343235, 823536861, 821722794, 819901063,
  818071697, 816234724, 814390173, 812538074, 810678454, 808811344, 806936772, 805054767, 803165357, 801268572,
  799364441, 797452992, 795534255, 793608257, 791675029, 789734599, 787786995, 785832247, 783870384, 781901433,
  779925424, 777942386, 775952347, 773955336, 771951381, 769940512, 767922756, 765898143, 763866700, 761828457,
  759783441, 757731682, 755673208, 753608046, 751536225, 749457775, 747372721, 745281094, 743182921, 741078230,
  738967049, 736849406, 734725330, 732594848, 730457988, 728314777, 726165244, 724009416, 721847322, 719678987,
  717504441, 715323711, 713136823, 710943806, 708744687, 706539492, 704328250, 702110988, 699887731, 697658509,
  695423347, 693182272, 690935311, 688682492, 686423840, 684159383, 681889146, 679613175, 677331514, 675044206,
  672751295, 670452824, 668148835, 665839372, 663524475, 661204188, 658878551, 656547606, 654211393, 651869954,
  649523327, 647171553, 644814673, 642452724, 640085746, 637713777, 635336857, 632955023, 630568313, 628176764,
  625780414, 623379299, 620973457, 618562923, 616147734, 613727925, 611303532, 608874591, 606441136, 604003202,
  601560823, 599114034, 596662868, 594207360, 591747543, 589283449, 586815112, 584342564, 581865838, 579384965,
  576899979, 574410910, 571917789, 569420649, 566919519, 564414431, 561905415, 559392502, 556875720, 554355101,
  551830673, 549302465, 546770508, 544234829, 541695458, 539152422, 536605751, 534055471, 531501610, 528944197,
  526383259, 523818822, 521250914, 518679561, 516104789, 513526626, 510945097, 508360228, 505772044, 503180572,
  500585837, 497987863, 495386675, 492782299, 490174758, 487564078, 484950282, 482333394, 479713438, 477090437,
  474464416, 471835397, 469203403, 466568458, 463930583, 461289802, 458646137, 455999610, 453350243, 450698057,
  448043075, 445385318, 442724808, 440061565, 437395611, 434726966, 432055651, 429381687, 426705094, 424025893,
  421344102, 418659743, 415972835, 413283398, 410591450, 407897013, 405200103, 402500741, 399798946, 397094736,
  394388129, 391679145, 388967801, 386254116, 383538107, 380819793, 378099191, 375376319, 372651194, 369923834,
  367194255, 364462475, 361728512, 358992380, 356254098, 353513682, 350773266, 348032850, 345292434, 342552018,
  339811602, 337071186, 334330770, 331590354, 328849938, 326109522, 323369106, 320628690, 317888274, 315147858,
  312407442, 309667026, 306926610, 304186194, 301445778, 298705362, 295964946, 293224530, 290484114, 287743698,
  285003282, 282262866, 279522450, 276782034, 274041618, 271301202, 268560786, 265820370, 263079954, 260339538,
  257599122, 254858706, 252118290, 249377874, 246637458, 243897042, 241156626, 238416210, 235675794, 232935378,
  230194962, 227454546, 224714130, 221973714, 219233298, 216492882, 213752466, 211012050, 208271634, 205531218,
  202790802, 200050386, 197309970, 194569554, 191829138, 189088722, 186348306, 183607890, 180867474, 178127058,
  175386642, 172646226, 169905810, 167165394, 164424978, 161684562, 158944146, 156203730, 153463314, 150722898,
  147982482, 145242066, 142501650, 139761234, 137020818, 134280402, 131539986, 128799570, 126059154, 123318738,
  120578322, 117837906, 115097490, 112357074, 109616658, 106876242, 104135826, 101395410, 98654994, 95914578,
  93174162, 90433746, 87693330, 84952914, 82212498, 79472082, 76731666, 73991250, 71250834, 68510418,
  65770002, 63029586, 60289170, 57548754, 54808338, 52067922, 49327506, 46587089, 43846672, 41106255,
  38365838, 35625421, 32885004, 30144587, 27404170, 24663753, 21923336, 19182919, 16442502, 13702085,
  10961668, 8221251, 5480834, 2740417, 0]

private def u130 : List Nat :=
[0, 336260002, 671800497, 1006621487, 1340722972, 1674104951, 2006767425, 2338710394, 2669933858, 3000437816,
  3330222269, 3659287216, 3987632658, 4315258594, 4642165025, 4968351951, 5293819371, 5618567287, 5942595696, 6265904600,
  6588493998, 6910363891, 7231514278, 7551945160, 7871656536, 8190648408, 8508920773, 8826473633, 9143306987, 9459420836,
  9774815179, 10089490017, 10403445349, 10716681177, 11029197498, 11340994314, 11652071625, 11962429430, 12272067730, 12580986525,
  12889185814, 13196665599, 13503425878, 13809466652, 14114787921, 14419389684, 14723271942, 15026434695, 15328877943, 15630601686,
  15931605925, 16231890659, 16531455888, 16830301612, 17128427831, 17425834546, 17722521756, 18018489461, 18313737663, 18608266359,
  18902075551, 19195165238, 19487535421, 19779186099, 20070117273, 20360328943, 20649821108, 20938593770, 21226646927, 21513980580,
  21800594729, 22086489374, 22371664514, 22656120150, 22939856282, 23222872910, 23505170035, 23786747655, 24067605771, 24347744383,
  24627163491, 24905863095, 25183843195, 25461103790, 25737644881, 26013466469, 26288568552, 26562951131, 26836614205, 27109557775,
  27381781841, 27653286402, 27924071459, 28194137011, 28463483060, 28732109603, 29000016641, 29267204175, 29533672204, 29799420728,
  30064449747, 30328759261, 30592349269, 30855219773, 31117370771, 31378802263, 31639514250, 31899506731, 32158779706, 32417333175,
  32675167138, 32932281595, 33188676547, 33444351992, 33699307931, 33953544363, 34207061289, 34459858708, 34711936620, 34963295025,
  35213933923, 35463853315, 35713053200, 35961533577, 36209294447, 36456335810, 36702657666, 36948260014, 37193142855, 37437306188,
  37680750014, 37923474332, 38165479144, 38406764447, 38647330243, 38887176531, 39126303312, 39364710585, 39602398351, 39839366610,
  40075615361, 40311144605, 40545954343, 40780044573, 41013415296, 41246066512, 41477998221, 41709210423, 41939703119, 42169476308,
  42398529991, 42626864168, 42854478839, 43081374006, 43307549666, 43533005821, 43757742471, 43981759616, 44205057257, 44427635394,
  44649494027, 44870633156, 45091052781, 45310752903, 45529733523, 45747994639, 45965536253, 46182358365, 46398460975, 46613844083,
  46828507690, 47042451796, 47255676401, 47468181505, 47679967109, 47891033213, 48101379816, 48311006919, 48519914523, 48728102627,
  48935571231, 49142320336, 49348349942, 49553660049, 49758250657, 49962121765, 50165273374, 50367705485, 50569418096, 50770411208,
  50970684821, 51170238934, 51369073548, 51567188662, 51764584277, 51961260392, 52157217006, 52352454120, 52546971733, 52740769846,
  52933848457, 53126207566, 53317847173, 53508767278, 53698967880, 53888448979, 54077210574, 54265252665, 54452575252, 54639178334,
  54825061910, 55010225980, 55194670544, 55378395600, 55561401149, 55743687190, 55925253722, 56106100745, 56286228258, 56465636260,
  56644324751, 56822293731, 56999543199, 57176073154, 57351883596, 57526974525, 57701345940, 57874997840, 58047930225, 58220143094,
  58391636447, 58562410284, 58732464604, 58901799407, 59070414692, 59238310460, 59405486710, 59571943441, 59737680654, 59902698348,
  60066996524, 60230575182, 60393434320, 60555573939, 60716994039, 60877694621, 61037675684, 61196937229, 61355479256, 61513301765,
  61670404757, 61826788232, 61982452191, 62137396634, 62291621561, 62445126974, 62597912873, 62749979259, 62901326132, 63051953493,
  63201861344, 63351049685, 63499518517, 63647267842, 63794297661, 63940607974, 64086198783, 64231070090, 64375221895, 64518654200,
  64661367007, 64803360316, 64944634130, 65085188449, 65225023276, 65364138612, 65502534458, 65640210816, 65777167687, 65913405073,
  66048922976, 66183721397, 66317800337, 66451159798, 66583799781, 66715720288, 66846921320, 66977402878, 67107164964, 67236207578,
  67364530721, 67492134394, 67619018598, 67745183333, 67870628600, 67995354399, 68119360729, 68242647591, 68365214984, 68487062908,
  68608191363, 68728600347, 68848289860, 68967259900, 69085510467, 69203041559, 69319853174, 69435945310, 69551317966, 69665971140,
  69779904829, 69893119031, 70005613744, 70117388965, 70228444691, 70338780920, 70448397649, 70557294875, 70665472596, 70772930807,
  70879669505, 70985688688, 71090988352, 71195568494, 71299429111, 71402570199, 71504991755, 71606693776, 71707676258, 71807939199,
  71907482595, 72006306443, 72104410740, 72201795483, 72298460669, 72394406295, 72489632359, 72584138858, 72677925790, 72770993152,
  72863340943, 72954969160, 73045877802, 73136066867, 73225536353, 73314286259, 73402316585, 73489627329, 73576218491, 73662090072,
  73747242069, 73831674484, 73915387317, 73998380569, 74080654240, 74162208332, 74243042846, 74323157784, 74402553148, 74481228941,
  74559185164, 74636421821, 74712938915, 74788736449, 74863814426, 74938172851, 75011811728, 75084731062, 75156930857, 75228411118,
  75299171850, 75369213060, 75438534752, 75507136933, 75575019610, 75642182788, 75708626475, 75774350677, 75839355401, 75903640655,
  75967206446, 76030052782, 76092179670, 76153587119, 76214275136, 76274243729, 76333492906, 76392022675, 76449833045, 76506924023,
  76563295618, 76618947837, 76673880689, 76728094181, 76781588320, 76834363114, 76886418571, 76937754697, 76988371498, 77038268981,
  77087447152, 77135906016, 77183645578, 77230665842, 77276966812, 77322548491, 77367410882, 77411553986, 77454977805, 77497682338,
  77539667584, 77580933541, 77621480206, 77661307574, 77700415640, 77738804396, 77776473834, 77813423944, 77849654713, 77885166128,
  77919958174, 77954030834, 77987384091, 78020017926, 78051932320, 78083127253, 78113602703, 78143358649, 78172395070, 78200711943,
  78228309245, 78255186955, 78281345049, 78306783506, 78331502303, 78355501418, 78378780830, 78401340518, 78423180461, 78444300639,
  78464701033, 78484381624, 78503342394, 78521583326, 78539104405, 78555905615, 78571986942, 78587348374, 78601989898, 78615911504,
  78629113182, 78641594924, 78653356723, 78664398573, 78674720470, 78684322411, 78693204394, 78701366419, 78708808487, 78715530600,
  78721532762, 78726814979, 78731377259, 78735219609, 78738342040, 78740744564, 78742427194, 78743389945, 78743632832, 78743155874,
  78741959089, 78740042498, 78737406123, 78734049987, 78729974115, 78725178532, 78719663265, 78713428343, 78706473796, 78698799653,
  78690405947, 78681292710, 78671459975, 78660907777, 78649636152, 78637645135, 78624934763, 78611505074, 78597356106, 78582487897,
  78566900487, 78550593915, 78533568220, 78515823442, 78497359621, 78478176798, 78458275012, 78437654302, 78416314708, 78394256269,
  78371479023, 78347983008, 78323768260, 78298834818, 78273182715, 78246811986, 78219722664, 78191914780, 78163388364, 78134143444,
  78104180047, 78073498198, 78042097919, 78009979230, 77977142149, 77943586690, 77909312866, 77874320687, 77838610158, 77802181282,
  77765034057, 77727168479, 77688584539, 77649282224, 77609261515, 77568522390, 77527064822, 77484888777, 77441994217, 77398381096,
  77354049364, 77308998963, 77263229828, 77216741887, 77169535059, 77121609256, 77072964382, 77023600331, 76973516986, 76922714221,
  76871191899, 76818949871, 76765987975, 76712306037, 76657903869, 76602781266, 76546938008, 76490373856, 76433088590, 76375082009,
  76316353928, 76256904178, 76196732607, 76135839078, 76074223475, 76011885693, 75948825641, 75885043243, 75820538437, 75755311174,
  75689361418, 75622689149, 75555294356, 75487177041, 75418337217, 75348774910, 75278490155, 75207482999, 75135753500, 75063301723,
  74990127744, 74916231648, 74841613529, 74766273490, 74690211640, 74613428096, 74535922983, 74457696433, 74378748584, 74299079581,
  74218689575, 74137578721, 74055747179, 73973195117, 73889922704, 73805930115, 73721217527, 73635785122, 73549633089, 73462761631,
  73375170950, 73286861252, 73197832742, 73108085626, 73017620110, 72926436400, 72834534702, 72741915225, 72648578177, 72554523764,
  72459752189, 72364263653, 72268058353, 72171136486, 72073498241, 71975143807, 71876073366, 71776287096, 71675785171, 71574567759,
  71472635022, 71369987116, 71266624191, 71162546393, 71057753862, 70952246728, 70846025114, 70739089133, 70631438889, 70523074478,
  70413995983, 70304203481, 70193697034, 70082476693, 69970542498, 69857894477, 69744532644, 69630457000, 69515667533, 69400164218,
  69283947011, 69167015855, 69049370675, 68931011380, 68811937862, 68692149992, 68571647626, 68450430596, 68328498718, 68205851784,
  68082489565, 67958411810, 67833618243, 67708108564, 67581882447, 67454939540, 67327279463, 67198901809, 67069806139, 66939991986,
  66809458849, 66678206194, 66546233452, 66413540016, 66280125244, 66145988449, 66011128905, 65875545840, 65739238438, 65602205833,
  65464447108, 65325961292, 65186747357, 65046804213, 64906130707, 64764725617, 64622587646, 64479715420, 64336107479, 64191762273,
  64046678150, 63900853349, 63754285989, 63606974053, 63458915371, 63310107599, 63160548183, 63010239245, 62859182953, 62707381355,
  62554836338, 62401549834, 62247523739, 62092760631, 61937261730, 61781028862, 61624063816, 61466368344, 61307944161, 61148792944,
  60988916334, 60828315933, 60666993261, 60504949845, 60342187176, 60178706706, 60014509851, 59849597985, 59683972402, 59517634402,
  59350585247, 59182826161, 59014358330, 58845182851, 58675300832, 58504713343, 58333421413, 58161426032, 57988728151, 57815328680,
  57641228490, 57466428356, 57290929070, 57114731380, 56937835993, 56760243575, 56581954750, 56402970775, 56223293422, 56042923057,
  55861860115, 55680104873, 55497657562, 55314518488, 55130687792, 54946165569, 54760952600, 54575048880, 54388454357, 54201168931,
  54013192454, 53824524728, 53635165505, 53445114619, 53254371719, 53062936401, 52870808209, 52677986772, 52484471522, 52290261839,
  52095357188, 51899756830, 51703460412, 51506467223, 51308776339, 51110386774, 50911297479, 50711507340, 50511015337, 50309820219,
  50107920667, 49905315289, 49702002623, 49497981304, 49293249714, 49087806159, 48881648862, 48674776228, 48467186451, 48258877234,
  48049846611, 47840092427, 47629612258, 47418403896, 47206464691, 46993792284, 46780383760, 46566236392, 46351347252, 46135713273,
  45919331291, 45702197978, 45484309837, 45265663251, 45046254451, 44826079507, 44605134337, 44383414643, 44160916128, 43937634102,
  43713563667, 43488699704, 43263036859, 43036569526, 42809291834, 42581197624, 42352280435, 42122533475, 41891949685, 41660521510,
  41428240976, 41195099655, 40961088618, 40726198384, 40490418865, 40253739292, 40016148168, 39777633075, 39538180607, 39297776213,
  39056403996, 38814046470, 38570684194, 38326295324, 38080854950, 37834333374, 37587336150, 37339871200, 37091925145, 36843479000,
  36594540708, 36345107387, 36095269733, 35844853444, 35593938808, 35342522813, 35090602406, 34838174491, 34585235930, 34331783542,
  34077814100, 33823318430, 33568299119, 33312752798, 33056676051, 32800065409, 32542917354, 32285222124, 32026982291, 31768194173,
  31508854045, 31248958099, 30988496013, 30727470346, 30465877134, 30203712321, 29940971799, 29677651392, 29413746859, 29149253882,
  28884161147, 28618471127, 28352179285, 28085281001, 27817771575, 27549646226, 27280987860, 27011864855, 26742095872, 26471690523,
  26200628531, 25928904395, 25656527902, 25383477964, 25109748787, 24835429489, 24560418876, 24284710768, 24008298889, 23731176802,
  23453337951, 23174775658, 22895500220, 22615487477, 22334730306, 22053221391, 21770971286, 21487954312, 21204162679, 20919607094,
  20634260620, 20348172450, 20061295725, 19773602190, 19485082838, 19195728393, 18905529358, 18614496843, 18322599937, 18029828358,
  17736171566, 17441618680, 17146181012, 16849824547, 16552537430, 16254307472, 15955156414, 15655055108, 15353938170, 15051846148,
  14748752570, 14444620321, 14139475260, 13833257227, 13526001646, 13217634121, 12908175854, 12597598053, 12285879895, 11973005471,
  11658950507, 11343689526, 11027203630, 10709469185, 10390461692, 10070157425, 9748524075, 9425557604, 9101202682, 8775427481,
  8448198440, 8119479828, 7789233449, 7457419524, 7123994497, 6788912943, 6452125523, 6113590791, 5773236883, 5431002000,
  5086819115, 4740614705, 4392308080, 4041810816, 3689024352, 3333843126, 2976136044, 2615762142, 2252559316, 1886337982,
  1516875618, 1143900564, 767081041, 385996584, 0]

private def c170_m0 : List Nat :=
[0, 285655756, 570706461, 855152051, 1138992461, 1422227628, 1704857488, 1986881978, 2268301034, 2549114594,
  2829322594, 3108924972, 3387921665, 3666312611, 3944097748, 4221277014, 4497850347, 4773817686, 5049178969, 5323934135,
  5598083124, 5871625874, 6144562325, 6416892417, 6688616090, 6959733284, 7230243940, 7500147997, 7769445397, 8038136081,
  8306219990, 8573697065, 8840567248, 9106830481, 9372486706, 9637535865, 9901977901, 10165812757, 10429040375, 10691660699,
  10953673672, 11215079238, 11475877341, 11736067924, 11995650933, 12254626311, 12512994004, 12770753956, 13027906113, 13284450420,
  13540386823, 13795715268, 14050435702, 14304548070, 14558052319, 14810948396, 15063236248, 15314915823, 15565987068, 15816449930,
  16066304358, 16315550300, 16564187705, 16812216521, 17059636697, 17306448182, 17552650926, 17798244878, 18043229988, 18287606206,
  18531373483, 18774531768, 19017081013, 19259021168, 19500352185, 19741074015, 19981186609, 20220689919, 20459583897, 20697868495,
  20935543666, 21172609362, 21409065536, 21644912140, 21880149128, 22114776453, 22348794069, 22582201929, 22814999987, 23047188197,
  23278766513, 23509734890, 23740093282, 23969841643, 24198979928, 24427508092, 24655426090, 24882733878, 25109431410, 25335518642,
  25560995530, 25785862029, 26010118095, 26233763684, 26456798752, 26679223255, 26901037150, 27122240393, 27342832941, 27562814750,
  27782185778, 28000945982, 28219095318, 28436633744, 28653561218, 28869877697, 29085583139, 29300677502, 29515160744, 29729032824,
  29942293699, 30154943329, 30366981672, 30578408687, 30789224333, 30999428569, 31209021355, 31418002651, 31626372416, 31834130610,
  32041277194, 32247812128, 32453735372, 32659046887, 32863746635, 33067834577, 33271310674, 33474174888, 33676427180, 33878067513,
  34079095850, 34279512153, 34479316384, 34678508507, 34877088486, 35075056284, 35272411865, 35469155193, 35665286232, 35860804948,
  36055711305, 36250005268, 36443686804, 36636755878, 36829212456, 37021056504, 37212287990, 37402906880, 37592913142, 37782306743,
  37971087652, 38159255836, 38346811265, 38533753907, 38720083732, 38905800709, 39090904808, 39275395999, 39459274254, 39642539543,
  39825191837, 40007231108, 40188657328, 40369470470, 40549670506, 40729257409, 40908231153, 41086591712, 41264339059, 41441473170,
  41617994019, 41793901581, 41969195832, 42143876748, 42317944306, 42491398482, 42664239253, 42836466597, 43008080491, 43179080914,
  43349467845, 43519241262, 43688401144, 43856947472, 44024880225, 44192199384, 44358904929, 44524996842, 44690475104, 44855339697,
  45019590603, 45183227804, 45346251283, 45508661024, 45670457010, 45831639225, 45992207653, 46152162279, 46311503087, 46470230062,
  46628343190, 46785842457, 46942727848, 47098999350, 47254656950, 47409700634, 47564130389, 47717946203, 47871148063, 48023735957,
  48175709873, 48327069799, 48477815723, 48627947634, 48777465521, 48926369373, 49074659180, 49222334930, 49369396613, 49515844218,
  49661677735, 49806897153, 49951502463, 50095493654, 50238870716, 50381633639, 50523782412, 50665317026, 50806237470, 50946543734,
  51086235808, 51225313682, 51363777345, 51501626786, 51638861994, 51775482958, 51911489667, 52046882110, 52181660274, 52315824148,
  52449373719, 52582308974, 52714629900, 52846336483, 52977428708, 53107906561, 53237770027, 53367019090, 53495653733, 53623673939,
  53751079690, 53877870967, 54004047752, 54129610025, 54254557768, 54378890960, 54502609582, 54625713613, 54748203033, 54870077822,
  54991337960, 55111983426, 55232014200, 55351430262, 55470231592, 55588418170, 55705989976, 55822946991, 55939289196, 56055016573,
  56170129103, 56284626767, 56398509549, 56511777431, 56624430396, 56736468429, 56847891513, 56958699634, 57068892777, 57178470929,
  57287434076, 57395782206, 57503515307, 57610633367, 57717136377, 57823024326, 57928297206, 58032955008, 58136997726, 58240425352,
  58343237881, 58445435308, 58547017629, 58647984840, 58748336940, 58848073926, 58947195799, 59045702558, 59143594205, 59240870742,
  59337532171, 59433578497, 59529009725, 59623825860, 59718026909, 59811612880, 59904583781, 59996939622, 60088680413, 60179806165,
  60270316891, 60360212604, 60449493317, 60538159046, 60626209807, 60713645617, 60800466493, 60886672454, 60972263519, 61057239708,
  61141601043, 61225347545, 61308479238, 61390996145, 61472898290, 61554185699, 61634858397, 61714916412, 61794359771, 61873188502,
  61951402634, 62029002197, 62105987221, 62182357737, 62258113777, 62333255374, 62407782560, 62481695369, 62554993836, 62627677995,
  62699747881, 62771203530, 62842044979, 62912272264, 62981885422, 63050884490, 63119269506, 63187040508, 63254197535, 63320740624,
  63386669815, 63451985146, 63516686656, 63580774384, 63644248369, 63707108650, 63769355265, 63830988254, 63892007655, 63952413506,
  64012205846, 64071384713, 64129950144, 64187902176, 64245240845, 64301966188, 64358078241, 64413577038, 64468462614, 64522735002,
  64576394235, 64629440345, 64681873363, 64733693319, 64784900242, 64835494159, 64885475097, 64934843081, 64983598135, 65031740281,
  65079269540, 65126185932, 65172489474, 65218180183, 65263258072, 65307723153, 65351575436, 65394814929, 65437441637, 65479455564,
  65520856710, 65561645074, 65601820651, 65641383433, 65680333410, 65718670569, 65756394893, 65793506362, 65830004952, 65865890637,
  65901163384, 65935823159, 65969869923, 66003303632, 66036124237, 66068331685, 66099925918, 66130906872, 66161274479, 66191028663,
  66220169343, 66248696431, 66276609833, 66303909447, 66330595164, 66356666866, 66382124426, 66406967708, 66431196586, 66454810942,
  66477810669, 66500195674, 66521965871, 66543121183, 66563661541, 66583586885, 66602897162, 66621592327, 66639672342, 66657137178,
  66673986813, 66690221232, 66705840426, 66720844394, 66735233142, 66749006681, 66762165030, 66774708214, 66786636263, 66797949214,
  66808647110, 66818729998, 66828197932, 66837050973, 66845289186, 66852912641, 66859921414, 66866315584, 66872095237, 66877260461,
  66881811350, 66885748002, 66889070518, 66891779004, 66893873570, 66895354328, 66896221395, 66896474892, 66896114941, 66895141670,
  66893555209, 66891355690, 66888543248, 66885118021, 66881080152, 66876429783, 66871167060, 66865292129, 66858805139, 66851706242,
  66843995590, 66835673337, 66826739638, 66817194651, 66807038533, 66796271443, 66784893541, 66772904988, 66760305945, 66747096574,
  66733277036, 66718847494, 66703808110, 66688159046, 66671900464, 66655032525, 66637555391, 66619469222, 66600774177, 66581470415,
  66561558094, 66541037371, 66519908400, 66498171335, 66475826328, 66452873530, 66429313088, 66405145149, 66380369860, 66354987372,
  66328997831, 66302401382, 66275198166, 66247388321, 66218971980, 66189949274, 66160320329, 66130085271, 66099244220, 66067797293,
  66035744601, 66003086250, 65969822342, 65935952974, 65901478236, 65866398214, 65830712988, 65794422631, 65757527212, 65720026792,
  65681921427, 65643211165, 65603896049, 65563976114, 65523451391, 65482321902, 65440587661, 65398248675, 65355304940, 65311756447,
  65267603176, 65222845099, 65177482179, 65131514368, 65084941609, 65037763836, 64989980972, 64941592928, 64892599607, 64843000899,
  64792796683, 64741986826, 64690571182, 64638549593, 64585921888, 64532687882, 64478847377, 64424400159, 64369346002, 64313684663,
  64257415884, 64200539391, 64143054893, 64084962082, 64026260632, 63966950199, 63907030419, 63846500910, 63785361269, 63723611072,
  63661249874, 63598277206, 63534692576, 63470495467, 63405685337, 63340261616, 63274223708, 63207570986, 63140302793, 63072418442,
  63003917210, 62934798340, 62865061037, 62794704468, 62723727757, 62652129985, 62579910185, 62507067339, 62433600377, 62359508170,
  62284789525, 62209443180, 62133467798, 62056861957, 61979624140, 61901752722, 61823245945, 61744105265, 61664332119, 61583928289,
  61502895705, 61421235731, 61338949713, 61256038952, 61172504756, 61088348415, 61003571200, 60918174364, 60832159114, 60745526665,
  60658278214, 60570414938, 60481937997, 60392848504, 60303147528, 60212836171, 60121915573, 60030386744, 59938250649, 59845508344,
  59752160839, 59658209152, 59563654423, 59468497575, 59372739483, 59276381033, 59179423147, 59081866672, 58983712435, 58884961244,
  58785613886, 58685671131, 58585133757, 58484002525, 58382278144, 58279961303, 58177052704, 58073553028, 57969462998, 57864783255,
  57759514325, 57653656776, 57547211156, 57440178544, 57332558988, 57224353006, 57115561097, 57006183738, 56896221386, 56785674475,
  56674543420, 56562828613, 56450530390, 56337649100, 56224185071, 56110138609, 55995509997, 55880299495, 55764507305, 55648133644,
  55531178704, 55413642654, 55295525641, 55176827750, 55057549080, 54937689707, 54817249681, 54696229029, 54574627753, 54452445830,
  54329683211, 54206339781, 54082415441, 53957910065, 53832823500, 53707155568, 53580906063, 53454075267, 53326663864, 53198671466,
  53070097745, 52940942255, 52811204520, 52680884124, 52549980530, 52418493171, 52286422005, 52153766397, 52020525679, 51886699150,
  51752286074, 51617285682, 51481697170, 51345519799, 51208752693, 51071394937, 50933445581, 50794903741, 50655768387, 50516038451,
  50375712932, 50234790677, 50093270829, 49951152262, 49808433688, 49665113775, 49521191144, 49376664367, 49231532091, 49085792789,
  48939444882, 48792486738, 48644916671, 48496733072, 48347934139, 48198518013, 48048482774, 47897826639, 47746547667, 47594643541,
  47442112197, 47288951428, 47135158820, 46980732127, 46825668761, 46669966358, 46513622129, 46356633428, 46198997453, 46040711297,
  45881771976, 45722176381, 45561921270, 45401003310, 45239419047, 45077164905, 44914237187, 44750632029, 44586345565, 44421373625,
  44255711878, 44089355819, 43922300760, 43754541814, 43586073890, 43416891669, 43246989596, 43076361857, 42905002429, 42732904900,
  42560062531, 42386468229, 42212114506, 42036993445, 41861096652, 41684415201, 41506939596, 41328659623, 41149564294, 40969641729,
  40788878995, 40607261919, 40424774801, 40241400060, 40057117703, 39871903668, 39686301832, 39500310455, 39313989376, 39127365841,
  38940345429, 38752926337, 38565102476, 38376876271, 38188245863, 37999209372, 37809764897, 37619906131, 37429635525, 37238951118,
  37047850929, 36856332956, 36664390653, 36472017391, 36279220212, 36086006243, 35892354873, 35698259243, 35503735901, 35308777954,
  35113387942, 34917587555, 34721341017, 34524641183, 34327490546, 34129896533, 33931846940, 33733339336, 33534371252, 33334940211,
  33135043693, 32934684253, 32733859342, 32532561206, 32330787189, 32128539879, 31925816587, 31722625233, 31518952436, 31314779208,
  31110113489, 30904952394, 30699386617, 30493241854, 30286598388, 30079453205, 29871803248, 29663645420, 29454976579, 29245793540,
  29036093073, 28825866001, 28615114907, 28403836420, 28192027119, 27979683534, 27766802141, 27553373175, 27339399204, 27124876543,
  26909801463, 26694170152, 26477972283, 26261210412, 26043880570, 25825978698, 25607500683, 25388442345, 25168799436, 24948567636,
  24727735626, 24506305874, 24284273837, 24061634891, 23838384331, 23614517370, 23390116910, 23165251322, 22939739263, 22713590339,
  22486784266, 22259315537, 22031193933, 21802398360, 21572923018, 21342857017, 21112099157, 20880643252, 20648483017, 20415612008,
  20182023662, 19947711294, 19712685193, 19476921189, 19240412152, 19003150757, 18765147550, 18526376841, 18286830831, 18046520219,
  17805418057, 17563573527, 17320939760, 17077488489, 16833210698, 16588097097, 16342138177, 16095345036, 15847686750, 15599153024,
  15349733303, 15099416693, 14848214490, 14596092664, 14343039343, 14089042322, 13834123325, 13578253183, 13321366495, 13063503789,
  12804638571, 12544733706, 12283815029, 12021822357, 11758791089, 11494646803, 11229410673, 10963053878, 10695555565, 10426899792,
  10157062251, 9886017428, 9613746389, 9340225458, 9065430092, 8789336520, 8511912383, 8233153591, 7953004756, 7671433988,
  7388407663, 7103889975, 6817842652, 6530225829, 6240995858, 5950107211, 5657510436, 5363163961, 5066995782, 4768943943,
  4468941236, 4166913935, 3862781114, 3556454072, 3247833923, 2936814715, 2623264876, 2307042845, 1987985751, 1665902986,
  1340570596, 1011714772, 679000155, 341999116, 0]

private def c170_out : List Nat :=
[0, 281627842, 562655907, 843084171, 1122912609, 1402141198, 1680769913, 1958798731, 2236227628, 2513056580,
  2789285564, 3064914556, 3339943533, 3614372472, 3888201349, 4161430141, 4434058825, 4706087378, 4977515777, 5248343999,
  5518572021, 5788199821, 6057227376, 6325654664, 6593481662, 6860708348, 7127334699, 7393360694, 7658786310, 7923611526,
  8187836319, 8451460668, 8714484551, 8976907947, 9238730834, 9499953191, 9760574997, 10020596230, 10280016869, 10538836894,
  10797056283, 11054675016, 11311693072, 11568110431, 11823927072, 12079142974, 12333758118, 12587772483, 12841186050, 13093998798,
  13346210707, 13597821758, 13848831931, 14099241207, 14349049566, 14598256989, 14846863457, 15094868950, 15342273450, 15589076938,
  15835279394, 16080880800, 16325881138, 16570280389, 16814078534, 17057275556, 17299871436, 17541866156, 17783259697, 18024052042,
  18264243173, 18503833072, 18742821722, 18981209105, 19218995203, 19456179999, 19692763476, 19928745616, 20164126402, 20398905817,
  20633083844, 20866660465, 21099635664, 21332009424, 21563781728, 21794952559, 22025521901, 22255489736, 22484856048, 22713620821,
  22941784037, 23169345680, 23396305734, 23622664182, 23848421007, 24073576193, 24298129723, 24522081580, 24745431748, 24968180211,
  25190326952, 25411871954, 25632815201, 25853156676, 26072896363, 26292034245, 26510570306, 26728504529, 26945836897, 27162567394,
  27378696003, 27594222708, 27809147492, 28023470339, 28237191232, 28450310155, 28662827091, 28874742023, 29086054935, 29296765811,
  29506874634, 29716381388, 29925286056, 30133588622, 30341289070, 30548387383, 30754883546, 30960777542, 31166069355, 31370758968,
  31574846366, 31778331533, 31981214453, 32183495110, 32385173488, 32586249571, 32786723344, 32986594791, 33185863897, 33384530647,
  33582595025, 33780057016, 33976916605, 34173173777, 34368828518, 34563880812, 34758330645, 34952178002, 35145422870, 35338065233,
  35530105078, 35721542391, 35912377158, 36102609365, 36292238999, 36481266047, 36669690495, 36857512330, 37044731540, 37231348111,
  37417362032, 37602773290, 37787581872, 37971787767, 38155390963, 38338391448, 38520789211, 38702584241, 38883776526, 39064366056,
  39244352820, 39423736808, 39602518009, 39780696414, 39958272012, 40135244794, 40311614751, 40487381874, 40662546153, 40837107580,
  41011066147, 41184421845, 41357174666, 41529324602, 41700871646, 41871815790, 42042157027, 42211895350, 42381030753, 42549563229,
  42717492771, 42884819374, 43051543032, 43217663739, 43383181490, 43548096280, 43712408104, 43876116957, 44039222834, 44201725732,
  44363625646, 44524922572, 44685616506, 44845707445, 45005195386, 45164080325, 45322362260, 45480041188, 45637117106, 45793590011,
  45949459902, 46104726776, 46259390631, 46413451466, 46566909278, 46719764066, 46872015829, 47023664565, 47174710273, 47325152952,
  47474992601, 47624229218, 47772862803, 47920893355, 48068320872, 48215145354, 48361366801, 48506985211, 48652000583, 48796412917,
  48940222212, 49083428466, 49226031679, 49368031850, 49509428977, 49650223059, 49790414095, 49930002082, 50068987020, 50207368906,
  50345147738, 50482323513, 50618896229, 50754865882, 50890232470, 51024995989, 51159156434, 51292713802, 51425668087, 51558019284,
  51689767388, 51820912392, 51951454290, 52081393074, 52210728736, 52339461267, 52467590658, 52595116899, 52722039978, 52848359884,
  52974076605, 53099190127, 53223700437, 53347607521, 53470911364, 53593611951, 53715709267, 53837203296, 53958094022, 54078381429,
  54198065501, 54317146222, 54435623575, 54553497543, 54670768110, 54787435259, 54903498974, 55018959239, 55133816038, 55248069354,
  55361719172, 55474765477, 55587208253, 55699047485, 55810283159, 55920915260, 56030943775, 56140368690, 56249189993, 56357407671,
  56465021712, 56572032104, 56678438837, 56784241901, 56889441285, 56994036981, 57098028980, 57201417274, 57304201856, 57406382719,
  57507959858, 57608933267, 57709302941, 57809068877, 57908231072, 58006789523, 58104744229, 58202095189, 58298842403, 58394985872,
  58490525597, 58585461580, 58679793825, 58773522335, 58866647115, 58959168170, 59051085507, 59142399132, 59233109053, 59323215279,
  59412717819, 59501616683, 59589911882, 59677603428, 59764691333, 59851175610, 59937056273, 60022333337, 60107006818, 60191076732,
  60274543095, 60357405925, 60439665241, 60521321061, 60602373405, 60682822294, 60762667748, 60841909789, 60920548440, 60998583723,
  61076015661, 61152844279, 61229069601, 61304691653, 61379710460, 61454126049, 61527938446, 61601147679, 61673753775, 61745756762,
  61817156669, 61887953525, 61958147359, 62027738201, 62096726080, 62165111026, 62232893070, 62300072242, 62366648573, 62432622093,
  62497992833, 62562760823, 62626926095, 62690488679, 62753448605, 62815805904, 62877560606, 62938712742, 62999262341, 63059209432,
  63118554045, 63177296208, 63235435950, 63292973298, 63349908280, 63406240922, 63461971250, 63517099289, 63571625063, 63625548596,
  63678869911, 63731589029, 63783705971, 63835220756, 63886133403, 63936443929, 63986152349, 64035258679, 64083762931, 64131665116,
  64178965244, 64225663324, 64271759361, 64317253360, 64362145324, 64406435253, 64450123145, 64493208997, 64535692802, 64577574551,
  64618854233, 64659531834, 64699607338, 64739080724, 64777951970, 64816221050, 64853887934, 64890952590, 64927414981, 64963275068,
  64998532806, 65033188147, 65067241039, 65100691425, 65133539243, 65165784427, 65197426905, 65228466600, 65258903430, 65288737306,
  65317968132, 65346595808, 65374620225, 65402041267, 65428858811, 65455072725, 65480682868, 65505689090, 65530091250, 65553889215,
  65577082865, 65599672090, 65621656790, 65643036873, 65663812254, 65683982856, 65703548611, 65722509458, 65740865344, 65758616223,
  65775762056, 65792302811, 65808238463, 65823568994, 65838294392, 65852414652, 65865929774, 65878839766, 65891144641, 65902844418,
  65913939121, 65924428780, 65934313430, 65943593114, 65952267878, 65960337774, 65967802859, 65974663194, 65980918844, 65986569880,
  65991616376, 65996058410, 65999896064, 66003129424, 66005758580, 66007783626, 66009204658, 66010021776, 66010235084, 66009844688,
  66008850699, 66007253228, 66005052390, 66002248302, 65998841086, 65994830864, 65990217761, 65985001902, 65979183415, 65972762431,
  65965739080, 65958113496, 65949885813, 65941056166, 65931624692, 65921591528, 65910956813, 65899720685, 65887883285, 65875444751,
  65862405224, 65848764845, 65834523753, 65819682089, 65804239992, 65788197602, 65771555057, 65754312496, 65736470056, 65718027874,
  65698986084, 65679344821, 65659104218, 65638264406, 65616825513, 65594787668, 65572150996, 65548915621, 65525081667, 65500649262,
  65475618530, 65449989593, 65423762569, 65396937573, 65369514715, 65341494103, 65312875841, 65283660030, 65253846769, 65223436150,
  65192428262, 65160823189, 65128621008, 65095821793, 65062425612, 65028432527, 64993842594, 64958655865, 64922872384, 64886492189,
  64849515313, 64811941781, 64773771611, 64735004817, 64695641406, 64655681376, 64615124718, 64573971415, 64532221441, 64489874762,
  64446931336, 64403391112, 64359254028, 64314520013, 64269188988, 64223260862, 64176735535, 64129612896, 64081892823, 64033575183,
  63984659832, 63935146613, 63885035358, 63834325884, 63783017998, 63731111490, 63678606140, 63625501711, 63571797953, 63517494600,
  63462591370, 63407087966, 63350984075, 63294279364, 63236973485, 63179066070, 63120556733, 63061445068, 63001730648, 62941413027,
  62880491735, 62818966282, 62756836152, 62694100805, 62630759676, 62566812172, 62502257674, 62437095532, 62371325066, 62304945565,
  62237956285, 62170356445, 62102145228, 62033321777, 61963885193, 61893834534, 61823168811, 61751886984, 61679987959, 61607470584,
  61534333644, 61460575855, 61386195857, 61311192205, 61235563359, 61159307672, 61082423363, 61004911849, 60926774528, 60848013142,
  60768629582, 60688625174, 60608001225, 60526758998, 60444899763, 60362424772, 60279335259, 60195632438, 60111317480, 60026391563,
  59940855847, 59854711474, 59767959566, 59680601200, 59592637410, 59504069262, 59414897861, 59325124181, 59234749153, 59143773797,
  59052199089, 58960026012, 58867255673, 58773888960, 58679926715, 58585369789, 58490219072, 58394475378, 58298139500, 58201212213,
  58103694272, 58005586414, 57906889386, 57807603916, 57707730681, 57607270339, 57506223560, 57404590994, 57302373333, 57199571187,
  57096185050, 56992215461, 56887662937, 56782528528, 56676812250, 56570514592, 56463636023, 56356176991, 56248137923, 56139519225,
  56030321282, 55920544457, 55810189058, 55699255406, 55587743800, 55475654518, 55362987814, 55249743922, 55135923016, 55021525284,
  54906550891, 54790999981, 54674872672, 54558169023, 54440889106, 54323032970, 54204600639, 54085592114, 53966007370, 53845846359,
  53725109006, 53603795170, 53481904727, 53359437526, 53236393389, 53112772112, 52988573464, 52863797704, 52738445490, 52612516410,
  52486010111, 52358926124, 52231263948, 52103023144, 51974203151, 51844803377, 51714823759, 51584263638, 51453122322, 51321399087,
  51189093175, 51056203793, 50922730115, 50788671380, 50654026688, 50518795104, 50382975655, 50246567434, 50109569391, 49971980434,
  49833799542, 49695025541, 49555657552, 49415694427, 49275134858, 49133977492, 48992220928, 48849863719, 48706904491, 48563341696,
  48419173735, 48274398956, 48129015652, 47983022194, 47836416761, 47689197474, 47541362392, 47392909715, 47243837480, 47094143352,
  46943825248, 46792880941, 46641308000, 46489104158, 46336266810, 46182793572, 46028681637, 45873928340, 45718530862, 45562486277,
  45405791583, 45248443653, 45090439227, 44931774955, 44772447365, 44612452863, 44451787735, 44290448099, 44128430072, 43965729467,
  43802341936, 43638262957, 43473487825, 43308011637, 43141829284, 42974935432, 42807324508, 42638990683, 42469927917, 42300129782,
  42129589523, 41958300030, 41786253801, 41613442902, 41439858924, 41265492925, 41090335393, 40914376099, 40737604040, 40560007320,
  40381572992, 40202286867, 40022133230, 39841094485, 39659150625, 39476277573, 39293016720, 39109366326, 38925386230, 38741103678,
  38556424249, 38371346140, 38185863262, 37999978040, 37813688615, 37626993107, 37439889615, 37252371832, 37064442209, 36876098785,
  36687339579, 36498162589, 36308561269, 36118528990, 35928072794, 35737199808, 35545889421, 35354134774, 35161952414, 34969335450,
  34776286421, 34582827016, 34388921460, 34194562609, 33999752955, 33804499925, 33608791314, 33412624692, 33215997591, 33018907533,
  32821351998, 32623333541, 32424849612, 32225892458, 32026459423, 31826553095, 31626170786, 31425320415, 31223988601, 31022156356,
  30819831620, 30617011508, 30413786714, 30209982934, 30005680451, 29800876250, 29595567276, 29389750430, 29183422571, 28976580514,
  28769221030, 28561334941, 28352924830, 28143987326, 27934519008, 27724516406, 27513975996, 27302888012, 27091255024, 26879073346,
  26666339249, 26453048920, 26239192034, 26024771146, 25809782287, 25594221398, 25378084366, 25161367011, 24944065085, 24726174268,
  24507683241, 24288594472, 24068903418, 23848605455, 23627695878, 23406169900, 23184110422, 22961585817, 22738414741, 22514606800,
  22290141709, 22065013963, 21839233342, 21612778752, 21385644392, 21157919374, 20929502497, 20700387574, 20470568322, 20240038296,
  20008790933, 19776819548, 19544134430, 19310711409, 19076543355, 18841622943, 18605960718, 18369530992, 18132325965, 17894356336,
  17655595157, 17416091610, 17175798826, 16934688538, 16692751730, 16449979112, 16206361175, 15961909017, 15716591714, 15470398971,
  15223320233, 14975344606, 14726483386, 14476702543, 14225990205, 13974334166, 13721756151, 13468226992, 13213681286, 12958159562,
  12701635327, 12444071444, 12185493750, 11925842061, 11665151776, 11403348473, 11140453326, 10876437514, 10611280184, 10344965394,
  10077468836, 9808764996, 9538834940, 9267654992, 8995200609, 8721448020, 8446364866, 8169947056, 7892139204, 7612909419,
  7332224077, 7050047372, 6766341032, 6481065191, 6194176203, 5905628538, 5615372746, 5323367254, 5029540058, 4733829202,
  4436167478, 4136481160, 3834689322, 3530703263, 3224424097, 2915745872, 2604537016, 2290655967, 1973939856, 1654198073,
  1331206666, 1004691825, 674318190, 339658133, 0]

private def c171_out : List Nat :=
[0, 279436528, 558277176, 836521931, 1114170780, 1391223709, 1667680705, 1943541755, 2218806846, 2493475965,
  2767549098, 3041026233, 3313907356, 3586192455, 3857881517, 4128974529, 4399471478, 4669372352, 4938677137, 5207385822,
  5475498393, 5743014838, 6009935145, 6276259301, 6541987294, 6807119112, 7071654742, 7335594173, 7598937392, 7861684387,
  8123835146, 8385389657, 8646347908, 8906709888, 9166475584, 9425644985, 9684218080, 9942194857, 10199575304, 10456359410,
  10712547164, 10968138554, 11223133569, 11477532198, 11731334429, 11984540252, 12237149656, 12489162630, 12740579162, 12991399243,
  13241622861, 13491250006, 13740280667, 13988714833, 14236552494, 14483793640, 14730438260, 14976486344, 15221937882, 15466792864,
  15711051279, 15954713118, 16197778370, 16440247025, 16682119074, 16923394506, 17164073312, 17404155482, 17643641006, 17882529875,
  18120822079, 18358517608, 18595616453, 18832118604, 19068024052, 19303332787, 19538044799, 19772160080, 20005678619, 20238600408,
  20470925437, 20702653696, 20933785176, 21164319868, 21394257762, 21623598849, 21852343119, 22080490563, 22308041172, 22534994935,
  22761351844, 22987111888, 23212275059, 23436841346, 23660810740, 23884183231, 24106958809, 24329137464, 24550719187, 24771703967,
  24992091795, 25211882661, 25431076555, 25649673466, 25867673385, 26085076301, 26301882205, 26518091086, 26733702933, 26948717737,
  27163135487, 27376956173, 27590179785, 27802806312, 28014835744, 28226268070, 28437103280, 28647341364, 28856982311, 29066026111,
  29274472753, 29482322227, 29689574522, 29896229628, 30102287535, 30307748232, 30512611709, 30716877955, 30920546960, 31123618714,
  31326093207, 31527970428, 31729250367, 31929933014, 32130018359, 32329506392, 32528397103, 32726690482, 32924386519, 33121485204,
  33317986528, 33513890481, 33709197053, 33903906235, 34098018018, 34291532392, 34484449348, 34676768877, 34868490970, 35059615619,
  35250142814, 35440072547, 35629404809, 35818139592, 36006276888, 36193816688, 36380758985, 36567103771, 36752851038, 36938000778,
  37122552984, 37306507649, 37489864765, 37672624326, 37854786324, 38036350753, 38217317607, 38397686879, 38577458563, 38756632653,
  38935209143, 39113188028, 39290569302, 39467352960, 39643538996, 39819127406, 39994118185, 40168511328, 40342306831, 40515504690,
  40688104900, 40860107458, 41031512360, 41202319603, 41372529183, 41542141097, 41711155342, 41879571916, 42047390816, 42214612039,
  42381235583, 42547261446, 42712689627, 42877520123, 43041752933, 43205388056, 43368425491, 43530865236, 43692707291, 43853951654,
  44014598326, 44174647305, 44334098592, 44492952186, 44651208087, 44808866296, 44965926812, 45122389636, 45278254768, 45433522209,
  45588191960, 45742264021, 45895738393, 46048615077, 46200894073, 46352575383, 46503659008, 46654144948, 46804033205, 46953323780,
  47102016674, 47250111888, 47397609423, 47544509280, 47690811460, 47836515963, 47981622791, 48126131944, 48270043423, 48413357229,
  48556073362, 48698191822, 48839712609, 48980635723, 49120961164, 49260688931, 49399819023, 49538351439, 49676286177, 49813623236,
  49950362614, 50086504309, 50222048317, 50356994636, 50491343262, 50625094190, 50758247416, 50890802935, 51022760741, 51154120827,
  51284883187, 51415047813, 51544614696, 51673583827, 51801955196, 51929728792, 52056904603, 52183482617, 52309462822, 52434845203,
  52559629747, 52683816440, 52807405267, 52930396213, 53052789263, 53174584401, 53295781611, 53416380878, 53536382185, 53655785516,
  53774590856, 53892798188, 54010407496, 54127418763, 54243831975, 54359647115, 54474864167, 54589483117, 54703503949, 54816926648,
  54929751200, 55041977590, 55153605805, 55264635831, 55375067655, 55484901264, 55594136646, 55702773789, 55810812682, 55918253314,
  56025095675, 56131339756, 56236985547, 56342033040, 56446482227, 56550333100, 56653585653, 56756239880, 56858295776, 56959753336,
  57060612556, 57160873433, 57260535964, 57359600147, 57458065981, 57555933465, 57653202600, 57749873387, 57845945827, 57941419923,
  58036295679, 58130573098, 58224252185, 58317332945, 58409815385, 58501699511, 58592985332, 58683672855, 58773762090, 58863253047,
  58952145736, 59040440169, 59128136358, 59215234316, 59301734056, 59387635592, 59472938939, 59557644113, 59641751130, 59725260007,
  59808170761, 59890483410, 59972197974, 60053314471, 60133832922, 60213753346, 60293075765, 60371800201, 60449926676, 60527455212,
  60604385833, 60680718563, 60756453425, 60831590445, 60906129647, 60980071057, 61053414701, 61126160605, 61198308796, 61269859300,
  61340812144, 61411167356, 61480924964, 61550084995, 61618647476, 61686612436, 61753979903, 61820749905, 61886922469, 61952497624,
  62017475397, 62081855816, 62145638908, 62208824701, 62271413222, 62333404498, 62394798555, 62455595419, 62515795115, 62575397669,
  62634403105, 62692811447, 62750622719, 62807836943, 62864454140, 62920474332, 62975897539, 63030723781, 63084953075, 63138585439,
  63191620888, 63244059438, 63295901102, 63347145893, 63397793821, 63447844896, 63497299125, 63546156515, 63594417070, 63642080793,
  63689147685, 63735617744, 63781490968, 63826767351, 63871446885, 63915529561, 63959015366, 64001904285, 64044196301, 64085891393,
  64126989537, 64167490707, 64207394874, 64246702005, 64285412063, 64323525009, 64361040799, 64397959385, 64434280716, 64470004736,
  64505131385, 64539660597, 64573592303, 64606926427, 64639662889, 64671801604, 64703342479, 64734285417, 64764630313, 64794377056,
  64823525527, 64852075600, 64880027140, 64907380004, 64934134038, 64960289100, 64985845054, 65010801774, 65035159144, 65058917061,
  65082075428, 65104634158, 65126593171, 65147952394, 65168711762, 65188871218, 65208430711, 65227390198, 65245749642, 65263509014,
  65280668290, 65297227454, 65313186496, 65328545412, 65343304203, 65357462877, 65371021447, 65383979932, 65396338356, 65408096749,
  65419255146, 65429813588, 65439772121, 65449130795, 65457889665, 65466048791, 65473608236, 65480568068, 65486928360, 65492689187,
  65497850628, 65502412766, 65506375689, 65509739486, 65512504250, 65514670078, 65516237070, 65517205328, 65517574958, 65517346068,
  65516518768, 65515093170, 65513069392, 65510447550, 65507227764, 65503410155, 65498994845, 65493981959, 65488371623, 65482163964,
  65475359110, 65467957190, 65459958335, 65451362676, 65442170346, 65432381476, 65421996200, 65411014651, 65399436962, 65387263266,
  65374493697, 65361128388, 65347167472, 65332611080, 65317459344, 65301712395, 65285370363, 65268433377, 65250901564, 65232775051,
  65214053963, 65194738423, 65174828552, 65154324470, 65133226295, 65111534142, 65089248128, 65066368372, 65042894990, 65018828095,
  64994167797, 64968914203, 64943067415, 64916627532, 64889594649, 64861968859, 64833750252, 64804938913, 64775534921, 64745538351,
  64714949273, 64683767752, 64651993847, 64619627611, 64586669093, 64553118335, 64518975373, 64484240237, 64448912950, 64412993530,
  64376481986, 64339378324, 64301682542, 64263394630, 64224514570, 64185042337, 64144977897, 64104321208, 64063072219, 64021230871,
  63978797094, 63935770810, 63892151931, 63847940358, 63803135984, 63757738689, 63711748344, 63665164809, 63617987931, 63570217547,
  63521853481, 63472895543, 63423343532, 63373197232, 63322456416, 63271120840, 63219190247, 63166664364, 63113542904, 63059825563,
  63005512020, 62950601939, 62895094964, 62838990722, 62782288821, 62724988850, 62667090378, 62608592952, 62549496099, 62489799323,
  62429502104, 62368603898, 62307104136, 62245002222, 62182297533, 62118989416, 62055077188, 61990560136, 61925437513, 61859708536,
  61793372387, 61726428208, 61658875100, 61590712120, 61521938279, 61452552538, 61382553804, 61311940927, 61240712695, 61168867826,
  61096404965, 61023322672, 60949619413, 60875293548, 60800343304, 60724770076, 60648575238, 60571760148, 60494326505, 60416276157,
  60337610390, 60258330472, 60178437627, 60097933086, 60016818063, 59935093753, 59852761333, 59769821937, 59686276706, 59602126763,
  59517373213, 59432017142, 59346059592, 59259501561, 59172344081, 59084588221, 58996234922, 58907285079, 58817739680, 58727599666,
  58636865988, 58545539718, 58453621712, 58361112779, 58268013739, 58174325450, 58080048694, 57985184234, 57889732813, 57793695157,
  57697071972, 57599863975, 57502071864, 57403696288, 57304737875, 57205197266, 57105075083, 57004371989, 56903088566, 56801225281,
  56698782645, 56595761149, 56492161811, 56387984625, 56283230054, 56177898540, 56071990506, 55965506352, 55858446460, 55750811189,
  55642600879, 55533815812, 55424456285, 55314522574, 55204014932, 55092933591, 54981278761, 54869050593, 54756249253, 54642874885,
  54528927608, 54414407521, 54299314660, 54183649076, 54067410797, 53950599827, 53833216145, 53715259708, 53596730446, 53477628265,
  53357953005, 53237704523, 53116882648, 52995487184, 52873517909, 52750974574, 52627857416, 52504167071, 52379903110, 52255065163,
  52129652744, 52003665338, 51877102488, 51749963619, 51622248124, 51493955921, 51365086336, 51235638664, 51105612167, 50975006072,
  50843819575, 50712051835, 50579702078, 50446769392, 50313252829, 50179151404, 50044464199, 49909190152, 49773328160, 49636877190,
  49499836058, 49362203873, 49223979476, 49085161550, 48945748733, 48805739615, 48665132741, 48523926727, 48382120018, 48239711007,
  48096698035, 47953079390, 47808853434, 47664018341, 47518572225, 47372513141, 47225839283, 47078548683, 46930639003, 46782108155,
  46632953910, 46483173833, 46332765656, 46181726771, 46030054792, 45877746913, 45724800468, 45571212637, 45416980496, 45262101044,
  45106571155, 44950387573, 44793546949, 44636045817, 44477880587, 44319047550, 44159542831, 43999362552, 43838502536, 43676958442,
  43514725758, 43351799790, 43188175647, 43023848233, 42858812228, 42693062075, 42526591962, 42359395867, 42191467382, 42022799774,
  41853385957, 41683218456, 41512289365, 41340590306, 41168112371, 40994846086, 40820781262, 40645906942, 40470211281, 40293681388,
  40116303138, 39938060887, 39758937121, 39578911929, 39397961354, 39216624710, 39034900265, 38852786279, 38670342591, 38487596446,
  38304453424, 38120911722, 37936965251, 37752616437, 37567863420, 37382704319, 37197137235, 37011155859, 36824762643, 36637955627,
  36450732828, 36263092245, 36075027333, 35886531461, 35697611673, 35508275095, 35318501115, 35128282875, 34937636923, 34746556366,
  34555043744, 34363120747, 34170751599, 33977929156, 33784655910, 33590939288, 33396767085, 33202136871, 33007046177, 32811492527,
  32615473400, 32418991350, 32222043829, 32024623083, 31826726456, 31628356536, 31429510634, 31230196671, 31030401264, 30830105427,
  30629317098, 30428033394, 30226345007, 30024077634, 29821311558, 29618043765, 29414271198, 29209990760, 29005199309, 28799893660,
  28594070584, 28387720902, 28180847198, 27973446101, 27765514191, 27557047996, 27348043993, 27138492417, 26928395836, 26717750565,
  26506552875, 26294798954, 26082478475, 25869593994, 25656141542, 25442117060, 25227516435, 25012335487, 24796569969, 24580215560,
  24363260940, 24145708578, 23927553931, 23708792376, 23489419207, 23269429637, 23048906567, 22827918370, 22606283701, 22384012168,
  22161083485, 21937492146, 21713247932, 21488329749, 21262731797, 21036543186, 20809662717, 20582084202, 20353801358, 20124807740,
  19895096785, 19664661807, 19433513097, 19201626483, 18968994836, 18735610831, 18501485014, 18266591696, 18030923077, 17794489855,
  17557265083, 17319297944, 17080541567, 16840967687, 16600567286, 16359331075, 16117249546, 15874333796, 15630552900, 15385896564,
  15140354234, 14893915014, 14646590201, 14398345765, 14149169834, 13899050203, 13648008596, 13396015844, 13143006546, 12889021230,
  12634033402, 12378005927, 12120964641, 11862849359, 11603695481, 11343428585, 11082069845, 10819590441, 10555969518, 10291191135,
  10025230984, 9758063552, 9489669903, 9220026362, 8949108386, 8676892205, 8403345458, 8128464056, 7852192611, 7574499233,
  7295350298, 7014710000, 6732540067, 6448800634, 6163448053, 5876436796, 5587717411, 5297248326, 5004957538, 4710783089,
  4414657773, 4116507862, 3816252432, 3513802780, 3209060021, 2901918203, 2592245755, 2279901114, 1964721410, 1646516035,
  1325061035, 1000082602, 671245375, 338121726, 0]

private def c172_out : List Nat :=
[0, 279027089, 557459739, 835297932, 1112541650, 1389190874, 1665245586, 1940705768, 2215571401, 2489842468,
  2763518950, 3036600830, 3309088090, 3580980713, 3852278680, 4122981975, 4393090579, 4662604476, 4931523648, 5199848078,
  5467577749, 5734712644, 6001252746, 6267198038, 6532548503, 6797304125, 7061464887, 7325030773, 7588001766, 7850377851,
  8112159011, 8373345229, 8633936490, 8893932778, 9153334078, 9412140373, 9670351648, 9927967887, 10184989075, 10441415196,
  10697246236, 10952482179, 11207123010, 11461168714, 11714619276, 11967474681, 12219734915, 12471399963, 12722469811, 12972944444,
  13222823848, 13472108008, 13720796911, 13968890542, 14216388887, 14463291933, 14709599666, 14955312072, 15200429137, 15444950848,
  15688877191, 15932208153, 16174943720, 16417083880, 16658628619, 16899577924, 17139931782, 17379690180, 17618853105, 17857420544,
  18095392484, 18332768913, 18569549818, 18805735187, 19041325007, 19276319265, 19510717949, 19744521047, 19977728546, 20210340433,
  20442356697, 20673777325, 20904602305, 21134831624, 21364465270, 21593503231, 21821945495, 22049792049, 22277042881, 22503697979,
  22729757331, 22955220924, 23180088745, 23404360783, 23628037025, 23851117459, 24073602072, 24295490852, 24516783786, 24737480862,
  24957582067, 25177087389, 25395996816, 25614310334, 25832027932, 26049149596, 26265675314, 26481605073, 26696938861, 26911676665,
  27125818473, 27339364271, 27552314047, 27764667789, 27976425484, 28187587119, 28398152681, 28608122158, 28817495537, 29026272805,
  29234453950, 29442038959, 29649027820, 29855420520, 30061217047, 30266417388, 30471021530, 30675029462, 30878441171, 31081256644,
  31283475870, 31485098836, 31686125530, 31886555940, 32086390054, 32285627859, 32484269345, 32682314499, 32879763310, 33076615766,
  33272871855, 33468531566, 33663594888, 33858061809, 34051932319, 34245206406, 34437884060, 34629965269, 34821450024, 35012338313,
  35202630126, 35392325453, 35581424284, 35769926608, 35957832416, 36145141698, 36331854445, 36517970647, 36703490294, 36888413378,
  37072739890, 37256469821, 37439603162, 37622139905, 37804080041, 37985423563, 38166170462, 38346320731, 38525874362, 38704831347,
  38883191680, 39060955353, 39238122359, 39414692692, 39590666345, 39766043312, 39940823587, 40115007164, 40288594037, 40461584200,
  40633977649, 40805774378, 40976974382, 41147577656, 41317584195, 41486993996, 41655807054, 41824023365, 41991642925, 42158665730,
  42325091777, 42490921063, 42656153584, 42820789338, 42984828321, 43148270532, 43311115967, 43473364625, 43635016503, 43796071600,
  43956529913, 44116391441, 44275656182, 44434324135, 44592395299, 44749869672, 44906747254, 45063028044, 45218712040, 45373799243,
  45528289651, 45682183264, 45835480082, 45988180104, 46140283330, 46291789759, 46442699391, 46593012226, 46742728264, 46891847505,
  47040369948, 47188295593, 47335624440, 47482356489, 47628491739, 47774030190, 47918971842, 48063316693, 48207064744, 48350215993,
  48492770439, 48634728081, 48776088918, 48916852948, 49057020169, 49196590580, 49335564178, 49473940960, 49611720924, 49748904066,
  49885490383, 50021479871, 50156872525, 50291668341, 50425867313, 50559469436, 50692474703, 50824883108, 50956694643, 51087909299,
  51218527068, 51348547940, 51477971905, 51606798952, 51735029069, 51862662243, 51989698461, 52116137709, 52241979973, 52367225237,
  52491873487, 52615924706, 52739378879, 52862235989, 52984496019, 53106158953, 53227224774, 53347693465, 53467565009, 53586839389,
  53705516587, 53823596586, 53941079370, 54057964921, 54174253223, 54289944259, 54405038013, 54519534468, 54633433609, 54746735420,
  54859439886, 54971546992, 55083056723, 55193969066, 55304284006, 55414001531, 55523121627, 55631644282, 55739569485, 55846897224,
  55953627489, 56059760269, 56165295555, 56270233338, 56374573610, 56478316363, 56581461590, 56684009284, 56785959440, 56887312052,
  56988067117, 57088224630, 57187784589, 57286746991, 57385111835, 57482879120, 57580048846, 57676621013, 57772595623, 57867972678,
  57962752181, 58056934135, 58150518545, 58243505416, 58335894754, 58427686565, 58518880856, 58609477636, 58699476913, 58788878697,
  58877682998, 58965889826, 59053499194, 59140511113, 59226925597, 59312742660, 59397962315, 59482584578, 59566609464, 59650036990,
  59732867173, 59815100030, 59896735579, 59977773839, 60058214829, 60138058569, 60217305079, 60295954381, 60374006496, 60451461445,
  60528319252, 60604579939, 60680243530, 60755310048, 60829779518, 60903651964, 60976927411, 61049605885, 61121687411, 61193172015,
  61264059723, 61334350561, 61404044555, 61473141733, 61541642120, 61609545744, 61676852631, 61743562807, 61809676300, 61875193135,
  61940113340, 62004436940, 62068163961, 62131294430, 62193828371, 62255765810, 62317106772, 62377851280, 62437999359, 62497551032,
  62556506321, 62614865249, 62672627837, 62729794105, 62786364073, 62842337761, 62897715186, 62952496365, 63006681314, 63060270048,
  63113262580, 63165658923, 63217459088, 63268663084, 63319270920, 63369282602, 63418698135, 63467517523, 63515740767, 63563367867,
  63610398821, 63656833624, 63702672270, 63747914750, 63792561053, 63836611165, 63880065071, 63922922751, 63965184185, 64006849347,
  64047918211, 64088390745, 64128266916, 64167546687, 64206230017, 64244316861, 64281807171, 64318700894, 64354997973, 64390698347,
  64425801951, 64460308713, 64494218558, 64527531405, 64560247167, 64592365752, 64623887061, 64654810989, 64685137424, 64714866247,
  64743997331, 64772530541, 64800465733, 64827802754, 64854541459, 64880681714, 64906223391, 64931166374, 64955510559, 64979255849,
  65002402155, 65024949396, 65046897499, 65068246398, 65088996034, 65109146355, 65128697318, 65147648884, 65166001023, 65183753710,
  65200906928, 65217460664, 65233414913, 65248769676, 65263524958, 65277680772, 65291237134, 65304194067, 65316551600, 65328309765,
  65339468602, 65350028155, 65359988473, 65369349608, 65378111619, 65386274567, 65393838519, 65400803544, 65407169716, 65412937113,
  65418105816, 65422675909, 65426647481, 65430020623, 65432795429, 65434971997, 65436550427, 65437530823, 65437913291, 65437697938,
  65436884875, 65435474218, 65433466081, 65430860581, 65427657837, 65423857969, 65419461099, 65414467351, 65408876850, 65402689722,
  65395906095, 65388526096, 65380549855, 65371977501, 65362809164, 65353044976, 65342685067, 65331729568, 65320178611, 65308032326,
  65295290845, 65281954297, 65268022813, 65253496522, 65238375553, 65222660033, 65206350089, 65189445847, 65171947431, 65153854963,
  65135168565, 65115888356, 65096014454, 65075546974, 65054486030, 65032831736, 65010584209, 64987743563, 64964309909, 64940283356,
  64915664007, 64890451963, 64864647321, 64838250174, 64811260614, 64783678729, 64755504601, 64726738308, 64697379923, 64667429514,
  64636887144, 64605752870, 64574026745, 64541708815, 64508799121, 64475297697, 64441204572, 64406519767, 64371243299, 64335375175,
  64298915400, 64261863970, 64224220875, 64185986095, 64147159604, 64107741366, 64067731339, 64027129471, 63985935701, 63944149959,
  63901772165, 63858802231, 63815240057, 63771085535, 63726338544, 63680998955, 63635066628, 63588541409, 63541423134, 63493711627,
  63445406698, 63396508145, 63347015753, 63296929294, 63246248524, 63194973186, 63143103008, 63090637703, 63037576967, 62983920480,
  62929667905, 62874818888, 62819373056, 62763330018, 62706689364, 62649450663, 62591613465, 62533177297, 62474141664, 62414506048,
  62354269907, 62293432673, 62231993752, 62169952522, 62107308333, 62044060505, 61980208327, 61915751054, 61850687907, 61785018070,
  61718740689, 61651854867, 61584359666, 61516254100, 61447537135, 61378207682, 61308264596, 61237706670, 61166532628, 61094741119,
  61022330711, 60949299876, 60875646981, 60801370262, 60726471102, 60650950865, 60574810896, 60498052883, 60420678660, 60342689502,
  60264086666, 60184871367, 60105044827, 60024608249, 59943562819, 59861909705, 59779650031, 59696784930, 59613315515, 59529242883,
  59444568112, 59359292235, 59273416242, 59186941157, 59099868040, 59012197825, 58923931401, 58835069747, 58745613797, 58655564494,
  58564922902, 58473689871, 58381866204, 58289452714, 58196450252, 58102859594, 58008681497, 57913916699, 57818565919, 57722629858,
  57626109227, 57529004719, 57431316977, 57333046625, 57234194299, 57134760615, 57034746232, 56934151726, 56832977561, 56731224244,
  56628892262, 56525982627, 56422495331, 56318430832, 56213789570, 56108571963, 56002778409, 55896409286, 55789464951, 55681945740,
  55573851933, 55465183824, 55355941686, 55246125770, 55135736306, 55024773502, 54913237507, 54801128486, 54688446579, 54575191906,
  54461364563, 54346964586, 54231992024, 54116446905, 54000329231, 53883638982, 53766376113, 53648540554, 53530132211, 53411150925,
  53291596551, 53171468919, 53050767834, 52929493075, 52807644392, 52685222021, 52562226593, 52438657681, 52314514916, 52189797815,
  52064505863, 51938638608, 51812195475, 51685175861, 51557579683, 51429406270, 51300654921, 51171324900, 51041415440, 50910925739,
  50779854960, 50648202333, 50515966950, 50383147868, 50249744106, 50115754751, 49981178745, 49846014991, 49710262461, 49573919976,
  49436986650, 49299461330, 49161342704, 49022629417, 48883320066, 48743413202, 48602907450, 48461801261, 48320093036, 48177781124,
  48034863821, 47891339498, 47747206337, 47602462462, 47457105937, 47311134964, 47164547585, 47017341474, 46869514554, 46721064605,
  46571989206, 46422286098, 46271952687, 46120986599, 45969385041, 45817145360, 45664264750, 45510740301, 45356569027, 45201747817,
  45046273432, 44890142539, 44733351689, 44575897309, 44417775710, 44258983034, 44099515424, 43939368722, 43778538609, 43617020596,
  43454810011, 43291901988, 43128291457, 42963973123, 42798941458, 42633190679, 42466714793, 42299507425, 42131561877, 41962871097,
  41793427648, 41623223664, 41452250810, 41280500224, 41107962480, 40934627441, 40760484207, 40585520993, 40409724976, 40233082104,
  40055576816, 39877191691, 39697906924, 39517698686, 39337106083, 39156127411, 38974760938, 38793004924, 38610919208, 38428531036,
  38245745986, 38062562256, 37878973758, 37694982916, 37510587871, 37325786742, 37140577630, 36954954226, 36768918982, 36582469938,
  36395605111, 36208322500, 36020615560, 35832477661, 35643915845, 35454937239, 35265521232, 35075660965, 34885372985, 34694650401,
  34503495751, 34311930726, 34119919550, 33927455079, 33734539805, 33541181155, 33347366924, 33153094682, 32958361961, 32763166283,
  32567505128, 32371381050, 32174791501, 31977728727, 31780190072, 31582178124, 31383690194, 31184734203, 30985296768, 30785358903,
  30584928546, 30384002814, 30182672399, 29980762998, 29778354895, 29575445074, 29372030480, 29168108014, 28963674535, 28758726858,
  28553261754, 28347270044, 28140754313, 27933711189, 27726137251, 27518029028, 27309382998, 27100189394, 26890450785, 26680163487,
  26469323769, 26257927820, 26045965313, 25833438804, 25620344325, 25406677815, 25192435162, 24977612187, 24762204641, 24546208204,
  24329611557, 24112417168, 23894620494, 23676216911, 23457201714, 23237570116, 23017405018, 22796774793, 22575498096, 22353584535,
  22131013824, 21907780457, 21683894215, 21459334004, 21234094024, 21008263385, 20781740888, 20554520345, 20326595473, 20097959827,
  19868606844, 19638529838, 19407739100, 19176210459, 18943936784, 18710910751, 18477142906, 18242607560, 18007296913, 17771221663,
  17534354863, 17296745696, 17058347292, 16819131384, 16579088955, 16338210716, 16096487159, 15853929381, 15610506458, 15366208095,
  15121023737, 14874942489, 14627975648, 14380089184, 14131271225, 13881509566, 13630825931, 13379191151, 13126539825, 12872912481,
  12618282626, 12362613123, 12105929809, 11848172499, 11589376593, 11329467670, 11068466902, 10806345470, 10543082519, 10278662108,
  10013059929, 9746250469, 9478214792, 9208929223, 8938369219, 8666511010, 8393322235, 8118798805, 7842885332, 7565549927,
  7286758964, 7006476639, 6724664678, 6441283217, 6156288608, 5869635323, 5581273911, 5291162799, 4999229983, 4705413507,
  4409646163, 4111854225, 3811956767, 3509865088, 3205480301, 2898696455, 2589381979, 2277395310, 1962573578, 1644726175,
  1323629147, 999008686, 670529431, 337763754, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 934 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 804 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117226686 118135420 1000000 tailC_130_1024 804 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 719108413428 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    719108413428 * 908734 ^ 250 ≤ 30 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 30 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 934, (runPrimalTours 934 130 1024 250 (gsInitList180 934)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 934) (b := 130) (epsP := 1024) (s_sub_b := 804) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117226686) (bp := 118135420) (p := 908734) (q := 1000000)
    (D := 1000000000) (A := 719108413428) (B := 30) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 934 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 764) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 934 170 44000 6 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 764) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 934 170 44000 20 u130 = c170_out := by
  have ha0 : runPrimalTours 934 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 934 170 44000 20 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 934 170 44000 t u130) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 934 170 44000 14 6 u130).trans
        ((congrArg (runPrimalTours 934 170 44000 6) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 934 171 44000 6 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 763) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 934 172 44000 1 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 762) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 934 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 934 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 277911419 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 934 W14_D_FIN W14_EPS_172 (runCone 934 w14OuterCone c172_out) = 277911419 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 277911419 D24 (39536982 * 39536982) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 934 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 934 934 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 934 934 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 934, (gsSchedUQ24_180 934 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 934 w14OuterStages = (runPrimalTours 934 172 W14_EPS_172 1 (runPrimalTours 934 171 W14_EPS_172 6 (runPrimalTours 934 170 W14_EPS_172 20 (runPrimalTours 934 130 W14_EPS_PRE 250 (gsInitList180 934))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 934 w14OuterStages = (runPrimalTours 934 172 44000 1 (runPrimalTours 934 171 44000 6 (runPrimalTours 934 170 44000 20 (runPrimalTours 934 130 1024 250 (gsInitList180 934))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 934, (runPrimalTours 934 170 44000 20 (runPrimalTours 934 130 1024 250 (gsInitList180 934))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h_stage0_le r hr
  have h2 : ∀ r ≤ 934, (runPrimalTours 934 171 44000 6 (runPrimalTours 934 170 44000 20 (runPrimalTours 934 130 1024 250 (gsInitList180 934)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 934 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 934) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 934) (le_refl 934)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 934) (le_refl 934)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 277911419 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 934 W14_D_FIN W14_EPS_172
            (runCone 934 w14OuterCone (gsSchedUQ24_180 934 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 934 W14_D_FIN W14_EPS_172 (runCone 934 w14OuterCone c172_out) := hmono_n
      _ = 277911419 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((277911419 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((39536982 * 39536982 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
