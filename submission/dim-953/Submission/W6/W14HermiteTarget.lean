import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 953` Hermite Multiplier (`gamma = 46952084 / 10000 = 4695.208400`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x19 -> 171x8` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `283678560` (`gamma_exact = 4695.124456 <= 4695.208400`).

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
def W14_GAMMA_NUM : Nat := 46952084
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 19 W14_EPS_172
  , .primal 171 8 W14_EPS_172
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
[0, 2404645376, 4804238976, 7198780800, 9588270848, 11972709120, 14352095616, 16726430336, 19095713280, 21459944448,
  23819123840, 26173251456, 28522327296, 30866351360, 33205323648, 35539244160, 37868112896, 40191929856, 42510695040, 44824408448,
  47133070080, 49436679936, 51735238016, 54028744320, 56317198848, 58600601600, 60878952576, 63152251776, 65420499200, 67683694848,
  69941838720, 72194930816, 74442971136, 76685959680, 78923896448, 81156781440, 83384614656, 85607396096, 87825125760, 90037803648,
  92245429760, 94448004096, 96645526656, 98837997440, 101025416448, 103207783680, 105385099136, 107557362816, 109724574720, 111886734848,
  114043843200, 116195899776, 118342904576, 120484857600, 122621758848, 124753608320, 126880406016, 129002151936, 131118846080, 133230488448,
  135337079040, 137438617856, 139535104896, 141626540160, 143712923648, 145794255360, 147870535296, 149941763456, 152007939840, 154069064448,
  156125137280, 158176158336, 160222127616, 162263045120, 164298910848, 166329724800, 168355486976, 170376197376, 172391856000, 174402462848,
  176408017920, 178408521216, 180403972736, 182394372480, 184379720448, 186360016640, 188335261056, 190305453696, 192270594560, 194230683648,
  196185720960, 198135706496, 200080640256, 202020522240, 203955352448, 205885130880, 207809857536, 209729532416, 211644155520, 213553726848,
  215458246400, 217357714176, 219252130176, 221141494400, 223025806848, 224905067520, 226779276416, 228648433536, 230512538880, 232371592448,
  234225594240, 236074544256, 237918442496, 239757288960, 241591083648, 243419826560, 245243517696, 247062157056, 248875744640, 250684280448,
  252487764480, 254286196736, 256079577216, 257867905920, 259651182848, 261429408000, 263202581376, 264970702976, 266733772800, 268491790848,
  270244757120, 271992671616, 273735534336, 275473345280, 277206104448, 278933811840, 280656467456, 282374071296, 284086623360, 285794123648,
  287496572160, 289193968896, 290886313856, 292573607040, 294255848448, 295933038080, 297605175936, 299272262016, 300934296320, 302591278848,
  304243209600, 305890088576, 307531915776, 309168691200, 310800414848, 312427086720, 314048706816, 315665275136, 317276791680, 318883256448,
  320484669440, 322081030656, 323672340096, 325258597760, 326839803648, 328415957760, 329987060096, 331553110656, 333114109440, 334670056448,
  336220951680, 337766795136, 339307586816, 340843326720, 342374014848, 343899651200, 345420235776, 346935768576, 348446249600, 349951678848,
  351452056320, 352947382016, 354437655936, 355922878080, 357403048448, 358878167040, 360348233856, 361813248896, 363273212160, 364728123648,
  366177983360, 367622791296, 369062547456, 370497251840, 371926904448, 373351505280, 374771054336, 376185551616, 377594997120, 378999390848,
  380398732800, 381793022976, 383182261376, 384566448000, 385945582848, 387319665920, 388688697216, 390052676736, 391411604480, 392765480448,
  394114304640, 395458077056, 396796797696, 398130466560, 399459083648, 400782648960, 402101162496, 403414624256, 404723034240, 406026392448,
  407324698880, 408617953536, 409906156416, 411189307520, 412467406848, 413740454400, 415008450176, 416271394176, 417529286400, 418782126848,
  420029915520, 421272652416, 422510337536, 423742970880, 424970552448, 426193082240, 427410560256, 428622986496, 429830360960, 431032683648,
  432229954560, 433422173696, 434609341056, 435791456640, 436968520448, 438140532480, 439307492736, 440469401216, 441626257920, 442778062848,
  443924816000, 445066517376, 446203166976, 447334764800, 448461310848, 449582805120, 450699247616, 451810638336, 452916977280, 454018264448,
  455114499840, 456205683456, 457291815296, 458372895360, 459448923648, 460519900160, 461585824896, 462646697856, 463702519040, 464753288448,
  465799006080, 466839671936, 467875286016, 468905848320, 469931358848, 470951817600, 471967224576, 472977579776, 473982883200, 474983134848,
  475978334720, 476968482816, 477953579136, 478933623680, 479908616448, 480878557440, 481843446656, 482803284096, 483758069760, 484707803648,
  485652485760, 486592116096, 487526694656, 488456221440, 489380696448, 490300119680, 491214491136, 492123810816, 493028078720, 493927294848,
  494821459200, 495710571776, 496594632576, 497473641600, 498347598848, 499216504320, 500080358016, 500939159936, 501792910080, 502641608448,
  503485255040, 504323849856, 505157392896, 505985884160, 506809323648, 507627711360, 508441047296, 509249331456, 510052563840, 510850744448,
  511643873280, 512431950336, 513214975616, 513992949120, 514765870848, 515533740800, 516296558976, 517054325376, 517807040000, 518554702848,
  519297313920, 520034873216, 520767380736, 521494836480, 522217240448, 522934592640, 523646893056, 524354141696, 525056338560, 525753483648,
  526445576960, 527132618496, 527814608256, 528491546240, 529163432448, 529830266880, 530492049536, 531148780416, 531800459520, 532447086848,
  533088662400, 533725186176, 534356658176, 534983078400, 535604446848, 536220763520, 536832028416, 537438241536, 538039402880, 538635512448,
  539226570240, 539812576256, 540393530496, 540969432960, 541540283648, 542106082560, 542666829696, 543222525056, 543773168640, 544318760448,
  544859300480, 545394788736, 545925225216, 546450609920, 546970942848, 547486224000, 547996453376, 548501630976, 549001756800, 549496830848,
  549986853120, 550471823616, 550951742336, 551426609280, 551896424448, 552361187840, 552820899456, 553275559296, 553725167360, 554169723648,
  554609228160, 555043680896, 555473081856, 555897431040, 556316728448, 556730974080, 557140167936, 557544310016, 557943400320, 558337438848,
  558726425600, 559110360576, 559489243776, 559863075200, 560231854848, 560595582720, 560954258816, 561307883136, 561656455680, 561999976448,
  562338445440, 562671862656, 563000228096, 563323541760, 563641803648, 563955013760, 564263172096, 564566278656, 564864333440, 565157336448,
  565445287680, 565728187136, 566006034816, 566278830720, 566546574848, 566809267200, 567066907776, 567319496576, 567567033600, 567809518848,
  568046952320, 568279334016, 568506663936, 568728942080, 568946168448, 569158343040, 569365465856, 569567536896, 569764556160, 569956523648,
  570143439360, 570325303296, 570502115456, 570673875840, 570840584448, 571002241280, 571158846336, 571310399616, 571456901120, 571598350848,
  571734748800, 571866094976, 571992389376, 572113632000, 572229822848, 572340961920, 572447049216, 572548084736, 572644068480, 572735000448,
  572820880640, 572901709056, 572977485696, 573048210560, 573113883648, 573174504960, 573230074496, 573280592256, 573326058240, 573366472448,
  573401834880, 573432145536, 573457404416, 573477611520, 573492766848, 573502870400, 573507922176, 573507922176, 573502870400, 573492766848,
  573477611520, 573457404416, 573432145536, 573401834880, 573366472448, 573326058240, 573280592256, 573230074496, 573174504960, 573113883648,
  573048210560, 572977485696, 572901709056, 572820880640, 572735000448, 572644068480, 572548084736, 572447049216, 572340961920, 572229822848,
  572113632000, 571992389376, 571866094976, 571734748800, 571598350848, 571456901120, 571310399616, 571158846336, 571002241280, 570840584448,
  570673875840, 570502115456, 570325303296, 570143439360, 569956523648, 569764556160, 569567536896, 569365465856, 569158343040, 568946168448,
  568728942080, 568506663936, 568279334016, 568046952320, 567809518848, 567567033600, 567319496576, 567066907776, 566809267200, 566546574848,
  566278830720, 566006034816, 565728187136, 565445287680, 565157336448, 564864333440, 564566278656, 564263172096, 563955013760, 563641803648,
  563323541760, 563000228096, 562671862656, 562338445440, 561999976448, 561656455680, 561307883136, 560954258816, 560595582720, 560231854848,
  559863075200, 559489243776, 559110360576, 558726425600, 558337438848, 557943400320, 557544310016, 557140167936, 556730974080, 556316728448,
  555897431040, 555473081856, 555043680896, 554609228160, 554169723648, 553725167360, 553275559296, 552820899456, 552361187840, 551896424448,
  551426609280, 550951742336, 550471823616, 549986853120, 549496830848, 549001756800, 548501630976, 547996453376, 547486224000, 546970942848,
  546450609920, 545925225216, 545394788736, 544859300480, 544318760448, 543773168640, 543222525056, 542666829696, 542106082560, 541540283648,
  540969432960, 540393530496, 539812576256, 539226570240, 538635512448, 538039402880, 537438241536, 536832028416, 536220763520, 535604446848,
  534983078400, 534356658176, 533725186176, 533088662400, 532447086848, 531800459520, 531148780416, 530492049536, 529830266880, 529163432448,
  528491546240, 527814608256, 527132618496, 526445576960, 525753483648, 525056338560, 524354141696, 523646893056, 522934592640, 522217240448,
  521494836480, 520767380736, 520034873216, 519297313920, 518554702848, 517807040000, 517054325376, 516296558976, 515533740800, 514765870848,
  513992949120, 513214975616, 512431950336, 511643873280, 510850744448, 510052563840, 509249331456, 508441047296, 507627711360, 506809323648,
  505985884160, 505157392896, 504323849856, 503485255040, 502641608448, 501792910080, 500939159936, 500080358016, 499216504320, 498347598848,
  497473641600, 496594632576, 495710571776, 494821459200, 493927294848, 493028078720, 492123810816, 491214491136, 490300119680, 489380696448,
  488456221440, 487526694656, 486592116096, 485652485760, 484707803648, 483758069760, 482803284096, 481843446656, 480878557440, 479908616448,
  478933623680, 477953579136, 476968482816, 475978334720, 474983134848, 473982883200, 472977579776, 471967224576, 470951817600, 469931358848,
  468905848320, 467875286016, 466839671936, 465799006080, 464753288448, 463702519040, 462646697856, 461585824896, 460519900160, 459448923648,
  458372895360, 457291815296, 456205683456, 455114499840, 454018264448, 452916977280, 451810638336, 450699247616, 449582805120, 448461310848,
  447334764800, 446203166976, 445066517376, 443924816000, 442778062848, 441626257920, 440469401216, 439307492736, 438140532480, 436968520448,
  435791456640, 434609341056, 433422173696, 432229954560, 431032683648, 429830360960, 428622986496, 427410560256, 426193082240, 424970552448,
  423742970880, 422510337536, 421272652416, 420029915520, 418782126848, 417529286400, 416271394176, 415008450176, 413740454400, 412467406848,
  411189307520, 409906156416, 408617953536, 407324698880, 406026392448, 404723034240, 403414624256, 402101162496, 400782648960, 399459083648,
  398130466560, 396796797696, 395458077056, 394114304640, 392765480448, 391411604480, 390052676736, 388688697216, 387319665920, 385945582848,
  384566448000, 383182261376, 381793022976, 380398732800, 378999390848, 377594997120, 376185551616, 374771054336, 373351505280, 371926904448,
  370497251840, 369062547456, 367622791296, 366177983360, 364728123648, 363273212160, 361813248896, 360348233856, 358878167040, 357403048448,
  355922878080, 354437655936, 352947382016, 351452056320, 349951678848, 348446249600, 346935768576, 345420235776, 343899651200, 342374014848,
  340843326720, 339307586816, 337766795136, 336220951680, 334670056448, 333114109440, 331553110656, 329987060096, 328415957760, 326839803648,
  325258597760, 323672340096, 322081030656, 320484669440, 318883256448, 317276791680, 315665275136, 314048706816, 312427086720, 310800414848,
  309168691200, 307531915776, 305890088576, 304243209600, 302591278848, 300934296320, 299272262016, 297605175936, 295933038080, 294255848448,
  292573607040, 290886313856, 289193968896, 287496572160, 285794123648, 284086623360, 282374071296, 280656467456, 278933811840, 277206104448,
  275473345280, 273735534336, 271992671616, 270244757120, 268491790848, 266733772800, 264970702976, 263202581376, 261429408000, 259651182848,
  257867905920, 256079577216, 254286196736, 252487764480, 250684280448, 248875744640, 247062157056, 245243517696, 243419826560, 241591083648,
  239757288960, 237918442496, 236074544256, 234225594240, 232371592448, 230512538880, 228648433536, 226779276416, 224905067520, 223025806848,
  221141494400, 219252130176, 217357714176, 215458246400, 213553726848, 211644155520, 209729532416, 207809857536, 205885130880, 203955352448,
  202020522240, 200080640256, 198135706496, 196185720960, 194230683648, 192270594560, 190305453696, 188335261056, 186360016640, 184379720448,
  182394372480, 180403972736, 178408521216, 176408017920, 174402462848, 172391856000, 170376197376, 168355486976, 166329724800, 164298910848,
  162263045120, 160222127616, 158176158336, 156125137280, 154069064448, 152007939840, 149941763456, 147870535296, 145794255360, 143712923648,
  141626540160, 139535104896, 137438617856, 135337079040, 133230488448, 131118846080, 129002151936, 126880406016, 124753608320, 122621758848,
  120484857600, 118342904576, 116195899776, 114043843200, 111886734848, 109724574720, 107557362816, 105385099136, 103207783680, 101025416448,
  98837997440, 96645526656, 94448004096, 92245429760, 90037803648, 87825125760, 85607396096, 83384614656, 81156781440, 78923896448,
  76685959680, 74442971136, 72194930816, 69941838720, 67683694848, 65420499200, 63152251776, 60878952576, 58600601600, 56317198848,
  54028744320, 51735238016, 49436679936, 47133070080, 44824408448, 42510695040, 40191929856, 37868112896, 35539244160, 33205323648,
  30866351360, 28522327296, 26173251456, 23819123840, 21459944448, 19095713280, 16726430336, 14352095616, 11972709120, 9588270848,
  7198780800, 4804238976, 2404645376, 0]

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

private def sStar130 : List Nat :=
[0, 343083120, 685446735, 1027090845, 1368015450, 1708220550, 2047706145, 2386472235, 2724518820, 3061845900,
  3398453475, 3734341545, 4069510110, 4403959169, 4737688723, 5070698772, 5402989316, 5734560355, 6065411889, 6395543917,
  6724956440, 7053649458, 7381622971, 7708876978, 8035411480, 8361226477, 8686321968, 9010697954, 9334354435, 9657291410,
  9979508880, 10301006845, 10621785304, 10941844258, 11261183706, 11579803649, 11897704086, 12214885018, 12531346444, 12847088365,
  13162110780, 13476413690, 13789997094, 14102860993, 14415005386, 14726430274, 15037135656, 15347121533, 15656387904, 15964934770,
  16272762130, 16579869985, 16886258335, 17191927179, 17496876518, 17801106351, 18104616679, 18407407502, 18709478819, 19010830631,
  19311462938, 19611375740, 19910569036, 20209042827, 20506797113, 20803831894, 21100147170, 21395742941, 21690619207, 21984775968,
  22278213224, 22570930975, 22862929222, 23154207964, 23444767201, 23734606933, 24023727161, 24312127884, 24599809103, 24886770817,
  25173013027, 25458535732, 25743338933, 26027422630, 26310786822, 26593431510, 26875356694, 27156562374, 27437048549, 27716815220,
  27995862387, 28274190050, 28551798209, 28828686864, 29104856015, 29380305662, 29655035805, 29929046444, 30202337579, 30474909209,
  30746761335, 31017893957, 31288307075, 31558000689, 31826974799, 32095229405, 32362764506, 32629580103, 32895676196, 33161052784,
  33425709868, 33689647447, 33952865522, 34215364092, 34477143158, 34738202719, 34998542775, 35258163326, 35517064372, 35775245913,
  36032707949, 36289450480, 36545473506, 36800777026, 37055361041, 37309225550, 37562370554, 37814796052, 38066502044, 38317488530,
  38567755510, 38817302984, 39066130952, 39314239413, 39561628368, 39808297816, 40054247758, 40299478193, 40543989121, 40787780542,
  41030852456, 41273204863, 41514837763, 41755751156, 41995945042, 42235419420, 42474174291, 42712209654, 42949525510, 43186121859,
  43421998700, 43657156034, 43891593860, 44125312178, 44358310989, 44590590292, 44822150088, 45052990377, 45283111158, 45512512432,
  45741194199, 45969156458, 46196399210, 46422922455, 46648726193, 46873810425, 47098175150, 47321820368, 47544746080, 47766952286,
  47988438986, 48209206180, 48429253868, 48648582051, 48867190729, 49085079902, 49302249570, 49518699734, 49734430393, 49949441548,
  50163733200, 50377305348, 50590157993, 50802291135, 51013704774, 51224398911, 51434373545, 51643628678, 51852164309, 52059980438,
  52267077066, 52473454193, 52679111820, 52884049946, 53088268572, 53291767698, 53494547324, 53696607450, 53897948077, 54098569204,
  54298470832, 54497652960, 54696115589, 54893858719, 55090882350, 55287186482, 55482771115, 55677636249, 55871781884, 56065208019,
  56257914655, 56449901792, 56641169429, 56831717566, 57021546203, 57210655340, 57399044977, 57586715113, 57773665748, 57959896881,
  58145408513, 58330200643, 58514273270, 58697626395, 58880260016, 59062174134, 59243368748, 59423843857, 59603599461, 59782635560,
  59960952153, 60138549239, 60315426818, 60491584889, 60667023452, 60841742506, 61015742051, 61189022086, 61361582611, 61533423625,
  61704545127, 61874947117, 62044629595, 62213592560, 62381836011, 62549359948, 62716164370, 62882249277, 63047614669, 63212260545,
  63376186904, 63539393747, 63701881073, 63863648881, 64024697171, 64185025943, 64344635197, 64503524933, 64661695150, 64819145848,
  64975877027, 65131888688, 65287180830, 65441753453, 65595606557, 65748740143, 65901154211, 66052848761, 66203823793, 66354079308,
  66503615306, 66652431787, 66800528752, 66947906202, 67094564137, 67240502558, 67385721466, 67530220862, 67674000746, 67817061119,
  67959401983, 68101023338, 68241925186, 68382107527, 68521570363, 68660313695, 68798337524, 68935641852, 69072226680, 69208092009,
  69343237841, 69477664177, 69611371019, 69744358368, 69876626226, 70008174594, 70139003474, 70269112868, 70398502777, 70527173202,
  70655124145, 70782355608, 70908867592, 71034660098, 71159733128, 71284086683, 71407720764, 71530635372, 71652830509, 71774306175,
  71895062371, 72015099097, 72134416355, 72253014144, 72370892465, 72488051318, 72604490702, 72720210618, 72835211065, 72949492042,
  73063053549, 73175895584, 73288018147, 73399421236, 73510104850, 73620068987, 73729313646, 73837838825, 73945644521, 74052730733,
  74159097458, 74264744693, 74369672436, 74473880685, 74577369437, 74680138689, 74782188437, 74883518679, 74984129412, 75084020633,
  75183192338, 75281644524, 75379377188, 75476390327, 75572683938, 75668258017, 75763112560, 75857247565, 75950663028, 76043358947,
  76135335318, 76226592138, 76317129404, 76406947113, 76496045262, 76584423849, 76672082871, 76759022326, 76845242211, 76930742524,
  77015523264, 77099584428, 77182926015, 77265548024, 77347450453, 77428633301, 77509096568, 77588840253, 77667864355, 77746168875,
  77823753813, 77900619169, 77976764943, 78052191137, 78126897752, 78200884789, 78274152250, 78346700137, 78418528452, 78489637198,
  78560026377, 78629695993, 78698646049, 78766876549, 78834387497, 78901178897, 78967250753, 79032603070, 79097235853, 79161149108,
  79224342840, 79286817055, 79348571759, 79409606958, 79469922659, 79529518868, 79588395593, 79646552840, 79703990617, 79760708931,
  79816707789, 79871987200, 79926547171, 79980387710, 80033508825, 80085910525, 80137592817, 80188555709, 80238799210, 80288323327,
  80337128069, 80385213443, 80432579457, 80479226119, 80525153436, 80570361415, 80614850063, 80658619387, 80701669393, 80744000086,
  80785611472, 80826503556, 80866676343, 80906129836, 80944864038, 80982878952, 81020174579, 81056750920, 81092607975, 81127745743,
  81162164222, 81195863409, 81228843300, 81261103888, 81292645167, 81323467128, 81353569760, 81382953052, 81411616990, 81439561558,
  81466786741, 81493292521, 81519078879, 81544145796, 81568493251, 81592121224, 81615029693, 81637218636, 81658688031, 81679437856,
  81699468088, 81718778705, 81737369684, 81755241004, 81772392642, 81788824577, 81804536787, 81819529252, 81833801952, 81847354868,
  81860187981, 81872301274, 81883694729, 81894368330, 81904322063, 81913555913, 81922069867, 81929863914, 81936938042, 81943292243,
  81948926508, 81953840830, 81958035203, 81961509623, 81964264086, 81966298591, 81967613138, 81968207728, 81968082363, 81967237048,
  81965671788, 81963386590, 81960381463, 81956656417, 81952211464, 81947046617, 81941161890, 81934557300, 81927232864, 81919188602,
  81910424534, 81900940681, 81890737067, 81879813717, 81868170656, 81855807912, 81842725513, 81828923488, 81814401868, 81799160684,
  81783199969, 81766519757, 81749120082, 81731000979, 81712162485, 81692604636, 81672327470, 81651331024, 81629615338, 81607180450,
  81584026400, 81560153227, 81535560972, 81510249674, 81484219373, 81457470109, 81430001922, 81401814851, 81372908934, 81343284211,
  81312940719, 81281878495, 81250097575, 81217597995, 81184379788, 81150442988, 81115787626, 81080413732, 81044321335, 81007510461,
  80969981134, 80931733377, 80892767210, 80853082651, 80812679715, 80771558414, 80729718757, 80687160750, 80643884396, 80599889694,
  80555176639, 80509745222, 80463595429, 80416727243, 80369140641, 80320835595, 80271812073, 80222070035, 80171609437, 80120430227,
  80068532348, 80015915735, 79962580316, 79908526011, 79853752731, 79798260380, 79742048851, 79685118029, 79627467787, 79569097987,
  79510008481, 79450199108, 79389669693, 79328420047, 79266449966, 79203759230, 79140347601, 79076214858, 79011360799, 78945785240,
  78879488012, 78812468963, 78744727956, 78676264876, 78607079617, 78537172088, 78466542213, 78395189929, 78323115189, 78250317957,
  78176798210, 78102555939, 78027591146, 77951903845, 77875494060, 77798361828, 77720507195, 77641930218, 77562630964, 77482609508,
  77401865935, 77320400339, 77238212822, 77155303494, 77071672473, 76987319883, 76902245856, 76816450530, 76729934050, 76642696566,
  76554738235, 76466059217, 76376659678, 76286539788, 76195699721, 76104139655, 76011859772, 75918860262, 75825141326, 75730703168,
  75635545992, 75539670005, 75443075411, 75345762418, 75247731231, 75148982055, 75049515100, 74949330574, 74848428683, 74746809631,
  74644473618, 74541420842, 74437651497, 74333165775, 74227963863, 74122045945, 74015412198, 73908062796, 73799997906, 73691217691,
  73581722308, 73471511906, 73360586631, 73248946622, 73136592010, 73023522918, 72909739459, 72795241738, 72680029849, 72564103878,
  72447463899, 72330109975, 72212042157, 72093260485, 71973764987, 71853555677, 71732632556, 71610995612, 71488644819, 71365580135,
  71241801501, 71117308844, 70992102072, 70866181076, 70739545729, 70612195885, 70484131378, 70355352023, 70225857612, 70095647916,
  69964722683, 69833081638, 69700724481, 69567650886, 69433860502, 69299352948, 69164127816, 69028184669, 68891523038, 68754142424,
  68616042292, 68477222073, 68337681161, 68197418911, 68056434639, 67914727617, 67772297075, 67629142195, 67485262112, 67340655910,
  67195322617, 67049261204, 66902470583, 66754949600, 66606697032, 66457711583, 66307991879, 66157536461, 66006343777, 65854412177,
  65701739899, 65548325062, 65394165648, 65239259489, 65083604240, 64927197346, 64770040930, 64612137161, 64453488086, 64294095591,
  64133961609, 63973088036, 63811477451, 63649131073, 63486050728, 63322238205, 63157695256, 62992423596, 62826424902, 62659700814,
  62492252935, 62324082785, 62155191892, 61985581746, 61815253799, 61644209466, 61472450124, 61299977064, 61126791586, 60952894954,
  60778288391, 60602973083, 60426950127, 60250220631, 60072785664, 59894646256, 59715803397, 59536258038, 59356011090, 59175063422,
  58993415812, 58811069049, 58628023881, 58444281017, 58259841122, 58074704819, 57888873366, 57702348536, 57515130693, 57327220274,
  57138617554, 56949322766, 56759336215, 56568658042, 56377288342, 56185227895, 55992476697, 55799034696, 55604901793, 55410077838,
  55214562634, 55018355934, 54821457570, 54623867192, 54425584397, 54226608728, 54026939813, 53826577087, 53625519927, 53423767798,
  53221319963, 53018176068, 52814335401, 52609797039, 52404559997, 52198623225, 51991985609, 51784646128, 51576603533, 51367856503,
  51158403648, 50948243505, 50737374708, 50525795641, 50313504608, 50100499834, 49886779723, 49672342468, 49457185774, 49241307673,
  49024706011, 48807378364, 48589322526, 48370535844, 48151015959, 47930759958, 47709765113, 47488028495, 47265547038, 47042317578,
  46818336787, 46593601168, 46368107105, 46141850828, 45914828407, 45687035760, 45458468589, 45229122596, 44998993093, 44768075181,
  44536363741, 44303853419, 44070538608, 43836413439, 43601471752, 43365707085, 43129112647, 42891681380, 42653405728, 42414277716,
  42174288917, 41933430402, 41691692690, 41449065693, 41205538643, 40961100042, 40715737472, 40469437526, 40222185655, 39973965961,
  39724760958, 39474551205, 39223314858, 38971027006, 38717657953, 38463813251, 38209500823, 37954707290, 37699413668, 37443627898,
  37187347099, 36930661967, 36673398201, 36415636088, 36157372615, 35898604730, 35639329338, 35379543300, 35119243435, 34858426516,
  34597083368, 34335216579, 34072822781, 33809898556, 33546440437, 33282444905, 33017902197, 32752814886, 32487179291, 32220991686,
  31954248263, 31686938699, 31419065555, 31150624866, 30881612576, 30612024577, 30341856694, 30071104683, 29799764229, 29527824017,
  29255286520, 28982147200, 28708401438, 28434044535, 28159071708, 27883565864, 27607595381, 27330978921, 27053726096, 26775816627,
  26497245014, 26218021044, 25938123629, 25657546975, 25376380199, 25094522109, 24811966524, 24528707168, 24244737604, 23960051275,
  23674641505, 23388518591, 23101658370, 22814053721, 22525697328, 22236599746, 21946735295, 21656096184, 21364693122, 21072499171,
  20779563524, 20485839322, 20191298309, 19895931480, 19599729557, 19302683044, 19004803051, 18706058667, 18406439611, 18105935341,
  17804534978, 17502249832, 17199045890, 16894911296, 16589833861, 16283835326, 15976886542, 15668922126, 15359982627, 15050041571,
  14739061844, 14427069305, 14114003794, 13799900735, 13484685733, 13168379989, 12850954711, 12532389076, 12212667175, 11891764734,
  11569656275, 11246322902, 10921740980, 10595886009, 10268734265, 9940253437, 9610439489, 9279237090, 8946614411, 8612537894,
  8276971805, 7939877949, 7601216546, 7260944042, 6919015010, 6575380113, 6229997903, 5882796518, 5533714158, 5182683795,
  4829631908, 4474477807, 4117133066, 3757499124, 3395470421, 3030915862, 2663694483, 2293644180, 1920575368, 1544265527,
  1164442995, 780775995, 392844060, 0]

private def eVec130 : List Nat :=
[0, 4085517, 8167117, 12244757, 16318396, 20387992, 24453506, 28514895, 32572118, 36625135,
  40673905, 44718386, 48758538, 52794321, 56825694, 60852616, 64875047, 68892947, 72906276, 76914993,
  80919059, 84918433, 88913076, 92902948, 96888010, 100868222, 104843543, 108813936, 112779361, 116739778,
  120695148, 124645433, 128590594, 132530591, 136465386, 140394941, 144319216, 148238174, 152151776, 156059983,
  159962758, 163860063, 167751859, 171638109, 175518775, 179393820, 183263205, 187126893, 190984847, 194837030,
  198683404, 202523933, 206358579, 210187306, 214010076, 217826853, 221637601, 225442283, 229240863, 233033304,
  236819570, 240599625, 244373434, 248140960, 251902167, 255657021, 259405484, 263147523, 266883101, 270612184,
  274334736, 278050722, 281760108, 285462858, 289158938, 292848313, 296530949, 300206811, 303875865, 307538077,
  311193414, 314841839, 318483321, 322117826, 325745319, 329365767, 332979137, 336585396, 340184510, 343776446,
  347361171, 350938653, 354508859, 358071755, 361627310, 365175492, 368716267, 372249604, 375775470, 379293835,
  382804665, 386307929, 389803595, 393291633, 396772010, 400244696, 403709659, 407166867, 410616292, 414057900,
  417491662, 420917548, 424335526, 427745566, 431147639, 434541713, 437927760, 441305749, 444675650, 448037433,
  451391070, 454736531, 458073786, 461402807, 464723564, 468036028, 471340171, 474635964, 477923378, 481202385,
  484472956, 487735064, 490988680, 494233776, 497470325, 500698298, 503917668, 507128408, 510330490, 513523887,
  516708572, 519884518, 523051697, 526210084, 529359652, 532500373, 535632222, 538755173, 541869199, 544974274,
  548070373, 551157469, 554235537, 557304552, 560364487, 563415319, 566457021, 569489569, 572512937, 575527102,
  578532038, 581527720, 584514125, 587491229, 590459006, 593417433, 596366486, 599306142, 602236377, 605157166,
  608068488, 610970318, 613862633, 616745411, 619618628, 622482263, 625336291, 628180691, 631015441, 633840518,
  636655900, 639461564, 642257490, 645043656, 647820039, 650586619, 653343374, 656090283, 658827325, 661554478,
  664271723, 666979037, 669676402, 672363796, 675041199, 677708592, 680365952, 683013262, 685650501, 688277650,
  690894689, 693501598, 696098358, 698684951, 701261357, 703827558, 706383534, 708929267, 711464739, 713989930,
  716504824, 719009402, 721503646, 723987538, 726461060, 728924195, 731376926, 733819235, 736251105, 738672519,
  741083460, 743483911, 745873856, 748253278, 750622161, 752980489, 755328245, 757665413, 759991979, 762307925,
  764613236, 766907898, 769191894, 771465210, 773727830, 775979739, 778220924, 780451368, 782671058, 784879979,
  787078116, 789265457, 791441987, 793607691, 795762557, 797906570, 800039718, 802161987, 804273363, 806373834,
  808463386, 810542008, 812609686, 814666408, 816712161, 818746933, 820770713, 822783487, 824785245, 826775974,
  828755663, 830724301, 832681875, 834628376, 836563792, 838488111, 840401324, 842303420, 844194387, 846074216,
  847942897, 849800419, 851646772, 853481947, 855305933, 857118722, 858920304, 860710668, 862489808, 864257712,
  866014373, 867759781, 869493928, 871216805, 872928404, 874628717, 876317736, 877995452, 879661858, 881316945,
  882960708, 884593137, 886214226, 887823968, 889422354, 891009380, 892585037, 894149319, 895702220, 897243732,
  898773851, 900292569, 901799881, 903295781, 904780263, 906253321, 907714951, 909165146, 910603901, 912031212,
  913447074, 914851481, 916244429, 917625913, 918995929, 920354473, 921701540, 923037126, 924361228, 925673842,
  926974964, 928264590, 929542718, 930809343, 932064463, 933308075, 934540176, 935760763, 936969833, 938167384,
  939353414, 940527921, 941690902, 942842355, 943982279, 945110672, 946227531, 947332857, 948426647, 949508901,
  950579617, 951638794, 952686431, 953722529, 954747086, 955760101, 956761575, 957751508, 958729899, 959696748,
  960652056, 961595823, 962528050, 963448737, 964357885, 965255494, 966141566, 967016103, 967879104, 968730572,
  969570507, 970398913, 971215789, 972021140, 972814965, 973597268, 974368050, 975127315, 975875064, 976611301,
  977336027, 978049247, 978750962, 979441177, 980119894, 980787116, 981442849, 982087094, 982719856, 983341138,
  983950946, 984549282, 985136151, 985711558, 986275507, 986828002, 987369049, 987898653, 988416817, 988923549,
  989418852, 989902732, 990375195, 990836246, 991285892, 991724137, 992150988, 992566452, 992970533, 993363239,
  993744576, 994114551, 994473170, 994820441, 995156370, 995480963, 995794230, 996096176, 996386809, 996666136,
  996934167, 997190907, 997436365, 997670549, 997893467, 998105127, 998305538, 998494708, 998672646, 998839360,
  998994859, 999139153, 999272249, 999394158, 999504887, 999604448, 999692849, 999770100, 999836210, 999891190,
  999935048, 999967796, 999989443, 1000000000, 999999477, 999987883, 999965231, 999931530, 999886791, 999831026,
  999764244, 999686458, 999597678, 999497915, 999387182, 999265489, 999132848, 998989271, 998834770, 998669356,
  998493042, 998305840, 998107763, 997898822, 997679030, 997448400, 997206944, 996954676, 996691608, 996417753,
  996133126, 995837738, 995531603, 995214736, 994887149, 994548856, 994199872, 993840209, 993469883, 993088908,
  992697297, 992295066, 991882229, 991458800, 991024794, 990580227, 990125112, 989659466, 989183304, 988696640,
  988199490, 987691870, 987173796, 986645283, 986106346, 985557003, 984997269, 984427160, 983846692, 983255883,
  982654747, 982043303, 981421567, 980789555, 980147284, 979494771, 978832035, 978159090, 977475956, 976782649,
  976079187, 975365588, 974641868, 973908046, 973164141, 972410168, 971646148, 970872098, 970088036, 969293980,
  968489949, 967675962, 966852037, 966018192, 965174447, 964320821, 963457331, 962583999, 961700841, 960807878,
  959905130, 958992614, 958070351, 957138361, 956196662, 955245275, 954284219, 953313515, 952333181, 951343238,
  950343707, 949334606, 948315957, 947287780, 946250094, 945202921, 944146281, 943080194, 942004681, 940919763,
  939825461, 938721794, 937608785, 936486453, 935354821, 934213909, 933063738, 931904329, 930735704, 929557883,
  928370889, 927174742, 925969465, 924755078, 923531603, 922299061, 921057475, 919806867, 918547256, 917278667,
  916001120, 914714637, 913419241, 912114952, 910801795, 909479789, 908148958, 906809324, 905460909, 904103736,
  902737828, 901363208, 899979898, 898587923, 897187306, 895778069, 894360238, 892933836, 891498887, 890055415,
  888603445, 887143001, 885674107, 884196789, 882711071, 881216978, 879714535, 878203767, 876684700, 875157359,
  873621770, 872077957, 870525947, 868965766, 867397438, 865820991, 864236451, 862643842, 861043192, 859434527,
  857817873, 856193256, 854560704, 852920242, 851271896, 849615695, 847951664, 846279830, 844600220, 842912861,
  841217779, 839515002, 837804557, 836086470, 834360770, 832627482, 830886634, 829138253, 827382366, 825619001,
  823848185, 822069945, 820284308, 818491302, 816690954, 814883291, 813068341, 811246131, 809416689, 807580041,
  805736216, 803885241, 802027142, 800161948, 798289686, 796410383, 794524067, 792630765, 790730504, 788823313,
  786909217, 784988245, 783060424, 781125782, 779184344, 777236140, 775281196, 773319540, 771351198, 769376198,
  767394567, 765406333, 763411522, 761410161, 759402279, 757387900, 755367054, 753339767, 751306065, 749265976,
  747219526, 745166743, 743107653, 741042283, 738970660, 736892811, 734808762, 732718539, 730622170, 728519681,
  726411099, 724296449, 722175759, 720049054, 717916361, 715777707, 713633117, 711482617, 709326235, 707163995,
  704995924, 702822048, 700642392, 698456983, 696265846, 694069007, 691866492, 689658326, 687444534, 685225144,
  683000179, 680769665, 678533628, 676292092, 674045083, 671792627, 669534764, 667271537, 665002987, 662729155,
  660450081, 658165806, 655876369, 653581811, 651282171, 648977488, 646667800, 644353147, 642033566, 639709096,
  637379773, 635045636, 632706721, 630363065, 628014705, 625661676, 623304015, 620941757, 618574938, 616203592,
  613827755, 611447461, 609062744, 606673639, 604280179, 601882398, 599480328, 597074003, 594663456, 592248719,
  589829824, 587406804, 584979689, 582548512, 580113304, 577674096, 575230918, 572783801, 570332775, 567877871,
  565419119, 562956547, 560490185, 558020063, 555546209, 553068652, 550587421, 548102543, 545614048, 543121962,
  540626313, 538127129, 535624437, 533118264, 530608636, 528095581, 525579124, 523059292, 520536111, 518009606,
  515479803, 512946728, 510410405, 507870860, 505328117, 502782201, 500233137, 497680948, 495125659, 492567293,
  490005874, 487441426, 484873972, 482303535, 479730138, 477153803, 474574554, 471992413, 469407402, 466819543,
  464228858, 461635369, 459039097, 456440063, 453838290, 451233798, 448626607, 446016740, 443404215, 440789055,
  438171278, 435550906, 432927957, 430302453, 427674412, 425043855, 422410799, 419775266, 417137273, 414496840,
  411853985, 409208727, 406561085, 403911077, 401258720, 398604034, 395947036, 393287744, 390626175, 387962348,
  385296278, 382627985, 379957484, 377284792, 374609928, 371932906, 369253745, 366572460, 363889067, 361203583,
  358516025, 355826407, 353134746, 350441057, 347745357, 345049657, 342353957, 339658257, 336962557, 334266857,
  331571157, 328875457, 326179757, 323484057, 320788357, 318092657, 315396957, 312701257, 310005557, 307309857,
  304614157, 301918457, 299222757, 296527057, 293831357, 291135657, 288439957, 285744257, 283048557, 280352857,
  277657157, 274961457, 272265757, 269570057, 266874357, 264178657, 261482957, 258787257, 256091557, 253395857,
  250700157, 248004457, 245308757, 242613057, 239917357, 237221657, 234525957, 231830257, 229134557, 226438857,
  223743157, 221047457, 218351757, 215656057, 212960357, 210264657, 207568957, 204873257, 202177557, 199481857,
  196786157, 194090457, 191394757, 188699057, 186003357, 183307657, 180611957, 177916257, 175220557, 172524857,
  169829157, 167133457, 164437757, 161742057, 159046357, 156350657, 153654957, 150959256, 148263555, 145567854,
  142872153, 140176452, 137480751, 134785050, 132089349, 129393648, 126697947, 124002246, 121306545, 118610844,
  115915143, 113219442, 110523741, 107828040, 105132339, 102436638, 99740937, 97045236, 94349535, 91653834,
  88958133, 86262432, 83566731, 80871030, 78175329, 75479628, 72783927, 70088226, 67392525, 64696824,
  62001123, 59305422, 56609721, 53914020, 51218319, 48522618, 45826917, 43131216, 40435515, 37739814,
  35044113, 32348412, 29652711, 26957010, 24261309, 21565608, 18869907, 16174206, 13478505, 10782804,
  8087103, 5391402, 2695701, 0]

private def u130 : List Nat :=
[0, 343083121, 685446736, 1027090846, 1368015451, 1708220551, 2047706146, 2386472236, 2724518821, 3061845901,
  3398453476, 3734341546, 4069510111, 4403959170, 4737688724, 5070698773, 5402989317, 5734560356, 6065411890, 6395543918,
  6724956441, 7053649459, 7381622972, 7708876979, 8035411481, 8361226478, 8686321969, 9010697955, 9334354436, 9657291411,
  9979508881, 10301006846, 10621785305, 10941844259, 11261183707, 11579803650, 11897704087, 12214885019, 12531346445, 12847088366,
  13162110781, 13476413691, 13789997095, 14102860994, 14415005387, 14726430275, 15037135657, 15347121534, 15656387905, 15964934771,
  16272762131, 16579869986, 16886258336, 17191927180, 17496876519, 17801106352, 18104616680, 18407407503, 18709478820, 19010830632,
  19311462939, 19611375741, 19910569037, 20209042828, 20506797114, 20803831895, 21100147171, 21395742942, 21690619208, 21984775969,
  22278213225, 22570930976, 22862929223, 23154207965, 23444767202, 23734606934, 24023727162, 24312127885, 24599809104, 24886770818,
  25173013028, 25458535733, 25743338934, 26027422631, 26310786823, 26593431511, 26875356695, 27156562375, 27437048550, 27716815221,
  27995862388, 28274190051, 28551798210, 28828686865, 29104856016, 29380305663, 29655035806, 29929046445, 30202337580, 30474909210,
  30746761336, 31017893958, 31288307076, 31558000690, 31826974800, 32095229406, 32362764507, 32629580104, 32895676197, 33161052785,
  33425709869, 33689647448, 33952865523, 34215364093, 34477143159, 34738202720, 34998542776, 35258163327, 35517064373, 35775245914,
  36032707950, 36289450481, 36545473507, 36800777027, 37055361042, 37309225551, 37562370555, 37814796053, 38066502045, 38317488531,
  38567755511, 38817302985, 39066130953, 39314239414, 39561628369, 39808297817, 40054247759, 40299478194, 40543989122, 40787780543,
  41030852457, 41273204864, 41514837764, 41755751157, 41995945043, 42235419421, 42474174292, 42712209655, 42949525511, 43186121860,
  43421998701, 43657156035, 43891593861, 44125312179, 44358310990, 44590590293, 44822150089, 45052990378, 45283111159, 45512512433,
  45741194200, 45969156459, 46196399211, 46422922456, 46648726194, 46873810426, 47098175151, 47321820369, 47544746081, 47766952287,
  47988438987, 48209206181, 48429253869, 48648582052, 48867190730, 49085079903, 49302249571, 49518699735, 49734430394, 49949441549,
  50163733201, 50377305349, 50590157994, 50802291136, 51013704775, 51224398912, 51434373546, 51643628679, 51852164310, 52059980439,
  52267077067, 52473454194, 52679111821, 52884049947, 53088268573, 53291767699, 53494547325, 53696607451, 53897948078, 54098569205,
  54298470833, 54497652961, 54696115590, 54893858720, 55090882351, 55287186483, 55482771116, 55677636250, 55871781885, 56065208020,
  56257914656, 56449901793, 56641169430, 56831717567, 57021546204, 57210655341, 57399044978, 57586715114, 57773665749, 57959896882,
  58145408514, 58330200644, 58514273271, 58697626396, 58880260017, 59062174135, 59243368749, 59423843858, 59603599462, 59782635561,
  59960952154, 60138549240, 60315426819, 60491584890, 60667023453, 60841742507, 61015742052, 61189022087, 61361582612, 61533423626,
  61704545128, 61874947118, 62044629596, 62213592561, 62381836012, 62549359949, 62716164371, 62882249278, 63047614670, 63212260546,
  63376186905, 63539393748, 63701881074, 63863648882, 64024697172, 64185025944, 64344635198, 64503524934, 64661695151, 64819145849,
  64975877028, 65131888689, 65287180831, 65441753454, 65595606558, 65748740144, 65901154212, 66052848762, 66203823794, 66354079309,
  66503615307, 66652431788, 66800528753, 66947906203, 67094564138, 67240502559, 67385721467, 67530220863, 67674000747, 67817061120,
  67959401984, 68101023339, 68241925187, 68382107528, 68521570364, 68660313696, 68798337525, 68935641853, 69072226681, 69208092010,
  69343237842, 69477664178, 69611371020, 69744358369, 69876626227, 70008174595, 70139003475, 70269112869, 70398502778, 70527173203,
  70655124146, 70782355609, 70908867593, 71034660099, 71159733129, 71284086684, 71407720765, 71530635373, 71652830510, 71774306176,
  71895062372, 72015099098, 72134416356, 72253014145, 72370892466, 72488051319, 72604490703, 72720210619, 72835211066, 72949492043,
  73063053550, 73175895585, 73288018148, 73399421237, 73510104851, 73620068988, 73729313647, 73837838826, 73945644522, 74052730734,
  74159097459, 74264744694, 74369672437, 74473880686, 74577369438, 74680138690, 74782188438, 74883518680, 74984129413, 75084020634,
  75183192339, 75281644525, 75379377189, 75476390328, 75572683939, 75668258018, 75763112561, 75857247566, 75950663029, 76043358948,
  76135335319, 76226592139, 76317129405, 76406947114, 76496045263, 76584423850, 76672082872, 76759022327, 76845242212, 76930742525,
  77015523265, 77099584429, 77182926016, 77265548025, 77347450454, 77428633302, 77509096569, 77588840254, 77667864356, 77746168876,
  77823753814, 77900619170, 77976764944, 78052191138, 78126897753, 78200884790, 78274152251, 78346700138, 78418528453, 78489637199,
  78560026378, 78629695994, 78698646050, 78766876550, 78834387498, 78901178898, 78967250754, 79032603071, 79097235854, 79161149109,
  79224342841, 79286817056, 79348571760, 79409606959, 79469922660, 79529518869, 79588395594, 79646552841, 79703990618, 79760708932,
  79816707790, 79871987201, 79926547172, 79980387711, 80033508826, 80085910526, 80137592818, 80188555710, 80238799211, 80288323328,
  80337128070, 80385213444, 80432579458, 80479226120, 80525153437, 80570361416, 80614850064, 80658619388, 80701669394, 80744000087,
  80785611473, 80826503557, 80866676344, 80906129837, 80944864039, 80982878953, 81020174580, 81056750921, 81092607976, 81127745744,
  81162164223, 81195863410, 81228843301, 81261103889, 81292645168, 81323467129, 81353569761, 81382953053, 81411616991, 81439561559,
  81466786742, 81493292522, 81519078880, 81544145797, 81568493252, 81592121225, 81615029694, 81637218637, 81658688032, 81679437857,
  81699468089, 81718778706, 81737369685, 81755241005, 81772392643, 81788824578, 81804536788, 81819529253, 81833801953, 81847354869,
  81860187982, 81872301275, 81883694730, 81894368331, 81904322064, 81913555914, 81922069868, 81929863915, 81936938043, 81943292244,
  81948926509, 81953840831, 81958035204, 81961509624, 81964264087, 81966298592, 81967613139, 81968207729, 81968082364, 81967237049,
  81965671789, 81963386591, 81960381464, 81956656418, 81952211465, 81947046618, 81941161891, 81934557301, 81927232865, 81919188603,
  81910424535, 81900940682, 81890737068, 81879813718, 81868170657, 81855807913, 81842725514, 81828923489, 81814401869, 81799160685,
  81783199970, 81766519758, 81749120083, 81731000980, 81712162486, 81692604637, 81672327471, 81651331025, 81629615339, 81607180451,
  81584026401, 81560153228, 81535560973, 81510249675, 81484219374, 81457470110, 81430001923, 81401814852, 81372908935, 81343284212,
  81312940720, 81281878496, 81250097576, 81217597996, 81184379789, 81150442989, 81115787627, 81080413733, 81044321336, 81007510462,
  80969981135, 80931733378, 80892767211, 80853082652, 80812679716, 80771558415, 80729718758, 80687160751, 80643884397, 80599889695,
  80555176640, 80509745223, 80463595430, 80416727244, 80369140642, 80320835596, 80271812074, 80222070036, 80171609438, 80120430228,
  80068532349, 80015915736, 79962580317, 79908526012, 79853752732, 79798260381, 79742048852, 79685118030, 79627467788, 79569097988,
  79510008482, 79450199109, 79389669694, 79328420048, 79266449967, 79203759231, 79140347602, 79076214859, 79011360800, 78945785241,
  78879488013, 78812468964, 78744727957, 78676264877, 78607079618, 78537172089, 78466542214, 78395189930, 78323115190, 78250317958,
  78176798211, 78102555940, 78027591147, 77951903846, 77875494061, 77798361829, 77720507196, 77641930219, 77562630965, 77482609509,
  77401865936, 77320400340, 77238212823, 77155303495, 77071672474, 76987319884, 76902245857, 76816450531, 76729934051, 76642696567,
  76554738236, 76466059218, 76376659679, 76286539789, 76195699722, 76104139656, 76011859773, 75918860263, 75825141327, 75730703169,
  75635545993, 75539670006, 75443075412, 75345762419, 75247731232, 75148982056, 75049515101, 74949330575, 74848428684, 74746809632,
  74644473619, 74541420843, 74437651498, 74333165776, 74227963864, 74122045946, 74015412199, 73908062797, 73799997907, 73691217692,
  73581722309, 73471511907, 73360586632, 73248946623, 73136592011, 73023522919, 72909739460, 72795241739, 72680029850, 72564103879,
  72447463900, 72330109976, 72212042158, 72093260486, 71973764988, 71853555678, 71732632557, 71610995613, 71488644820, 71365580136,
  71241801502, 71117308845, 70992102073, 70866181077, 70739545730, 70612195886, 70484131379, 70355352024, 70225857613, 70095647917,
  69964722684, 69833081639, 69700724482, 69567650887, 69433860503, 69299352949, 69164127817, 69028184670, 68891523039, 68754142425,
  68616042293, 68477222074, 68337681162, 68197418912, 68056434640, 67914727618, 67772297076, 67629142196, 67485262113, 67340655911,
  67195322618, 67049261205, 66902470584, 66754949601, 66606697033, 66457711584, 66307991880, 66157536462, 66006343778, 65854412178,
  65701739900, 65548325063, 65394165649, 65239259490, 65083604241, 64927197347, 64770040931, 64612137162, 64453488087, 64294095592,
  64133961610, 63973088037, 63811477452, 63649131074, 63486050729, 63322238206, 63157695257, 62992423597, 62826424903, 62659700815,
  62492252936, 62324082786, 62155191893, 61985581747, 61815253800, 61644209467, 61472450125, 61299977065, 61126791587, 60952894955,
  60778288392, 60602973084, 60426950128, 60250220632, 60072785665, 59894646257, 59715803398, 59536258039, 59356011091, 59175063423,
  58993415813, 58811069050, 58628023882, 58444281018, 58259841123, 58074704820, 57888873367, 57702348537, 57515130694, 57327220275,
  57138617555, 56949322767, 56759336216, 56568658043, 56377288343, 56185227896, 55992476698, 55799034697, 55604901794, 55410077839,
  55214562635, 55018355935, 54821457571, 54623867193, 54425584398, 54226608729, 54026939814, 53826577088, 53625519928, 53423767799,
  53221319964, 53018176069, 52814335402, 52609797040, 52404559998, 52198623226, 51991985610, 51784646129, 51576603534, 51367856504,
  51158403649, 50948243506, 50737374709, 50525795642, 50313504609, 50100499835, 49886779724, 49672342469, 49457185775, 49241307674,
  49024706012, 48807378365, 48589322527, 48370535845, 48151015960, 47930759959, 47709765114, 47488028496, 47265547039, 47042317579,
  46818336788, 46593601169, 46368107106, 46141850829, 45914828408, 45687035761, 45458468590, 45229122597, 44998993094, 44768075182,
  44536363742, 44303853420, 44070538609, 43836413440, 43601471753, 43365707086, 43129112648, 42891681381, 42653405729, 42414277717,
  42174288918, 41933430403, 41691692691, 41449065694, 41205538644, 40961100043, 40715737473, 40469437527, 40222185656, 39973965962,
  39724760959, 39474551206, 39223314859, 38971027007, 38717657954, 38463813252, 38209500824, 37954707291, 37699413669, 37443627899,
  37187347100, 36930661968, 36673398202, 36415636089, 36157372616, 35898604731, 35639329339, 35379543301, 35119243436, 34858426517,
  34597083369, 34335216580, 34072822782, 33809898557, 33546440438, 33282444906, 33017902198, 32752814887, 32487179292, 32220991687,
  31954248264, 31686938700, 31419065556, 31150624867, 30881612577, 30612024578, 30341856695, 30071104684, 29799764230, 29527824018,
  29255286521, 28982147201, 28708401439, 28434044536, 28159071709, 27883565865, 27607595382, 27330978922, 27053726097, 26775816628,
  26497245015, 26218021045, 25938123630, 25657546976, 25376380200, 25094522110, 24811966525, 24528707169, 24244737605, 23960051276,
  23674641506, 23388518592, 23101658371, 22814053722, 22525697329, 22236599747, 21946735296, 21656096185, 21364693123, 21072499172,
  20779563525, 20485839323, 20191298310, 19895931481, 19599729558, 19302683045, 19004803052, 18706058668, 18406439612, 18105935342,
  17804534979, 17502249833, 17199045891, 16894911297, 16589833862, 16283835327, 15976886543, 15668922127, 15359982628, 15050041572,
  14739061845, 14427069306, 14114003795, 13799900736, 13484685734, 13168379990, 12850954712, 12532389077, 12212667176, 11891764735,
  11569656276, 11246322903, 10921740981, 10595886010, 10268734266, 9940253438, 9610439490, 9279237091, 8946614412, 8612537895,
  8276971806, 7939877950, 7601216547, 7260944043, 6919015011, 6575380114, 6229997904, 5882796519, 5533714159, 5182683796,
  4829631909, 4474477808, 4117133067, 3757499125, 3395470422, 3030915863, 2663694484, 2293644181, 1920575369, 1544265528,
  1164442996, 780775996, 392844061, 0]

private def c170_m0 : List Nat :=
[0, 292017240, 583428883, 874234859, 1164435100, 1454029538, 1743018104, 2031400730, 2319177349, 2606347892,
  2892912292, 3178870482, 3464222394, 3748967961, 4033107117, 4316639795, 4599565929, 4881885452, 5163598298, 5444704402,
  5725203697, 6005096119, 6284381602, 6563060081, 6841131491, 7118595767, 7395452845, 7671702661, 7947345151, 8222380251,
  8496807897, 8770628026, 9043840575, 9316445480, 9588442679, 9859832110, 10130613710, 10400787416, 10670353167, 10939310901,
  11207660557, 11475402074, 11742535390, 12009060445, 12274977178, 12540285528, 12804985436, 13069076841, 13332559684, 13595433906,
  13857699447, 14119356248, 14380404251, 14640843397, 14900673628, 15159894885, 15418507111, 15676510248, 15933904239, 16190689027,
  16446864555, 16702430766, 16957387604, 17211735013, 17465472937, 17718601320, 17971120107, 18223029243, 18474328672, 18725018340,
  18975098193, 19224568176, 19473428236, 19721678318, 19969318370, 20216348338, 20462768168, 20708577809, 20953777207, 21198366311,
  21442345068, 21685713427, 21928471336, 22170618744, 22412155600, 22653081853, 22893397452, 23133102347, 23372196488, 23610679825,
  23848552308, 24085813888, 24322464515, 24558504141, 24793932717, 25028750194, 25262956524, 25496551659, 25729535551, 25961908152,
  26193669415, 26424819293, 26655357738, 26885284704, 27114600144, 27343304011, 27571396260, 27798876844, 28025745717, 28252002833,
  28477648147, 28702681613, 28927103186, 29150912821, 29374110472, 29596696095, 29818669646, 30040031079, 30260780351, 30480917417,
  30700442233, 30919354755, 31137654940, 31355342744, 31572418123, 31788881034, 32004731433, 32219969278, 32434594526, 32648607134,
  32862007059, 33074794259, 33286968691, 33498530314, 33709479085, 33919814963, 34129537906, 34338647872, 34547144821, 34755028711,
  34962299501, 35168957150, 35375001618, 35580432864, 35785250848, 35989455530, 36193046870, 36396024828, 36598389365, 36800140442,
  37001278020, 37201802059, 37401712522, 37601009370, 37799692564, 37997762067, 38195217841, 38392059849, 38588288054, 38783902418,
  38978902905, 39173289479, 39367062103, 39560220741, 39752765358, 39944695918, 40136012387, 40326714729, 40516802910, 40706276896,
  40895136652, 41083382145, 41271013342, 41458030210, 41644432716, 41830220827, 42015394511, 42199953737, 42383898473, 42567228688,
  42749944351, 42932045432, 43113531900, 43294403726, 43474660880, 43654303333, 43833331057, 44011744023, 44189542203, 44366725569,
  44543294094, 44719247750, 44894586512, 45069310352, 45243419245, 45416913166, 45589792089, 45762055990, 45933704844, 46104738627,
  46275157315, 46444960885, 46614149315, 46782722581, 46950680662, 47118023536, 47284751181, 47450863576, 47616360701, 47781242535,
  47945509059, 48109160253, 48272196098, 48434616575, 48596421666, 48757611352, 48918185616, 49078144441, 49237487810, 49396215706,
  49554328113, 49711825015, 49868706397, 50024972243, 50180622539, 50335657270, 50490076421, 50643879979, 50797067931, 50949640263,
  51101596962, 51252938015, 51403663410, 51553773135, 51703267179, 51852145529, 52000408175, 52148055105, 52295086309, 52441501776,
  52587301496, 52732485459, 52877053654, 53021006072, 53164342704, 53307063540, 53449168571, 53590657787, 53731531180, 53871788741,
  54011430461, 54150456331, 54288866343, 54426660488, 54563838758, 54700401143, 54836347636, 54971678228, 55106392910, 55240491673,
  55373974509, 55506841409, 55639092363, 55770727363, 55901746399, 56032149461, 56161936539, 56291107624, 56419662705, 56547601771,
  56674924810, 56801631812, 56927722764, 57053197653, 57178056467, 57302299192, 57425925814, 57548936318, 57671330688, 57793108908,
  57914270962, 58034816832, 58154746501, 58274059952, 58392757166, 58510838126, 58628302813, 58745151209, 58861383295, 58976999053,
  59091998464, 59206381510, 59320148173, 59433298434, 59545832276, 59657749681, 59769050631, 59879735109, 59989803099, 60099254583,
  60208089546, 60316307972, 60423909846, 60530895153, 60637263879, 60743016010, 60848151534, 60952670438, 61056572709, 61159858337,
  61262527311, 61364579622, 61466015260, 61566834217, 61667036485, 61766622057, 61865590927, 61963943090, 62061678542, 62158797278,
  62255299296, 62351184594, 62446453170, 62541105025, 62635140159, 62728558573, 62821360270, 62913545253, 63005113527, 63096065097,
  63186399968, 63276118148, 63365219645, 63453704467, 63541572625, 63628824129, 63715458991, 63801477223, 63886878839, 63971663853,
  64055832281, 64139384139, 64222319444, 64304638214, 64386340469, 64467426228, 64547895512, 64627748343, 64706984743, 64785604736,
  64863608346, 64940995598, 65017766519, 65093921134, 65169459472, 65244381560, 65318687428, 65392377106, 65465450624, 65537908013,
  65609749306, 65680974535, 65751583734, 65821576937, 65890954179, 65959715495, 66027860921, 66095390494, 66162304251, 66228602229,
  66294284467, 66359351004, 66423801878, 66487637129, 66550856797, 66613460922, 66675449544, 66736822704, 66797580443, 66857722802,
  66917249822, 66976161545, 67034458012, 67092139264, 67149205343, 67205656291, 67261492148, 67316712956, 67371318755, 67425309587,
  67478685491, 67531446508, 67583592677, 67635124038, 67686040629, 67736342488, 67786029653, 67835102161, 67883560048, 67931403349,
  67978632098, 68025246329, 68071246075, 68116631367, 68161402235, 68205558709, 68249100816, 68292028583, 68334342034, 68376041194,
  68417126084, 68457596724, 68497453133, 68536695328, 68575323323, 68613337131, 68650736762, 68687522224, 68723693523, 68759250663,
  68794193644, 68828522465, 68862237121, 68895337604, 68927823903, 68959696004, 68990953890, 69021597540, 69051626929, 69081042029,
  69109842807, 69138029227, 69165601247, 69192558822, 69218901902, 69244630431, 69269744348, 69294243586, 69318128073, 69341397731,
  69364052475, 69386092213, 69407516846, 69428326267, 69448520361, 69468099005, 69487062065, 69505409416, 69523140945, 69540256547,
  69556756131, 69572639615, 69587906924, 69602557993, 69616592763, 69630011184, 69642813215, 69654998821, 69666567975, 69677520658,
  69687856858, 69697576569, 69706679793, 69715166538, 69723036820, 69730290659, 69736928083, 69742949126, 69748353827, 69753142232,
  69757314391, 69760870362, 69763810208, 69766133997, 69767841803, 69768933704, 69769409783, 69769270127, 69768514829, 69767143986,
  69765157698, 69762556070, 69759339210, 69755507231, 69751060250, 69745998385, 69740321760, 69734030502, 69727124741, 69719604609,
  69711470243, 69702721780, 69693359361, 69683383133, 69672793241, 69661589833, 69649773059, 69637343072, 69624300025, 69610644074,
  69596375376, 69581494091, 69566000378, 69549894398, 69533176313, 69515846286, 69497904481, 69479351062, 69460186194, 69440410043,
  69420022773, 69399024550, 69377415539, 69355195906, 69332365814, 69308925428, 69284874912, 69260214428, 69234944139, 69209064205,
  69182574786, 69155476040, 69127768124, 69099451193, 69070525400, 69040990897, 69010847833, 68980096359, 68948736628, 68916768791,
  68884192995, 68851009384, 68817218099, 68782819277, 68747813052, 68712199553, 68675978908, 68639151242, 68601716674, 68563675318,
  68525027285, 68485772678, 68445911597, 68405444137, 68364370386, 68322690427, 68280404337, 68237512188, 68194014044, 68149909963,
  68105199998, 68059884193, 68013962589, 67967435218, 67920302105, 67872563268, 67824218716, 67775268450, 67725712463, 67675550738,
  67624783250, 67573409965, 67521430839, 67468845818, 67415654838, 67361857825, 67307454695, 67252445352, 67196829690, 67140607591,
  67083778925, 67026343550, 66968301309, 66909652036, 66850395548, 66790531650, 66730060132, 66668980770, 66607293324, 66544997540,
  66482093146, 66418579855, 66354457361, 66289725342, 66224383456, 66158431344, 66091868625, 66024694899, 65956909746, 65888512723,
  65819503364, 65749881181, 65679645660, 65608796261, 65537332418, 65465253536, 65392558993, 65319248134, 65245320275, 65170774696,
  65095610643, 65019827325, 64943423910, 64866399526, 64788753256, 64710484137, 64631591154, 64552073239, 64471929266, 64391158045,
  64309758317, 64227728748, 64145067918, 64061774314, 63977846313, 63893282160, 63808083316, 63722251223, 63635787667, 63548694583,
  63460973339, 63372625285, 63283651728, 63194053980, 63103833335, 63012991069, 62921528438, 62829446655, 62736746939, 62643430490,
  62549498491, 62454952105, 62359792450, 62264020599, 62167637659, 62070644773, 61973042956, 61874833177, 61776016496, 61676593926,
  61576566490, 61475935332, 61374701379, 61272865510, 61170428614, 61067391619, 60963755374, 60859520711, 60754688441, 60649259356,
  60543234228, 60436613841, 60329398958, 60221590292, 60113188537, 60004194398, 59894608559, 59784431748, 59673664608, 59562307669,
  59450361503, 59337826662, 59224704229, 59110994254, 58996697260, 58881813748, 58766344199, 58650289074, 58533648810, 58416423825,
  58298614515, 58180221220, 58061244292, 57941684062, 57821540838, 57700814908, 57579506535, 57457615924, 57335143295, 57212088843,
  57088452742, 56964235141, 56839436128, 56714055805, 56588094251, 56461551520, 56334427641, 56206722619, 56078436435, 55949569042,
  55820120329, 55690090200, 55559478531, 55428285174, 55296509952, 55164152662, 55031213590, 54897693422, 54763591773, 54628908318,
  54493642614, 54357794187, 54221362625, 54084347394, 53946747928, 53808564190, 53669795546, 53530441331, 53390500847, 53249973361,
  53108858106, 52967154281, 52824861150, 52681977839, 52538503436, 52394436994, 52249777631, 52104524320, 51958675994, 51812231656,
  51665190155, 51517550638, 51369311979, 51220472894, 51071032054, 50920988081, 50770339551, 50619085112, 50467223240, 50314752359,
  50161670839, 50007976996, 49853669222, 49698745720, 49543204632, 49387044040, 49230262164, 49072857064, 48914826427, 48756168191,
  48596880150, 48436959894, 48276405178, 48115213416, 47953382246, 47790908883, 47627790681, 47464024842, 47299608460, 47134538553,
  46968812014, 46802425604, 46635375992, 46467659726, 46299273232, 46130212815, 45960474612, 45790054760, 45618949092, 45447153277,
  45274662814, 45101473015, 44927578997, 44752975669, 44577657715, 44401619582, 44224855458, 44047359321, 43869124762, 43690145044,
  43510413074, 43329921368, 43148662010, 42966626608, 42783806238, 42600191405, 42415771897, 42230536728, 42044474020, 41857570842,
  41669813023, 41481184864, 41291668786, 41101244797, 40909888838, 40718145078, 40526011777, 40333548774, 40140783315, 39947620979,
  39754059963, 39560094178, 39365726049, 39170953717, 38975775302, 38780188903, 38584188213, 38387775683, 38190949352, 37993707239,
  37796047342, 37597963115, 37399447929, 37200508826, 37001152933, 36801359639, 36601122085, 36400456818, 36199356947, 35997825011,
  35795882700, 35593494237, 35390652479, 35187359918, 34983623981, 34779432463, 34574782935, 34369672927, 34164099962, 33958061520,
  33751560156, 33544593321, 33337153261, 33129237320, 32920848085, 32711982869, 32502649591, 32292834870, 32082519718, 31871712075,
  31660409056, 31448701355, 31236414668, 31023629278, 30810342171, 30596550290, 30382250537, 30167439771, 29952114808, 29736272417,
  29519903421, 29303010403, 29085589992, 28867638767, 28649153258, 28430129941, 28210559051, 27990443156, 27769778571, 27548561567,
  27326788331, 27104448538, 26881544743, 26658072977, 26434029181, 26209409242, 25984208980, 25758424147, 25532050423, 25305076489,
  25077504813, 24849330852, 24620549982, 24391157498, 24161148613, 23930606229, 23699598717, 23467944734, 23235653886, 23002705889,
  22769095236, 22534831708, 22299894211, 22064276945, 21828069020, 21591169236, 21353571406, 21115269247, 20876256314, 20636526044,
  20396071752, 20154903727, 19912997799, 19670346838, 19426943519, 19182798387, 18937885754, 18692197820, 18445745284, 18198501198,
  17950514744, 17701739053, 17452145858, 17201726143, 16950470618, 16698369774, 16445434709, 16191634499, 15936958849, 15681397204,
  15424938670, 15167594543, 14909330793, 14650135548, 14389996603, 14128935681, 13866923615, 13603895003, 13339890373, 13074883231,
  12808836441, 12541775840, 12273641244, 12004468052, 11734181842, 11462803788, 11190305069, 10916664832, 10641867135, 10365887670,
  10088700923, 9810287960, 9530625105, 9249687815, 8967452319, 8683886258, 8398985542, 8112694783, 7824982091, 7535813842,
  7245154230, 6952964983, 6659206236, 6363834341, 6066803769, 5768065070, 5467576671, 5165266568, 4861072805, 4554928174,
  4246758949, 3936484204, 3624015238, 3309253165, 2992092033, 2672400270, 2350036315, 2024837297, 1696612608, 1365138294,
  1030140546, 691284004, 348141040, 0]

private def c170_out : List Nat :=
[0, 288122781, 575644852, 862566182, 1148886739, 1434606492, 1719725411, 2004243464, 2288160620, 2571476848,
  2854192117, 3136306397, 3417819657, 3698731866, 3979042994, 4258753010, 4537861884, 4816369586, 5094276085, 5371581352,
  5648285357, 5924388069, 6199889459, 6474789498, 6749088155, 7022785401, 7295881207, 7568375544, 7840268382, 8111559692,
  8382249445, 8652337612, 8921824165, 9190709074, 9458992312, 9726673849, 9993753657, 10260231708, 10526107974, 10791382427,
  11056055038, 11320125780, 11583594625, 11846461546, 12108726515, 12370389504, 12631450487, 12891909436, 13151766324, 13411021124,
  13669673809, 13927724353, 14185172729, 14442018911, 14698262872, 14953904586, 15208944027, 15463381169, 15717215986, 15970448452,
  16223078542, 16475106231, 16726531493, 16977354302, 17227574634, 17477192464, 17726207767, 17974620518, 18222430692, 18469638265,
  18716243213, 18962245511, 19207645136, 19452442063, 19696636269, 19940227729, 20183216421, 20425602321, 20667385405, 20908565650,
  21149143033, 21389117531, 21628489122, 21867257782, 22105423489, 22342986220, 22579945953, 22816302666, 23052056337, 23287206943,
  23521754463, 23755698874, 23989040156, 24221778286, 24453913243, 24685445005, 24916373551, 25146698860, 25376420911, 25605539683,
  25834055154, 26061967304, 26289276112, 26515981558, 26742083620, 26967582278, 27192477512, 27416769301, 27640457625, 27863542463,
  28086023795, 28307901601, 28529175860, 28749846552, 28969913657, 29189377155, 29408237026, 29626493250, 29844145806, 30061194675,
  30277639836, 30493481270, 30708718956, 30923352875, 31137383006, 31350809330, 31563631827, 31775850477, 31987465260, 32198476156,
  32408883145, 32618686208, 32827885325, 33036480476, 33244471641, 33451858801, 33658641936, 33864821027, 34070396054, 34275366998,
  34479733839, 34683496558, 34886655136, 35089209553, 35291159790, 35492505828, 35693247648, 35893385230, 36092918556, 36291847607,
  36490172365, 36687892810, 36885008925, 37081520690, 37277428087, 37472731098, 37667429705, 37861523890, 38055013634, 38247898920,
  38440179730, 38631856047, 38822927853, 39013395131, 39203257863, 39392516033, 39581169624, 39769218618, 39956663000, 40143502753,
  40329737860, 40515368306, 40700394075, 40884815150, 41068631517, 41251843160, 41434450063, 41616452212, 41797849592, 41978642188,
  42158829986, 42338412971, 42517391130, 42695764449, 42873532914, 43050696512, 43227255229, 43403209053, 43578557971, 43753301970,
  43927441038, 44100975163, 44273904333, 44446228537, 44617947763, 44789062001, 44959571239, 45129475467, 45298774674, 45467468850,
  45635557985, 45803042070, 45969921095, 46136195051, 46301863930, 46466927722, 46631386419, 46795240013, 46958488496, 47121131861,
  47283170100, 47444603205, 47605431170, 47765653988, 47925271653, 48084284158, 48242691498, 48400493666, 48557690658, 48714282468,
  48870269090, 49025650520, 49180426754, 49334597787, 49488163614, 49641124232, 49793479637, 49945229825, 50096374793, 50246914538,
  50396849056, 50546178345, 50694902402, 50843021224, 50990534809, 51137443154, 51283746258, 51429444118, 51574536732, 51719024099,
  51862906217, 52006183084, 52148854698, 52290921058, 52432382163, 52573238011, 52713488601, 52853133931, 52992174000, 53130608806,
  53268438348, 53405662625, 53542281635, 53678295376, 53813703847, 53948507045, 54082704969, 54216297617, 54349284986, 54481667074,
  54613443878, 54744615395, 54875181621, 55005142554, 55134498189, 55263248522, 55391393549, 55518933265, 55645867664, 55772196741,
  55897920489, 56023038901, 56147551970, 56271459688, 56394762046, 56517459035, 56639550645, 56761036865, 56881917683, 57002193087,
  57121863064, 57240927600, 57359386682, 57477240295, 57594488424, 57711131054, 57827168170, 57942599757, 58057425798, 58171646277,
  58285261179, 58398270487, 58510674186, 58622472259, 58733664690, 58844251463, 58954232562, 59063607972, 59172377677, 59280541662,
  59388099912, 59495052413, 59601399150, 59707140110, 59812275278, 59916804642, 60020728189, 60124045907, 60226757784, 60328863809,
  60430363971, 60531258260, 60631546667, 60731229183, 60830305799, 60928776508, 61026641303, 61123900178, 61220553127, 61316600145,
  61412041228, 61506876372, 61601105574, 61694728833, 61787746147, 61880157516, 61971962940, 62063162421, 62153755960, 62243743559,
  62333125223, 62421900955, 62510070761, 62597634646, 62684592617, 62770944682, 62856690849, 62941831127, 63026365526, 63110294057,
  63193616731, 63276333561, 63358444559, 63439949740, 63520849118, 63601142709, 63680830529, 63759912596, 63838388926, 63916259539,
  63993524453, 64070183689, 64146237267, 64221685209, 64296527537, 64370764273, 64444395441, 64517421064, 64589841167, 64661655776,
  64732864916, 64803468614, 64873466897, 64942859793, 65011647330, 65079829536, 65147406441, 65214378074, 65280744466, 65346505647,
  65411661647, 65476212498, 65540158232, 65603498881, 65666234476, 65728365050, 65789890635, 65850811264, 65911126970, 65970837786,
  66029943745, 66088444879, 66146341221, 66203632805, 66260319662, 66316401826, 66371879328, 66426752201, 66481020477, 66534684187,
  66587743362, 66640198032, 66692048228, 66743293979, 66793935315, 66843972263, 66893404851, 66942233106, 66990457054, 67038076721,
  67085092130, 67131503304, 67177310266, 67222513036, 67267111634, 67311106078, 67354496386, 67397282573, 67439464653, 67481042638,
  67522016539, 67562386366, 67602152125, 67641313822, 67679871459, 67717825038, 67755174557, 67791920013, 67828061400, 67863598709,
  67898531929, 67932861046, 67966586044, 67999706902, 68032223597, 68064136103, 68095444390, 68126148424, 68156248168, 68185743581,
  68214634618, 68242921229, 68270603361, 68297680954, 68324153946, 68350022267, 68375285843, 68399944595, 68423998437, 68447447277,
  68470291017, 68492529551, 68514162767, 68535190544, 68555612754, 68575429259, 68594639911, 68613244573, 68631243115, 68648635420,
  68665421382, 68681600903, 68697173894, 68712140274, 68726499970, 68740252917, 68753399057, 68765938340, 68777870724, 68789196173,
  68799914659, 68810026160, 68819530662, 68828428157, 68836718643, 68844402124, 68851478611, 68857948121, 68863810676, 68869066304,
  68873715039, 68877756920, 68881191993, 68884020308, 68886241921, 68887856892, 68888865287, 68889267174, 68889062628, 68888251727,
  68886834553, 68884811192, 68882181734, 68878946273, 68875104906, 68870657734, 68865604861, 68859946394, 68853682444, 68846813125,
  68839338553, 68831258847, 68822574127, 68813284521, 68803390154, 68792891154, 68781787652, 68770079780, 68757767671, 68744851462,
  68731331289, 68717207291, 68702479608, 68687148380, 68671213749, 68654675857, 68637534848, 68619790865, 68601444053, 68582494556,
  68562942518, 68542788084, 68522031398, 68500672605, 68478711848, 68456149270, 68432985013, 68409219219, 68384852029, 68359883583,
  68334314019, 68308143474, 68281372084, 68253999982, 68226027300, 68197454169, 68168280716, 68138507070, 68108133363, 68077159723,
  68045586277, 68013413147, 67980640452, 67947268308, 67913296827, 67878726116, 67843556282, 67807787427, 67771419649, 67734453040,
  67696887689, 67658723678, 67619961084, 67580599980, 67540640433, 67500082504, 67458926248, 67417171714, 67374818945, 67331867977,
  67288318840, 67244171558, 67199426148, 67154082621, 67108140980, 67061601221, 67014463330, 66966727287, 66918393062, 66869460617,
  66819929905, 66769800869, 66719073443, 66667747552, 66615823109, 66563300019, 66510178175, 66456457459, 66402137744, 66347218889,
  66291700742, 66235583139, 66178865902, 66121548841, 66063631753, 66005114420, 65945996611, 65886278079, 65825958563, 65765037786,
  65703515455, 65641391260, 65578664874, 65515335953, 65451404133, 65386869032, 65321730249, 65255987362, 65189639928, 65122687483,
  65055129540, 64986965588, 64918195091, 64848817488, 64778832191, 64708238585, 64637036024, 64565223833, 64492801306, 64419767701,
  64346122243, 64271864118, 64196992474, 64121506417, 64045405009, 63968687265, 63891352149, 63813398571, 63734825384, 63655631377,
  63575815270, 63495375707, 63414311247, 63332620356, 63250301389, 63167352571, 63083775325, 62999571057, 62914741515, 62829288599,
  62743213640, 62656517953, 62569202808, 62481269482, 62392719234, 62303553304, 62213772914, 62123379241, 62032373470, 61940756768,
  61848530283, 61755695144, 61662252435, 61568203195, 61473548499, 61378289456, 61282427048, 61185962211, 61088895973, 60991229315,
  60892963227, 60794098822, 60694636994, 60594578592, 60493924473, 60392675533, 60290832591, 60188396446, 60085367880, 59981747654,
  59877536511, 59772735203, 59667344464, 59561364978, 59454797408, 59347642430, 59239900699, 59131572913, 59022659688, 58913161523,
  58803078963, 58692412531, 58581163281, 58469331236, 58356916890, 58243920717, 58130343171, 58016184684, 57901445667, 57786126511,
  57670227584, 57553749200, 57436691684, 57319055340, 57200840452, 57082047279, 56962676059, 56842726972, 56722200211, 56601095947,
  56479414327, 56357155475, 56234319454, 56110906342, 55986916192, 55862349034, 55737204873, 55611483689, 55485185438, 55358310050,
  55230857390, 55102827337, 54974219745, 54845034441, 54715271226, 54584929873, 54454010644, 54322514203, 54190440143, 54057788115,
  53924557653, 53790748262, 53656359507, 53521390832, 53385841649, 53249711898, 53113000925, 52975708042, 52837832529, 52699373633,
  52560330566, 52420702505, 52280488692, 52139688233, 51998300196, 51856323612, 51713757579, 51570601049, 51426852936, 51282512222,
  51137577737, 50992048606, 50845923685, 50699201670, 50551881211, 50403960912, 50255439329, 50106315091, 49956586655, 49806252425,
  49655310753, 49503759936, 49351598348, 49198824172, 49045435532, 48891430492, 48736807254, 48581563860, 48425697977, 48269207527,
  48112090286, 47954343825, 47795965883, 47636953856, 47477305365, 47317017606, 47156087917, 46994513482, 46832291379, 46669418610,
  46505892050, 46341708443, 46176864441, 46011356577, 45845181259, 45678334776, 45510813250, 45342612801, 45173729246, 45004158238,
  44833895260, 44662935609, 44491274385, 44318906483, 44145826571, 43972029080, 43797508183, 43622257843, 43446271635, 43269542808,
  43092064254, 42913828474, 42734827537, 42555053036, 42374496033, 42193147019, 42010995767, 41828031277, 41644241656, 41459613959,
  41274134001, 41087786069, 40900552571, 40712413501, 40523344785, 40333888268, 40144042210, 39953866450, 39763388234, 39572513141,
  39381239368, 39189560826, 38997479940, 38804994851, 38612103679, 38418804523, 38225091076, 38030965789, 37836426701, 37641471831,
  37446099177, 37250302193, 37054074250, 36857422390, 36660353740, 36462847689, 36264897378, 36066519354, 35867706726, 35668462033,
  35468806964, 35268705744, 35068151229, 34867145911, 34665697217, 34463792942, 34261430656, 34058607891, 33855322169, 33651570970,
  33447356849, 33242677256, 33037524438, 32831895739, 32625793747, 32419215774, 32212169739, 32004642261, 31796614352, 31588093952,
  31379078176, 31169657718, 30959658274, 30749160127, 30538160262, 30326655624, 30114643114, 29902119591, 29689081870, 29475526722,
  29261444969, 29046839194, 28831706026, 28616042044, 28399843778, 28183107704, 27965824057, 27747995405, 27529618063, 27310688302,
  27091202309, 26871149759, 26650533207, 26429348684, 26207592131, 25985259435, 25762346416, 25538848826, 25314762345, 25090075654,
  24864791221, 24638904503, 24412410876, 24185305635, 23957583993, 23729328851, 23500608582, 23271241842, 23041238237, 22810577482,
  22579254072, 22347277787, 22114627533, 21881297509, 21647376827, 21412764286, 21177453699, 20941438783, 20704713093, 20467270066,
  20229103017, 19990222235, 19750603550, 19510239832, 19269123756, 19027265867, 18784640477, 18541239786, 18297074493, 18052117650,
  17806418439, 17559929991, 17312624039, 17064491567, 16815523285, 16565709684, 16315061862, 16063548895, 15811160488, 15557886086,
  15303714795, 15048657911, 14792681404, 14535773402, 14277921699, 14019148020, 13759423197, 13498681827, 13236964440, 12974244541,
  12710484994, 12445711636, 12179864283, 11912978334, 11644979367, 11375888556, 11105677080, 10834324086, 10561813632, 10288121410,
  10013221906, 9737096186, 9459720574, 9181070527, 8901122274, 8619843456, 8337229982, 8053226466, 7767801017, 7480920011,
  7192547642, 6902645638, 6611174134, 6318089482, 6023346153, 5726894697, 5428693541, 5128670681, 4826764161, 4522906773,
  4217024791, 3909037289, 3598855566, 3286380736, 2971506847, 2654102327, 2334025615, 2011113840, 1685176393, 1355989322,
  1023278817, 686709518, 345853797, 0]

private def c171_out : List Nat :=
[0, 284983904, 569372059, 853164452, 1136361072, 1418961906, 1700966941, 1982376166, 2263189568, 2543407135,
  2823028855, 3102054716, 3380484706, 3658318812, 3935557023, 4212199327, 4488245711, 4763696164, 5038550674, 5312809229,
  5586471818, 5859538429, 6132009049, 6403883668, 6675162273, 6945844853, 7215931397, 7485421893, 7754316330, 8022614696,
  8290316980, 8557423170, 8823933255, 9089847224, 9355165066, 9619886770, 9884012325, 10147541719, 10410474942, 10672811983,
  10934552831, 11195697475, 11456245905, 11716198110, 11975554079, 12234313802, 12492477268, 12750044466, 13007015387, 13263390020,
  13519168354, 13774350380, 14028936087, 14282925466, 14536318506, 14789115197, 15041315530, 15292919494, 15543927080, 15794338279,
  16044153080, 16293371474, 16541993452, 16790019004, 17037448120, 17284280792, 17530517010, 17776156765, 18021200047, 18265646848,
  18509497159, 18752750971, 18995408275, 19237469062, 19478933323, 19719801050, 19960072234, 20199746866, 20438824938, 20677306442,
  20915191369, 21152479711, 21389171459, 21625266605, 21860765141, 22095667059, 22329972351, 22563681008, 22796793023, 23029308387,
  23261227093, 23492549133, 23723274498, 23953403181, 24182935174, 24411870470, 24640209060, 24867950937, 25095096093, 25321644520,
  25547596210, 25772951156, 25997709350, 26221870784, 26445435450, 26668403340, 26890774447, 27112548763, 27333726280, 27554306989,
  27774290883, 27993677954, 28212468194, 28430661595, 28648258149, 28865257848, 29081660683, 29297466646, 29512675729, 29727287924,
  29941303222, 30154721615, 30367543095, 30579767653, 30791395280, 31002425968, 31212859708, 31422696492, 31631936311, 31840579156,
  32048625019, 32256073890, 32462925761, 32669180624, 32874838469, 33079899288, 33284363071, 33488229810, 33691499496, 33894172121,
  34096247675, 34297726149, 34498607535, 34698891824, 34898579007, 35097669075, 35296162019, 35494057831, 35691356501, 35888058021,
  36084162383, 36279669577, 36474579596, 36668892430, 36862608071, 37055726511, 37248247741, 37440171753, 37631498539, 37822228090,
  38012360399, 38201895457, 38390833256, 38579173789, 38766917048, 38954063025, 39140611712, 39326563102, 39511917188, 39696673962,
  39880833418, 40064395548, 40247360345, 40429727803, 40611497914, 40792670673, 40973246073, 41153224107, 41332604770, 41511388055,
  41689573957, 41867162470, 42044153588, 42220547306, 42396343619, 42571542522, 42746144010, 42920148078, 43093554721, 43266363935,
  43438575716, 43610190060, 43781206962, 43951626419, 44121448428, 44290672985, 44459300087, 44627329731, 44794761914, 44961596633,
  45127833886, 45293473670, 45458515984, 45622960825, 45786808191, 45950058081, 46112710494, 46274765428, 46436222882, 46597082856,
  46757345348, 46917010358, 47076077886, 47234547931, 47392420494, 47549695574, 47706373172, 47862453288, 48017935922, 48172821075,
  48327108748, 48480798942, 48633891659, 48786386899, 48938284663, 49089584954, 49240287772, 49390393119, 49539900998, 49688811409,
  49837124355, 49984839838, 50131957860, 50278478423, 50424401529, 50569727180, 50714455379, 50858586127, 51002119427, 51145055282,
  51287393693, 51429134663, 51570278193, 51710824286, 51850772944, 51990124169, 52128877963, 52267034327, 52404593263, 52541554773,
  52677918858, 52813685519, 52948854757, 53083426572, 53217400966, 53350777938, 53483557489, 53615739618, 53747324324, 53878311606,
  54008701463, 54138493894, 54267688896, 54396286466, 54524286602, 54651689299, 54778494554, 54904702361, 55030312716, 55155325612,
  55279741042, 55403558999, 55526779475, 55649402461, 55771427946, 55892855920, 56013686372, 56133919290, 56253554661, 56372592473,
  56491032712, 56608875364, 56726120415, 56842767851, 56958817657, 57074269818, 57189124319, 57303381146, 57417040282, 57530101713,
  57642565423, 57754431398, 57865699622, 57976370080, 58086442757, 58195917638, 58304794709, 58413073955, 58520755362, 58627838917,
  58734324606, 58840212416, 58945502334, 59050194348, 59154288446, 59257784617, 59360682849, 59462983132, 59564685457, 59665789813,
  59766296192, 59866204585, 59965514985, 60064227384, 60162341776, 60259858155, 60356776516, 60453096853, 60548819163, 60643943443,
  60738469690, 60832397902, 60925728078, 61018460217, 61110594319, 61202130385, 61293068417, 61383408418, 61473150390, 61562294337,
  61650840264, 61738788176, 61826138079, 61912889980, 61999043886, 62084599806, 62169557749, 62253917724, 62337679742, 62420843814,
  62503409952, 62585378168, 62666748476, 62747520889, 62827695423, 62907272093, 62986250914, 63064631904, 63142415080, 63219600459,
  63296188061, 63372177904, 63447570009, 63522364395, 63596561084, 63670160097, 63743161456, 63815565183, 63887371302, 63958579837,
  64029190811, 64099204249, 64168620176, 64237438618, 64305659600, 64373283149, 64440309291, 64506738053, 64572569463, 64637803547,
  64702440334, 64766479851, 64829922126, 64892767187, 64955015062, 65016665780, 65077719369, 65138175857, 65198035272, 65257297643,
  65315962997, 65374031362, 65431502765, 65488377234, 65544654796, 65600335477, 65655419304, 65709906302, 65763796497, 65817089913,
  65869786575, 65921886506, 65973389728, 66024296264, 66074606135, 66124319361, 66173435962, 66221955956, 66269879360, 66317206190,
  66363936462, 66410070189, 66455607384, 66500548057, 66544892218, 66588639875, 66631791034, 66674345700, 66716303875, 66757665561,
  66798430756, 66838599458, 66878171661, 66917147357, 66955526536, 66993309186, 67030495292, 67067084837, 67103077800, 67138474158,
  67173273884, 67207476949, 67241083320, 67274092960, 67306505830, 67338321886, 67369541080, 67400163361, 67430188673, 67459616955,
  67488448142, 67516682165, 67544318948, 67571358411, 67597800468, 67623645027, 67648891990, 67673541252, 67697592702, 67721046222,
  67743901684, 67766158955, 67787817890, 67808878337, 67829340152, 67849203199, 67868467353, 67887132497, 67905198528, 67922665349,
  67939532873, 67955801019, 67971469714, 67986538893, 68001008499, 68014878481, 68028148795, 68040819404, 68052890279, 68064361396,
  68075232739, 68085504296, 68095176064, 68104248043, 68112720241, 68120592672, 68127865353, 68134538309, 68140611568, 68146085166,
  68150959143, 68155233544, 68158908420, 68161983825, 68164459818, 68166336463, 68167613827, 68168291982, 68168371003, 68167850969,
  68166731963, 68165014071, 68162697383, 68159781991, 68156267992, 68152155484, 68147444570, 68142135355, 68136227946, 68129722454,
  68122618989, 68114917670, 68106618612, 68097721934, 68088227757, 68078136202, 68067447394, 68056161457, 68044278519, 68031798707,
  68018722151, 68005048980, 67990779324, 67975913315, 67960451085, 67944392767, 67927738493, 67910488396, 67892642609, 67874201264,
  67855164494, 67835532431, 67815305207, 67794482952, 67773065797, 67751053871, 67728447302, 67705246217, 67681450742, 67657061002,
  67632077119, 67606499214, 67580327406, 67553561812, 67526202546, 67498249725, 67469703467, 67440563888, 67410831100, 67380505213,
  67349586332, 67318074559, 67285969993, 67253272727, 67219982855, 67186100465, 67151625642, 67116558464, 67080899006, 67044647337,
  67007803520, 66970367615, 66932339674, 66893719745, 66854507869, 66814704082, 66774308413, 66733320885, 66691741514, 66649570310,
  66606807277, 66563452412, 66519505705, 66474967137, 66429836683, 66384114308, 66337799969, 66290893614, 66243395184, 66195304608,
  66146621807, 66097346692, 66047479165, 65997019116, 65945966426, 65894320965, 65842082592, 65789251154, 65735826486, 65681808411,
  65627196740, 65571991270, 65516191785, 65459798057, 65402809841, 65345226879, 65287048899, 65228275611, 65168906711, 65108941879,
  65048380776, 64987223047, 64925468317, 64863116194, 64800166266, 64736618100, 64672471244, 64607725224, 64542379543, 64476433681,
  64409887093, 64342739208, 64274989430, 64206637135, 64137681670, 64068122351, 63997958464, 63927189261, 63855813959, 63783831739,
  63711241742, 63638043069, 63564234775, 63489815871, 63414785317, 63339142020, 63262884829, 63186012531, 63108523844, 63030417411,
  62951691792, 62872345452, 62792376750, 62711783913, 62630568334, 62548731386, 62466274425, 62383199149, 62299507405, 62215200477,
  62130279632, 62044746092, 61958601088, 61871845831, 61784481516, 61696509318, 61607930369, 61518745810, 61428956762, 61338564328,
  61247569594, 61155973601, 61063777345, 60970981857, 60877588203, 60783597324, 60689010115, 60593827561, 60498050603, 60401680190,
  60304717392, 60207163065, 60109018017, 60010283067, 59910959071, 59811046810, 59710547045, 59609460519, 59507787957, 59405530063,
  59302687553, 59199261124, 59095251423, 58990659078, 58885484729, 58779728996, 58673392541, 58566475945, 58458979674, 58350904238,
  58242250127, 58133018359, 58023208926, 57912822289, 57801858890, 57690319150, 57578203469, 57465512227, 57352245783, 57238404475,
  57123988585, 57008998408, 56893434219, 56777296271, 56660584794, 56543299997, 56425442031, 56307011061, 56188007228, 56068430653,
  55948281431, 55827559599, 55706265206, 55584398280, 55461958824, 55338946816, 55215362211, 55091204939, 54966474905, 54841171948,
  54715295924, 54588846661, 54461823963, 54334227606, 54206057341, 54077313403, 53947996428, 53818105986, 53687641706, 53556603101,
  53424989655, 53292800911, 53160036292, 53026695191, 52892777524, 52758282618, 52623209766, 52487558229, 52351327234, 52214515975,
  52077123612, 51939149369, 51800592333, 51661451556, 51521726052, 51381414901, 51240517041, 51099031369, 50956956850, 50814292300,
  50671036827, 50527189272, 50382748317, 50237712598, 50092080705, 49945851182, 49799022645, 49651593538, 49503562253, 49354927131,
  49205686458, 49055838596, 48905381718, 48754313938, 48602633310, 48450338026, 48297426119, 48143895249, 47989743329, 47834968128,
  47679567211, 47523538308, 47366878812, 47209586336, 47051658073, 46893091356, 46733883365, 46574031175, 46413531784, 46252382066,
  46090578764, 45928118529, 45764997894, 45601213267, 45436760940, 45271637037, 45105837680, 44939358690, 44772195726, 44604344276,
  44435799644, 44266556939, 44096611065, 43925956701, 43754588290, 43582500019, 43409685865, 43236139419, 43061853949, 42886822368,
  42711037199, 42534490537, 42357174003, 42179078689, 42000195119, 41820513105, 41640021688, 41458709023, 41276562219, 41093567149,
  40909708170, 40724967767, 40539326029, 40352758997, 40165805896, 39978464994, 39790734551, 39602674406, 39414311805, 39225552326,
  39036394167, 38846831240, 38656865969, 38466496495, 38275720937, 38084537396, 37892939564, 37700929892, 37508506419, 37315667164,
  37122410124, 36928728755, 36734616427, 36540080182, 36345127147, 36149736711, 35953902015, 35757639606, 35560942593, 35363813515,
  35166274061, 34968288456, 34769849556, 34570959853, 34371626774, 34171838114, 33971591443, 33770884293, 33569714186, 33368078602,
  33165980096, 32963416118, 32760378915, 32556865831, 32352879454, 32148417095, 31943486675, 31738074811, 31532162517, 31325757731,
  31118857570, 30911552726, 30703668896, 30495286364, 30286402114, 30077013091, 29867116196, 29656708288, 29445786182, 29234346649,
  29022380510, 28809890350, 28596872797, 28383324430, 28169241778, 27954621319, 27739453286, 27523740249, 27307478522, 27090664375,
  26873293997, 26655357062, 26436856124, 26217787216, 25998146277, 25777929195, 25557131791, 25335749816, 25113778950, 24891207874,
  24668039056, 24444267953, 24219889941, 23994900315, 23769294288, 23543154761, 23316550107, 23089298981, 22861410991, 22632865851,
  22403658055, 22173797384, 21943262744, 21712048335, 21480243267, 21247746341, 21014551369, 20780652068, 20546041993, 20310714581,
  20074663147, 19837897980, 19600394910, 19362146806, 19123146344, 18883404070, 18642894295, 18401609219, 18159559541, 17916718312,
  17673134716, 17428761883, 17183571546, 16937554688, 16690702020, 16443004034, 16194471827, 15945074475, 15694801683, 15443642896,
  15191587220, 14938645950, 14684785058, 14429992671, 14174256583, 13917598519, 13659989310, 13401363555, 13141761782, 12881157498,
  12619513566, 12356855823, 12093124085, 11828353751, 11562470399, 11295495203, 11027399342, 10758161962, 10487767122, 10216190514,
  9943406625, 9669396519, 9394136521, 9117602089, 8839769451, 8560606247, 8280108388, 7998220486, 7714910652, 7430145260,
  7143888506, 6856102116, 6566746226, 6275777188, 5983149474, 5688813633, 5392728092, 5094820847, 4795029942, 4493288169,
  4189521802, 3883649915, 3575583807, 3265224591, 2952466316, 2637177411, 2319216313, 1998420152, 1674598320, 1347526863,
  1016931973, 682478289, 343738183, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 953 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 823 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117674187 118586390 1000000 tailC_130_1024 823 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 746299873762 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    746299873762 * 912203 ^ 300 ≤ 1 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 953, (runPrimalTours 953 130 1024 300 (gsInitList180 953)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 953) (b := 130) (epsP := 1024) (s_sub_b := 823) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117674187) (bp := 118586390) (p := 912203) (q := 1000000)
    (D := 1000000000) (A := 746299873762) (B := 1) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 953 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 783) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 953 170 44000 5 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 783) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 953 170 44000 19 u130 = c170_out := by
  have ha0 : runPrimalTours 953 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 953 170 44000 19 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 953 170 44000 t u130) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 953 170 44000 14 5 u130).trans
        ((congrArg (runPrimalTours 953 170 44000 5) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 953 171 44000 8 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 782) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 953 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 953 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 283678560 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 953 W14_D_FIN W14_EPS_172 (runCone 953 w14OuterCone c171_out) = 283678560 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 283678560 D24 (46952084 * 46952084) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 953 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 953 953 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 953 953 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 953, (gsSchedUQ24_180 953 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 953 w14OuterStages = (runPrimalTours 953 171 W14_EPS_172 8 (runPrimalTours 953 170 W14_EPS_172 19 (runPrimalTours 953 130 W14_EPS_PRE 300 (gsInitList180 953)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 953 w14OuterStages = (runPrimalTours 953 171 44000 8 (runPrimalTours 953 170 44000 19 (runPrimalTours 953 130 1024 300 (gsInitList180 953)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 953, (runPrimalTours 953 170 44000 19 (runPrimalTours 953 130 1024 300 (gsInitList180 953))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 953 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 953) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 953) (le_refl 953)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 953) (le_refl 953)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 283678560 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 953 W14_D_FIN W14_EPS_172
            (runCone 953 w14OuterCone (gsSchedUQ24_180 953 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 953 W14_D_FIN W14_EPS_172 (runCone 953 w14OuterCone c171_out) := hmono_n
      _ = 283678560 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((283678560 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((46952084 * 46952084 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
