import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 982` Hermite Multiplier (`gamma = 61104126 / 10000 = 6110.412600`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x18 -> 171x6` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `292519129` (`gamma_exact = 6110.411430 <= 6110.412600`).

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
def W14_GAMMA_NUM : Nat := 61104126
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 18 W14_EPS_172
  , .primal 171 6 W14_EPS_172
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
[0, 2477896128, 4950740480, 7418533056, 9881273856, 12338962880, 14791600128, 17239185600, 19681719296, 22119201216,
  24551631360, 26979009728, 29401336320, 31818611136, 34230834176, 36638005440, 39040124928, 41437192640, 43829208576, 46216172736,
  48598085120, 50974945728, 53346754560, 55713511616, 58075216896, 60431870400, 62783472128, 65130022080, 67471520256, 69807966656,
  72139361280, 74465704128, 76786995200, 79103234496, 81414422016, 83720557760, 86021641728, 88317673920, 90608654336, 92894582976,
  95175459840, 97451284928, 99722058240, 101987779776, 104248449536, 106504067520, 108754633728, 111000148160, 113240610816, 115476021696,
  117706380800, 119931688128, 122151943680, 124367147456, 126577299456, 128782399680, 130982448128, 133177444800, 135367389696, 137552282816,
  139732124160, 141906913728, 144076651520, 146241337536, 148400971776, 150555554240, 152705084928, 154849563840, 156988990976, 159123366336,
  161252689920, 163376961728, 165496181760, 167610350016, 169719466496, 171823531200, 173922544128, 176016505280, 178105414656, 180189272256,
  182268078080, 184341832128, 186410534400, 188474184896, 190532783616, 192586330560, 194634825728, 196678269120, 198716660736, 200750000576,
  202778288640, 204801524928, 206819709440, 208832842176, 210840923136, 212843952320, 214841929728, 216834855360, 218822729216, 220805551296,
  222783321600, 224756040128, 226723706880, 228686321856, 230643885056, 232596396480, 234543856128, 236486264000, 238423620096, 240355924416,
  242283176960, 244205377728, 246122526720, 248034623936, 249941669376, 251843663040, 253740604928, 255632495040, 257519333376, 259401119936,
  261277854720, 263149537728, 265016168960, 266877748416, 268734276096, 270585752000, 272432176128, 274273548480, 276109869056, 277941137856,
  279767354880, 281588520128, 283404633600, 285215695296, 287021705216, 288822663360, 290618569728, 292409424320, 294195227136, 295975978176,
  297751677440, 299522324928, 301287920640, 303048464576, 304803956736, 306554397120, 308299785728, 310040122560, 311775407616, 313505640896,
  315230822400, 316950952128, 318666030080, 320376056256, 322081030656, 323780953280, 325475824128, 327165643200, 328850410496, 330530126016,
  332204789760, 333874401728, 335538961920, 337198470336, 338852926976, 340502331840, 342146684928, 343785986240, 345420235776, 347049433536,
  348673579520, 350292673728, 351906716160, 353515706816, 355119645696, 356718532800, 358312368128, 359901151680, 361484883456, 363063563456,
  364637191680, 366205768128, 367769292800, 369327765696, 370881186816, 372429556160, 373972873728, 375511139520, 377044353536, 378572515776,
  380095626240, 381613684928, 383126691840, 384634646976, 386137550336, 387635401920, 389128201728, 390615949760, 392098646016, 393576290496,
  395048883200, 396516424128, 397978913280, 399436350656, 400888736256, 402336070080, 403778352128, 405215582400, 406647760896, 408074887616,
  409496962560, 410913985728, 412325957120, 413732876736, 415134744576, 416531560640, 417923324928, 419310037440, 420691698176, 422068307136,
  423439864320, 424806369728, 426167823360, 427524225216, 428875575296, 430221873600, 431563120128, 432899314880, 434230457856, 435556549056,
  436877588480, 438193576128, 439504512000, 440810396096, 442111228416, 443407008960, 444697737728, 445983414720, 447264039936, 448539613376,
  449810135040, 451075604928, 452336023040, 453591389376, 454841703936, 456086966720, 457327177728, 458562336960, 459792444416, 461017500096,
  462237504000, 463452456128, 464662356480, 465867205056, 467067001856, 468261746880, 469451440128, 470636081600, 471815671296, 472990209216,
  474159695360, 475324129728, 476483512320, 477637843136, 478787122176, 479931349440, 481070524928, 482204648640, 483333720576, 484457740736,
  485576709120, 486690625728, 487799490560, 488903303616, 490002064896, 491095774400, 492184432128, 493268038080, 494346592256, 495420094656,
  496488545280, 497551944128, 498610291200, 499663586496, 500711830016, 501755021760, 502793161728, 503826249920, 504854286336, 505877270976,
  506895203840, 507908084928, 508915914240, 509918691776, 510916417536, 511909091520, 512896713728, 513879284160, 514856802816, 515829269696,
  516796684800, 517759048128, 518716359680, 519668619456, 520615827456, 521557983680, 522495088128, 523427140800, 524354141696, 525276090816,
  526192988160, 527104833728, 528011627520, 528913369536, 529810059776, 530701698240, 531588284928, 532469819840, 533346302976, 534217734336,
  535084113920, 535945441728, 536801717760, 537652942016, 538499114496, 539340235200, 540176304128, 541007321280, 541833286656, 542654200256,
  543470062080, 544280872128, 545086630400, 545887336896, 546682991616, 547473594560, 548259145728, 549039645120, 549815092736, 550585488576,
  551350832640, 552111124928, 552866365440, 553616554176, 554361691136, 555101776320, 555836809728, 556566791360, 557291721216, 558011599296,
  558726425600, 559436200128, 560140922880, 560840593856, 561535213056, 562224780480, 562909296128, 563588760000, 564263172096, 564932532416,
  565596840960, 566256097728, 566910302720, 567559455936, 568203557376, 568842607040, 569476604928, 570105551040, 570729445376, 571348287936,
  571962078720, 572570817728, 573174504960, 573773140416, 574366724096, 574955256000, 575538736128, 576117164480, 576690541056, 577258865856,
  577822138880, 578380360128, 578933529600, 579481647296, 580024713216, 580562727360, 581095689728, 581623600320, 582146459136, 582664266176,
  583177021440, 583684724928, 584187376640, 584684976576, 585177524736, 585665021120, 586147465728, 586624858560, 587097199616, 587564488896,
  588026726400, 588483912128, 588936046080, 589383128256, 589825158656, 590262137280, 590694064128, 591120939200, 591542762496, 591959534016,
  592371253760, 592777921728, 593179537920, 593576102336, 593967614976, 594354075840, 594735484928, 595111842240, 595483147776, 595849401536,
  596210603520, 596566753728, 596917852160, 597263898816, 597604893696, 597940836800, 598271728128, 598597567680, 598918355456, 599234091456,
  599544775680, 599850408128, 600150988800, 600446517696, 600736994816, 601022420160, 601302793728, 601578115520, 601848385536, 602113603776,
  602373770240, 602628884928, 602878947840, 603123958976, 603363918336, 603598825920, 603828681728, 604053485760, 604273238016, 604487938496,
  604697587200, 604902184128, 605101729280, 605296222656, 605485664256, 605670054080, 605849392128, 606023678400, 606192912896, 606357095616,
  606516226560, 606670305728, 606819333120, 606963308736, 607102232576, 607236104640, 607364924928, 607488693440, 607607410176, 607721075136,
  607829688320, 607933249728, 608031759360, 608125217216, 608213623296, 608296977600, 608375280128, 608448530880, 608516729856, 608579877056,
  608637972480, 608691016128, 608739008000, 608781948096, 608819836416, 608852672960, 608880457728, 608903190720, 608920871936, 608933501376,
  608941079040, 608943604928, 608941079040, 608933501376, 608920871936, 608903190720, 608880457728, 608852672960, 608819836416, 608781948096,
  608739008000, 608691016128, 608637972480, 608579877056, 608516729856, 608448530880, 608375280128, 608296977600, 608213623296, 608125217216,
  608031759360, 607933249728, 607829688320, 607721075136, 607607410176, 607488693440, 607364924928, 607236104640, 607102232576, 606963308736,
  606819333120, 606670305728, 606516226560, 606357095616, 606192912896, 606023678400, 605849392128, 605670054080, 605485664256, 605296222656,
  605101729280, 604902184128, 604697587200, 604487938496, 604273238016, 604053485760, 603828681728, 603598825920, 603363918336, 603123958976,
  602878947840, 602628884928, 602373770240, 602113603776, 601848385536, 601578115520, 601302793728, 601022420160, 600736994816, 600446517696,
  600150988800, 599850408128, 599544775680, 599234091456, 598918355456, 598597567680, 598271728128, 597940836800, 597604893696, 597263898816,
  596917852160, 596566753728, 596210603520, 595849401536, 595483147776, 595111842240, 594735484928, 594354075840, 593967614976, 593576102336,
  593179537920, 592777921728, 592371253760, 591959534016, 591542762496, 591120939200, 590694064128, 590262137280, 589825158656, 589383128256,
  588936046080, 588483912128, 588026726400, 587564488896, 587097199616, 586624858560, 586147465728, 585665021120, 585177524736, 584684976576,
  584187376640, 583684724928, 583177021440, 582664266176, 582146459136, 581623600320, 581095689728, 580562727360, 580024713216, 579481647296,
  578933529600, 578380360128, 577822138880, 577258865856, 576690541056, 576117164480, 575538736128, 574955256000, 574366724096, 573773140416,
  573174504960, 572570817728, 571962078720, 571348287936, 570729445376, 570105551040, 569476604928, 568842607040, 568203557376, 567559455936,
  566910302720, 566256097728, 565596840960, 564932532416, 564263172096, 563588760000, 562909296128, 562224780480, 561535213056, 560840593856,
  560140922880, 559436200128, 558726425600, 558011599296, 557291721216, 556566791360, 555836809728, 555101776320, 554361691136, 553616554176,
  552866365440, 552111124928, 551350832640, 550585488576, 549815092736, 549039645120, 548259145728, 547473594560, 546682991616, 545887336896,
  545086630400, 544280872128, 543470062080, 542654200256, 541833286656, 541007321280, 540176304128, 539340235200, 538499114496, 537652942016,
  536801717760, 535945441728, 535084113920, 534217734336, 533346302976, 532469819840, 531588284928, 530701698240, 529810059776, 528913369536,
  528011627520, 527104833728, 526192988160, 525276090816, 524354141696, 523427140800, 522495088128, 521557983680, 520615827456, 519668619456,
  518716359680, 517759048128, 516796684800, 515829269696, 514856802816, 513879284160, 512896713728, 511909091520, 510916417536, 509918691776,
  508915914240, 507908084928, 506895203840, 505877270976, 504854286336, 503826249920, 502793161728, 501755021760, 500711830016, 499663586496,
  498610291200, 497551944128, 496488545280, 495420094656, 494346592256, 493268038080, 492184432128, 491095774400, 490002064896, 488903303616,
  487799490560, 486690625728, 485576709120, 484457740736, 483333720576, 482204648640, 481070524928, 479931349440, 478787122176, 477637843136,
  476483512320, 475324129728, 474159695360, 472990209216, 471815671296, 470636081600, 469451440128, 468261746880, 467067001856, 465867205056,
  464662356480, 463452456128, 462237504000, 461017500096, 459792444416, 458562336960, 457327177728, 456086966720, 454841703936, 453591389376,
  452336023040, 451075604928, 449810135040, 448539613376, 447264039936, 445983414720, 444697737728, 443407008960, 442111228416, 440810396096,
  439504512000, 438193576128, 436877588480, 435556549056, 434230457856, 432899314880, 431563120128, 430221873600, 428875575296, 427524225216,
  426167823360, 424806369728, 423439864320, 422068307136, 420691698176, 419310037440, 417923324928, 416531560640, 415134744576, 413732876736,
  412325957120, 410913985728, 409496962560, 408074887616, 406647760896, 405215582400, 403778352128, 402336070080, 400888736256, 399436350656,
  397978913280, 396516424128, 395048883200, 393576290496, 392098646016, 390615949760, 389128201728, 387635401920, 386137550336, 384634646976,
  383126691840, 381613684928, 380095626240, 378572515776, 377044353536, 375511139520, 373972873728, 372429556160, 370881186816, 369327765696,
  367769292800, 366205768128, 364637191680, 363063563456, 361484883456, 359901151680, 358312368128, 356718532800, 355119645696, 353515706816,
  351906716160, 350292673728, 348673579520, 347049433536, 345420235776, 343785986240, 342146684928, 340502331840, 338852926976, 337198470336,
  335538961920, 333874401728, 332204789760, 330530126016, 328850410496, 327165643200, 325475824128, 323780953280, 322081030656, 320376056256,
  318666030080, 316950952128, 315230822400, 313505640896, 311775407616, 310040122560, 308299785728, 306554397120, 304803956736, 303048464576,
  301287920640, 299522324928, 297751677440, 295975978176, 294195227136, 292409424320, 290618569728, 288822663360, 287021705216, 285215695296,
  283404633600, 281588520128, 279767354880, 277941137856, 276109869056, 274273548480, 272432176128, 270585752000, 268734276096, 266877748416,
  265016168960, 263149537728, 261277854720, 259401119936, 257519333376, 255632495040, 253740604928, 251843663040, 249941669376, 248034623936,
  246122526720, 244205377728, 242283176960, 240355924416, 238423620096, 236486264000, 234543856128, 232596396480, 230643885056, 228686321856,
  226723706880, 224756040128, 222783321600, 220805551296, 218822729216, 216834855360, 214841929728, 212843952320, 210840923136, 208832842176,
  206819709440, 204801524928, 202778288640, 200750000576, 198716660736, 196678269120, 194634825728, 192586330560, 190532783616, 188474184896,
  186410534400, 184341832128, 182268078080, 180189272256, 178105414656, 176016505280, 173922544128, 171823531200, 169719466496, 167610350016,
  165496181760, 163376961728, 161252689920, 159123366336, 156988990976, 154849563840, 152705084928, 150555554240, 148400971776, 146241337536,
  144076651520, 141906913728, 139732124160, 137552282816, 135367389696, 133177444800, 130982448128, 128782399680, 126577299456, 124367147456,
  122151943680, 119931688128, 117706380800, 115476021696, 113240610816, 111000148160, 108754633728, 106504067520, 104248449536, 101987779776,
  99722058240, 97451284928, 95175459840, 92894582976, 90608654336, 88317673920, 86021641728, 83720557760, 81414422016, 79103234496,
  76786995200, 74465704128, 72139361280, 69807966656, 67471520256, 65130022080, 62783472128, 60431870400, 58075216896, 55713511616,
  53346754560, 50974945728, 48598085120, 46216172736, 43829208576, 41437192640, 39040124928, 36638005440, 34230834176, 31818611136,
  29401336320, 26979009728, 24551631360, 22119201216, 19681719296, 17239185600, 14791600128, 12338962880, 9881273856, 7418533056,
  4950740480, 2477896128, 0]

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

private def tailC_169_44000 : List Nat :=
[50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283, 49640045,
  49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834, 48739360, 48647499,
  48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652, 47704974, 47602348,
  47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646, 46566144, 46451052,
  46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553, 45366797, 45243136,
  45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610, 44081117, 43947570,
  43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092, 42682142, 42536933,
  42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552, 41163010, 41003976,
  40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523, 39690069, 39595536,
  39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290, 37813796, 37601635,
  37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725, 35681036, 35439910,
  35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760, 33144574, 32863765,
  32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114, 30183911, 29825491,
  29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643, 26502229, 26087431,
  25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115, 21733163, 21161145,
  20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384, 14693857, 13764184,
  12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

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
[0, 353498259, 706277013, 1058336262, 1409676006, 1760296245, 2110196979, 2459378208, 2807839932, 3155582151,
  3502604865, 3848908074, 4194491778, 4539355977, 4883500672, 5226925862, 5569631547, 5911617727, 6252884402, 6593431572,
  6933259237, 7272367397, 7610756052, 7948425202, 8285374847, 8621604987, 8957115623, 9291906754, 9625978380, 9959330501,
  10291963117, 10623876228, 10955069834, 11285543935, 11615298531, 11944333622, 12272649208, 12600245289, 12927121865, 13253278936,
  13578716502, 13903434562, 14227433117, 14550712167, 14873271712, 15195111752, 15516232287, 15836633317, 16156314841, 16475276860,
  16793519374, 17111042383, 17427845886, 17743929884, 18059294377, 18373939364, 18687864846, 19001070823, 19313557294, 19625324260,
  19936371720, 20246699675, 20556308125, 20865197069, 21173366508, 21480816441, 21787546869, 22093557791, 22398849208, 22703421119,
  23007273525, 23310406425, 23612819820, 23914513709, 24215488093, 24515742971, 24815278344, 25114094211, 25412190573, 25709567429,
  26006224780, 26302162625, 26597380965, 26891879800, 27185659129, 27478718953, 27771059271, 28062680084, 28353581392, 28643763195,
  28933225492, 29221968284, 29509991571, 29797295353, 30083879630, 30369744402, 30654889669, 30939315431, 31223021688, 31506008440,
  31788275687, 32069823429, 32350651667, 32630760400, 32910149628, 33188819352, 33466769571, 33744000286, 34020511496, 34296303202,
  34571375403, 34845728100, 35119361292, 35392274980, 35664469164, 35935943844, 36206699019, 36476734690, 36746050857, 37014647520,
  37282524679, 37549682334, 37816120485, 38081839132, 38346838275, 38611117913, 38874678047, 39137518677, 39399639803, 39661041425,
  39921723543, 40181686157, 40440929267, 40699452873, 40957256974, 41214341571, 41470706664, 41726352253, 41981278337, 42235484917,
  42488971992, 42741739563, 42993787629, 43245116191, 43495725248, 43745614800, 43994784847, 44243235389, 44490966426, 44737977958,
  44984269985, 45229842506, 45474695522, 45718829033, 45962243038, 46204937537, 46446912531, 46688168019, 46928704001, 47168520477,
  47407617447, 47645994910, 47883652867, 48120591318, 48356810262, 48592309699, 48827089630, 49061150054, 49294490971, 49527112381,
  49759014284, 49990196680, 50220659569, 50450402950, 50679426824, 50907731191, 51135316050, 51362181402, 51588327246, 51813753583,
  52038460412, 52262447734, 52485715548, 52708263855, 52930092654, 53151201946, 53371591730, 53591262007, 53810212777, 54028444039,
  54245955794, 54462748042, 54678820783, 54894174017, 55108807744, 55322721965, 55535916679, 55748391887, 55960147589, 56171183785,
  56381500475, 56591097659, 56799975338, 57008133512, 57215572181, 57422291345, 57628291004, 57833571159, 58038131810, 58241972957,
  58445094601, 58647496742, 58849179380, 59050142515, 59250386147, 59449910277, 59648714905, 59846800032, 60044165657, 60240811781,
  60436738404, 60631945526, 60826433148, 61020201270, 61213249892, 61405579014, 61597188636, 61788078758, 61978249381, 62167700504,
  62356432128, 62544444253, 62731736879, 62918310006, 63104163634, 63289297763, 63473712393, 63657407523, 63840383154, 64022639286,
  64204175918, 64384993051, 64565090684, 64744468817, 64923127450, 65101066582, 65278286214, 65454786345, 65630566974, 65805628102,
  65979969728, 66153591851, 66326494471, 66498677588, 66670141202, 66840885311, 67010909916, 67180215016, 67348800610, 67516666698,
  67683813280, 67850240355, 68015947922, 68180935981, 68345204531, 68508753572, 68671583103, 68833693124, 68995083634, 69155754632,
  69315706118, 69474938092, 69633450552, 69791243499, 69948316932, 70104670850, 70260305253, 70415220140, 70569415512, 70722891367,
  70875647705, 71027684526, 71179001830, 71329599616, 71479477884, 71628636634, 71777075865, 71924795578, 72071795772, 72218076447,
  72363637603, 72508479241, 72652601360, 72796003960, 72938687042, 73080650605, 73221894650, 73362419178, 73502224188, 73641309681,
  73779675658, 73917322119, 74054249065, 74190456496, 74325944413, 74460712817, 74594761708, 74728091088, 74860700957, 74992591316,
  75123762167, 75254213510, 75383945347, 75512957679, 75641250507, 75768823832, 75895677656, 76021811979, 76147226804, 76271922132,
  76395897964, 76519154302, 76641691147, 76763508501, 76884606365, 77004984741, 77124643630, 77243583034, 77361802955, 77479303394,
  77596084352, 77712145831, 77827487833, 77942110358, 78056013408, 78169196985, 78281661089, 78393405721, 78504430883, 78614736575,
  78724322797, 78833189550, 78941336835, 79048764652, 79155473000, 79261461880, 79366731292, 79471281235, 79575111708, 79678222711,
  79780614242, 79882286301, 79983238886, 80083471996, 80182985629, 80281779784, 80379854458, 80477209650, 80573845357, 80669761577,
  80764958308, 80859435547, 80953193292, 81046231539, 81138550286, 81230149530, 81321029268, 81411189497, 81500630214, 81589351415,
  81677353097, 81764635257, 81851197892, 81937040998, 82022164572, 82106568611, 82190253112, 82273218071, 82355463485, 82436989351,
  82517795666, 82597882427, 82677249631, 82755897276, 82833825358, 82911033876, 82987522826, 83063292207, 83138342016, 83212672251,
  83286282911, 83359173994, 83431345498, 83502797423, 83573529767, 83643542530, 83712835711, 83781409309, 83849263325, 83916397758,
  83982812609, 84048507879, 84113483569, 84177739680, 84241276213, 84304093170, 84366190553, 84427568364, 84488226606, 84548165281,
  84607384393, 84665883945, 84723663941, 84780724384, 84837065279, 84892686631, 84947588444, 85001770723, 85055233474, 85107976702,
  85160000413, 85211304613, 85261889308, 85311754505, 85360900210, 85409326430, 85457033173, 85504020445, 85550288255, 85595836609,
  85640665516, 85684774983, 85728165018, 85770835629, 85812786824, 85854018612, 85894531000, 85934323997, 85973397610, 86011751848,
  86049386718, 86086302228, 86122498386, 86157975199, 86192732674, 86226770818, 86260089637, 86292689138, 86324569327, 86355730209,
  86386171789, 86415894071, 86444897059, 86473180757, 86500745166, 86527590289, 86553716126, 86579122677, 86603809941, 86627777916,
  86651026599, 86673555985, 86695366069, 86716456843, 86736828299, 86756480427, 86775413214, 86793626647, 86811120711, 86827895390,
  86843950665, 86859286519, 86873902931, 86887799882, 86900977350, 86913435315, 86925173754, 86936192645, 86946491966, 86956071694,
  86964931807, 86973072282, 86980493097, 86987194231, 86993175661, 86998437367, 87002979328, 87006801524, 87009903936, 87012286545,
  87013949333, 87014892284, 87015115381, 87014618609, 87013401955, 87011465405, 87008808947, 87005432571, 87001336267, 86996520027,
  86990983844, 86984727713, 86977751628, 86970055587, 86961639588, 86952503631, 86942647717, 86932071848, 86920776029, 86908760265,
  86896024563, 86882568932, 86868393382, 86853497925, 86837882573, 86821547342, 86804492248, 86786717308, 86768222541, 86749007968,
  86729073611, 86708419493, 86687045639, 86664952074, 86642138826, 86618605923, 86594353394, 86569381270, 86543689582, 86517278363,
  86490147647, 86462297468, 86433727861, 86404438862, 86374430509, 86343702838, 86312255888, 86280089698, 86247204306, 86213599752,
  86179276075, 86144233316, 86108471514, 86071990709, 86034790941, 85996872249, 85958234673, 85918878252, 85878803024, 85838009027,
  85796496299, 85754264875, 85711314791, 85667646080, 85623258776, 85578152910, 85532328512, 85485785611, 85438524233, 85390544402,
  85341846141, 85292429470, 85242294407, 85191440967, 85139869162, 85087579001, 85034570490, 84980843632, 84926398426, 84871234866,
  84815352944, 84758752647, 84701433957, 84643396851, 84584641301, 84525167274, 84464974732, 84404063630, 84342433916, 84280085533,
  84217018416, 84153232493, 84088727684, 84023503900, 83957561045, 83890899012, 83823517686, 83755416940, 83686596636, 83617056626,
  83546796749, 83475816830, 83404116680, 83331696095, 83258554855, 83184692721, 83110109474, 83034804911, 82958778848, 82882031116,
  82804561563, 82726370052, 82647456468, 82567820704, 82487462670, 82406382290, 82324579502, 82242054257, 82158806520, 82074836269,
  81990143494, 81904728197, 81818590391, 81731730102, 81644147366, 81555842229, 81466814748, 81377064989, 81286593029, 81195398952,
  81103482852, 81010844831, 80917484999, 80823403473, 80728600379, 80633075847, 80536830017, 80439863033, 80342175045, 80243766209,
  80144636687, 80044786644, 79944216250, 79842925679, 79740915109, 79638184722, 79534734708, 79430565268, 79325676606, 79220068926,
  79113742434, 79006697336, 78898933839, 78790452148, 78681252468, 78571335009, 78460699979, 78349347584, 78237278027, 78124491510,
  78010988230, 77896768381, 77781832155, 77666179739, 77549811316, 77432727065, 77314927158, 77196411764, 77077181045, 76957235158,
  76836574252, 76715198473, 76593107960, 76470302844, 76346783248, 76222549285, 76097601059, 75971938666, 75845562191, 75718471708,
  75590667279, 75462148956, 75332916780, 75202970778, 75072310964, 74940937339, 74808849891, 74676048594, 74542533405, 74408304267,
  74273361106, 74137703829, 74001332329, 73864246477, 73726446129, 73587931118, 73448701259, 73308756344, 73168096144, 73026720407,
  72884628858, 72741821197, 72598297098, 72454056209, 72309098151, 72163422515, 72017028863, 71869916728, 71722085609, 71573534973,
  71424264250, 71274272834, 71123560080, 70972125304, 70819967778, 70667086732, 70513481348, 70359150761, 70204094054, 70048310257,
  69891798340, 69734557215, 69576585728, 69417882656, 69258446703, 69098276495, 68937370573, 68775727385, 68613345280, 68450222498,
  68286357156, 68121747238, 67956390574, 67790284821, 67623427423, 67455820503, 67287466229, 67118366649, 66948523650, 66777939164,
  66606615087, 66434553998, 66261757116, 66088226266, 65913963238, 65738969785, 65563247621, 65386798423, 65209623831, 65031725448,
  64853104794, 64673763397, 64493702746, 64312924295, 64131429458, 63949219612, 63766296047, 63582660065, 63398312928, 63213255861,
  63027490049, 62841016589, 62653836589, 62465951118, 62277361206, 62088067843, 61898071980, 61707374528, 61515976356, 61323878242,
  61131080975, 60937585303, 60743391934, 60548501534, 60352914727, 60156632770, 59959657436, 59761989089, 59563628165, 59364574941,
  59164829649, 58964392594, 58763263917, 58561443713, 58358932762, 58155731060, 57951838555, 57747255147, 57541980688, 57336014980,
  57129357775, 56922008907, 56713968025, 56505234726, 56295808553, 56085689134, 55874875903, 55663368239, 55451165606, 55238267267,
  55024672868, 54810381697, 54595392831, 54379705285, 54163318009, 53946229889, 53728439904, 53509946805, 53290749271, 53070845912,
  52850235265, 52628915964, 52406886393, 52184144856, 51960689577, 51736518962, 51511631203, 51286024004, 51059695399, 50832643233,
  50604865082, 50376358739, 50147121553, 49917151164, 49686444659, 49454999310, 49222812188, 48989880227, 48756200263, 48521768968,
  48286582845, 48050638278, 47813931497, 47576458572, 47338215421, 47099197746, 46859401249, 46618821242, 46377452825, 46135290881,
  45892330055, 45648564740, 45403989067, 45158596876, 44912381705, 44665336763, 44417454992, 44168728836, 43919150320, 43668711017,
  43417401998, 43165213782, 42912136281, 42658158727, 42403269622, 42147456548, 41890706098, 41633003722, 41374333524, 41114678017,
  40854017760, 40592330909, 40329592553, 40065772995, 39801477789, 39536714857, 39271470820, 39005726694, 38739490420, 38472759117,
  38205623481, 37937909211, 37669696594, 37400982617, 37131764228, 36862038331, 36591801789, 36321051419, 36049783996, 35777990344,
  35505673051, 35232828749, 34959454020, 34685545397, 34411099361, 34136106149, 33860568334, 33584482235, 33307844126, 33030650199,
  32752890131, 32474566482, 32195675288, 31916212494, 31636173991, 31355555604, 31074353089, 30792562130, 30510171414, 30227183413,
  29943593589, 29659397323, 29374589915, 29089166584, 28803210236, 28516789249, 28229722285, 27942018956, 27653658983, 27364636865,
  27074962390, 26784614470, 26493587312, 26201970032, 25909661438, 25616655349, 25322945489, 25028525420, 24733388587, 24437528313,
  24140954895, 23843644170, 23545589017, 23246782120, 22947234034, 22646919078, 22345829463, 22043975897, 21741331442, 21437945291,
  21133770585, 20828779068, 20522961735, 20216309308, 19908812291, 19600481794, 19291286906, 18981217345, 18670262571, 18358411703,
  18045676053, 17732021607, 17417436508, 17101908568, 16785459529, 16468060241, 16149645321, 15830255317, 15509863757, 15188433526,
  14865990483, 14542474468, 14217920905, 13892255399, 13565499151, 13237623369, 12908607230, 12578434824, 12247081878, 11914522915,
  11580739038, 11245706612, 10909401137, 10571798889, 10232867557, 9892603105, 9550950202, 9207877019, 8863349998, 8517333405,
  8169789045, 7820677138, 7469954129, 7117574593, 6763489191, 6407656477, 6050004587, 5690471723, 5328990856, 4965488464,
  4599883858, 4232088613, 3862004167, 3489524960, 3114519897, 2736848013, 2356347206, 1972827890, 1586067544, 1195794508,
  801677004, 403294565, 0]

private def eVec130 : List Nat :=
[0, 3940678, 7877799, 11811325, 15741218, 19667441, 23589956, 27508725, 31423711, 35334877,
  39242185, 43145598, 47045078, 50940589, 54832094, 58719556, 62602937, 66482201, 70357311, 74228232,
  78094925, 81957354, 85815484, 89669277, 93518698, 97363710, 101204277, 105040364, 108871933, 112698950,
  116521379, 120339183, 124152327, 127960776, 131764494, 135563446, 139357596, 143146909, 146931350, 150710884,
  154485476, 158255091, 162019695, 165779252, 169533727, 173283087, 177027297, 180766322, 184500128, 188228681,
  191951946, 195669891, 199382479, 203089679, 206791455, 210487775, 214178604, 217863910, 221543658, 225217815,
  228886348, 232549224, 236206409, 239857871, 243503577, 247143494, 250777589, 254405829, 258028182, 261644616,
  265255097, 268859595, 272458076, 276050508, 279636860, 283217099, 286791194, 290359113, 293920824, 297476296,
  301025497, 304568396, 308104962, 311635162, 315158968, 318676346, 322187267, 325691700, 329189613, 332680977,
  336165760, 339643933, 343115465, 346580326, 350038485, 353489913, 356934579, 360372455, 363803509, 367227713,
  370645037, 374055451, 377458926, 380855433, 384244943, 387627426, 391002854, 394371197, 397732428, 401086517,
  404433436, 407773156, 411105649, 414430886, 417748840, 421059483, 424362786, 427658722, 430947263, 434228381,
  437502049, 440768239, 444026923, 447278076, 450521669, 453757675, 456986068, 460206821, 463419907, 466625299,
  469822971, 473012896, 476195049, 479369402, 482535930, 485694607, 488845407, 491988304, 495123272, 498250286,
  501369321, 504480350, 507583349, 510678293, 513765157, 516843915, 519914543, 522977015, 526031309, 529077398,
  532115258, 535144866, 538166197, 541179227, 544183932, 547180287, 550168271, 553147857, 556119024, 559081748,
  562036005, 564981772, 567919026, 570847744, 573767904, 576679481, 579582455, 582476801, 585362499, 588239524,
  591107856, 593967472, 596818350, 599660467, 602493804, 605318337, 608134045, 610940906, 613738900, 616528005,
  619308200, 622079464, 624841776, 627595115, 630339461, 633074792, 635801090, 638518332, 641226500, 643925572,
  646615530, 649296352, 651968020, 654630514, 657283813, 659927899, 662562753, 665188354, 667804685, 670411725,
  673009457, 675597861, 678176919, 680746613, 683306923, 685857832, 688399321, 690931372, 693453968, 695967090,
  698470722, 700964844, 703449440, 705924493, 708389984, 710845898, 713292216, 715728923, 718156000, 720573433,
  722981203, 725379294, 727767691, 730146376, 732515335, 734874550, 737224006, 739563687, 741893578, 744213663,
  746523926, 748824353, 751114927, 753395635, 755666461, 757927390, 760178407, 762419499, 764650649, 766871845,
  769083072, 771284315, 773475561, 775656796, 777828005, 779989176, 782140295, 784281348, 786412321, 788533203,
  790643979, 792744637, 794835164, 796915547, 798985773, 801045831, 803095707, 805135389, 807164865, 809184124,
  811193153, 813191940, 815180474, 817158743, 819126736, 821084442, 823031848, 824968945, 826895720, 828812164,
  830718266, 832614014, 834499399, 836374409, 838239036, 840093268, 841937095, 843770508, 845593497, 847406052,
  849208163, 850999821, 852781018, 854551742, 856311986, 858061741, 859800997, 861529746, 863247979, 864955688,
  866652864, 868339499, 870015585, 871681114, 873336078, 874980469, 876614279, 878237501, 879850127, 881452150,
  883043564, 884624359, 886194531, 887754071, 889302974, 890841232, 892368839, 893885788, 895392074, 896887689,
  898372629, 899846887, 901310457, 902763334, 904205512, 905636985, 907057748, 908467797, 909867125, 911255728,
  912633601, 914000739, 915357137, 916702792, 918037698, 919361851, 920675248, 921977883, 923269753, 924550855,
  925821184, 927080737, 928329510, 929567500, 930794703, 932011117, 933216739, 934411565, 935595593, 936768820,
  937931243, 939082860, 940223669, 941353668, 942472853, 943581224, 944678778, 945765514, 946841429, 947906523,
  948960794, 950004240, 951036860, 952058654, 953069620, 954069757, 955059065, 956037543, 957005190, 957962006,
  958907990, 959843143, 960767465, 961680954, 962583612, 963475439, 964356435, 965226601, 966085936, 966934443,
  967772121, 968598972, 969414996, 970220195, 971014570, 971798122, 972570854, 973332765, 974083859, 974824137,
  975553601, 976272253, 976980095, 977677129, 978363358, 979038784, 979703410, 980357239, 981000273, 981632515,
  982253969, 982864637, 983464523, 984053630, 984631962, 985199522, 985756314, 986302341, 986837609, 987362120,
  987875879, 988378890, 988871157, 989352686, 989823480, 990283544, 990732883, 991171503, 991599407, 992016601,
  992423091, 992818881, 993203977, 993578386, 993942111, 994295160, 994637537, 994969250, 995290303, 995600704,
  995900458, 996189573, 996468053, 996735907, 996993141, 997239762, 997475776, 997701190, 997916013, 998120250,
  998313910, 998496999, 998669526, 998831498, 998982923, 999123809, 999254163, 999373994, 999483309, 999582118,
  999670428, 999748248, 999815587, 999872453, 999918855, 999954801, 999980302, 999995365, 1000000000, 999994216,
  999978024, 999951431, 999914447, 999867083, 999809348, 999741252, 999662805, 999574016, 999474896, 999365455,
  999245704, 999115652, 998975311, 998824691, 998663802, 998492655, 998311262, 998119633, 997917779, 997705711,
  997483440, 997250979, 997008338, 996755528, 996492562, 996219451, 995936206, 995642841, 995339366, 995025794,
  994702137, 994368407, 994024617, 993670779, 993306906, 992933010, 992549104, 992155202, 991751315, 991337457,
  990913642, 990479882, 990036190, 989582581, 989119068, 988645665, 988162384, 987669241, 987166249, 986653421,
  986130773, 985598319, 985056072, 984504047, 983942259, 983370722, 982789452, 982198462, 981597768, 980987385,
  980367327, 979737611, 979098250, 978449262, 977790660, 977122462, 976444681, 975757335, 975060438, 974354007,
  973638058, 972912607, 972177670, 971433263, 970679403, 969916105, 969143388, 968361267, 967569758, 966768879,
  965958647, 965139078, 964310190, 963471999, 962624524, 961767780, 960901785, 960026558, 959142115, 958248473,
  957345651, 956433667, 955512538, 954582281, 953642916, 952694459, 951736930, 950770345, 949794725, 948810086,
  947816447, 946813827, 945802244, 944781716, 943752263, 942713903, 941666656, 940610538, 939545571, 938471772,
  937389160, 936297756, 935197577, 934088643, 932970974, 931844589, 930709506, 929565746, 928413329, 927252273,
  926082598, 924904324, 923717470, 922522057, 921318104, 920105632, 918884659, 917655206, 916417294, 915170941,
  913916168, 912652996, 911381445, 910101534, 908813284, 907516715, 906211849, 904898704, 903577302, 902247663,
  900909808, 899563757, 898209531, 896847150, 895476636, 894098008, 892711288, 891316497, 889913656, 888502786,
  887083908, 885657046, 884222219, 882779451, 881328762, 879870176, 878403715, 876929401, 875447256, 873957304,
  872459566, 870954067, 869440828, 867919874, 866391227, 864854910, 863310948, 861759363, 860200179, 858633419,
  857059109, 855477270, 853887928, 852291106, 850686829, 849075120, 847456004, 845829505, 844195647, 842554455,
  840905953, 839250166, 837587119, 835916835, 834239340, 832554659, 830862816, 829163836, 827457744, 825744565,
  824024323, 822297044, 820562754, 818821476, 817073235, 815318058, 813555969, 811786994, 810011157, 808228483,
  806438999, 804642728, 802839697, 801029931, 799213454, 797390293, 795560472, 793724017, 791880953, 790031305,
  788175099, 786312360, 784443114, 782567385, 780685198, 778796580, 776901556, 775000150, 773092388, 771178296,
  769257898, 767331220, 765398286, 763459123, 761513756, 759562208, 757604507, 755640676, 753670741, 751694727,
  749712659, 747724561, 745730460, 743730380, 741724346, 739712383, 737694515, 735670768, 733641166, 731605735,
  729564498, 727517481, 725464708, 723406204, 721341994, 719272102, 717196552, 715115370, 713028578, 710936203,
  708838268, 706734798, 704625817, 702511348, 700391417, 698266047, 696135262, 693999087, 691857546, 689710661,
  687558458, 685400960, 683238191, 681070174, 678896933, 676718492, 674534875, 672346104, 670152204, 667953198,
  665749108, 663539959, 661325773, 659106574, 656882385, 654653244, 652419190, 650180259, 647936490, 645687920,
  643434586, 641176524, 638913771, 636646362, 634374335, 632097723, 629816563, 627530890, 625240737, 622946140,
  620647133, 618343750, 616036024, 613723989, 611407678, 609087124, 606762359, 604433416, 602100327, 599763124,
  597421838, 595076502, 592727145, 590373800, 588016496, 585655265, 583290136, 580921139, 578548304, 576171661,
  573791239, 571407067, 569019173, 566627588, 564232338, 561833452, 559430958, 557024884, 554615257, 552202105,
  549785455, 547365333, 544941767, 542514782, 540084406, 537650664, 535213582, 532773186, 530329501, 527882553,
  525432367, 522978967, 520522379, 518062627, 515599735, 513133727, 510664627, 508192460, 505717249, 503239016,
  500757786, 498273582, 495786425, 493296340, 490803348, 488307473, 485808735, 483307157, 480802762, 478295570,
  475785603, 473272883, 470757430, 468239266, 465718412, 463194888, 460668714, 458139912, 455608501, 453074502,
  450537934, 447998817, 445457171, 442913015, 440366369, 437817251, 435265681, 432711677, 430155259, 427596444,
  425035252, 422471700, 419905807, 417337590, 414767068, 412194259, 409619179, 407041847, 404462279, 401880494,
  399296507, 396710336, 394121998, 391531509, 388938886, 386344145, 383747303, 381148376, 378547380, 375944330,
  373339243, 370732134, 368123018, 365511912, 362898831, 360283789, 357666802, 355047884, 352427051, 349804318,
  347179698, 344553207, 341924859, 339294668, 336664477, 334034286, 331404095, 328773904, 326143713, 323513522,
  320883331, 318253140, 315622949, 312992758, 310362567, 307732376, 305102185, 302471994, 299841803, 297211612,
  294581421, 291951230, 289321039, 286690848, 284060657, 281430466, 278800275, 276170084, 273539893, 270909702,
  268279511, 265649320, 263019129, 260388938, 257758747, 255128556, 252498365, 249868174, 247237983, 244607792,
  241977601, 239347410, 236717219, 234087028, 231456837, 228826646, 226196455, 223566264, 220936073, 218305882,
  215675691, 213045500, 210415309, 207785118, 205154927, 202524736, 199894545, 197264354, 194634163, 192003972,
  189373781, 186743590, 184113399, 181483208, 178853017, 176222826, 173592635, 170962444, 168332253, 165702062,
  163071871, 160441680, 157811489, 155181298, 152551107, 149920916, 147290725, 144660534, 142030343, 139400152,
  136769961, 134139770, 131509579, 128879388, 126249197, 123619006, 120988815, 118358624, 115728433, 113098242,
  110468051, 107837860, 105207669, 102577478, 99947287, 97317096, 94686905, 92056714, 89426523, 86796332,
  84166141, 81535950, 78905759, 76275568, 73645376, 71015184, 68384992, 65754800, 63124608, 60494416,
  57864224, 55234032, 52603840, 49973648, 47343456, 44713264, 42083072, 39452880, 36822688, 34192496,
  31562304, 28932112, 26301920, 23671728, 21041536, 18411344, 15781152, 13150960, 10520768, 7890576,
  5260384, 2630192, 0]

private def u130 : List Nat :=
[0, 353498260, 706277014, 1058336263, 1409676007, 1760296246, 2110196980, 2459378209, 2807839933, 3155582152,
  3502604866, 3848908075, 4194491779, 4539355978, 4883500673, 5226925863, 5569631548, 5911617728, 6252884403, 6593431573,
  6933259238, 7272367398, 7610756053, 7948425203, 8285374848, 8621604988, 8957115624, 9291906755, 9625978381, 9959330502,
  10291963118, 10623876229, 10955069835, 11285543936, 11615298532, 11944333623, 12272649209, 12600245290, 12927121866, 13253278937,
  13578716503, 13903434563, 14227433118, 14550712168, 14873271713, 15195111753, 15516232288, 15836633318, 16156314842, 16475276861,
  16793519375, 17111042384, 17427845887, 17743929886, 18059294379, 18373939366, 18687864848, 19001070825, 19313557296, 19625324262,
  19936371722, 20246699677, 20556308127, 20865197071, 21173366510, 21480816443, 21787546871, 22093557793, 22398849210, 22703421121,
  23007273527, 23310406427, 23612819822, 23914513711, 24215488095, 24515742973, 24815278346, 25114094213, 25412190575, 25709567431,
  26006224782, 26302162627, 26597380967, 26891879802, 27185659131, 27478718955, 27771059273, 28062680086, 28353581394, 28643763197,
  28933225494, 29221968286, 29509991573, 29797295355, 30083879632, 30369744404, 30654889671, 30939315433, 31223021690, 31506008442,
  31788275689, 32069823431, 32350651669, 32630760402, 32910149630, 33188819354, 33466769573, 33744000288, 34020511498, 34296303205,
  34571375406, 34845728103, 35119361295, 35392274983, 35664469167, 35935943847, 36206699022, 36476734693, 36746050860, 37014647523,
  37282524682, 37549682337, 37816120488, 38081839135, 38346838278, 38611117916, 38874678050, 39137518680, 39399639806, 39661041428,
  39921723546, 40181686160, 40440929270, 40699452876, 40957256977, 41214341574, 41470706667, 41726352256, 41981278340, 42235484920,
  42488971995, 42741739566, 42993787632, 43245116194, 43495725251, 43745614803, 43994784850, 44243235392, 44490966429, 44737977961,
  44984269988, 45229842509, 45474695525, 45718829036, 45962243041, 46204937540, 46446912534, 46688168022, 46928704004, 47168520480,
  47407617450, 47645994913, 47883652870, 48120591321, 48356810265, 48592309702, 48827089633, 49061150057, 49294490974, 49527112384,
  49759014287, 49990196683, 50220659572, 50450402953, 50679426828, 50907731195, 51135316054, 51362181406, 51588327250, 51813753587,
  52038460416, 52262447738, 52485715552, 52708263859, 52930092658, 53151201950, 53371591734, 53591262011, 53810212781, 54028444043,
  54245955798, 54462748046, 54678820787, 54894174021, 55108807748, 55322721969, 55535916683, 55748391891, 55960147593, 56171183789,
  56381500479, 56591097663, 56799975342, 57008133516, 57215572185, 57422291349, 57628291008, 57833571163, 58038131814, 58241972961,
  58445094605, 58647496746, 58849179384, 59050142519, 59250386151, 59449910281, 59648714909, 59846800036, 60044165661, 60240811785,
  60436738408, 60631945530, 60826433152, 61020201274, 61213249896, 61405579018, 61597188640, 61788078762, 61978249385, 62167700508,
  62356432132, 62544444257, 62731736883, 62918310010, 63104163638, 63289297767, 63473712397, 63657407527, 63840383158, 64022639290,
  64204175922, 64384993055, 64565090688, 64744468821, 64923127454, 65101066586, 65278286218, 65454786349, 65630566978, 65805628106,
  65979969732, 66153591855, 66326494475, 66498677592, 66670141206, 66840885316, 67010909921, 67180215021, 67348800615, 67516666703,
  67683813285, 67850240360, 68015947927, 68180935986, 68345204536, 68508753577, 68671583108, 68833693129, 68995083639, 69155754637,
  69315706123, 69474938097, 69633450557, 69791243504, 69948316937, 70104670855, 70260305258, 70415220145, 70569415517, 70722891372,
  70875647710, 71027684531, 71179001835, 71329599621, 71479477889, 71628636639, 71777075870, 71924795583, 72071795777, 72218076452,
  72363637608, 72508479246, 72652601365, 72796003965, 72938687047, 73080650610, 73221894655, 73362419183, 73502224193, 73641309686,
  73779675663, 73917322124, 74054249070, 74190456501, 74325944418, 74460712822, 74594761713, 74728091093, 74860700962, 74992591321,
  75123762172, 75254213515, 75383945352, 75512957684, 75641250512, 75768823837, 75895677661, 76021811984, 76147226809, 76271922137,
  76395897969, 76519154307, 76641691152, 76763508506, 76884606370, 77004984746, 77124643635, 77243583039, 77361802960, 77479303399,
  77596084357, 77712145836, 77827487838, 77942110363, 78056013413, 78169196990, 78281661094, 78393405726, 78504430888, 78614736580,
  78724322802, 78833189555, 78941336840, 79048764657, 79155473005, 79261461885, 79366731297, 79471281240, 79575111713, 79678222716,
  79780614247, 79882286306, 79983238891, 80083472001, 80182985634, 80281779789, 80379854463, 80477209655, 80573845362, 80669761582,
  80764958313, 80859435552, 80953193297, 81046231544, 81138550291, 81230149535, 81321029273, 81411189502, 81500630219, 81589351420,
  81677353102, 81764635262, 81851197897, 81937041003, 82022164577, 82106568616, 82190253117, 82273218076, 82355463490, 82436989356,
  82517795671, 82597882432, 82677249636, 82755897281, 82833825363, 82911033881, 82987522831, 83063292212, 83138342021, 83212672256,
  83286282916, 83359173999, 83431345503, 83502797428, 83573529772, 83643542535, 83712835716, 83781409314, 83849263330, 83916397763,
  83982812614, 84048507884, 84113483574, 84177739685, 84241276218, 84304093175, 84366190558, 84427568369, 84488226611, 84548165286,
  84607384398, 84665883950, 84723663946, 84780724389, 84837065284, 84892686636, 84947588449, 85001770728, 85055233479, 85107976707,
  85160000418, 85211304618, 85261889313, 85311754510, 85360900215, 85409326435, 85457033178, 85504020450, 85550288260, 85595836614,
  85640665521, 85684774988, 85728165023, 85770835634, 85812786829, 85854018617, 85894531005, 85934324002, 85973397615, 86011751853,
  86049386723, 86086302233, 86122498391, 86157975204, 86192732679, 86226770823, 86260089642, 86292689143, 86324569332, 86355730214,
  86386171794, 86415894076, 86444897064, 86473180762, 86500745171, 86527590294, 86553716131, 86579122682, 86603809946, 86627777921,
  86651026604, 86673555990, 86695366074, 86716456848, 86736828304, 86756480432, 86775413219, 86793626652, 86811120716, 86827895395,
  86843950670, 86859286524, 86873902936, 86887799887, 86900977355, 86913435320, 86925173759, 86936192650, 86946491971, 86956071699,
  86964931812, 86973072287, 86980493102, 86987194236, 86993175666, 86998437372, 87002979333, 87006801529, 87009903941, 87012286550,
  87013949338, 87014892289, 87015115386, 87014618614, 87013401960, 87011465410, 87008808952, 87005432576, 87001336272, 86996520032,
  86990983849, 86984727718, 86977751633, 86970055592, 86961639593, 86952503636, 86942647722, 86932071853, 86920776034, 86908760270,
  86896024568, 86882568937, 86868393387, 86853497930, 86837882578, 86821547347, 86804492253, 86786717313, 86768222546, 86749007973,
  86729073616, 86708419498, 86687045644, 86664952079, 86642138831, 86618605928, 86594353399, 86569381275, 86543689587, 86517278368,
  86490147652, 86462297473, 86433727866, 86404438867, 86374430514, 86343702843, 86312255893, 86280089703, 86247204311, 86213599757,
  86179276080, 86144233321, 86108471519, 86071990714, 86034790946, 85996872254, 85958234678, 85918878257, 85878803029, 85838009032,
  85796496304, 85754264880, 85711314796, 85667646085, 85623258781, 85578152915, 85532328517, 85485785616, 85438524238, 85390544407,
  85341846146, 85292429475, 85242294412, 85191440972, 85139869167, 85087579006, 85034570495, 84980843637, 84926398431, 84871234871,
  84815352949, 84758752652, 84701433962, 84643396856, 84584641306, 84525167279, 84464974737, 84404063635, 84342433921, 84280085538,
  84217018421, 84153232498, 84088727689, 84023503905, 83957561050, 83890899017, 83823517691, 83755416945, 83686596641, 83617056631,
  83546796754, 83475816835, 83404116685, 83331696100, 83258554860, 83184692726, 83110109479, 83034804916, 82958778853, 82882031121,
  82804561568, 82726370057, 82647456473, 82567820709, 82487462675, 82406382295, 82324579507, 82242054262, 82158806525, 82074836274,
  81990143499, 81904728202, 81818590396, 81731730107, 81644147371, 81555842234, 81466814753, 81377064994, 81286593034, 81195398957,
  81103482857, 81010844836, 80917485004, 80823403478, 80728600384, 80633075852, 80536830022, 80439863038, 80342175050, 80243766214,
  80144636692, 80044786649, 79944216255, 79842925684, 79740915114, 79638184727, 79534734713, 79430565273, 79325676611, 79220068931,
  79113742439, 79006697341, 78898933844, 78790452153, 78681252473, 78571335014, 78460699984, 78349347589, 78237278032, 78124491515,
  78010988235, 77896768386, 77781832160, 77666179744, 77549811320, 77432727069, 77314927162, 77196411768, 77077181049, 76957235162,
  76836574256, 76715198477, 76593107964, 76470302848, 76346783252, 76222549289, 76097601063, 75971938670, 75845562195, 75718471712,
  75590667283, 75462148960, 75332916784, 75202970782, 75072310968, 74940937343, 74808849895, 74676048598, 74542533409, 74408304271,
  74273361110, 74137703833, 74001332333, 73864246481, 73726446133, 73587931122, 73448701263, 73308756348, 73168096148, 73026720411,
  72884628862, 72741821201, 72598297102, 72454056213, 72309098155, 72163422519, 72017028867, 71869916732, 71722085613, 71573534977,
  71424264254, 71274272838, 71123560084, 70972125308, 70819967782, 70667086736, 70513481352, 70359150765, 70204094058, 70048310261,
  69891798344, 69734557219, 69576585732, 69417882660, 69258446707, 69098276499, 68937370577, 68775727389, 68613345284, 68450222502,
  68286357160, 68121747242, 67956390578, 67790284825, 67623427427, 67455820507, 67287466233, 67118366653, 66948523654, 66777939168,
  66606615091, 66434554002, 66261757120, 66088226270, 65913963242, 65738969789, 65563247625, 65386798427, 65209623835, 65031725452,
  64853104798, 64673763401, 64493702750, 64312924299, 64131429462, 63949219616, 63766296051, 63582660069, 63398312932, 63213255864,
  63027490052, 62841016592, 62653836592, 62465951121, 62277361209, 62088067846, 61898071983, 61707374531, 61515976359, 61323878245,
  61131080978, 60937585306, 60743391937, 60548501537, 60352914730, 60156632773, 59959657439, 59761989092, 59563628168, 59364574944,
  59164829652, 58964392597, 58763263920, 58561443716, 58358932765, 58155731063, 57951838558, 57747255150, 57541980691, 57336014983,
  57129357778, 56922008910, 56713968028, 56505234729, 56295808556, 56085689137, 55874875906, 55663368242, 55451165609, 55238267270,
  55024672871, 54810381700, 54595392834, 54379705288, 54163318012, 53946229892, 53728439907, 53509946808, 53290749274, 53070845915,
  52850235268, 52628915967, 52406886396, 52184144859, 51960689580, 51736518965, 51511631206, 51286024007, 51059695402, 50832643236,
  50604865085, 50376358742, 50147121556, 49917151167, 49686444662, 49454999313, 49222812191, 48989880230, 48756200266, 48521768971,
  48286582848, 48050638281, 47813931500, 47576458575, 47338215424, 47099197749, 46859401252, 46618821245, 46377452828, 46135290884,
  45892330057, 45648564742, 45403989069, 45158596878, 44912381707, 44665336765, 44417454994, 44168728838, 43919150322, 43668711019,
  43417402000, 43165213784, 42912136283, 42658158729, 42403269624, 42147456550, 41890706100, 41633003724, 41374333526, 41114678019,
  40854017762, 40592330911, 40329592555, 40065772997, 39801477791, 39536714859, 39271470822, 39005726696, 38739490422, 38472759119,
  38205623483, 37937909213, 37669696596, 37400982619, 37131764230, 36862038333, 36591801791, 36321051421, 36049783998, 35777990346,
  35505673053, 35232828751, 34959454022, 34685545399, 34411099363, 34136106151, 33860568336, 33584482237, 33307844128, 33030650201,
  32752890133, 32474566484, 32195675290, 31916212496, 31636173993, 31355555606, 31074353091, 30792562132, 30510171416, 30227183415,
  29943593591, 29659397325, 29374589917, 29089166586, 28803210238, 28516789251, 28229722287, 27942018958, 27653658985, 27364636867,
  27074962392, 26784614472, 26493587314, 26201970034, 25909661440, 25616655351, 25322945490, 25028525421, 24733388588, 24437528314,
  24140954896, 23843644171, 23545589018, 23246782121, 22947234035, 22646919079, 22345829464, 22043975898, 21741331443, 21437945292,
  21133770586, 20828779069, 20522961736, 20216309309, 19908812292, 19600481795, 19291286907, 18981217346, 18670262572, 18358411704,
  18045676054, 17732021608, 17417436509, 17101908569, 16785459530, 16468060242, 16149645322, 15830255318, 15509863758, 15188433527,
  14865990484, 14542474469, 14217920906, 13892255400, 13565499152, 13237623370, 12908607231, 12578434825, 12247081879, 11914522916,
  11580739039, 11245706613, 10909401138, 10571798890, 10232867558, 9892603106, 9550950203, 9207877020, 8863349999, 8517333406,
  8169789046, 7820677139, 7469954130, 7117574594, 6763489192, 6407656478, 6050004588, 5690471724, 5328990857, 4965488465,
  4599883859, 4232088614, 3862004168, 3489524961, 3114519898, 2736848014, 2356347207, 1972827891, 1586067545, 1195794509,
  801677005, 403294566, 0]

private def c169_out : List Nat :=
[0, 331949034, 663262133, 993939016, 1323979400, 1653383005, 1982149551, 2310278759, 2637770350, 2964624046,
  3290839570, 3616416645, 3941354995, 4265654346, 4589314422, 4912334950, 5234715657, 5556456270, 5877556518, 6198016129,
  6517834833, 6837012361, 7155548444, 7473442813, 7790695201, 8107305340, 8423272965, 8738597810, 9053279610, 9367318102,
  9680713021, 9993464105, 10305571092, 10617033721, 10927851730, 11238024860, 11547552852, 11856435446, 12164672385, 12472263412,
  12779208270, 13085506703, 13391158456, 13696163274, 14000520903, 14304231091, 14607293585, 14909708133, 15211474484, 15512592387,
  15813061593, 16112881853, 16412052918, 16710574541, 17008446474, 17305668471, 17602240287, 17898161677, 18193432396, 18488052201,
  18782020848, 19075338096, 19368003703, 19660017428, 19951379030, 20242088270, 20532144910, 20821548711, 21110299435, 21398396846,
  21685840707, 21972630783, 22258766839, 22544248641, 22829075955, 23113248548, 23396766189, 23679628645, 23961835686, 24243387082,
  24524282603, 24804522021, 25084105107, 25363031634, 25641301375, 25918914103, 26195869593, 26472167620, 26747807960, 27022790390,
  27297114686, 27570780627, 27843787990, 28116136555, 28387826102, 28658856410, 28929227261, 29198938437, 29467989719, 29736380891,
  30004111736, 30271182038, 30537591583, 30803340155, 31068427541, 31332853528, 31596617903, 31859720454, 32122160970, 32383939240,
  32645055054, 32905508202, 33165298475, 33424425666, 33682889566, 33940689969, 34197826669, 34454299459, 34710108135, 34965252491,
  35219732324, 35473547431, 35726697609, 35979182656, 36231002370, 36482156551, 36732644998, 36982467512, 37231623893, 37480113944,
  37727937466, 37975094262, 38221584135, 38467406889, 38712562329, 38957050260, 39200870488, 39444022819, 39686507060, 39928323018,
  40169470501, 40409949319, 40649759280, 40888900195, 41127371873, 41365174126, 41602306766, 41838769605, 42074562455, 42309685130,
  42544137444, 42777919212, 43011030249, 43243470370, 43475239392, 43706337132, 43936763408, 44166518037, 44395600839, 44624011632,
  44851750237, 45078816473, 45305210162, 45530931126, 45755979187, 45980354167, 46204055890, 46427084180, 46649438862, 46871119760,
  47092126700, 47312459509, 47532118014, 47751102042, 47969411421, 48187045979, 48404005546, 48620289952, 48835899027, 49050832602,
  49265090508, 49478672578, 49691578644, 49903808539, 50115362098, 50326239154, 50536439543, 50745963100, 50954809662, 51162979065,
  51370471146, 51577285744, 51783422696, 51988881842, 52193663021, 52397766073, 52601190839, 52803937160, 53006004878, 53207393835,
  53408103874, 53608134838, 53807486572, 54006158919, 54204151725, 54401464836, 54598098098, 54794051357, 54989324460, 55183917255,
  55377829591, 55571061316, 55763612279, 55955482330, 56146671319, 56337179097, 56527005515, 56716150425, 56904613679, 57092395130,
  57279494631, 57465912035, 57651647196, 57836699969, 58021070209, 58204757771, 58387762511, 58570084284, 58751722948, 58932678359,
  59112950375, 59292538854, 59471443654, 59649664634, 59827201652, 60004054568, 60180223242, 60355707535, 60530507307, 60704622419,
  60878052732, 61050798109, 61222858412, 61394233503, 61564923246, 61734927505, 61904246143, 62072879025, 62240826015, 62408086979,
  62574661783, 62740550292, 62905752373, 63070267894, 63234096721, 63397238723, 63559693768, 63721461724, 63882542461, 64042935849,
  64202641757, 64361660057, 64519990619, 64677633315, 64834588017, 64990854598, 65146432930, 65301322887, 65455524343, 65609037173,
  65761861252, 65913996455, 66065442658, 66216199737, 66366267570, 66515646034, 66664335007, 66812334368, 66959643996, 67106263771,
  67252193573, 67397433283, 67541982782, 67685841951, 67829010673, 67971488831, 68113276309, 68254372990, 68394778759, 68534493502,
  68673517103, 68811849449, 68949490427, 69086439924, 69222697828, 69358264027, 69493138411, 69627320868, 69760811289, 69893609564,
  70025715585, 70157129243, 70287850430, 70417879039, 70547214963, 70675858096, 70803808333, 70931065568, 71057629696, 71183500613,
  71308678215, 71433162399, 71556953063, 71680050104, 71802453420, 71924162910, 72045178473, 72165500008, 72285127415, 72404060595,
  72522299448, 72639843876, 72756693779, 72872849060, 72988309621, 73103075364, 73217146192, 73330522008, 73443202715, 73555188217,
  73666478418, 73777073221, 73886972531, 73996176252, 74104684289, 74212496546, 74319612928, 74426033339, 74531757684, 74636785868,
  74741117796, 74844753372, 74947692500, 75049935085, 75151481031, 75252330242, 75352482621, 75451938071, 75550696495, 75648757796,
  75746121875, 75842788633, 75938757972, 76034029793, 76128603997, 76222480484, 76315659155, 76408139911, 76499922653, 76591007281,
  76681393696, 76771081799, 76860071492, 76948362676, 77035955253, 77122849126, 77209044197, 77294540370, 77379337548, 77463435635,
  77546834536, 77629534157, 77711534403, 77792835181, 77873436398, 77953337962, 78032539782, 78111041767, 78188843828, 78265945875,
  78342347820, 78418049576, 78493051056, 78567352175, 78640952848, 78713852991, 78786052522, 78857551358, 78928349418, 78998446622,
  79067842891, 79136538147, 79204532313, 79271825312, 79338417070, 79404307513, 79469496567, 79533984161, 79597770223, 79660854684,
  79723237474, 79784918526, 79845897772, 79906175147, 79965750586, 80024624024, 80082795398, 80140264646, 80197031707, 80253096520,
  80308459026, 80363119166, 80417076882, 80470332116, 80522884813, 80574734917, 80625882372, 80676327125, 80726069122, 80775108311,
  80823444639, 80871078054, 80918008505, 80964235942, 81009760314, 81054581571, 81098699664, 81142114544, 81184826162, 81226834469,
  81268139416, 81308740956, 81348639040, 81387833619, 81426324646, 81464112072, 81501195848, 81537575925, 81573252255, 81608224788,
  81642493474, 81676058262, 81708919102, 81741075941, 81772528728, 81803277409, 81833321930, 81862662236, 81891298271, 81919229977,
  81946457295, 81972980165, 81998798526, 82023912314, 82048321464, 82072025909, 82095025581, 82117320408, 82138910317, 82159795232,
  82179975074, 82199449763, 82218219214, 82236283340, 82253642051, 82270295253, 82286242848, 82301484735, 82316020807, 82329850955,
  82342975063, 82355393011, 82367104674, 82378109920, 82388408612, 82398000605, 82406885749, 82415063884, 82422534843, 82429298471,
  82435354629, 82440703194, 82445344054, 82449277110, 82452502275, 82455019473, 82456828641, 82457929725, 82458322684, 82458007487,
  82456984114, 82455252556, 82452812813, 82449664897, 82445808828, 82441244636, 82435972361, 82429992053, 82423303770, 82415907580,
  82407803558, 82398991789, 82389472366, 82379245392, 82368310978, 82356669242, 82344320309, 82331264313, 82317501395, 82303031703,
  82287855391, 82271972621, 82255383561, 82238088385, 82220087274, 82201380415, 82181968000, 82161850228, 82141027304, 82119499437,
  82097266843, 82074329742, 82050688359, 82026342924, 82001293674, 81975540848, 81949084689, 81921925444, 81894063365, 81865498708,
  81836231731, 81806262697, 81775591872, 81744219525, 81712145928, 81679371356, 81645896086, 81611720398, 81576844575, 81541268902,
  81504993665, 81468019152, 81430345654, 81391973462, 81352902870, 81313134171, 81272667661, 81231503637, 81189642395, 81147084233,
  81103829448, 81059878340, 81015231206, 80969888344, 80923850052, 80877116627, 80829688366, 80781565565, 80732748522, 80683237540,
  80633032920, 80582134961, 80530543960, 80478260211, 80425284007, 80371615637, 80317255388, 80262203547, 80206460397, 80150026218,
  80092901286, 80035085873, 79976580247, 79917384672, 79857499407, 79796924707, 79735660823, 79673707999, 79611066475, 79547736485,
  79483718258, 79419012018, 79353617981, 79287536360, 79220767362, 79153311186, 79085168024, 79016338061, 78946821474, 78876618433,
  78805729099, 78734153625, 78661892156, 78588944827, 78515311764, 78440993084, 78365988894, 78290299290, 78213924360, 78136864180,
  78059118815, 77980688318, 77901572731, 77821772082, 77741286388, 77660115652, 77578259865, 77495719003, 77412493027, 77328581885,
  77243985508, 77158703812, 77072736696, 76986084043, 76898745718, 76810721567, 76722011419, 76632615082, 76542532344, 76451762973,
  76360306716, 76268163295, 76175332411, 76081813739, 75987606928, 75892711601, 75797127353, 75700853749, 75603890325, 75506236584,
  75407891996, 75308855996, 75209127980, 75108707305, 75007593287, 74905785196, 74803282257, 74700083642, 74596188470, 74491595801,
  74386304630, 74280313884, 74173622413, 74066228982, 73958132259, 73849330803, 73739823039, 73629610842, 73518696429, 73407082165,
  73294769843, 73181761235, 73068058066, 72953662064, 72838574938, 72722798374, 72606334038, 72489183548, 72371348527, 72252830577,
  72133631279, 72013752192, 71893194828, 71771960650, 71650051155, 71527467872, 71404212201, 71280285491, 71155689182, 71030424664,
  70904493335, 70777896712, 70650636092, 70522712721, 70394127854, 70264882781, 70134978713, 70004416840, 69873198329, 69741324326,
  69608795955, 69475614349, 69341780619, 69207295824, 69072161001, 68936377195, 68799945429, 68662866769, 68525142193, 68386772562,
  68247758779, 68108101724, 67967802809, 67826862406, 67685281360, 67543060493, 67400200604, 67256702470, 67112566843, 66967794452,
  66822386004, 66676342146, 66529663537, 66382350813, 66234404585, 66085825440, 65936613941, 65786770589, 65636295899, 65485190359,
  65333454433, 65181088561, 65028093117, 64874468489, 64720215040, 64565333105, 64409822995, 64253684992, 64096919353, 63939526307,
  63781506015, 63622858651, 63463584363, 63303683268, 63143155457, 62982000990, 62820220419, 62657814697, 62494783697, 62331127350,
  62166845469, 62001937834, 61836404284, 61670244535, 61503458270, 61336045701, 61168006440, 60999340065, 60830046119, 60660124110,
  60489573510, 60318393754, 60146584341, 59974144631, 59801073945, 59627371565, 59453036839, 59278068967, 59102467109, 58926230491,
  58749358186, 58571849562, 58393703715, 58214919578, 58035496037, 57855431929, 57674726044, 57493377242, 57311384209, 57128745577,
  56945459923, 56761525768, 56576941710, 56391706153, 56205817440, 56019273851, 55832073806, 55644215562, 55455696998, 55266516246,
  55076671293, 54886159916, 54694980060, 54503129326, 54310605538, 54117406093, 53923528527, 53728970223, 53533728454, 53337800415,
  53141183174, 52943873665, 52745868729, 52547165086, 52347759328, 52147647929, 51946827190, 51745293412, 51543042588, 51340070548,
  51136372946, 50931945252, 50726782734, 50520880453, 50314233241, 50106835691, 49898682136, 49689766697, 49480083102, 49269624750,
  49058384682, 48846355544, 48633529546, 48419898420, 48205453362, 47990184991, 47774083206, 47557137126, 47339334971, 47120663903,
  46901109836, 46680657145, 46459288315, 46236983403, 46013718374, 45790063804, 45566079532, 45341792803, 45117109197, 44892026911,
  44666539856, 44440650458, 44214356857, 43987657172, 43760549504, 43533027544, 43305093744, 43076746144, 42847982761, 42618801594,
  42389196098, 42159159642, 41928699270, 41697822108, 41466507544, 41234748720, 41002562184, 40769941043, 40536887837, 40303424256,
  40069514524, 39835151497, 39600337667, 39365080461, 39129367674, 38893196876, 38656565598, 38419471364, 38181911653, 37943889019,
  37705400914, 37466439584, 37227002373, 36987091869, 36746705383, 36505850836, 36264514845, 36022678424, 35780349511, 35537525223,
  35294296252, 35050488295, 34806181636, 34561373259, 34316060108, 34070239086, 33823907051, 33577060818, 33329697158, 33081806892,
  32833392604, 32584450923, 32334978429, 32084971650, 31834427063, 31583334903, 31331697738, 31079511883, 30826773609, 30573479104,
  30319618041, 30065192976, 29810199941, 29554634875, 29298493666, 29041772134, 28784466032, 28526571039, 28268075835, 28008982889,
  27749287658, 27488985519, 27228071766, 26966541612, 26704477958, 26441949177, 26178773924, 25914961807, 25650492540, 25385360617,
  25119575819, 24853117052, 24585978516, 24318249321, 24049828268, 23780709169, 23510885741, 23240351539, 22969100000, 22697124438,
  22424435144, 22151007946, 21876835715, 21601911126, 21326244725, 21049810823, 20772601620, 20494627814, 20215862458, 19936354735,
  19656057774, 19374943310, 19093002325, 18810225530, 18526603417, 18242147083, 17956825603, 17670628683, 17383545769, 17095565965,
  16806700568, 16516915548, 16226199033, 15934538818, 15641956627, 15348423291, 15053873409, 14758347509, 14461819098, 14164251039,
  13865669169, 13566013303, 13265318841, 12963511361, 12660612037, 12356592049, 12051430542, 11745111575, 11437610840, 11128902824,
  10818968591, 10507784466, 10195325906, 9881569141, 9566481810, 9250059824, 8932247795, 8613013833, 8292324314, 7970143432,
  7646432915, 7321152898, 6994259733, 6665707892, 6335447923, 6003438254, 5669606882, 5333891849, 4996225949, 4656535454,
  4314739440, 3970749204, 3624465861, 3275783459, 2924570427, 2570685202, 2213964914, 1854218955, 1491223371, 1124704354,
  754326543, 379662310, 0]

private def c170_m0 : List Nat :=
[0, 298902089, 597201163, 894897173, 1191990070, 1488479805, 1784366329, 2079649594, 2374329551, 2668406151,
  2961879346, 3254749088, 3547015329, 3838678020, 4129737114, 4420192563, 4710044319, 4999292335, 5287936564, 5575976958,
  5863413469, 6150246051, 6436474657, 6722099240, 7007119753, 7291536150, 7575348384, 7858556409, 8141160178, 8423159646,
  8704554766, 8985345493, 9265531781, 9545113585, 9824090859, 10102463557, 10380231635, 10657395047, 10933953749, 11209907695,
  11485256841, 11760001143, 12034140556, 12307675036, 12580604539, 12852929020, 13124648436, 13395762744, 13666271899, 13936175858,
  14205474578, 14474168016, 14742256129, 15009738874, 15276616208, 15542888089, 15808554475, 16073615323, 16338070591, 16601920237,
  16865164219, 17127802496, 17389835026, 17651261768, 17912082681, 18172297724, 18431906855, 18690910035, 18949307222, 19207098377,
  19464283459, 19720862428, 19976835244, 20232201868, 20486962260, 20741116380, 20994664190, 21247605650, 21499940722, 21751669367,
  22002791546, 22253307221, 22503216354, 22752518907, 23001214842, 23249304122, 23496786709, 23743662565, 23989931654, 24235593939,
  24480649383, 24725097949, 24968939601, 25212174303, 25454802018, 25696822711, 25938236346, 26179042888, 26419242301, 26658834551,
  26897819602, 27136197419, 27373967968, 27611131215, 27847687125, 28083635664, 28318976799, 28553710495, 28787836720, 29021355439,
  29254266620, 29486570230, 29718266236, 29949354605, 30179835305, 30409708303, 30638973567, 30867631066, 31095680767, 31323122639,
  31549956651, 31776182771, 32001800968, 32226811211, 32451213469, 32675007711, 32898193907, 33120772027, 33342742040, 33564103917,
  33784857627, 34005003140, 34224540427, 34443469458, 34661790204, 34879502635, 35096606722, 35313102436, 35528989748, 35744268630,
  35958939052, 36173000985, 36386454401, 36599299272, 36811535569, 37023163263, 37234182327, 37444592732, 37654394450, 37863587453,
  38072171712, 38280147200, 38487513890, 38694271753, 38900420762, 39105960889, 39310892106, 39515214387, 39718927703, 39922032028,
  40124527334, 40326413594, 40527690782, 40728358870, 40928417831, 41127867639, 41326708267, 41524939689, 41722561878, 41919574807,
  42115978451, 42311772783, 42506957777, 42701533408, 42895499649, 43088856475, 43281603861, 43473741781, 43665270210, 43856189122,
  44046498493, 44236198298, 44425288512, 44613769111, 44801640070, 44988901365, 45175552972, 45361594868, 45547027028, 45731849429,
  45916062048, 46099664862, 46282657847, 46465040981, 46646814241, 46827977605, 47008531051, 47188474557, 47367808101, 47546531662,
  47724645219, 47902148750, 48079042235, 48255325653, 48430998983, 48606062206, 48780515301, 48954358250, 49127591032, 49300213629,
  49472226022, 49643628192, 49814420121, 49984601791, 50154173184, 50323134282, 50491485069, 50659225527, 50826355640, 50992875391,
  51158784765, 51324083745, 51488772316, 51652850463, 51816318171, 51979175425, 52141422211, 52303058514, 52464084321, 52624499619,
  52784304394, 52943498634, 53102082326, 53260055458, 53417418018, 53574169994, 53730311375, 53885842150, 54040762309, 54195071840,
  54348770734, 54501858981, 54654336571, 54806203496, 54957459746, 55108105312, 55258140187, 55407564362, 55556377829, 55704580581,
  55852172611, 55999153912, 56145524476, 56291284298, 56436433371, 56580971690, 56724899249, 56868216042, 57010922064, 57153017310,
  57294501776, 57435375457, 57575638348, 57715290446, 57854331747, 57992762246, 58130581941, 58267790828, 58404388903, 58540376164,
  58675752607, 58810518230, 58944673030, 59078217005, 59211150151, 59343472467, 59475183950, 59606284598, 59736774408, 59866653378,
  59995921506, 60124578790, 60252625227, 60380060815, 60506885551, 60633099433, 60758702459, 60883694625, 61008075929, 61131846368,
  61255005938, 61377554636, 61499492459, 61620819402, 61741535461, 61861640632, 61981134910, 62100018290, 62218290765, 62335952330,
  62453002978, 62569442702, 62685271495, 62800489348, 62915096252, 63029092197, 63142477174, 63255251171, 63367414176, 63478966177,
  63589907162, 63700237117, 63809956029, 63919063884, 64027560668, 64135446366, 64242720964, 64349384447, 64455436800, 64560878009,
  64665708059, 64769926935, 64873534622, 64976531105, 65078916370, 65180690403, 65281853190, 65382404717, 65482344970, 65581673937,
  65680391604, 65778497959, 65875992990, 65972876685, 66069149033, 66164810024, 66259859647, 66354297893, 66448124753, 66541340218,
  66633944281, 66725936935, 66817318173, 66908087989, 66998246378, 67087793336, 67176728859, 67265052944, 67352765589, 67439866793,
  67526356555, 67612234875, 67697501753, 67782157192, 67866201194, 67949633763, 68032454902, 68114664617, 68196262914, 68277249799,
  68357625281, 68437389367, 68516542067, 68595083391, 68673013350, 68750331956, 68827039222, 68903135161, 68978619788, 69053493118,
  69127755167, 69201405953, 69274445493, 69346873806, 69418690911, 69489896829, 69560491581, 69630475189, 69699847676, 69768609065,
  69836759380, 69904298646, 69971226890, 70037544137, 70103250415, 70168345752, 70232830177, 70296703718, 70359966406, 70422618271,
  70484659345, 70546089659, 70606909246, 70667118139, 70726716372, 70785703979, 70844080994, 70901847453, 70959003392, 71015548846,
  71071483852, 71126808447, 71181522668, 71235626553, 71289120139, 71342003464, 71394276567, 71445939485, 71496992257, 71547434922,
  71597267518, 71646490084, 71695102658, 71743105279, 71790497985, 71837280814, 71883453805, 71929016995, 71973970421, 72018314120,
  72062048130, 72105172486, 72147687224, 72189592379, 72230887986, 72271574078, 72311650689, 72351117851, 72389975595, 72428223952,
  72465862952, 72502892623, 72539312992, 72575124086, 72610325930, 72644918547, 72678901959, 72712276188, 72745041252, 72777197169,
  72808743954, 72839681622, 72870010184, 72899729651, 72928840030, 72957341328, 72985233547, 73012516689, 73039190752, 73065255732,
  73090711622, 73115558412, 73139796090, 73163424639, 73186444041, 73208854272, 73230655307, 73251847116, 73272429665, 73292402916,
  73311766827, 73330521351, 73348666437, 73366202029, 73383128066, 73399444481, 73415151203, 73430248153, 73444735247, 73458612394,
  73471879496, 73484536449, 73496583140, 73508019447, 73518845241, 73529060382, 73538664740, 73547658194, 73556040635, 73563811964,
  73570972092, 73577520938, 73583458430, 73588784503, 73593499099, 73597602170, 73601093675, 73603973579, 73606241856, 73607898486,
  73608943456, 73609376761, 73609198401, 73608408384, 73607006723, 73604993438, 73602368554, 73599132103, 73595284123, 73590824656,
  73585753751, 73580071463, 73573777853, 73566872985, 73559356929, 73551229760, 73542491557, 73533142403, 73523182386, 73512611598,
  73501430135, 73489638097, 73477235588, 73464222714, 73450599587, 73436366320, 73421523031, 73406069840, 73390006872, 73373334252,
  73356052110, 73338160577, 73319659789, 73300549883, 73280830997, 73260503272, 73239566850, 73218021876, 73195868496, 73173106857,
  73149737108, 73125759399, 73101173882, 73075980708, 73050180031, 73023772004, 72996756782, 72969134519, 72940905371, 72912069493,
  72882627039, 72852578165, 72821923026, 72790661776, 72758794569, 72726321558, 72693242896, 72659558734, 72625269223, 72590374512,
  72554874749, 72518770080, 72482060650, 72444746602, 72406828076, 72368305211, 72329178147, 72289447027, 72249111991, 72208173176,
  72166630715, 72124484738, 72081735372, 72038382739, 71994426958, 71949868147, 71904706419, 71858941882, 71812574640, 71765604793,
  71718032434, 71669857651, 71621080528, 71571701143, 71521719568, 71471135868, 71419950105, 71368162332, 71315772596, 71262780939,
  71209187394, 71154991991, 71100194751, 71044795689, 70988794811, 70932192115, 70874987591, 70817181221, 70758772977, 70699762824,
  70640150716, 70579936597, 70519120404, 70457702061, 70395681483, 70333058575, 70269833230, 70206005332, 70141574750, 70076541344,
  70010904961, 69944665433, 69877822582, 69810376215, 69742326126, 69673672094, 69604413884, 69534551245, 69464083911, 69393011600,
  69321334013, 69249050835, 69176161731, 69102666349, 69028564318, 68953855247, 68878538725, 68802614320, 68726081579, 68648940025,
  68571189159, 68492828455, 68413857363, 68334275306, 68254081679, 68173275847, 68091857146, 68009824880, 67927178319, 67843916697,
  67760039212, 67675545022, 67590433244, 67504702950, 67418353166, 67331382867, 67243790973, 67155576348, 67066737791, 66977274032,
  66887183727, 66796465445, 66705117662, 66613138744, 66520526925, 66427283648, 66333410335, 66238908753, 66143780819, 66048027882,
  65951651274, 65854652282, 65757032201, 65658792307, 65559933856, 65460458088, 65360366197, 65259659384, 65158338833, 65056405708,
  64953861154, 64850706273, 64746942119, 64642569783, 64537590390, 64432004939, 64325814381, 64219019760, 64111622073, 64003622325,
  63895021645, 63785820942, 63676021080, 63565622931, 63454627407, 63343035341, 63230847549, 63118064826, 63004687949, 62890717674,
  62776154769, 62660999982, 62545254011, 62428917534, 62311991240, 62194475800, 62076371925, 61957680245, 61838401274, 61718535569,
  61598083668, 61477046639, 61355424517, 61233217811, 61110427009, 60987052577, 60863094960, 60738554583, 60613431850, 60487727142,
  60361440785, 60234573118, 60107124459, 59979095102, 59850485320, 59721295364, 59591525426, 59461175712, 59330246404, 59198737663,
  59066649625, 58933982364, 58800735971, 58666910510, 58532506024, 58397522529, 58261960018, 58125818458, 57989097791, 57851797892,
  57713918653, 57575459939, 57436421589, 57296803414, 57156605200, 57015827220, 56874470148, 56732533589, 56590017204, 56446920539,
  56303243109, 56158984490, 56014144136, 55868721471, 55722716445, 55576128415, 55428956703, 55281200600, 55132859363, 54983932214,
  54834418340, 54684316995, 54533627293, 54382348313, 54230479095, 54078018748, 53924966235, 53771320478, 53617080469, 53462245048,
  53306813350, 53150784240, 52994156424, 52836928561, 52679099264, 52520667099, 52361630705, 52201988548, 52041739040, 51880880543,
  51719411363, 51557329884, 51394634297, 51231322735, 51067393271, 50902844116, 50737673320, 50571878560, 50405457765, 50238408721,
  50070729008, 49902416372, 49733468218, 49563882176, 49393655450, 49222785387, 49051269179, 48879103911, 48706286594, 48532814111,
  48358683214, 48183890564, 48008432701, 47832306041, 47655506882, 47478031353, 47299875581, 47121035391, 46941506445, 46761284233,
  46580364059, 46398741032, 46216410053, 46033365798, 45849602706, 45665114957, 45479896522, 45293940983, 45107241595, 44919791259,
  44731582482, 44542607340, 44352857434, 44162323833, 43970997035, 43778866819, 43585922193, 43392151270, 43197541113, 43002077543,
  42805744854, 42608525460, 42410399362, 42211342494, 42011897825, 41812063615, 41611899703, 41411433335, 41210570090, 41009308165,
  40807641471, 40605572433, 40403099192, 40200219868, 39996932560, 39793230961, 39589117522, 39384590282, 39179647260, 38974286454,
  38768501318, 38562285223, 38355645211, 38148588409, 37941094206, 37733155743, 37524789567, 37315988787, 37106755942, 36897112721,
  36687023349, 36476480682, 36265487212, 36054050366, 35842157939, 35629807501, 35416996584, 35203722710, 34989983359, 34775781086,
  34561113341, 34345972371, 34130355520, 33914265376, 33697699251, 33480665064, 33263149434, 33045133373, 32826624821, 32607620893,
  32388212283, 32168224687, 31947738388, 31726750371, 31505257581, 31283256919, 31060745244, 30837719371, 30614176071, 30390106165,
  30165512238, 29940390918, 29714738784, 29488552366, 29261828140, 29034556340, 28806739536, 28578374042, 28349456129, 28119981984,
  27889941282, 27659336578, 27428163903, 27196419197, 26964098348, 26731197177, 26497711435, 26263636802, 26028961959, 25793689374,
  25557814504, 25321332725, 25084239332, 24846529538, 24608286244, 24369577823, 24130222931, 23890231174, 23649582267, 23408270704,
  23166306267, 22923667860, 22680349684, 22436440849, 22191840156, 21946541417, 21700538349, 21453824507, 21206393328, 20958238127,
  20709369193, 20459762356, 20209410486, 19958306257, 19706460216, 19453846674, 19200457831, 18946304386, 18691359391, 18435672028,
  18179195428, 17921901324, 17663780699, 17404824265, 17145022512, 16884386538, 16622885419, 16360508860, 16097246306, 15833086863,
  15568041827, 15302077168, 15035181014, 14767341159, 14498579328, 14228866352, 13958136830, 13686431290, 13413723239, 13139975540,
  12865214030, 12589378525, 12312504424, 12034517305, 11755438342, 11475238714, 11193897568, 10911398961, 10627718586, 10342830930,
  10056717057, 9769353292, 9480715093, 9190778688, 8899511717, 8606910091, 8312918423, 8017504822, 7720635664, 7422275143,
  7122384987, 6820925330, 6517852525, 6213121044, 5906681436, 5598492128, 5288481116, 4976586444, 4662740904, 4346870770,
  4028895116, 3708725241, 3386262258, 3061400217, 2734007545, 2403942680, 2071042753, 1735117154, 1395941931, 1053243274,
  706685823, 355841950, 0]

private def c170_out : List Nat :=
[0, 296484991, 592369829, 887654486, 1182338935, 1476423149, 1769907102, 2062790766, 2355074115, 2646757122,
  2937839760, 3228322002, 3518203822, 3807485194, 4096166091, 4384246486, 4671726354, 4958605668, 5244884401, 5530562528,
  5815640022, 6100116858, 6383993009, 6667268450, 6949943155, 7232017097, 7513490252, 7794362593, 8074634095, 8354304733,
  8633374481, 8911843313, 9189711204, 9466978129, 9743644063, 10019708981, 10295172857, 10570035667, 10844297386, 11117957988,
  11391017449, 11663475745, 11935332851, 12206588742, 12477243394, 12747296782, 13016748882, 13285599670, 13553849121, 13821497212,
  14088543918, 14354989216, 14620833082, 14886075492, 15150716422, 15414755849, 15678193749, 15941030099, 16203264875, 16464898055,
  16725929615, 16986359532, 17246187783, 17505414345, 17764039195, 18022062311, 18279483670, 18536303250, 18792521028, 19048136982,
  19303151090, 19557563329, 19811373678, 20064582115, 20317188617, 20569193164, 20820595733, 21071396303, 21321594853, 21571191361,
  21820185806, 22068578167, 22316368423, 22563556554, 22810142538, 23056126355, 23301507984, 23546287405, 23790464598, 24034039542,
  24277012217, 24519382604, 24761150682, 25002316432, 25242879834, 25482840868, 25722199515, 25960955756, 26199109571, 26436660942,
  26673609849, 26909956274, 27145700198, 27380841602, 27615380468, 27849316777, 28082650511, 28315381651, 28547510180, 28779036080,
  29009959332, 29240279919, 29469997824, 29699113028, 29927625515, 30155535266, 30382842265, 30609546495, 30835647938, 31061146577,
  31286042396, 31510335378, 31734025506, 31957112763, 32179597133, 32401478600, 32622757147, 32843432758, 33063505416, 33282975106,
  33501841811, 33720105516, 33937766204, 34154823860, 34371278467, 34587130010, 34802378473, 35017023841, 35231066097, 35444505226,
  35657341213, 35869574042, 36081203697, 36292230163, 36502653424, 36712473464, 36921690268, 37130303821, 37338314106, 37545721109,
  37752524814, 37958725205, 38164322267, 38369315984, 38573706341, 38777493322, 38980676912, 39183257096, 39385233858, 39586607182,
  39787377053, 39987543456, 40187106375, 40386065795, 40584421700, 40782174075, 40979322905, 41175868175, 41371809869, 41567147972,
  41761882468, 41956013343, 42149540581, 42342464167, 42534784087, 42726500325, 42917612866, 43108121696, 43298026799, 43487328161,
  43676025768, 43864119604, 44051609655, 44238495907, 44424778345, 44610456956, 44795531724, 44980002636, 45163869678, 45347132836,
  45529792096, 45711847445, 45893298869, 46074146354, 46254389888, 46434029457, 46613065048, 46791496649, 46969324246, 47146547827,
  47323167380, 47499182892, 47674594351, 47849401745, 48023605063, 48197204292, 48370199421, 48542590439, 48714377335, 48885560098,
  49056138717, 49226113182, 49395483482, 49564249607, 49732411547, 49899969292, 50066922833, 50233272160, 50399017265, 50564158138,
  50728694770, 50892627153, 51055955279, 51218679139, 51380798726, 51542314032, 51703225049, 51863531771, 52023234190, 52182332300,
  52340826094, 52498715566, 52656000709, 52812681518, 52968757987, 53124230111, 53279097885, 53433361304, 53587020363, 53740075058,
  53892525384, 54044371337, 54195612914, 54346250111, 54496282925, 54645711352, 54794535390, 54942755036, 55090370287, 55237381141,
  55383787597, 55529589652, 55674787304, 55819380552, 55963369395, 56106753831, 56249533860, 56391709481, 56533280693, 56674247495,
  56814609888, 56954367871, 57093521444, 57232070607, 57370015360, 57507355704, 57644091639, 57780223166, 57915750285, 58050672997,
  58184991303, 58318705203, 58451814699, 58584319791, 58716220480, 58847516767, 58978208653, 59108296138, 59237779224, 59366657911,
  59494932200, 59622602092, 59749667587, 59876128686, 60001985389, 60127237696, 60251885607, 60375929122, 60499368240, 60622202961,
  60744433284, 60866059208, 60987080731, 61107497851, 61227310566, 61346518874, 61465122771, 61583122254, 61700517319, 61817307962,
  61933494178, 62049075961, 62164053305, 62278426203, 62392194647, 62505358629, 62617918140, 62729873171, 62841223710, 62951969746,
  63062111268, 63171648263, 63280580719, 63388908622, 63496631959, 63603750716, 63710264879, 63816174434, 63921479367, 64026179663,
  64130275307, 64233766285, 64336652582, 64438934184, 64540611076, 64641683244, 64742150673, 64842013350, 64941271260, 65039924390,
  65137972727, 65235416258, 65332254970, 65428488851, 65524117889, 65619142073, 65713561392, 65807375835, 65900585392, 65993190054,
  66085189812, 66176584657, 66267374582, 66357559579, 66447139642, 66536114766, 66624484944, 66712250173, 66799410448, 66885965766,
  66971916124, 67057261521, 67142001956, 67226137428, 67309667938, 67392593487, 67474914077, 67556629711, 67637740392, 67718246124,
  67798146913, 67877442764, 67956133684, 68034219680, 68111700761, 68188576935, 68264848213, 68340514605, 68415576122, 68490032777,
  68563884582, 68637131552, 68709773701, 68781811044, 68853243597, 68924071377, 68994294401, 69063912688, 69132926256, 69201335126,
  69269139317, 69336338851, 69402933750, 69468924036, 69534309732, 69599090862, 69663267450, 69726839521, 69789807100, 69852170214,
  69913928890, 69975083155, 70035633036, 70095578563, 70154919764, 70213656668, 70271789305, 70329317706, 70386241901, 70442561921,
  70498277798, 70553389563, 70607897248, 70661800886, 70715100508, 70767796147, 70819887836, 70871375608, 70922259496, 70972539532,
  71022215749, 71071288180, 71119756858, 71167621816, 71214883085, 71261540698, 71307594687, 71353045084, 71397891920, 71442135226,
  71485775032, 71528811368, 71571244263, 71613073746, 71654299846, 71694922589, 71734942002, 71774358111, 71813170941, 71851380515,
  71888986856, 71925989986, 71962389926, 71998186694, 72033380309, 72067970787, 72101958144, 72135342393, 72168123546, 72200301614,
  72231876605, 72262848525, 72293217379, 72322983170, 72352145899, 72380705563, 72408662159, 72436015680, 72462766117, 72488913458,
  72514457688, 72539398790, 72563736743, 72587471524, 72610603106, 72633131458, 72655056546, 72676378332, 72697096774, 72717211826,
  72736723438, 72755631555, 72773936118, 72791637063, 72808734320, 72825227815, 72841117466, 72856403188, 72871084888, 72885162466,
  72898635817, 72911504826, 72923769373, 72935429328, 72946484552, 72956934897, 72966780224, 72976020404, 72984655317, 72992684857,
  73000108925, 73006927431, 73013140293, 73018747437, 73023748797, 73028144314, 73031933936, 73035117620, 73037695330, 73039667036,
  73041032715, 73041792351, 73041945935, 73041493464, 73040434941, 73038770376, 73036499784, 73033623186, 73030140608, 73026052083,
  73021357649, 73016057351, 73010151237, 73003639362, 72996521784, 72988798567, 72980469779, 72971535493, 72961995785, 72951850736,
  72941100430, 72929744956, 72917784405, 72905218874, 72892048462, 72878273271, 72863893407, 72848908979, 72833320099, 72817126882,
  72800329445, 72782927907, 72764922393, 72746313027, 72727099936, 72707283248, 72686863094, 72665839606, 72644212917, 72621983163,
  72599150481, 72575715009, 72551676885, 72527036250, 72501793244, 72475948008, 72449500684, 72422451415, 72394800343, 72366547611,
  72337693361, 72308237736, 72278180878, 72247522929, 72216264030, 72184404322, 72151943944, 72118883035, 72085221733, 72050960175,
  72016098495, 71980636827, 71944575302, 71907914051, 71870653202, 71832792881, 71794333214, 71755274332, 71715616361, 71675359425,
  71634503645, 71593049137, 71550996016, 71508344391, 71465094367, 71421246050, 71376799539, 71331754930, 71286112314, 71239871776,
  71193033398, 71145597254, 71097563415, 71048931946, 70999702906, 70949876347, 70899452317, 70848430856, 70796811999, 70744595774,
  70691782201, 70638371297, 70584363070, 70529757521, 70474554644, 70418754423, 70362356835, 70305361849, 70247769425, 70189579513,
  70130792054, 70071406980, 70011424214, 69950843667, 69889665242, 69827888829, 69765514309, 69702541552, 69638970415, 69574800744,
  69510032373, 69444665122, 69378698799, 69312133198, 69244968099, 69177203269, 69108838459, 69039873406, 68970307831, 68900141438,
  68829373916, 68758004936, 68686034150, 68613461194, 68540285683, 68466507214, 68392125362, 68317139683, 68241549710, 68165354954,
  68088554902, 68011149016, 67933136733, 67854517462, 67775290586, 67695455458, 67615011400, 67533957703, 67452293625, 67370018387,
  67287131175, 67203631133, 67119517365, 67034788931, 66949444844, 66863484066, 66776905505, 66689708012, 66601890373, 66513451307,
  66424389455, 66334703375, 66244391529, 66153452272, 66061883825, 65969687608, 65876865023, 65783417815, 65689347879, 65594656543,
  65499345117, 65403414868, 65306867070, 65209702977, 65111923826, 65013530836, 64914525179, 64814908038, 64714680575, 64613843934,
  64512399242, 64410347579, 64307689980, 64204427516, 64100561293, 63996092290, 63891021440, 63785349766, 63679078247, 63572207869,
  63464739742, 63356674757, 63248013758, 63138757600, 63028907175, 62918463299, 62807426769, 62695798363, 62583578838, 62470768934,
  62357369401, 62243380969, 62128804318, 62013640109, 61897889015, 61781551687, 61664628821, 61547121029, 61429028809, 61310352701,
  61191093225, 61071251433, 60950827344, 60829821451, 60708234224, 60586066113, 60463317548, 60339988938, 60216080670, 60091593109,
  59966526566, 59840881364, 59714657805, 59587856168, 59460476711, 59332519670, 59203985220, 59074873553, 58945184836, 58814919214,
  58684076809, 58552657681, 58420661905, 58288089532, 58154940588, 58021215076, 57886912974, 57752034236, 57616578789, 57480546494,
  57343937229, 57206750845, 57068987167, 56930645993, 56791727094, 56652230730, 56512157562, 56371507180, 56230279234, 56088473255,
  55946088745, 55803125267, 55659582262, 55515459141, 55370755841, 55225471706, 55079606046, 54933158139, 54786127228, 54638512524,
  54490313202, 54341528502, 54192157527, 54042199343, 53891652978, 53740517529, 53588791946, 53436475141, 53283566093, 53130063630,
  52975966875, 52821274682, 52665985745, 52510098712, 52353612185, 52196524717, 52038834937, 51880541298, 51721642203, 51562136002,
  51402020990, 51241295539, 51079957830, 50918005985, 50755438066, 50592252273, 50428446646, 50264018851, 50098966807, 49933288288,
  49766980865, 49600042273, 49432469907, 49264261386, 49095413905, 48925924800, 48755791253, 48585010339, 48413579059, 48241494286,
  48068752763, 47895351140, 47721285948, 47546553594, 47371150365, 47195072381, 47018315760, 46840876318, 46662749706, 46483931405,
  46304416711, 46124200722, 45943278331, 45761644205, 45579292773, 45396218207, 45212414468, 45027875130, 44842593439, 44656562286,
  44469774171, 44282221161, 44093894848, 43904786292, 43714885982, 43524183690, 43332668415, 43140328262, 42947150285, 42753120297,
  42558222583, 42362439550, 42165751190, 41968133429, 41770127867, 41571732764, 41373007959, 41173980698, 40974556560, 40774733741,
  40574506154, 40373876223, 40172842089, 39971401871, 39769553670, 39567291178, 39364616846, 39161528713, 38958024798, 38754103098,
  38549757069, 38344980081, 38139779176, 37934161481, 37728106385, 37521607029, 37314679960, 37107318287, 36899524549, 36691320435,
  36482670170, 36273566610, 36064012247, 35854014508, 35643561188, 35432649857, 35221278047, 35009443280, 34797143036, 34584379870,
  34371151232, 34157449369, 33943271625, 33728620588, 33513493569, 33297898489, 33081821965, 32865245011, 32648175565, 32430610744,
  32212641241, 31994092752, 31775045560, 31555496650, 31335442967, 31114881412, 30893808844, 30672222078, 30450117885, 30227487086,
  30004332266, 29780650053, 29556437026, 29331689714, 29106404595, 28880571902, 28654194205, 28427267818, 28199789012, 27971753974,
  27743152379, 27513986782, 27284253214, 27053947615, 26823065873, 26591603809, 26359557174, 26126921648, 25893685912, 25659852434,
  25425416671, 25190373999, 24954719713, 24718449026, 24481644839, 24244375525, 24006459739, 23767907089, 23528697289, 23288824833,
  23048299502, 22807100202, 22565221133, 22322751405, 22079589819, 21835730187, 21591166226, 21345891491, 21099899419, 20853183325,
  20605753498, 20357585768, 20108673004, 19859007882, 19608600948, 19357426513, 19105476777, 18852762439, 18599256550, 18345008294,
  18089970801, 17834115804, 17577434286, 17319916958, 17061554312, 16802357445, 16542295433, 16281357981, 16019534534, 15756814198,
  15493208268, 15228682716, 14963225669, 14696824921, 14429502197, 14161228328, 13891937913, 13621671480, 13350402536, 13078093944,
  12804771541, 12530375143, 12254940149, 11978392137, 11700752281, 11421991760, 11142089720, 10861030220, 10578788952, 10295340403,
  10010665637, 9724740979, 9437541887, 9149044589, 8859216725, 8568054206, 8275501645, 7981527151, 7686097099, 7389175685,
  7090724635, 6790704085, 6489070387, 6185778013, 5880777512, 5574027311, 5265455406, 4954999841, 4642593408, 4328162381,
  4011625834, 3692895066, 3371871190, 3048448255, 2722494690, 2393868932, 2062408111, 1727921619, 1390185503, 1048925953,
  703807609, 354402843, 0]

private def c171_out : List Nat :=
[0, 294036380, 587476617, 880320695, 1172568599, 1464220314, 1755275825, 2045735116, 2335598171, 2624864976,
  2913535515, 3201609773, 3489087735, 3775969386, 4062254711, 4347943694, 4633036321, 4917532576, 5201432444, 5484735911,
  5767442961, 6049553579, 6331067751, 6611985461, 6892306695, 7172031437, 7451159673, 7729691389, 8007626569, 8284965199,
  8561707264, 8837852749, 9113401640, 9388353922, 9662709580, 9936468600, 10209630968, 10482196668, 10754165687, 11025538010,
  11296313623, 11566492512, 11836074662, 12105060059, 12373448689, 12641240537, 12908435590, 13175033833, 13441035253, 13706439835,
  13971247566, 14235458431, 14499072417, 14762089510, 15024509696, 15286332962, 15547559294, 15808188678, 16068221101, 16327656549,
  16586495009, 16844736468, 17102380912, 17359428328, 17615878703, 17871732023, 18126988276, 18381647448, 18635709527, 18889174499,
  19142042352, 19394313073, 19645986649, 19897063068, 20147542317, 20397424383, 20646709254, 20895396918, 21143487362, 21390980574,
  21637876542, 21884175254, 22129876697, 22374980860, 22619487731, 22863397297, 23106709547, 23349424470, 23591542054, 23833062287,
  24073985157, 24314310654, 24554038766, 24793169481, 25031702789, 25269638678, 25506977137, 25743718155, 25979861722, 26215407826,
  26450356457, 26684707603, 26918461255, 27151617401, 27384176031, 27616137135, 27847500702, 28078266722, 28308435185, 28538006080,
  28766979398, 28995355128, 29223133260, 29450313784, 29676896690, 29902881969, 30128269610, 30353059604, 30577251941, 30800846611,
  31023843605, 31246242913, 31468044526, 31689248434, 31909854627, 32129863096, 32349273832, 32568086825, 32786302066, 33003919545,
  33220939253, 33437361180, 33653185317, 33868411655, 34083040184, 34297070895, 34510503778, 34723338824, 34935576023, 35147215366,
  35358256843, 35568700445, 35778546162, 35987793984, 36196443902, 36404495906, 36611949986, 36818806132, 37025064335, 37230724584,
  37435786870, 37640251183, 37844117513, 38047385850, 38250056184, 38452128504, 38653602801, 38854479065, 39054757285, 39254437452,
  39453519555, 39652003584, 39849889529, 40047177379, 40243867125, 40439958756, 40635452262, 40830347633, 41024644858, 41218343928,
  41411444832, 41603947560, 41795852101, 41987158446, 42177866584, 42367976506, 42557488201, 42746401660, 42934716872, 43122433827,
  43309552516, 43496072929, 43681995055, 43867318886, 44052044411, 44236171621, 44419700507, 44602631058, 44784963266, 44966697121,
  45147832615, 45328369738, 45508308481, 45687648835, 45866390791, 46044534341, 46222079476, 46399026187, 46575374466, 46751124305,
  46926275696, 47100828631, 47274783102, 47448139101, 47620896621, 47793055654, 47964616193, 48135578231, 48305941761, 48475706776,
  48644873270, 48813441236, 48981410667, 49148781557, 49315553901, 49481727692, 49647302925, 49812279594, 49976657694, 50140437220,
  50303618167, 50466200530, 50628184304, 50789569485, 50950356069, 51110544052, 51270133430, 51429124199, 51587516356, 51745309897,
  51902504819, 52059101120, 52215098796, 52370497845, 52525298265, 52679500054, 52833103209, 52986107729, 53138513612, 53290320857,
  53441529462, 53592139427, 53742150750, 53891563431, 54040377469, 54188592864, 54336209615, 54483227723, 54629647187, 54775468008,
  54920690186, 55065313721, 55209338615, 55352764867, 55495592479, 55637821452, 55779451787, 55920483485, 56060916548, 56200750977,
  56339986773, 56478623938, 56616662474, 56754102382, 56890943664, 57027186322, 57162830358, 57297875773, 57432322570, 57566170750,
  57699420315, 57832071266, 57964123606, 58095577336, 58226432457, 58356688971, 58486346880, 58615406185, 58743866887, 58871728987,
  58998992486, 59125657384, 59251723682, 59377191381, 59502060480, 59626330979, 59750002877, 59873076173, 59995550867, 60117426956,
  60238704439, 60359383313, 60479463576, 60598945224, 60717828254, 60836112661, 60953798440, 61070885586, 61187374092, 61303263952,
  61418555158, 61533247701, 61647341573, 61760836763, 61873733261, 61986031055, 62097730134, 62208830485, 62319332095, 62429234950,
  62538539037, 62647244342, 62755350850, 62862858547, 62969767418, 63076077448, 63181788622, 63286900925, 63391414342, 63495328857,
  63598644456, 63701361123, 63803478843, 63904997602, 64005917385, 64106238178, 64205959966, 64305082736, 64403606474, 64501531166,
  64598856800, 64695583364, 64791710845, 64887239232, 64982168513, 65076498678, 65170229717, 65263361619, 65355894376, 65447827979,
  65539162420, 65629897692, 65720033788, 65809570701, 65898508426, 65986846959, 66074586294, 66161726429, 66248267360, 66334209085,
  66419551603, 66504294913, 66588439014, 66671983908, 66754929596, 66837276080, 66919023362, 67000171447, 67080720339, 67160670042,
  67240020563, 67318771909, 67396924086, 67474477103, 67551430969, 67627785693, 67703541286, 67778697758, 67853255122, 67927213390,
  68000572575, 68073332691, 68145493753, 68217055777, 68288018778, 68358382773, 68428147780, 68497313816, 68565880900, 68633849052,
  68701218292, 68767988640, 68834160117, 68899732745, 68964706546, 69029081544, 69092857761, 69156035222, 69218613951, 69280593973,
  69341975313, 69402757998, 69462942054, 69522527507, 69581514385, 69639902715, 69697692525, 69754883843, 69811476697, 69867471116,
  69922867129, 69977664765, 70031864053, 70085465022, 70138467701, 70190872120, 70242678308, 70293886294, 70344496107, 70394507776,
  70443921330, 70492736797, 70540954206, 70588573585, 70635594962, 70682018364, 70727843818, 70773071351, 70817700988, 70861732755,
  70905166676, 70948002775, 70990241075, 71031881599, 71072924368, 71113369403, 71153216723, 71192466347, 71231118292, 71269172575,
  71306629210, 71343488212, 71379749592, 71415413361, 71450479528, 71484948101, 71518819086, 71552092487, 71584768306, 71616846543,
  71648327197, 71679210264, 71709495737, 71739183608, 71768273865, 71796766496, 71824661483, 71851958808, 71878658449, 71904760381,
  71930264576, 71955171002, 71979479625, 72003190406, 72026303302, 72048818268, 72070735253, 72092054203, 72112775059, 72132897757,
  72152422229, 72171348401, 72189676194, 72207405524, 72224536301, 72241068428, 72257001802, 72272336312, 72287071842, 72301208267,
  72314745454, 72327683261, 72340021536, 72351760137, 72362898930, 72373437791, 72383376606, 72392715272, 72401453695, 72409591788,
  72417129473, 72424066679, 72430403342, 72436139406, 72441274823, 72445809550, 72449743553, 72453076803, 72455809279, 72457940966,
  72459471855, 72460401944, 72460731235, 72460459739, 72459587470, 72458114448, 72456040699, 72453366254, 72450091150, 72446215429,
  72441739139, 72436662332, 72430985065, 72424707398, 72417829397, 72410351132, 72402272676, 72393594106, 72384315504, 72374436954,
  72363958544, 72352880366, 72341202516, 72328925091, 72316048192, 72302571924, 72288496394, 72273821711, 72258547988, 72242675338,
  72226203881, 72209133735, 72191465021, 72173197861, 72154332380, 72134868704, 72114806960, 72094147277, 72072889785, 72051034616,
  72028581901, 72005531773, 71981884366, 71957639814, 71932798252, 71907359815, 71881324637, 71854692854, 71827464601, 71799640012,
  71771219222, 71742202365, 71712589573, 71682380979, 71651576715, 71620176912, 71588181698, 71555591202, 71522405551, 71488624869,
  71454249280, 71419278904, 71383713862, 71347554270, 71310800247, 71273451913, 71235509386, 71196972782, 71157842211, 71118117782,
  71077799599, 71036887763, 70995382370, 70953283515, 70910591290, 70867305781, 70823427069, 70778955231, 70733890339, 70688232458,
  70641981650, 70595137970, 70547701468, 70499672187, 70451050166, 70401835436, 70352028022, 70301627943, 70250635211, 70199049833,
  70146871808, 70094101128, 70040737777, 69986781732, 69932232960, 69877091421, 69821357066, 69765029836, 69708109664, 69650596473,
  69592490177, 69533790680, 69474497874, 69414611642, 69354131857, 69293058381, 69231391062, 69169129738, 69106274235, 69042824365,
  68978779929, 68914140712, 68848906488, 68783077016, 68716652040, 68649631289, 68582014477, 68513801301, 68444991444, 68375584569,
  68305580323, 68234978334, 68163778213, 68091979549, 68019581912, 67946584853, 67872987899, 67798790556, 67723992305, 67648592605,
  67572590887, 67495986557, 67418778993, 67340967545, 67262551531, 67183530239, 67103902924, 67023668805, 66942827065, 66861376848,
  66779317256, 66696647348, 66613366136, 66529472583, 66444965598, 66359844032, 66274106675, 66187752246, 66100779391, 66013186673,
  65924972559, 65836135409, 65746673454, 65656588089, 65565880692, 65474552623, 65382605584, 65290041425, 65196861435, 65103066883,
  65008658996, 64913639009, 64818008136, 64721767576, 64624918508, 64527462068, 64429399399, 64330731627, 64231459859, 64131585183,
  64031108644, 63930031242, 63828354011, 63726078022, 63623204218, 63519733497, 63415666849, 63311005217, 63205749554, 63099900934,
  62993460215, 62886428209, 62778805738, 62670593662, 62561792765, 62452403811, 62342427547, 62231864700, 62120715978, 62008982100,
  61896663766, 61783761626, 61670276312, 61556208466, 61441558712, 61326327715, 61210516058, 61094124211, 60977152687, 60859601979,
  60741473107, 60622766066, 60503481321, 60383619317, 60263180477, 60142165205, 60020573883, 59898406873, 59775664516, 59652347096,
  59528454913, 59403988243, 59278947341, 59153332442, 59027143757, 58900381439, 58773045655, 58645136551, 58516654248, 58387598846,
  58257970383, 58127768912, 57996994463, 57865647041, 57733726628, 57601233180, 57468166631, 57334526888, 57200313793, 57065527203,
  56930166950, 56794232839, 56657724650, 56520642135, 56382985533, 56244755481, 56105951552, 55966573378, 55826620474, 55686092326,
  55544988480, 55403308361, 55261051364, 55118217408, 54974805821, 54830815899, 54686246906, 54541098071, 54395368590, 54249057625,
  54102164402, 53954688011, 53806627505, 53657981901, 53508750282, 53358931587, 53208524715, 53057528634, 52905942161, 52753764408,
  52600994216, 52447630270, 52293671208, 52139115623, 51983962060, 51828209137, 51671855300, 51514898943, 51357338409, 51199171986,
  51040398039, 50881014742, 50721020211, 50560412502, 50399189809, 50237350167, 50074891238, 49911810937, 49748107034, 49583777097,
  49418818857, 49253229709, 49087007268, 48920148729, 48752651427, 48584512543, 48415729154, 48246298260, 48076216737, 47905481330,
  47734088691, 47562035355, 47389317733, 47215932117, 47041874633, 46867141405, 46691728255, 46515630845, 46338844664, 46161365018,
  45983187018, 45804305569, 45624715351, 45444410809, 45263386132, 45081635298, 44899151901, 44715929210, 44531960139, 44347237213,
  44161752528, 43975497706, 43788463842, 43600641462, 43412020378, 43222589633, 43032337384, 42841250740, 42649315578, 42456516254,
  42262835256, 42068252674, 41872744551, 41676850358, 41480568364, 41283896829, 41086895592, 40889591899, 40691891329, 40493792079,
  40295288060, 40096381697, 39897071131, 39697354482, 39497229849, 39296690925, 39095740161, 38894375597, 38692595250, 38490397119,
  38287774658, 38084721238, 37881243902, 37677349775, 37473018247, 37268242459, 37063038959, 36857400854, 36651330684, 36444850139,
  36237923443, 36030543452, 35822712657, 35614438487, 35405708736, 35196520974, 34986872732, 34776761533, 34566184858, 34355145260,
  34143640191, 33931661897, 33719207722, 33506280254, 33292876804, 33079005292, 32864652337, 32649798951, 32434453074, 32218611822,
  32002365887, 31785540966, 31568217342, 31350392001, 31132061886, 30913223900, 30693874901, 30474011704, 30253631079, 30032723849,
  29811292597, 29589333952, 29366844493, 29143820750, 28920259199, 28696150075, 28471495946, 28246293127, 28020537889, 27794226420,
  27567348393, 27339906364, 27111896364, 26883314334, 26654156161, 26424417665, 26194094599, 25963182641, 25731670473, 25499560563,
  25266848368, 25033529264, 24799598546, 24565051428, 24329970810, 24094425064, 23858232847, 23621403765, 23383917534, 23145768647,
  22906966885, 22667491154, 22427335654, 22186589495, 21945151477, 21703015414, 21460175021, 21216623855, 20972355351, 20727362825,
  20481656566, 20235212404, 19988023209, 19740081656, 19491398291, 19241947424, 18991721256, 18740730486, 18488948166, 18236423478,
  17983109553, 17728978124, 17474020175, 17218226416, 16961587338, 16704114039, 16445775595, 16186561711, 15926461832, 15665465064,
  15403582703, 15140780719, 14877047240, 14612370061, 14346770906, 14080220606, 13812653760, 13544110896, 13274565520, 13003980497,
  12732381662, 12459708832, 12185997406, 11911172962, 11635256674, 11358219721, 11080041250, 10800705319, 10520187620, 10238462640,
  9955511443, 9671310354, 9385834830, 9099061100, 8810956805, 8521517855, 8230688862, 7938437936, 7644731453, 7349533607,
  7052806126, 6754509145, 6454599016, 6153030211, 5849753278, 5544726645, 5237878309, 4929146312, 4618463447, 4305755988,
  3990943009, 3673935809, 3354635502, 3032936136, 2708706139, 2381803950, 2052066698, 1719303775, 1383291227, 1043755246,
  700360471, 352679274, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 982 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 852 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118310028 119227160 1000000 tailC_130_1024 852 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 788764304279 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    788764304279 * 917132 ^ 300 ≤ 5 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 5 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 982, (runPrimalTours 982 130 1024 300 (gsInitList180 982)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 982) (b := 130) (epsP := 1024) (s_sub_b := 852) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118310028) (bp := 119227160) (p := 917132) (q := 1000000)
    (D := 1000000000) (A := 788764304279) (B := 5) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 982 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 813) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 982 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 812) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 982 170 44000 4 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 812) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 982 170 44000 18 c169_out = c170_out := by
  have ha0 : runPrimalTours 982 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 982 170 44000 18 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 982 170 44000 t c169_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 982 170 44000 14 4 c169_out).trans
        ((congrArg (runPrimalTours 982 170 44000 4) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 982 171 44000 6 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 811) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 982 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 982 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 292519129 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 982 W14_D_FIN W14_EPS_172 (runCone 982 w14OuterCone c171_out) = 292519129 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 292519129 D24 (61104126 * 61104126) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 982 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 982 982 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 982 982 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 982, (gsSchedUQ24_180 982 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 982 w14OuterStages = (runPrimalTours 982 171 W14_EPS_172 6 (runPrimalTours 982 170 W14_EPS_172 18 (runPrimalTours 982 169 W14_EPS_172 3 (runPrimalTours 982 130 W14_EPS_PRE 300 (gsInitList180 982))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 982 w14OuterStages = (runPrimalTours 982 171 44000 6 (runPrimalTours 982 170 44000 18 (runPrimalTours 982 169 44000 3 (runPrimalTours 982 130 1024 300 (gsInitList180 982))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 982, (runPrimalTours 982 169 44000 3 (runPrimalTours 982 130 1024 300 (gsInitList180 982))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 982, (runPrimalTours 982 170 44000 18 (runPrimalTours 982 169 44000 3 (runPrimalTours 982 130 1024 300 (gsInitList180 982)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 982 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 982) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 982) (le_refl 982)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 982) (le_refl 982)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 292519129 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 982 W14_D_FIN W14_EPS_172
            (runCone 982 w14OuterCone (gsSchedUQ24_180 982 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 982 W14_D_FIN W14_EPS_172 (runCone 982 w14OuterCone c171_out) := hmono_n
      _ = 292519129 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((292519129 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((61104126 * 61104126 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
