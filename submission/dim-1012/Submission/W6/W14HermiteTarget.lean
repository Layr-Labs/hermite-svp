import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1012` Hermite Multiplier (`gamma = 80506939 / 10000 = 8050.693900`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x24 -> 171x3` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `301771264` (`gamma_exact = 8050.459883 <= 8050.693900`).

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
def W14_GAMMA_NUM : Nat := 80506939
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 24 W14_EPS_172
  , .primal 171 3 W14_EPS_172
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
[0, 2553672768, 5102293760, 7645862976, 10184380416, 12717846080, 15246259968, 17769622080, 20287932416, 22801190976,
  25309397760, 27812552768, 30310656000, 32803707456, 35291707136, 37774655040, 40252551168, 42725395520, 45193188096, 47655928896,
  50113617920, 52566255168, 55013840640, 57456374336, 59893856256, 62326286400, 64753664768, 67175991360, 69593266176, 72005489216,
  74412660480, 76814779968, 79211847680, 81603863616, 83990827776, 86372740160, 88749600768, 91121409600, 93488166656, 95849871936,
  98206525440, 100558127168, 102904677120, 105246175296, 107582621696, 109914016320, 112240359168, 114561650240, 116877889536, 119189077056,
  121495212800, 123796296768, 126092328960, 128383309376, 130669238016, 132950114880, 135225939968, 137496713280, 139762434816, 142023104576,
  144278722560, 146529288768, 148774803200, 151015265856, 153250676736, 155481035840, 157706343168, 159926598720, 162141802496, 164351954496,
  166557054720, 168757103168, 170952099840, 173142044736, 175326937856, 177506779200, 179681568768, 181851306560, 184015992576, 186175626816,
  188330209280, 190479739968, 192624218880, 194763646016, 196898021376, 199027344960, 201151616768, 203270836800, 205385005056, 207494121536,
  209598186240, 211697199168, 213791160320, 215880069696, 217963927296, 220042733120, 222116487168, 224185189440, 226248839936, 228307438656,
  230360985600, 232409480768, 234452924160, 236491315776, 238524655616, 240552943680, 242576179968, 244594364480, 246607497216, 248615578176,
  250618607360, 252616584768, 254609510400, 256597384256, 258580206336, 260557976640, 262530695168, 264498361920, 266460976896, 268418540096,
  270371051520, 272318511168, 274260919040, 276198275136, 278130579456, 280057832000, 281980032768, 283897181760, 285809278976, 287716324416,
  289618318080, 291515259968, 293407150080, 295293988416, 297175774976, 299052509760, 300924192768, 302790824000, 304652403456, 306508931136,
  308360407040, 310206831168, 312048203520, 313884524096, 315715792896, 317542009920, 319363175168, 321179288640, 322990350336, 324796360256,
  326597318400, 328393224768, 330184079360, 331969882176, 333750633216, 335526332480, 337296979968, 339062575680, 340823119616, 342578611776,
  344329052160, 346074440768, 347814777600, 349550062656, 351280295936, 353005477440, 354725607168, 356440685120, 358150711296, 359855685696,
  361555608320, 363250479168, 364940298240, 366625065536, 368304781056, 369979444800, 371649056768, 373313616960, 374973125376, 376627582016,
  378276986880, 379921339968, 381560641280, 383194890816, 384824088576, 386448234560, 388067328768, 389681371200, 391290361856, 392894300736,
  394493187840, 396087023168, 397675806720, 399259538496, 400838218496, 402411846720, 403980423168, 405543947840, 407102420736, 408655841856,
  410204211200, 411747528768, 413285794560, 414819008576, 416347170816, 417870281280, 419388339968, 420901346880, 422409302016, 423912205376,
  425410056960, 426902856768, 428390604800, 429873301056, 431350945536, 432823538240, 434291079168, 435753568320, 437211005696, 438663391296,
  440110725120, 441553007168, 442990237440, 444422415936, 445849542656, 447271617600, 448688640768, 450100612160, 451507531776, 452909399616,
  454306215680, 455697979968, 457084692480, 458466353216, 459842962176, 461214519360, 462581024768, 463942478400, 465298880256, 466650230336,
  467996528640, 469337775168, 470673969920, 472005112896, 473331204096, 474652243520, 475968231168, 477279167040, 478585051136, 479885883456,
  481181664000, 482472392768, 483758069760, 485038694976, 486314268416, 487584790080, 488850259968, 490110678080, 491366044416, 492616358976,
  493861621760, 495101832768, 496336992000, 497567099456, 498792155136, 500012159040, 501227111168, 502437011520, 503641860096, 504841656896,
  506036401920, 507226095168, 508410736640, 509590326336, 510764864256, 511934350400, 513098784768, 514258167360, 515412498176, 516561777216,
  517706004480, 518845179968, 519979303680, 521108375616, 522232395776, 523351364160, 524465280768, 525574145600, 526677958656, 527776719936,
  528870429440, 529959087168, 531042693120, 532121247296, 533194749696, 534263200320, 535326599168, 536384946240, 537438241536, 538486485056,
  539529676800, 540567816768, 541600904960, 542628941376, 543651926016, 544669858880, 545682739968, 546690569280, 547693346816, 548691072576,
  549683746560, 550671368768, 551653939200, 552631457856, 553603924736, 554571339840, 555533703168, 556491014720, 557443274496, 558390482496,
  559332638720, 560269743168, 561201795840, 562128796736, 563050745856, 563967643200, 564879488768, 565786282560, 566688024576, 567584714816,
  568476353280, 569362939968, 570244474880, 571120958016, 571992389376, 572858768960, 573720096768, 574576372800, 575427597056, 576273769536,
  577114890240, 577950959168, 578781976320, 579607941696, 580428855296, 581244717120, 582055527168, 582861285440, 583661991936, 584457646656,
  585248249600, 586033800768, 586814300160, 587589747776, 588360143616, 589125487680, 589885779968, 590641020480, 591391209216, 592136346176,
  592876431360, 593611464768, 594341446400, 595066376256, 595786254336, 596501080640, 597210855168, 597915577920, 598615248896, 599309868096,
  599999435520, 600683951168, 601363415040, 602037827136, 602707187456, 603371496000, 604030752768, 604684957760, 605334110976, 605978212416,
  606617262080, 607251259968, 607880206080, 608504100416, 609122942976, 609736733760, 610345472768, 610949160000, 611547795456, 612141379136,
  612729911040, 613313391168, 613891819520, 614465196096, 615033520896, 615596793920, 616155015168, 616708184640, 617256302336, 617799368256,
  618337382400, 618870344768, 619398255360, 619921114176, 620438921216, 620951676480, 621459379968, 621962031680, 622459631616, 622952179776,
  623439676160, 623922120768, 624399513600, 624871854656, 625339143936, 625801381440, 626258567168, 626710701120, 627157783296, 627599813696,
  628036792320, 628468719168, 628895594240, 629317417536, 629734189056, 630145908800, 630552576768, 630954192960, 631350757376, 631742270016,
  632128730880, 632510139968, 632886497280, 633257802816, 633624056576, 633985258560, 634341408768, 634692507200, 635038553856, 635379548736,
  635715491840, 636046383168, 636372222720, 636693010496, 637008746496, 637319430720, 637625063168, 637925643840, 638221172736, 638511649856,
  638797075200, 639077448768, 639352770560, 639623040576, 639888258816, 640148425280, 640403539968, 640653602880, 640898614016, 641138573376,
  641373480960, 641603336768, 641828140800, 642047893056, 642262593536, 642472242240, 642676839168, 642876384320, 643070877696, 643260319296,
  643444709120, 643624047168, 643798333440, 643967567936, 644131750656, 644290881600, 644444960768, 644593988160, 644737963776, 644876887616,
  645010759680, 645139579968, 645263348480, 645382065216, 645495730176, 645604343360, 645707904768, 645806414400, 645899872256, 645988278336,
  646071632640, 646149935168, 646223185920, 646291384896, 646354532096, 646412627520, 646465671168, 646513663040, 646556603136, 646594491456,
  646627328000, 646655112768, 646677845760, 646695526976, 646708156416, 646715734080, 646718259968, 646715734080, 646708156416, 646695526976,
  646677845760, 646655112768, 646627328000, 646594491456, 646556603136, 646513663040, 646465671168, 646412627520, 646354532096, 646291384896,
  646223185920, 646149935168, 646071632640, 645988278336, 645899872256, 645806414400, 645707904768, 645604343360, 645495730176, 645382065216,
  645263348480, 645139579968, 645010759680, 644876887616, 644737963776, 644593988160, 644444960768, 644290881600, 644131750656, 643967567936,
  643798333440, 643624047168, 643444709120, 643260319296, 643070877696, 642876384320, 642676839168, 642472242240, 642262593536, 642047893056,
  641828140800, 641603336768, 641373480960, 641138573376, 640898614016, 640653602880, 640403539968, 640148425280, 639888258816, 639623040576,
  639352770560, 639077448768, 638797075200, 638511649856, 638221172736, 637925643840, 637625063168, 637319430720, 637008746496, 636693010496,
  636372222720, 636046383168, 635715491840, 635379548736, 635038553856, 634692507200, 634341408768, 633985258560, 633624056576, 633257802816,
  632886497280, 632510139968, 632128730880, 631742270016, 631350757376, 630954192960, 630552576768, 630145908800, 629734189056, 629317417536,
  628895594240, 628468719168, 628036792320, 627599813696, 627157783296, 626710701120, 626258567168, 625801381440, 625339143936, 624871854656,
  624399513600, 623922120768, 623439676160, 622952179776, 622459631616, 621962031680, 621459379968, 620951676480, 620438921216, 619921114176,
  619398255360, 618870344768, 618337382400, 617799368256, 617256302336, 616708184640, 616155015168, 615596793920, 615033520896, 614465196096,
  613891819520, 613313391168, 612729911040, 612141379136, 611547795456, 610949160000, 610345472768, 609736733760, 609122942976, 608504100416,
  607880206080, 607251259968, 606617262080, 605978212416, 605334110976, 604684957760, 604030752768, 603371496000, 602707187456, 602037827136,
  601363415040, 600683951168, 599999435520, 599309868096, 598615248896, 597915577920, 597210855168, 596501080640, 595786254336, 595066376256,
  594341446400, 593611464768, 592876431360, 592136346176, 591391209216, 590641020480, 589885779968, 589125487680, 588360143616, 587589747776,
  586814300160, 586033800768, 585248249600, 584457646656, 583661991936, 582861285440, 582055527168, 581244717120, 580428855296, 579607941696,
  578781976320, 577950959168, 577114890240, 576273769536, 575427597056, 574576372800, 573720096768, 572858768960, 571992389376, 571120958016,
  570244474880, 569362939968, 568476353280, 567584714816, 566688024576, 565786282560, 564879488768, 563967643200, 563050745856, 562128796736,
  561201795840, 560269743168, 559332638720, 558390482496, 557443274496, 556491014720, 555533703168, 554571339840, 553603924736, 552631457856,
  551653939200, 550671368768, 549683746560, 548691072576, 547693346816, 546690569280, 545682739968, 544669858880, 543651926016, 542628941376,
  541600904960, 540567816768, 539529676800, 538486485056, 537438241536, 536384946240, 535326599168, 534263200320, 533194749696, 532121247296,
  531042693120, 529959087168, 528870429440, 527776719936, 526677958656, 525574145600, 524465280768, 523351364160, 522232395776, 521108375616,
  519979303680, 518845179968, 517706004480, 516561777216, 515412498176, 514258167360, 513098784768, 511934350400, 510764864256, 509590326336,
  508410736640, 507226095168, 506036401920, 504841656896, 503641860096, 502437011520, 501227111168, 500012159040, 498792155136, 497567099456,
  496336992000, 495101832768, 493861621760, 492616358976, 491366044416, 490110678080, 488850259968, 487584790080, 486314268416, 485038694976,
  483758069760, 482472392768, 481181664000, 479885883456, 478585051136, 477279167040, 475968231168, 474652243520, 473331204096, 472005112896,
  470673969920, 469337775168, 467996528640, 466650230336, 465298880256, 463942478400, 462581024768, 461214519360, 459842962176, 458466353216,
  457084692480, 455697979968, 454306215680, 452909399616, 451507531776, 450100612160, 448688640768, 447271617600, 445849542656, 444422415936,
  442990237440, 441553007168, 440110725120, 438663391296, 437211005696, 435753568320, 434291079168, 432823538240, 431350945536, 429873301056,
  428390604800, 426902856768, 425410056960, 423912205376, 422409302016, 420901346880, 419388339968, 417870281280, 416347170816, 414819008576,
  413285794560, 411747528768, 410204211200, 408655841856, 407102420736, 405543947840, 403980423168, 402411846720, 400838218496, 399259538496,
  397675806720, 396087023168, 394493187840, 392894300736, 391290361856, 389681371200, 388067328768, 386448234560, 384824088576, 383194890816,
  381560641280, 379921339968, 378276986880, 376627582016, 374973125376, 373313616960, 371649056768, 369979444800, 368304781056, 366625065536,
  364940298240, 363250479168, 361555608320, 359855685696, 358150711296, 356440685120, 354725607168, 353005477440, 351280295936, 349550062656,
  347814777600, 346074440768, 344329052160, 342578611776, 340823119616, 339062575680, 337296979968, 335526332480, 333750633216, 331969882176,
  330184079360, 328393224768, 326597318400, 324796360256, 322990350336, 321179288640, 319363175168, 317542009920, 315715792896, 313884524096,
  312048203520, 310206831168, 308360407040, 306508931136, 304652403456, 302790824000, 300924192768, 299052509760, 297175774976, 295293988416,
  293407150080, 291515259968, 289618318080, 287716324416, 285809278976, 283897181760, 281980032768, 280057832000, 278130579456, 276198275136,
  274260919040, 272318511168, 270371051520, 268418540096, 266460976896, 264498361920, 262530695168, 260557976640, 258580206336, 256597384256,
  254609510400, 252616584768, 250618607360, 248615578176, 246607497216, 244594364480, 242576179968, 240552943680, 238524655616, 236491315776,
  234452924160, 232409480768, 230360985600, 228307438656, 226248839936, 224185189440, 222116487168, 220042733120, 217963927296, 215880069696,
  213791160320, 211697199168, 209598186240, 207494121536, 205385005056, 203270836800, 201151616768, 199027344960, 196898021376, 194763646016,
  192624218880, 190479739968, 188330209280, 186175626816, 184015992576, 181851306560, 179681568768, 177506779200, 175326937856, 173142044736,
  170952099840, 168757103168, 166557054720, 164351954496, 162141802496, 159926598720, 157706343168, 155481035840, 153250676736, 151015265856,
  148774803200, 146529288768, 144278722560, 142023104576, 139762434816, 137496713280, 135225939968, 132950114880, 130669238016, 128383309376,
  126092328960, 123796296768, 121495212800, 119189077056, 116877889536, 114561650240, 112240359168, 109914016320, 107582621696, 105246175296,
  102904677120, 100558127168, 98206525440, 95849871936, 93488166656, 91121409600, 88749600768, 86372740160, 83990827776, 81603863616,
  79211847680, 76814779968, 74412660480, 72005489216, 69593266176, 67175991360, 64753664768, 62326286400, 59893856256, 57456374336,
  55013840640, 52566255168, 50113617920, 47655928896, 45193188096, 42725395520, 40252551168, 37774655040, 35291707136, 32803707456,
  30310656000, 27812552768, 25309397760, 22801190976, 20287932416, 17769622080, 15246259968, 12717846080, 10184380416, 7645862976,
  5102293760, 2553672768, 0]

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
[0, 364273610, 727827715, 1090662315, 1452777410, 1814173000, 2174849085, 2534805665, 2894042740, 3252560309,
  3610358373, 3967436932, 4323795986, 4679435535, 5034355579, 5388556118, 5742037152, 6094798681, 6446840705, 6798163224,
  7148766238, 7498649747, 7847813751, 8196258250, 8543983244, 8890988733, 9237274717, 9582841196, 9927688170, 10271815639,
  10615223603, 10957912062, 11299881016, 11641130465, 11981660409, 12321470848, 12660561782, 12998933211, 13336585135, 13673517554,
  14009730468, 14345223877, 14679997781, 15014052180, 15347387075, 15680002465, 16011898350, 16343074730, 16673531605, 17003268975,
  17332286840, 17660585200, 17988164055, 18315023405, 18641163250, 18966583590, 19291284426, 19615265757, 19938527583, 20261069904,
  20582892720, 20903996031, 21224379837, 21544044138, 21862988934, 22181214225, 22498720011, 22815506292, 23131573068, 23446920339,
  23761548105, 24075456365, 24388645120, 24701114370, 25012864115, 25323894355, 25634205090, 25943796320, 26252668044, 26560820263,
  26868252977, 27174966186, 27480959889, 27786234087, 28090788780, 28394623967, 28697739649, 29000135826, 29301812497, 29602769663,
  29903007323, 30202525478, 30501324128, 30799403272, 31096762911, 31393403044, 31689323672, 31984524794, 32279006411, 32572768522,
  32865811128, 33158134228, 33449737823, 33740621912, 34030786496, 34320231574, 34608957147, 34896963214, 35184249776, 35470816832,
  35756664383, 36041792428, 36326200968, 36609890003, 36892859532, 37175109556, 37456640074, 37737451087, 38017542595, 38296914598,
  38575567095, 38853500087, 39130713574, 39407207556, 39682982033, 39958037005, 40232372472, 40505988434, 40778884891, 41051061843,
  41322519290, 41593257232, 41863275670, 42132574603, 42401154031, 42669013955, 42936154374, 43202575289, 43468276699, 43733258605,
  43997521006, 44261063903, 44523887295, 44785991183, 45047375567, 45308040447, 45567985822, 45827211693, 46085718060, 46343504923,
  46600572282, 46856920137, 47112548488, 47367457335, 47621646678, 47875116516, 48127866850, 48379897680, 48631209006, 48881800828,
  49131673146, 49380825960, 49629259270, 49876973076, 50123967377, 50370242174, 50615797467, 50860633256, 51104749540, 51348146320,
  51590823595, 51832781366, 52074019632, 52314538394, 52554337651, 52793417403, 53031777650, 53269418392, 53506339629, 53742541361,
  53978023588, 54212786309, 54446829525, 54680153236, 54912757441, 55144642140, 55375807334, 55606253022, 55835979204, 56064985880,
  56293273050, 56520840713, 56747688870, 56973817521, 57199226665, 57423916302, 57647886433, 57871137057, 58093668174, 58315479784,
  58536571887, 58756944483, 58976597572, 59195531153, 59413745227, 59631239794, 59848014853, 60064070405, 60279406449, 60494022986,
  60707920015, 60921097537, 61133555551, 61345294058, 61556313057, 61766612549, 61976192533, 62185053010, 62393193980, 62600615442,
  62807317397, 63013299845, 63218562786, 63423106220, 63626930147, 63830034568, 64032419482, 64234084890, 64435030792, 64635257188,
  64834764078, 65033551462, 65231619341, 65428967715, 65625596584, 65821505948, 66016695807, 66211166162, 66404917013, 66597948360,
  66790260204, 66981852545, 67172725383, 67362878718, 67552312550, 67741026880, 67929021708, 68116297035, 68302852860, 68488689184,
  68673806007, 68858203329, 69041881151, 69224839473, 69407078295, 69588597617, 69769397439, 69949477761, 70128838584, 70307479907,
  70485401731, 70662604056, 70839086882, 71014850209, 71189894037, 71364218366, 71537823196, 71710708526, 71882874357, 72054320689,
  72225047521, 72395054854, 72564342687, 72732911020, 72900759853, 73067889185, 73234299017, 73399989348, 73564960177, 73729211505,
  73892743331, 74055555654, 74217648474, 74379021791, 74539675605, 74699609914, 74858824719, 75017320019, 75175095813, 75332152101,
  75488488883, 75644106158, 75799003925, 75953182184, 76106640934, 76259380175, 76411399906, 76562700127, 76713280837, 76863142035,
  77012283721, 77160705895, 77308408555, 77455391702, 77601655335, 77747199453, 77892024056, 78036129143, 78179514714, 78322180769,
  78464127307, 78605354328, 78745861832, 78885649818, 79024718286, 79163067236, 79300696667, 79437606580, 79573796974, 79709267849,
  79844019205, 79978051043, 80111363362, 80243956162, 80375829444, 80506983207, 80637417452, 80767132180, 80896127390, 81024403083,
  81151959260, 81278795921, 81404913067, 81530310698, 81654988815, 81778947419, 81902186510, 82024706090, 82146506159, 82267586718,
  82387947769, 82507589312, 82626511349, 82744713881, 82862196909, 82978960434, 83095004458, 83210328981, 83324934006, 83438819534,
  83551985566, 83664432104, 83776159149, 83887166703, 83997454767, 84107023343, 84215872432, 84324002036, 84431412157, 84538102796,
  84644073954, 84749325633, 84853857835, 84957670560, 85060763810, 85163137587, 85264791891, 85365726723, 85465942085, 85565437977,
  85664214399, 85762271352, 85859608837, 85956226854, 86052125402, 86147304482, 86241764094, 86335504237, 86428524910, 86520826113,
  86612407844, 86703270103, 86793412888, 86882836198, 86971540031, 87059524386, 87146789260, 87233334652, 87319160559, 87404266979,
  87488653910, 87572321349, 87655269294, 87737497741, 87819006688, 87899796132, 87979866070, 88059216499, 88137847416, 88215758817,
  88292950699, 88369423059, 88445175894, 88520209200, 88594522974, 88668117213, 88740991914, 88813147073, 88884582687, 88955298753,
  89025295268, 89094572229, 89163129633, 89230967478, 89298085760, 89364484478, 89430163628, 89495123209, 89559363218, 89622883653,
  89685684513, 89747765796, 89809127500, 89869769625, 89929692169, 89988895132, 90047378512, 90105142310, 90162186526, 90218511159,
  90274116210, 90329001680, 90383167570, 90436613880, 90489340613, 90541347770, 90592635353, 90643203364, 90693051806, 90742180681,
  90790589993, 90838279745, 90885249941, 90931500584, 90977031679, 91021843231, 91065935244, 91109307723, 91151960674, 91193894102,
  91235108013, 91275602413, 91315377308, 91354432705, 91392768610, 91430385030, 91467281973, 91503459445, 91538917455, 91573656009,
  91607675116, 91640974783, 91673555018, 91705415829, 91736557224, 91766979212, 91796681800, 91825664997, 91853928810, 91881473248,
  91908298318, 91934404028, 91959790386, 91984457399, 92008405074, 92031633418, 92054142437, 92075932138, 92097002527, 92117353609,
  92136985389, 92155897871, 92174091059, 92191564957, 92208319566, 92224354889, 92239670926, 92254267677, 92268145141, 92281303316,
  92293742199, 92305461785, 92316462069, 92326743043, 92336304699, 92345147027, 92353270014, 92360673647, 92367357911, 92373322790,
  92378568265, 92383094319, 92386900931, 92389988082, 92392355750, 92394003915, 92394932554, 92395141645, 92394631166, 92393401094,
  92391451407, 92388782082, 92385393097, 92381284431, 92376456061, 92370907967, 92364640128, 92357652524, 92349945136, 92341517945,
  92332370933, 92322504084, 92311917381, 92300610809, 92288584355, 92275838005, 92262371747, 92248185571, 92233279467, 92217653427,
  92201307444, 92184241513, 92166455628, 92147949787, 92128723988, 92108778231, 92088112517, 92066726848, 92044621229, 92021795665,
  91998250163, 91973984732, 91948999382, 91923294125, 91896868973, 91869723942, 91841859048, 91813274308, 91783969741, 91753945368,
  91723201211, 91691737293, 91659553639, 91626650274, 91593027226, 91558684523, 91523622194, 91487840270, 91451338782, 91414117763,
  91376177247, 91337517268, 91298137861, 91258039062, 91217220909, 91175683438, 91133426688, 91090450698, 91046755506, 91002341152,
  90957207675, 90911355116, 90864783514, 90817492909, 90769483341, 90720754849, 90671307473, 90621141252, 90570256224, 90518652427,
  90466329899, 90413288675, 90359528791, 90305050280, 90249853176, 90193937510, 90137303312, 90079950611, 90021879433, 89963089802,
  89903581741, 89843355270, 89782410407, 89720747167, 89658365562, 89595265601, 89531447290, 89466910632, 89401655626, 89335682266,
  89268990544, 89201580447, 89133451957, 89064605051, 88995039701, 88924755874, 88853753532, 88782032630, 88709593116, 88636434933,
  88562558016, 88487962293, 88412647684, 88336614100, 88259861445, 88182389612, 88104198486, 88025287940, 87945657836, 87865308026,
  87784238349, 87702448630, 87619938680, 87536708295, 87452757255, 87368085321, 87282692274, 87196577911, 87109742048, 87022184516,
  86933905163, 86844903852, 86755180468, 86664734904, 86573567070, 86481676890, 86389064302, 86295729257, 86201671720, 86106891669,
  86011389094, 85915163997, 85818216391, 85720546302, 85622153766, 85523038829, 85423201548, 85322641989, 85221360229, 85119356352,
  85016630452, 84913182631, 84809012999, 84704121673, 84598508779, 84492174447, 84385118817, 84277342033, 84168844245, 84059625609,
  83949686287, 83839026444, 83727646250, 83615545879, 83502725509, 83389185322, 83274925508, 83159946268, 83044247806, 82927830326,
  82810694034, 82692839136, 82574265839, 82454974348, 82334964868, 82214237609, 82092792779, 81970630584, 81847751227, 81724154910,
  81599841830, 81474812181, 81349066155, 81222603939, 81095425716, 80967531665, 80838921958, 80709596764, 80579556245, 80448800558,
  80317329852, 80185144273, 80052243960, 79918629044, 79784299648, 79649255885, 79513497859, 79377025666, 79239839391, 79101939108,
  78963324879, 78823996756, 78683954780, 78543198978, 78401729364, 78259545939, 78116648691, 77973037594, 77828712605, 77683673667,
  77537920706, 77391453629, 77244272329, 77096376677, 76947766529, 76798441718, 76648402059, 76497647344, 76346177344, 76193991807,
  76041090458, 75887472997, 75733139098, 75578088409, 75422320551, 75265835115, 75108631663, 74950709728, 74792068809, 74632708373,
  74472627850, 74311826634, 74150304080, 73988059504, 73825092178, 73661401332, 73496986148, 73331845761, 73165979254, 72999385657,
  72832063940, 72664013015, 72495231728, 72325718856, 72155473103, 71984493095, 71812777373, 71640324385, 71467132480, 71293199898,
  71118524756, 70943105038, 70766938574, 70590023021, 70412355823, 70233939103, 70054775029, 69874865649, 69694212850, 69512818564,
  69330684687, 69147813798, 68964207116, 68779866466, 68594793638, 68408990385, 68222458421, 68035199423, 67847215031, 67658506848,
  67469076394, 67278925197, 67088054746, 66896466495, 66704161858, 66511142212, 66317408847, 66122963065, 65927806128, 65731939261,
  65535363649, 65338080389, 65140090589, 64941395318, 64741995606, 64541892443, 64341086780, 64139579528, 63937371556, 63734463642,
  63530856575, 63326551103, 63121547934, 62915847734, 62709451127, 62502359370, 62294574236, 62086096089, 61876925365, 61667062341,
  61456507249, 61245260394, 61033321917, 60820691913, 60607371162, 60393359660, 60178657355, 59963264147, 59747179888, 59530404380,
  59312937375, 59094778707, 58875928025, 58656384926, 58436148953, 58215219734, 57993596703, 57771279239, 57548266806, 57324558667,
  57100154468, 56875053497, 56649254831, 56422757485, 56195560409, 55967662489, 55739062704, 55509759805, 55279752471, 55049039312,
  54817618865, 54585489764, 54352650393, 54119099056, 53884833977, 53649853562, 53414156003, 53177739004, 52940600599, 52702738633,
  52464150682, 52224834539, 51984787553, 51744007364, 51502491059, 51260235910, 51017238988, 50773497227, 50529007463, 50283766368,
  50037770445, 49791016078, 49543499497, 49295216772, 49046163821, 48796336346, 48545730049, 48294340242, 48042162025, 47789190281,
  47535419655, 47280844540, 47025459067, 46769257076, 46512232105, 46254377363, 45995685792, 45736149836, 45475761520, 45214512417,
  44952393598, 44689395582, 44425508281, 44160720927, 43895022022, 43628399148, 43360838898, 43092326722, 42822846724, 42552381417,
  42280911360, 42008414709, 41734866553, 41460237195, 41185132189, 40909559457, 40633505620, 40356951694, 40079905620, 39802364517,
  39524419081, 39245895011, 38966872594, 38687348817, 38407320628, 38126784931, 37845738589, 37564178419, 37282101196, 36999497744,
  36716370651, 36432716549, 36148532020, 35863813597, 35578557761, 35292754749, 35006407134, 34719511235, 34432063326, 34144059599,
  33855489731, 33566356282, 33276655288, 32986382694, 32695534391, 32404106204, 32112093889, 31819493130, 31526292614, 31232494813,
  30938095189, 30643089123, 30347471915, 30051238784, 29754472636, 29457241849, 29159365085, 28860851956, 28561682183, 28261850265,
  27961365990, 27660208270, 27358371312, 27055944232, 26752825838, 26449009949, 26144490289, 25839260420, 25533313787, 25226643713,
  24919260495, 24611139970, 24302275017, 23992658320, 23682300434, 23371175678, 23059276263, 22746612897, 22433158642, 22118962691,
  21803978185, 21488176868, 21171549735, 20854087508, 20535780691, 20216640394, 19896635706, 19575756345, 19253991771, 18931331103,
  18607785653, 18283321407, 17957926508, 17631588768, 17304329929, 16976120841, 16646896121, 16316696317, 15985494957, 15653254926,
  15320002083, 14985676268, 14650312905, 14313837599, 13976271551, 13637585969, 13297760030, 12956777824, 12614615078, 12271246315,
  11926652638, 11580810412, 11233695137, 10885283089, 10535541957, 10184467705, 9832005002, 9478122019, 9122785198, 8765958805,
  8407604645, 8047682938, 7686150129, 7322960793, 6958065591, 6591423077, 6222961387, 5852618723, 5480328056, 5106015864,
  4729601458, 4350996413, 3970102167, 3586813160, 3200998297, 2812516613, 2421206006, 2026876890, 1629306744, 1228223908,
  823296604, 414104365, 0]

private def eVec130 : List Nat :=
[0, 3801095, 7598960, 11393562, 15184867, 18972838, 22757444, 26538648, 30316418, 34090718,
  37861515, 41628774, 45392463, 49152546, 52908991, 56661763, 60410828, 64156154, 67897706, 71635452,
  75369356, 79099387, 82825512, 86547695, 90265906, 93980109, 97690274, 101396366, 105098352, 108796200,
  112489877, 116179351, 119864588, 123545557, 127222224, 130894557, 134562525, 138226094, 141885232, 145539908,
  149190090, 152835744, 156476840, 160113346, 163745229, 167372458, 170995002, 174612828, 178225906, 181834204,
  185437691, 189036335, 192630105, 196218971, 199802900, 203381862, 206955827, 210524763, 214088639, 217647426,
  221201092, 224749606, 228292939, 231831060, 235363939, 238891545, 242413849, 245930820, 249442428, 252948644,
  256449438, 259944779, 263434639, 266918987, 270397794, 273871031, 277338669, 280800677, 284257027, 287707690,
  291152637, 294591839, 298025266, 301452891, 304874684, 308290617, 311700661, 315104787, 318502969, 321895176,
  325281381, 328661556, 332035672, 335403703, 338765619, 342121393, 345470997, 348814404, 352151586, 355482516,
  358807166, 362125509, 365437518, 368743165, 372042424, 375335268, 378621669, 381901601, 385175038, 388441952,
  391702317, 394956107, 398203295, 401443855, 404677761, 407904987, 411125506, 414339293, 417546323, 420746568,
  423940004, 427126605, 430306346, 433479200, 436645144, 439804151, 442956197, 446101256, 449239304, 452370315,
  455494265, 458611129, 461720883, 464823503, 467918962, 471007239, 474088307, 477162144, 480228724, 483288025,
  486340021, 489384690, 492422008, 495451951, 498474496, 501489619, 504497297, 507497507, 510490225, 513475429,
  516453095, 519423202, 522385725, 525340643, 528287933, 531227572, 534159538, 537083808, 540000362, 542909175,
  545810227, 548703496, 551588959, 554466596, 557336383, 560198301, 563052327, 565898440, 568736618, 571566842,
  574389089, 577203339, 580009571, 582807763, 585597897, 588379950, 591153902, 593919733, 596677423, 599426952,
  602168299, 604901445, 607626369, 610343051, 613051473, 615751615, 618443456, 621126978, 623802161, 626468986,
  629127435, 631777487, 634419124, 637052327, 639677078, 642293357, 644901147, 647500429, 650091185, 652673396,
  655247044, 657812111, 660368580, 662916432, 665455650, 667986216, 670508113, 673021323, 675525829, 678021613,
  680508659, 682986949, 685456467, 687917195, 690369117, 692812217, 695246478, 697671883, 700088416, 702496061,
  704894801, 707284622, 709665506, 712037438, 714400402, 716754383, 719099364, 721435332, 723762270, 726080163,
  728388996, 730688754, 732979422, 735260986, 737533430, 739796740, 742050902, 744295900, 746531722, 748758352,
  750975776, 753183981, 755382952, 757572677, 759753140, 761924329, 764086230, 766238830, 768382115, 770516073,
  772640689, 774755952, 776861848, 778958364, 781045488, 783123208, 785191510, 787250383, 789299815, 791339792,
  793370303, 795391337, 797402881, 799404923, 801397452, 803380456, 805353925, 807317845, 809272208, 811217000,
  813152212, 815077832, 816993849, 818900254, 820797034, 822684180, 824561682, 826429528, 828287709, 830136215,
  831975035, 833804160, 835623581, 837433286, 839233268, 841023515, 842804020, 844574772, 846335763, 848086983,
  849828424, 851560076, 853281931, 854993981, 856696216, 858388628, 860071210, 861743952, 863406846, 865059885,
  866703061, 868336365, 869959791, 871573330, 873176975, 874770719, 876354553, 877928472, 879492468, 881046534,
  882590663, 884124848, 885649083, 887163361, 888667675, 890162020, 891646388, 893120775, 894585172, 896039576,
  897483980, 898918378, 900342764, 901757133, 903161480, 904555798, 905940084, 907314332, 908678536, 910032692,
  911376795, 912710840, 914034823, 915348739, 916652584, 917946353, 919230043, 920503648, 921767166, 923020591,
  924263922, 925497152, 926720280, 927933302, 929136213, 930329012, 931511694, 932684257, 933846698, 934999013,
  936141200, 937273257, 938395180, 939506968, 940608617, 941700126, 942781493, 943852714, 944913789, 945964716,
  947005493, 948036117, 949056588, 950066904, 951067063, 952057065, 953036909, 954006592, 954966115, 955915475,
  956854674, 957783709, 958702581, 959611288, 960509831, 961398209, 962276422, 963144470, 964002353, 964850071,
  965687624, 966515013, 967332238, 968139299, 968936198, 969722934, 970499509, 971265924, 972022180, 972768277,
  973504217, 974230001, 974945631, 975651108, 976346434, 977031611, 977706639, 978371522, 979026261, 979670858,
  980305315, 980929635, 981543821, 982147873, 982741796, 983325592, 983899263, 984462813, 985016244, 985559559,
  986092763, 986615857, 987128845, 987631731, 988124518, 988607211, 989079812, 989542325, 989994755, 990437105,
  990869380, 991291584, 991703720, 992105795, 992497811, 992879774, 993251689, 993613560, 993965391, 994307189,
  994638958, 994960704, 995272431, 995574145, 995865851, 996147556, 996419264, 996680982, 996932714, 997174469,
  997406250, 997628065, 997839919, 998041819, 998233772, 998415783, 998587860, 998750009, 998902236, 999044550,
  999176956, 999299461, 999412074, 999514801, 999607649, 999690626, 999763739, 999826997, 999880406, 999923974,
  999957710, 999981620, 999995715, 1000000000, 999994485, 999979178, 999954087, 999919222, 999874589, 999820199,
  999756059, 999682179, 999598567, 999505233, 999402186, 999289434, 999166988, 999034856, 998893048, 998741573,
  998580441, 998409661, 998229244, 998039200, 997839537, 997630267, 997411399, 997182943, 996944910, 996697311,
  996440154, 996173452, 995897214, 995611452, 995316175, 995011395, 994697123, 994373369, 994040145, 993697462,
  993345331, 992983763, 992612770, 992232363, 991842554, 991443354, 991034775, 990616829, 990189528, 989752883,
  989306907, 988851612, 988387010, 987913113, 987429933, 986937484, 986435778, 985924827, 985404644, 984875242,
  984336633, 983788831, 983231849, 982665700, 982090397, 981505954, 980912383, 980309699, 979697914, 979077043,
  978447099, 977808097, 977160049, 976502970, 975836875, 975161776, 974477689, 973784628, 973082606, 972371640,
  971651742, 970922928, 970185213, 969438611, 968683137, 967918806, 967145633, 966363634, 965572823, 964773215,
  963964827, 963147673, 962321769, 961487131, 960643774, 959791713, 958930966, 958061547, 957183472, 956296758,
  955401420, 954497476, 953584940, 952663829, 951734160, 950795950, 949849213, 948893968, 947930231, 946958018,
  945977346, 944988232, 943990694, 942984747, 941970409, 940947697, 939916629, 938877221, 937829490, 936773455,
  935709132, 934636538, 933555693, 932466612, 931369313, 930263815, 929150135, 928028290, 926898300, 925760180,
  924613950, 923459628, 922297231, 921126778, 919948286, 918761774, 917567261, 916364764, 915154302, 913935893,
  912709556, 911475309, 910233171, 908983160, 907725295, 906459594, 905186077, 903904761, 902615667, 901318812,
  900014215, 898701896, 897381873, 896054165, 894718792, 893375771, 892025124, 890666867, 889301022, 887927606,
  886546639, 885158140, 883762129, 882358625, 880947646, 879529214, 878103346, 876670063, 875229384, 873781330,
  872325920, 870863175, 869393114, 867915759, 866431130, 864939247, 863440131, 861933804, 860420286, 858899597,
  857371761, 855836797, 854294727, 852745572, 851189355, 849626096, 848055818, 846478542, 844894291, 843303085,
  841704948, 840099901, 838487967, 836869168, 835243526, 833611063, 831971802, 830325766, 828672977, 827013458,
  825347230, 823674318, 821994744, 820308531, 818615701, 816916277, 815210283, 813497741, 811778674, 810053106,
  808321059, 806582557, 804837622, 803086278, 801328548, 799564456, 797794023, 796017275, 794234233, 792444922,
  790649364, 788847583, 787039602, 785225444, 783405134, 781578693, 779746146, 777907515, 776062825, 774212099,
  772355359, 770492629, 768623933, 766749294, 764868735, 762982280, 761089951, 759191773, 757287768, 755377960,
  753462372, 751541027, 749613949, 747681161, 745742685, 743798546, 741848766, 739893368, 737932376, 735965813,
  733993701, 732016065, 730032926, 728044308, 726050233, 724050726, 722045808, 720035503, 718019833, 715998821,
  713972490, 711940863, 709903962, 707861811, 705814431, 703761845, 701704076, 699641147, 697573080, 695499897,
  693421621, 691338273, 689249878, 687156456, 685058030, 682954622, 680846254, 678732948, 676614727, 674491613,
  672363626, 670230790, 668093126, 665950656, 663803402, 661651385, 659494627, 657333149, 655166974, 652996123,
  650820616, 648640476, 646455724, 644266381, 642072469, 639874022, 637671075, 635463664, 633251822, 631035583,
  628814982, 626590051, 624360825, 622127335, 619889616, 617647699, 615401617, 613151402, 610897085, 608638699,
  606376274, 604109842, 601839433, 599565078, 597286807, 595004651, 592718639, 590428801, 588135166, 585837765,
  583536624, 581231774, 578923243, 576611059, 574295251, 571975846, 569652871, 567326355, 564996325, 562662807,
  560325828, 557985415, 555641595, 553294394, 550943837, 548589951, 546232761, 543872292, 541508570, 539141620,
  536771467, 534398134, 532021648, 529642031, 527259308, 524873504, 522484640, 520092742, 517697833, 515299935,
  512899072, 510495266, 508088541, 505678918, 503266419, 500851068, 498432886, 496011894, 493588115, 491161569,
  488732278, 486300264, 483865547, 481428147, 478988086, 476545384, 474100061, 471652138, 469201634, 466748570,
  464292964, 461834837, 459374208, 456911096, 454445521, 451977501, 449507054, 447034201, 444558959, 442081346,
  439601381, 437119082, 434634467, 432147554, 429658360, 427166903, 424673200, 422177269, 419679127, 417178791,
  414676277, 412171602, 409664784, 407155838, 404644781, 402131629, 399616398, 397099104, 394579764, 392058392,
  389535005, 387009617, 384482245, 381952904, 379421608, 376888374, 374353215, 371816146, 369277183, 366736339,
  364193629, 361649069, 359102671, 356554450, 354004420, 351452594, 348898988, 346343614, 343786486, 341227617,
  338667022, 336104712, 333540702, 330975005, 328409308, 325843611, 323277914, 320712217, 318146520, 315580823,
  313015126, 310449429, 307883732, 305318035, 302752338, 300186641, 297620944, 295055247, 292489550, 289923853,
  287358156, 284792459, 282226762, 279661065, 277095368, 274529671, 271963974, 269398277, 266832580, 264266883,
  261701186, 259135489, 256569792, 254004095, 251438398, 248872701, 246307004, 243741307, 241175610, 238609913,
  236044216, 233478518, 230912820, 228347122, 225781424, 223215726, 220650028, 218084330, 215518632, 212952934,
  210387236, 207821538, 205255840, 202690142, 200124444, 197558746, 194993048, 192427350, 189861652, 187295954,
  184730256, 182164558, 179598860, 177033162, 174467464, 171901766, 169336068, 166770370, 164204672, 161638974,
  159073276, 156507578, 153941880, 151376182, 148810484, 146244786, 143679088, 141113390, 138547692, 135981994,
  133416296, 130850598, 128284900, 125719202, 123153504, 120587806, 118022108, 115456410, 112890712, 110325014,
  107759316, 105193618, 102627920, 100062222, 97496524, 94930826, 92365128, 89799430, 87233732, 84668034,
  82102336, 79536638, 76970940, 74405242, 71839544, 69273846, 66708148, 64142450, 61576752, 59011054,
  56445356, 53879658, 51313960, 48748262, 46182564, 43616866, 41051168, 38485470, 35919772, 33354074,
  30788376, 28222678, 25656980, 23091282, 20525584, 17959886, 15394188, 12828490, 10262792, 7697094,
  5131396, 2565698, 0]

private def u130 : List Nat :=
[0, 364273611, 727827716, 1090662316, 1452777411, 1814173001, 2174849086, 2534805666, 2894042741, 3252560310,
  3610358374, 3967436933, 4323795987, 4679435537, 5034355581, 5388556120, 5742037154, 6094798683, 6446840707, 6798163226,
  7148766240, 7498649749, 7847813753, 8196258252, 8543983246, 8890988735, 9237274720, 9582841199, 9927688173, 10271815642,
  10615223606, 10957912065, 11299881019, 11641130468, 11981660412, 12321470851, 12660561785, 12998933214, 13336585138, 13673517558,
  14009730472, 14345223881, 14679997785, 15014052184, 15347387079, 15680002469, 16011898354, 16343074734, 16673531609, 17003268979,
  17332286844, 17660585204, 17988164060, 18315023410, 18641163255, 18966583595, 19291284431, 19615265762, 19938527588, 20261069909,
  20582892725, 20903996036, 21224379842, 21544044143, 21862988939, 22181214231, 22498720017, 22815506298, 23131573074, 23446920345,
  23761548111, 24075456371, 24388645126, 24701114376, 25012864121, 25323894361, 25634205096, 25943796326, 26252668050, 26560820270,
  26868252984, 27174966193, 27480959896, 27786234094, 28090788787, 28394623974, 28697739656, 29000135833, 29301812504, 29602769670,
  29903007330, 30202525485, 30501324135, 30799403280, 31096762919, 31393403052, 31689323680, 31984524802, 32279006419, 32572768530,
  32865811136, 33158134236, 33449737831, 33740621920, 34030786504, 34320231582, 34608957155, 34896963223, 35184249785, 35470816841,
  35756664392, 36041792437, 36326200977, 36609890012, 36892859541, 37175109565, 37456640083, 37737451096, 38017542604, 38296914607,
  38575567104, 38853500096, 39130713584, 39407207566, 39682982043, 39958037015, 40232372482, 40505988444, 40778884901, 41051061853,
  41322519300, 41593257242, 41863275680, 42132574613, 42401154041, 42669013965, 42936154384, 43202575300, 43468276710, 43733258616,
  43997521017, 44261063914, 44523887306, 44785991194, 45047375578, 45308040458, 45567985833, 45827211704, 46085718071, 46343504934,
  46600572293, 46856920148, 47112548499, 47367457347, 47621646690, 47875116528, 48127866862, 48379897692, 48631209018, 48881800840,
  49131673158, 49380825972, 49629259282, 49876973088, 50123967389, 50370242186, 50615797479, 50860633268, 51104749552, 51348146333,
  51590823608, 51832781379, 52074019645, 52314538407, 52554337664, 52793417416, 53031777663, 53269418405, 53506339642, 53742541374,
  53978023601, 54212786322, 54446829538, 54680153249, 54912757454, 55144642153, 55375807347, 55606253036, 55835979218, 56064985894,
  56293273064, 56520840727, 56747688884, 56973817535, 57199226679, 57423916316, 57647886447, 57871137071, 58093668188, 58315479798,
  58536571901, 58756944497, 58976597586, 59195531167, 59413745241, 59631239809, 59848014868, 60064070420, 60279406464, 60494023001,
  60707920030, 60921097552, 61133555566, 61345294073, 61556313072, 61766612564, 61976192548, 62185053025, 62393193995, 62600615457,
  62807317412, 63013299860, 63218562801, 63423106235, 63626930163, 63830034584, 64032419498, 64234084906, 64435030808, 64635257204,
  64834764094, 65033551478, 65231619357, 65428967731, 65625596600, 65821505964, 66016695823, 66211166178, 66404917029, 66597948376,
  66790260220, 66981852561, 67172725399, 67362878734, 67552312566, 67741026897, 67929021725, 68116297052, 68302852877, 68488689201,
  68673806024, 68858203346, 69041881168, 69224839490, 69407078312, 69588597634, 69769397456, 69949477778, 70128838601, 70307479924,
  70485401748, 70662604073, 70839086899, 71014850226, 71189894054, 71364218383, 71537823213, 71710708543, 71882874374, 72054320707,
  72225047539, 72395054872, 72564342705, 72732911038, 72900759871, 73067889203, 73234299035, 73399989366, 73564960195, 73729211523,
  73892743349, 74055555672, 74217648492, 74379021809, 74539675623, 74699609932, 74858824737, 75017320037, 75175095831, 75332152119,
  75488488901, 75644106176, 75799003943, 75953182202, 76106640952, 76259380194, 76411399925, 76562700146, 76713280856, 76863142054,
  77012283740, 77160705914, 77308408574, 77455391721, 77601655354, 77747199472, 77892024075, 78036129162, 78179514733, 78322180788,
  78464127326, 78605354347, 78745861851, 78885649837, 79024718305, 79163067255, 79300696686, 79437606599, 79573796993, 79709267868,
  79844019224, 79978051062, 80111363381, 80243956181, 80375829463, 80506983226, 80637417472, 80767132200, 80896127410, 81024403103,
  81151959280, 81278795941, 81404913087, 81530310718, 81654988835, 81778947439, 81902186530, 82024706110, 82146506179, 82267586738,
  82387947789, 82507589332, 82626511369, 82744713901, 82862196929, 82978960454, 83095004478, 83210329001, 83324934026, 83438819554,
  83551985586, 83664432124, 83776159169, 83887166723, 83997454787, 84107023363, 84215872452, 84324002056, 84431412177, 84538102816,
  84644073974, 84749325653, 84853857855, 84957670580, 85060763830, 85163137607, 85264791912, 85365726744, 85465942106, 85565437998,
  85664214420, 85762271373, 85859608858, 85956226875, 86052125423, 86147304503, 86241764115, 86335504258, 86428524931, 86520826134,
  86612407865, 86703270124, 86793412909, 86882836219, 86971540052, 87059524407, 87146789281, 87233334673, 87319160580, 87404267000,
  87488653931, 87572321370, 87655269315, 87737497762, 87819006709, 87899796153, 87979866091, 88059216520, 88137847437, 88215758838,
  88292950720, 88369423080, 88445175915, 88520209221, 88594522995, 88668117234, 88740991935, 88813147094, 88884582708, 88955298774,
  89025295289, 89094572250, 89163129654, 89230967499, 89298085781, 89364484499, 89430163649, 89495123230, 89559363239, 89622883674,
  89685684534, 89747765817, 89809127521, 89869769646, 89929692190, 89988895153, 90047378533, 90105142331, 90162186547, 90218511180,
  90274116231, 90329001701, 90383167591, 90436613901, 90489340634, 90541347791, 90592635374, 90643203385, 90693051827, 90742180702,
  90790590014, 90838279766, 90885249962, 90931500605, 90977031700, 91021843252, 91065935265, 91109307744, 91151960695, 91193894123,
  91235108034, 91275602434, 91315377329, 91354432726, 91392768631, 91430385051, 91467281994, 91503459466, 91538917476, 91573656030,
  91607675137, 91640974804, 91673555039, 91705415850, 91736557245, 91766979233, 91796681821, 91825665018, 91853928831, 91881473269,
  91908298339, 91934404049, 91959790407, 91984457420, 92008405095, 92031633439, 92054142458, 92075932159, 92097002548, 92117353630,
  92136985410, 92155897892, 92174091080, 92191564978, 92208319587, 92224354910, 92239670947, 92254267698, 92268145162, 92281303337,
  92293742220, 92305461806, 92316462090, 92326743064, 92336304720, 92345147048, 92353270035, 92360673668, 92367357932, 92373322811,
  92378568286, 92383094340, 92386900952, 92389988103, 92392355771, 92394003936, 92394932575, 92395141666, 92394631187, 92393401115,
  92391451428, 92388782103, 92385393118, 92381284452, 92376456082, 92370907988, 92364640149, 92357652545, 92349945157, 92341517966,
  92332370954, 92322504105, 92311917402, 92300610830, 92288584376, 92275838026, 92262371768, 92248185592, 92233279488, 92217653448,
  92201307465, 92184241534, 92166455649, 92147949808, 92128724009, 92108778252, 92088112538, 92066726869, 92044621250, 92021795686,
  91998250184, 91973984753, 91948999403, 91923294146, 91896868994, 91869723963, 91841859069, 91813274329, 91783969762, 91753945389,
  91723201232, 91691737314, 91659553660, 91626650295, 91593027247, 91558684544, 91523622215, 91487840291, 91451338803, 91414117784,
  91376177268, 91337517289, 91298137882, 91258039083, 91217220929, 91175683458, 91133426708, 91090450718, 91046755526, 91002341172,
  90957207695, 90911355136, 90864783534, 90817492929, 90769483361, 90720754869, 90671307493, 90621141272, 90570256244, 90518652447,
  90466329919, 90413288695, 90359528811, 90305050300, 90249853196, 90193937530, 90137303332, 90079950631, 90021879453, 89963089822,
  89903581761, 89843355290, 89782410427, 89720747187, 89658365582, 89595265621, 89531447310, 89466910652, 89401655646, 89335682286,
  89268990564, 89201580467, 89133451977, 89064605071, 88995039721, 88924755894, 88853753552, 88782032649, 88709593135, 88636434952,
  88562558035, 88487962312, 88412647703, 88336614119, 88259861464, 88182389631, 88104198505, 88025287959, 87945657855, 87865308045,
  87784238368, 87702448649, 87619938699, 87536708314, 87452757274, 87368085340, 87282692293, 87196577930, 87109742067, 87022184535,
  86933905182, 86844903871, 86755180487, 86664734923, 86573567089, 86481676909, 86389064321, 86295729276, 86201671739, 86106891688,
  86011389113, 85915164015, 85818216409, 85720546320, 85622153784, 85523038847, 85423201566, 85322642007, 85221360247, 85119356370,
  85016630470, 84913182649, 84809013017, 84704121691, 84598508797, 84492174465, 84385118835, 84277342051, 84168844263, 84059625627,
  83949686305, 83839026462, 83727646268, 83615545897, 83502725527, 83389185340, 83274925526, 83159946286, 83044247824, 82927830344,
  82810694051, 82692839153, 82574265856, 82454974365, 82334964885, 82214237626, 82092792796, 81970630601, 81847751244, 81724154927,
  81599841847, 81474812198, 81349066172, 81222603956, 81095425733, 80967531682, 80838921975, 80709596781, 80579556262, 80448800575,
  80317329869, 80185144290, 80052243977, 79918629061, 79784299665, 79649255902, 79513497875, 79377025682, 79239839407, 79101939124,
  78963324895, 78823996772, 78683954796, 78543198994, 78401729380, 78259545955, 78116648707, 77973037610, 77828712621, 77683673683,
  77537920722, 77391453645, 77244272345, 77096376693, 76947766545, 76798441734, 76648402075, 76497647360, 76346177360, 76193991823,
  76041090473, 75887473012, 75733139113, 75578088424, 75422320566, 75265835130, 75108631678, 74950709743, 74792068824, 74632708388,
  74472627865, 74311826649, 74150304095, 73988059519, 73825092193, 73661401347, 73496986163, 73331845776, 73165979269, 72999385672,
  72832063955, 72664013030, 72495231743, 72325718870, 72155473117, 71984493109, 71812777387, 71640324399, 71467132494, 71293199912,
  71118524770, 70943105052, 70766938588, 70590023035, 70412355837, 70233939117, 70054775043, 69874865663, 69694212864, 69512818578,
  69330684701, 69147813812, 68964207130, 68779866480, 68594793652, 68408990398, 68222458434, 68035199436, 67847215044, 67658506861,
  67469076407, 67278925210, 67088054759, 66896466508, 66704161871, 66511142225, 66317408860, 66122963078, 65927806141, 65731939274,
  65535363662, 65338080402, 65140090602, 64941395331, 64741995619, 64541892456, 64341086792, 64139579540, 63937371568, 63734463654,
  63530856587, 63326551115, 63121547946, 62915847746, 62709451139, 62502359382, 62294574248, 62086096101, 61876925377, 61667062353,
  61456507261, 61245260406, 61033321929, 60820691925, 60607371174, 60393359672, 60178657366, 59963264158, 59747179899, 59530404391,
  59312937386, 59094778718, 58875928036, 58656384937, 58436148964, 58215219745, 57993596714, 57771279250, 57548266817, 57324558678,
  57100154479, 56875053508, 56649254842, 56422757496, 56195560420, 55967662500, 55739062714, 55509759815, 55279752481, 55049039322,
  54817618875, 54585489774, 54352650403, 54119099066, 53884833987, 53649853572, 53414156013, 53177739014, 52940600609, 52702738643,
  52464150692, 52224834549, 51984787563, 51744007374, 51502491069, 51260235919, 51017238997, 50773497236, 50529007472, 50283766377,
  50037770454, 49791016087, 49543499506, 49295216781, 49046163830, 48796336355, 48545730058, 48294340251, 48042162034, 47789190290,
  47535419664, 47280844549, 47025459076, 46769257085, 46512232113, 46254377371, 45995685800, 45736149844, 45475761528, 45214512425,
  44952393606, 44689395590, 44425508289, 44160720935, 43895022030, 43628399156, 43360838906, 43092326730, 42822846732, 42552381425,
  42280911368, 42008414717, 41734866561, 41460237202, 41185132196, 40909559464, 40633505627, 40356951701, 40079905627, 39802364524,
  39524419088, 39245895018, 38966872601, 38687348824, 38407320635, 38126784938, 37845738596, 37564178426, 37282101203, 36999497751,
  36716370658, 36432716555, 36148532026, 35863813603, 35578557767, 35292754755, 35006407140, 34719511241, 34432063332, 34144059605,
  33855489737, 33566356288, 33276655294, 32986382700, 32695534397, 32404106210, 32112093895, 31819493136, 31526292620, 31232494819,
  30938095194, 30643089128, 30347471920, 30051238789, 29754472641, 29457241854, 29159365090, 28860851961, 28561682188, 28261850270,
  27961365995, 27660208275, 27358371317, 27055944237, 26752825843, 26449009954, 26144490294, 25839260425, 25533313791, 25226643717,
  24919260499, 24611139974, 24302275021, 23992658324, 23682300438, 23371175682, 23059276267, 22746612901, 22433158646, 22118962695,
  21803978189, 21488176872, 21171549739, 20854087512, 20535780695, 20216640398, 19896635710, 19575756348, 19253991774, 18931331106,
  18607785656, 18283321410, 17957926511, 17631588771, 17304329932, 16976120844, 16646896124, 16316696320, 15985494960, 15653254929,
  15320002086, 14985676271, 14650312908, 14313837602, 13976271554, 13637585971, 13297760032, 12956777826, 12614615080, 12271246317,
  11926652640, 11580810414, 11233695139, 10885283091, 10535541959, 10184467707, 9832005004, 9478122021, 9122785200, 8765958807,
  8407604647, 8047682940, 7686150131, 7322960795, 6958065592, 6591423078, 6222961388, 5852618724, 5480328057, 5106015865,
  4729601459, 4350996414, 3970102168, 3586813161, 3200998298, 2812516614, 2421206007, 2026876891, 1629306745, 1228223909,
  823296605, 414104366, 0]

private def c170_m0 : List Nat :=
[0, 311990837, 623374433, 934150706, 1244319574, 1553880955, 1862834767, 2171180928, 2478919357, 2786049973,
  3092572695, 3398487442, 3703794133, 4008492688, 4312583027, 4616065069, 4918938735, 5221203945, 5522860620, 5823908680,
  6124348047, 6424178641, 6723400384, 7022013197, 7320017002, 7617411721, 7914197276, 8210373589, 8505940583, 8800898181,
  9095246305, 9388984879, 9682113826, 9974633069, 10266542532, 10557842139, 10848531814, 11138611482, 11428081067, 11716940493,
  12005189686, 12292828570, 12579857071, 12866275115, 13152082627, 13437279533, 13721865760, 14005841233, 14289205879, 14571959625,
  14854102398, 15135634125, 15416554734, 15696864152, 15976562306, 16255649125, 16534124537, 16811988471, 17089240855, 17365881618,
  17641910689, 17917327997, 18192133472, 18466327044, 18739908642, 19012878197, 19285235639, 19556980899, 19828113907, 20098634595,
  20368542894, 20637838735, 20906522051, 21174592773, 21442050833, 21708896164, 21975128698, 22240748368, 22505755108, 22770148850,
  23033929529, 23297097078, 23559651431, 23821592523, 24082920288, 24343634661, 24603735577, 24863222971, 25122096778, 25380356935,
  25638003377, 25895036041, 26151454863, 26407259780, 26662450729, 26917027647, 27170990472, 27424339142, 27677073594, 27929193767,
  28180699599, 28431591030, 28681867998, 28931530442, 29180578303, 29429011520, 29676830033, 29924033782, 30170622708, 30416596752,
  30661955855, 30906699959, 31150829005, 31394342936, 31637241693, 31879525220, 32121193458, 32362246351, 32602683843, 32842505877,
  33081712397, 33320303347, 33558278671, 33795638314, 34032382222, 34268510339, 34504022611, 34738918984, 34973199404, 35206863818,
  35439912172, 35672344413, 35904160488, 36135360345, 36365943931, 36595911195, 36825262085, 37053996549, 37282114537, 37509615997,
  37736500879, 37962769133, 38188420709, 38413455557, 38637873627, 38861674870, 39084859237, 39307426680, 39529377150, 39750710599,
  39971426979, 40191526243, 40411008343, 40629873232, 40848120863, 41065751190, 41282764166, 41499159745, 41714937881, 41930098529,
  42144641643, 42358567178, 42571875089, 42784565331, 42996637860, 43208092632, 43418929602, 43629148727, 43838749963, 44047733266,
  44256098593, 44463845902, 44670975149, 44877486292, 45083379288, 45288654094, 45493310669, 45697348971, 45900768957, 46103570587,
  46305753818, 46507318610, 46708264921, 46908592711, 47108301939, 47307392564, 47505864546, 47703717844, 47900952419, 48097568231,
  48293565240, 48488943406, 48683702691, 48877843055, 49071364459, 49264266865, 49456550234, 49648214528, 49839259708, 50029685737,
  50219492577, 50408680191, 50597248541, 50785197590, 50972527301, 51159237638, 51345328565, 51530800045, 51715652042, 51899884521,
  52083497446, 52266490782, 52448864494, 52630618547, 52811752907, 52992267540, 53172162412, 53351437489, 53530092738, 53708128126,
  53885543620, 54062339187, 54238514796, 54414070414, 54589006010, 54763321553, 54937017011, 55110092354, 55282547552, 55454382574,
  55625597391, 55796191973, 55966166292, 56135520318, 56304254023, 56472367380, 56639860360, 56806732936, 56972985081, 57138616769,
  57303627973, 57468018667, 57631788826, 57794938425, 57957467438, 58119375842, 58280663612, 58441330724, 58601377156, 58760802884,
  58919607886, 59077792140, 59235355623, 59392298315, 59548620195, 59704321242, 59859401436, 60013860757, 60167699185, 60320916702,
  60473513289, 60625488928, 60776843602, 60927577293, 61077689984, 61227181658, 61376052299, 61524301892, 61671930421, 61818937871,
  61965324228, 62111089478, 62256233606, 62400756600, 62544658446, 62687939132, 62830598646, 62972636976, 63114054110, 63254850038,
  63395024749, 63534578232, 63673510477, 63811821475, 63949511217, 64086579694, 64223026897, 64358852818, 64494057450, 64628640784,
  64762602814, 64895943533, 65028662934, 65160761011, 65292237757, 65423093167, 65553327236, 65682939958, 65811931329, 65940301344,
  66068049998, 66195177287, 66321683207, 66447567755, 66572830926, 66697472717, 66821493125, 66944892147, 67067669780, 67189826020,
  67311360865, 67432274312, 67552566359, 67672237003, 67791286241, 67909714070, 68027520489, 68144705494, 68261269083, 68377211253,
  68492532001, 68607231324, 68721309219, 68834765683, 68947600712, 69059814303, 69171406452, 69282377154, 69392726405, 69502454200,
  69611560534, 69720045401, 69827908794, 69935150707, 70041771133, 70147770064, 70253147491, 70357903405, 70462037797, 70565550656,
  70668441972, 70770711734, 70872359931, 70973386551, 71073791583, 71173575015, 71272736835, 71371277032, 71469195593, 71566492507,
  71663167762, 71759221346, 71854653248, 71949463457, 72043651962, 72137218752, 72230163816, 72322487145, 72414188729, 72505268558,
  72595726624, 72685562919, 72774777434, 72863370163, 72951341099, 73038690235, 73125417566, 73211523088, 73297006796, 73381868686,
  73466108756, 73549727004, 73632723429, 73715098030, 73796850807, 73877981761, 73958490894, 74038378209, 74117643709, 74196287399,
  74274309284, 74351709370, 74428487664, 74504644174, 74580178909, 74655091879, 74729383094, 74803052566, 74876100308, 74948526333,
  75020330656, 75091513292, 75162074257, 75232013569, 75301331246, 75370027307, 75438101772, 75505554662, 75572386000, 75638595808,
  75704184111, 75769150933, 75833496300, 75897220238, 75960322776, 76022803942, 76084663765, 76145902276, 76206519505, 76266515485,
  76325890249, 76384643831, 76442776265, 76500287586, 76557177831, 76613447036, 76669095240, 76724122481, 76778528798, 76832314231,
  76885478821, 76938022609, 76989945637, 77041247949, 77091929588, 77141990597, 77191431022, 77240250907, 77288450299, 77336029244,
  77382987788, 77429325979, 77475043864, 77520141491, 77564618909, 77608476166, 77651713311, 77694330393, 77736327462, 77777704567,
  77818461757, 77858599083, 77898116594, 77937014339, 77975292369, 78012950733, 78049989480, 78086408660, 78122208321, 78157388513,
  78191949284, 78225890681, 78259212753, 78291915546, 78323999108, 78355463484, 78386308719, 78416534858, 78446141944, 78475130021,
  78503499130, 78531249313, 78558380609, 78584893058, 78610786697, 78636061562, 78660717688, 78684755109, 78708173857, 78730973963,
  78753155455, 78774718360, 78795662704, 78815988509, 78835695797, 78854784587, 78873254896, 78891106738, 78908340126, 78924955068,
  78940951572, 78956329641, 78971089276, 78985230476, 78998753235, 79011657544, 79023943391, 79035610760, 79046659631, 79057089980,
  79066901780, 79076094998, 79084669597, 79092625536, 79099962767, 79106681239, 79112780893, 79118261667, 79123123490, 79127366287,
  79130989974, 79133994461, 79136379650, 79138145435, 79139291700, 79139818321, 79139725183, 79139012180, 79137679217, 79135726212,
  79133153091, 79129959789, 79126146249, 79121712422, 79116658267, 79110983752, 79104688851, 79097773546, 79090237827, 79082081691,
  79073305143, 79063908193, 79053890859, 79043253165, 79031995142, 79020116826, 79007618261, 78994499496, 78980760586, 78966401591,
  78951422577, 78935823618, 78919604791, 78902766179, 78885307870, 78867229957, 78848532538, 78829215714, 78809279591, 78788724279,
  78767549893, 78745756552, 78723344377, 78700313495, 78676664035, 78652396130, 78627509916, 78602005533, 78575883124, 78549142834,
  78521784812, 78493809207, 78465216176, 78436005875, 78406178461, 78375734095, 78344672938, 78312995154, 78280700909, 78247790370,
  78214263706, 78180121087, 78145362683, 78109988667, 78073999211, 78037394490, 78000174677, 77962339948, 77923890477, 77884826439,
  77845148010, 77804855366, 77763948681, 77722428130, 77680293886, 77637546124, 77594185016, 77550210734, 77505623449, 77460423331,
  77414610547, 77368185265, 77321147649, 77273497863, 77225236069, 77176362426, 77126877094, 77076780236, 77026072013, 76974752582,
  76922822097, 76870280709, 76817128565, 76763365809, 76708992580, 76654009016, 76598415251, 76542211415, 76485397632, 76427974021,
  76369940697, 76311297769, 76252045342, 76192183514, 76131712377, 76070632019, 76008942521, 75946643957, 75883736395, 75820219897,
  75756094518, 75691360308, 75626017309, 75560065557, 75493505078, 75426335891, 75358558007, 75290171428, 75221176148, 75151572152,
  75081359415, 75010537902, 74939107569, 74867068362, 74794420217, 74721163058, 74647296800, 74572821347, 74497736590, 74422042408,
  74345738669, 74268825226, 74191301921, 74113168582, 74034425023, 73955071044, 73875106430, 73794530951, 73713344362, 73631546401,
  73549136789, 73466115231, 73382481413, 73298235004, 73213375652, 73127902987, 73041816619, 72955116136, 72867801104, 72779871068,
  72691325548, 72602164039, 72512386010, 72421990905, 72330978139, 72239347098, 72147097137, 72054227580, 71960737717, 71866626803,
  71771894055, 71676538651, 71580559728, 71483956378, 71386727647, 71288872529, 71190389965, 71091278838, 70991537967, 70891166102,
  70790161917, 70688524003, 70586250854, 70483340856, 70379792263, 70275606551, 70170785176, 70065329937, 69959242784, 69852525100,
  69745178248, 69637203549, 69528602329, 69419375896, 69309525538, 69199052526, 69087958086, 68976243450, 68863909833, 68750958430,
  68637390417, 68523206926, 68408409042, 68292997885, 68176974611, 68060340248, 67943095777, 67825242271, 67706780756, 67587712267,
  67468037961, 67347758776, 67226875605, 67105389348, 66983300945, 66860611258, 66737321130, 66613431385, 66488942826, 66363856237,
  66238172413, 66111892130, 65985016112, 65857545064, 65729479702, 65600820723, 65471568864, 65341724782, 65211289016, 65080262150,
  64948644747, 64816437900, 64683641671, 64550256593, 64416283179, 64281721920, 64146573287, 64010837729, 63874515673, 63737607526,
  63600113638, 63462034372, 63323370069, 63184121048, 63044287606, 62903870016, 62762868494, 62621283269, 62479114547, 62336362511,
  62193027320, 62049109072, 61904607878, 61759523827, 61613856983, 61467607384, 61320775045, 61173359956, 61025362080, 60876781314,
  60727617571, 60577870738, 60427540675, 60276627214, 60125130162, 59973049813, 59820386862, 59667140933, 59513311710, 59358898758,
  59203901613, 59048319870, 58892153005, 58735400460, 58578062206, 58420137618, 58261626040, 58102526781, 57942839117, 57782562290,
  57621695507, 57460238039, 57298189020, 57135547548, 56972312682, 56808483549, 56644059130, 56479038366, 56313420267, 56147203691,
  55980387791, 55812971450, 55644953391, 55476332292, 55307106784, 55137275450, 54966836946, 54795789755, 54624132307, 54451862981,
  54278980100, 54105482063, 53931367080, 53756633301, 53581278814, 53405301847, 53228700467, 53051472367, 52873615492, 52695127644,
  52516006419, 52336249580, 52155854547, 51974818965, 51793140055, 51610815179, 51427841544, 51244216252, 51059936327, 50874998669,
  50689400045, 50503137129, 50316206478, 50128604522, 49940327574, 49751371777, 49561733274, 49371407904, 49180391343, 48988679095,
  48796266479, 48603148617, 48409320426, 48214776594, 48019511575, 47823519563, 47626794542, 47429330108, 47231119530, 47032155721,
  46832431203, 46631938065, 46430667921, 46228611853, 46025760372, 45822103271, 45617629570, 45412327396, 45206183824, 44999184688,
  44791314295, 44582555070, 44372887028, 44162286115, 43951297401, 43739919146, 43528211189, 43316200776, 43103793486, 42890987515,
  42677776776, 42464163693, 42250146407, 42035723037, 41820891684, 41605646040, 41389988556, 41173917271, 40957430204, 40740525353,
  40523196172, 40305436032, 40087251975, 39868651128, 39649612880, 39430130372, 39210220151, 38989875326, 38769098436, 38547911170,
  38326277753, 38104191041, 37881653526, 37658672635, 37435236163, 37211341680, 36986986718, 36762168799, 36536885403, 36311139085,
  36084927295, 35858242280, 35631081384, 35403447195, 35175337024, 34946758792, 34717699116, 34488139010, 34258086412, 34027538439,
  33796585784, 33565054143, 33333023799, 33100491737, 32867454902, 32633910195, 32399854475, 32165284557, 31930197212, 31694583261,
  31458445289, 31221779924, 30984583745, 30746853281, 30508585010, 30269769165, 30030408316, 29790498777, 29550036819, 29309018629,
  29067433882, 28825285133, 28582568413, 28339279662, 28095414768, 27850969552, 27605939765, 27360321087, 27114102199, 26867285569,
  26619866654, 26371840830, 26123203392, 25873949553, 25624162214, 25373909748, 25123010810, 24871475008, 24619282056, 24366426448,
  24112917966, 23858735514, 23603873293, 23348420413, 23092275675, 22835432891, 22577885778, 22319627891, 22060652667, 21800953421,
  21540540442, 21279389560, 21017493644, 20754845370, 20491455284, 20227297697, 19962364809, 19696667319, 19430178278, 19162946870,
  18894926225, 18626088076, 18356423406, 18085922926, 17814577128, 17542397109, 17269351945, 16995431341, 16720624742, 16444921254,
  16168332172, 15890823468, 15612383269, 15332999369, 15052693493, 14771436472, 14489162905, 14205913320, 13921661224, 13636369480,
  13350063925, 13062684375, 12774266229, 12484735065, 12194112057, 11902368384, 11609483192, 11315440540, 11020216120, 10723784419,
  10426126501, 10127218691, 9827036447, 9525555997, 9222744981, 8918599310, 8613063597, 8306105951, 7997692747, 7687788181,
  7376353979, 7063350277, 6748733427, 6432457901, 6114474248, 5794740895, 5473185838, 5149747121, 4824357536, 4496943357,
  4167423658, 3835709738, 3501702710, 3165296623, 2826359906, 2484750996, 2140307023, 1792837379, 1442118111, 1087875409,
  729773913, 367385995, 0]

private def c170_out : List Nat :=
[0, 304794737, 608990210, 912586399, 1215583283, 1517980843, 1819779058, 2120977909, 2421577375, 2721577437,
  3020978074, 3319779267, 3617980996, 3915583242, 4212585984, 4508989203, 4804792880, 5099996994, 5394601527, 5688606459,
  5982011770, 6274817441, 6567023453, 6858629786, 7149636421, 7440043339, 7729850521, 8019057948, 8307665600, 8595673459,
  8883081506, 9169889721, 9456098086, 9741706582, 10026715190, 10311123891, 10594932667, 10878141499, 11160750368, 11442759255,
  11724168142, 12004977011, 12285185843, 12564794619, 12843803322, 13122211932, 13400020432, 13677228803, 13953837027, 14229845086,
  14505252962, 14780060636, 15054268091, 15327875308, 15600882270, 15873288958, 16145095355, 16416301443, 16686907204, 16956912620,
  17226317674, 17495122348, 17763326624, 18030930485, 18297933914, 18564336893, 18830139404, 19095341431, 19359942956, 19623943961,
  19887344430, 20150144345, 20412343690, 20673942447, 20934940599, 21195338130, 21455135023, 21714331260, 21972926826, 22230921703,
  22488315875, 22745109325, 23001302037, 23256893994, 23511885181, 23766275580, 24020065176, 24273253952, 24525841893, 24777828982,
  25029215203, 25280000541, 25530184979, 25779768502, 26028751095, 26277132741, 26524913425, 26772093132, 27018671846, 27264649553,
  27510026236, 27754801881, 27998976473, 28242549996, 28485522436, 28727893778, 28969664007, 29210833109, 29451401069, 29691367872,
  29930733504, 30169497951, 30407661199, 30645223233, 30882184040, 31118543605, 31354301915, 31589458955, 31824014712, 32057969173,
  32291322324, 32524074151, 32756224641, 32987773781, 33218721558, 33449067958, 33678812969, 33907956578, 34136498772, 34364439538,
  34591778864, 34818516737, 35044653144, 35270188073, 35495121512, 35719453449, 35943183872, 36166312769, 36388840127, 36610765935,
  36832090181, 37052812854, 37272933942, 37492453433, 37711371316, 37929687580, 38147402213, 38364515204, 38581026542, 38796936216,
  39012244215, 39226950529, 39441055146, 39654558055, 39867459246, 40079758708, 40291456431, 40502552404, 40713046616, 40922939057,
  41132229717, 41340918585, 41549005651, 41756490904, 41963374335, 42169655933, 42375335687, 42580413588, 42784889625, 42988763789,
  43192036069, 43394706454, 43596774935, 43798241501, 43999106142, 44199368848, 44399029609, 44598088414, 44796545254, 44994400117,
  45191652994, 45388303874, 45584352747, 45779799602, 45974644429, 46168887218, 46362527958, 46555566639, 46748003250, 46939837781,
  47131070221, 47321700560, 47511728787, 47701154892, 47889978864, 48078200693, 48265820368, 48452837879, 48639253215, 48825066366,
  49010277321, 49194886070, 49378892602, 49562296907, 49745098974, 49927298793, 50108896354, 50289891646, 50470284659, 50650075383,
  50829263807, 51007849921, 51185833716, 51363215181, 51539994306, 51716171081, 51891745497, 52066717544, 52241087211, 52414854490,
  52588019371, 52760581844, 52932541900, 53103899530, 53274654724, 53444807474, 53614357770, 53783305604, 53951650967, 54119393850,
  54286534245, 54453072144, 54619007538, 54784340419, 54949070780, 55113198612, 55276723908, 55439646661, 55601966863, 55763684506,
  55924799584, 56085312090, 56245222017, 56404529359, 56563234109, 56721336262, 56878835811, 57035732750, 57192027074, 57347718777,
  57502807854, 57657294299, 57811178108, 57964459276, 58117137799, 58269213672, 58420686891, 58571557453, 58721825353, 58871490588,
  59020553155, 59169013050, 59316870271, 59464124815, 59610776679, 59756825862, 59902272361, 60047116174, 60191357299, 60334995735,
  60478031481, 60620464535, 60762294897, 60903522566, 61044147542, 61184169824, 61323589412, 61462406306, 61600620506, 61738232013,
  61875240828, 62011646951, 62147450383, 62282651125, 62417249179, 62551244546, 62684637227, 62817427225, 62949614541, 63081199177,
  63212181135, 63342560418, 63472337028, 63601510967, 63730082238, 63858050844, 63985416787, 64112180070, 64238340696, 64363898667,
  64488853987, 64613206659, 64736956686, 64860104070, 64982648815, 65104590924, 65225930399, 65346667244, 65466801461, 65586333053,
  65705262023, 65823588373, 65941312106, 66058433224, 66174951729, 66290867623, 66406180908, 66520891585, 66634999656, 66748505122,
  66861407983, 66973708241, 67085405895, 67196500945, 67306993390, 67416883230, 67526170463, 67634855087, 67742937099, 67850416497,
  67957293277, 68063567435, 68169238967, 68274307866, 68378774127, 68482637743, 68585898705, 68688557006, 68790612635, 68892065583,
  68992915840, 69093163394, 69192808234, 69291850347, 69390289722, 69488126346, 69585360206, 69681991288, 69778019579, 69873445066,
  69968267736, 70062487574, 70156104567, 70249118701, 70341529963, 70433338339, 70524543815, 70615146379, 70705146017, 70794542717,
  70883336466, 70971527252, 71059115063, 71146099887, 71232481713, 71318260530, 71403436328, 71488009097, 71571978828, 71655345511,
  71738109138, 71820269702, 71901827195, 71982781610, 72063132941, 72142881182, 72222026329, 72300568377, 72378507323, 72455843163,
  72532575896, 72608705519, 72684232032, 72759155435, 72833475728, 72907192913, 72980306992, 73052817967, 73124725842, 73196030621,
  73266732310, 73336830914, 73406326439, 73475218893, 73543508285, 73611194623, 73678277917, 73744758177, 73810635414, 73875909640,
  73940580868, 74004649112, 74068114386, 74130976704, 74193236083, 74254892539, 74315946089, 74376396750, 74436244542, 74495489483,
  74554131594, 74612170895, 74669607407, 74726441152, 74782672153, 74838300433, 74893326015, 74947748924, 75001569185, 75054786823,
  75107401865, 75159414337, 75210824266, 75261631679, 75311836605, 75361439073, 75410439111, 75458836749, 75506632016, 75553824943,
  75600415560, 75646403898, 75691789987, 75736573859, 75780755546, 75824335078, 75867312488, 75909687807, 75951461067, 75992632300,
  76033201537, 76073168810, 76112534151, 76151297591, 76189459161, 76227018893, 76263976817, 76300332963, 76336087361, 76371240041,
  76405791032, 76439740363, 76473088061, 76505834154, 76537978668, 76569521630, 76600463064, 76630802995, 76660541446, 76689678440,
  76718213998, 76746148139, 76773480883, 76800212248, 76826342250, 76851870904, 76876798224, 76901124221, 76924848906, 76947972288,
  76970494373, 76992415166, 77013734671, 77034452888, 77054569816, 77074085451, 77092999788, 77111312818, 77129024530, 77146134910,
  77162643942, 77178551607, 77193857882, 77208562742, 77222666158, 77236168097, 77249068523, 77261367396, 77273064673, 77284160305,
  77294654241, 77304546423, 77313836790, 77322525276, 77330611809, 77338096313, 77344978705, 77351258896, 77356936791, 77362012289,
  77366485282, 77370355654, 77373623282, 77376288034, 77378349769, 77379808336, 77380663595, 77380915413, 77380563669, 77379608254,
  77378049068, 77375886017, 77373119017, 77369747992, 77365772872, 77361193597, 77356010113, 77350222373, 77343830338, 77336833976,
  77329233262, 77321028177, 77312218710, 77302804854, 77292786609, 77282163983, 77270936988, 77259105642, 77246669969, 77233629998,
  77219985765, 77205737311, 77190884682, 77175427929, 77159367108, 77142702279, 77125433508, 77107560864, 77089084421, 77070004256,
  77050320450, 77030033089, 77009142261, 76987648060, 76965550581, 76942849923, 76919546189, 76895639485, 76871129920, 76846017605,
  76820302653, 76793985181, 76767065310, 76739543161, 76711418857, 76682692524, 76653364288, 76623434278, 76592902625, 76561769461,
  76530034918, 76497699132, 76464762237, 76431224370, 76397085668, 76362346269, 76327006311, 76291065933, 76254525274, 76217384473,
  76179643670, 76141303003, 76102362610, 76062822630, 76022683201, 75981944459, 75940606541, 75898669581, 75856133714, 75812999073,
  75769265789, 75724933992, 75680003810, 75634475369, 75588348793, 75541624205, 75494301728, 75446381488, 75397863608, 75348748209,
  75299035407, 75248725316, 75197818045, 75146313700, 75094212383, 75041514195, 74988219233, 74934327588, 74879839347, 74824754592,
  74769073400, 74712795843, 74655921987, 74598451893, 74540385616, 74481723206, 74422464705, 74362610151, 74302159574, 74241112999,
  74179470442, 74117231915, 74054397423, 73990966964, 73926940527, 73862318093, 73797099635, 73731285118, 73664874497, 73597867720,
  73530264724, 73462065436, 73393269775, 73323877650, 73253888958, 73183303586, 73112121412, 73040342301, 72967966107, 72894992672,
  72821421826, 72747253385, 72672487153, 72597122920, 72521160464, 72444599546, 72367439915, 72289681302, 72211323425, 72132365985,
  72052808667, 71972651137, 71891893045, 71810534021, 71728573678, 71646011608, 71562847383, 71479080554, 71394710652, 71309737183,
  71224159630, 71137977452, 71051190081, 70963796924, 70875797359, 70787190735, 70697976371, 70608153554, 70517721538, 70426679540,
  70335026742, 70242762285, 70149885270, 70056394752, 69962289740, 69867569192, 69772232014, 69676277051, 69579703087, 69482508836,
  69384692936, 69286253941, 69187190310, 69087500393, 68987182408, 68886237769, 68784667871, 68682474452, 68579659400, 68476224038,
  68372169669, 68267497554, 68162208960, 68056305135, 67949787310, 67842656697, 67734914463, 67626561783, 67517599814, 67408029695,
  67297852545, 67187069439, 67075681406, 66963689511, 66851094855, 66737898410, 66624101103, 66509703952, 66394707930, 66279114017,
  66162923317, 66046136715, 65928755051, 65810779173, 65692209969, 65573048248, 65453294802, 65332950403, 65212015804, 65090491739,
  64968378951, 64845678166, 64722390059, 64598515286, 64474054513, 64349008388, 64223377601, 64097162758, 63970364352, 63842982918,
  63715018972, 63586473561, 63457346698, 63327638871, 63197350545, 63066482166, 62935034159, 62803006927, 62670400853, 62537216298,
  62403453567, 62269112978, 62134194829, 61998699394, 61862626927, 61725977658, 61588751759, 61450949416, 61312570793, 61173616029,
  61034085242, 60893978488, 60753295837, 60612037335, 60470203005, 60327792846, 60184806830, 60041244907, 59897107000, 59752392967,
  59607102680, 59461235986, 59314792706, 59167772634, 59020175537, 58872001671, 58723251693, 58573925188, 58424021802, 58273541063,
  58122482469, 57970845578, 57818629828, 57665834625, 57512459904, 57358505003, 57203969229, 57048851856, 56893152124, 56736869239,
  56580002373, 56422550762, 56264513505, 56105889665, 55946678267, 55786878403, 55626489020, 55465509025, 55303937395, 55141772953,
  54979014820, 54815661846, 54651712721, 54487166090, 54322020551, 54156274654, 53989927024, 53822976112, 53655420316, 53487257983,
  53318487405, 53149106951, 52979114798, 52808509065, 52637287811, 52465449233, 52292991367, 52119911876, 51946208675, 51771879537,
  51596922028, 51421333880, 51245112486, 51068255461, 50890759997, 50712623426, 50533842928, 50354415576, 50174338367, 49993608171,
  49812221728, 49630175685, 49447466570, 49264090786, 49080044619, 48895324185, 48709925600, 48523844676, 48337077062, 48149618236,
  47961463491, 47772607923, 47583046421, 47392773650, 47201784036, 47010071748, 46817630745, 46624454598, 46430536550, 46235869490,
  46040445915, 45844257889, 45647297002, 45449554311, 45251020303, 45051684747, 44851536639, 44650564081, 44448754126, 44246092584,
  44042563738, 43838149991, 43632831334, 43426583690, 43219948245, 43012923259, 42805568571, 42597911427, 42389857405, 42181404703,
  41972547233, 41763287419, 41553623402, 41343553301, 41133075217, 40922182841, 40710878625, 40499160609, 40287026810, 40074475227,
  39861499315, 39648092443, 39434261655, 39220014077, 39005329098, 38790199859, 38574642907, 38358651351, 38142227729, 37925393732,
  37708113584, 37490380141, 37272195895, 37053568273, 36834485070, 36614943856, 36394942163, 36174477513, 35953547386, 35732154336,
  35510295815, 35287964069, 35065156442, 34841875522, 34618118620, 34393893657, 34169187250, 33943980413, 33718281084, 33492086380,
  33265486993, 33038308620, 32810631545, 32582452752, 32353769186, 32124577748, 31894875297, 31664658648, 31433924572, 31202663890,
  30970879187, 30738567090, 30505724180, 30272346985, 30038431983, 29803969407, 29568961826, 29333405555, 29097296865, 28860631944,
  28623400465, 28385604984, 28147241533, 27908306051, 27668794426, 27428702478, 27188025960, 26946760551, 26704894931, 26462431570,
  26219365924, 25975693369, 25731409200, 25486508630, 25241074560, 24995175363, 24748629694, 24501447161, 24253607478, 24005105139,
  23755949925, 23506120742, 23255611790, 23004512179, 22752720710, 22500231195, 22247037351, 21993132733, 21738510778, 21483164800,
  21227105090, 20970307476, 20712764829, 20454469824, 20195433007, 19935628689, 19675049070, 19413704848, 19151569076, 18888690937,
  18625023560, 18360538680, 18095227279, 17829080068, 17562087539, 17294260789, 17025568893, 16756001558, 16485548228, 16214198008,
  15941962195, 15668806759, 15394719828, 15119689197, 14843736590, 14566832838, 14288912540, 14010016224, 13730117397, 13449178922,
  13167226636, 12884200354, 12600135476, 12314957581, 12028687841, 11741297437, 11452765514, 11163076131, 10872204980, 10580126548,
  10286821899, 9992267358, 9696438382, 9399311201, 9100853454, 8801061052, 8499878607, 8197274230, 7893214295, 7587662998,
  7280582065, 6971931632, 6661668051, 6349745794, 6036115409, 5720735325, 5403533537, 5084448088, 4763411772, 4440350861,
  4115184431, 3787823780, 3458170021, 3126117203, 2791533755, 2454278114, 2114187410, 1771071035, 1424705035, 1074815602,
  721067375, 363032726, 0]

private def c171_out : List Nat :=
[0, 303534617, 606472581, 908813873, 1210558474, 1511706365, 1812257528, 2112211944, 2411569595, 2710330462,
  3008494526, 3306061769, 3603032172, 3899405717, 4195182386, 4490362160, 4784945021, 5078930951, 5372319932, 5665111945,
  5957306972, 6248904995, 6539905997, 6830309959, 7120116863, 7409326691, 7697939426, 7985955049, 8273373543, 8560194890,
  8846419072, 9132046072, 9417075871, 9701508453, 9985343799, 10268581892, 10551222715, 10833266250, 11114712479, 11395561386,
  11675812953, 11955467162, 12234523996, 12512983438, 12790845471, 13068110078, 13344777241, 13620846943, 13896319168, 14171193898,
  14445471116, 14719150805, 14992232949, 15264717530, 15536604532, 15807893938, 16078585731, 16348679895, 16618176412, 16887075267,
  17155376442, 17423079921, 17690185688, 17956693726, 18222604019, 18487916550, 18752631303, 19016748262, 19280267411, 19543188733,
  19805512212, 20067237833, 20328365579, 20588895434, 20848827383, 21108161409, 21366897497, 21625035631, 21882575795, 22139517974,
  22395862152, 22651608313, 22906756442, 23161306524, 23415258543, 23668612484, 23921368332, 24173526071, 24425085687, 24676047164,
  24926410488, 25176175643, 25425342615, 25673911389, 25921881950, 26169254283, 26416028374, 26662204208, 26907781771, 27152761049,
  27397142027, 27640924691, 27884109027, 28126695021, 28368682658, 28610071925, 28850862808, 29091055293, 29330649366, 29569645014,
  29808042223, 30045840980, 30283041272, 30519643085, 30755646405, 30991051220, 31225857516, 31460065281, 31693674501, 31926685164,
  32159097257, 32390910767, 32622125682, 32852741989, 33082759676, 33312178730, 33540999139, 33769220891, 33996843974, 34223868375,
  34450294083, 34676121086, 34901349372, 35125978929, 35350009746, 35573441811, 35796275112, 36018509638, 36240145378, 36461182320,
  36681620453, 36901459767, 37120700250, 37339341891, 37557384679, 37774828603, 37991673652, 38207919816, 38423567084, 38638615445,
  38853064888, 39066915404, 39280166981, 39492819609, 39704873278, 39916327978, 40127183698, 40337440427, 40547098156, 40756156874,
  40964616571, 41172477237, 41379738862, 41586401436, 41792464948, 41997929388, 42202794746, 42407061012, 42610728176, 42813796227,
  43016265156, 43218134952, 43419405604, 43620077103, 43820149438, 44019622599, 44218496575, 44416771356, 44614446932, 44811523292,
  45008000426, 45203878323, 45399156973, 45593836365, 45787916489, 45981397333, 46174278888, 46366561142, 46558244085, 46749327707,
  46939811996, 47129696942, 47318982534, 47507668761, 47695755613, 47883243078, 48070131146, 48256419807, 48442109049, 48627198862,
  48811689235, 48995580157, 49178871617, 49361563605, 49543656110, 49725149121, 49906042628, 50086336620, 50266031087, 50445126018,
  50623621402, 50801517229, 50978813489, 51155510172, 51331607267, 51507104764, 51682002653, 51856300923, 52029999565, 52203098569,
  52375597925, 52547497624, 52718797655, 52889498009, 53059598677, 53229099649, 53398000917, 53566302471, 53734004302, 53901106401,
  54067608759, 54233511368, 54398814219, 54563517303, 54727620613, 54891124140, 55054027877, 55216331815, 55378035947, 55539140265,
  55699644762, 55859549431, 56018854265, 56177559256, 56335664398, 56493169685, 56650075110, 56806380667, 56962086349, 57117192151,
  57271698068, 57425604093, 57578910221, 57731616448, 57883722768, 58035229176, 58186135668, 58336442239, 58486148885, 58635255602,
  58783762386, 58931669234, 59078976142, 59225683107, 59371790125, 59517297194, 59662204311, 59806511473, 59950218678, 60093325924,
  60235833209, 60377740531, 60519047889, 60659755281, 60799862705, 60939370161, 61078277647, 61216585163, 61354292708, 61491400282,
  61627907884, 61763815514, 61899123172, 62033830859, 62167938574, 62301446318, 62434354091, 62566661894, 62698369727, 62829477591,
  62959985487, 63089893416, 63219201379, 63347909377, 63476017411, 63603525483, 63730433593, 63856741743, 63982449934, 64107558168,
  64232066445, 64355974767, 64479283136, 64601991552, 64724100016, 64845608530, 64966517094, 65086825710, 65206534378, 65325643098,
  65444151872, 65562060699, 65679369580, 65796078514, 65912187501, 66027696541, 66142605633, 66256914776, 66370623968, 66483733208,
  66596242493, 66708151821, 66819461189, 66930170594, 67040280032, 67149789498, 67258698988, 67367008496, 67474718016, 67581827542,
  67688337066, 67794246579, 67899556073, 68004265539, 68108374965, 68211884341, 68314793654, 68417102892, 68518812042, 68619921091,
  68720430025, 68820338829, 68919647489, 69018355989, 69116464315, 69213972451, 69310880382, 69407188092, 69502895566, 69598002788,
  69692509742, 69786416412, 69879722783, 69972428839, 70064534565, 70156039946, 70246944967, 70337249613, 70426953869, 70516057722,
  70604561157, 70692464162, 70779766723, 70866468827, 70952570462, 71038071617, 71122972280, 71207272440, 71290972087, 71374071211,
  71456569803, 71538467854, 71619765356, 71700462302, 71780558684, 71860054497, 71938949735, 72017244393, 72094938467, 72172031953,
  72248524849, 72324417152, 72399708861, 72474399975, 72548490494, 72621980418, 72694869749, 72767158489, 72838846641, 72909934209,
  72980421197, 73050307610, 73119593454, 73188278736, 73256363463, 73323847643, 73390731285, 73457014398, 73522696993, 73587779081,
  73652260673, 73716141782, 73779422421, 73842102604, 73904182345, 73965661660, 74026540564, 74086819074, 74146497207, 74205574981,
  74264052415, 74321929527, 74379206337, 74435882865, 74491959132, 74547435159, 74602310968, 74656586581, 74710262022, 74763337314,
  74815812481, 74867687547, 74918962538, 74969637478, 75019712393, 75069187309, 75118062253, 75166337251, 75214012330, 75261087518,
  75307562841, 75353438327, 75398714004, 75443389900, 75487466042, 75530942459, 75573819178, 75616096227, 75657773634, 75698851426,
  75739329631, 75779208277, 75818487390, 75857166997, 75895247125, 75932727800, 75969609047, 76005890891, 76041573357, 76076656470,
  76111140252, 76145024727, 76178309916, 76210995841, 76243082522, 76274569978, 76305458228, 76335747289, 76365437178, 76394527909,
  76423019497, 76450911954, 76478205292, 76504899520, 76530994646, 76556490677, 76581387618, 76605685472, 76629384241, 76652483923,
  76674984516, 76696886015, 76718188413, 76738891701, 76758995867, 76778500896, 76797406771, 76815713473, 76833420978, 76850529261,
  76867038294, 76882948043, 76898258474, 76912969547, 76927081219, 76940593444, 76953506170, 76965819343, 76977532903, 76988646785,
  76999160921, 77009075237, 77018389653, 77027104084, 77035218440, 77042732623, 77049646530, 77055960051, 77061673068, 77066785455,
  77071297079, 77075207798, 77078517460, 77081225922, 77083333051, 77084838722, 77085742821, 77086045245, 77085745899, 77084844698,
  77083341562, 77081236421, 77078529212, 77075219878, 77071308372, 77066794651, 77061678682, 77055960436, 77049639893, 77042717038,
  77035191862, 77027064364, 77018334548, 77009002423, 76999068006, 76988531317, 76977392383, 76965651236, 76953307914, 76940362460,
  76926814923, 76912665356, 76897913816, 76882560366, 76866605072, 76850048005, 76832889240, 76815128855, 76796766932, 76777803558,
  76758238823, 76738072819, 76717305643, 76695937395, 76673968177, 76651398095, 76628227258, 76604455777, 76580083766, 76555111340,
  76529538621, 76503365728, 76476592784, 76449219914, 76421247244, 76392674901, 76363503015, 76333731717, 76303361139, 76272391413,
  76240822674, 76208655057, 76175888698, 76142523732, 76108560297, 76073998529, 76038838566, 76003080545, 75966724603, 75929770877,
  75892219504, 75854070620, 75815324360, 75775980859, 75736040251, 75695502669, 75654368245, 75612637109, 75570309391, 75527385217,
  75483864713, 75439748004, 75395035211, 75349726453, 75303821852, 75257321531, 75210225610, 75162534207, 75114247436, 75065365407,
  75015888228, 74965816002, 74915148828, 74863886804, 74812030024, 74759578577, 74706532547, 74652892014, 74598657051, 74543827728,
  74488404109, 74432386252, 74375774209, 74318568027, 74260767747, 74202373404, 74143385025, 74083802632, 74023626240, 73962855858,
  73901491489, 73839533128, 73776980763, 73713834372, 73650093926, 73585759387, 73520830710, 73455307839, 73389190710, 73322479249,
  73255173373, 73187272988, 73118777991, 73049688267, 72980003692, 72909724130, 72838849434, 72767379445, 72695313991, 72622652888,
  72549395939, 72475542934, 72401093649, 72326047846, 72250405272, 72174165660, 72097328726, 72019894172, 71941861682, 71863230924,
  71784001547, 71704173183, 71623745445, 71542717927, 71461090202, 71378861822, 71296032319, 71212601202, 71128567956, 71043932042,
  70958692895, 70872849924, 70786402510, 70699350006, 70611691734, 70523426985, 70434555017, 70345075053, 70254986279, 70164287841,
  70072978846, 69981058355, 69888525384, 69795378899, 69701617813, 69607240980, 69512247192, 69416635173, 69320403571, 69223550952,
  69126075787, 69027976440, 68929251144, 68829901302, 68729928299, 68629333500, 68528118614, 68426285498, 68323835447, 68220769737,
  68117089601, 68012796280, 67907890995, 67802374951, 67696249333, 67589515284, 67482173953, 67374226472, 67265673954, 67156517493,
  67046758141, 66936396902, 66825434818, 66713872965, 66601712292, 66488953703, 66375598194, 66261646714, 66147100221, 66031959795,
  65916226300, 65799900554, 65682983384, 65565475655, 65447378157, 65328691661, 65209416918, 65089554660, 64969105602, 64848070468,
  64726449963, 64604244743, 64481455444, 64358082714, 64234127182, 64109589518, 63984470312, 63858770038, 63732489213, 63605628336,
  63478188433, 63350169503, 63221572017, 63092396424, 62962643152, 62832312610, 62701405185, 62569921244, 62437861132, 62305225140,
  62172013570, 62038226705, 61903864804, 61768928106, 61633416827, 61497331125, 61360671172, 61223437117, 61085629088, 60947247188,
  60808291460, 60668761961, 60528658725, 60387981762, 60246731059, 60104906576, 59962508251, 59819535995, 59675989655, 59531869092,
  59387174143, 59241904617, 59096060297, 58949640941, 58802646791, 58655078488, 58506935610, 58358217792, 58208924554, 58059055385,
  57908609835, 57757587334, 57605987281, 57453809598, 57301053618, 57147718641, 56993803933, 56839308729, 56684232228, 56528573595,
  56372332061, 56215506719, 56058096627, 55900100804, 55741518337, 55582348169, 55422589203, 55262240411, 55101300613, 54939768924,
  54777644190, 54614925098, 54451610290, 54287698363, 54123187865, 53958077418, 53792365471, 53626050422, 53459130617, 53291604347,
  53123469980, 52954725695, 52785369610, 52615399785, 52444814417, 52273611544, 52101788832, 51929344198, 51756275417, 51582580058,
  51408255857, 51233300211, 51057710739, 50881484639, 50704619248, 50527111752, 50348959230, 50170158685, 49990706996, 49810600910,
  49629837084, 49448412055, 49266322236, 49083563924, 48900133246, 48716026330, 48531239001, 48345766923, 48159605589, 47972750307,
  47785196191, 47596938149, 47407970864, 47218288783, 47027886098, 46836756791, 46644894457, 46452292368, 46258943441, 46064840204,
  45869974755, 45674338720, 45477923195, 45280718709, 45082715077, 44883901346, 44684265673, 44483795171, 44282475719, 44080291676,
  43877225532, 43673257379, 43468363264, 43263083079, 43057415093, 42851357566, 42644970337, 42438280652, 42231194090, 42023708847,
  41815818836, 41607526481, 41398829923, 41189727281, 40980216656, 40770291740, 40559954984, 40349204427, 40138038088, 39926453965,
  39714445512, 39502006100, 39289142771, 39075862652, 38862145132, 38647983352, 38433393859, 38218369762, 38002913600, 37787047062,
  37570734373, 37353968389, 37136751602, 36919091439, 36700975695, 36482401940, 36263367706, 36043870515, 35823907847, 35603482257,
  35382591195, 35161226908, 34939386740, 34717073279, 34494283836, 34271026332, 34047287384, 33823048006, 33598316136, 33373088891,
  33147456964, 32921246051, 32694536435, 32467325101, 32239608994, 32011385015, 31782650023, 31553400833, 31323634216, 31093340993,
  30862523749, 30631179112, 30399303661, 30166893925, 29933946382, 29700451265, 29466411144, 29231822333, 28996681103, 28760983641,
  28524719622, 28287891601, 28050495609, 27812527586, 27573983420, 27334858932, 27095149873, 26854851923, 26613953763, 26372457861,
  26130359674, 25887654578, 25644337868, 25400404757, 25155938146, 24911006408, 24665428199, 24419213125, 24172340901, 23924806021,
  23676618267, 23427756543, 23178215050, 22928082898, 22677258888, 22425736832, 22173510447, 21920573288, 21666918792, 21412540274,
  21157448023, 20901617869, 20645042681, 20387715135, 20129645777, 19870808918, 19611196758, 19350819996, 19089651683, 18827741003,
  18565041086, 18301523665, 18037179723, 17771999971, 17505974901, 17239115610, 16971391174, 16702791298, 16433305427, 16162922667,
  15891654313, 15619466337, 15346346866, 15072283694, 14797298546, 14521362253, 14244409414, 13966480557, 13687549189, 13407578173,
  13126593346, 12844534524, 12561437106, 12277226670, 11991924390, 11705501445, 11417936982, 11129215058, 10839311366, 10548200393,
  10255863203, 9962276121, 9667414605, 9371254883, 9073764595, 8774939652, 8474724667, 8173087749, 7869995274, 7565411436,
  7259297962, 6951614988, 6642318866, 6331364068, 6018701143, 5704288518, 5388054189, 5069936200, 4749867343, 4427773892,
  4103574921, 3777181729, 3448495429, 3117410071, 2783794082, 2447505900, 2108382655, 1766233739, 1420835199, 1071913225,
  719132457, 362065267, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1012 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 882 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118913877 119835690 1000000 tailC_130_1024 882 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 833912799948 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    833912799948 * 921813 ^ 300 ≤ 21 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 21 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1012, (runPrimalTours 1012 130 1024 300 (gsInitList180 1012)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1012) (b := 130) (epsP := 1024) (s_sub_b := 882) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118913877) (bp := 119835690) (p := 921813) (q := 1000000)
    (D := 1000000000) (A := 833912799948) (B := 21) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 1012 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 842) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1012 170 44000 10 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 842) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1012 170 44000 24 u130 = c170_out := by
  have ha0 : runPrimalTours 1012 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1012 170 44000 24 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 1012 170 44000 t u130) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 1012 170 44000 14 10 u130).trans
        ((congrArg (runPrimalTours 1012 170 44000 10) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1012 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 841) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1012 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1012 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 301771264 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1012 W14_D_FIN W14_EPS_172 (runCone 1012 w14OuterCone c171_out) = 301771264 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 301771264 D24 (80506939 * 80506939) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1012 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1012 1012 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1012 1012 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1012, (gsSchedUQ24_180 1012 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1012 w14OuterStages = (runPrimalTours 1012 171 W14_EPS_172 3 (runPrimalTours 1012 170 W14_EPS_172 24 (runPrimalTours 1012 130 W14_EPS_PRE 300 (gsInitList180 1012)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1012 w14OuterStages = (runPrimalTours 1012 171 44000 3 (runPrimalTours 1012 170 44000 24 (runPrimalTours 1012 130 1024 300 (gsInitList180 1012)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1012, (runPrimalTours 1012 170 44000 24 (runPrimalTours 1012 130 1024 300 (gsInitList180 1012))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1012 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1012) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1012) (le_refl 1012)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1012) (le_refl 1012)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 301771264 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1012 W14_D_FIN W14_EPS_172
            (runCone 1012 w14OuterCone (gsSchedUQ24_180 1012 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1012 W14_D_FIN W14_EPS_172 (runCone 1012 w14OuterCone c171_out) := hmono_n
      _ = 301771264 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((301771264 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((80506939 * 80506939 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
