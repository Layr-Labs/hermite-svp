import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1003` Hermite Multiplier (`gamma = 74071027 / 10000 = 7407.102700`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x23 -> 171x4` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `298976195` (`gamma_exact = 7407.030899 <= 7407.102700`).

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
def W14_GAMMA_NUM : Nat := 74071027
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 23 W14_EPS_172
  , .primal 171 4 W14_EPS_172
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
[0, 2530939776, 5056827776, 7577664000, 10093448448, 12604181120, 15109862016, 17610491136, 20106068480, 22596594048,
  25082067840, 27562489856, 30037860096, 32508178560, 34973445248, 37433660160, 39888823296, 42338934656, 44783994240, 47224002048,
  49658958080, 52088862336, 54513714816, 56933515520, 59348264448, 61757961600, 64162606976, 66562200576, 68956742400, 71346232448,
  73730670720, 76110057216, 78484391936, 80853674880, 83217906048, 85577085440, 87931213056, 90280288896, 92624312960, 94963285248,
  97297205760, 99626074496, 101949891456, 104268656640, 106582370048, 108891031680, 111194641536, 113493199616, 115786705920, 118075160448,
  120358563200, 122636914176, 124910213376, 127178460800, 129441656448, 131699800320, 133952892416, 136200932736, 138443921280, 140681858048,
  142914743040, 145142576256, 147365357696, 149583087360, 151795765248, 154003391360, 156205965696, 158403488256, 160595959040, 162783378048,
  164965745280, 167143060736, 169315324416, 171482536320, 173644696448, 175801804800, 177953861376, 180100866176, 182242819200, 184379720448,
  186511569920, 188638367616, 190760113536, 192876807680, 194988450048, 197095040640, 199196579456, 201293066496, 203384501760, 205470885248,
  207552216960, 209628496896, 211699725056, 213765901440, 215827026048, 217883098880, 219934119936, 221980089216, 224021006720, 226056872448,
  228087686400, 230113448576, 232134158976, 234149817600, 236160424448, 238165979520, 240166482816, 242161934336, 244152334080, 246137682048,
  248117978240, 250093222656, 252063415296, 254028556160, 255988645248, 257943682560, 259893668096, 261838601856, 263778483840, 265713314048,
  267643092480, 269567819136, 271487494016, 273402117120, 275311688448, 277216208000, 279115675776, 281010091776, 282899456000, 284783768448,
  286663029120, 288537238016, 290406395136, 292270500480, 294129554048, 295983555840, 297832505856, 299676404096, 301515250560, 303349045248,
  305177788160, 307001479296, 308820118656, 310633706240, 312442242048, 314245726080, 316044158336, 317837538816, 319625867520, 321409144448,
  323187369600, 324960542976, 326728664576, 328491734400, 330249752448, 332002718720, 333750633216, 335493495936, 337231306880, 338964066048,
  340691773440, 342414429056, 344132032896, 345844584960, 347552085248, 349254533760, 350951930496, 352644275456, 354331568640, 356013810048,
  357690999680, 359363137536, 361030223616, 362692257920, 364349240448, 366001171200, 367648050176, 369289877376, 370926652800, 372558376448,
  374185048320, 375806668416, 377423236736, 379034753280, 380641218048, 382242631040, 383838992256, 385430301696, 387016559360, 388597765248,
  390173919360, 391745021696, 393311072256, 394872071040, 396428018048, 397978913280, 399524756736, 401065548416, 402601288320, 404131976448,
  405657612800, 407178197376, 408693730176, 410204211200, 411709640448, 413210017920, 414705343616, 416195617536, 417680839680, 419161010048,
  420636128640, 422106195456, 423571210496, 425031173760, 426486085248, 427935944960, 429380752896, 430820509056, 432255213440, 433684866048,
  435109466880, 436529015936, 437943513216, 439352958720, 440757352448, 442156694400, 443550984576, 444940222976, 446324409600, 447703544448,
  449077627520, 450446658816, 451810638336, 453169566080, 454523442048, 455872266240, 457216038656, 458554759296, 459888428160, 461217045248,
  462540610560, 463859124096, 465172585856, 466480995840, 467784354048, 469082660480, 470375915136, 471664118016, 472947269120, 474225368448,
  475498416000, 476766411776, 478029355776, 479287248000, 480540088448, 481787877120, 483030614016, 484268299136, 485500932480, 486728514048,
  487951043840, 489168521856, 490380948096, 491588322560, 492790645248, 493987916160, 495180135296, 496367302656, 497549418240, 498726482048,
  499898494080, 501065454336, 502227362816, 503384219520, 504536024448, 505682777600, 506824478976, 507961128576, 509092726400, 510219272448,
  511340766720, 512457209216, 513568599936, 514674938880, 515776226048, 516872461440, 517963645056, 519049776896, 520130856960, 521206885248,
  522277861760, 523343786496, 524404659456, 525460480640, 526511250048, 527556967680, 528597633536, 529633247616, 530663809920, 531689320448,
  532709779200, 533725186176, 534735541376, 535740844800, 536741096448, 537736296320, 538726444416, 539711540736, 540691585280, 541666578048,
  542636519040, 543601408256, 544561245696, 545516031360, 546465765248, 547410447360, 548350077696, 549284656256, 550214183040, 551138658048,
  552058081280, 552972452736, 553881772416, 554786040320, 555685256448, 556579420800, 557468533376, 558352594176, 559231603200, 560105560448,
  560974465920, 561838319616, 562697121536, 563550871680, 564399570048, 565243216640, 566081811456, 566915354496, 567743845760, 568567285248,
  569385672960, 570199008896, 571007293056, 571810525440, 572608706048, 573401834880, 574189911936, 574972937216, 575750910720, 576523832448,
  577291702400, 578054520576, 578812286976, 579565001600, 580312664448, 581055275520, 581792834816, 582525342336, 583252798080, 583975202048,
  584692554240, 585404854656, 586112103296, 586814300160, 587511445248, 588203538560, 588890580096, 589572569856, 590249507840, 590921394048,
  591588228480, 592250011136, 592906742016, 593558421120, 594205048448, 594846624000, 595483147776, 596114619776, 596741040000, 597362408448,
  597978725120, 598589990016, 599196203136, 599797364480, 600393474048, 600984531840, 601570537856, 602151492096, 602727394560, 603298245248,
  603864044160, 604424791296, 604980486656, 605531130240, 606076722048, 606617262080, 607152750336, 607683186816, 608208571520, 608728904448,
  609244185600, 609754414976, 610259592576, 610759718400, 611254792448, 611744814720, 612229785216, 612709703936, 613184570880, 613654386048,
  614119149440, 614578861056, 615033520896, 615483128960, 615927685248, 616367189760, 616801642496, 617231043456, 617655392640, 618074690048,
  618488935680, 618898129536, 619302271616, 619701361920, 620095400448, 620484387200, 620868322176, 621247205376, 621621036800, 621989816448,
  622353544320, 622712220416, 623065844736, 623414417280, 623757938048, 624096407040, 624429824256, 624758189696, 625081503360, 625399765248,
  625712975360, 626021133696, 626324240256, 626622295040, 626915298048, 627203249280, 627486148736, 627763996416, 628036792320, 628304536448,
  628567228800, 628824869376, 629077458176, 629324995200, 629567480448, 629804913920, 630037295616, 630264625536, 630486903680, 630704130048,
  630916304640, 631123427456, 631325498496, 631522517760, 631714485248, 631901400960, 632083264896, 632260077056, 632431837440, 632598546048,
  632760202880, 632916807936, 633068361216, 633214862720, 633356312448, 633492710400, 633624056576, 633750350976, 633871593600, 633987784448,
  634098923520, 634205010816, 634306046336, 634402030080, 634492962048, 634578842240, 634659670656, 634735447296, 634806172160, 634871845248,
  634932466560, 634988036096, 635038553856, 635084019840, 635124434048, 635159796480, 635190107136, 635215366016, 635235573120, 635250728448,
  635260832000, 635265883776, 635265883776, 635260832000, 635250728448, 635235573120, 635215366016, 635190107136, 635159796480, 635124434048,
  635084019840, 635038553856, 634988036096, 634932466560, 634871845248, 634806172160, 634735447296, 634659670656, 634578842240, 634492962048,
  634402030080, 634306046336, 634205010816, 634098923520, 633987784448, 633871593600, 633750350976, 633624056576, 633492710400, 633356312448,
  633214862720, 633068361216, 632916807936, 632760202880, 632598546048, 632431837440, 632260077056, 632083264896, 631901400960, 631714485248,
  631522517760, 631325498496, 631123427456, 630916304640, 630704130048, 630486903680, 630264625536, 630037295616, 629804913920, 629567480448,
  629324995200, 629077458176, 628824869376, 628567228800, 628304536448, 628036792320, 627763996416, 627486148736, 627203249280, 626915298048,
  626622295040, 626324240256, 626021133696, 625712975360, 625399765248, 625081503360, 624758189696, 624429824256, 624096407040, 623757938048,
  623414417280, 623065844736, 622712220416, 622353544320, 621989816448, 621621036800, 621247205376, 620868322176, 620484387200, 620095400448,
  619701361920, 619302271616, 618898129536, 618488935680, 618074690048, 617655392640, 617231043456, 616801642496, 616367189760, 615927685248,
  615483128960, 615033520896, 614578861056, 614119149440, 613654386048, 613184570880, 612709703936, 612229785216, 611744814720, 611254792448,
  610759718400, 610259592576, 609754414976, 609244185600, 608728904448, 608208571520, 607683186816, 607152750336, 606617262080, 606076722048,
  605531130240, 604980486656, 604424791296, 603864044160, 603298245248, 602727394560, 602151492096, 601570537856, 600984531840, 600393474048,
  599797364480, 599196203136, 598589990016, 597978725120, 597362408448, 596741040000, 596114619776, 595483147776, 594846624000, 594205048448,
  593558421120, 592906742016, 592250011136, 591588228480, 590921394048, 590249507840, 589572569856, 588890580096, 588203538560, 587511445248,
  586814300160, 586112103296, 585404854656, 584692554240, 583975202048, 583252798080, 582525342336, 581792834816, 581055275520, 580312664448,
  579565001600, 578812286976, 578054520576, 577291702400, 576523832448, 575750910720, 574972937216, 574189911936, 573401834880, 572608706048,
  571810525440, 571007293056, 570199008896, 569385672960, 568567285248, 567743845760, 566915354496, 566081811456, 565243216640, 564399570048,
  563550871680, 562697121536, 561838319616, 560974465920, 560105560448, 559231603200, 558352594176, 557468533376, 556579420800, 555685256448,
  554786040320, 553881772416, 552972452736, 552058081280, 551138658048, 550214183040, 549284656256, 548350077696, 547410447360, 546465765248,
  545516031360, 544561245696, 543601408256, 542636519040, 541666578048, 540691585280, 539711540736, 538726444416, 537736296320, 536741096448,
  535740844800, 534735541376, 533725186176, 532709779200, 531689320448, 530663809920, 529633247616, 528597633536, 527556967680, 526511250048,
  525460480640, 524404659456, 523343786496, 522277861760, 521206885248, 520130856960, 519049776896, 517963645056, 516872461440, 515776226048,
  514674938880, 513568599936, 512457209216, 511340766720, 510219272448, 509092726400, 507961128576, 506824478976, 505682777600, 504536024448,
  503384219520, 502227362816, 501065454336, 499898494080, 498726482048, 497549418240, 496367302656, 495180135296, 493987916160, 492790645248,
  491588322560, 490380948096, 489168521856, 487951043840, 486728514048, 485500932480, 484268299136, 483030614016, 481787877120, 480540088448,
  479287248000, 478029355776, 476766411776, 475498416000, 474225368448, 472947269120, 471664118016, 470375915136, 469082660480, 467784354048,
  466480995840, 465172585856, 463859124096, 462540610560, 461217045248, 459888428160, 458554759296, 457216038656, 455872266240, 454523442048,
  453169566080, 451810638336, 450446658816, 449077627520, 447703544448, 446324409600, 444940222976, 443550984576, 442156694400, 440757352448,
  439352958720, 437943513216, 436529015936, 435109466880, 433684866048, 432255213440, 430820509056, 429380752896, 427935944960, 426486085248,
  425031173760, 423571210496, 422106195456, 420636128640, 419161010048, 417680839680, 416195617536, 414705343616, 413210017920, 411709640448,
  410204211200, 408693730176, 407178197376, 405657612800, 404131976448, 402601288320, 401065548416, 399524756736, 397978913280, 396428018048,
  394872071040, 393311072256, 391745021696, 390173919360, 388597765248, 387016559360, 385430301696, 383838992256, 382242631040, 380641218048,
  379034753280, 377423236736, 375806668416, 374185048320, 372558376448, 370926652800, 369289877376, 367648050176, 366001171200, 364349240448,
  362692257920, 361030223616, 359363137536, 357690999680, 356013810048, 354331568640, 352644275456, 350951930496, 349254533760, 347552085248,
  345844584960, 344132032896, 342414429056, 340691773440, 338964066048, 337231306880, 335493495936, 333750633216, 332002718720, 330249752448,
  328491734400, 326728664576, 324960542976, 323187369600, 321409144448, 319625867520, 317837538816, 316044158336, 314245726080, 312442242048,
  310633706240, 308820118656, 307001479296, 305177788160, 303349045248, 301515250560, 299676404096, 297832505856, 295983555840, 294129554048,
  292270500480, 290406395136, 288537238016, 286663029120, 284783768448, 282899456000, 281010091776, 279115675776, 277216208000, 275311688448,
  273402117120, 271487494016, 269567819136, 267643092480, 265713314048, 263778483840, 261838601856, 259893668096, 257943682560, 255988645248,
  254028556160, 252063415296, 250093222656, 248117978240, 246137682048, 244152334080, 242161934336, 240166482816, 238165979520, 236160424448,
  234149817600, 232134158976, 230113448576, 228087686400, 226056872448, 224021006720, 221980089216, 219934119936, 217883098880, 215827026048,
  213765901440, 211699725056, 209628496896, 207552216960, 205470885248, 203384501760, 201293066496, 199196579456, 197095040640, 194988450048,
  192876807680, 190760113536, 188638367616, 186511569920, 184379720448, 182242819200, 180100866176, 177953861376, 175801804800, 173644696448,
  171482536320, 169315324416, 167143060736, 164965745280, 162783378048, 160595959040, 158403488256, 156205965696, 154003391360, 151795765248,
  149583087360, 147365357696, 145142576256, 142914743040, 140681858048, 138443921280, 136200932736, 133952892416, 131699800320, 129441656448,
  127178460800, 124910213376, 122636914176, 120358563200, 118075160448, 115786705920, 113493199616, 111194641536, 108891031680, 106582370048,
  104268656640, 101949891456, 99626074496, 97297205760, 94963285248, 92624312960, 90280288896, 87931213056, 85577085440, 83217906048,
  80853674880, 78484391936, 76110057216, 73730670720, 71346232448, 68956742400, 66562200576, 64162606976, 61757961600, 59348264448,
  56933515520, 54513714816, 52088862336, 49658958080, 47224002048, 44783994240, 42338934656, 39888823296, 37433660160, 34973445248,
  32508178560, 30037860096, 27562489856, 25082067840, 22596594048, 20106068480, 17610491136, 15109862016, 12604181120, 10093448448,
  7577664000, 5056827776, 2530939776, 0]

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
[0, 361040896, 721362287, 1080964173, 1439846554, 1798009430, 2155452801, 2512176666, 2868181026, 3223465881,
  3578031231, 3931877076, 4285003416, 4637410251, 4989097581, 5340065406, 5690313726, 6039842541, 6388651851, 6736741656,
  7084111956, 7430762751, 7776694041, 8121905826, 8466398106, 8810170881, 9153224152, 9495557918, 9837172179, 10178066935,
  10518242186, 10857697932, 11196434173, 11534450909, 11871748140, 12208325866, 12544184087, 12879322803, 13213742015, 13547441722,
  13880421924, 14212682621, 14544223813, 14875045500, 15205147682, 15534530359, 15863193531, 16191137198, 16518361360, 16844866017,
  17170651169, 17495716817, 17820062960, 18143689598, 18466596731, 18788784359, 19110252482, 19431001100, 19751030212, 20070339819,
  20388929921, 20706800518, 21023951610, 21340383197, 21656095279, 21971087856, 22285360928, 22598914494, 22911748555, 23223863111,
  23535258162, 23845933708, 24155889748, 24465126283, 24773643313, 25081440837, 25388518856, 25694877370, 26000516378, 26305435881,
  26609635879, 26913116371, 27215877358, 27517918839, 27819240815, 28119843285, 28419726250, 28718889709, 29017333663, 29315058111,
  29612063054, 29908348491, 30203914423, 30498760849, 30792887770, 31086295185, 31378983095, 31670951499, 31962200398, 32252729792,
  32542539680, 32831630063, 33120000940, 33407652312, 33694584178, 33980796539, 34266289395, 34551062745, 34835116590, 35118450930,
  35401065764, 35682961093, 35964136917, 36244593236, 36524330050, 36803347359, 37081645163, 37359223462, 37636082256, 37912221545,
  38187641329, 38462341608, 38736322382, 39009583651, 39282125416, 39553947676, 39825050431, 40095433682, 40365097428, 40634041670,
  40902266407, 41169771640, 41436557369, 41702623593, 41967970313, 42232597529, 42496505240, 42759693447, 43022162150, 43283911349,
  43544941044, 43805251235, 44064841922, 44323713104, 44581864782, 44839296956, 45096009626, 45352002792, 45607276454, 45861830612,
  46115665266, 46368780416, 46621176062, 46872852204, 47123808841, 47374045974, 47623563603, 47872361728, 48120440348, 48367799464,
  48614439076, 48860359183, 49105559786, 49350040884, 49593802477, 49836844566, 50079167150, 50320770229, 50561653803, 50801817872,
  51041262436, 51279987495, 51517993048, 51755279096, 51991845638, 52227692675, 52462820206, 52697228231, 52930916751, 53163885765,
  53396135273, 53627665274, 53858475769, 54088566758, 54317938240, 54546590216, 54774522685, 55001735647, 55228229103, 55454003052,
  55679057494, 55903392429, 56127007857, 56349903777, 56572080190, 56793537096, 57014274494, 57234292385, 57453590769, 57672169645,
  57890029014, 58107168875, 58323589229, 58539290075, 58754271414, 58968533245, 59182075569, 59394898385, 59607001694, 59818385495,
  60029049789, 60238994576, 60448219856, 60656725629, 60864511895, 61071578654, 61277925907, 61483553653, 61688461893, 61892650626,
  62096119853, 62298869575, 62500899791, 62702210502, 62902801707, 63102673407, 63301825603, 63500258294, 63697971481, 63894965164,
  64091239343, 64286794019, 64481629191, 64675744860, 64869141027, 65061817691, 65253774853, 65445012513, 65635530671, 65825329328,
  66014408484, 66202768139, 66390408293, 66577328947, 66763530100, 66949011753, 67133773906, 67317816560, 67501139714, 67683743369,
  67865627524, 68046792180, 68227237337, 68406962995, 68585969154, 68764255814, 68941822974, 69118670635, 69294798797, 69470207460,
  69644896624, 69818866288, 69992116453, 70164647118, 70336458283, 70507549948, 70677922112, 70847574775, 71016507937, 71184721598,
  71352215757, 71518990414, 71685045569, 71850381221, 72014997370, 72178894015, 72342071156, 72504528793, 72666266925, 72827285551,
  72987584671, 73147164285, 73306024391, 73464164990, 73621586081, 73778287663, 73934269736, 74089532299, 74244075351, 74397898893,
  74551002923, 74703387441, 74855052446, 75005997938, 75156223917, 75305730382, 75454517332, 75602584767, 75749932686, 75896561089,
  76042469976, 76187659346, 76332129199, 76475879535, 76618910353, 76761221653, 76902813435, 77043685698, 77183838443, 77323271669,
  77461985376, 77599979564, 77737254233, 77873809384, 78009645016, 78144761130, 78279157725, 78412834802, 78545792361, 78678030403,
  78809548928, 78940347937, 79070427430, 79199787407, 79328427870, 79456348819, 79583550255, 79710032178, 79835794590, 79960837491,
  80085160882, 80208764765, 80331649140, 80453814009, 80575259372, 80695985231, 80815991588, 80935278443, 81053845798, 81171693655,
  81288822014, 81405230878, 81520920248, 81635890125, 81750140511, 81863671407, 81976482815, 82088574736, 82199947172, 82310600125,
  82420533596, 82529747586, 82638242097, 82746017131, 82853072688, 82959408770, 83065025378, 83169922514, 83274100178, 83377558371,
  83480297094, 83582316348, 83683616133, 83784196450, 83884057299, 83983198679, 84081620591, 84179323034, 84276306008, 84372569513,
  84468113547, 84562938110, 84657043201, 84750428818, 84843094960, 84935041625, 85026268811, 85116776517, 85206564741, 85295633480,
  85383982732, 85471612495, 85558522766, 85644713543, 85730184822, 85814936601, 85898968877, 85982281647, 86064874908, 86146748656,
  86227902889, 86308337603, 86388052795, 86467048462, 86545324600, 86622881206, 86699718277, 86775835810, 86851233801, 86925912247,
  86999871145, 87073110492, 87145630285, 87217430521, 87288511198, 87358872312, 87428513861, 87497435843, 87565638256, 87633121097,
  87699884364, 87765928056, 87831252171, 87895856707, 87959741664, 88022907040, 88085352834, 88147079046, 88208085676, 88268372723,
  88327940188, 88386788071, 88444916373, 88502325095, 88559014237, 88614983802, 88670233791, 88724764205, 88778575048, 88831666321,
  88884038028, 88935690172, 88986622756, 89036835784, 89086329259, 89135103186, 89183157570, 89230492415, 89277107726, 89323003509,
  89368179769, 89412636512, 89456373744, 89499391471, 89541689699, 89583268436, 89624127688, 89664267463, 89703687767, 89742388608,
  89780369994, 89817631932, 89854174431, 89889997498, 89925101141, 89959485368, 89993150188, 90026095608, 90058321636, 90089828281,
  90120615550, 90150683452, 90180031994, 90208661183, 90236571027, 90263761534, 90290232710, 90315984561, 90341017094, 90365330315,
  90388924229, 90411798841, 90433954155, 90455390175, 90476106905, 90496104346, 90515382501, 90533941370, 90551780953, 90568901249,
  90585302256, 90600983971, 90615946389, 90630189505, 90643713311, 90656517799, 90668602959, 90679968778, 90690615243, 90700542339,
  90709750049, 90718238356, 90726007241, 90733056685, 90739386668, 90744997168, 90749888164, 90754059635, 90757511558, 90760243910,
  90762256670, 90763549815, 90764123322, 90763977169, 90763111334, 90761525796, 90759220534, 90756195527, 90752450755, 90747986199,
  90742801840, 90736897660, 90730273643, 90722929772, 90714866032, 90706082410, 90696578892, 90686355466, 90675412122, 90663748850,
  90651365642, 90638262491, 90624439391, 90609896338, 90594633329, 90578650362, 90561947437, 90544524555, 90526381718, 90507518931,
  90487936199, 90467633529, 90446610930, 90424868412, 90402405986, 90379223666, 90355321467, 90330699405, 90305357497, 90279295762,
  90252514221, 90225012896, 90196791810, 90167850988, 90138190455, 90107810239, 90076710367, 90044890870, 90012351777, 89979093121,
  89945114934, 89910417249, 89875000101, 89838863526, 89802007559, 89764432237, 89726137598, 89687123680, 89647390521, 89606938161,
  89565766639, 89523875994, 89481266266, 89437937496, 89393889723, 89349122987, 89303637327, 89257432783, 89210509394, 89162867198,
  89114506233, 89065426536, 89015628144, 88965111091, 88913875412, 88861921140, 88809248306, 88755856940, 88701747070, 88646918723,
  88591371924, 88535106695, 88478123056, 88420421025, 88362000617, 88302861844, 88243004715, 88182429236, 88121135410, 88059123235,
  87996392707, 87932943817, 87868776552, 87803890894, 87738286820, 87671964302, 87604923307, 87537163797, 87468685726, 87399489044,
  87329573693, 87258939608, 87187586717, 87115514940, 87042724188, 86969214365, 86894985364, 86820037069, 86744369354, 86667982082,
  86590875104, 86513048259, 86434501371, 86355234253, 86275246700, 86194538492, 86113109390, 86030959175, 85948087644, 85864494613,
  85780179913, 85695143392, 85609384913, 85522904360, 85435701628, 85347776626, 85259129278, 85169759522, 85079667309, 84988852604,
  84897315385, 84805055642, 84712073377, 84618368603, 84523941346, 84428791641, 84332919536, 84236325087, 84139008360, 84040969431,
  83942208386, 83842725318, 83742520329, 83641593529, 83539945035, 83437574972, 83334483472, 83230670674, 83126136722, 83020881766,
  82914905962, 82808209472, 82700792460, 82592655097, 82483797558, 82374220020, 82263922665, 82152905682, 82041169274, 81928713644,
  81815538996, 81701645536, 81587033470, 81471703004, 81355654345, 81238887697, 81121403270, 81003201272, 80884281909, 80764645384,
  80644291898, 80523221649, 80401434832, 80278931638, 80155712254, 80031776863, 79907125643, 79781758768, 79655676406, 79528878719,
  79401365863, 79273137989, 79144195242, 79014537761, 78884165677, 78753079113, 78621278182, 78488762988, 78355533627, 78221590184,
  78086932732, 77951561335, 77815476044, 77678676900, 77541163929, 77402937147, 77263996553, 77124342136, 76983973871, 76842891714,
  76701095608, 76558585479, 76415361234, 76271422766, 76126769946, 75981402630, 75835320651, 75688523823, 75541011940, 75392784772,
  75243842067, 75094183550, 74943808921, 74792717854, 74640909997, 74488384971, 74335142367, 74181181747, 74026502644, 73871104557,
  73714986953, 73558149262, 73400590878, 73242311156, 73083309411, 72923584917, 72763136903, 72601964551, 72440066996, 72277443321,
  72114092556, 71950013671, 71785205578, 71619667123, 71453397083, 71286394162, 71118656986, 70950184096, 70780973940, 70611024867,
  70440335117, 70268902807, 70096725921, 69923802289, 69750129567, 69575705201, 69400531313, 69224610071, 69047943523, 68870533556,
  68692382102, 68513491057, 68333863000, 68153499149, 67972401331, 67790571335, 67608010914, 67424721781, 67240705615, 67055964055,
  66870498704, 66684311082, 66497402716, 66309775097, 66121429678, 65932367873, 65742591059, 65552100526, 65360897576, 65168983471,
  64976359436, 64783026656, 64588986228, 64394239260, 64198786821, 64002629941, 63805769610, 63608206779, 63409942358, 63210977218,
  63011312135, 62810947900, 62609885260, 62408124923, 62205667555, 62002513780, 61798664855, 61594122553, 61388887238, 61182959346,
  60976339154, 60769026894, 60561022871, 60352327226, 60142940054, 59932862135, 59722093465, 59510633992, 59298483616, 59085642189,
  58872109513, 58657885340, 58442969504, 58227361654, 58011061386, 57794068245, 57576381858, 57358001659, 57138927027, 56919157426,
  56698692119, 56477530752, 56255672613, 56033116779, 55809862265, 55585908021, 55361252933, 55135895980, 54909835912, 54683071410,
  54455601083, 54227423468, 53998537199, 53768940659, 53538632154, 53307609907, 53075872324, 52843417597, 52610243430, 52376347857,
  52141728723, 51906383604, 51670310293, 51433506139, 51195968782, 50957695309, 50718682991, 50478928901, 50238429972, 49997183040,
  49755184777, 49512431686, 49268920151, 49024646401, 48779606508, 48533796389, 48287211746, 48039848281, 47791701305, 47542765920,
  47293037008, 47042509214, 46791176931, 46539034290, 46286075131, 46032292992, 45777681082, 45522232343, 45265939218, 45008793734,
  44750787463, 44491911476, 44232156292, 43971511823, 43709967301, 43447511228, 43184131186, 42919813768, 42654544424, 42388307258,
  42121084783, 41852857558, 41583603738, 41313298414, 41041911888, 40770049714, 40497719814, 40224908809, 39951597714, 39677794472,
  39403496201, 39128793597, 38853512359, 38577732774, 38301451829, 38024666472, 37747373607, 37469570097, 37191252759, 36912418368,
  36633057748, 36353173487, 36072762216, 35791820519, 35510344928, 35228331923, 34945771743, 34662666960, 34379013892, 34094808815,
  33810047919, 33524720883, 33238830266, 32952372104, 32665342341, 32377736870, 32089551514, 31800782031, 31511424104, 31221466419,
  30930911450, 30639754658, 30347991424, 30055617048, 29762626749, 29469103433, 29175115478, 28880481546, 28585211249, 28289284308,
  27992695222, 27695453779, 27397538891, 27098944765, 26799760517, 26499884955, 26199311898, 25898035070, 25596048033, 25293344232,
  24989916989, 24685776602, 24380898909, 24075276788, 23768902923, 23461787869, 23153905945, 22845249362, 22535828828, 22225617405,
  21914664286, 21602922611, 21290364126, 20976979825, 20662760430, 20347696445, 20031798980, 19715037124, 19397400595, 19078878853,
  18759461017, 18439158399, 18117936984, 17795784917, 17472690009, 17148674002, 16823707746, 16497725858, 16170768886, 15842810358,
  15513813159, 15183803148, 14852720165, 14520599634, 14187367160, 13853043943, 13517601192, 13181018085, 12843278711, 12504358797,
  12164232866, 11822882020, 11480282625, 11136410182, 10791240966, 10444742666, 10096911246, 9747691375, 9397051224, 9044957234,
  8691373672, 8336262344, 7979583469, 7621293492, 7261346988, 6899694618, 6536294936, 6171076078, 5803976246, 5434928411,
  5063859051, 4690687477, 4315325263, 3937673849, 3557627673, 3175055642, 2789816790, 2401749015, 2010662731, 1616335417,
  1218495413, 816810940, 410861533, 0]

private def eVec130 : List Nat :=
[0, 3841942, 7680562, 11515823, 15347690, 19176128, 23001101, 26822575, 30640514, 34454882,
  38265647, 42072771, 45876220, 49675960, 53471956, 57264173, 61052576, 64837131, 68617804, 72394560,
  76167364, 79936184, 83700983, 87461728, 91218386, 94970922, 98719302, 102463492, 106203459, 109939169,
  113670588, 117397682, 121120419, 124838765, 128552686, 132262150, 135967122, 139667570, 143363462, 147054762,
  150741440, 154423462, 158100795, 161773407, 165441265, 169104337, 172762590, 176415991, 180064509, 183708111,
  187346765, 190980439, 194609100, 198232718, 201851260, 205464695, 209072990, 212676115, 216274037, 219866725,
  223454148, 227036275, 230613074, 234184514, 237750564, 241311193, 244866371, 248416066, 251960248, 255498885,
  259031949, 262559407, 266081230, 269597388, 273107849, 276612585, 280111564, 283604757, 287092134, 290573665,
  294049321, 297519071, 300982887, 304440738, 307892596, 311338430, 314778213, 318211914, 321639504, 325060955,
  328476238, 331885324, 335288183, 338684789, 342075111, 345459122, 348836794, 352208097, 355573004, 358931486,
  362283516, 365629066, 368968108, 372300613, 375626555, 378945907, 382258639, 385564725, 388864139, 392156851,
  395442836, 398722066, 401994515, 405260155, 408518960, 411770904, 415015958, 418254098, 421485296, 424709527,
  427926764, 431136981, 434340152, 437536250, 440725252, 443907129, 447081858, 450249411, 453409765, 456562893,
  459708770, 462847371, 465978671, 469102644, 472219267, 475328514, 478430360, 481524781, 484611752, 487691250,
  490763248, 493827724, 496884654, 499934012, 502975775, 506009920, 509036422, 512055258, 515066405, 518069838,
  521065535, 524053471, 527033625, 530005973, 532970492, 535927159, 538875951, 541816846, 544749821, 547674853,
  550591921, 553501001, 556402072, 559295112, 562180098, 565057009, 567925822, 570786517, 573639071, 576483464,
  579319673, 582147677, 584967456, 587778987, 590582251, 593377226, 596163891, 598942226, 601712210, 604473822,
  607227043, 609971851, 612708227, 615436151, 618155602, 620866561, 623569008, 626262924, 628948288, 631625081,
  634293283, 636952877, 639603842, 642246159, 644879809, 647504774, 650121034, 652728572, 655327367, 657917403,
  660498661, 663071122, 665634768, 668189582, 670735545, 673272639, 675800847, 678320151, 680830533, 683331977,
  685824465, 688307979, 690782503, 693248019, 695704511, 698151962, 700590355, 703019674, 705439902, 707851022,
  710253019, 712645876, 715029577, 717404107, 719769449, 722125588, 724472508, 726810193, 729138629, 731457799,
  733767689, 736068283, 738359567, 740641525, 742914143, 745177406, 747431300, 749675809, 751910921, 754136619,
  756352891, 758559722, 760757098, 762945006, 765123431, 767292360, 769451780, 771601677, 773742038, 775872849,
  777994098, 780105771, 782207856, 784300340, 786383210, 788456453, 790520058, 792574012, 794618302, 796652916,
  798677843, 800693071, 802698587, 804694380, 806680438, 808656751, 810623306, 812580092, 814527098, 816464313,
  818391726, 820309326, 822217102, 824115045, 826003142, 827881385, 829749762, 831608263, 833456878, 835295598,
  837124412, 838943310, 840752284, 842551322, 844340417, 846119558, 847888736, 849647943, 851397168, 853136404,
  854865641, 856584870, 858294084, 859993273, 861682429, 863361545, 865030611, 866689619, 868338563, 869977433,
  871606223, 873224924, 874833528, 876432030, 878020420, 879598693, 881166841, 882724857, 884272733, 885810464,
  887338043, 888855463, 890362717, 891859800, 893346704, 894823425, 896289955, 897746290, 899192423, 900628348,
  902054060, 903469553, 904874822, 906269862, 907654668, 909029234, 910393556, 911747628, 913091447, 914425006,
  915748303, 917061332, 918364088, 919656569, 920938770, 922210686, 923472314, 924723650, 925964690, 927195432,
  928415870, 929626003, 930825826, 932015337, 933194533, 934363410, 935521966, 936670198, 937808103, 938935679,
  940052924, 941159835, 942256409, 943342646, 944418542, 945484097, 946539307, 947584173, 948618691, 949642860,
  950656680, 951660148, 952653264, 953636027, 954608435, 955570488, 956522185, 957463526, 958394509, 959315135,
  960225403, 961125312, 962014863, 962894056, 963762891, 964621367, 965469486, 966307248, 967134652, 967951700,
  968758392, 969554730, 970340713, 971116344, 971881623, 972636550, 973381129, 974115360, 974839244, 975552783,
  976255979, 976948834, 977631349, 978303527, 978965370, 979616880, 980258058, 980888909, 981509434, 982119635,
  982719517, 983309080, 983888329, 984457266, 985015895, 985564219, 986102240, 986629963, 987147391, 987654528,
  988151377, 988637943, 989114228, 989580238, 990035976, 990481447, 990916655, 991341604, 991756299, 992160745,
  992554945, 992938906, 993312633, 993676129, 994029400, 994372452, 994705290, 995027919, 995340345, 995642573,
  995934609, 996216459, 996488129, 996749625, 997000953, 997242119, 997473130, 997693991, 997904710, 998105293,
  998295746, 998476078, 998646293, 998806400, 998956405, 999096316, 999226140, 999345884, 999455555, 999555162,
  999644712, 999724212, 999793671, 999853096, 999902495, 999941877, 999971250, 999990621, 1000000000, 999999395,
  999988814, 999968266, 999937759, 999897304, 999846908, 999786580, 999716330, 999636167, 999546100, 999446139,
  999336292, 999216570, 999086982, 998947538, 998798248, 998639121, 998470168, 998291398, 998102822, 997904450,
  997696292, 997478359, 997250661, 997013208, 996766012, 996509083, 996242433, 995966070, 995680008, 995384257,
  995078827, 994763731, 994438980, 994104584, 993760556, 993406907, 993043649, 992670793, 992288351, 991896336,
  991494758, 991083631, 990662967, 990232777, 989793074, 989343871, 988885180, 988417014, 987939385, 987452306,
  986955791, 986449851, 985934501, 985409753, 984875621, 984332117, 983779256, 983217051, 982645515, 982064663,
  981474507, 980875062, 980266341, 979648360, 979021131, 978384669, 977738989, 977084105, 976420030, 975746781,
  975064371, 974372814, 973672127, 972962324, 972243420, 971515429, 970778367, 970032250, 969277092, 968512908,
  967739716, 966957529, 966166363, 965366235, 964557160, 963739154, 962912232, 962076411, 961231707, 960378136,
  959515715, 958644459, 957764385, 956875510, 955977849, 955071420, 954156240, 953232325, 952299691, 951358356,
  950408337, 949449651, 948482314, 947506345, 946521760, 945528577, 944526812, 943516484, 942497610, 941470207,
  940434293, 939389886, 938337003, 937275663, 936205883, 935127681, 934041075, 932946084, 931842724, 930731015,
  929610975, 928482621, 927345973, 926201048, 925047865, 923886443, 922716800, 921538955, 920352925, 919158731,
  917956390, 916745922, 915527345, 914300679, 913065941, 911823151, 910572329, 909313493, 908046662, 906771855,
  905489092, 904198392, 902899774, 901593257, 900278861, 898956605, 897626509, 896288591, 894942872, 893589371,
  892228108, 890859101, 889482372, 888097939, 886705822, 885306041, 883898615, 882483566, 881060911, 879630673,
  878192870, 876747524, 875294655, 873834285, 872366432, 870891120, 869408369, 867918199, 866420633, 864915692,
  863403397, 861883770, 860356832, 858822607, 857281115, 855732378, 854176420, 852613261, 851042925, 849465433,
  847880808, 846289074, 844690251, 843084363, 841471434, 839851485, 838224539, 836590620, 834949750, 833301953,
  831647252, 829985670, 828317229, 826641955, 824959869, 823270995, 821575357, 819872978, 818163881, 816448091,
  814725630, 812996523, 811260793, 809518463, 807769558, 806014101, 804252116, 802483626, 800708656, 798927229,
  797139369, 795345100, 793544446, 791737431, 789924078, 788104411, 786278455, 784446233, 782607770, 780763088,
  778912212, 777055167, 775191975, 773322661, 771447248, 769565761, 767678223, 765784659, 763885092, 761979546,
  760068045, 758150613, 756227273, 754298050, 752362967, 750422048, 748475316, 746522796, 744564512, 742600486,
  740630742, 738655305, 736674198, 734687444, 732695067, 730697091, 728693538, 726684433, 724669799, 722649660,
  720624038, 718592957, 716556440, 714514512, 712467194, 710414510, 708356484, 706293138, 704224495, 702150579,
  700071413, 697987019, 695897421, 693802640, 691702701, 689597626, 687487438, 685372159, 683251812, 681126420,
  678996005, 676860589, 674720196, 672574847, 670424565, 668269373, 666109292, 663944344, 661774553, 659599939,
  657420525, 655236334, 653047386, 650853704, 648655309, 646452225, 644244485, 642032127, 639815186, 637593696,
  635367694, 633137213, 630902289, 628662955, 626419246, 624171194, 621918834, 619662198, 617401320, 615136232,
  612866966, 610593555, 608316030, 606034423, 603748766, 601459090, 599165425, 596867802, 594566252, 592260805,
  589951490, 587638339, 585321379, 583000641, 580676154, 578347945, 576016045, 573680481, 571341282, 568998475,
  566652089, 564302150, 561948686, 559591725, 557231293, 554867416, 552500122, 550129437, 547755386, 545377996,
  542997292, 540613300, 538226045, 535835552, 533441847, 531044953, 528644895, 526241698, 523835386, 521425983,
  519013512, 516597997, 514179462, 511757930, 509333423, 506905965, 504475579, 502042287, 499606110, 497167073,
  494725196, 492280501, 489833010, 487382745, 484929727, 482473976, 480015515, 477554364, 475090543, 472624073,
  470154975, 467683269, 465208974, 462732111, 460252700, 457770760, 455286310, 452799370, 450309959, 447818096,
  445323800, 442827089, 440327983, 437826499, 435322656, 432816472, 430307965, 427797153, 425284053, 422768684,
  420251062, 417731205, 415209131, 412684856, 410158397, 407629771, 405098994, 402566084, 400031056, 397493927,
  394954714, 392413431, 389870095, 387324723, 384777328, 382227928, 379676537, 377123171, 374567844, 372010573,
  369451372, 366890256, 364327239, 361762336, 359195562, 356626931, 354056458, 351484156, 348910040, 346334123,
  343756420, 341176944, 338595708, 336012727, 333428014, 330843301, 328258588, 325673875, 323089162, 320504449,
  317919736, 315335023, 312750310, 310165597, 307580884, 304996171, 302411458, 299826745, 297242032, 294657319,
  292072606, 289487893, 286903180, 284318467, 281733754, 279149041, 276564328, 273979615, 271394902, 268810189,
  266225476, 263640763, 261056050, 258471337, 255886624, 253301911, 250717198, 248132485, 245547772, 242963059,
  240378346, 237793633, 235208920, 232624207, 230039494, 227454781, 224870068, 222285355, 219700642, 217115929,
  214531216, 211946503, 209361790, 206777077, 204192364, 201607651, 199022938, 196438225, 193853512, 191268799,
  188684086, 186099373, 183514660, 180929947, 178345234, 175760521, 173175808, 170591095, 168006382, 165421669,
  162836956, 160252243, 157667530, 155082817, 152498104, 149913391, 147328678, 144743965, 142159252, 139574539,
  136989826, 134405113, 131820400, 129235687, 126650974, 124066261, 121481548, 118896835, 116312122, 113727409,
  111142696, 108557983, 105973270, 103388557, 100803844, 98219131, 95634418, 93049704, 90464990, 87880276,
  85295562, 82710848, 80126134, 77541420, 74956706, 72371992, 69787278, 67202564, 64617850, 62033136,
  59448422, 56863708, 54278994, 51694280, 49109566, 46524852, 43940138, 41355424, 38770710, 36185996,
  33601282, 31016568, 28431854, 25847140, 23262426, 20677712, 18092998, 15508284, 12923570, 10338856,
  7754142, 5169428, 2584714, 0]

private def u130 : List Nat :=
[0, 361040897, 721362288, 1080964174, 1439846555, 1798009431, 2155452802, 2512176667, 2868181027, 3223465882,
  3578031232, 3931877077, 4285003417, 4637410252, 4989097582, 5340065407, 5690313727, 6039842542, 6388651852, 6736741658,
  7084111958, 7430762753, 7776694043, 8121905828, 8466398108, 8810170883, 9153224154, 9495557920, 9837172181, 10178066937,
  10518242188, 10857697934, 11196434175, 11534450911, 11871748142, 12208325868, 12544184089, 12879322805, 13213742018, 13547441725,
  13880421927, 14212682624, 14544223816, 14875045503, 15205147685, 15534530362, 15863193534, 16191137201, 16518361363, 16844866020,
  17170651172, 17495716820, 17820062963, 18143689601, 18466596734, 18788784362, 19110252485, 19431001103, 19751030216, 20070339823,
  20388929925, 20706800522, 21023951614, 21340383201, 21656095283, 21971087860, 22285360932, 22598914498, 22911748559, 23223863115,
  23535258166, 23845933712, 24155889752, 24465126287, 24773643317, 25081440841, 25388518860, 25694877374, 26000516383, 26305435886,
  26609635884, 26913116376, 27215877363, 27517918844, 27819240820, 28119843290, 28419726255, 28718889714, 29017333668, 29315058116,
  29612063059, 29908348496, 30203914428, 30498760854, 30792887775, 31086295190, 31378983100, 31670951504, 31962200403, 32252729798,
  32542539686, 32831630069, 33120000946, 33407652318, 33694584184, 33980796545, 34266289401, 34551062751, 34835116596, 35118450936,
  35401065770, 35682961099, 35964136923, 36244593242, 36524330056, 36803347365, 37081645169, 37359223468, 37636082262, 37912221551,
  38187641335, 38462341615, 38736322389, 39009583658, 39282125423, 39553947683, 39825050438, 40095433689, 40365097435, 40634041677,
  40902266414, 41169771647, 41436557376, 41702623600, 41967970320, 42232597536, 42496505247, 42759693454, 43022162157, 43283911356,
  43544941051, 43805251242, 44064841929, 44323713111, 44581864790, 44839296964, 45096009634, 45352002800, 45607276462, 45861830620,
  46115665274, 46368780424, 46621176070, 46872852212, 47123808849, 47374045982, 47623563611, 47872361736, 48120440356, 48367799472,
  48614439084, 48860359191, 49105559794, 49350040892, 49593802485, 49836844574, 50079167158, 50320770237, 50561653812, 50801817881,
  51041262445, 51279987504, 51517993057, 51755279105, 51991845647, 52227692684, 52462820215, 52697228240, 52930916760, 53163885774,
  53396135282, 53627665283, 53858475778, 54088566767, 54317938249, 54546590225, 54774522694, 55001735656, 55228229112, 55454003061,
  55679057503, 55903392438, 56127007866, 56349903786, 56572080200, 56793537106, 57014274504, 57234292395, 57453590779, 57672169655,
  57890029024, 58107168885, 58323589239, 58539290085, 58754271424, 58968533255, 59182075579, 59394898395, 59607001704, 59818385505,
  60029049799, 60238994586, 60448219866, 60656725639, 60864511905, 61071578664, 61277925917, 61483553663, 61688461903, 61892650636,
  62096119863, 62298869585, 62500899802, 62702210513, 62902801718, 63102673418, 63301825614, 63500258305, 63697971492, 63894965175,
  64091239354, 64286794030, 64481629202, 64675744871, 64869141038, 65061817702, 65253774864, 65445012524, 65635530682, 65825329339,
  66014408495, 66202768150, 66390408304, 66577328958, 66763530111, 66949011764, 67133773917, 67317816571, 67501139725, 67683743380,
  67865627535, 68046792191, 68227237348, 68406963006, 68585969166, 68764255826, 68941822986, 69118670647, 69294798809, 69470207472,
  69644896636, 69818866300, 69992116465, 70164647130, 70336458295, 70507549960, 70677922124, 70847574787, 71016507949, 71184721610,
  71352215769, 71518990426, 71685045581, 71850381233, 72014997382, 72178894027, 72342071168, 72504528805, 72666266937, 72827285563,
  72987584683, 73147164297, 73306024403, 73464165002, 73621586093, 73778287675, 73934269748, 74089532311, 74244075363, 74397898905,
  74551002935, 74703387453, 74855052459, 75005997951, 75156223930, 75305730395, 75454517345, 75602584780, 75749932699, 75896561102,
  76042469989, 76187659359, 76332129212, 76475879548, 76618910366, 76761221666, 76902813448, 77043685711, 77183838456, 77323271682,
  77461985389, 77599979577, 77737254246, 77873809397, 78009645029, 78144761143, 78279157738, 78412834815, 78545792374, 78678030416,
  78809548941, 78940347950, 79070427443, 79199787420, 79328427883, 79456348832, 79583550268, 79710032191, 79835794603, 79960837504,
  80085160895, 80208764778, 80331649153, 80453814022, 80575259385, 80695985244, 80815991601, 80935278456, 81053845811, 81171693668,
  81288822027, 81405230892, 81520920262, 81635890139, 81750140525, 81863671421, 81976482829, 82088574750, 82199947186, 82310600139,
  82420533610, 82529747600, 82638242111, 82746017145, 82853072702, 82959408784, 83065025392, 83169922528, 83274100192, 83377558385,
  83480297108, 83582316362, 83683616147, 83784196464, 83884057313, 83983198693, 84081620605, 84179323048, 84276306022, 84372569527,
  84468113561, 84562938124, 84657043215, 84750428832, 84843094974, 84935041639, 85026268825, 85116776531, 85206564755, 85295633494,
  85383982746, 85471612509, 85558522780, 85644713557, 85730184836, 85814936615, 85898968891, 85982281661, 86064874922, 86146748670,
  86227902903, 86308337617, 86388052809, 86467048476, 86545324614, 86622881220, 86699718291, 86775835824, 86851233815, 86925912261,
  86999871159, 87073110506, 87145630299, 87217430535, 87288511212, 87358872326, 87428513875, 87497435857, 87565638270, 87633121111,
  87699884378, 87765928070, 87831252185, 87895856721, 87959741678, 88022907054, 88085352848, 88147079060, 88208085690, 88268372737,
  88327940202, 88386788085, 88444916387, 88502325109, 88559014251, 88614983816, 88670233805, 88724764219, 88778575062, 88831666335,
  88884038042, 88935690186, 88986622770, 89036835798, 89086329273, 89135103200, 89183157584, 89230492429, 89277107740, 89323003523,
  89368179783, 89412636526, 89456373758, 89499391485, 89541689713, 89583268450, 89624127702, 89664267477, 89703687781, 89742388622,
  89780370008, 89817631946, 89854174445, 89889997512, 89925101155, 89959485382, 89993150202, 90026095622, 90058321650, 90089828295,
  90120615564, 90150683466, 90180032008, 90208661197, 90236571041, 90263761548, 90290232724, 90315984575, 90341017108, 90365330329,
  90388924243, 90411798855, 90433954169, 90455390189, 90476106919, 90496104360, 90515382515, 90533941384, 90551780967, 90568901263,
  90585302270, 90600983985, 90615946403, 90630189519, 90643713325, 90656517813, 90668602973, 90679968792, 90690615257, 90700542353,
  90709750063, 90718238370, 90726007255, 90733056699, 90739386682, 90744997182, 90749888178, 90754059649, 90757511572, 90760243924,
  90762256684, 90763549829, 90764123336, 90763977183, 90763111348, 90761525810, 90759220548, 90756195541, 90752450769, 90747986213,
  90742801854, 90736897674, 90730273657, 90722929786, 90714866046, 90706082424, 90696578906, 90686355480, 90675412136, 90663748864,
  90651365656, 90638262505, 90624439405, 90609896352, 90594633343, 90578650376, 90561947451, 90544524569, 90526381732, 90507518945,
  90487936213, 90467633543, 90446610944, 90424868426, 90402406000, 90379223680, 90355321481, 90330699419, 90305357511, 90279295776,
  90252514235, 90225012910, 90196791824, 90167851002, 90138190469, 90107810253, 90076710381, 90044890884, 90012351791, 89979093135,
  89945114948, 89910417263, 89875000115, 89838863540, 89802007573, 89764432251, 89726137612, 89687123694, 89647390535, 89606938175,
  89565766653, 89523876008, 89481266280, 89437937510, 89393889737, 89349123001, 89303637341, 89257432797, 89210509408, 89162867212,
  89114506247, 89065426550, 89015628158, 88965111105, 88913875426, 88861921154, 88809248320, 88755856954, 88701747084, 88646918737,
  88591371938, 88535106708, 88478123069, 88420421038, 88362000630, 88302861857, 88243004728, 88182429249, 88121135423, 88059123248,
  87996392720, 87932943830, 87868776565, 87803890907, 87738286833, 87671964315, 87604923320, 87537163810, 87468685739, 87399489057,
  87329573706, 87258939621, 87187586730, 87115514953, 87042724201, 86969214378, 86894985377, 86820037082, 86744369367, 86667982095,
  86590875117, 86513048272, 86434501384, 86355234266, 86275246713, 86194538505, 86113109403, 86030959188, 85948087657, 85864494626,
  85780179926, 85695143405, 85609384926, 85522904373, 85435701641, 85347776639, 85259129291, 85169759535, 85079667322, 84988852617,
  84897315398, 84805055655, 84712073390, 84618368616, 84523941359, 84428791653, 84332919548, 84236325099, 84139008372, 84040969443,
  83942208398, 83842725330, 83742520341, 83641593541, 83539945047, 83437574984, 83334483484, 83230670686, 83126136734, 83020881778,
  82914905974, 82808209484, 82700792472, 82592655109, 82483797570, 82374220032, 82263922677, 82152905694, 82041169286, 81928713656,
  81815539008, 81701645548, 81587033482, 81471703016, 81355654357, 81238887709, 81121403282, 81003201284, 80884281921, 80764645396,
  80644291910, 80523221661, 80401434844, 80278931650, 80155712266, 80031776875, 79907125655, 79781758779, 79655676417, 79528878730,
  79401365874, 79273138000, 79144195253, 79014537772, 78884165688, 78753079124, 78621278193, 78488762999, 78355533638, 78221590195,
  78086932743, 77951561346, 77815476055, 77678676911, 77541163940, 77402937158, 77263996564, 77124342147, 76983973882, 76842891725,
  76701095619, 76558585490, 76415361245, 76271422777, 76126769957, 75981402641, 75835320662, 75688523834, 75541011951, 75392784783,
  75243842078, 75094183561, 74943808932, 74792717865, 74640910007, 74488384981, 74335142377, 74181181757, 74026502654, 73871104567,
  73714986963, 73558149272, 73400590888, 73242311166, 73083309421, 72923584927, 72763136913, 72601964561, 72440067006, 72277443331,
  72114092566, 71950013681, 71785205588, 71619667133, 71453397093, 71286394172, 71118656996, 70950184106, 70780973950, 70611024877,
  70440335127, 70268902817, 70096725931, 69923802299, 69750129577, 69575705211, 69400531323, 69224610080, 69047943532, 68870533565,
  68692382111, 68513491066, 68333863009, 68153499158, 67972401340, 67790571344, 67608010923, 67424721790, 67240705624, 67055964064,
  66870498713, 66684311091, 66497402725, 66309775106, 66121429687, 65932367882, 65742591068, 65552100535, 65360897585, 65168983480,
  64976359445, 64783026665, 64588986237, 64394239269, 64198786830, 64002629950, 63805769619, 63608206788, 63409942366, 63210977226,
  63011312143, 62810947908, 62609885268, 62408124931, 62205667563, 62002513788, 61798664863, 61594122561, 61388887246, 61182959354,
  60976339162, 60769026902, 60561022879, 60352327234, 60142940062, 59932862143, 59722093473, 59510634000, 59298483624, 59085642197,
  58872109521, 58657885348, 58442969512, 58227361662, 58011061394, 57794068253, 57576381866, 57358001667, 57138927034, 56919157433,
  56698692126, 56477530759, 56255672620, 56033116786, 55809862272, 55585908028, 55361252940, 55135895987, 54909835919, 54683071417,
  54455601090, 54227423475, 53998537206, 53768940666, 53538632161, 53307609914, 53075872331, 52843417604, 52610243437, 52376347864,
  52141728730, 51906383611, 51670310300, 51433506146, 51195968789, 50957695316, 50718682998, 50478928907, 50238429978, 49997183046,
  49755184783, 49512431692, 49268920157, 49024646407, 48779606514, 48533796395, 48287211752, 48039848287, 47791701311, 47542765926,
  47293037014, 47042509220, 46791176937, 46539034296, 46286075137, 46032292998, 45777681088, 45522232349, 45265939224, 45008793740,
  44750787469, 44491911482, 44232156298, 43971511829, 43709967307, 43447511233, 43184131191, 42919813773, 42654544429, 42388307263,
  42121084788, 41852857563, 41583603743, 41313298419, 41041911893, 40770049719, 40497719819, 40224908814, 39951597719, 39677794477,
  39403496206, 39128793602, 38853512364, 38577732779, 38301451834, 38024666477, 37747373612, 37469570102, 37191252764, 36912418373,
  36633057753, 36353173492, 36072762221, 35791820523, 35510344932, 35228331927, 34945771747, 34662666964, 34379013896, 34094808819,
  33810047923, 33524720887, 33238830270, 32952372108, 32665342345, 32377736874, 32089551518, 31800782035, 31511424108, 31221466423,
  30930911454, 30639754662, 30347991428, 30055617052, 29762626753, 29469103437, 29175115482, 28880481550, 28585211253, 28289284312,
  27992695226, 27695453782, 27397538894, 27098944768, 26799760520, 26499884958, 26199311901, 25898035073, 25596048036, 25293344235,
  24989916992, 24685776605, 24380898912, 24075276791, 23768902926, 23461787872, 23153905948, 22845249365, 22535828831, 22225617408,
  21914664289, 21602922614, 21290364129, 20976979828, 20662760433, 20347696448, 20031798983, 19715037127, 19397400597, 19078878855,
  18759461019, 18439158401, 18117936986, 17795784919, 17472690011, 17148674004, 16823707748, 16497725860, 16170768888, 15842810360,
  15513813161, 15183803150, 14852720167, 14520599636, 14187367162, 13853043945, 13517601194, 13181018087, 12843278713, 12504358799,
  12164232868, 11822882022, 11480282627, 11136410184, 10791240968, 10444742668, 10096911247, 9747691376, 9397051225, 9044957235,
  8691373673, 8336262345, 7979583470, 7621293493, 7261346989, 6899694619, 6536294937, 6171076079, 5803976247, 5434928412,
  5063859052, 4690687478, 4315325264, 3937673850, 3557627674, 3175055643, 2789816791, 2401749016, 2010662732, 1616335418,
  1218495414, 816810941, 410861534, 0]

private def c170_m0 : List Nat :=
[0, 308923699, 617240401, 924950026, 1232052494, 1538547724, 1844435637, 2149716154, 2454389195, 2758454680,
  3061912531, 3364762669, 3667005016, 3968639493, 4269666022, 4570084525, 4869894923, 5169097140, 5467691098, 5765676719,
  6063053927, 6359822645, 6655982796, 6951534303, 7246477090, 7540811081, 7834536201, 8127652373, 8420159522, 8712057573,
  9003346450, 9294026079, 9584096385, 9873557293, 10162408729, 10450650619, 10738282888, 11025305464, 11311718272, 11597521239,
  11882714293, 12167297360, 12451270367, 12734633242, 13017385913, 13299528307, 13581060352, 13861981977, 14142293111, 14421993682,
  14701083618, 14979562850, 15257431306, 15534688916, 15811335609, 16087371316, 16362795967, 16637609492, 16911811822, 17185402888,
  17458382620, 17730750950, 18002507810, 18273653131, 18544186845, 18814108884, 19083419181, 19352117668, 19620204278, 19887678945,
  20154541601, 20420792180, 20686430616, 20951456843, 21215870795, 21479672406, 21742861611, 22005438345, 22267402543, 22528754141,
  22789493074, 23049619278, 23309132690, 23568033245, 23826320881, 24083995534, 24341057141, 24597505640, 24853340968, 25108563063,
  25363171863, 25617167307, 25870549333, 26123317880, 26375472887, 26627014294, 26877942040, 27128256065, 27377956310, 27627042714,
  27875515219, 28123373765, 28370618294, 28617248747, 28863265066, 29108667193, 29353455070, 29597628640, 29841187845, 30084132629,
  30326462935, 30568178706, 30809279887, 31049766422, 31289638255, 31528895331, 31767537595, 32005564992, 32242977467, 32479774967,
  32715957437, 32951524824, 33186477074, 33420814135, 33654535953, 33887642476, 34120133652, 34352009429, 34583269755, 34813914578,
  35043943847, 35273357512, 35502155521, 35730337825, 35957904373, 36184855115, 36411190002, 36636908984, 36862012012, 37086499037,
  37310370011, 37533624886, 37756263613, 37978286145, 38199692434, 38420482433, 38640656095, 38860213373, 39079154221, 39297478592,
  39515186440, 39732277719, 39948752384, 40164610389, 40379851689, 40594476239, 40808483994, 41021874910, 41234648942, 41446806047,
  41658346180, 41869269297, 42079575355, 42289264311, 42498336121, 42706790743, 42914628133, 43121848249, 43328451048, 43534436488,
  43739804527, 43944555123, 44148688234, 44352203819, 44555101835, 44757382242, 44959044999, 45160090064, 45360517397, 45560326957,
  45759518704, 45958092598, 46156048598, 46353386665, 46550106759, 46746208840, 46941692869, 47136558807, 47330806615, 47524436255,
  47717447687, 47909840874, 48101615777, 48292772359, 48483310582, 48673230408, 48862531800, 49051214721, 49239279134, 49426725003,
  49613552291, 49799760962, 49985350981, 50170322311, 50354674918, 50538408766, 50721523821, 50904020047, 51085897411, 51267155879,
  51447795416, 51627815990, 51807217567, 51986000114, 52164163599, 52341707989, 52518633252, 52694939357, 52870626272, 53045693966,
  53220142408, 53393971568, 53567181416, 53739771922, 53911743056, 54083094789, 54253827093, 54423939939, 54593433299, 54762307145,
  54930561450, 55098196187, 55265211329, 55431606850, 55597382723, 55762538924, 55927075427, 56090992207, 56254289239, 56416966500,
  56579023966, 56740461613, 56901279419, 57061477361, 57221055416, 57380013563, 57538351781, 57696070049, 57853168346, 58009646652,
  58165504947, 58320743211, 58475361426, 58629359573, 58782737634, 58935495591, 59087633427, 59239151124, 59390048666, 59540326037,
  59689983221, 59839020203, 59987436967, 60135233499, 60282409785, 60428965811, 60574901563, 60720217028, 60864912194, 61008987048,
  61152441578, 61295275773, 61437489622, 61579083113, 61720056237, 61860408983, 62000141341, 62139253302, 62277744856, 62415615995,
  62552866711, 62689496995, 62825506840, 62960896238, 63095665181, 63229813663, 63363341677, 63496249217, 63628536277, 63760202850,
  63891248932, 64021674516, 64151479598, 64280664172, 64409228234, 64537171779, 64664494802, 64791197300, 64917279268, 65042740702,
  65167581598, 65291801952, 65415401761, 65538381021, 65660739728, 65782477879, 65903595470, 66024092498, 66143968959, 66263224849,
  66381860164, 66499874901, 66617269056, 66734042624, 66850195601, 66965727983, 67080639765, 67194930942, 67308601509, 67421651460,
  67534080789, 67645889490, 67757077556, 67867644979, 67977591752, 68086917867, 68195623315, 68303708086, 68411172170, 68518015556,
  68624238233, 68729840189, 68834821412, 68939181891, 69042921612, 69146040563, 69248538732, 69350416105, 69451672669, 69552308412,
  69652323320, 69751717381, 69850490582, 69948642910, 70046174354, 70143084901, 70239374539, 70335043256, 70430091042, 70524517886,
  70618323777, 70711508706, 70804072663, 70896015639, 70987337625, 71078038614, 71168118599, 71257577573, 71346415530, 71434632465,
  71522228373, 71609203250, 71695557093, 71781289899, 71866401667, 71950892396, 72034762086, 72118010737, 72200638351, 72282644930,
  72364030478, 72444794999, 72524938497, 72604460979, 72683362451, 72761642921, 72839302397, 72916340889, 72992758408, 73068554965,
  73143730572, 73218285242, 73292218990, 73365531831, 73438223780, 73510294855, 73581745074, 73652574456, 73722783021, 73792370789,
  73861337783, 73929684025, 73997409539, 74064514349, 74130998481, 74196861961, 74262104816, 74326727075, 74390728767, 74454109921,
  74516870569, 74579010742, 74640530473, 74701429795, 74761708742, 74821367349, 74880405651, 74938823686, 74996621490, 75053799102,
  75110356560, 75166293903, 75221611172, 75276308408, 75330385652, 75383842947, 75436680335, 75488897860, 75540495566, 75591473497,
  75641831698, 75691570214, 75740689092, 75789188378, 75837068118, 75884328359, 75930969149, 75976990536, 76022392567, 76067175290,
  76111338754, 76154883006, 76197808095, 76240114070, 76281800979, 76322868870, 76363317792, 76403147792, 76442358919, 76480951220,
  76518924743, 76556279535, 76593015643, 76629133113, 76664631990, 76699512320, 76733774148, 76767417517, 76800442471, 76832849052,
  76864637301, 76895807260, 76926358968, 76956292463, 76985607783, 77014304965, 77042384043, 77069845051, 77096688022, 77122912986,
  77148519972, 77173509008, 77197880119, 77221633329, 77244768661, 77267286134, 77289185765, 77310467571, 77331131564, 77351177755,
  77370606152, 77389416760, 77407609582, 77425184618, 77442141864, 77458481313, 77474202956, 77489306779, 77503792764, 77517660891,
  77530911134, 77543543464, 77555557847, 77566954245, 77577732615, 77587892909, 77597435073, 77606359048, 77614664769, 77622352165,
  77629421159, 77635871666, 77641703594, 77646916845, 77651511310, 77655486873, 77658843408, 77661580799, 77663698938, 77665197729,
  77666077089, 77666336942, 77665977221, 77664997869, 77663398835, 77661180076, 77658341559, 77654883257, 77650805151, 77646107229,
  77640789486, 77634851926, 77628294557, 77621117397, 77613320467, 77604903797, 77595867423, 77586211386, 77575935734, 77565040520,
  77553525803, 77541391648, 77528638127, 77515265316, 77501273296, 77486662154, 77471431981, 77455582873, 77439114930, 77422028257,
  77404322963, 77385999160, 77367056966, 77347496501, 77327317890, 77306521261, 77285106745, 77263074477, 77240424595, 77217157241,
  77193272558, 77168770693, 77143651795, 77117916019, 77091563519, 77064594451, 77037008973, 77008807246, 76979989433, 76950555697,
  76920506204, 76889841122, 76858560618, 76826664863, 76794154026, 76761028279, 76727287794, 76692932744, 76657963303, 76622379643,
  76586181939, 76549370364, 76511945092, 76473906297, 76435254151, 76395988827, 76356110497, 76315619333, 76274515505, 76232799182,
  76190470532, 76147529722, 76103976917, 76059812281, 76015035975, 75969648160, 75923648993, 75877038633, 75829817242, 75781984978,
  75733541998, 75684488454, 75634824496, 75584550269, 75533665915, 75482171572, 75430067376, 75377353460, 75324029952, 75270096975,
  75215554646, 75160403079, 75104642382, 75048272657, 74991294001, 74933706506, 74875510257, 74816705333, 74757291808, 74697269748,
  74636639213, 74575400257, 74513552928, 74451097267, 74388033308, 74324361076, 74260080589, 74195191856, 74129694877, 74063589645,
  73996876143, 73929554345, 73861624214, 73793085706, 73723938764, 73654183323, 73583819306, 73512846626, 73441265186, 73369074875,
  73296275571, 73222867140, 73148849434, 73074222294, 72998985546, 72923139003, 72846682463, 72769615710, 72691938512, 72613650622,
  72534751777, 72455241698, 72375120087, 72294386629, 72213040991, 72131082821, 72048511747, 71965327377, 71881529298, 71797117075,
  71712090251, 71626448344, 71540190849, 71453317233, 71365826939, 71277719380, 71188993940, 71099649974, 71009686804, 70919103718,
  70827899970, 70736074776, 70643627313, 70550556716, 70456862076, 70362542437, 70267596792, 70172024081, 70075823184, 69978992920,
  69881532038, 69783439211, 69684713027, 69585351980, 69485354454, 69384718702, 69283446197, 69181538393, 69078997088, 68975824230,
  68872021198, 68767589355, 68662530018, 68556844512, 68450534142, 68343600196, 68236043941, 68127866602, 68019069409, 67909653574,
  67799620290, 67688970732, 67577706029, 67465827265, 67353335558, 67240232062, 67126517802, 67012193758, 66897261001, 66781720556,
  66665573455, 66548820853, 66431463687, 66313502847, 66194939232, 66075773780, 65956007352, 65835640788, 65714674910, 65593110520,
  65470948400, 65348189343, 65224834123, 65100883463, 64976338066, 64851198647, 64725465900, 64599140562, 64472223286, 64344714611,
  64216615119, 64087925371, 63958646458, 63828778441, 63698321851, 63567277200, 63435644977, 63303425651, 63170619670, 63037227459,
  62903249424, 62768685913, 62633537287, 62497803886, 62361486028, 62224584007, 62087098096, 61949028509, 61810375473, 61671139193,
  61531319850, 61390917602, 61249932545, 61108364790, 60966214423, 60823481507, 60680166079, 60536268152, 60391787714, 60246724727,
  60101079088, 59954850707, 59808039470, 59660645236, 59512667836, 59364107074, 59214963244, 59065237039, 58914928083, 58764036057,
  58612560525, 58460501022, 58307857143, 58154628360, 58000814116, 57846414380, 57691428526, 57535855896, 57379695798, 57222947507,
  57065610263, 56907683272, 56749165805, 56590056994, 56430355935, 56270061686, 56109173374, 55947689977, 55785610436, 55622933760,
  55459658805, 55295784724, 55131310398, 54966234550, 54800555856, 54634272945, 54467384399, 54299888874, 54131784851, 53963070760,
  53793744977, 53623805825, 53453251703, 53282080819, 53110291321, 52937881297, 52764848974, 52591192417, 52416909319, 52241997624,
  52066455132, 51890279438, 51713468304, 51536019150, 51357929619, 51179196931, 50999818447, 50819791374, 50639112812, 50457779784,
  50275789189, 50093137793, 49909822271, 49725839176, 49541184939, 49355855871, 49169848115, 48983157813, 48795780802, 48607712758,
  48418949183, 48229485397, 48039316520, 47848437467, 47656842927, 47464527352, 47271484935, 47077709659, 46883195120, 46687934586,
  46491920969, 46295146789, 46097604136, 45899284622, 45700179329, 45500278766, 45299572726, 45098050227, 44895699396, 44692507307,
  44488459794, 44283541162, 44077733836, 43871017830, 43663369089, 43455332547, 43246906464, 43038150679, 42829092438, 42619637319,
  42409783520, 42199524953, 41988864042, 41777798928, 41566327730, 41354448549, 41142155076, 40929449763, 40716330650, 40502795754,
  40288843074, 40074466065, 39859658096, 39644426211, 39428777536, 39212691459, 38996161123, 38779203074, 38561810421, 38343985702,
  38125750608, 37907069363, 37687934823, 37468349480, 37248320761, 37027836461, 36806894150, 36585491360, 36363625613, 36141294389,
  35918500242, 35695240624, 35471507781, 35247299057, 35022617040, 34797459041, 34571832981, 34345725477, 34119117543, 33892017117,
  33664421316, 33436420832, 33207841362, 32978763190, 32749183300, 32519098636, 32288506101, 32057402553, 31825784807, 31593649634,
  31360987855, 31127802055, 30894088861, 30659844854, 30425066562, 30189750462, 29953886789, 29717478111, 29480520743, 29243010956,
  29004944938, 28766312362, 28527115784, 28287351236, 28047014657, 27806101935, 27564608890, 27322531275, 27079864769, 26836598052,
  26592733594, 26348266851, 26103193199, 25857507933, 25611206266, 25364371099, 25117070805, 24869124039, 24620540409, 24371299629,
  24121396193, 23870839882, 23619609602, 23367699553, 23115198845, 22862006279, 22608115667, 22353520726, 22098215011, 21842191959,
  21585444884, 21327984077, 21069785366, 20810841622, 20551145520, 20290707606, 20029502191, 19767521475, 19504776156, 19241239287,
  18976960051, 18711891577, 18446005600, 18179293102, 17911744794, 17643351168, 17374123321, 17104030328, 16833061895, 16561207468,
  16288456151, 16014819241, 15740262708, 15464774680, 15188342952, 14910989248, 14632684399, 14353363004, 14073065591, 13791765667,
  13509426095, 13226072712, 12941645333, 12656179358, 12369600366, 12081929529, 11793138028, 11503205008, 11212114528, 10919842280,
  10626362751, 10331657005, 10035701367, 9738471294, 9439943016, 9140084172, 8838890673, 8536307131, 8232301656, 7926840624,
  7619888229, 7311406199, 7001354669, 6689689991, 6376366637, 6061335155, 5744553974, 5425951089, 5105464543, 4783027130,
  4458565122, 4131997595, 3803235847, 3472180991, 3138727076, 2802742531, 2464085793, 2122593992, 1778076520, 1430309423,
  1079018893, 723869569, 364433823, 0]

private def c170_out : List Nat :=
[0, 302301642, 604003765, 905106346, 1205609363, 1505512794, 1804816617, 2103520810, 2401625351, 2699130218,
  2996035389, 3292340843, 3588046557, 3883152511, 4177658682, 4471565049, 4764871590, 5057578284, 5349685110, 5641192046,
  5932099071, 6222406163, 6512113301, 6801220464, 7089727631, 7377634781, 7664941893, 7951648945, 8237755917, 8523262788,
  8808169537, 9092476143, 9376182585, 9659288843, 9941794895, 10223700722, 10505006302, 10785711615, 11065816641, 11345321359,
  11624225749, 11902529790, 12180233462, 12457336745, 12733839619, 13009742063, 13285044058, 13559745583, 13833846618, 14107347144,
  14380247140, 14652546587, 14924245464, 15195343753, 15465841433, 15735738485, 16005034889, 16273730626, 16541825676, 16809320020,
  17076213638, 17342506512, 17608198622, 17873289949, 18137780473, 18401670176, 18664959039, 18927647043, 19189734169, 19451220398,
  19712105711, 19972390090, 20232073516, 20491155971, 20749637436, 21007517893, 21264797324, 21521475710, 21777553034, 22033029277,
  22287904421, 22542178448, 22795851340, 23048923080, 23301393650, 23553263032, 23804531209, 24055198163, 24305263877, 24554728333,
  24803591514, 25051853403, 25299513984, 25546573239, 25793031151, 26038887703, 26284142879, 26528796662, 26772849035, 27016299982,
  27259149487, 27501397534, 27743044106, 27984089187, 28224532761, 28464374813, 28703615326, 28942254285, 29180291674, 29417727478,
  29654561681, 29890794268, 30126425223, 30361454532, 30595882179, 30829708150, 31062932430, 31295555003, 31527575856, 31758994973,
  31989812341, 32220027944, 32449641769, 32678653801, 32907064027, 33134872432, 33362079003, 33588683725, 33814686585, 34040087569,
  34264886664, 34489083857, 34712679134, 34935672481, 35158063886, 35379853336, 35601040817, 35821626317, 36041609823, 36260991322,
  36479770801, 36697948248, 36915523650, 37132496995, 37348868270, 37564637463, 37779804562, 37994369555, 38208332430, 38421693174,
  38634451776, 38846608223, 39058162504, 39269114607, 39479464520, 39689212231, 39898357728, 40106901000, 40314842035, 40522180821,
  40728917347, 40935051601, 41140583571, 41345513246, 41549840613, 41753565662, 41956688380, 42159208756, 42361126778, 42562442434,
  42763155713, 42963266603, 43162775092, 43361681169, 43559984821, 43757686037, 43954784805, 44151281114, 44347174951, 44542466305,
  44737155164, 44931241516, 45124725349, 45317606651, 45509885411, 45701561617, 45892635256, 46083106317, 46272974789, 46462240659,
  46650903916, 46838964548, 47026422543, 47213277889, 47399530575, 47585180589, 47770227919, 47954672554, 48138514482, 48321753692,
  48504390172, 48686423911, 48867854897, 49048683119, 49228908566, 49408531227, 49587551091, 49765968146, 49943782382, 50120993788,
  50297602353, 50473608066, 50649010917, 50823810896, 50998007992, 51171602194, 51344593493, 51516981878, 51688767340, 51859949869,
  52030529455, 52200506088, 52369879760, 52538650461, 52706818181, 52874382912, 53041344645, 53207703371, 53373459082, 53538611770,
  53703161426, 53867108042, 54030451611, 54193192124, 54355329575, 54516863955, 54677795258, 54838123477, 54997848605, 55156970635,
  55315489561, 55473405377, 55630718077, 55787427655, 55943534105, 56099037422, 56253937600, 56408234635, 56561928522, 56715019256,
  56867506833, 57019391249, 57170672500, 57321350582, 57471425492, 57620897226, 57769765781, 57918031154, 58065693343, 58212752345,
  58359208157, 58505060778, 58650310206, 58794956439, 58938999476, 59082439315, 59225275956, 59367509397, 59509139638, 59650166679,
  59790590519, 59930411158, 60069628596, 60208242833, 60346253870, 60483661708, 60620466347, 60756667788, 60892266032, 61027261081,
  61161652935, 61295441597, 61428627068, 61561209349, 61693188443, 61824564351, 61955337075, 62085506618, 62215072982, 62344036169,
  62472396181, 62600153021, 62727306691, 62853857194, 62979804532, 63105148707, 63229889722, 63354027580, 63477562282, 63600493831,
  63722822230, 63844547480, 63965669584, 64086188543, 64206104360, 64325417036, 64444126572, 64562232970, 64679736231, 64796636356,
  64912933345, 65028627199, 65143717918, 65258205501, 65372089948, 65485371258, 65598049430, 65710124462, 65821596351, 65932465095,
  66042730690, 66152393133, 66261452419, 66369908543, 66477761499, 66585011281, 66691657881, 66797701291, 66903141502, 67007978505,
  67112212289, 67215842843, 67318870156, 67421294217, 67523115013, 67624332531, 67724946759, 67824957683, 67924365290, 68023169566,
  68121370498, 68218968072, 68315962273, 68412353088, 68508140504, 68603324506, 68697905081, 68791882215, 68885255894, 68978026106,
  69070192837, 69161756075, 69252715807, 69343072022, 69432824707, 69521973851, 69610519444, 69698461474, 69785799932, 69872534808,
  69958666094, 70044193780, 70129117859, 70213438323, 70297155166, 70380268381, 70462777963, 70544683906, 70625986207, 70706684861,
  70786779866, 70866271220, 70945158920, 71023442966, 71101123358, 71178200097, 71254673183, 71330542619, 71405808408, 71480470553,
  71554529058, 71627983929, 71700835171, 71773082792, 71844726798, 71915767198, 71986204001, 72056037216, 72125266854, 72193892926,
  72261915445, 72329334423, 72396149874, 72462361812, 72527970252, 72592975211, 72657376704, 72721174749, 72784369364, 72846960568,
  72908948380, 72970332820, 73031113910, 73091291670, 73150866123, 73209837291, 73268205197, 73325969866, 73383131322, 73439689590,
  73495644696, 73550996667, 73605745529, 73659891309, 73713434036, 73766373738, 73818710443, 73870444181, 73921574982, 73972102876,
  74022027893, 74071350063, 74120069418, 74168185990, 74215699809, 74262610908, 74308919318, 74354625071, 74399728199, 74444228735,
  74488126710, 74531422157, 74574115108, 74616205594, 74657693648, 74698579301, 74738862584, 74778543529, 74817622166, 74856098526,
  74893972638, 74931244532, 74967914237, 75003981782, 75039447194, 75074310501, 75108571729, 75142230903, 75175288048, 75207743188,
  75239596346, 75270847543, 75301496800, 75331544137, 75360989572, 75389833121, 75418074800, 75445714624, 75472752604, 75499188752,
  75525023077, 75550255586, 75574886284, 75598915175, 75622342261, 75645167541, 75667391011, 75689012667, 75710032500, 75730450501,
  75750266656, 75769480949, 75788093362, 75806103872, 75823512455, 75840319082, 75856523721, 75872126337, 75887126891, 75901525339,
  75915321634, 75928515725, 75941107555, 75953097063, 75964484184, 75975268847, 75985450976, 75995030488, 76004007296, 76012381306,
  76020152417, 76027320521, 76033885503, 76039847241, 76045205603, 76049960449, 76054111629, 76057659003, 76060602440, 76062941819,
  76064677031, 76065807977, 76066334564, 76066256709, 76065574336, 76064287377, 76062395771, 76059899466, 76056798416, 76053092582,
  76048781933, 76043866445, 76038346100, 76032220887, 76025490800, 76018155841, 76010216018, 76001671343, 75992521836, 75982767522,
  75972408430, 75961444597, 75949876065, 75937702881, 75924925097, 75911542770, 75897555961, 75882964736, 75867769166, 75851969325,
  75835565291, 75818557146, 75800944977, 75782728874, 75763908931, 75744485244, 75724457913, 75703827042, 75682592737, 75660755109,
  75638314270, 75615270334, 75591623419, 75567373647, 75542521139, 75517066020, 75491008416, 75464348456, 75437086269, 75409221986,
  75380755740, 75351687666, 75322017899, 75291746575, 75260873832, 75229399808, 75197324641, 75164648472, 75131371440, 75097493685,
  75063015347, 75027936566, 74992257483, 74955978237, 74919098967, 74881619812, 74843540909, 74804862396, 74765584410, 74725707085,
  74685230556, 74644154954, 74602480411, 74560207056, 74517335016, 74473864417, 74429795382, 74385128035, 74339862503, 74293998911,
  74247537380, 74200478028, 74152820969, 74104566314, 74055714170, 74006264640, 73956217827, 73905573827, 73854332734, 73802494635,
  73750059614, 73697027749, 73643399112, 73589173771, 73534351789, 73478933221, 73422918118, 73366306524, 73309098477, 73251294009,
  73192893145, 73133895903, 73074302296, 73014112330, 72953326004, 72891943308, 72829964225, 72767388728, 72704216783, 72640448348,
  72576083370, 72511121788, 72445563531, 72379408518, 72312656659, 72245307853, 72177361988, 72108818942, 72039678583, 71969940765,
  71899605331, 71828672111, 71757140924, 71685011575, 71612283854, 71538957541, 71465032398, 71390508174, 71315384603, 71239661403,
  71163338277, 71086414909, 71008890968, 70930766105, 70852039951, 70772712119, 70692782203, 70612249777, 70531114392, 70449375580,
  70367032849, 70284085683, 70200533541, 70116375857, 70031612039, 69946241466, 69860263488, 69773677426, 69686482567, 69598678166,
  69510263442, 69421237577, 69331599714, 69241348954, 69150484354, 69059004924, 68966909624, 68874197360, 68780866979, 68686917265,
  68592346933, 68497154623, 68401338890, 68304898193, 68207830884, 68110135183, 68011812504, 67912864244, 67813292144, 67713098094,
  67612283418, 67510849422, 67408797368, 67306128524, 67202844142, 67098945453, 66994433671, 66889309965, 66783575512, 66677231471,
  66570278982, 66462719166, 66354553100, 66245781815, 66136406378, 66026427890, 65915847326, 65804665615, 65692883776, 65580502784,
  65467523621, 65353947391, 65239774983, 65125007237, 65009645003, 64893689170, 64777140550, 64659999936, 64542268101, 64423945800,
  64305033768, 64185532751, 64065443476, 63944766619, 63823502837, 63701652799, 63579217154, 63456196592, 63332591723, 63208403040,
  63083631080, 62958276360, 62832339928, 62705821799, 62578722462, 62451042385, 62322782014, 62193941776, 62064522075, 61934523295,
  61803945799, 61672789894, 61541055899, 61408744113, 61275854812, 61142388250, 61008344660, 60873724214, 60738527100, 60602753483,
  60466403504, 60329477282, 60191974873, 60053896350, 59915241760, 59776011127, 59636204450, 59495821704, 59354862840, 59213327782,
  59071216388, 58928528533, 58785264065, 58641422806, 58497004551, 58352009068, 58206436614, 58060287848, 57913562356, 57766259785,
  57618379664, 57469921492, 57320884829, 57171269113, 57021073752, 56870298681, 56718943241, 56567006739, 56414488450, 56261387615,
  56107703442, 55953435103, 55798581836, 55643142740, 55487116880, 55330503281, 55173301037, 55015509096, 54857126366, 54698151825,
  54538584298, 54378422906, 54217666500, 54056313771, 53894363365, 53731813881, 53568663871, 53404911960, 53240556599, 53075596189,
  52910029077, 52743853556, 52577067995, 52409670574, 52241659412, 52073032568, 51903788240, 51733924466, 51563438910, 51392329488,
  51220593973, 51048229933, 50875235100, 50701606868, 50527342853, 50352440248, 50176896387, 50000708450, 49823873510, 49646388565,
  49468250487, 49289456016, 49110001800, 48929884368, 48749100125, 48567645356, 48385516179, 48202708710, 48019218762, 47835041985,
  47650173858, 47464609674, 47278344530, 47091373318, 46903690701, 46715291107, 46526168706, 46336317457, 46145730932, 45954402375,
  45762324676, 45569490332, 45375891409, 45181519497, 44986365654, 44790420367, 44593673406, 44396113768, 44197729556, 43998507823,
  43798434380, 43597493511, 43395667620, 43192936699, 42989276670, 42785228840, 42580791469, 42376024396, 42170954867, 41965488461,
  41759623375, 41553353520, 41346681321, 41139604919, 40932122434, 40724231965, 40515927205, 40307210605, 40098080204, 39888534021,
  39678570054, 39468181757, 39257362501, 39046119328, 38834459365, 38622362001, 38409820377, 38196851040, 37983447099, 37769611093,
  37555364712, 37340672179, 37125526351, 36909929720, 36693889713, 36477394125, 36260440527, 36043026449, 35825149414, 35606806902,
  35388001468, 35168730562, 34948986432, 34728766421, 34508073116, 34286903830, 34065266482, 33843147691, 33620528469, 33397416756,
  33173809667, 32949797896, 32725207139, 32500117679, 32274526502, 32048430551, 31821826728, 31594711892, 31367082859, 31138936398,
  30910263332, 30681066244, 30451341763, 30221086468, 29990296889, 29758969502, 29527094542, 29294674577, 29061705922, 28828184848,
  28594107542, 28359463679, 28124255814, 27888479978, 27652132112, 27415208103, 27177703771, 26939614868, 26700937074, 26461659070,
  26221783324, 25981305293, 25740220353, 25498523799, 25256210844, 25013364390, 24770052808, 24526094755, 24281499837, 24036247770,
  23790333047, 23543765449, 23296523882, 23048602546, 22800090551, 22550886697, 22300984797, 22050378568, 21799061565, 21547027225,
  21294268863, 21040796768, 20786586770, 20531631739, 20275924350, 20019475148, 19762258445, 19504266441, 19245509835, 18985961679,
  18725671155, 18464591394, 18202694129, 17939970344, 17676410749, 17412005835, 17146766700, 16880662420, 16613682700, 16345816985,
  16077054381, 15807406184, 15536838364, 15265339049, 14992896034, 14719531042, 14445214906, 14169882223, 13893573523, 13616262311,
  13337911451, 13058546780, 12778108114, 12496630852, 12214040572, 11930358448, 11645555659, 11359611352, 11072509585, 10784226050,
  10494735233, 10204018200, 9912051275, 9618809915, 9324270349, 9028400218, 8731195432, 8432600603, 8132583841, 7831111522,
  7528147840, 7223654523, 6917591706, 6609915741, 6300581099, 5989538330, 5676745861, 5362131688, 5045633855, 4727185154,
  4406711859, 4084133044, 3759360008, 3432293865, 3102828663, 2770832830, 2436164805, 2098661717, 1758132958, 1414354574,
  1067052756, 715892144, 360445110, 0]

private def c171_out : List Nat :=
[0, 300655148, 600713840, 900176058, 1199041785, 1497311003, 1794983695, 2092059844, 2388539432, 2684422442,
  2979708857, 3274398659, 3568491831, 3861988356, 4154888217, 4447191397, 4738897879, 5030007645, 5320520679, 5610436963,
  5899756481, 6188479216, 6476605150, 6764134267, 7051066550, 7337401983, 7623140548, 7908282229, 8192827009, 8476774871,
  8760125799, 9042879776, 9325036785, 9606596810, 9887559835, 10167925842, 10447694816, 10726866740, 11005441597, 11283419372,
  11560800048, 11837583608, 12113770037, 12389359318, 12664351434, 12938746370, 13212544110, 13485744637, 13758347936, 14030353990,
  14301762784, 14572574301, 14842788526, 15112405443, 15381425036, 15649847289, 15917672186, 16184899712, 16451529851, 16717562587,
  16982997905, 17247835789, 17512076224, 17775719195, 18038764686, 18301212681, 18563063166, 18824316125, 19084971543, 19345029404,
  19604489694, 19863352398, 20121617500, 20379284986, 20636354840, 20892827048, 21148701595, 21403978467, 21658657648, 21912739124,
  22166222881, 22419108904, 22671397178, 22923087690, 23174180425, 23424675368, 23674572506, 23923871824, 24172573308, 24420676944,
  24668182719, 24915090618, 25161400628, 25407112735, 25652226925, 25896743184, 26140661500, 26383981858, 26626704245, 26868828648,
  27110355054, 27351283450, 27591613822, 27831346158, 28070480444, 28309016668, 28546954816, 28784294877, 29021036837, 29257180684,
  29492726405, 29727673988, 29962023421, 30195774691, 30428927786, 30661482694, 30893439403, 31124797901, 31355558176, 31585720216,
  31815284010, 32044249546, 32272616812, 32500385797, 32727556489, 32954128877, 33180102949, 33405478695, 33630256103, 33854435162,
  34078015861, 34300998189, 34523382135, 34745167688, 34966354838, 35186943573, 35406933883, 35626325758, 35845119186, 36063314158,
  36280910663, 36497908690, 36714308229, 36930109270, 37145311802, 37359915815, 37573921299, 37787328244, 38000136640, 38212346476,
  38423957742, 38634970429, 38845384526, 39055200023, 39264416910, 39473035176, 39681054812, 39888475808, 40095298153, 40301521837,
  40507146850, 40712173182, 40916600823, 41120429762, 41323659989, 41526291494, 41728324267, 41929758297, 42130593573, 42330830085,
  42530467823, 42729506776, 42927946934, 43125788286, 43323030822, 43519674531, 43715719402, 43911165425, 44106012589, 44300260883,
  44493910296, 44686960818, 44879412438, 45071265145, 45262518928, 45453173776, 45643229679, 45832686626, 46021544606, 46209803608,
  46397463621, 46584524635, 46770986638, 46956849620, 47142113570, 47326778478, 47510844332, 47694311122, 47877178838, 48059447468,
  48241117003, 48422187431, 48602658742, 48782530926, 48961803972, 49140477870, 49318552610, 49496028182, 49672904575, 49849181779,
  50024859785, 50199938582, 50374418161, 50548298512, 50721579626, 50894261493, 51066344103, 51237827447, 51408711516, 51578996301,
  51748681794, 51917767985, 52086254865, 52254142426, 52421430660, 52588119558, 52754209112, 52919699314, 53084590156, 53248881630,
  53412573729, 53575666446, 53738159773, 53900053702, 54061348227, 54222043341, 54382139038, 54541635311, 54700532154, 54858829560,
  55016527524, 55173626040, 55330125102, 55486024705, 55641324843, 55796025512, 55950126706, 56103628421, 56256530653, 56408833397,
  56560536649, 56711640404, 56862144660, 57012049412, 57161354657, 57310060392, 57458166614, 57605673320, 57752580508, 57898888174,
  58044596317, 58189704934, 58334214024, 58478123584, 58621433613, 58764144110, 58906255073, 59047766501, 59188678393, 59328990748,
  59468703566, 59607816846, 59746330587, 59884244789, 60021559453, 60158274578, 60294390164, 60429906211, 60564822720, 60699139691,
  60832857124, 60965975020, 61098493380, 61230412204, 61361731493, 61492451248, 61622571470, 61752092159, 61881013316, 62009334943,
  62137057040, 62264179608, 62390702647, 62516626159, 62641950144, 62766674603, 62890799536, 63014324944, 63137250827, 63259577186,
  63381304020, 63502431329, 63622959113, 63742887372, 63862216105, 63980945310, 64099074987, 64216605134, 64333535749, 64449866830,
  64565598374, 64680730379, 64795262841, 64909195756, 65022529120, 65135262928, 65247397175, 65358931855, 65469866962, 65580202489,
  65689938427, 65799074768, 65907611503, 66015548622, 66122886113, 66229623965, 66335762166, 66441300703, 66546239562, 66650578730,
  66754318192, 66857457933, 66959997939, 67061938194, 67163278682, 67264019388, 67364160296, 67463701390, 67562642654, 67660984072,
  67758725628, 67855867306, 67952409089, 68048350963, 68143692911, 68238434918, 68332576969, 68426119048, 68519061141, 68611403234,
  68703145312, 68794287362, 68884829370, 68974771324, 69064113211, 69152855019, 69240996736, 69328538352, 69415479856, 69501821238,
  69587562489, 69672703600, 69757244563, 69841185370, 69924526014, 70007266489, 70089406790, 70170946911, 70251886848, 70332226598,
  70411966158, 70491105525, 70569644698, 70647583677, 70724922461, 70801661051, 70877799449, 70953337657, 71028275678, 71102613515,
  71176351174, 71249488659, 71322025977, 71393963134, 71465300138, 71536036998, 71606173722, 71675710321, 71744646805, 71812983185,
  71880719473, 71947855682, 72014391826, 72080327919, 72145663976, 72210400012, 72274536044, 72338072089, 72401008165, 72463344290,
  72525080482, 72586216762, 72646753150, 72706689666, 72766026332, 72824763170, 72882900203, 72940437454, 72997374946, 73053712704,
  73109450753, 73164589117, 73219127823, 73273066896, 73326406363, 73379146252, 73431286589, 73482827402, 73533768719, 73584110569,
  73633852979, 73682995979, 73731539597, 73779483863, 73826828805, 73873574453, 73919720836, 73965267983, 74010215923, 74054564686,
  74098314300, 74141464794, 74184016197, 74225968538, 74267321844, 74308076143, 74348231463, 74387787831, 74426745273, 74465103815,
  74502863483, 74540024301, 74576586293, 74612549483, 74647913894, 74682679547, 74716846462, 74750414660, 74783384159, 74815754977,
  74847527131, 74878700635, 74909275504, 74939251750, 74968629384, 74997408415, 75025588852, 75053170701, 75080153966, 75106538649,
  75132324752, 75157512272, 75182101207, 75206091550, 75229483293, 75252276426, 75274470935, 75296066805, 75317064017, 75337462550,
  75357262379, 75376463476, 75395065810, 75413069347, 75430474049, 75447279874, 75463486777, 75479094708, 75494103613, 75508513434,
  75522324107, 75535535565, 75548147735, 75560160538, 75571573891, 75582387704, 75592601880, 75602216318, 75611230908, 75619645534,
  75627460071, 75634674387, 75641288341, 75647301782, 75652714569, 75657526568, 75661737656, 75665347719, 75668356656, 75670764374,
  75672570786, 75673775815, 75674379391, 75674381452, 75673781942, 75672580813, 75670778025, 75668373544, 75665367342, 75661759399,
  75657549702, 75652738242, 75647325018, 75641310035, 75634693303, 75627474838, 75619654661, 75611232800, 75602209287, 75592584160,
  75582357462, 75571529243, 75560099556, 75548068459, 75535436014, 75522202288, 75508367352, 75493931281, 75478894153, 75463256051,
  75447017061, 75430177274, 75412736782, 75394695682, 75376054073, 75356812058, 75336969743, 75316527236, 75295484649, 75273842095,
  75251599690, 75228757554, 75205315808, 75181274574, 75156633977, 75131394142, 75105555197, 75079117271, 75052080495, 75024445001,
  74996210921, 74967378389, 74937947540, 74907918509, 74877291432, 74846066446, 74814243687, 74781823292, 74748805397, 74715190140,
  74680977657, 74646168084, 74610761557, 74574758211, 74538158181, 74500961599, 74463168598, 74424779310, 74385793864, 74346212389,
  74306035012, 74265261858, 74223893050, 74181928709, 74139368955, 74096213907, 74052463688, 74008118419, 73963178216, 73917643192,
  73871513458, 73824789119, 73777470279, 73729557036, 73681049487, 73631947725, 73582251839, 73531961912, 73481078023, 73429600245,
  73377528646, 73324863290, 73271604234, 73217751530, 73163305223, 73108265354, 73052631956, 72996405056, 72939584675, 72882170828,
  72824163522, 72765562760, 72706368535, 72646580834, 72586199635, 72525224908, 72463656615, 72401494708, 72338739132, 72275389821,
  72211446701, 72146909687, 72081778685, 72016053590, 71949734286, 71882820649, 71815312542, 71747209817, 71678512313, 71609219858,
  71539332266, 71468849340, 71397770868, 71326096626, 71253826375, 71180959860, 71107496813, 71033436950, 70958779971, 70883525560,
  70807673383, 70731223089, 70654174308, 70576526652, 70498279714, 70419433066, 70339986259, 70259938824, 70179290268, 70098040076,
  70016187707, 69933732596, 69850674150, 69767011750, 69682744746, 69597872461, 69512394184, 69426309171, 69339616645, 69252315790,
  69164405752, 69075885635, 68986754501, 68897011364, 68806655188, 68715684885, 68624099309, 68531897250, 68439077431, 68345638500,
  68251579021, 68156897463, 68061592190, 67965661433, 67869106592, 67771929050, 67674130169, 67575711656, 67476675365, 67377022588,
  67276754598, 67175872626, 67074377910, 66972271670, 66869555107, 66766229404, 66662295700, 66557755143, 66452608862, 66346857967,
  66240503551, 66133546662, 66025988303, 65917829512, 65809071363, 65699714804, 65589760736, 65479210151, 65368063997, 65256323230,
  65143988927, 65031061950, 64917543114, 64803433244, 64688733203, 64573443779, 64457565740, 64341099835, 64224046795, 64106407331,
  63988182165, 63869372001, 63749977492, 63629999272, 63509437987, 63388294264, 63266568771, 63144262095, 63021374708, 62897907126,
  62773859845, 62649233888, 62524029254, 62398246410, 62271885804, 62144947863, 62017432993, 61889341579, 61760673986, 61631430557,
  61501611580, 61371217357, 61240248168, 61108704270, 60976585900, 60843893273, 60710626544, 60576785884, 60442371440, 60307383338,
  60171821679, 60035686504, 59898977869, 59761695806, 59623840323, 59485411404, 59346409009, 59206833072, 59066683505, 58925960151,
  58784662871, 58642791499, 58500345843, 58357325684, 58213730778, 58069561366, 57924818087, 57779500517, 57633608290, 57487140923,
  57340097905, 57192478784, 57044282988, 56895509914, 56746159484, 56596231028, 56445723844, 56294637197, 56142970320, 55990722411,
  55837892634, 55684480218, 55530484254, 55375903799, 55220737870, 55064985553, 54908645790, 54751717481, 54594199597, 54436090957,
  54277390675, 54118097594, 53958210401, 53797727737, 53636648196, 53474970325, 53312692745, 53149813904, 52986332198, 52822245971,
  52657553514, 52492253193, 52326343184, 52159821606, 51992686517, 51824936113, 51656568429, 51487581131, 51317972135, 51147739214,
  50976879936, 50805392036, 50633272909, 50460520173, 50287131024, 50113102799, 49938432682, 49763117751, 49587155008, 49410541331,
  49233273466, 49055348067, 48876761671, 48697510690, 48517591419, 48336999985, 48155732514, 47973784830, 47791152596, 47607831303,
  47423816259, 47239102576, 47053685161, 46867558696, 46680717628, 46493156146, 46304868231, 46115847478, 45926087158, 45735580186,
  45544319089, 45352295965, 45159502438, 44965929603, 44771567988, 44576407407, 44380436905, 44183644639, 43986017721, 43787542028,
  43588201919, 43387979883, 43186856011, 42984806348, 42782370615, 42579547082, 42376334007, 42172791230, 41968945997, 41764703887,
  41560063097, 41355017538, 41149569635, 40943717529, 40737459340, 40530793167, 40323712703, 40116220399, 39908314295, 39699992408,
  39491252737, 39282088737, 39072493777, 38862474901, 38652039234, 38441166166, 38229848838, 38018103798, 37805924153, 37593312443,
  37380290358, 37166822122, 36952900591, 36738528256, 36523712546, 36308441255, 36092711953, 35876522171, 35659869432, 35442751217,
  35225170079, 35007123470, 34788603636, 34569607921, 34350138913, 34130193923, 33909780871, 33688886376, 33467491450, 33245604033,
  33023221241, 32800433766, 32577067305, 32353202141, 32128835260, 31903963605, 31678584079, 31452693540, 31226288803, 30999366638,
  30771917868, 30543945076, 30315444891, 30086413892, 29856848609, 29626745518, 29396094854, 29164899185, 28933154826, 28700858048,
  28468005039, 28234585472, 28000601903, 27766050363, 27530926793, 27295227080, 27058947044, 26822082438, 26584628940, 26346575232,
  26107923782, 25868670047, 25628809403, 25388337145, 25147248487, 24905626329, 24663539043, 24420805286, 24177434664, 23933406893,
  23688716466, 23443373164, 23197355893, 22950658853, 22703371154, 22455391597, 22206713994, 21957332061, 21707239355, 21456429311,
  21204895245, 20952647446, 20699661744, 20445931009, 20191447916, 19936223011, 19680230604, 19423462896, 19165930586, 18907606726,
  18648540498, 18388685033, 18128012064, 17866512575, 17604177276, 17340996658, 17076981819, 16812101835, 16546346411, 16279704992,
  16012166684, 15743742783, 15474399259, 15204124240, 14932905521, 14660764826, 14387672986, 14113564600, 13838480196, 13562393280,
  13285266717, 13007126342, 12727911972, 12447659006, 12166293022, 11883835194, 11600256701, 11315536690, 11029659219, 10742599980,
  10454333460, 10164840723, 9874098094, 9582081030, 9288765760, 8994119925, 8698139435, 8400768902, 8101976436, 7801728413,
  7499989027, 7196720006, 6891881485, 6585429816, 6277319471, 5967500998, 5655932825, 5342542949, 5027269412, 4710045007,
  4390796008, 4069441489, 3745892749, 3420050902, 3091809996, 2761038459, 2427594730, 2091315938, 1752011475, 1409457387,
  1063379866, 713443551, 359220814, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1003 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 873 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118738179 119658630 1000000 tailC_130_1024 873 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 820237071878 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    820237071878 * 920451 ^ 300 ≤ 14 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 14 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1003, (runPrimalTours 1003 130 1024 300 (gsInitList180 1003)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1003) (b := 130) (epsP := 1024) (s_sub_b := 873) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118738179) (bp := 119658630) (p := 920451) (q := 1000000)
    (D := 1000000000) (A := 820237071878) (B := 14) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 1003 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 833) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1003 170 44000 9 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 833) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1003 170 44000 23 u130 = c170_out := by
  have ha0 : runPrimalTours 1003 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1003 170 44000 23 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 1003 170 44000 t u130) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 1003 170 44000 14 9 u130).trans
        ((congrArg (runPrimalTours 1003 170 44000 9) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1003 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 832) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1003 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1003 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 298976195 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1003 W14_D_FIN W14_EPS_172 (runCone 1003 w14OuterCone c171_out) = 298976195 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 298976195 D24 (74071027 * 74071027) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1003 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1003 1003 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1003 1003 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1003, (gsSchedUQ24_180 1003 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1003 w14OuterStages = (runPrimalTours 1003 171 W14_EPS_172 4 (runPrimalTours 1003 170 W14_EPS_172 23 (runPrimalTours 1003 130 W14_EPS_PRE 300 (gsInitList180 1003)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1003 w14OuterStages = (runPrimalTours 1003 171 44000 4 (runPrimalTours 1003 170 44000 23 (runPrimalTours 1003 130 1024 300 (gsInitList180 1003)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1003, (runPrimalTours 1003 170 44000 23 (runPrimalTours 1003 130 1024 300 (gsInitList180 1003))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1003 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1003) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1003) (le_refl 1003)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1003) (le_refl 1003)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 298976195 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1003 W14_D_FIN W14_EPS_172
            (runCone 1003 w14OuterCone (gsSchedUQ24_180 1003 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1003 W14_D_FIN W14_EPS_172 (runCone 1003 w14OuterCone c171_out) := hmono_n
      _ = 298976195 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((298976195 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((74071027 * 74071027 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
