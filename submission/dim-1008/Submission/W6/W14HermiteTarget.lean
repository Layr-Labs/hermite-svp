import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1008` Hermite Multiplier (`gamma = 77534175 / 10000 = 7753.417500`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x20 -> 171x4` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `300509156` (`gamma_exact = 7753.276038 <= 7753.417500`).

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
def W14_GAMMA_NUM : Nat := 77534175
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 20 W14_EPS_172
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
[0, 2543569216, 5082086656, 7615552320, 10143966208, 12667328320, 15185638656, 17698897216, 20207104000, 22710259008,
  25208362240, 27701413696, 30189413376, 32672361280, 35150257408, 37623101760, 40090894336, 42553635136, 45011324160, 47463961408,
  49911546880, 52354080576, 54791562496, 57223992640, 59651371008, 62073697600, 64490972416, 66903195456, 69310366720, 71712486208,
  74109553920, 76501569856, 78888534016, 81270446400, 83647307008, 86019115840, 88385872896, 90747578176, 93104231680, 95455833408,
  97802383360, 100143881536, 102480327936, 104811722560, 107138065408, 109459356480, 111775595776, 114086783296, 116392919040, 118694003008,
  120990035200, 123281015616, 125566944256, 127847821120, 130123646208, 132394419520, 134660141056, 136920810816, 139176428800, 141426995008,
  143672509440, 145912972096, 148148382976, 150378742080, 152604049408, 154824304960, 157039508736, 159249660736, 161454760960, 163654809408,
  165849806080, 168039750976, 170224644096, 172404485440, 174579275008, 176749012800, 178913698816, 181073333056, 183227915520, 185377446208,
  187521925120, 189661352256, 191795727616, 193925051200, 196049323008, 198168543040, 200282711296, 202391827776, 204495892480, 206594905408,
  208688866560, 210777775936, 212861633536, 214940439360, 217014193408, 219082895680, 221146546176, 223205144896, 225258691840, 227307187008,
  229350630400, 231389022016, 233422361856, 235450649920, 237473886208, 239492070720, 241505203456, 243513284416, 245516313600, 247514291008,
  249507216640, 251495090496, 253477912576, 255455682880, 257428401408, 259396068160, 261358683136, 263316246336, 265268757760, 267216217408,
  269158625280, 271095981376, 273028285696, 274955538240, 276877739008, 278794888000, 280706985216, 282614030656, 284516024320, 286412966208,
  288304856320, 290191694656, 292073481216, 293950216000, 295821899008, 297688530240, 299550109696, 301406637376, 303258113280, 305104537408,
  306945909760, 308782230336, 310613499136, 312439716160, 314260881408, 316076994880, 317888056576, 319694066496, 321495024640, 323290931008,
  325081785600, 326867588416, 328648339456, 330424038720, 332194686208, 333960281920, 335720825856, 337476318016, 339226758400, 340972147008,
  342712483840, 344447768896, 346178002176, 347903183680, 349623313408, 351338391360, 353048417536, 354753391936, 356453314560, 358148185408,
  359838004480, 361522771776, 363202487296, 364877151040, 366546763008, 368211323200, 369870831616, 371525288256, 373174693120, 374819046208,
  376458347520, 378092597056, 379721794816, 381345940800, 382965035008, 384579077440, 386188068096, 387792006976, 389390894080, 390984729408,
  392573512960, 394157244736, 395735924736, 397309552960, 398878129408, 400441654080, 402000126976, 403553548096, 405101917440, 406645235008,
  408183500800, 409716714816, 411244877056, 412767987520, 414286046208, 415799053120, 417307008256, 418809911616, 420307763200, 421800563008,
  423288311040, 424771007296, 426248651776, 427721244480, 429188785408, 430651274560, 432108711936, 433561097536, 435008431360, 436450713408,
  437887943680, 439320122176, 440747248896, 442169323840, 443586347008, 444998318400, 446405238016, 447807105856, 449203921920, 450595686208,
  451982398720, 453364059456, 454740668416, 456112225600, 457478731008, 458840184640, 460196586496, 461547936576, 462894234880, 464235481408,
  465571676160, 466902819136, 468228910336, 469549949760, 470865937408, 472176873280, 473482757376, 474783589696, 476079370240, 477370099008,
  478655776000, 479936401216, 481211974656, 482482496320, 483747966208, 485008384320, 486263750656, 487514065216, 488759328000, 489999539008,
  491234698240, 492464805696, 493689861376, 494909865280, 496124817408, 497334717760, 498539566336, 499739363136, 500934108160, 502123801408,
  503308442880, 504488032576, 505662570496, 506832056640, 507996491008, 509155873600, 510310204416, 511459483456, 512603710720, 513742886208,
  514877009920, 516006081856, 517130102016, 518249070400, 519362987008, 520471851840, 521575664896, 522674426176, 523768135680, 524856793408,
  525940399360, 527018953536, 528092455936, 529160906560, 530224305408, 531282652480, 532335947776, 533384191296, 534427383040, 535465523008,
  536498611200, 537526647616, 538549632256, 539567565120, 540580446208, 541588275520, 542591053056, 543588778816, 544581452800, 545569075008,
  546551645440, 547529164096, 548501630976, 549469046080, 550431409408, 551388720960, 552340980736, 553288188736, 554230344960, 555167449408,
  556099502080, 557026502976, 557948452096, 558865349440, 559777195008, 560683988800, 561585730816, 562482421056, 563374059520, 564260646208,
  565142181120, 566018664256, 566890095616, 567756475200, 568617803008, 569474079040, 570325303296, 571171475776, 572012596480, 572848665408,
  573679682560, 574505647936, 575326561536, 576142423360, 576953233408, 577758991680, 578559698176, 579355352896, 580145955840, 580931507008,
  581712006400, 582487454016, 583257849856, 584023193920, 584783486208, 585538726720, 586288915456, 587034052416, 587774137600, 588509171008,
  589239152640, 589964082496, 590683960576, 591398786880, 592108561408, 592813284160, 593512955136, 594207574336, 594897141760, 595581657408,
  596261121280, 596935533376, 597604893696, 598269202240, 598928459008, 599582664000, 600231817216, 600875918656, 601514968320, 602148966208,
  602777912320, 603401806656, 604020649216, 604634440000, 605243179008, 605846866240, 606445501696, 607039085376, 607627617280, 608211097408,
  608789525760, 609362902336, 609931227136, 610494500160, 611052721408, 611605890880, 612154008576, 612697074496, 613235088640, 613768051008,
  614295961600, 614818820416, 615336627456, 615849382720, 616357086208, 616859737920, 617357337856, 617849886016, 618337382400, 618819827008,
  619297219840, 619769560896, 620236850176, 620699087680, 621156273408, 621608407360, 622055489536, 622497519936, 622934498560, 623366425408,
  623793300480, 624215123776, 624631895296, 625043615040, 625450283008, 625851899200, 626248463616, 626639976256, 627026437120, 627407846208,
  627784203520, 628155509056, 628521762816, 628882964800, 629239115008, 629590213440, 629936260096, 630277254976, 630613198080, 630944089408,
  631269928960, 631590716736, 631906452736, 632217136960, 632522769408, 632823350080, 633118878976, 633409356096, 633694781440, 633975155008,
  634250476800, 634520746816, 634785965056, 635046131520, 635301246208, 635551309120, 635796320256, 636036279616, 636271187200, 636501043008,
  636725847040, 636945599296, 637160299776, 637369948480, 637574545408, 637774090560, 637968583936, 638158025536, 638342415360, 638521753408,
  638696039680, 638865274176, 639029456896, 639188587840, 639342667008, 639491694400, 639635670016, 639774593856, 639908465920, 640037286208,
  640161054720, 640279771456, 640393436416, 640502049600, 640605611008, 640704120640, 640797578496, 640885984576, 640969338880, 641047641408,
  641120892160, 641189091136, 641252238336, 641310333760, 641363377408, 641411369280, 641454309376, 641492197696, 641525034240, 641552819008,
  641575552000, 641593233216, 641605862656, 641613440320, 641615966208, 641613440320, 641605862656, 641593233216, 641575552000, 641552819008,
  641525034240, 641492197696, 641454309376, 641411369280, 641363377408, 641310333760, 641252238336, 641189091136, 641120892160, 641047641408,
  640969338880, 640885984576, 640797578496, 640704120640, 640605611008, 640502049600, 640393436416, 640279771456, 640161054720, 640037286208,
  639908465920, 639774593856, 639635670016, 639491694400, 639342667008, 639188587840, 639029456896, 638865274176, 638696039680, 638521753408,
  638342415360, 638158025536, 637968583936, 637774090560, 637574545408, 637369948480, 637160299776, 636945599296, 636725847040, 636501043008,
  636271187200, 636036279616, 635796320256, 635551309120, 635301246208, 635046131520, 634785965056, 634520746816, 634250476800, 633975155008,
  633694781440, 633409356096, 633118878976, 632823350080, 632522769408, 632217136960, 631906452736, 631590716736, 631269928960, 630944089408,
  630613198080, 630277254976, 629936260096, 629590213440, 629239115008, 628882964800, 628521762816, 628155509056, 627784203520, 627407846208,
  627026437120, 626639976256, 626248463616, 625851899200, 625450283008, 625043615040, 624631895296, 624215123776, 623793300480, 623366425408,
  622934498560, 622497519936, 622055489536, 621608407360, 621156273408, 620699087680, 620236850176, 619769560896, 619297219840, 618819827008,
  618337382400, 617849886016, 617357337856, 616859737920, 616357086208, 615849382720, 615336627456, 614818820416, 614295961600, 613768051008,
  613235088640, 612697074496, 612154008576, 611605890880, 611052721408, 610494500160, 609931227136, 609362902336, 608789525760, 608211097408,
  607627617280, 607039085376, 606445501696, 605846866240, 605243179008, 604634440000, 604020649216, 603401806656, 602777912320, 602148966208,
  601514968320, 600875918656, 600231817216, 599582664000, 598928459008, 598269202240, 597604893696, 596935533376, 596261121280, 595581657408,
  594897141760, 594207574336, 593512955136, 592813284160, 592108561408, 591398786880, 590683960576, 589964082496, 589239152640, 588509171008,
  587774137600, 587034052416, 586288915456, 585538726720, 584783486208, 584023193920, 583257849856, 582487454016, 581712006400, 580931507008,
  580145955840, 579355352896, 578559698176, 577758991680, 576953233408, 576142423360, 575326561536, 574505647936, 573679682560, 572848665408,
  572012596480, 571171475776, 570325303296, 569474079040, 568617803008, 567756475200, 566890095616, 566018664256, 565142181120, 564260646208,
  563374059520, 562482421056, 561585730816, 560683988800, 559777195008, 558865349440, 557948452096, 557026502976, 556099502080, 555167449408,
  554230344960, 553288188736, 552340980736, 551388720960, 550431409408, 549469046080, 548501630976, 547529164096, 546551645440, 545569075008,
  544581452800, 543588778816, 542591053056, 541588275520, 540580446208, 539567565120, 538549632256, 537526647616, 536498611200, 535465523008,
  534427383040, 533384191296, 532335947776, 531282652480, 530224305408, 529160906560, 528092455936, 527018953536, 525940399360, 524856793408,
  523768135680, 522674426176, 521575664896, 520471851840, 519362987008, 518249070400, 517130102016, 516006081856, 514877009920, 513742886208,
  512603710720, 511459483456, 510310204416, 509155873600, 507996491008, 506832056640, 505662570496, 504488032576, 503308442880, 502123801408,
  500934108160, 499739363136, 498539566336, 497334717760, 496124817408, 494909865280, 493689861376, 492464805696, 491234698240, 489999539008,
  488759328000, 487514065216, 486263750656, 485008384320, 483747966208, 482482496320, 481211974656, 479936401216, 478655776000, 477370099008,
  476079370240, 474783589696, 473482757376, 472176873280, 470865937408, 469549949760, 468228910336, 466902819136, 465571676160, 464235481408,
  462894234880, 461547936576, 460196586496, 458840184640, 457478731008, 456112225600, 454740668416, 453364059456, 451982398720, 450595686208,
  449203921920, 447807105856, 446405238016, 444998318400, 443586347008, 442169323840, 440747248896, 439320122176, 437887943680, 436450713408,
  435008431360, 433561097536, 432108711936, 430651274560, 429188785408, 427721244480, 426248651776, 424771007296, 423288311040, 421800563008,
  420307763200, 418809911616, 417307008256, 415799053120, 414286046208, 412767987520, 411244877056, 409716714816, 408183500800, 406645235008,
  405101917440, 403553548096, 402000126976, 400441654080, 398878129408, 397309552960, 395735924736, 394157244736, 392573512960, 390984729408,
  389390894080, 387792006976, 386188068096, 384579077440, 382965035008, 381345940800, 379721794816, 378092597056, 376458347520, 374819046208,
  373174693120, 371525288256, 369870831616, 368211323200, 366546763008, 364877151040, 363202487296, 361522771776, 359838004480, 358148185408,
  356453314560, 354753391936, 353048417536, 351338391360, 349623313408, 347903183680, 346178002176, 344447768896, 342712483840, 340972147008,
  339226758400, 337476318016, 335720825856, 333960281920, 332194686208, 330424038720, 328648339456, 326867588416, 325081785600, 323290931008,
  321495024640, 319694066496, 317888056576, 316076994880, 314260881408, 312439716160, 310613499136, 308782230336, 306945909760, 305104537408,
  303258113280, 301406637376, 299550109696, 297688530240, 295821899008, 293950216000, 292073481216, 290191694656, 288304856320, 286412966208,
  284516024320, 282614030656, 280706985216, 278794888000, 276877739008, 274955538240, 273028285696, 271095981376, 269158625280, 267216217408,
  265268757760, 263316246336, 261358683136, 259396068160, 257428401408, 255455682880, 253477912576, 251495090496, 249507216640, 247514291008,
  245516313600, 243513284416, 241505203456, 239492070720, 237473886208, 235450649920, 233422361856, 231389022016, 229350630400, 227307187008,
  225258691840, 223205144896, 221146546176, 219082895680, 217014193408, 214940439360, 212861633536, 210777775936, 208688866560, 206594905408,
  204495892480, 202391827776, 200282711296, 198168543040, 196049323008, 193925051200, 191795727616, 189661352256, 187521925120, 185377446208,
  183227915520, 181073333056, 178913698816, 176749012800, 174579275008, 172404485440, 170224644096, 168039750976, 165849806080, 163654809408,
  161454760960, 159249660736, 157039508736, 154824304960, 152604049408, 150378742080, 148148382976, 145912972096, 143672509440, 141426995008,
  139176428800, 136920810816, 134660141056, 132394419520, 130123646208, 127847821120, 125566944256, 123281015616, 120990035200, 118694003008,
  116392919040, 114086783296, 111775595776, 109459356480, 107138065408, 104811722560, 102480327936, 100143881536, 97802383360, 95455833408,
  93104231680, 90747578176, 88385872896, 86019115840, 83647307008, 81270446400, 78888534016, 76501569856, 74109553920, 71712486208,
  69310366720, 66903195456, 64490972416, 62073697600, 59651371008, 57223992640, 54791562496, 52354080576, 49911546880, 47463961408,
  45011324160, 42553635136, 40090894336, 37623101760, 35150257408, 32672361280, 30189413376, 27701413696, 25208362240, 22710259008,
  20207104000, 17698897216, 15185638656, 12667328320, 10143966208, 7615552320, 5082086656, 2543569216, 0]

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
[0, 362836837, 724954169, 1086351996, 1447030318, 1806989135, 2166228447, 2524748253, 2882548554, 3239629350,
  3595990641, 3951632427, 4306554708, 4660757484, 5014240755, 5367004521, 5719048782, 6070373538, 6420978789, 6770864535,
  7120030776, 7468477512, 7816204743, 8163212469, 8509500690, 8855069406, 9199918617, 9544048323, 9887458524, 10230149220,
  10572120411, 10913372097, 11253904278, 11593716954, 11932810125, 12271183791, 12608837952, 12945772608, 13281987760, 13617483407,
  13952259549, 14286316186, 14619653318, 14952270945, 15284169067, 15615347684, 15945806796, 16275546403, 16604566506, 16932867104,
  17260448197, 17587309785, 17913451868, 18238874446, 18563577519, 18887561087, 19210825150, 19533369708, 19855194761, 20176300309,
  20496686352, 20816352890, 21135299923, 21453527451, 21771035474, 22087823992, 22403893005, 22719242513, 23033872516, 23347783013,
  23660974005, 23973445492, 24285197474, 24596229951, 24906542923, 25216136389, 25525010350, 25833164806, 26140599757, 26447315202,
  26753311142, 27058587577, 27363144506, 27666981930, 27970099848, 28272498261, 28574177169, 28875136571, 29175376468, 29474896859,
  29773697745, 30071779125, 30369141000, 30665783369, 30961706233, 31256909591, 31551393444, 31845157791, 32138202633, 32430527969,
  32722133800, 33013020125, 33303186945, 33592634259, 33881362068, 34169370372, 34456659170, 34743228463, 35029078250, 35314208532,
  35598619308, 35882310579, 36165282345, 36447534605, 36729067360, 37009880610, 37289974355, 37569348595, 37848003329, 38125938558,
  38403154282, 38679650501, 38955427215, 39230484424, 39504822128, 39778440327, 40051339022, 40323518212, 40594977897, 40865718077,
  41135738753, 41405039924, 41673621590, 41941483752, 42208626409, 42475049562, 42740753211, 43005737355, 43270001995, 43533547131,
  43796372762, 44058478889, 44319865512, 44580532631, 44840480245, 45099708355, 45358216961, 45616006063, 45873075661, 46129425755,
  46385056345, 46639967431, 46894159013, 47147631091, 47400383665, 47652416734, 47903730299, 48154324360, 48404198917, 48653353970,
  48901789519, 49149505564, 49396502104, 49642779140, 49888336672, 50133174699, 50377293222, 50620692240, 50863371754, 51105331763,
  51346572267, 51587093266, 51826894760, 52065976750, 52304339234, 52541982213, 52778905687, 53015109656, 53250594119, 53485359077,
  53719404529, 53952730476, 54185336917, 54417223852, 54648391281, 54878839204, 55108567621, 55337576532, 55565865936, 55793435834,
  56020286225, 56246417110, 56471828488, 56696520359, 56920492723, 57143745580, 57366278930, 57588092773, 57809187109, 58029561938,
  58249217259, 58468153073, 58686369380, 58903866179, 59120643471, 59336701255, 59552039532, 59766658301, 59980557563, 60193737317,
  60406197564, 60617938303, 60828959535, 61039261259, 61248843476, 61457706186, 61665849389, 61873273084, 62079977272, 62285961954,
  62491227129, 62695772797, 62899598959, 63102705614, 63305092763, 63506760406, 63707708543, 63907937175, 64107446301, 64306235922,
  64504306038, 64701656649, 64898287756, 65094199358, 65289391456, 65483864051, 65677617142, 65870650730, 66062964815, 66254559397,
  66445434477, 66635590055, 66825026131, 67013742705, 67201739778, 67389017349, 67575575420, 67761413990, 67946533059, 68130932628,
  68314612697, 68497573266, 68679814335, 68861335905, 69042137975, 69222220546, 69401583618, 69580227190, 69758151263, 69935355837,
  70111840912, 70287606488, 70462652565, 70636979143, 70810586222, 70983473801, 71155641881, 71327090461, 71497819541, 71667829121,
  71837119201, 72005689781, 72173540860, 72340672438, 72507084515, 72672777090, 72837750163, 73002003734, 73165537802, 73328352367,
  73490447428, 73651822985, 73812479037, 73972415584, 74131632626, 74290130162, 74447908191, 74604966713, 74761305728, 74916925234,
  75071825232, 75226005720, 75379466699, 75532208167, 75684230124, 75835532570, 75986115504, 76135978925, 76285122833, 76433547227,
  76581252107, 76728237473, 76874503324, 77020049659, 77164876478, 77308983781, 77452371567, 77595039836, 77736988587, 77878217821,
  78018727536, 78158517733, 78297588412, 78435939572, 78573571213, 78710483336, 78846675940, 78982149025, 79116902591, 79250936639,
  79384251168, 79516846179, 79648721672, 79779877647, 79910314105, 80040031046, 80169028470, 80297306378, 80424864771, 80551703649,
  80677823013, 80803222864, 80927903203, 81051864030, 81175105347, 81297627154, 81419429452, 81540512243, 81660875527, 81780519306,
  81899443581, 82017648353, 82135133624, 82251899395, 82367945667, 82483272442, 82597879721, 82711767506, 82824935798, 82937384599,
  83049113911, 83160123734, 83270414071, 83379984923, 83488836291, 83596968177, 83704380583, 83811073510, 83917046959, 84022300932,
  84126835430, 84230650454, 84333746006, 84436122086, 84537778695, 84638715834, 84738933504, 84838431705, 84937210437, 85035269701,
  85132609497, 85229229825, 85325130684, 85420312074, 85514773994, 85608516444, 85701539423, 85793842929, 85885426962, 85976291519,
  86066436600, 86155862202, 86244568324, 86332554963, 86419822118, 86506369786, 86592197965, 86677306652, 86761695844, 86845365539,
  86928315734, 87010546426, 87092057612, 87172849288, 87252921452, 87332274101, 87410907231, 87488820839, 87566014921, 87642489475,
  87718244497, 87793279984, 87867595932, 87941192339, 88014069201, 88086226515, 88157664278, 88228382487, 88298381139, 88367660231,
  88436219761, 88504059726, 88571180124, 88637580952, 88703262209, 88768223892, 88832465999, 88895988529, 88958791481, 89020874853,
  89082238645, 89142882855, 89202807483, 89262012529, 89320497992, 89378263873, 89435310172, 89491636890, 89547244027, 89602131585,
  89656299565, 89709747969, 89762476799, 89814486057, 89865775746, 89916345869, 89966196428, 90015327428, 90063738871, 90111430762,
  90158403105, 90204655904, 90250189165, 90295002892, 90339097090, 90382471765, 90425126923, 90467062570, 90508278712, 90548775356,
  90588552509, 90627610177, 90665948367, 90703567087, 90740466344, 90776646146, 90812106500, 90846847414, 90880868897, 90914170956,
  90946753599, 90978616834, 91009760670, 91040185114, 91069890175, 91098875860, 91127142177, 91154689135, 91181516740, 91207625000,
  91233013922, 91257683513, 91281633780, 91304864729, 91327376366, 91349168696, 91370241724, 91390595454, 91410229890, 91429145035,
  91447340892, 91464817462, 91481574746, 91497612745, 91512931457, 91527530880, 91541411010, 91554571844, 91567013376, 91578735598,
  91589738502, 91600022077, 91609586312, 91618431193, 91626556705, 91633962831, 91640649554, 91646616855, 91651864715, 91656393113,
  91660202029, 91663291441, 91665661327, 91667311665, 91668242433, 91668453608, 91667945168, 91666717091, 91664769354, 91662101935,
  91658714813, 91654607967, 91649781376, 91644235020, 91637968879, 91630982936, 91623277172, 91614851570, 91605706115, 91595840791,
  91585255584, 91573950482, 91561925472, 91549180544, 91535715688, 91521530896, 91506626161, 91491001477, 91474656840, 91457592247,
  91439807696, 91421303187, 91402078720, 91382134299, 91361469927, 91340085610, 91317981355, 91295157171, 91271613068, 91247349058,
  91222365154, 91196661371, 91170237724, 91143094232, 91115230913, 91086647788, 91057344879, 91027322209, 90996579802, 90965117685,
  90932935884, 90900034428, 90866413346, 90832072669, 90797012429, 90761232658, 90724733389, 90687514657, 90649576497, 90610918946,
  90571542040, 90531445817, 90490630315, 90449095572, 90406841628, 90363868521, 90320176292, 90275764980, 90230634625, 90184785267,
  90138216946, 90090929702, 90042923574, 89994198601, 89944754821, 89894592272, 89843710991, 89792111015, 89739792378, 89686755115,
  89632999258, 89578524840, 89523331890, 89467420436, 89410790505, 89353442122, 89295375309, 89236590086, 89177086470, 89116864477,
  89055924119, 88994265405, 88931888342, 88868792931, 88804979172, 88740447060, 88675196586, 88609227736, 88542540493, 88475134834,
  88407010732, 88338168153, 88268607058, 88198327403, 88127329137, 88055612202, 87983176533, 87910022057, 87836148695, 87761556359,
  87686244951, 87610214366, 87533464487, 87455995188, 87377806332, 87298897770, 87219269340, 87138920868, 87057852165, 86976063028,
  86893553236, 86810322550, 86726370750, 86641697635, 86556303020, 86470186736, 86383348631, 86295788568, 86207506431, 86118502115,
  86028775529, 85938326597, 85847155257, 85755261460, 85662645171, 85569306368, 85475245041, 85380461191, 85284954833, 85188725991,
  85091774702, 84994101012, 84895704978, 84796586667, 84696746154, 84596183524, 84494898871, 84392892298, 84290163913, 84186713835,
  84082542188, 83977649104, 83872034721, 83765699184, 83658642644, 83550865256, 83442367181, 83333148585, 83223209638, 83112550514,
  83001171392, 82889072453, 82776253886, 82662715894, 82548458679, 82433482447, 82317787403, 82201373753, 82084241703, 81966391459,
  81847823227, 81728537216, 81608533634, 81487812687, 81366374578, 81244219508, 81121347675, 80997759273, 80873454494, 80748433526,
  80622696551, 80496243747, 80369075288, 80241191342, 80112592071, 79983277631, 79853248172, 79722503840, 79591044774, 79458871106,
  79325982957, 79192380442, 79058063664, 78923032719, 78787287691, 78650828655, 78513655674, 78375768799, 78237168070, 78097853515,
  77957825148, 77817082970, 77675626969, 77533457119, 77390573378, 77246975688, 77102663974, 76957638145, 76811898092, 76665443688,
  76518274788, 76370391225, 76221792813, 76072479345, 75922450592, 75771706303, 75620246202, 75468069988, 75315177337, 75161567896,
  75007241285, 74852197097, 74696434893, 74539954206, 74382754535, 74224835346, 74066196070, 73906836101, 73746754794, 73585951465,
  73424425387, 73262175788, 73099201852, 72935502713, 72771077454, 72605925104, 72440044635, 72273434957, 72106094917, 71938023292,
  71769218787, 71599680027, 71429405552, 71258393812, 71086643155, 70914151820, 70740917926, 70566939456, 70392214240, 70216739934,
  70040513983, 69863538511, 69685815685, 69507347553, 69328136001, 69148182963, 68967490334, 68786060693, 68603895258, 68420995856,
  68237364276, 68053002270, 67867911553, 67682093802, 67495550658, 67308283723, 67120294516, 66931584566, 66742155363, 66552008359,
  66361144969, 66169566570, 65977274453, 65784269919, 65590554230, 65396128610, 65200994245, 65005152232, 64808603679, 64611349655,
  64413391191, 64214729276, 64015364861, 63815298856, 63614532132, 63413065465, 63210899645, 63008035421, 62804473500, 62600214548,
  62395259189, 62189608679, 61983264792, 61776227893, 61568498417, 61360076641, 61150962796, 60941157188, 60730659958, 60519471201,
  60307591698, 60095021443, 59881760386, 59667808426, 59453165415, 59237831155, 59021805398, 58805087978, 58587678543, 58369576691,
  58150781965, 57931293994, 57711112211, 57490235994, 57268664809, 57046397917, 56823434965, 56599775242, 56375417824, 56150361725,
  55924605896, 55698149223, 55470990686, 55243129034, 55014562948, 54785291037, 54555311837, 54324623983, 54093225859, 53861115769,
  53628291938, 53394752770, 53160496459, 52925520708, 52689823551, 52453402832, 52216256128, 51978381233, 51739775494, 51500436552,
  51260361494, 51019547592, 50777991917, 50535691404, 50292642887, 50048843040, 49804288364, 49558975244, 49312899910, 49066058432,
  48818446729, 48570060501, 48320895452, 48070946892, 47820209923, 47568679426, 47316350047, 47063216180, 46809271954, 46554511210,
  46298927487, 46042513993, 45785263670, 45527168961, 45268221893, 45008414037, 44747736465, 44486179697, 44223733644, 43960387537,
  43696129879, 43430948252, 43164829250, 42897758322, 42629719571, 42360695511, 42090666701, 41819611297, 41547504388, 41274316278,
  41000652519, 40726521035, 40451908445, 40176795766, 39901190939, 39625091084, 39348586895, 39071504073, 38793922903, 38515840374,
  38237253432, 37958158983, 37678553888, 37398434966, 37117798990, 36836636786, 36554950940, 36272738085, 35989994803, 35706717628,
  35422903039, 35138541275, 34853634907, 34568180255, 34282173593, 33995611113, 33708482493, 33420790292, 33132530546, 32843699199,
  32554292143, 32264305203, 31973734135, 31682574624, 31390815355, 31098458801, 30805500424, 30511935606, 30217759646, 29922967763,
  29627642863, 29331853324, 29035417807, 28738345925, 28440617399, 28142226729, 27843183702, 27543467230, 27243071519, 26942085686,
  26640408539, 26338033897, 26034955484, 25731166863, 25426661478, 25121432651, 24815490680, 24508811403, 24201387698, 23893212249,
  23584295610, 23274612102, 22964153934, 22652931815, 22340918807, 22028164103, 21714620844, 21400260774, 21085074888, 20769053909,
  20452188340, 20134489291, 19815925850, 19496487737, 19176164410, 18854944990, 18532840787, 18209817788, 17885864137, 17560967645,
  17235150054, 16908382213, 16580598740, 16251840184, 15922080071, 15591281287, 15259469692, 14926585125, 14592663010, 14257628951,
  13921504150, 13584259815, 13245875123, 12906334165, 12565612667, 12223685151, 11880532721, 11536131742, 11190457714, 10843486913,
  10495187029, 10145554024, 9794532568, 9442090832, 9088195258, 8732810112, 8375897199, 8017416739, 7657325178, 7295577090,
  6932123136, 6566921869, 6199901427, 5831000010, 5460150590, 5087279646, 4712306488, 4335142690, 3955689691, 3573841931,
  3189468315, 2802427879, 2412558519, 2019670651, 1623541753, 1223900165, 820414108, 412663117, 0]

private def eVec130 : List Nat :=
[0, 3819142, 7635013, 11447579, 15256805, 19062657, 22865098, 26664095, 30459613, 34251618,
  38040075, 41824949, 45606207, 49383814, 53157736, 56927938, 60694386, 64457048, 68215887, 71970872,
  75721967, 79469140, 83212356, 86951581, 90686783, 94417928, 98144982, 101867912, 105586684, 109301266,
  113011625, 116717727, 120419539, 124117028, 127810162, 131498908, 135183232, 138863103, 142538488, 146209354,
  149875669, 153537400, 157194516, 160846983, 164494771, 168137846, 171776177, 175409731, 179038478, 182662385,
  186281421, 189895553, 193504751, 197108983, 200708217, 204302423, 207891569, 211475623, 215054555, 218628334,
  222196928, 225760308, 229318441, 232871298, 236418848, 239961060, 243497904, 247029349, 250555365, 254075922,
  257590990, 261100539, 264604538, 268102958, 271595769, 275082941, 278564444, 282040250, 285510327, 288974648,
  292433183, 295885901, 299332775, 302773776, 306208873, 309638038, 313061243, 316478458, 319889655, 323294805,
  326693880, 330086852, 333473691, 336854370, 340228861, 343597135, 346959164, 350314921, 353664378, 357007507,
  360344280, 363674670, 366998649, 370316189, 373627265, 376931847, 380229910, 383521426, 386806367, 390084708,
  393356422, 396621481, 399879860, 403131531, 406376468, 409614645, 412846035, 416070613, 419288352, 422499227,
  425703210, 428900278, 432090403, 435273561, 438449725, 441618870, 444780972, 447936004, 451083941, 454224759,
  457358432, 460484936, 463604245, 466716335, 469821182, 472918760, 476009046, 479092015, 482167642, 485235904,
  488296776, 491350235, 494396257, 497434817, 500465893, 503489460, 506505495, 509513975, 512514876, 515508175,
  518493850, 521471876, 524442231, 527404892, 530359837, 533307042, 536246486, 539178145, 542101998, 545018021,
  547926194, 550826493, 553718898, 556603385, 559479934, 562348522, 565209128, 568061730, 570906307, 573742838,
  576571302, 579391677, 582203942, 585008077, 587804060, 590591871, 593371490, 596142895, 598906067, 601660985,
  604407629, 607145978, 609876013, 612597714, 615311061, 618016034, 620712613, 623400780, 626080514, 628751797,
  631414608, 634068930, 636714742, 639352027, 641980764, 644600936, 647212524, 649815509, 652409873, 654995597,
  657572664, 660141054, 662700751, 665251736, 667793992, 670327500, 672852243, 675368204, 677875365, 680373708,
  682863218, 685343875, 687815665, 690278568, 692732570, 695177653, 697613800, 700040995, 702459221, 704868463,
  707268704, 709659928, 712042119, 714415262, 716779339, 719134337, 721480238, 723817028, 726144691, 728463213,
  730772577, 733072769, 735363774, 737645577, 739918163, 742181517, 744435626, 746680475, 748916048, 751142333,
  753359315, 755566980, 757765314, 759954303, 762133933, 764304191, 766465064, 768616538, 770758599, 772891235,
  775014432, 777128178, 779232460, 781327264, 783412578, 785488390, 787554687, 789611456, 791658687, 793696365,
  795724480, 797743019, 799751971, 801751324, 803741065, 805721185, 807691671, 809652511, 811603696, 813545213,
  815477052, 817399201, 819311651, 821214390, 823107407, 824990693, 826864237, 828728028, 830582057, 832426313,
  834260787, 836085468, 837900347, 839705415, 841500661, 843286077, 845061652, 846827379, 848583247, 850329248,
  852065372, 853791612, 855507958, 857214402, 858910935, 860597548, 862274235, 863940986, 865597794, 867244649,
  868881546, 870508475, 872125430, 873732403, 875329386, 876916371, 878493353, 880060323, 881617275, 883164202,
  884701096, 886227952, 887744763, 889251522, 890748223, 892234859, 893711425, 895177914, 896634321, 898080639,
  899516863, 900942988, 902359007, 903764915, 905160707, 906546378, 907921922, 909287335, 910642612, 911987747,
  913322737, 914647576, 915962260, 917266785, 918561146, 919845340, 921119362, 922383208, 923636874, 924880357,
  926113653, 927336758, 928549669, 929752383, 930944896, 932127205, 933299308, 934461201, 935612881, 936754345,
  937885592, 939006619, 940117422, 941218000, 942308351, 943388473, 944458363, 945518019, 946567440, 947606625,
  948635571, 949654277, 950662741, 951660963, 952648941, 953626674, 954594161, 955551401, 956498394, 957435138,
  958361633, 959277879, 960183875, 961079622, 961965118, 962840364, 963705359, 964560104, 965404600, 966238846,
  967062843, 967876591, 968680091, 969473344, 970256350, 971029111, 971791627, 972543900, 973285931, 974017721,
  974739272, 975450584, 976151661, 976842503, 977523112, 978193491, 978853641, 979503564, 980143263, 980772739,
  981391996, 982001036, 982599862, 983188476, 983766880, 984335079, 984893075, 985440870, 985978469, 986505875,
  987023091, 987530120, 988026967, 988513634, 988990126, 989456447, 989912600, 990358590, 990794420, 991220096,
  991635622, 992041001, 992436240, 992821341, 993196311, 993561154, 993915874, 994260478, 994594970, 994919356,
  995233640, 995537829, 995831928, 996115942, 996389878, 996653741, 996907537, 997151272, 997384952, 997608584,
  997822173, 998025727, 998219251, 998402753, 998576239, 998739716, 998893190, 999036670, 999170161, 999293670,
  999407206, 999510776, 999604387, 999688046, 999761761, 999825540, 999879391, 999923321, 999957339, 999981453,
  999995670, 1000000000, 999994450, 999979029, 999953745, 999918607, 999873624, 999818805, 999754158, 999679692,
  999595417, 999501341, 999397474, 999283825, 999160404, 999027220, 998884282, 998731601, 998569186, 998397046,
  998215192, 998023635, 997822382, 997611446, 997390836, 997160563, 996920637, 996671068, 996411867, 996143045,
  995864613, 995576581, 995278960, 994971761, 994654995, 994328674, 993992808, 993647409, 993292488, 992928057,
  992554128, 992170711, 991777819, 991375464, 990963657, 990542410, 990111735, 989671646, 989222153, 988763269,
  988295006, 987817378, 987330396, 986834074, 986328424, 985813458, 985289190, 984755634, 984212801, 983660705,
  983099360, 982528778, 981948973, 981359960, 980761750, 980154359, 979537800, 978912086, 978277232, 977633252,
  976980159, 976317969, 975646695, 974966352, 974276954, 973578516, 972871052, 972154577, 971429106, 970694654,
  969951236, 969198866, 968437560, 967667334, 966888201, 966100179, 965303281, 964497524, 963682924, 962859495,
  962027254, 961186216, 960336398, 959477815, 958610483, 957734419, 956849638, 955956157, 955053993, 954143161,
  953223678, 952295561, 951358827, 950413491, 949459571, 948497083, 947526045, 946546473, 945558385, 944561797,
  943556726, 942543191, 941521207, 940490793, 939451966, 938404743, 937349142, 936285181, 935212876, 934132246,
  933043309, 931946082, 930840583, 929726830, 928604842, 927474635, 926336229, 925189641, 924034890, 922871993,
  921700970, 920521838, 919334616, 918139323, 916935976, 915724594, 914505197, 913277802, 912042428, 910799095,
  909547820, 908288622, 907021522, 905746536, 904463685, 903172987, 901874462, 900568127, 899254003, 897932109,
  896602464, 895265086, 893919996, 892567212, 891206754, 889838641, 888462893, 887079529, 885688568, 884290030,
  882883934, 881470300, 880049148, 878620497, 877184368, 875740780, 874289753, 872831309, 871365467, 869892249,
  868411674, 866923764, 865428540, 863926022, 862416233, 860899192, 859374923, 857843445, 856304782, 854758953,
  853205982, 851645890, 850078699, 848504432, 846923109, 845334754, 843739388, 842137034, 840527715, 838911452,
  837288269, 835658188, 834021232, 832377424, 830726785, 829069340, 827405110, 825734120, 824056391, 822371948,
  820680813, 818983008, 817278559, 815567487, 813849815, 812125568, 810394768, 808657439, 806913605, 805163287,
  803406511, 801643299, 799873675, 798097663, 796315285, 794526566, 792731528, 790930196, 789122594, 787308743,
  785488669, 783662395, 781829944, 779991341, 778146607, 776295768, 774438847, 772575867, 770706852, 768831826,
  766950811, 765063833, 763170914, 761272077, 759367347, 757456747, 755540301, 753618031, 751689962, 749756116,
  747816519, 745871191, 743920159, 741963443, 740001069, 738033059, 736059437, 734080226, 732095449, 730105130,
  728109291, 726107957, 724101149, 722088892, 720071208, 718048120, 716019652, 713985826, 711946665, 709902193,
  707852432, 705797405, 703737134, 701671644, 699600955, 697525092, 695444076, 693357931, 691266678, 689170341,
  687068942, 684962503, 682851046, 680734595, 678613171, 676486796, 674355493, 672219284, 670078191, 667932236,
  665781441, 663625828, 661465418, 659300235, 657130299, 654955632, 652776256, 650592193, 648403464, 646210091,
  644012094, 641809511, 639602375, 637390722, 635174588, 632954005, 630729009, 628499633, 626265911, 624027877,
  621785563, 619539003, 617288230, 615033275, 612774171, 610510949, 608243642, 605972281, 603696897, 601417521,
  599134184, 596846915, 594555746, 592260707, 589961827, 587659135, 585352662, 583042436, 580728485, 578410840,
  576089527, 573764576, 571436014, 569103869, 566768168, 564428940, 562086211, 559740008, 557390357, 555037286,
  552680820, 550320986, 547957810, 545591317, 543221533, 540848482, 538472192, 536092685, 533709987, 531324123,
  528935117, 526542992, 524147774, 521749485, 519348150, 516943792, 514536434, 512126099, 509712810, 507296590,
  504877461, 502455446, 500030566, 497602845, 495172304, 492738964, 490302847, 487863974, 485422367, 482978047,
  480531034, 478081350, 475629014, 473174047, 470716470, 468256302, 465793564, 463328275, 460860454, 458390122,
  455917298, 453442000, 450964248, 448484060, 446001456, 443516455, 441029073, 438539330, 436047244, 433552833,
  431056115, 428557108, 426055828, 423552294, 421046524, 418538533, 416028340, 413515961, 411001413, 408484712,
  405965876, 403444921, 400921862, 398396717, 395869501, 393340230, 390808920, 388275587, 385740246, 383202913,
  380663602, 378122330, 375579111, 373033961, 370486893, 367937924, 365387066, 362834336, 360279747, 357723314,
  355165051, 352604972, 350043091, 347479422, 344913978, 342346773, 339777821, 337207136, 334634730, 332060617,
  329486504, 326912391, 324338278, 321764165, 319190052, 316615939, 314041826, 311467713, 308893600, 306319487,
  303745374, 301171261, 298597148, 296023035, 293448922, 290874809, 288300696, 285726583, 283152470, 280578357,
  278004244, 275430131, 272856018, 270281905, 267707792, 265133679, 262559566, 259985453, 257411340, 254837227,
  252263114, 249689001, 247114888, 244540775, 241966662, 239392549, 236818436, 234244323, 231670210, 229096097,
  226521984, 223947871, 221373758, 218799645, 216225532, 213651419, 211077306, 208503193, 205929080, 203354967,
  200780854, 198206741, 195632628, 193058515, 190484402, 187910289, 185336176, 182762063, 180187950, 177613837,
  175039724, 172465611, 169891498, 167317385, 164743272, 162169159, 159595046, 157020933, 154446820, 151872707,
  149298594, 146724481, 144150368, 141576255, 139002142, 136428029, 133853916, 131279803, 128705690, 126131577,
  123557464, 120983351, 118409238, 115835125, 113261012, 110686899, 108112786, 105538673, 102964560, 100390446,
  97816332, 95242218, 92668104, 90093990, 87519876, 84945762, 82371648, 79797534, 77223420, 74649306,
  72075192, 69501078, 66926964, 64352850, 61778736, 59204622, 56630508, 54056394, 51482280, 48908166,
  46334052, 43759938, 41185824, 38611710, 36037596, 33463482, 30889368, 28315254, 25741140, 23167026,
  20592912, 18018798, 15444684, 12870570, 10296456, 7722342, 5148228, 2574114, 0]

private def u130 : List Nat :=
[0, 362836838, 724954170, 1086351997, 1447030319, 1806989136, 2166228448, 2524748254, 2882548555, 3239629351,
  3595990642, 3951632428, 4306554709, 4660757485, 5014240756, 5367004522, 5719048784, 6070373540, 6420978791, 6770864537,
  7120030778, 7468477514, 7816204745, 8163212471, 8509500692, 8855069408, 9199918619, 9544048325, 9887458526, 10230149222,
  10572120413, 10913372099, 11253904281, 11593716957, 11932810128, 12271183794, 12608837955, 12945772611, 13281987763, 13617483410,
  13952259552, 14286316189, 14619653321, 14952270948, 15284169070, 15615347687, 15945806799, 16275546406, 16604566510, 16932867108,
  17260448201, 17587309789, 17913451872, 18238874450, 18563577523, 18887561091, 19210825154, 19533369712, 19855194765, 20176300313,
  20496686356, 20816352894, 21135299927, 21453527455, 21771035479, 22087823997, 22403893010, 22719242518, 23033872521, 23347783018,
  23660974010, 23973445497, 24285197479, 24596229956, 24906542928, 25216136394, 25525010355, 25833164811, 26140599762, 26447315207,
  26753311147, 27058587583, 27363144512, 27666981936, 27970099854, 28272498267, 28574177175, 28875136577, 29175376474, 29474896865,
  29773697751, 30071779131, 30369141006, 30665783375, 30961706239, 31256909597, 31551393450, 31845157797, 32138202640, 32430527976,
  32722133807, 33013020132, 33303186952, 33592634266, 33881362075, 34169370379, 34456659177, 34743228470, 35029078257, 35314208539,
  35598619315, 35882310586, 36165282352, 36447534612, 36729067367, 37009880617, 37289974363, 37569348603, 37848003337, 38125938566,
  38403154290, 38679650509, 38955427223, 39230484432, 39504822136, 39778440335, 40051339030, 40323518220, 40594977905, 40865718085,
  41135738761, 41405039932, 41673621598, 41941483760, 42208626417, 42475049571, 42740753220, 43005737364, 43270002004, 43533547140,
  43796372771, 44058478898, 44319865521, 44580532640, 44840480254, 45099708364, 45358216970, 45616006072, 45873075670, 46129425764,
  46385056354, 46639967440, 46894159022, 47147631100, 47400383675, 47652416744, 47903730309, 48154324370, 48404198927, 48653353980,
  48901789529, 49149505574, 49396502114, 49642779150, 49888336682, 50133174709, 50377293232, 50620692250, 50863371764, 51105331773,
  51346572277, 51587093276, 51826894770, 52065976760, 52304339244, 52541982224, 52778905698, 53015109667, 53250594130, 53485359088,
  53719404540, 53952730487, 54185336928, 54417223863, 54648391292, 54878839215, 55108567632, 55337576543, 55565865947, 55793435845,
  56020286236, 56246417121, 56471828499, 56696520370, 56920492734, 57143745591, 57366278942, 57588092785, 57809187121, 58029561950,
  58249217271, 58468153085, 58686369392, 58903866191, 59120643483, 59336701267, 59552039544, 59766658313, 59980557575, 60193737329,
  60406197576, 60617938315, 60828959547, 61039261271, 61248843488, 61457706198, 61665849401, 61873273096, 62079977284, 62285961966,
  62491227142, 62695772810, 62899598972, 63102705627, 63305092776, 63506760419, 63707708556, 63907937188, 64107446314, 64306235935,
  64504306051, 64701656662, 64898287769, 65094199371, 65289391469, 65483864064, 65677617155, 65870650743, 66062964828, 66254559410,
  66445434490, 66635590068, 66825026144, 67013742718, 67201739791, 67389017362, 67575575434, 67761414004, 67946533073, 68130932642,
  68314612711, 68497573280, 68679814349, 68861335919, 69042137989, 69222220560, 69401583632, 69580227204, 69758151277, 69935355851,
  70111840926, 70287606502, 70462652579, 70636979157, 70810586236, 70983473815, 71155641895, 71327090475, 71497819555, 71667829135,
  71837119215, 72005689795, 72173540874, 72340672452, 72507084529, 72672777105, 72837750178, 73002003749, 73165537817, 73328352382,
  73490447443, 73651823000, 73812479052, 73972415599, 74131632641, 74290130177, 74447908206, 74604966728, 74761305743, 74916925249,
  75071825247, 75226005735, 75379466714, 75532208182, 75684230139, 75835532585, 75986115519, 76135978940, 76285122848, 76433547242,
  76581252122, 76728237488, 76874503339, 77020049674, 77164876493, 77308983796, 77452371582, 77595039851, 77736988602, 77878217837,
  78018727552, 78158517749, 78297588428, 78435939588, 78573571229, 78710483352, 78846675956, 78982149041, 79116902607, 79250936655,
  79384251184, 79516846195, 79648721688, 79779877663, 79910314121, 80040031062, 80169028486, 80297306394, 80424864787, 80551703665,
  80677823029, 80803222880, 80927903219, 81051864046, 81175105363, 81297627170, 81419429468, 81540512259, 81660875543, 81780519322,
  81899443597, 82017648369, 82135133640, 82251899411, 82367945683, 82483272458, 82597879737, 82711767522, 82824935814, 82937384615,
  83049113927, 83160123750, 83270414087, 83379984940, 83488836308, 83596968194, 83704380600, 83811073527, 83917046976, 84022300949,
  84126835447, 84230650471, 84333746023, 84436122103, 84537778712, 84638715851, 84738933521, 84838431722, 84937210454, 85035269718,
  85132609514, 85229229842, 85325130701, 85420312091, 85514774011, 85608516461, 85701539440, 85793842946, 85885426979, 85976291536,
  86066436617, 86155862219, 86244568341, 86332554980, 86419822135, 86506369803, 86592197982, 86677306669, 86761695861, 86845365556,
  86928315751, 87010546443, 87092057629, 87172849305, 87252921469, 87332274118, 87410907248, 87488820856, 87566014938, 87642489492,
  87718244514, 87793280001, 87867595949, 87941192356, 88014069218, 88086226532, 88157664295, 88228382504, 88298381156, 88367660248,
  88436219778, 88504059743, 88571180141, 88637580969, 88703262226, 88768223909, 88832466016, 88895988546, 88958791498, 89020874870,
  89082238662, 89142882872, 89202807500, 89262012546, 89320498009, 89378263890, 89435310189, 89491636907, 89547244044, 89602131602,
  89656299582, 89709747986, 89762476816, 89814486074, 89865775763, 89916345886, 89966196445, 90015327445, 90063738888, 90111430779,
  90158403122, 90204655921, 90250189182, 90295002909, 90339097107, 90382471782, 90425126940, 90467062587, 90508278729, 90548775373,
  90588552526, 90627610194, 90665948384, 90703567104, 90740466361, 90776646163, 90812106517, 90846847431, 90880868914, 90914170973,
  90946753616, 90978616851, 91009760687, 91040185131, 91069890192, 91098875877, 91127142194, 91154689152, 91181516757, 91207625017,
  91233013939, 91257683530, 91281633797, 91304864746, 91327376383, 91349168713, 91370241741, 91390595471, 91410229907, 91429145052,
  91447340909, 91464817479, 91481574763, 91497612762, 91512931474, 91527530897, 91541411027, 91554571861, 91567013393, 91578735615,
  91589738519, 91600022094, 91609586329, 91618431210, 91626556722, 91633962848, 91640649571, 91646616872, 91651864732, 91656393130,
  91660202046, 91663291458, 91665661344, 91667311682, 91668242450, 91668453625, 91667945185, 91666717108, 91664769371, 91662101952,
  91658714830, 91654607984, 91649781393, 91644235037, 91637968896, 91630982953, 91623277189, 91614851587, 91605706132, 91595840808,
  91585255601, 91573950499, 91561925489, 91549180561, 91535715705, 91521530913, 91506626178, 91491001494, 91474656857, 91457592264,
  91439807713, 91421303204, 91402078737, 91382134316, 91361469944, 91340085627, 91317981372, 91295157188, 91271613085, 91247349075,
  91222365171, 91196661388, 91170237741, 91143094249, 91115230930, 91086647805, 91057344896, 91027322226, 90996579819, 90965117702,
  90932935901, 90900034445, 90866413363, 90832072686, 90797012446, 90761232675, 90724733406, 90687514674, 90649576514, 90610918963,
  90571542057, 90531445834, 90490630332, 90449095589, 90406841645, 90363868538, 90320176309, 90275764997, 90230634642, 90184785284,
  90138216963, 90090929719, 90042923591, 89994198617, 89944754837, 89894592288, 89843711007, 89792111031, 89739792394, 89686755131,
  89632999274, 89578524856, 89523331906, 89467420452, 89410790521, 89353442138, 89295375325, 89236590102, 89177086486, 89116864493,
  89055924135, 88994265421, 88931888358, 88868792947, 88804979188, 88740447076, 88675196602, 88609227752, 88542540509, 88475134850,
  88407010748, 88338168169, 88268607074, 88198327419, 88127329153, 88055612218, 87983176549, 87910022073, 87836148711, 87761556375,
  87686244967, 87610214382, 87533464503, 87455995204, 87377806348, 87298897786, 87219269356, 87138920884, 87057852181, 86976063044,
  86893553252, 86810322565, 86726370765, 86641697650, 86556303035, 86470186751, 86383348646, 86295788583, 86207506446, 86118502130,
  86028775544, 85938326612, 85847155272, 85755261475, 85662645186, 85569306383, 85475245056, 85380461206, 85284954848, 85188726006,
  85091774717, 84994101027, 84895704993, 84796586682, 84696746169, 84596183539, 84494898886, 84392892313, 84290163928, 84186713850,
  84082542203, 83977649119, 83872034736, 83765699199, 83658642659, 83550865271, 83442367196, 83333148600, 83223209653, 83112550528,
  83001171406, 82889072467, 82776253900, 82662715908, 82548458693, 82433482461, 82317787417, 82201373767, 82084241717, 81966391473,
  81847823241, 81728537230, 81608533648, 81487812701, 81366374592, 81244219522, 81121347689, 80997759287, 80873454508, 80748433540,
  80622696565, 80496243761, 80369075302, 80241191356, 80112592085, 79983277645, 79853248186, 79722503854, 79591044788, 79458871120,
  79325982971, 79192380456, 79058063677, 78923032732, 78787287704, 78650828668, 78513655687, 78375768812, 78237168083, 78097853528,
  77957825161, 77817082983, 77675626982, 77533457132, 77390573391, 77246975701, 77102663987, 76957638158, 76811898105, 76665443701,
  76518274801, 76370391238, 76221792826, 76072479358, 75922450605, 75771706316, 75620246215, 75468070001, 75315177350, 75161567909,
  75007241298, 74852197109, 74696434905, 74539954218, 74382754547, 74224835358, 74066196082, 73906836113, 73746754806, 73585951477,
  73424425399, 73262175800, 73099201864, 72935502725, 72771077466, 72605925116, 72440044647, 72273434969, 72106094929, 71938023304,
  71769218799, 71599680039, 71429405564, 71258393824, 71086643167, 70914151832, 70740917938, 70566939468, 70392214252, 70216739945,
  70040513994, 69863538522, 69685815696, 69507347564, 69328136012, 69148182974, 68967490345, 68786060704, 68603895269, 68420995867,
  68237364287, 68053002281, 67867911564, 67682093813, 67495550669, 67308283734, 67120294527, 66931584577, 66742155374, 66552008370,
  66361144980, 66169566581, 65977274464, 65784269930, 65590554241, 65396128620, 65200994255, 65005152242, 64808603689, 64611349665,
  64413391201, 64214729286, 64015364871, 63815298866, 63614532142, 63413065475, 63210899655, 63008035431, 62804473510, 62600214558,
  62395259199, 62189608689, 61983264802, 61776227903, 61568498427, 61360076651, 61150962806, 60941157198, 60730659968, 60519471211,
  60307591707, 60095021452, 59881760395, 59667808435, 59453165424, 59237831164, 59021805407, 58805087987, 58587678552, 58369576700,
  58150781974, 57931294003, 57711112220, 57490236003, 57268664818, 57046397926, 56823434974, 56599775251, 56375417833, 56150361734,
  55924605905, 55698149232, 55470990695, 55243129043, 55014562957, 54785291045, 54555311845, 54324623991, 54093225867, 53861115777,
  53628291946, 53394752778, 53160496467, 52925520716, 52689823559, 52453402840, 52216256136, 51978381241, 51739775502, 51500436560,
  51260361502, 51019547600, 50777991925, 50535691412, 50292642895, 50048843048, 49804288372, 49558975252, 49312899917, 49066058439,
  48818446736, 48570060508, 48320895459, 48070946899, 47820209930, 47568679433, 47316350054, 47063216187, 46809271961, 46554511217,
  46298927494, 46042514000, 45785263677, 45527168968, 45268221900, 45008414044, 44747736472, 44486179704, 44223733651, 43960387544,
  43696129886, 43430948258, 43164829256, 42897758328, 42629719577, 42360695517, 42090666707, 41819611303, 41547504394, 41274316284,
  41000652525, 40726521041, 40451908451, 40176795772, 39901190945, 39625091090, 39348586901, 39071504079, 38793922909, 38515840380,
  38237253438, 37958158989, 37678553894, 37398434972, 37117798995, 36836636791, 36554950945, 36272738090, 35989994808, 35706717633,
  35422903044, 35138541280, 34853634912, 34568180260, 34282173598, 33995611118, 33708482498, 33420790297, 33132530551, 32843699204,
  32554292148, 32264305208, 31973734140, 31682574629, 31390815360, 31098458806, 30805500429, 30511935610, 30217759650, 29922967767,
  29627642867, 29331853328, 29035417811, 28738345929, 28440617403, 28142226733, 27843183706, 27543467234, 27243071523, 26942085690,
  26640408543, 26338033901, 26034955488, 25731166867, 25426661482, 25121432655, 24815490684, 24508811407, 24201387702, 23893212253,
  23584295613, 23274612105, 22964153937, 22652931818, 22340918810, 22028164106, 21714620847, 21400260777, 21085074891, 20769053912,
  20452188343, 20134489294, 19815925853, 19496487740, 19176164413, 18854944993, 18532840790, 18209817791, 17885864140, 17560967648,
  17235150057, 16908382216, 16580598743, 16251840186, 15922080073, 15591281289, 15259469694, 14926585127, 14592663012, 14257628953,
  13921504152, 13584259817, 13245875125, 12906334167, 12565612669, 12223685153, 11880532723, 11536131744, 11190457716, 10843486915,
  10495187031, 10145554026, 9794532570, 9442090834, 9088195260, 8732810114, 8375897200, 8017416740, 7657325179, 7295577091,
  6932123137, 6566921870, 6199901428, 5831000011, 5460150591, 5087279647, 4712306489, 4335142691, 3955689692, 3573841932,
  3189468316, 2802427880, 2412558520, 2019670652, 1623541754, 1223900166, 820414109, 412663118, 0]

private def c169_out : List Nat :=
[0, 341287609, 681939283, 1021954739, 1361333697, 1700075875, 2038180994, 2375648774, 2712478937, 3048671204,
  3384225299, 3719140944, 4053417864, 4387055784, 4720054430, 5052413527, 5384132803, 5715211985, 6045650801, 6375448981,
  6704606254, 7033122350, 7360997001, 7688229938, 8014820894, 8340769602, 8666075796, 8990739210, 9314759580, 9638136641,
  9960870130, 10282959784, 10604405342, 10925206542, 11245363123, 11564874825, 11883741389, 12201962557, 12519538070, 12836467672,
  13152751105, 13468388114, 13783378444, 14097721840, 14411418049, 14724466817, 15036867892, 15348621022, 15659725956, 15970182443,
  16279990234, 16589149080, 16897658732, 17205518943, 17512729466, 17819290054, 18125200462, 18430460445, 18735069758, 19039028158,
  19342335402, 19644991247, 19946995452, 20248347776, 20549047978, 20849095820, 21148491062, 21447233465, 21745322793, 22042758808,
  22339541274, 22635669955, 22931144617, 23225965025, 23520130946, 23813642147, 24106498395, 24398699459, 24690245108, 24981135111,
  25271369239, 25560947263, 25849868955, 26138134087, 26425742432, 26712693764, 26998987858, 27284624488, 27569603430, 27853924460,
  28137587355, 28420591893, 28702937852, 28984625011, 29265653149, 29546022047, 29825731486, 30104781247, 30383171112, 30660900864,
  30937970287, 31214379165, 31490127283, 31765214426, 32039640380, 32313404931, 32586507868, 32858948978, 33130728049, 33401844872,
  33672299235, 33942090930, 34211219748, 34479685480, 34747487919, 35014626858, 35281102091, 35546913412, 35812060616, 36076543499,
  36340361856, 36603515485, 36866004183, 37127827748, 37388985979, 37649478676, 37909305638, 38168466666, 38426961560, 38684790123,
  38941952157, 39198447465, 39454275851, 39709437119, 39963931073, 40217757519, 40470916263, 40723407112, 40975229873, 41226384353,
  41476870361, 41726687706, 41975836197, 42224315645, 42472125860, 42719266654, 42965737839, 43211539227, 43456670631, 43701131864,
  43944922741, 44188043077, 44430492687, 44672271387, 44913378994, 45153815324, 45393580196, 45632673427, 45871094836, 46108844243,
  46345921468, 46582326331, 46818058653, 47053118256, 47287504962, 47521218594, 47754258975, 47986625929, 48218319281, 48449338855,
  48679684477, 48909355973, 49138353170, 49366675896, 49594323978, 49821297244, 50047595523, 50273218645, 50498166440, 50722438738,
  50946035371, 51168956170, 51391200967, 51612769596, 51833661889, 52053877681, 52273416806, 52492279099, 52710464396, 52927972533,
  53144803346, 53360956673, 53576432352, 53791230221, 54005350119, 54218791885, 54431555359, 54643640382, 54855046795, 55065774440,
  55275823159, 55485192794, 55693883189, 55901894188, 56109225635, 56315877375, 56521849254, 56727141118, 56931752813, 57135684186,
  57338935085, 57541505359, 57743394856, 57944603425, 58145130916, 58344977180, 58544142067, 58742625429, 58940427118, 59137546986,
  59333984887, 59529740674, 59724814201, 59919205323, 60112913895, 60305939772, 60498282811, 60689942869, 60880919802, 61071213469,
  61260823728, 61449750437, 61637993456, 61825552644, 62012427862, 62198618970, 62384125830, 62568948303, 62753086251, 62936539537,
  63119308024, 63301391576, 63482790057, 63663503331, 63843531263, 64022873719, 64201530564, 64379501664, 64556786886, 64733386098,
  64909299166, 65084525958, 65259066343, 65432920189, 65606087365, 65778567741, 65950361186, 66121467570, 66291886764, 66461618639,
  66630663066, 66799019917, 66966689064, 67133670379, 67299963735, 67465569006, 67630486064, 67794714784, 67958255040, 68121106707,
  68283269659, 68444743772, 68605528922, 68765624985, 68925031838, 69083749358, 69241777422, 69399115908, 69555764694, 69711723659,
  69866992682, 70021571642, 70175460419, 70328658893, 70481166945, 70632984456, 70784111308, 70934547382, 71084292561, 71233346728,
  71381709766, 71529381559, 71676361991, 71822650947, 71968248312, 72113153971, 72257367811, 72400889718, 72543719579, 72685857282,
  72827302714, 72968055765, 73108116323, 73247484277, 73386159518, 73524141935, 73661431420, 73798027865, 73933931161, 74069141201,
  74203657878, 74337481085, 74470610716, 74603046666, 74734788830, 74865837104, 74996191383, 75125851565, 75254817546, 75383089224,
  75510666497, 75637549264, 75763737424, 75889230877, 76014029523, 76138133263, 76261541998, 76384255630, 76506274061, 76627597194,
  76748224932, 76868157178, 76987393838, 77105934815, 77223780015, 77340929344, 77457382708, 77573140013, 77688201166, 77802566075,
  77916234648, 78029206793, 78141482418, 78253061433, 78363943748, 78474129272, 78583617915, 78692409588, 78800504202, 78907901668,
  79014601898, 79120604804, 79225910297, 79330518291, 79434428697, 79537641429, 79640156400, 79741973522, 79843092710, 79943513876,
  80043236935, 80142261800, 80240588384, 80338216602, 80435146367, 80531377593, 80626910193, 80721744081, 80815879171, 80909315375,
  81002052606, 81094090778, 81185429802, 81276069590, 81366010054, 81455251105, 81543792653, 81631634608, 81718776881, 81805219380,
  81890962016, 81976004697, 82060347333, 82143989833, 82226932106, 82309174061, 82390715608, 82471556656, 82551697114, 82631136893,
  82709875903, 82787914055, 82865251260, 82941887429, 83017822474, 83093056307, 83167588841, 83241419990, 83314549667, 83386977787,
  83458704266, 83529729019, 83600051964, 83669673017, 83738592097, 83806809122, 83874324012, 83941136688, 84007247071, 84072655083,
  84137360648, 84201363689, 84264664131, 84327261900, 84389156922, 84450349125, 84510838437, 84570624788, 84629708108, 84688088329,
  84745765383, 84802739204, 84859009726, 84914576885, 84969440616, 85023600858, 85077057549, 85129810628, 85181860035, 85233205712,
  85283847601, 85333785645, 85383019788, 85431549975, 85479376152, 85526498265, 85572916263, 85618630093, 85663639705, 85707945048,
  85751546073, 85794442732, 85836634976, 85878122759, 85918906034, 85958984755, 85998358876, 86037028353, 86074993141, 86112253196,
  86148808475, 86184658935, 86219804533, 86254245226, 86287980973, 86321011731, 86353337459, 86384958114, 86415873655, 86446084041,
  86475589229, 86504389178, 86532483846, 86559873190, 86586557168, 86612535736, 86637808851, 86662376469, 86686238546, 86709395036,
  86731845893, 86753591070, 86774630519, 86794964191, 86814592036, 86833514003, 86851730040, 86869240092, 86886044104, 86902142019,
  86917533777, 86932219318, 86946198579, 86959471495, 86972037999, 86983898021, 86995051488, 87005498326, 87015238456, 87024271797,
  87032598264, 87040217769, 87047130221, 87053335523, 87058833576, 87063624275, 87067707510, 87071083168, 87073751128, 87075711265,
  87076963447, 87077507536, 87077343386, 87076470843, 87074889746, 87072599946, 87069601309, 87065893717, 87061477064, 87056351257,
  87050516214, 87043971865, 87036718151, 87028755025, 87020082451, 87010700403, 87000608867, 86989807839, 86978297325, 86966077341,
  86953147913, 86939509077, 86925160878, 86910103370, 86894336618, 86877860693, 86860675677, 86842781660, 86824178741, 86804867027,
  86784846634, 86764117685, 86742680311, 86720534651, 86697680850, 86674119062, 86649849446, 86624872169, 86599187403, 86572795328,
  86545696130, 86517890001, 86489377138, 86460157745, 86430232031, 86399600211, 86368262505, 86336219138, 86303470340, 86270016346,
  86235857397, 86200993738, 86165425616, 86129153283, 86092176996, 86054497015, 86016113603, 85977027028, 85937237561, 85896745475,
  85855551046, 85813654554, 85771056282, 85727756514, 85683755537, 85639053640, 85593651114, 85547548252, 85500745349, 85453242701,
  85405040606, 85356139362, 85306539270, 85256240629, 85205243741, 85153548909, 85101156434, 85048066619, 84994279767, 84939796180,
  84884616160, 84828740008, 84772168026, 84714900514, 84656937774, 84598280114, 84538927838, 84478881250, 84418140651, 84356706339,
  84294578611, 84231757761, 84168244080, 84104037858, 84039139383, 83973548939, 83907266806, 83840293260, 83772628574, 83704273014,
  83635226845, 83565490325, 83495063708, 83423947243, 83352141174, 83279645740, 83206461173, 83132587700, 83058025542, 82982774915,
  82906836030, 82830209090, 82752894291, 82674891822, 82596201864, 82516824590, 82436760166, 82356008748, 82274570484, 82192445513,
  82109633965, 82026135961, 81941951612, 81857081017, 81771524268, 81685281444, 81598352614, 81510737835, 81422437152, 81333450597,
  81243778191, 81153419940, 81062375838, 80970645865, 80878229986, 80785128151, 80691340296, 80596866340, 80501706186, 80405859720,
  80309326810, 80212107306, 80114201040, 80015607824, 79916327449, 79816359686, 79715704286, 79614360974, 79512329454, 79409609405,
  79306200479, 79202102302, 79097314472, 78991836559, 78885668101, 78778808604, 78671257542, 78563014352, 78454078434, 78344449148,
  78234125813, 78123107703, 78011394045, 77898984015, 77785876735, 77672071267, 77557566611, 77442361696, 77326455375, 77209846416,
  77092533490, 76974515159, 76855789852, 76736359447, 76616226165, 76495392376, 76373859876, 76251630441, 76128705799, 76005087683,
  75880777805, 75755777856, 75630089504, 75503714372, 75376654086, 75248910252, 75120484454, 74991378256, 74861593173, 74731130672,
  74599992253, 74468179449, 74335693662, 74202536246, 74068708644, 73934212250, 73799048465, 73663218809, 73526724583, 73389567037,
  73251747428, 73113267051, 72974127119, 72834328825, 72693873340, 72552761814, 72410995373, 72268575154, 72125502272, 71981777787,
  71837402740, 71692378180, 71546705133, 71400384667, 71253417764, 71105805289, 70957548147, 70808647221, 70659103926, 70508918637,
  70358092202, 70206625446, 70054519171, 69901774156, 69748391157, 69594370906, 69439714113, 69284421428, 69128493512, 68971931004,
  68814734518, 68656904644, 68498441948, 68339346933, 68179620117, 68019261991, 67858273022, 67696653652, 67534404258, 67371525231,
  67208016936, 67043879712, 66879113871, 66713719699, 66547697454, 66381047369, 66213769607, 66045864345, 65877331732, 65708171889,
  65538384909, 65367970855, 65196930281, 65025264142, 64852972314, 64680054731, 64506511207, 64332341525, 64157545527, 63982122931,
  63806073423, 63629397216, 63452093926, 63274163132, 63095604380, 62916417180, 62736601005, 62556155294, 62375079548, 62193373129,
  62011035360, 61828065525, 61644462975, 61460226912, 61275356498, 61089850961, 60903709376, 60716931114, 60529515272, 60341460786,
  60152766543, 59963431384, 59773454099, 59582833552, 59391568430, 59199657366, 59007098940, 58813891676, 58620034173, 58425524837,
  58230362013, 58034543983, 57838069169, 57640935830, 57443141847, 57244685354, 57045564339, 56845776582, 56645320030, 56444192285,
  56242391173, 56039914092, 55836758582, 55632922026, 55428401699, 55223194799, 55017298395, 54810709423, 54603424726, 54395441025,
  54186754915, 53977362870, 53767261194, 53556446189, 53344913851, 53132660010, 52919680323, 52705970261, 52491525094, 52276339884,
  52060409466, 51843728434, 51626291122, 51408091653, 51189123756, 50969380833, 50748855926, 50527541683, 50305430315, 50082513556,
  49858782602, 49634228075, 49408839875, 49182607123, 48955518040, 48727559791, 48498718289, 48268977913, 48038321148, 47806728053,
  47574174594, 47341231594, 47107958892, 46874383734, 46640411698, 46406040982, 46171265498, 45936087670, 45700505639, 45464517524,
  45228121426, 44991311036, 44754088806, 44516452776, 44278400963, 44039931366, 43801037440, 43561712554, 43321963752, 43081798160,
  42841195167, 42600147914, 42358672948, 42116763378, 41874421742, 41631669731, 41388471569, 41144820112, 40900717852, 40656172216,
  40411170999, 40165711771, 39919792064, 39673409400, 39426561259, 39179250195, 38931473660, 38683223900, 38434498259, 38185299325,
  37935624409, 37685481432, 37434857011, 37183732160, 36932114817, 36680002099, 36427484698, 36174388311, 35920793222, 35666696415,
  35412094835, 35156985383, 34901364918, 34645230255, 34388578165, 34131399469, 33873696752, 33615466641, 33356705717, 33097410508,
  32837577492, 32577196902, 32316271307, 32054797022, 31792770318, 31530187383, 31267037890, 31003324395, 30739042930, 30474189434,
  30208759795, 29942749834, 29676155302, 29408971879, 29141188245, 28872806870, 28603823210, 28334232641, 28064030458, 27793211874,
  27521859790, 27250042579, 26977578896, 26704478349, 26430720652, 26156300299, 25881227071, 25605479874, 25329052908, 25052035283,
  24774325800, 24495918271, 24216806413, 23936983781, 23656443812, 23375179820, 23093202096, 22810486468, 22527025807, 22242812788,
  21957857957, 21672135625, 21385637992, 21098375756, 20810321970, 20521525817, 20231940426, 19941537532, 19650308117, 19358242892,
  19065332349, 18771587585, 18476977676, 18181492327, 17885120983, 17587852749, 17289698922, 16990625472, 16690620527, 16389671882,
  16087801261, 15784979495, 15481141183, 15176326853, 14870510012, 14563653523, 14255783223, 13946838927, 13636856035, 13325760126,
  13013572372, 12700263954, 12385814017, 12070206620, 11753417455, 11435421009, 11116198346, 10795725791, 10473978801, 10150933606,
  9826557845, 9500847429, 9173746970, 8845224579, 8515246630, 8183777319, 7850778372, 7516209925, 7180028330, 6842188059,
  6502639660, 6161341562, 5818221760, 5473218297, 5126263967, 4777285043, 4426200599, 4072921934, 3717350161, 3359379329,
  2998877867, 2635704212, 2269695494, 1900661105, 1528377091, 1152569644, 772903403, 388950740, 0]

private def c170_m0 : List Nat :=
[0, 307487995, 614372348, 920653004, 1226329909, 1531403009, 1835872250, 2139737578, 2442998940, 2745656283,
  3047709553, 3349158697, 3650003662, 3950244395, 4249880843, 4548912954, 4847340675, 5145163954, 5442382738, 5738996975,
  6035006613, 6330411601, 6625211886, 6919407417, 7212998142, 7505984010, 7798364970, 8090140971, 8381311961, 8671877890,
  8961838707, 9251194361, 9539944802, 9828089980, 10115629844, 10402564344, 10688893431, 10974617054, 11259735164, 11544247711,
  11828154646, 12111455919, 12394151481, 12676241284, 12957725278, 13238603415, 13518875646, 13798541922, 14077602195, 14356056417,
  14633904540, 14911146516, 15187782297, 15463811835, 15739235083, 16014051993, 16288262518, 16561866611, 16834864225, 17107255314,
  17379039830, 17650217727, 17920788959, 18190753479, 18460111241, 18728862200, 18997006309, 19264543523, 19531473796, 19797797083,
  20063513339, 20328622518, 20593124576, 20857019468, 21120307150, 21382987577, 21645060704, 21906526488, 22167384884, 22427635849,
  22687279339, 22946315311, 23204743722, 23462564528, 23719777686, 23976383153, 24232380887, 24487770846, 24742552987, 24996727267,
  25250293645, 25503252079, 25755602528, 26007344950, 26258479304, 26509005548, 26758923642, 27008233545, 27256935217, 27505028617,
  27752513705, 27999390440, 28245658783, 28491318695, 28736370136, 28980813066, 29224647447, 29467873239, 29710490404, 29952498904,
  30193898700, 30434689753, 30674872026, 30914445481, 31153410081, 31391765788, 31629512565, 31866650375, 32103179181, 32339098946,
  32574409634, 32809111209, 33043203635, 33276686876, 33509560896, 33741825660, 33973481133, 34204527279, 34434964064, 34664791452,
  34894009410, 35122617903, 35350616897, 35578006358, 35804786252, 36030956546, 36256517206, 36481468200, 36705809494, 36929541055,
  37152662851, 37375174850, 37597077019, 37818369326, 38039051739, 38259124227, 38478586758, 38697439301, 38915681824, 39133314297,
  39350336688, 39566748967, 39782551104, 39997743068, 40212324829, 40426296357, 40639657622, 40852408594, 41064549244, 41276079542,
  41486999459, 41697308965, 41907008032, 42116096630, 42324574731, 42532442306, 42739699327, 42946345765, 43152381591, 43357806777,
  43562621295, 43766825117, 43970418215, 44173400561, 44375772127, 44577532885, 44778682807, 44979221866, 45179150035, 45378467286,
  45577173592, 45775268925, 45972753259, 46169626566, 46365888819, 46561539992, 46756580058, 46951008990, 47144826762, 47338033347,
  47530628718, 47722612850, 47913985716, 48104747291, 48294897548, 48484436461, 48673364005, 48861680155, 49049384885, 49236478169,
  49422959983, 49608830301, 49794089098, 49978736350, 50162772032, 50346196120, 50529008589, 50711209415, 50892798575, 51073776044,
  51254141799, 51433895816, 51613038072, 51791568544, 51969487209, 52146794044, 52323489027, 52499572135, 52675043346, 52849902638,
  53024149990, 53197785380, 53370808786, 53543220188, 53715019565, 53886206896, 54056782161, 54226745339, 54396096411, 54564835357,
  54732962158, 54900476794, 55067379247, 55233669498, 55399347529, 55564413321, 55728866857, 55892708119, 56055937090, 56218553753,
  56380558091, 56541950088, 56702729727, 56862896993, 57022451870, 57181394343, 57339724397, 57497442017, 57654547188, 57811039897,
  57966920130, 58122187873, 58276843114, 58430885839, 58584316036, 58737133693, 58889338797, 59040931337, 59191911302, 59342278681,
  59492033463, 59641175638, 59789705196, 59937622127, 60084926422, 60231618071, 60377697066, 60523163398, 60668017059, 60812258042,
  60955886338, 61098901941, 61241304843, 61383095038, 61524272519, 61664837281, 61804789317, 61944128622, 62082855191, 62220969019,
  62358470101, 62495358432, 62631634009, 62767296827, 62902346883, 63036784173, 63170608694, 63303820443, 63436419418, 63568405615,
  63699779033, 63830539669, 63960687521, 64090222588, 64219144867, 64347454358, 64475151059, 64602234969, 64728706086, 64854564410,
  64979809940, 65104442675, 65228462614, 65351869757, 65474664103, 65596845652, 65718414403, 65839370355, 65959713508, 66079443861,
  66198561413, 66317066164, 66434958113, 66552237259, 66668903601, 66784957138, 66900397868, 67015225790, 67129440901, 67243043200,
  67356032684, 67468409351, 67580173197, 67691324219, 67801862414, 67911787777, 68021100303, 68129799987, 68237886824, 68345360807,
  68452221929, 68558470182, 68664105558, 68769128048, 68873537642, 68977334329, 69080518099, 69183088941, 69285046844, 69386391795,
  69487123782, 69587242793, 69686748816, 69785641837, 69883921845, 69981588826, 70078642767, 70175083656, 70270911480, 70366126226,
  70460727883, 70554716437, 70648091877, 70740854192, 70833003370, 70924539399, 71015462270, 71105771971, 71195468493, 71284551827,
  71373021963, 71460878894, 71548122611, 71634753107, 71720770375, 71806174409, 71890965203, 71975142753, 72058707054, 72141658103,
  72223995897, 72305720434, 72386831712, 72467329731, 72547214490, 72626485991, 72705144235, 72783189225, 72860620964, 72937439456,
  73013644706, 73089236720, 73164215504, 73238581066, 73312333414, 73385472557, 73457998505, 73529911269, 73601210861, 73671897294,
  73741970581, 73811430736, 73880277774, 73948511712, 74016132566, 74083140355, 74149535097, 74215316811, 74280485518, 74345041239,
  74408983996, 74472313812, 74535030710, 74597134716, 74658625854, 74719504150, 74779769632, 74839422327, 74898462263, 74956889469,
  75014703975, 75071905812, 75128495011, 75184471603, 75239835622, 75294587100, 75348726072, 75402252572, 75455166635, 75507468297,
  75559157594, 75610234563, 75660699242, 75710551668, 75759791880, 75808419916, 75856435816, 75903839619, 75950631365, 75996811095,
  76042378848, 76087334666, 76131678589, 76175410659, 76218530916, 76261039402, 76302936158, 76344221226, 76384894647, 76424956462,
  76464406712, 76503245438, 76541472681, 76579088482, 76616092881, 76652485918, 76688267632, 76723438062, 76757997247, 76791945224,
  76825282031, 76858007705, 76890122282, 76921625797, 76952518284, 76982799777, 77012470308, 77041529909, 77069978609, 77097816438,
  77125043424, 77151659593, 77177664971, 77203059581, 77227843445, 77252016583, 77275579015, 77298530757, 77320871824, 77342602229,
  77363721982, 77384231093, 77404129568, 77423417411, 77442094623, 77460161203, 77477617147, 77494462448, 77510697097, 77526321081,
  77541334383, 77555736984, 77569528860, 77582709985, 77595280328, 77607239854, 77618588524, 77629326294, 77639453116, 77648968937,
  77657873699, 77666167338, 77673849785, 77680920966, 77687380799, 77693229196, 77698466062, 77703091296, 77707104788, 77710506420,
  77713296065, 77715473586, 77717038857, 77717991759, 77718332186, 77718060043, 77717175244, 77715677711, 77713567374, 77710844172,
  77707508051, 77703558966, 77698996878, 77693821756, 77688033577, 77681632324, 77674617988, 77666990566, 77658750063, 77649896489,
  77640429860, 77630350200, 77619657538, 77608351909, 77596433353, 77583901916, 77570757651, 77557000616, 77542630875, 77527648496,
  77512053552, 77495846121, 77479026285, 77461594132, 77443549753, 77424893243, 77405624701, 77385744231, 77365251940, 77344147938,
  77322432339, 77300105261, 77277166825, 77253617155, 77229456379, 77204684626, 77179302028, 77153308721, 77126704844, 77099490537,
  77071665943, 77043231205, 77014186469, 76984531883, 76954267597, 76923393762, 76891910530, 76859818054, 76827116490, 76793805993,
  76759886720, 76725358828, 76690222475, 76654477819, 76618125019, 76581164233, 76543595621, 76505419341, 76466635551, 76427244409,
  76387246073, 76346640699, 76305428443, 76263609461, 76221183906, 76178151932, 76134513690, 76090269329, 76045418998, 75999962843,
  75953901009, 75907233638, 75859960873, 75812082861, 75763599745, 75714511666, 75664818760, 75614521162, 75563619001, 75512112403,
  75460001491, 75407286386, 75353967205, 75300044060, 75245517058, 75190386302, 75134651889, 75078313911, 75021372455, 74963827602,
  74905679428, 74846928003, 74787573390, 74727615647, 74667054825, 74605890968, 74544124114, 74481754295, 74418781537, 74355205857,
  74291027266, 74226245765, 74160861347, 74094873998, 74028283694, 73961090402, 73893294081, 73824894678, 73755892132, 73686286373,
  73616077318, 73545264875, 73473848942, 73401829405, 73329206138, 73255979003, 73182147851, 73107712518, 73032672829, 72957028594,
  72880779610, 72803925661, 72726466514, 72648401922, 72569731622, 72490455336, 72410572769, 72330083607, 72248987521, 72167284161,
  72084973160, 72002054130, 71918526663, 71834390331, 71749644684, 71664289249, 71578323529, 71491747003, 71404559124, 71316759317,
  71228346981, 71139321485, 71049682168, 70959428337, 70868559265, 70777074190, 70684972313, 70592252796, 70498914758, 70404957275,
  70310379376, 70215180039, 70119358188, 70022912690, 69925842347, 69828145893, 69729821985, 69630869198, 69531286009, 69431070788,
  69330221773, 69228740411, 69126628131, 69023886704, 68920518052, 68816523529, 68711904473, 68606662176, 68500797937, 68394313037,
  68287208739, 68179486286, 68071146877, 67962191719, 67852621999, 67742438887, 67631643534, 67520237045, 67408220480, 67295594934,
  67182361537, 67068521292, 66954075156, 66839024176, 66723369354, 66607111701, 66490252348, 66372792211, 66254732157, 66136073063,
  66016815845, 65896961342, 65776510372, 65655463736, 65533822214, 65411586568, 65288757569, 65165335970, 65041322472, 64916717758,
  64791522522, 64665737438, 64539363222, 64412400507, 64284849812, 64156711698, 64027986707, 63898675910, 63768779348, 63638297532,
  63507230954, 63375580085, 63243345374, 63110527249, 62977126118, 62843142366, 62708576323, 62573428332, 62437698713, 62301387766,
  62164495767, 62027022971, 61888969573, 61750335782, 61611121785, 61471327745, 61330953803, 61190000036, 61048466538, 60906353379,
  60763660603, 60620388230, 60476536256, 60332104652, 60187093364, 60041502271, 59895331267, 59748580220, 59601248973, 59453337341,
  59304845112, 59155772563, 59006120371, 58855888144, 58705075547, 58553682129, 58401707408, 58249150963, 58096012251, 57942290699,
  57787986261, 57633098296, 57477626131, 57321569058, 57164926338, 57007697195, 56849880821, 56691476471, 56532483263, 56372900279,
  56212726562, 56051961223, 55890603228, 55728651503, 55566105042, 55402962688, 55239223579, 55074886582, 54909950406, 54744413714,
  54578275121, 54411533196, 54244186581, 54076233743, 53907673099, 53738503012, 53568721792, 53398327824, 53227319303, 53055694364,
  52883451082, 52710587672, 52537102186, 52362992303, 52188255956, 52012890932, 51836894814, 51660265350, 51482999949, 51305096242,
  51126551436, 50947362880, 50767527769, 50587043191, 50405906158, 50224113556, 50041662140, 49858548572, 49674769395, 49490321028,
  49305199771, 49119401755, 48932923109, 48745759661, 48557907075, 48369360843, 48180116272, 47990168472, 47799512347, 47608142575,
  47416053597, 47223239595, 47029694543, 46835412024, 46640385296, 46444607262, 46248070431, 46050766881, 45852688216, 45653825506,
  45454169250, 45253709231, 45052434458, 44850333047, 44647392062, 44443597327, 44238933137, 44033381909, 43826923645, 43619534281,
  43411757116, 43203590410, 42995094002, 42786295138, 42577099397, 42367504976, 42157505786, 41947104252, 41736298515, 41525086695,
  41313466891, 41101432796, 40888986861, 40676127125, 40462851607, 40249158305, 40035040673, 39820492082, 39605519574, 39390130276,
  39174303577, 38958032618, 38741333946, 38524200670, 38306635329, 38088659613, 37870237745, 37651362582, 37432036616, 37212267274,
  36992042351, 36771359418, 36550216005, 36328609635, 36106537788, 35884003019, 35661002779, 35437529314, 35213579968, 34989157328,
  34764258707, 34538892024, 34313043898, 34086695341, 33859854293, 33632517869, 33404776763, 33176456671, 32947637876, 32718317364,
  32488492078, 32258158920, 32027314749, 31795956381, 31564080585, 31331678184, 31098751761, 30865297945, 30631313315, 30396794401,
  30161737679, 29926133384, 29689984084, 29453286094, 29216035685, 28978229044, 28739855846, 28500918646, 28261413475, 28021336274,
  27780682930, 27539449263, 27297631025, 27055223896, 26812216557, 26568611476, 26324404110, 26079589835, 25834163946, 25588121656,
  25341545867, 25094504950, 24846817562, 24598493309, 24349511907, 24099867849, 23849570916, 23598600014, 23346949343, 23094708013,
  22841774824, 22588143590, 22333808026, 22078761688, 21822998013, 21566510316, 21309308886, 21051369553, 20792685187, 20533248463,
  20273069926, 20012123888, 19750402549, 19487916608, 19224639117, 18960619258, 18695810162, 18430183562, 18163730442, 17896441512,
  17628307263, 17359338793, 17089505178, 16818796123, 16547201073, 16274709134, 16001331602, 15727034447, 15451805797, 15175633447,
  14898539120, 14620493649, 14341431632, 14061393597, 13780353050, 13498272855, 13215178849, 12931010848, 12645804251, 12359484636,
  12072073177, 11783541053, 11493867411, 11203036309, 10911023439, 10617803287, 10323356919, 10027660659, 9730689964, 9432421063,
  9132821597, 8831887476, 8529563312, 8225817215, 7920615561, 7613922544, 7305699892, 6995907740, 6684502440, 6371438463,
  6056666359, 5740144555, 5421801047, 5101573879, 4779395843, 4455193213, 4128885063, 3800382692, 3469587214, 3136392677,
  2800667509, 2462270149, 2121037726, 1776779632, 1429271913, 1078240760, 723350814, 364174445, 0]

private def c170_out : List Nat :=
[0, 303923260, 607246878, 909970830, 1212095093, 1513619645, 1814544462, 2114869521, 2414594800, 2713720275,
  3012245924, 3310171724, 3607497653, 3904223688, 4200349806, 4495875985, 4790802203, 5085128437, 5378854664, 5671980863,
  5964507011, 6256433086, 6547759066, 6838484928, 7128610651, 7418136213, 7707061591, 7995386764, 8283111710, 8570236407,
  8856760834, 9142684969, 9428008790, 9712732275, 9996855403, 10280378153, 10563300503, 10845622431, 11127343917, 11408464939,
  11688985475, 11968905505, 12248225007, 12526943961, 12805062345, 13082580138, 13359497319, 13635813868, 13911529763, 14186644984,
  14461159510, 14735073321, 15008386395, 15281098712, 15553210252, 15824720994, 16095630918, 16365940003, 16635648230, 16904755577,
  17173262025, 17441167554, 17708472143, 17975175773, 18241278423, 18506780074, 18771680706, 19035980299, 19299678833, 19562776289,
  19825272647, 20087167888, 20348461992, 20609154940, 20869246713, 21128737291, 21387626656, 21645914788, 21903601668, 22160687277,
  22417171596, 22673054607, 22928336290, 23183016628, 23437095601, 23690573191, 23943449380, 24195724149, 24447397480, 24698469355,
  24948939755, 25198808663, 25448076061, 25696741931, 25944806255, 26192269015, 26439130194, 26685389774, 26931047738, 27176104069,
  27420558749, 27664411761, 27907663088, 28150312713, 28392360620, 28633806791, 28874651210, 29114893860, 29354534724, 29593573787,
  29832011032, 30069846442, 30307080002, 30543711695, 30779741506, 31015169419, 31249995418, 31484219487, 31717841611, 31950861774,
  32183279961, 32415096157, 32646310347, 32876922515, 33106932647, 33336340728, 33565146743, 33793350678, 34020952517, 34247952247,
  34474349853, 34700145321, 34925338637, 35149929786, 35373918755, 35597305530, 35820090097, 36042272442, 36263852552, 36484830413,
  36705206012, 36924979335, 37144150370, 37362719103, 37580685521, 37798049611, 38014811360, 38230970755, 38446527784, 38661482433,
  38875834691, 39089584544, 39302731980, 39515276987, 39727219553, 39938559665, 40149297310, 40359432477, 40568965154, 40777895328,
  40986222987, 41193948120, 41401070714, 41607590757, 41813508237, 42018823143, 42223535462, 42427645182, 42631152292, 42834056779,
  43036358632, 43238057839, 43439154388, 43639648266, 43839539462, 44038827964, 44237513760, 44435596838, 44633077186, 44829954792,
  45026229644, 45221901730, 45416971038, 45611437555, 45805301270, 45998562171, 46191220246, 46383275482, 46574727868, 46765577392,
  46955824041, 47145467804, 47334508668, 47522946622, 47710781653, 47898013750, 48084642900, 48270669092, 48456092314, 48640912554,
  48825129800, 49008744040, 49191755262, 49374163455, 49555968607, 49737170706, 49917769741, 50097765701, 50277158574, 50455948348,
  50634135012, 50811718555, 50988698966, 51165076234, 51340850347, 51516021295, 51690589067, 51864553652, 52037915040, 52210673220,
  52382828182, 52554379916, 52725328411, 52895673657, 53065415645, 53234554364, 53403089805, 53571021959, 53738350816, 53905076367,
  54071198603, 54236717515, 54401633094, 54565945332, 54729654220, 54892759749, 55055261912, 55217160701, 55378456108, 55539148126,
  55699236747, 55858721963, 56017603768, 56175882155, 56333557118, 56490628649, 56647096743, 56802961394, 56958222595, 57112880341,
  57266934627, 57420385447, 57573232797, 57725476671, 57877117065, 58028153974, 58178587395, 58328417323, 58477643754, 58626266685,
  58774286113, 58921702034, 59068514446, 59214723346, 59360328731, 59505330599, 59649728948, 59793523777, 59936715083, 60079302865,
  60221287122, 60362667853, 60503445057, 60643618733, 60783188881, 60922155501, 61060518592, 61198278155, 61335434190, 61471986697,
  61607935678, 61743281132, 61878023061, 62012161466, 62145696348, 62278627709, 62410955550, 62542679873, 62673800680, 62804317972,
  62934231752, 63063542021, 63192248782, 63320352037, 63447851788, 63574748038, 63701040789, 63826730044, 63951815805, 64076298075,
  64200176857, 64323452152, 64446123964, 64568192295, 64689657147, 64810518522, 64930776423, 65050430852, 65169481812, 65287929304,
  65405773329, 65523013890, 65639650988, 65755684624, 65871114799, 65985941514, 66100164769, 66213784565, 66326800901, 66439213777,
  66551023192, 66662229145, 66772831634, 66882830657, 66992226211, 67101018293, 67209206899, 67316792025, 67423773666, 67530151817,
  67635926471, 67741097621, 67845665259, 67949629376, 68052989962, 68155747008, 68257900503, 68359450435, 68460396794, 68560739567,
  68660478741, 68759614304, 68858146243, 68956074544, 69053399194, 69150120180, 69246237488, 69341751104, 69436661015, 69530967207,
  69624669666, 69717768379, 69810263333, 69902154514, 69993441909, 70084125506, 70174205292, 70263681255, 70352553383, 70440821664,
  70528486087, 70615546642, 70702003318, 70787856106, 70873104996, 70957749980, 71041791049, 71125228196, 71208061413, 71290290694,
  71371916032, 71452937423, 71533354861, 71613168343, 71692377865, 71770983425, 71848985020, 71926382649, 72003176312, 72079366009,
  72154951740, 72229933507, 72304311313, 72378085160, 72451255053, 72523820996, 72595782994, 72667141054, 72737895182, 72808045386,
  72877591675, 72946534058, 73014872545, 73082607147, 73149737875, 73216264742, 73282187761, 73347506946, 73412222312, 73476333874,
  73539841648, 73602745651, 73665045900, 73726742414, 73787835212, 73848324314, 73908209740, 73967491512, 74026169651, 74084244179,
  74141715120, 74198582497, 74254846335, 74310506658, 74365563492, 74420016863, 74473866797, 74527113322, 74579756466, 74631796257,
  74683232723, 74734065894, 74784295799, 74833922469, 74882945934, 74931366224, 74979183371, 75026397406, 75073008361, 75119016268,
  75164421159, 75209223066, 75253422021, 75297018057, 75340011206, 75382401501, 75424188975, 75465373660, 75505955588, 75545934791,
  75585311301, 75624085150, 75662256370, 75699824992, 75736791046, 75773154563, 75808915573, 75844074105, 75878630188, 75912583850,
  75945935119, 75978684022, 76010830584, 76042374831, 76073316787, 76103656475, 76133393917, 76162529134, 76191062147, 76218992973,
  76246321631, 76273048136, 76299172502, 76324694743, 76349614870, 76373932892, 76397648817, 76420762651, 76443274398, 76465184060,
  76486491637, 76507197126, 76527300522, 76546801818, 76565701004, 76583998067, 76601692992, 76618785760, 76635276350, 76651164738,
  76666450895, 76681134790, 76695216389, 76708695652, 76721572536, 76733846995, 76745518978, 76756588429, 76767055287, 76776919487,
  76786180959, 76794839627, 76802895410, 76810348220, 76817197963, 76823444540, 76829087843, 76834127757, 76838564160, 76842396922,
  76845625902, 76848250952, 76850271931, 76851688709, 76852501166, 76852709193, 76852312691, 76851311569, 76849705743, 76847495138,
  76844679687, 76841259329, 76837234012, 76832603691, 76827368329, 76821527894, 76815082362, 76808031716, 76800375946, 76792115047,
  76783249020, 76773777874, 76763701623, 76753020286, 76741733888, 76729842461, 76717346040, 76704244669, 76690538395, 76676227271,
  76661311354, 76645790706, 76629665394, 76612935488, 76595601064, 76577662200, 76559118979, 76539971489, 76520219819, 76499864064,
  76478904321, 76457340691, 76435173278, 76412402190, 76389027536, 76365049430, 76340467987, 76315283324, 76289495565, 76263104832,
  76236111250, 76208514946, 76180316048, 76151514686, 76122110993, 76092105102, 76061497148, 76030287267, 75998475596, 75966062273,
  75933047437, 75899431227, 75865213783, 75830395246, 75794975756, 75758955455, 75722334482, 75685112979, 75647291085, 75608868941,
  75569846686, 75530224458, 75490002395, 75449180634, 75407759311, 75365738561, 75323118516, 75279899308, 75236081067, 75191663920,
  75146647994, 75101033413, 75054820301, 75008008787, 74960598995, 74912591047, 74863985062, 74814781154, 74764979435, 74714580013,
  74663582992, 74611988474, 74559796557, 74507007335, 74453620896, 74399637324, 74345056698, 74289879091, 74234104571, 74177733201,
  74120765038, 74063200133, 74005038531, 73946280270, 73886925383, 73826973895, 73766425826, 73705281189, 73643539991, 73581202230,
  73518267898, 73454736978, 73390609444, 73325885263, 73260564393, 73194646782, 73128132369, 73061021084, 72993312847, 72925007568,
  72856105147, 72786605472, 72716508422, 72645813866, 72574521658, 72502631642, 72430143649, 72357057498, 72283372994, 72209089929,
  72134208082, 72058727217, 71982647084, 71905967417, 71828687934, 71750808338, 71672328316, 71593247536, 71513565649, 71433282288,
  71352397066, 71270909578, 71188819397, 71106126077, 71022829149, 70938928122, 70854422480, 70769311684, 70683595168, 70597272340,
  70510342580, 70422805239, 70334659637, 70245905063, 70156540773, 70066565986, 69975979885, 69884781613, 69792970272, 69700544919,
  69607504565, 69513848170, 69419574641, 69324682825, 69229171508, 69133039405, 69036285156, 68938907317, 68840904348, 68742274601,
  68643016296, 68543130849, 68442619658, 68341484464, 68239727159, 68137349068, 68034351497, 67930735709, 67826502974, 67721654543,
  67616191650, 67510115509, 67403427290, 67296128171, 67188219312, 67079701853, 66970576917, 66860845582, 66750508879, 66639567876,
  66528023676, 66415877254, 66303129539, 66189781552, 66075834268, 65961288670, 65846145864, 65730406739, 65614072135, 65497142904,
  65379619936, 65261504043, 65142796019, 65023496638, 64903606656, 64783126809, 64662057843, 64540400486, 64418155415, 64295323288,
  64171904774, 64047900523, 63923311227, 63798137495, 63672379821, 63546038744, 63419114781, 63291608980, 63163521358, 63034852404,
  62905602587, 62775772354, 62645362132, 62514372326, 62382803321, 62250655481, 62117929113, 61984624537, 61850742052, 61716281935,
  61581244442, 61445629805, 61309438198, 61172669809, 61035324803, 60897403323, 60758905487, 60619831354, 60480180995, 60339954459,
  60199151771, 60057772931, 59915817914, 59773286670, 59630179126, 59486495140, 59342234587, 59197397316, 59051983150, 58905991884,
  58759423287, 58612277617, 58464555532, 58316256620, 58167380529, 58017926787, 57867894895, 57717284413, 57566094780, 57414325404,
  57261976221, 57109046572, 56955535765, 56801443076, 56646767746, 56491508983, 56335665960, 56179237916, 56022223951, 55864623129,
  55706434477, 55547657089, 55388289913, 55228331858, 55067781903, 54906638872, 54744901888, 54582569802, 54419641306, 54256115046,
  54091989621, 53927263584, 53761935561, 53596004004, 53429467313, 53262323836, 53094571866, 52926209774, 52757235739, 52587647881,
  52417444260, 52246623075, 52075182363, 51903119789, 51730433270, 51557120578, 51383179282, 51208607116, 51033401473, 50857559970,
  50681079800, 50503958297, 50326192642, 50147779909, 49968717096, 49789001076, 49608628589, 49427596283, 49245900688, 49063538209,
  48880505131, 48696797573, 48512411652, 48327343181, 48141587810, 47955141019, 47767998101, 47580154154, 47391604069, 47202342511,
  47012363908, 46821662430, 46630232037, 46438066300, 46245158465, 46051501422, 45857087668, 45661909269, 45465957816, 45269224367,
  45071699410, 44873372715, 44674233280, 44474269208, 44273467552, 44071814124, 43869293207, 43665887206, 43461576114, 43256335853,
  43050707791, 42844690188, 42638342883, 42431693122, 42224646484, 42017201166, 41809351079, 41601098648, 41392442014, 41183379297,
  40973908596, 40764023604, 40553726772, 40343016139, 40131889724, 39920345525, 39708376996, 39495977508, 39283154104, 39069913909,
  38856236313, 38642114457, 38427564889, 38212580716, 37997164478, 37781337865, 37565065101, 37348339042, 37131162179, 36913541941,
  36695466122, 36476932292, 36257937982, 36038480715, 35818557971, 35598172305, 35377321168, 35155996806, 34934196563, 34711923027,
  34489173509, 34265955929, 34042256906, 33818057452, 33593365507, 33368178187, 33142586184, 32916415195, 32689745503, 32462574094,
  32234897911, 32006713857, 31778018790, 31548809525, 31319082832, 31088829534, 30858052214, 30626747501, 30394911974, 30162542163,
  29929634544, 29696179352, 29462179155, 29227630268, 28992528962, 28756871425, 28520647330, 28283859233, 28046503165, 27808575067,
  27570070826, 27330986262, 27091317128, 26851059102, 26610200866, 26368744888, 26126686625, 25884021453, 25640744667, 25396851481,
  25152424795, 24907532981, 24661994696, 24415819546, 24168987247, 23921492292, 23673344462, 23424522663, 23175021095, 22924928868,
  22674144782, 22422662651, 22170476190, 21917578956, 21663964384, 21409625790, 21154573463, 20898783233, 20642247970, 20384960349,
  20126930916, 19868133981, 19608561745, 19348224907, 19087096519, 18825225763, 18562565770, 18299088273, 18034784256, 17769644429,
  17503659283, 17236839916, 16969155404, 16700595452, 16431149505, 16160806669, 15889578240, 15617430188, 15344350641, 15070327394,
  14795382171, 14519485803, 14242572889, 13964683957, 13685792513, 13405861422, 13124916519, 12842897621, 12559840127, 12275669615,
  11990407259, 11704024238, 11416499699, 11127817700, 10837953933, 10546882885, 10254585620, 9961038463, 9666216871, 9370097073,
  9072646710, 8773861692, 8473686631, 8172089637, 7869037086, 7564493172, 7258419623, 6950776574, 6641520377, 6330605504,
  6017982503, 5703609802, 5387415398, 5069337333, 4749308400, 4427254873, 4103095826, 3776742558, 3448096183, 3117050749,
  2783474684, 2447226427, 2108143107, 1766034116, 1420675500, 1071793450, 719052607, 362025342, 0]

private def c171_out : List Nat :=
[0, 302226644, 603856752, 904890306, 1205327288, 1505167681, 1804411466, 2103058625, 2401109140, 2698562993,
  2995420167, 3291680643, 3587344404, 3882411432, 4176881710, 4470755219, 4764031942, 5056711862, 5348794960, 5640281220,
  5931170623, 6221463153, 6511158791, 6800257521, 7088759325, 7376664185, 7663972085, 7950683007, 8236796934, 8522313848,
  8807233733, 9091556571, 9375282345, 9658411038, 9940942633, 10222877113, 10504214461, 10784954660, 11065097693, 11344643543,
  11623592193, 11901943627, 12179697828, 12456854779, 12733414463, 13009376863, 13284741963, 13559509747, 13833680197, 14107253298,
  14380229032, 14652607384, 14924388336, 15195571873, 15466157978, 15736146635, 16005537827, 16274331538, 16542527752, 16810126453,
  17077127625, 17343531252, 17609337317, 17874545805, 18139156700, 18403169985, 18666585645, 18929403665, 19191624028, 19453246719,
  19714271722, 19974699021, 20234528601, 20493760447, 20752394543, 21010430873, 21267869422, 21524710175, 21780953117, 22036598232,
  22291645506, 22546094923, 22799946468, 23053200127, 23305855884, 23557913724, 23809373633, 24060235596, 24310499599, 24560165626,
  24809233664, 25057703697, 25305575712, 25552849694, 25799525629, 26045603502, 26291083300, 26535965008, 26780248612, 27023934099,
  27267021454, 27509510664, 27751401715, 27992694594, 28233389287, 28473485780, 28712984060, 28951884114, 29190185929, 29427889491,
  29664994787, 29901501804, 30137410529, 30372720949, 30607433052, 30841546825, 31075062255, 31307979329, 31540298035, 31772018361,
  32003140294, 32233663822, 32463588933, 32692915614, 32921643854, 33149773641, 33377304962, 33604237806, 33830572161, 34056308016,
  34281445359, 34505984178, 34729924462, 34953266200, 35176009380, 35398153991, 35619700022, 35840647462, 36060996300, 36280746525,
  36499898125, 36718451090, 36936405410, 37153761073, 37370518069, 37586676387, 37802236016, 38017196946, 38231559167, 38445322668,
  38658487438, 38871053467, 39083020745, 39294389262, 39505159007, 39715329970, 39924902140, 40133875507, 40342250061, 40550025792,
  40757202690, 40963780744, 41169759944, 41375140280, 41579921741, 41784104317, 41987687998, 42190672773, 42393058632, 42594845565,
  42796033561, 42996622610, 43196612701, 43396003823, 43594795966, 43792989120, 43990583274, 44187578417, 44383974538, 44579771627,
  44774969673, 44969568665, 45163568593, 45356969445, 45549771211, 45741973880, 45933577441, 46124581883, 46314987195, 46504793367,
  46694000387, 46882608244, 47070616928, 47258026428, 47444836732, 47631047830, 47816659711, 48001672364, 48186085778, 48369899942,
  48553114846, 48735730478, 48917746828, 49099163885, 49279981639, 49460200078, 49639819193, 49818838972, 49997259405, 50175080482,
  50352302192, 50528924525, 50704947471, 50880371019, 51055195160, 51229419883, 51403045178, 51576071036, 51748497447, 51920324401,
  52091551889, 52262179901, 52432208428, 52601637460, 52770466989, 52938697005, 53106327500, 53273358465, 53439789891, 53605621770,
  53770854093, 53935486853, 54099520041, 54262953649, 54425787670, 54588022095, 54749656918, 54910692131, 55071127727, 55230963699,
  55390200040, 55548836743, 55706873802, 55864311211, 56021148964, 56177387054, 56333025476, 56488064224, 56642503293, 56796342677,
  56949582372, 57102222372, 57254262673, 57405703270, 57556544159, 57706785336, 57856426797, 58005468538, 58153910555, 58301752845,
  58448995405, 58595638232, 58741681323, 58887124676, 59031968288, 59176212156, 59319856279, 59462900654, 59605345280, 59747190155,
  59888435278, 60029080647, 60169126261, 60308572120, 60447418222, 60585664567, 60723311155, 60860357984, 60996805055, 61132652368,
  61267899923, 61402547719, 61536595757, 61670044038, 61802892561, 61935141328, 62066790339, 62197839594, 62328289095, 62458138842,
  62587388836, 62716039077, 62844089567, 62971540307, 63098391298, 63224642540, 63350294035, 63475345783, 63599797785, 63723650042,
  63846902555, 63969555324, 64091608350, 64213061633, 64333915174, 64454168972, 64573823028, 64692877341, 64811331911, 64929186738,
  65046441820, 65163097156, 65279152745, 65394608585, 65509464674, 65623721010, 65737377590, 65850434410, 65962891467, 66074748757,
  66186006275, 66296664015, 66406721972, 66516180140, 66625038512, 66733297079, 66840955834, 66948014767, 67054473868, 67160333127,
  67265592532, 67370252070, 67474311729, 67577771496, 67680631357, 67782891297, 67884551302, 67985611357, 68086071447, 68185931557,
  68285191671, 68383851773, 68481911847, 68579371878, 68676231849, 68772491745, 68868151550, 68963211248, 69057670823, 69151530260,
  69244789543, 69337448658, 69429507589, 69520966322, 69611824843, 69702083138, 69791741193, 69880798995, 69969256531, 70057113789,
  70144370757, 70231027424, 70317083779, 70402539812, 70487395513, 70571650872, 70655305882, 70738360534, 70820814820, 70902668734,
  70983922270, 71064575423, 71144628187, 71224080559, 71302932535, 71381184113, 71458835290, 71535886065, 71612336438, 71688186409,
  71763435979, 71838085150, 71912133924, 71985582304, 72058430294, 72130677899, 72202325125, 72273371977, 72343818463, 72413664591,
  72482910369, 72551555806, 72619600913, 72687045700, 72753890179, 72820134362, 72885778262, 72950821893, 73015265269, 73079108406,
  73142351319, 73204994025, 73267036542, 73328478887, 73389321079, 73449563136, 73509205079, 73568246929, 73626688706, 73684530432,
  73741772129, 73798413820, 73854455528, 73909897278, 73964739094, 74018981001, 74072623024, 74125665189, 74178107523, 74229950052,
  74281192804, 74331835807, 74381879088, 74431322675, 74480166597, 74528410883, 74576055561, 74623100661, 74669546212, 74715392244,
  74760638785, 74805285866, 74849333516, 74892781764, 74935630640, 74977880172, 75019530390, 75060581323, 75101033000, 75140885449,
  75180138698, 75218792775, 75256847707, 75294303521, 75331160243, 75367417899, 75403076513, 75438136111, 75472596715, 75506458349,
  75539721034, 75572384792, 75604449643, 75635915606, 75666782698, 75697050937, 75726720337, 75755790914, 75784262679, 75812135645,
  75839409821, 75866085215, 75892161834, 75917639682, 75942518762, 75966799076, 75990480622, 76013563396, 76036047393, 76057932606,
  76079219024, 76099906634, 76119995421, 76139485366, 76158376448, 76176668643, 76194361923, 76211456258, 76227951614, 76243847953,
  76259145234, 76273843411, 76287942435, 76301442253, 76314342806, 76326644031, 76338345861, 76349448224, 76359951041, 76369854229,
  76379157698, 76387861353, 76395965092, 76403468806, 76410372378, 76416675685, 76422378594, 76427480965, 76431982647, 76435883498,
  76439183387, 76441882190, 76443979794, 76445476097, 76446371006, 76446664436, 76446356310, 76445446558, 76443935118, 76441821935,
  76439106961, 76435790156, 76431871487, 76427350927, 76422228455, 76416504058, 76410177729, 76403249467, 76395719276, 76387587167,
  76378853157, 76369517268, 76359579526, 76349039965, 76337898623, 76326155544, 76313810778, 76300864378, 76287316402, 76273166913,
  76258415979, 76243063670, 76227110062, 76210555234, 76193399269, 76175642253, 76157284277, 76138325434, 76118765821, 76098605538,
  76077844688, 76056483378, 76034521716, 76011959814, 75988797786, 75965035748, 75940673821, 75915712126, 75890150785, 75863989923,
  75837229667, 75809870144, 75781911484, 75753353818, 75724197278, 75694441998, 75664088111, 75633135753, 75601585059, 75569436166,
  75536689211, 75503344330, 75469401661, 75434861341, 75399723507, 75363988297, 75327655846, 75290726291, 75253199767, 75215076409,
  75176356351, 75137039726, 75097126665, 75056617299, 75015511757, 74973810165, 74931512650, 74888619335, 74845130342, 74801045790,
  74756365799, 74711090493, 74665219993, 74618754415, 74571693873, 74524038478, 74475788336, 74426943551, 74377504221, 74327470445,
  74276842315, 74225619920, 74173803345, 74121392668, 74068387963, 74014789299, 73960596739, 73905810341, 73850430158, 73794456235,
  73737888613, 73680727326, 73622972402, 73564623861, 73505681718, 73446145983, 73386016657, 73325293735, 73263977203, 73202067041,
  73139563218, 73076465696, 73012774429, 72948489362, 72883610429, 72818137556, 72752070659, 72685409644, 72618154407, 72550304833,
  72481860797, 72412822163, 72343188783, 72272960497, 72202137133, 72130718506, 72058704419, 71986094661, 71912889007, 71839087219,
  71764689043, 71689694211, 71614102440, 71537913429, 71461126863, 71383742409, 71305759716, 71227178414, 71147998116, 71068218415,
  70987838883, 70906859073, 70825278515, 70743096717, 70660313164, 70576927316, 70492938607, 70408346446, 70323150213, 70237349260,
  70150942909, 70063930450, 69976311140, 69888084201, 69799248818, 69709804138, 69619749265, 69529083261, 69437805140, 69345913868,
  69253408356, 69160287459, 69066549967, 68972194604, 68877220017, 68781624771, 68685407337, 68588566077, 68491099224, 68393008179,
  68294294324, 68194959023, 68095003982, 67994431057, 67893241540, 67791436705, 67689017784, 67585986015, 67482342618, 67378088795,
  67273225731, 67167754565, 67061676444, 66954992499, 66847703841, 66739811562, 66631316712, 66522220294, 66412523347, 66302226945,
  66191332036, 66079839522, 65967750397, 65855065608, 65741786111, 65627912985, 65513447092, 65398389248, 65282740278, 65166501046,
  65049672340, 64932254929, 64814249562, 64695656971, 64576477867, 64456712973, 64336362993, 64215428581, 64093910372, 63971809012,
  63849125128, 63725859389, 63602012382, 63477584580, 63352576499, 63226988636, 63100822015, 62974076635, 62846752963, 62718851448,
  62590372517, 62461316576, 62331684012, 62201475189, 62070690452, 61939330089, 61807394401, 61674883669, 61541798152, 61408138087,
  61273903688, 61139095112, 61003712529, 60867756088, 60731225914, 60594122109, 60456444715, 60318193787, 60179369358, 60039971437,
  59900000009, 59759455033, 59618336445, 59476644156, 59334378010, 59191537868, 59048123565, 58904134909, 58759571682, 58614433639,
  58468721022, 58322434471, 58175573562, 58028137930, 57880127092, 57731540537, 57582377814, 57432638351, 57282321545, 57131427318,
  56979955001, 56827903893, 56675273260, 56522062334, 56368270313, 56213896362, 56058939710, 55903399449, 55747274636, 55590564289,
  55433267494, 55275383192, 55116910286, 54957847745, 54798194390, 54637949333, 54477111420, 54315679337, 54153651725, 53991027179,
  53827804247, 53663981549, 53499557533, 53334530597, 53168899085, 53002661287, 52835815570, 52668360112, 52500293030, 52331612383,
  52162316367, 51992403019, 51821870004, 51650715238, 51478936494, 51306531342, 51133497516, 50959832411, 50785533646, 50610598418,
  50435024063, 50258807766, 50081946605, 49904437582, 49726277575, 49547463331, 49367991505, 49187858634, 49007061130, 48825595288,
  48643457235, 48460643098, 48277148701, 48092969707, 47908101607, 47722539710, 47536279128, 47349314768, 47161641313, 46973253209,
  46784144647, 46594309607, 46403741685, 46212434151, 46020379922, 45827571525, 45634001057, 45439660142, 45244539877, 45048630789,
  44851922693, 44654404634, 44456064769, 44256890210, 44056866835, 43855979003, 43654209203, 43451537526, 43247940018, 43043956440,
  42839585061, 42634824141, 42429733519, 42224340441, 42018550486, 41812361851, 41605768447, 41398772699, 41191372748, 40983566714,
  40775352696, 40566724387, 40357684238, 40148230288, 39938360556, 39728073040, 39517361194, 39306218389, 39094651667, 38882668155,
  38670247242, 38457382069, 38244089183, 38030361693, 37816202138, 37601632208, 37386616127, 37171146750, 36955226570, 36738863014,
  36522043877, 36304766730, 36087029103, 35868828519, 35650162458, 35431033475, 35211439021, 34991371342, 34770827782, 34549810928,
  34328318093, 34106357196, 33883914856, 33660972085, 33437536823, 33213606185, 32989270865, 32764356559, 32538943550, 32313028824,
  32086609324, 31859681952, 31632243568, 31404290986, 31175820976, 30946824361, 30717303724, 30487255694, 30256676850, 30025563722,
  29793912786, 29561714277, 29328970763, 29095678559, 28861833936, 28627433081, 28392465669, 28156934255, 27920834870, 27684163455,
  27446915897, 27209088016, 26970675564, 26731674221, 26492072668, 26251873373, 26011071793, 25769663304, 25527643201, 25285006697,
  25041836694, 24798201563, 24553919961, 24309001494, 24063425878, 23817187606, 23570296459, 23322731343, 23074486458, 22825650914,
  22576123511, 22325898063, 22074968285, 21823327733, 21570969844, 21317887933, 21064092289, 20809558742, 20554280162, 20298249224,
  20041476474, 19783936222, 19525620669, 19266540514, 19006668809, 18746054736, 18484651426, 18222430612, 17959383278, 17695500134,
  17430771671, 17165208987, 16898781158, 16631477889, 16363288625, 16094202472, 15824230726, 15553339357, 15281516493, 15008749929,
  14735061389, 14460421704, 14184765473, 13908133224, 13630498463, 13351824055, 13072135835, 12791373620, 12509572809, 12226658980,
  11942653307, 11657526969, 11371259113, 11083833797, 10795226713, 10505412347, 10214371765, 9922081291, 9628516382, 9333653267,
  9037459587, 8739931252, 8441012874, 8140672563, 7838876695, 7535589464, 7230772598, 6924386232, 6616386718, 6306728528,
  5995362210, 5682246192, 5367308470, 5050487088, 4731714838, 4410917994, 4088015630, 3762919045, 3435529353, 3105740602,
  2773421220, 2438429646, 2100603009, 1759750701, 1415648768, 1068023401, 716539241, 360768659, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1008 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 878 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118836348 119757560 1000000 tailC_130_1024 878 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 827821183911 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    827821183911 * 921212 ^ 300 ≤ 17 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 17 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1008, (runPrimalTours 1008 130 1024 300 (gsInitList180 1008)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1008) (b := 130) (epsP := 1024) (s_sub_b := 878) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118836348) (bp := 119757560) (p := 921212) (q := 1000000)
    (D := 1000000000) (A := 827821183911) (B := 17) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 1008 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 839) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 1008 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 838) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1008 170 44000 6 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 838) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1008 170 44000 20 c169_out = c170_out := by
  have ha0 : runPrimalTours 1008 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1008 170 44000 20 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 1008 170 44000 t c169_out) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 1008 170 44000 14 6 c169_out).trans
        ((congrArg (runPrimalTours 1008 170 44000 6) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1008 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 837) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1008 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1008 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 300509156 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1008 W14_D_FIN W14_EPS_172 (runCone 1008 w14OuterCone c171_out) = 300509156 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 300509156 D24 (77534175 * 77534175) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1008 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1008 1008 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1008 1008 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1008, (gsSchedUQ24_180 1008 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1008 w14OuterStages = (runPrimalTours 1008 171 W14_EPS_172 4 (runPrimalTours 1008 170 W14_EPS_172 20 (runPrimalTours 1008 169 W14_EPS_172 3 (runPrimalTours 1008 130 W14_EPS_PRE 300 (gsInitList180 1008))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1008 w14OuterStages = (runPrimalTours 1008 171 44000 4 (runPrimalTours 1008 170 44000 20 (runPrimalTours 1008 169 44000 3 (runPrimalTours 1008 130 1024 300 (gsInitList180 1008))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1008, (runPrimalTours 1008 169 44000 3 (runPrimalTours 1008 130 1024 300 (gsInitList180 1008))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 1008, (runPrimalTours 1008 170 44000 20 (runPrimalTours 1008 169 44000 3 (runPrimalTours 1008 130 1024 300 (gsInitList180 1008)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1008 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1008) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1008) (le_refl 1008)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1008) (le_refl 1008)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 300509156 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1008 W14_D_FIN W14_EPS_172
            (runCone 1008 w14OuterCone (gsSchedUQ24_180 1008 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1008 W14_D_FIN W14_EPS_172 (runCone 1008 w14OuterCone c171_out) := hmono_n
      _ = 300509156 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((300509156 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((77534175 * 77534175 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
