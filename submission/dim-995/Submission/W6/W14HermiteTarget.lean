import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 995` Hermite Multiplier (`gamma = 68813741 / 10000 = 6881.374100`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x19 -> 171x5` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `296506112` (`gamma_exact = 6881.354178 <= 6881.374100`).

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
def W14_GAMMA_NUM : Nat := 68813741
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 19 W14_EPS_172
  , .primal 171 5 W14_EPS_172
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
[0, 2510732672, 5016413568, 7517042688, 10012620032, 12503145600, 14988619392, 17469041408, 19944411648, 22414730112,
  24879996800, 27340211712, 29795374848, 32245486208, 34690545792, 37130553600, 39565509632, 41995413888, 44420266368, 46840067072,
  49254816000, 51664513152, 54069158528, 56468752128, 58863293952, 61252784000, 63637222272, 66016608768, 68390943488, 70760226432,
  73124457600, 75483636992, 77837764608, 80186840448, 82530864512, 84869836800, 87203757312, 89532626048, 91856443008, 94175208192,
  96488921600, 98797583232, 101101193088, 103399751168, 105693257472, 107981712000, 110265114752, 112543465728, 114816764928, 117085012352,
  119348208000, 121606351872, 123859443968, 126107484288, 128350472832, 130588409600, 132821294592, 135049127808, 137271909248, 139489638912,
  141702316800, 143909942912, 146112517248, 148310039808, 150502510592, 152689929600, 154872296832, 157049612288, 159221875968, 161389087872,
  163551248000, 165708356352, 167860412928, 170007417728, 172149370752, 174286272000, 176418121472, 178544919168, 180666665088, 182783359232,
  184895001600, 187001592192, 189103131008, 191199618048, 193291053312, 195377436800, 197458768512, 199535048448, 201606276608, 203672452992,
  205733577600, 207789650432, 209840671488, 211886640768, 213927558272, 215963424000, 217994237952, 220020000128, 222040710528, 224056369152,
  226066976000, 228072531072, 230073034368, 232068485888, 234058885632, 236044233600, 238024529792, 239999774208, 241969966848, 243935107712,
  245895196800, 247850234112, 249800219648, 251745153408, 253685035392, 255619865600, 257549644032, 259474370688, 261394045568, 263308668672,
  265218240000, 267122759552, 269022227328, 270916643328, 272806007552, 274690320000, 276569580672, 278443789568, 280312946688, 282177052032,
  284036105600, 285890107392, 287739057408, 289582955648, 291421802112, 293255596800, 295084339712, 296908030848, 298726670208, 300540257792,
  302348793600, 304152277632, 305950709888, 307744090368, 309532419072, 311315696000, 313093921152, 314867094528, 316635216128, 318398285952,
  320156304000, 321909270272, 323657184768, 325400047488, 327137858432, 328870617600, 330598324992, 332320980608, 334038584448, 335751136512,
  337458636800, 339161085312, 340858482048, 342550827008, 344238120192, 345920361600, 347597551232, 349269689088, 350936775168, 352598809472,
  354255792000, 355907722752, 357554601728, 359196428928, 360833204352, 362464928000, 364091599872, 365713219968, 367329788288, 368941304832,
  370547769600, 372149182592, 373745543808, 375336853248, 376923110912, 378504316800, 380080470912, 381651573248, 383217623808, 384778622592,
  386334569600, 387885464832, 389431308288, 390972099968, 392507839872, 394038528000, 395564164352, 397084748928, 398600281728, 400110762752,
  401616192000, 403116569472, 404611895168, 406102169088, 407587391232, 409067561600, 410542680192, 412012747008, 413477762048, 414937725312,
  416392636800, 417842496512, 419287304448, 420727060608, 422161764992, 423591417600, 425016018432, 426435567488, 427850064768, 429259510272,
  430663904000, 432063245952, 433457536128, 434846774528, 436230961152, 437610096000, 438984179072, 440353210368, 441717189888, 443076117632,
  444429993600, 445778817792, 447122590208, 448461310848, 449794979712, 451123596800, 452447162112, 453765675648, 455079137408, 456387547392,
  457690905600, 458989212032, 460282466688, 461570669568, 462853820672, 464131920000, 465404967552, 466672963328, 467935907328, 469193799552,
  470446640000, 471694428672, 472937165568, 474174850688, 475407484032, 476635065600, 477857595392, 479075073408, 480287499648, 481494874112,
  482697196800, 483894467712, 485086686848, 486273854208, 487455969792, 488633033600, 489805045632, 490972005888, 492133914368, 493290771072,
  494442576000, 495589329152, 496731030528, 497867680128, 498999277952, 500125824000, 501247318272, 502363760768, 503475151488, 504581490432,
  505682777600, 506779012992, 507870196608, 508956328448, 510037408512, 511113436800, 512184413312, 513250338048, 514311211008, 515367032192,
  516417801600, 517463519232, 518504185088, 519539799168, 520570361472, 521595872000, 522616330752, 523631737728, 524642092928, 525647396352,
  526647648000, 527642847872, 528632995968, 529618092288, 530598136832, 531573129600, 532543070592, 533507959808, 534467797248, 535422582912,
  536372316800, 537316998912, 538256629248, 539191207808, 540120734592, 541045209600, 541964632832, 542879004288, 543788323968, 544692591872,
  545591808000, 546485972352, 547375084928, 548259145728, 549138154752, 550012112000, 550881017472, 551744871168, 552603673088, 553457423232,
  554306121600, 555149768192, 555988363008, 556821906048, 557650397312, 558473836800, 559292224512, 560105560448, 560913844608, 561717076992,
  562515257600, 563308386432, 564096463488, 564879488768, 565657462272, 566430384000, 567198253952, 567961072128, 568718838528, 569471553152,
  570219216000, 570961827072, 571699386368, 572431893888, 573159349632, 573881753600, 574599105792, 575311406208, 576018654848, 576720851712,
  577417996800, 578110090112, 578797131648, 579479121408, 580156059392, 580827945600, 581494780032, 582156562688, 582813293568, 583464972672,
  584111600000, 584753175552, 585389699328, 586021171328, 586647591552, 587268960000, 587885276672, 588496541568, 589102754688, 589703916032,
  590300025600, 590891083392, 591477089408, 592058043648, 592633946112, 593204796800, 593770595712, 594331342848, 594887038208, 595437681792,
  595983273600, 596523813632, 597059301888, 597589738368, 598115123072, 598635456000, 599150737152, 599660966528, 600166144128, 600666269952,
  601161344000, 601651366272, 602136336768, 602616255488, 603091122432, 603560937600, 604025700992, 604485412608, 604940072448, 605389680512,
  605834236800, 606273741312, 606708194048, 607137595008, 607561944192, 607981241600, 608395487232, 608804681088, 609208823168, 609607913472,
  610001952000, 610390938752, 610774873728, 611153756928, 611527588352, 611896368000, 612260095872, 612618771968, 612972396288, 613320968832,
  613664489600, 614002958592, 614336375808, 614664741248, 614988054912, 615306316800, 615619526912, 615927685248, 616230791808, 616528846592,
  616821849600, 617109800832, 617392700288, 617670547968, 617943343872, 618211088000, 618473780352, 618731420928, 618984009728, 619231546752,
  619474032000, 619711465472, 619943847168, 620171177088, 620393455232, 620610681600, 620822856192, 621029979008, 621232050048, 621429069312,
  621621036800, 621807952512, 621989816448, 622166628608, 622338388992, 622505097600, 622666754432, 622823359488, 622974912768, 623121414272,
  623262864000, 623399261952, 623530608128, 623656902528, 623778145152, 623894336000, 624005475072, 624111562368, 624212597888, 624308581632,
  624399513600, 624485393792, 624566222208, 624641998848, 624712723712, 624778396800, 624839018112, 624894587648, 624945105408, 624990571392,
  625030985600, 625066348032, 625096658688, 625121917568, 625142124672, 625157280000, 625167383552, 625172435328, 625172435328, 625167383552,
  625157280000, 625142124672, 625121917568, 625096658688, 625066348032, 625030985600, 624990571392, 624945105408, 624894587648, 624839018112,
  624778396800, 624712723712, 624641998848, 624566222208, 624485393792, 624399513600, 624308581632, 624212597888, 624111562368, 624005475072,
  623894336000, 623778145152, 623656902528, 623530608128, 623399261952, 623262864000, 623121414272, 622974912768, 622823359488, 622666754432,
  622505097600, 622338388992, 622166628608, 621989816448, 621807952512, 621621036800, 621429069312, 621232050048, 621029979008, 620822856192,
  620610681600, 620393455232, 620171177088, 619943847168, 619711465472, 619474032000, 619231546752, 618984009728, 618731420928, 618473780352,
  618211088000, 617943343872, 617670547968, 617392700288, 617109800832, 616821849600, 616528846592, 616230791808, 615927685248, 615619526912,
  615306316800, 614988054912, 614664741248, 614336375808, 614002958592, 613664489600, 613320968832, 612972396288, 612618771968, 612260095872,
  611896368000, 611527588352, 611153756928, 610774873728, 610390938752, 610001952000, 609607913472, 609208823168, 608804681088, 608395487232,
  607981241600, 607561944192, 607137595008, 606708194048, 606273741312, 605834236800, 605389680512, 604940072448, 604485412608, 604025700992,
  603560937600, 603091122432, 602616255488, 602136336768, 601651366272, 601161344000, 600666269952, 600166144128, 599660966528, 599150737152,
  598635456000, 598115123072, 597589738368, 597059301888, 596523813632, 595983273600, 595437681792, 594887038208, 594331342848, 593770595712,
  593204796800, 592633946112, 592058043648, 591477089408, 590891083392, 590300025600, 589703916032, 589102754688, 588496541568, 587885276672,
  587268960000, 586647591552, 586021171328, 585389699328, 584753175552, 584111600000, 583464972672, 582813293568, 582156562688, 581494780032,
  580827945600, 580156059392, 579479121408, 578797131648, 578110090112, 577417996800, 576720851712, 576018654848, 575311406208, 574599105792,
  573881753600, 573159349632, 572431893888, 571699386368, 570961827072, 570219216000, 569471553152, 568718838528, 567961072128, 567198253952,
  566430384000, 565657462272, 564879488768, 564096463488, 563308386432, 562515257600, 561717076992, 560913844608, 560105560448, 559292224512,
  558473836800, 557650397312, 556821906048, 555988363008, 555149768192, 554306121600, 553457423232, 552603673088, 551744871168, 550881017472,
  550012112000, 549138154752, 548259145728, 547375084928, 546485972352, 545591808000, 544692591872, 543788323968, 542879004288, 541964632832,
  541045209600, 540120734592, 539191207808, 538256629248, 537316998912, 536372316800, 535422582912, 534467797248, 533507959808, 532543070592,
  531573129600, 530598136832, 529618092288, 528632995968, 527642847872, 526647648000, 525647396352, 524642092928, 523631737728, 522616330752,
  521595872000, 520570361472, 519539799168, 518504185088, 517463519232, 516417801600, 515367032192, 514311211008, 513250338048, 512184413312,
  511113436800, 510037408512, 508956328448, 507870196608, 506779012992, 505682777600, 504581490432, 503475151488, 502363760768, 501247318272,
  500125824000, 498999277952, 497867680128, 496731030528, 495589329152, 494442576000, 493290771072, 492133914368, 490972005888, 489805045632,
  488633033600, 487455969792, 486273854208, 485086686848, 483894467712, 482697196800, 481494874112, 480287499648, 479075073408, 477857595392,
  476635065600, 475407484032, 474174850688, 472937165568, 471694428672, 470446640000, 469193799552, 467935907328, 466672963328, 465404967552,
  464131920000, 462853820672, 461570669568, 460282466688, 458989212032, 457690905600, 456387547392, 455079137408, 453765675648, 452447162112,
  451123596800, 449794979712, 448461310848, 447122590208, 445778817792, 444429993600, 443076117632, 441717189888, 440353210368, 438984179072,
  437610096000, 436230961152, 434846774528, 433457536128, 432063245952, 430663904000, 429259510272, 427850064768, 426435567488, 425016018432,
  423591417600, 422161764992, 420727060608, 419287304448, 417842496512, 416392636800, 414937725312, 413477762048, 412012747008, 410542680192,
  409067561600, 407587391232, 406102169088, 404611895168, 403116569472, 401616192000, 400110762752, 398600281728, 397084748928, 395564164352,
  394038528000, 392507839872, 390972099968, 389431308288, 387885464832, 386334569600, 384778622592, 383217623808, 381651573248, 380080470912,
  378504316800, 376923110912, 375336853248, 373745543808, 372149182592, 370547769600, 368941304832, 367329788288, 365713219968, 364091599872,
  362464928000, 360833204352, 359196428928, 357554601728, 355907722752, 354255792000, 352598809472, 350936775168, 349269689088, 347597551232,
  345920361600, 344238120192, 342550827008, 340858482048, 339161085312, 337458636800, 335751136512, 334038584448, 332320980608, 330598324992,
  328870617600, 327137858432, 325400047488, 323657184768, 321909270272, 320156304000, 318398285952, 316635216128, 314867094528, 313093921152,
  311315696000, 309532419072, 307744090368, 305950709888, 304152277632, 302348793600, 300540257792, 298726670208, 296908030848, 295084339712,
  293255596800, 291421802112, 289582955648, 287739057408, 285890107392, 284036105600, 282177052032, 280312946688, 278443789568, 276569580672,
  274690320000, 272806007552, 270916643328, 269022227328, 267122759552, 265218240000, 263308668672, 261394045568, 259474370688, 257549644032,
  255619865600, 253685035392, 251745153408, 249800219648, 247850234112, 245895196800, 243935107712, 241969966848, 239999774208, 238024529792,
  236044233600, 234058885632, 232068485888, 230073034368, 228072531072, 226066976000, 224056369152, 222040710528, 220020000128, 217994237952,
  215963424000, 213927558272, 211886640768, 209840671488, 207789650432, 205733577600, 203672452992, 201606276608, 199535048448, 197458768512,
  195377436800, 193291053312, 191199618048, 189103131008, 187001592192, 184895001600, 182783359232, 180666665088, 178544919168, 176418121472,
  174286272000, 172149370752, 170007417728, 167860412928, 165708356352, 163551248000, 161389087872, 159221875968, 157049612288, 154872296832,
  152689929600, 150502510592, 148310039808, 146112517248, 143909942912, 141702316800, 139489638912, 137271909248, 135049127808, 132821294592,
  130588409600, 128350472832, 126107484288, 123859443968, 121606351872, 119348208000, 117085012352, 114816764928, 112543465728, 110265114752,
  107981712000, 105693257472, 103399751168, 101101193088, 98797583232, 96488921600, 94175208192, 91856443008, 89532626048, 87203757312,
  84869836800, 82530864512, 80186840448, 77837764608, 75483636992, 73124457600, 70760226432, 68390943488, 66016608768, 63637222272,
  61252784000, 58863293952, 56468752128, 54069158528, 51664513152, 49254816000, 46840067072, 44420266368, 41995413888, 39565509632,
  37130553600, 34690545792, 32245486208, 29795374848, 27340211712, 24879996800, 22414730112, 19944411648, 17469041408, 14988619392,
  12503145600, 10012620032, 7517042688, 5016413568, 2510732672, 0]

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
[0, 358167449, 715615393, 1072343832, 1428352766, 1783642195, 2138212119, 2492062538, 2845193452, 3197604861,
  3549296765, 3900269164, 4250522058, 4600055447, 4948869331, 5296963710, 5644338584, 5990993953, 6336929818, 6682146178,
  7026643033, 7370420383, 7713478228, 8055816568, 8397435403, 8738334733, 9078514558, 9417974878, 9756715693, 10094737003,
  10432038809, 10768621110, 11104483906, 11439627197, 11774050983, 12107755264, 12440740040, 12773005311, 13104551077, 13435377338,
  13765484094, 14094871345, 14423539091, 14751487333, 15078716070, 15405225302, 15731015029, 16056085251, 16380435968, 16704067180,
  17026978886, 17349171087, 17670643783, 17991396974, 18311430660, 18630744841, 18949339517, 19267214688, 19584370354, 19900806514,
  20216523169, 20531520319, 20845797964, 21159356104, 21472194738, 21784313867, 22095713491, 22406393609, 22716354222, 23025595330,
  23334116932, 23641919029, 23949001621, 24255364707, 24561008288, 24865932363, 25170136933, 25473621997, 25776387556, 26078433609,
  26379760157, 26680367199, 26980254736, 27279422767, 27577871293, 27875600313, 28172609828, 28468899837, 28764470341, 29059321339,
  29353452832, 29646864820, 29939557302, 30231530279, 30522783750, 30813317716, 31103132176, 31392227131, 31680602581, 31968258525,
  32255194964, 32541411898, 32826909326, 33111687249, 33395745667, 33679084580, 33961703988, 34243603891, 34524784289, 34805245182,
  35084986570, 35364008453, 35642310831, 35919893704, 36196757072, 36472900935, 36748325294, 37023030148, 37297015497, 37570281342,
  37842827682, 38114654518, 38385761849, 38656149676, 38925817999, 39194766817, 39462996131, 39730505941, 39997296246, 40263367047,
  40528718344, 40793350137, 41057262426, 41320455211, 41582928492, 41844682268, 42105716540, 42366031308, 42625626572, 42884502332,
  43142658588, 43400095340, 43656812588, 43912810332, 44168088572, 44422647308, 44676486539, 44929606266, 45182006489, 45433687208,
  45684648422, 45934890132, 46184412338, 46433215039, 46681298236, 46928661928, 47175306115, 47421230798, 47666435976, 47910921649,
  48154687817, 48397734480, 48640061638, 48881669291, 49122557438, 49362726080, 49602175216, 49840904847, 50078914972, 50316205591,
  50552776705, 50788628313, 51023760415, 51258173010, 51491866099, 51724839682, 51957093758, 52188628328, 52419443391, 52649538947,
  52878914997, 53107571540, 53335508576, 53562726105, 53789224127, 54015002641, 54240061648, 54464401148, 54688021140, 54910921625,
  55133102603, 55354564073, 55575306036, 55795328491, 56014631439, 56233214879, 56451078812, 56668223237, 56884648155, 57100353565,
  57315339468, 57529605863, 57743152751, 57955980132, 58168088006, 58379476373, 58590145233, 58800094586, 59009324433, 59217834773,
  59425625607, 59632696934, 59839048755, 60044681071, 60249593881, 60453787186, 60657260985, 60860015279, 61062050069, 61263365354,
  61463961135, 61663837412, 61862994185, 62061431455, 62259149221, 62456147484, 62652426245, 62847985503, 63042825259, 63236945513,
  63430346265, 63623027516, 63814989266, 64006231515, 64196754263, 64386557511, 64575641258, 64764005505, 64951650252, 65138575500,
  65324781248, 65510267497, 65695034246, 65879081496, 66062409247, 66245017499, 66426906252, 66608075506, 66788525260, 66968255515,
  67147266271, 67325557528, 67503129286, 67679981544, 67856114303, 68031527562, 68206221321, 68380195580, 68553450338, 68725985595,
  68897801351, 69068897606, 69239274359, 69408931610, 69577869359, 69746087605, 69913586348, 70080365587, 70246425322, 70411765553,
  70576386279, 70740287499, 70903469213, 71065931421, 71227674121, 71388697314, 71549000999, 71708585175, 71867449842, 72025594999,
  72183020645, 72339726781, 72495713405, 72650980517, 72805528116, 72959356202, 73112464775, 73264853834, 73416523378, 73567473407,
  73717703920, 73867214917, 74016006398, 74164078362, 74311430809, 74458063739, 74603977151, 74749171045, 74893645421, 75037400278,
  75180435617, 75322751437, 75464347738, 75605224520, 75745381783, 75884819528, 76023537754, 76161536462, 76298815651, 76435375322,
  76571215475, 76706336111, 76840737230, 76974418833, 77107380920, 77239623491, 77371146548, 77501950091, 77632034121, 77761398638,
  77890043644, 78017969139, 78145175124, 78271661601, 78397428570, 78522476033, 78646803990, 78770412443, 78893301394, 79015470843,
  79136920792, 79257651243, 79377662196, 79496953654, 79615525618, 79733378089, 79850511069, 79966924559, 80082618561, 80197593076,
  80311848106, 80425383653, 80538199718, 80650296302, 80761673407, 80872331035, 80982269186, 81091487862, 81199987064, 81307766794,
  81414827052, 81521167839, 81626789156, 81731691004, 81835873383, 81939336294, 82042079737, 82144103711, 82245408217, 82345993254,
  82445858822, 82545004921, 82643431549, 82741138706, 82838126391, 82934394602, 83029943338, 83124772597, 83218882377, 83312272677,
  83404943495, 83496894828, 83588126674, 83678639031, 83768431896, 83857505267, 83945859140, 84033493513, 84120408383, 84206603747,
  84292079602, 84376835944, 84460872771, 84544190079, 84626787865, 84708666126, 84789824858, 84870264058, 84949983723, 85028983850,
  85107264435, 85184825475, 85261666967, 85337788908, 85413191295, 85487874125, 85561837396, 85635081104, 85707605247, 85779409823,
  85850494830, 85920860265, 85990506126, 86059432412, 86127639121, 86195126251, 86261893802, 86327941772, 86393270160, 86457878966,
  86521768190, 86584937831, 86647387890, 86709118367, 86770129263, 86830420579, 86889992315, 86948844474, 87006977057, 87064390065,
  87121083502, 87177057369, 87232311670, 87286846408, 87340661586, 87393757208, 87446133277, 87497789798, 87548726776, 87598944215,
  87648442120, 87697220497, 87745279351, 87792618688, 87839238514, 87885138835, 87930319657, 87974780988, 88018522834, 88061545203,
  88103848101, 88145431536, 88186295516, 88226440048, 88265865141, 88304570802, 88342557039, 88379823860, 88416371274, 88452199288,
  88487307910, 88521697149, 88555367012, 88588317508, 88620548644, 88652060427, 88682852865, 88712925966, 88742279736, 88770914181,
  88798829308, 88826025123, 88852501631, 88878258837, 88903296745, 88927615359, 88951214683, 88974094718, 88996255467, 89017696930,
  89038419107, 89058421997, 89077705598, 89096269907, 89114114919, 89131240629, 89147647029, 89163334111, 89178301865, 89192550278,
  89206079337, 89218889027, 89230979331, 89242350232, 89253001711, 89262933749, 89272146326, 89280639420, 89288413010, 89295467075,
  89301801592, 89307416538, 89312311892, 89316487631, 89319943732, 89322680173, 89324696932, 89325993988, 89326571320, 89326428907,
  89325566729, 89323984767, 89321683002, 89318661416, 89314919993, 89310458716, 89305277570, 89299376542, 89292755618, 89285414786,
  89277354036, 89268573358, 89259072744, 89248852187, 89237911681, 89226251222, 89213870807, 89200770434, 89186950103, 89172409815,
  89157149572, 89141169379, 89124469241, 89107049165, 89088909160, 89070049236, 89050469404, 89030169678, 89009150073, 88987410605,
  88964951291, 88941772150, 88917873203, 88893254472, 88867915980, 88841857752, 88815079813, 88787582191, 88759364913, 88730428010,
  88700771511, 88670395449, 88639299856, 88607484765, 88574950211, 88541696230, 88507722857, 88473030129, 88437618084, 88401486760,
  88364636195, 88327066429, 88288777501, 88249769450, 88210042316, 88169596140, 88128430961, 88086546819, 88043943753, 88000621803,
  87956581008, 87911821406, 87866343035, 87820145932, 87773230134, 87725595675, 87677242590, 87628170912, 87578380672, 87527871900,
  87476644624, 87424698871, 87372034666, 87318652031, 87264550986, 87209731549, 87154193735, 87097937556, 87040963021, 86983270136,
  86924858904, 86865729323, 86805881389, 86745315093, 86684030422, 86622027358, 86559305878, 86495865954, 86431707553, 86366830637,
  86301235160, 86234921072, 86167888315, 86100136824, 86031666527, 85962477344, 85892569186, 85821941957, 85750595550, 85678529849,
  85605744728, 85532240050, 85458015666, 85383071414, 85307407120, 85231022596, 85153917637, 85076092023, 84997545515, 84918277894,
  84838288957, 84757578520, 84676146414, 84593992487, 84511116602, 84427518643, 84343198505, 84258156097, 84172391343, 84085904181,
  83998694562, 83910762451, 83822107826, 83732730677, 83642631006, 83551808826, 83460264163, 83367997052, 83275007541, 83181295686,
  83086861553, 82991705218, 82895826767, 82799226293, 82701903898, 82603859692, 82505093792, 82405606323, 82305397417, 82204467213,
  82102815855, 82000443493, 81897350283, 81793536387, 81689001969, 81583747200, 81477772255, 81371077311, 81263662550, 81155528161,
  81046674347, 80937101311, 80826809257, 80715798391, 80604068919, 80491621047, 80378454982, 80264570928, 80149969095, 80034649691,
  79918612922, 79801858991, 79684388099, 79566200444, 79447296221, 79327675621, 79207338831, 79086286034, 78964517408, 78842033127,
  78718833359, 78594918266, 78470288004, 78344942724, 78218882571, 78092107684, 77964618194, 77836414224, 77707495887, 77577863287,
  77447516520, 77316455671, 77184680813, 77052192010, 76918989313, 76785072763, 76650442386, 76515098198, 76379040198, 76242268375,
  76104782704, 75966583141, 75827669629, 75688042094, 75547700443, 75406644569, 75264874343, 75122389621, 74979190236, 74835276002,
  74690646713, 74545302139, 74399242028, 74252466105, 74104974070, 73956765597, 73807840334, 73658197902, 73507837892, 73356759866,
  73204963357, 73052447864, 72899212854, 72745257757, 72590581967, 72435184839, 72279065688, 72122223788, 71964658368, 71806368610,
  71647353649, 71487612568, 71327144396, 71165948105, 71004022606, 70841366745, 70677979299, 70513858972, 70349004390, 70183414094,
  70017086532, 69850020053, 69682212897, 69513663181, 69344368889, 69174327851, 69003537723, 68831995951, 68659704657, 68486666009,
  68312882055, 68138354682, 67963085822, 67787077371, 67610331908, 67432850651, 67254635427, 67075688025, 66896010198, 66715603659,
  66534470087, 66352611121, 66170028364, 65986723336, 65802697564, 65617952539, 65432489714, 65246310503, 65059416283, 64871808344,
  64683487988, 64494456477, 64304715036, 64114264850, 63923107016, 63731242642, 63538672797, 63345398511, 63151420774, 62956740537,
  62761358710, 62565276164, 62368493675, 62171012034, 61972831988, 61773954245, 61574379471, 61374108290, 61173141959, 60971482251,
  60769129530, 60566084232, 60362346634, 60157916968, 59952795539, 59746982488, 59540477910, 59333282585, 59125396509, 58916819630,
  58707551848, 58497593015, 58286942933, 58075601354, 57863568112, 57650842856, 57437425182, 57223314635, 57008510842, 56793013237,
  56576821198, 56359934191, 56142351478, 55924072705, 55705097160, 55485423920, 55265052000, 55043980350, 54822207856, 54599733497,
  54376556023, 54152674115, 53928086382, 53702791361, 53476787686, 53250073740, 53022647829, 52794508176, 52565653187, 52336081054,
  52105789481, 51874776502, 51643039962, 51410577437, 51177386720, 50943465160, 50708810397, 50473419518, 50237289794, 50000418298,
  49762801963, 49524437625, 49285321956, 49045451459, 48804822518, 48563431362, 48321274063, 48078346538, 47834644489, 47590163618,
  47344899236, 47098846445, 46852000127, 46604354927, 46355905238, 46106645191, 45856568626, 45605669081, 45353939765, 45101373620,
  44847963089, 44593700199, 44338576522, 44082583129, 43825710539, 43567948664, 43309286736, 43049713256, 42789215808, 42527780984,
  42265394234, 42002039662, 41737699781, 41472355150, 41205983924, 40938561194, 40670057262, 40401077682, 40131630376, 39861701965,
  39591273464, 39320352816, 39048937139, 38777117129, 38504718485, 38231821494, 37958423143, 37684520380, 37410110109, 37135189193,
  36859754449, 36583802652, 36307324626, 36030322959, 35752794282, 35474735179, 35196142182, 34917011771, 34637334185, 34357111996,
  34076341522, 33795019039, 33513140737, 33230696295, 32947688272, 32664112704, 32379965535, 32095242658, 31809939896, 31524053007,
  31237577674, 30950502583, 30662830208, 30374556010, 30085675370, 29796183588, 29506075883, 29215435161, 28924329800, 28632578462,
  28340190759, 28047146412, 27753439920, 27459081071, 27164048777, 26868337245, 26572035591, 26275042623, 25977352160, 25678957926,
  25379853483, 25080032276, 24779487627, 24478229834, 24176234735, 23873495208, 23570003937, 23265771477, 22960772147, 22654998158,
  22348460218, 22041131389, 21733060864, 21424201783, 21114525892, 20804024185, 20492687384, 20180505993, 19867491122, 19553611860,
  19238857925, 18923218777, 18606683535, 18289263511, 17970924690, 17651655217, 17331442903, 17010309490, 16688225828, 16365126534,
  16041052156, 15715976222, 15389861617, 15062734200, 14734533811, 14405295874, 14074945994, 13743505371, 13410945214, 13077244701,
  12742387921, 12406350601, 12069107264, 11730639012, 11390922211, 11049932362, 10707645740, 10364030034, 10019081208, 9672743931,
  9324986374, 8975774978, 8625074010, 8272845276, 7919048995, 7563641612, 7206577702, 6847807926, 6487290838, 6124954574,
  5760737336, 5394572095, 5026385329, 4656096349, 4283616729, 3908847909, 3531684327, 3151994890, 2769638632, 2384453451,
  1996249761, 1604805041, 1209847631, 811045752, 407978939, 0]

private def eVec130 : List Nat :=
[0, 3878979, 7754549, 11626672, 15495313, 19360435, 23222003, 27079980, 30934330, 34785018,
  38632007, 42475261, 46314746, 50150424, 53982262, 57810222, 61634271, 65454371, 69270489, 73082588,
  76890634, 80694591, 84494425, 88290101, 92081583, 95868837, 99651828, 103430522, 107204883, 110974878,
  114740472, 118501630, 122258319, 126010503, 129758150, 133501225, 137239693, 140973521, 144702676, 148427123,
  152146829, 155861760, 159571882, 163277163, 166977568, 170673065, 174363620, 178049200, 181729773, 185405305,
  189075762, 192741114, 196401326, 200056366, 203706201, 207350800, 210990129, 214624156, 218252849, 221876177,
  225494105, 229106604, 232713641, 236315183, 239911200, 243501660, 247086530, 250665780, 254239378, 257807293,
  261369494, 264925949, 268476627, 272021497, 275560529, 279093692, 282620955, 286142286, 289657657, 293167035,
  296670392, 300167696, 303658917, 307144026, 310622992, 314095785, 317562375, 321022733, 324476829, 327924634,
  331366117, 334801250, 338230003, 341652347, 345068252, 348477691, 351880633, 355277050, 358666913, 362050194,
  365426864, 368796894, 372160256, 375516922, 378866863, 382210052, 385546459, 388876059, 392198821, 395514720,
  398823726, 402125813, 405420953, 408709119, 411990283, 415264419, 418531498, 421791495, 425044382, 428290132,
  431528719, 434760116, 437984296, 441201234, 444410902, 447613275, 450808326, 453996030, 457176360, 460349291,
  463514797, 466672852, 469823430, 472966507, 476102057, 479230054, 482350473, 485463290, 488568480, 491666017,
  494755876, 497838034, 500912466, 503979146, 507038052, 510089157, 513132439, 516167874, 519195436, 522215103,
  525226851, 528230656, 531226494, 534214342, 537194177, 540165975, 543129713, 546085369, 549032919, 551972340,
  554903610, 557826705, 560741605, 563648285, 566546724, 569436899, 572318789, 575192370, 578057623, 580914524,
  583763051, 586603184, 589434901, 592258180, 595073000, 597879339, 600677178, 603466494, 606247267, 609019476,
  611783101, 614538120, 617284514, 620022262, 622751344, 625471739, 628183428, 630886390, 633580607, 636266057,
  638942722, 641610582, 644269618, 646919810, 649561139, 652193586, 654817132, 657431758, 660037446, 662634176,
  665221931, 667800691, 670370439, 672931156, 675482824, 678025425, 680558941, 683083355, 685598648, 688104804,
  690601804, 693089631, 695568269, 698037699, 700497905, 702948870, 705390577, 707823009, 710246150, 712659983,
  715064492, 717459661, 719845473, 722221913, 724588964, 726946610, 729294836, 731633626, 733962965, 736282838,
  738593228, 740894121, 743185501, 745467355, 747739666, 750002420, 752255603, 754499200, 756733196, 758957578,
  761172330, 763377439, 765572892, 767758673, 769934769, 772101168, 774257854, 776404815, 778542037, 780669507,
  782787213, 784895140, 786993277, 789081610, 791160127, 793228814, 795287661, 797336654, 799375781, 801405031,
  803424390, 805433847, 807433391, 809423010, 811402692, 813372425, 815332200, 817282003, 819221824, 821151652,
  823071477, 824981287, 826881072, 828770821, 830650524, 832520170, 834379749, 836229251, 838068667, 839897985,
  841717198, 843526293, 845325263, 847114098, 848892788, 850661324, 852419698, 854167899, 855905920, 857633750,
  859351383, 861058809, 862756019, 864443006, 866119761, 867786276, 869442544, 871088555, 872724302, 874349779,
  875964976, 877569887, 879164505, 880748822, 882322830, 883886524, 885439896, 886982939, 888515647, 890038013,
  891550030, 893051693, 894542995, 896023930, 897494493, 898954676, 900404474, 901843882, 903272894, 904691505,
  906099709, 907497501, 908884876, 910261829, 911628355, 912984449, 914330106, 915665323, 916990094, 918304415,
  919608282, 920901691, 922184638, 923457118, 924719128, 925970665, 927211725, 928442304, 929662398, 930872006,
  932071123, 933259746, 934437873, 935605501, 936762626, 937909247, 939045361, 940170966, 941286058, 942390637,
  943484700, 944568244, 945641269, 946703772, 947755753, 948797208, 949828137, 950848539, 951858412, 952857756,
  953846568, 954824849, 955792598, 956749813, 957696495, 958632643, 959558256, 960473335, 961377878, 962271887,
  963155361, 964028301, 964890706, 965742577, 966583915, 967414720, 968234992, 969044734, 969843945, 970632627,
  971410780, 972178407, 972935508, 973682085, 974418139, 975143672, 975858686, 976563183, 977257165, 977940633,
  978613590, 979276039, 979927981, 980569419, 981200357, 981820795, 982430738, 983030189, 983619149, 984197623,
  984765614, 985323125, 985870159, 986406720, 986932812, 987448439, 987953603, 988448310, 988932564, 989406368,
  989869726, 990322644, 990765126, 991197176, 991618799, 992030000, 992430783, 992821155, 993201119, 993570681,
  993929846, 994278620, 994617008, 994945017, 995262650, 995569916, 995866818, 996153364, 996429559, 996695410,
  996950923, 997196104, 997430961, 997655498, 997869725, 998073646, 998267269, 998450601, 998623650, 998786421,
  998938924, 999081164, 999213150, 999334889, 999446389, 999547658, 999638703, 999719533, 999790156, 999850579,
  999900811, 999940861, 999970737, 999990447, 1000000000, 999999405, 999988671, 999967806, 999936821, 999895723,
  999844521, 999783227, 999711848, 999630394, 999538874, 999437299, 999325679, 999204022, 999072339, 998930641,
  998778936, 998617235, 998445549, 998263888, 998072263, 997870683, 997659160, 997437704, 997206327, 996965038,
  996713849, 996452771, 996181816, 995900994, 995610316, 995309795, 994999441, 994679267, 994349284, 994009503,
  993659937, 993300597, 992931496, 992552646, 992164059, 991765747, 991357722, 990939998, 990512586, 990075500,
  989628752, 989172356, 988706323, 988230667, 987745402, 987250540, 986746095, 986232081, 985708510, 985175396,
  984632754, 984080596, 983518937, 982947791, 982367172, 981777093, 981177570, 980568616, 979950247, 979322475,
  978685317, 978038786, 977382898, 976717667, 976043109, 975359238, 974666069, 973963618, 973251900, 972530930,
  971800725, 971061298, 970312667, 969554846, 968787852, 968011700, 967226407, 966431988, 965628460, 964815839,
  963994140, 963163381, 962323578, 961474748, 960616906, 959750070, 958874256, 957989482, 957095764, 956193119,
  955281564, 954361117, 953431794, 952493613, 951546591, 950590746, 949626094, 948652655, 947670444, 946679480,
  945679781, 944671365, 943654249, 942628451, 941593989, 940550882, 939499147, 938438803, 937369868, 936292360,
  935206298, 934111701, 933008585, 931896971, 930776877, 929648322, 928511323, 927365901, 926212073, 925049859,
  923879278, 922700348, 921513090, 920317521, 919113660, 917901529, 916681144, 915452526, 914215694, 912970668,
  911717466, 910456109, 909186615, 907909005, 906623298, 905329514, 904027671, 902717791, 901399893, 900073996,
  898740120, 897398286, 896048513, 894690822, 893325231, 891951761, 890570433, 889181266, 887784281, 886379497,
  884966935, 883546615, 882118560, 880682788, 879239322, 877788181, 876329389, 874862965, 873388932, 871907311,
  870418124, 868921392, 867417138, 865905384, 864386151, 862859463, 861325341, 859783809, 858234888, 856678601,
  855114971, 853544021, 851965774, 850380253, 848787481, 847187480, 845580275, 843965889, 842344344, 840715665,
  839079874, 837436996, 835787054, 834130072, 832466073, 830795081, 829117121, 827432215, 825740388, 824041664,
  822336066, 820623619, 818904348, 817178275, 815445425, 813705823, 811959492, 810206457, 808446743, 806680372,
  804907370, 803127761, 801341569, 799548819, 797749534, 795943740, 794131461, 792312722, 790487545, 788655957,
  786817981, 784973642, 783122965, 781265973, 779402691, 777533144, 775657356, 773775351, 771887155, 769992790,
  768092282, 766185656, 764272934, 762354143, 760429305, 758498447, 756561591, 754618762, 752669984, 750715282,
  748754680, 746788202, 744815873, 742837715, 740853755, 738864015, 736868520, 734867294, 732860360, 730847744,
  728829468, 726805558, 724776035, 722740926, 720700253, 718654040, 716602311, 714545090, 712482400, 710414265,
  708340709, 706261755, 704177426, 702087747, 699992740, 697892430, 695786839, 693675990, 691559907, 689438614,
  687312132, 685180487, 683043699, 680901793, 678754792, 676602717, 674445594, 672283443, 670116288, 667944151,
  665767055, 663585024, 661398078, 659206242, 657009536, 654807985, 652601609, 650390431, 648174489, 645953818,
  643728456, 641498438, 639263799, 637024577, 634780805, 632532519, 630279754, 628022544, 625760923, 623494925,
  621224585, 618949934, 616671007, 614387836, 612100454, 609808893, 607513186, 605213364, 602909459, 600601503,
  598289526, 595973560, 593653635, 591329781, 589002030, 586670410, 584334952, 581995685, 579652639, 577305842,
  574955324, 572601112, 570243236, 567881724, 565516603, 563147901, 560775646, 558399866, 556020586, 553637835,
  551251639, 548862025, 546469018, 544072645, 541672932, 539269904, 536863587, 534454006, 532041186, 529625153,
  527205931, 524783544, 522358017, 519929374, 517497639, 515062836, 512624988, 510184119, 507740252, 505293410,
  502843616, 500390892, 497935262, 495476747, 493015370, 490551153, 488084118, 485614285, 483141678, 480666316,
  478188222, 475707416, 473223920, 470737753, 468248937, 465757492, 463263438, 460766794, 458267582, 455765821,
  453261530, 450754729, 448245437, 445733674, 443219457, 440702807, 438183742, 435662281, 433138441, 430612242,
  428083701, 425552836, 423019666, 420484207, 417946479, 415406497, 412864280, 410319844, 407773207, 405224386,
  402673397, 400120257, 397564983, 395007591, 392448097, 389886518, 387322869, 384757167, 382189427, 379619664,
  377047896, 374474136, 371898401, 369320705, 366741063, 364159491, 361576003, 358990615, 356403340, 353814193,
  351223189, 348630341, 346035665, 343439174, 340840882, 338240803, 335638951, 333037099, 330435247, 327833395,
  325231543, 322629691, 320027839, 317425987, 314824135, 312222283, 309620431, 307018579, 304416727, 301814875,
  299213023, 296611171, 294009319, 291407467, 288805615, 286203763, 283601911, 281000059, 278398207, 275796355,
  273194503, 270592651, 267990799, 265388947, 262787095, 260185243, 257583391, 254981539, 252379687, 249777835,
  247175983, 244574131, 241972279, 239370427, 236768575, 234166723, 231564871, 228963019, 226361167, 223759315,
  221157463, 218555611, 215953759, 213351907, 210750055, 208148203, 205546351, 202944499, 200342647, 197740795,
  195138943, 192537091, 189935239, 187333387, 184731535, 182129683, 179527831, 176925979, 174324127, 171722275,
  169120423, 166518571, 163916719, 161314867, 158713015, 156111163, 153509311, 150907459, 148305607, 145703755,
  143101903, 140500051, 137898199, 135296347, 132694495, 130092643, 127490791, 124888939, 122287087, 119685235,
  117083383, 114481531, 111879679, 109277826, 106675973, 104074120, 101472267, 98870414, 96268561, 93666708,
  91064855, 88463002, 85861149, 83259296, 80657443, 78055590, 75453737, 72851884, 70250031, 67648178,
  65046325, 62444472, 59842619, 57240766, 54638913, 52037060, 49435207, 46833354, 44231501, 41629648,
  39027795, 36425942, 33824089, 31222236, 28620383, 26018530, 23416677, 20814824, 18212971, 15611118,
  13009265, 10407412, 7805559, 5203706, 2601853, 0]

private def u130 : List Nat :=
[0, 358167450, 715615394, 1072343833, 1428352767, 1783642196, 2138212120, 2492062539, 2845193453, 3197604862,
  3549296766, 3900269165, 4250522059, 4600055448, 4948869332, 5296963711, 5644338585, 5990993954, 6336929819, 6682146179,
  7026643034, 7370420384, 7713478229, 8055816569, 8397435404, 8738334734, 9078514559, 9417974879, 9756715694, 10094737004,
  10432038811, 10768621112, 11104483908, 11439627199, 11774050985, 12107755266, 12440740042, 12773005313, 13104551079, 13435377340,
  13765484096, 14094871347, 14423539093, 14751487335, 15078716072, 15405225304, 15731015031, 16056085253, 16380435970, 16704067182,
  17026978888, 17349171089, 17670643785, 17991396976, 18311430662, 18630744843, 18949339519, 19267214690, 19584370356, 19900806516,
  20216523172, 20531520322, 20845797967, 21159356107, 21472194741, 21784313870, 22095713494, 22406393612, 22716354225, 23025595333,
  23334116935, 23641919032, 23949001624, 24255364710, 24561008291, 24865932366, 25170136936, 25473622000, 25776387559, 26078433612,
  26379760160, 26680367202, 26980254739, 27279422770, 27577871296, 27875600316, 28172609831, 28468899840, 28764470344, 29059321342,
  29353452835, 29646864824, 29939557306, 30231530283, 30522783754, 30813317720, 31103132180, 31392227135, 31680602585, 31968258529,
  32255194968, 32541411902, 32826909330, 33111687253, 33395745671, 33679084584, 33961703992, 34243603895, 34524784293, 34805245186,
  35084986574, 35364008457, 35642310835, 35919893708, 36196757076, 36472900939, 36748325298, 37023030152, 37297015501, 37570281346,
  37842827686, 38114654522, 38385761853, 38656149680, 38925818003, 39194766822, 39462996136, 39730505946, 39997296251, 40263367052,
  40528718349, 40793350142, 41057262431, 41320455216, 41582928497, 41844682273, 42105716545, 42366031313, 42625626577, 42884502337,
  43142658593, 43400095345, 43656812593, 43912810337, 44168088577, 44422647313, 44676486544, 44929606271, 45182006494, 45433687213,
  45684648427, 45934890137, 46184412343, 46433215044, 46681298241, 46928661933, 47175306120, 47421230803, 47666435981, 47910921654,
  48154687822, 48397734486, 48640061644, 48881669297, 49122557444, 49362726086, 49602175222, 49840904853, 50078914978, 50316205597,
  50552776711, 50788628319, 51023760421, 51258173016, 51491866105, 51724839688, 51957093764, 52188628334, 52419443397, 52649538953,
  52878915003, 53107571546, 53335508582, 53562726111, 53789224133, 54015002647, 54240061654, 54464401154, 54688021146, 54910921631,
  55133102609, 55354564079, 55575306042, 55795328497, 56014631445, 56233214885, 56451078818, 56668223243, 56884648161, 57100353571,
  57315339474, 57529605870, 57743152758, 57955980139, 58168088013, 58379476380, 58590145240, 58800094593, 59009324440, 59217834780,
  59425625614, 59632696941, 59839048762, 60044681078, 60249593888, 60453787193, 60657260992, 60860015286, 61062050076, 61263365361,
  61463961142, 61663837419, 61862994192, 62061431462, 62259149228, 62456147491, 62652426252, 62847985510, 63042825266, 63236945520,
  63430346272, 63623027523, 63814989273, 64006231522, 64196754270, 64386557518, 64575641265, 64764005512, 64951650259, 65138575507,
  65324781255, 65510267504, 65695034253, 65879081503, 66062409254, 66245017506, 66426906259, 66608075513, 66788525268, 66968255523,
  67147266279, 67325557536, 67503129294, 67679981552, 67856114311, 68031527570, 68206221329, 68380195588, 68553450346, 68725985603,
  68897801359, 69068897614, 69239274367, 69408931618, 69577869367, 69746087613, 69913586356, 70080365595, 70246425330, 70411765561,
  70576386287, 70740287507, 70903469221, 71065931429, 71227674129, 71388697322, 71549001007, 71708585183, 71867449850, 72025595007,
  72183020653, 72339726789, 72495713413, 72650980525, 72805528124, 72959356210, 73112464783, 73264853842, 73416523386, 73567473415,
  73717703928, 73867214925, 74016006406, 74164078370, 74311430817, 74458063747, 74603977159, 74749171053, 74893645429, 75037400286,
  75180435625, 75322751445, 75464347746, 75605224528, 75745381791, 75884819536, 76023537762, 76161536470, 76298815659, 76435375331,
  76571215484, 76706336120, 76840737239, 76974418842, 77107380929, 77239623500, 77371146557, 77501950100, 77632034130, 77761398647,
  77890043653, 78017969148, 78145175133, 78271661610, 78397428579, 78522476042, 78646803999, 78770412452, 78893301403, 79015470852,
  79136920801, 79257651252, 79377662205, 79496953663, 79615525627, 79733378098, 79850511078, 79966924568, 80082618570, 80197593085,
  80311848115, 80425383662, 80538199727, 80650296311, 80761673416, 80872331044, 80982269195, 81091487871, 81199987073, 81307766803,
  81414827061, 81521167848, 81626789165, 81731691013, 81835873392, 81939336303, 82042079746, 82144103720, 82245408226, 82345993263,
  82445858831, 82545004930, 82643431558, 82741138715, 82838126400, 82934394611, 83029943347, 83124772606, 83218882386, 83312272686,
  83404943504, 83496894837, 83588126683, 83678639040, 83768431905, 83857505276, 83945859149, 84033493522, 84120408392, 84206603756,
  84292079611, 84376835953, 84460872780, 84544190088, 84626787874, 84708666135, 84789824867, 84870264067, 84949983732, 85028983859,
  85107264444, 85184825484, 85261666976, 85337788917, 85413191304, 85487874134, 85561837405, 85635081113, 85707605256, 85779409832,
  85850494839, 85920860274, 85990506135, 86059432421, 86127639130, 86195126260, 86261893811, 86327941781, 86393270169, 86457878975,
  86521768199, 86584937840, 86647387899, 86709118376, 86770129272, 86830420588, 86889992324, 86948844483, 87006977066, 87064390074,
  87121083511, 87177057378, 87232311679, 87286846417, 87340661595, 87393757217, 87446133286, 87497789807, 87548726785, 87598944224,
  87648442129, 87697220506, 87745279360, 87792618697, 87839238523, 87885138844, 87930319666, 87974780997, 88018522843, 88061545212,
  88103848110, 88145431545, 88186295525, 88226440057, 88265865150, 88304570811, 88342557048, 88379823869, 88416371283, 88452199297,
  88487307919, 88521697158, 88555367021, 88588317517, 88620548653, 88652060436, 88682852874, 88712925975, 88742279745, 88770914190,
  88798829317, 88826025132, 88852501640, 88878258846, 88903296754, 88927615368, 88951214692, 88974094727, 88996255476, 89017696939,
  89038419116, 89058422006, 89077705607, 89096269916, 89114114928, 89131240638, 89147647038, 89163334120, 89178301874, 89192550287,
  89206079346, 89218889036, 89230979340, 89242350241, 89253001720, 89262933758, 89272146335, 89280639429, 89288413019, 89295467084,
  89301801601, 89307416547, 89312311901, 89316487640, 89319943741, 89322680182, 89324696941, 89325993997, 89326571329, 89326428916,
  89325566738, 89323984776, 89321683011, 89318661425, 89314920002, 89310458725, 89305277579, 89299376551, 89292755627, 89285414795,
  89277354045, 89268573367, 89259072753, 89248852196, 89237911690, 89226251231, 89213870816, 89200770443, 89186950112, 89172409824,
  89157149581, 89141169388, 89124469250, 89107049174, 89088909169, 89070049245, 89050469413, 89030169687, 89009150082, 88987410614,
  88964951300, 88941772159, 88917873212, 88893254481, 88867915989, 88841857761, 88815079822, 88787582200, 88759364922, 88730428019,
  88700771520, 88670395458, 88639299865, 88607484774, 88574950220, 88541696239, 88507722866, 88473030138, 88437618093, 88401486769,
  88364636204, 88327066438, 88288777510, 88249769459, 88210042325, 88169596149, 88128430970, 88086546828, 88043943762, 88000621812,
  87956581017, 87911821415, 87866343044, 87820145941, 87773230143, 87725595684, 87677242599, 87628170921, 87578380681, 87527871909,
  87476644633, 87424698880, 87372034675, 87318652040, 87264550995, 87209731558, 87154193744, 87097937565, 87040963030, 86983270145,
  86924858913, 86865729332, 86805881398, 86745315102, 86684030431, 86622027367, 86559305887, 86495865963, 86431707562, 86366830646,
  86301235169, 86234921081, 86167888324, 86100136833, 86031666536, 85962477353, 85892569195, 85821941966, 85750595559, 85678529858,
  85605744737, 85532240059, 85458015675, 85383071423, 85307407129, 85231022605, 85153917646, 85076092032, 84997545523, 84918277902,
  84838288965, 84757578528, 84676146422, 84593992495, 84511116610, 84427518651, 84343198513, 84258156105, 84172391351, 84085904189,
  83998694570, 83910762459, 83822107834, 83732730685, 83642631014, 83551808834, 83460264171, 83367997060, 83275007549, 83181295694,
  83086861561, 82991705226, 82895826775, 82799226301, 82701903906, 82603859700, 82505093800, 82405606331, 82305397425, 82204467221,
  82102815863, 82000443501, 81897350291, 81793536395, 81689001977, 81583747208, 81477772263, 81371077319, 81263662558, 81155528169,
  81046674355, 80937101319, 80826809265, 80715798399, 80604068927, 80491621055, 80378454990, 80264570936, 80149969103, 80034649699,
  79918612930, 79801858999, 79684388107, 79566200452, 79447296229, 79327675629, 79207338839, 79086286042, 78964517416, 78842033135,
  78718833367, 78594918274, 78470288012, 78344942732, 78218882579, 78092107691, 77964618201, 77836414231, 77707495894, 77577863294,
  77447516527, 77316455678, 77184680820, 77052192017, 76918989320, 76785072770, 76650442393, 76515098205, 76379040205, 76242268382,
  76104782711, 75966583148, 75827669636, 75688042101, 75547700450, 75406644576, 75264874350, 75122389628, 74979190243, 74835276009,
  74690646720, 74545302146, 74399242035, 74252466112, 74104974077, 73956765604, 73807840341, 73658197909, 73507837899, 73356759873,
  73204963364, 73052447871, 72899212861, 72745257764, 72590581974, 72435184846, 72279065695, 72122223795, 71964658375, 71806368617,
  71647353656, 71487612575, 71327144403, 71165948112, 71004022613, 70841366752, 70677979306, 70513858979, 70349004397, 70183414101,
  70017086538, 69850020059, 69682212903, 69513663187, 69344368895, 69174327857, 69003537729, 68831995957, 68659704663, 68486666015,
  68312882061, 68138354688, 67963085828, 67787077377, 67610331914, 67432850657, 67254635433, 67075688031, 66896010204, 66715603665,
  66534470093, 66352611127, 66170028370, 65986723342, 65802697570, 65617952545, 65432489720, 65246310509, 65059416289, 64871808350,
  64683487994, 64494456483, 64304715042, 64114264856, 63923107022, 63731242648, 63538672803, 63345398517, 63151420780, 62956740543,
  62761358716, 62565276170, 62368493681, 62171012040, 61972831994, 61773954251, 61574379477, 61374108296, 61173141965, 60971482256,
  60769129535, 60566084237, 60362346639, 60157916973, 59952795544, 59746982493, 59540477915, 59333282590, 59125396514, 58916819635,
  58707551853, 58497593020, 58286942938, 58075601359, 57863568117, 57650842861, 57437425187, 57223314640, 57008510847, 56793013242,
  56576821203, 56359934196, 56142351483, 55924072710, 55705097165, 55485423925, 55265052005, 55043980355, 54822207861, 54599733502,
  54376556028, 54152674120, 53928086387, 53702791366, 53476787691, 53250073745, 53022647834, 52794508181, 52565653192, 52336081059,
  52105789486, 51874776507, 51643039967, 51410577442, 51177386724, 50943465164, 50708810401, 50473419522, 50237289798, 50000418302,
  49762801967, 49524437629, 49285321960, 49045451463, 48804822522, 48563431366, 48321274067, 48078346542, 47834644493, 47590163622,
  47344899240, 47098846449, 46852000131, 46604354931, 46355905242, 46106645195, 45856568630, 45605669085, 45353939769, 45101373624,
  44847963093, 44593700203, 44338576526, 44082583133, 43825710543, 43567948668, 43309286740, 43049713260, 42789215812, 42527780988,
  42265394238, 42002039666, 41737699785, 41472355154, 41205983928, 40938561198, 40670057266, 40401077685, 40131630379, 39861701968,
  39591273467, 39320352819, 39048937142, 38777117132, 38504718488, 38231821497, 37958423146, 37684520383, 37410110112, 37135189196,
  36859754452, 36583802655, 36307324629, 36030322962, 35752794285, 35474735182, 35196142185, 34917011774, 34637334188, 34357111999,
  34076341525, 33795019042, 33513140740, 33230696298, 32947688275, 32664112707, 32379965538, 32095242661, 31809939899, 31524053010,
  31237577677, 30950502586, 30662830211, 30374556013, 30085675373, 29796183591, 29506075886, 29215435164, 28924329803, 28632578465,
  28340190761, 28047146414, 27753439922, 27459081073, 27164048779, 26868337247, 26572035593, 26275042625, 25977352162, 25678957928,
  25379853485, 25080032278, 24779487629, 24478229836, 24176234737, 23873495210, 23570003939, 23265771479, 22960772149, 22654998160,
  22348460220, 22041131391, 21733060866, 21424201785, 21114525894, 20804024187, 20492687386, 20180505995, 19867491124, 19553611862,
  19238857927, 18923218779, 18606683537, 18289263513, 17970924692, 17651655219, 17331442905, 17010309492, 16688225830, 16365126536,
  16041052158, 15715976224, 15389861619, 15062734201, 14734533812, 14405295875, 14074945995, 13743505372, 13410945215, 13077244702,
  12742387922, 12406350602, 12069107265, 11730639013, 11390922212, 11049932363, 10707645741, 10364030035, 10019081209, 9672743932,
  9324986375, 8975774979, 8625074011, 8272845277, 7919048996, 7563641613, 7206577703, 6847807927, 6487290839, 6124954575,
  5760737337, 5394572096, 5026385330, 4656096350, 4283616730, 3908847910, 3531684328, 3151994891, 2769638633, 2384453452,
  1996249762, 1604805042, 1209847632, 811045753, 407978940, 0]

private def c169_out : List Nat :=
[0, 336618222, 672600509, 1007946579, 1342656150, 1676728942, 2010164675, 2342963069, 2675123846, 3006646728,
  3337531438, 3667777699, 3997385235, 4326353771, 4654683033, 4982372747, 5309422640, 5635832439, 5961601872, 6286730669,
  6611218559, 6935065273, 7258270542, 7580834097, 7902755671, 8224034997, 8544671809, 8864665841, 9184016829, 9502724508,
  9820788615, 10138208888, 10454985064, 10771116882, 11086604081, 11401446401, 11715643583, 12029195368, 12342101499, 12654361718,
  12965975768, 13276943394, 13587264340, 13896938352, 14205965176, 14514344559, 14822076249, 15129159993, 15435595541, 15741382642,
  16046521046, 16351010505, 16654850769, 16958041592, 17260582726, 17562473925, 17863714943, 18164305535, 18464245457, 18763534465,
  19062172316, 19360158768, 19657493579, 19954176509, 20250207317, 20545585763, 20840311609, 21134384616, 21427804546, 21720571163,
  22012684231, 22304143514, 22594948777, 22885099785, 23174596306, 23463438106, 23751624953, 24039156615, 24326032862, 24612253463,
  24897818189, 25182726811, 25466979101, 25750574831, 26033513774, 26315795704, 26597420395, 26878387622, 27158697161, 27438348789,
  27717342282, 27995677418, 28273353975, 28550371733, 28826730471, 29102429969, 29377470009, 29651850372, 29925570840, 30198631196,
  30471031223, 30742770706, 31013849430, 31284267180, 31554023742, 31823118903, 32091552451, 32359324173, 32626433859, 32892881297,
  33158666278, 33423788592, 33688248030, 33952044384, 34215177446, 34477647010, 34739452869, 35000594818, 35261072652, 35520886166,
  35780035156, 36038519419, 36296338753, 36553492956, 36809981826, 37065805163, 37320962766, 37575454436, 37829279974, 38082439182,
  38334931861, 38586757815, 38837916848, 39088408763, 39338233365, 39587390460, 39835879853, 40083701350, 40330854759, 40577339888,
  40823156544, 41068304537, 41312783676, 41556593770, 41799734631, 42042206069, 42284007897, 42525139927, 42765601971, 43005393843,
  43244515357, 43482966328, 43720746571, 43957855902, 44194294138, 44430061095, 44665156591, 44899580444, 45133332472, 45366412495,
  45598820333, 45830555806, 46061618735, 46292008942, 46521726249, 46750770478, 46979141453, 47206838998, 47433862937, 47660213095,
  47885889298, 48110891372, 48335219143, 48558872439, 48781851088, 49004154918, 49225783758, 49446737438, 49667015788, 49886618638,
  50105545820, 50323797165, 50541372506, 50758271676, 50974494509, 51190040838, 51404910499, 51619103326, 51832619155, 52045457823,
  52257619166, 52469103022, 52679909229, 52890037626, 53099488052, 53308260347, 53516354351, 53723769904, 53930506848, 54136565026,
  54341944279, 54546644451, 54750665386, 54954006927, 55156668920, 55358651209, 55559953641, 55760576062, 55960518318, 56159780258,
  56358361729, 56556262580, 56753482660, 56950021819, 57145879906, 57341056773, 57535552271, 57729366251, 57922498566, 58114949068,
  58306717611, 58497804049, 58688208236, 58877930027, 59066969277, 59255325841, 59442999577, 59629990341, 59816297990, 60001922382,
  60186863375, 60371120827, 60554694598, 60737584548, 60919790536, 61101312423, 61282150069, 61462303336, 61641772086, 61820556180,
  61998655482, 62176069854, 62352799159, 62528843261, 62704202024, 62878875313, 63052862992, 63226164927, 63398780983, 63570711027,
  63741954925, 63912512543, 64082383749, 64251568411, 64420066397, 64587877575, 64755001814, 64921438983, 65087188951, 65252251589,
  65416626767, 65580314356, 65743314228, 65905626253, 66067250304, 66228186254, 66388433975, 66547993341, 66706864225, 66865046502,
  67022540046, 67179344732, 67335460436, 67490887033, 67645624401, 67799672416, 67953030955, 68105699896, 68257679117, 68408968497,
  68559567915, 68709477251, 68858696385, 69007225198, 69155063571, 69302211385, 69448668523, 69594434867, 69739510300, 69883894706,
  70027587969, 70170589973, 70312900604, 70454519748, 70595447290, 70735683118, 70875227118, 71014079179, 71152239189, 71289707036,
  71426482610, 71562565801, 71697956500, 71832654597, 71966659984, 72099972552, 72232592195, 72364518805, 72495752277, 72626292504,
  72756139381, 72885292803, 73013752666, 73141518867, 73268591302, 73394969868, 73520654464, 73645644987, 73769941337, 73893543413,
  74016451114, 74138664341, 74260182995, 74381006977, 74501136189, 74620570533, 74739309912, 74857354229, 74974703387, 75091357291,
  75207315845, 75322578953, 75437146521, 75551018454, 75664194659, 75776675041, 75888459508, 75999547966, 76109940322, 76219636484,
  76328636360, 76436939858, 76544546886, 76651457352, 76757671166, 76863188236, 76968008471, 77072131780, 77175558073, 77278287258,
  77380319246, 77481653945, 77582291265, 77682231115, 77781473404, 77880018041, 77977864934, 78075013993, 78171465126, 78267218240,
  78362273244, 78456630044, 78550288547, 78643248660, 78735510288, 78827073338, 78917937714, 79008103322, 79097570066, 79186337852,
  79274406585, 79361776170, 79448446511, 79534417515, 79619689086, 79704261130, 79788133553, 79871306261, 79953779161, 80035552160,
  80116625165, 80196998084, 80276670825, 80355643298, 80433915411, 80511487075, 80588358200, 80664528698, 80739998481, 80814767461,
  80888835552, 80962202669, 81034868726, 81106833639, 81178097325, 81248659701, 81318520686, 81387680199, 81456138160, 81523894490,
  81590949111, 81657301946, 81722952919, 81787901954, 81852148977, 81915693915, 81978536696, 82040677248, 82102115502, 82162851388,
  82222884838, 82282215784, 82340844161, 82398769903, 82455992946, 82512513227, 82568330683, 82623445253, 82677856877, 82731565495,
  82784571049, 82836873481, 82888472734, 82939368753, 82989561482, 83039050867, 83087836854, 83135919390, 83183298424, 83229973904,
  83275945780, 83321214001, 83365778518, 83409639283, 83452796247, 83495249363, 83536998583, 83578043860, 83618385148, 83658022402,
  83696955575, 83735184622, 83772709497, 83809530156, 83845646553, 83881058644, 83915766384, 83949769727, 83983068629, 84015663044,
  84047552927, 84078738232, 84109218913, 84138994923, 84168066215, 84196432742, 84224094454, 84251051303, 84277303239, 84302850210,
  84327692165, 84351829051, 84375260813, 84397987396, 84420008743, 84441324795, 84461935492, 84481840772, 84501040572, 84519534825,
  84537323464, 84554406418, 84570783614, 84586454977, 84601420429, 84615679889, 84629233273, 84642080494, 84654221460, 84665656077,
  84676384246, 84686405864, 84695720824, 84704329014, 84712230317, 84719424610, 84725911764, 84731691645, 84736764112, 84741129016,
  84744786202, 84747735504, 84749976771, 84751509867, 84752334670, 84752451073, 84751858979, 84750558303, 84748548973, 84745830928,
  84742404118, 84738268503, 84733424056, 84727870760, 84721608608, 84714637603, 84706957759, 84698569099, 84689471657, 84679665475,
  84669150605, 84657927109, 84645995056, 84633354525, 84620005603, 84605948386, 84591182980, 84575709498, 84559528060, 84542638795,
  84525041839, 84506737336, 84487725435, 84468006295, 84447580079, 84426446957, 84404607107, 84382060712, 84358807961, 84334849050,
  84310184180, 84284813557, 84258737394, 84231955909, 84204469325, 84176277869, 84147381773, 84117781277, 84087476623, 84056468056,
  84024755825, 83992340185, 83959221394, 83925399713, 83890875407, 83855648744, 83819719996, 83783089437, 83745757344, 83707723997,
  83668989679, 83629554674, 83589419270, 83548583755, 83507048420, 83464813558, 83421879462, 83378246428, 83333914753, 83288884734,
  83243156669, 83196730858, 83149607600, 83101787196, 83053269947, 83004056152, 82954146112, 82903540127, 82852238496, 82800241519,
  82747549493, 82694162719, 82640081502, 82585306145, 82529836949, 82473674213, 82416818234, 82359269306, 82301027721, 82242093768,
  82182467736, 82122149910, 82061140572, 81999440000, 81937048469, 81873966248, 81810193603, 81745730796, 81680578084, 81614735719,
  81548203947, 81480983011, 81413073147, 81344474586, 81275187553, 81205212267, 81134548943, 81063197789, 80991159006, 80918432789,
  80845019324, 80770918791, 80696131361, 80620657198, 80544496456, 80467649282, 80390115813, 80311896177, 80232990493, 80153398870,
  80073121406, 79992158190, 79910509300, 79828174803, 79745154755, 79661449198, 79577058163, 79491981669, 79406219721, 79319772311,
  79232639416, 79144821001, 79056317014, 78967127388, 78877252041, 78786690875, 78695443774, 78603510604, 78510891214, 78417585433,
  78323593072, 78228913921, 78133547749, 78037494305, 77940753313, 77843324475, 77745207468, 77646401943, 77546907524, 77446723808,
  77345850363, 77244286725, 77142032399, 77039086857, 76935449535, 76831119831, 76726097104, 76620380671, 76513969805, 76406863730,
  76299061622, 76190562601, 76081365728, 75971470000, 75860874346, 75749577617, 75637578579, 75524875902, 75411468147, 75297353741,
  75182534560, 75067012823, 74950790898, 74833870580, 74716253642, 74597941811, 74478936818, 74359240373, 74238854164, 74117779859,
  73996019078, 73873573446, 73750444567, 73626634024, 73502143378, 73376974142, 73251127782, 73124605796, 72997409715, 72869540940,
  72741000823, 72611790805, 72481912279, 72351366643, 72220155417, 72088279899, 71955741338, 71822540990, 71688680147, 71554160021,
  71418981804, 71283146665, 71146655751, 71009510189, 70871711113, 70733259635, 70594156816, 70454403694, 70314001317, 70172950710,
  70031252939, 69888908984, 69745919708, 69602286015, 69458008787, 69313089438, 69167528341, 69021326342, 68874484265, 68727002911,
  68578883057, 68430125458, 68280730844, 68130699924, 67980033346, 67828731771, 67676795836, 67524226153, 67371023311, 67217187874,
  67062720345, 66907621240, 66751891049, 66595530237, 66438539245, 66280918449, 66122668238, 65963788976, 65804281000, 65644144622,
  65483380126, 65321987769, 65159967783, 64997320329, 64834045583, 64670143694, 64505614781, 64340458935, 64174676219, 64008267185,
  63841232787, 63673572900, 63505287456, 63336376269, 63166839120, 62996675850, 62825886176, 62654469782, 62482426882, 62309757089,
  62136459981, 61962535103, 61787981964, 61612800037, 61436988759, 61260547630, 61083476010, 60905773222, 60727438549, 60548471340,
  60368870797, 60188636080, 60007766417, 59826260881, 59644118842, 59461339397, 59277921479, 59093863976, 58909165727, 58723825522,
  58537842222, 58351214514, 58163941031, 57976020351, 57787450997, 57598231567, 57408360466, 57217836039, 57026656567, 56834820471,
  56642326008, 56449171058, 56255353754, 56060872084, 55865723827, 55669906929, 55473418991, 55276257838, 55078420868, 54879905619,
  54680709473, 54480829705, 54280263511, 54079007960, 53877059987, 53674416434, 53471074021, 53267029342, 53062278871, 52856818910,
  52650645761, 52443755419, 52236143713, 52027806300, 51818738648, 51608936028, 51398393502, 51187105902, 50975067822, 50762273596,
  50548717345, 50334392799, 50119293358, 49903412063, 49686741561, 49469274063, 49251001302, 49031914473, 48812004198, 48591260376,
  48369672127, 48147227671, 47923914172, 47699717544, 47474622163, 47248610515, 47021662657, 46793754555, 46565456912, 46336829567,
  46107899766, 45878573088, 45648847730, 45418717603, 45188185132, 44957248458, 44725905701, 44494154960, 44261989928, 44029413056,
  43796422383, 43563015928, 43329191689, 43094943120, 42860263592, 42625160147, 42389639912, 42153682276, 41917280380, 41680450771,
  41443186558, 41205490280, 40967383626, 40728830821, 40489824721, 40250367818, 40010467539, 39770111679, 39529297808, 39288023458,
  39046286151, 38804083367, 38561417661, 38318286483, 38074682080, 37830601796, 37586048219, 37341018661, 37095521041, 36849541978,
  36603062484, 36356090499, 36108623138, 35860751095, 35612300066, 35363350334, 35113898884, 34863942661, 34613478566, 34362503458,
  34111014152, 33859007419, 33606474080, 33353416720, 33099831967, 32845716400, 32591066549, 32335878890, 32080143657, 31823863420,
  31567034493, 31309653147, 31051715569, 30793211434, 30534143297, 30274507189, 30014299051, 29753514770, 29492150166, 29230200991,
  28967662925, 28704524649, 28440788631, 28176450328, 27911505116, 27645948290, 27379775063, 27113068336, 26845896482, 26578078157,
  26309622967, 26040510627, 25770735632, 25500307762, 25229205923, 24957424314, 24685052047, 24411987921, 24138225749, 23863759248,
  23588581973, 23312687361, 23036068727, 22758736360, 22480666090, 22201850787, 21922283126, 21641973652, 21360896677, 21079044401,
  20796427523, 20513019095, 20228868299, 19943928266, 19658170729, 19371586672, 19084166805, 18795901619, 18506802212, 18216837660,
  17925997668, 17634271681, 17341648805, 17048140336, 16753712244, 16458352657, 16162049369, 15864824105, 15566647697, 15267454742,
  14967285769, 14666114285, 14363903153, 14060678210, 13756379272, 13451041738, 13144591186, 12837048790, 12528385729, 12218581150,
  11907619111, 11595475304, 11282124215, 10967546910, 10651719713, 10334618081, 10016218243, 9696487840, 9375422781, 9052967680,
  8729090646, 8403758055, 8076934101, 7748580512, 7418657422, 7087121184, 6753926270, 6419023229, 6082370488, 5743896043,
  5403537938, 5061228965, 4716895398, 4370456311, 4021823003, 3670896587, 3317571113, 2961715008, 2603186710, 2241823350,
  1877434318, 1509795662, 1138633572, 763612688, 384305382, 0]

private def c170_m0 : List Nat :=
[0, 303186878, 605770427, 907750596, 1209127333, 1509900587, 1810070306, 2109636440, 2408598937, 2706957746,
  3004712817, 3301864099, 3598411541, 3894355093, 4189694704, 4484430325, 4778561905, 5072089394, 5365012742, 5657331900,
  5949046818, 6240157447, 6530663737, 6820565639, 7109863104, 7398556083, 7686644527, 7974128387, 8261007615, 8547282163,
  8832951981, 9118017022, 9402477238, 9686332580, 9969583001, 10252228453, 10534268889, 10815704261, 11096534521, 11376759623,
  11656379519, 11935394163, 12213803507, 12491607505, 12768806111, 13045399278, 13321386960, 13596769110, 13871545683, 14145716633,
  14419281914, 14692241480, 14964595286, 15236343287, 15507485438, 15778021693, 16047952008, 16317276338, 16585994638, 16854106864,
  17121612972, 17388512918, 17654806657, 17920494146, 18185575341, 18450050198, 18713918675, 18977180728, 19239836313, 19501885388,
  19763327911, 20024163838, 20284393127, 20544015736, 20803031623, 21061440746, 21319243063, 21576438532, 21833027112, 22089008762,
  22344383440, 22599151106, 22853311719, 23106865238, 23359811623, 23612150833, 23863882828, 24115007569, 24365525016, 24615435129,
  24864737868, 25113433195, 25361521070, 25609001455, 25855874311, 26102139599, 26347797281, 26592847319, 26837289675, 27081124312,
  27324351191, 27566970276, 27808981529, 28050384913, 28291180391, 28531367926, 28770947482, 29009919023, 29248282513, 29486037916,
  29723185196, 29959724317, 30195655244, 30430977942, 30665692376, 30899798511, 31133296313, 31366185747, 31598466779, 31830139375,
  32061203501, 32291659123, 32521506208, 32750744723, 32979374634, 33207395908, 33434808513, 33661612416, 33887807585, 34113393987,
  34338371591, 34562740364, 34786500275, 35009651292, 35232193384, 35454126520, 35675450668, 35896165798, 36116271879, 36335768880,
  36554656771, 36772935522, 36990605103, 37207665483, 37424116633, 37639958523, 37855191123, 38069814404, 38283828337, 38497232893,
  38710028042, 38922213756, 39133790005, 39344756761, 39555113995, 39764861679, 39973999784, 40182528281, 40390447143, 40597756341,
  40804455847, 41010545633, 41216025671, 41420895933, 41625156392, 41828807019, 42031847787, 42234278669, 42436099637, 42637310664,
  42837911722, 43037902784, 43237283823, 43436054812, 43634215724, 43831766533, 44028707211, 44225037732, 44420758069, 44615868196,
  44810368087, 45004257715, 45197537054, 45390206078, 45582264761, 45773713078, 45964551003, 46154778510, 46344395574, 46533402170,
  46721798272, 46909583856, 47096758897, 47283323370, 47469277250, 47654620513, 47839353135, 48023475092, 48206986360, 48389886915,
  48572176734, 48753855794, 48934924071, 49115381542, 49295228184, 49474463975, 49653088893, 49831102915, 50008506020, 50185298185,
  50361479389, 50537049611, 50712008829, 50886357023, 51060094172, 51233220256, 51405735255, 51577639148, 51748931916, 51919613540,
  52089684000, 52259143278, 52427991354, 52596228211, 52763853830, 52930868194, 53097271285, 53263063085, 53428243578, 53592812747,
  53756770575, 53920117047, 54082852146, 54244975857, 54406488164, 54567389053, 54727678509, 54887356517, 55046423064, 55204878135,
  55362721717, 55519953797, 55676574362, 55832583400, 55987980898, 56142766844, 56296941227, 56450504035, 56603455257, 56755794883,
  56907522902, 57058639304, 57209144079, 57359037218, 57508318712, 57656988551, 57805046727, 57952493232, 58099328058, 58245551197,
  58391162642, 58536162385, 58680550420, 58824326740, 58967491339, 59110044211, 59251985350, 59393314751, 59534032408, 59674138317,
  59813632472, 59952514870, 60090785506, 60228444376, 60365491476, 60501926802, 60637750352, 60772962122, 60907562109, 61041550310,
  61174926723, 61307691345, 61439844174, 61571385207, 61702314443, 61832631880, 61962337515, 62091431347, 62219913375, 62347783597,
  62475042011, 62601688616, 62727723410, 62853146392, 62977957561, 63102156915, 63225744452, 63348720171, 63471084070, 63592836148,
  63713976402, 63834504831, 63954421432, 64073726203, 64192419142, 64310500245, 64427969510, 64544826933, 64661072511, 64776706240,
  64891728115, 65006138131, 65119936284, 65233122567, 65345696975, 65457659500, 65569010136, 65679748874, 65789875705, 65899390621,
  66008293611, 66116584664, 66224263769, 66331330914, 66437786087, 66543629276, 66648860468, 66753479649, 66857486806, 66960881925,
  67063664993, 67165835996, 67267394920, 67368341752, 67468676477, 67568399082, 67667509553, 67766007877, 67863894040, 67961168030,
  68057829833, 68153879437, 68249316830, 68344142000, 68438354936, 68531955627, 68624944062, 68717320231, 68809084125, 68900235735,
  68990775052, 69080702068, 69170016776, 69258719169, 69346809241, 69434286987, 69521152402, 69607405482, 69693046224, 69778074625,
  69862490683, 69946294398, 70029485769, 70112064796, 70194031481, 70275385825, 70356127832, 70436257505, 70515774849, 70594679869,
  70672972572, 70750652964, 70827721054, 70904176850, 70980020362, 71055251600, 71129870576, 71203877302, 71277271791, 71350054057,
  71422224115, 71493781980, 71564727670, 71635061201, 71704782592, 71773891862, 71842389030, 71910274118, 71977547147, 72044208139,
  72110257118, 72175694107, 72240519132, 72304732218, 72368333391, 72431322678, 72493700107, 72555465707, 72616619506, 72677161535,
  72737091824, 72796410404, 72855117308, 72913212568, 72970696217, 73027568289, 73083828818, 73139477839, 73194515388, 73248941501,
  73302756214, 73355959564, 73408551589, 73460532326, 73511901814, 73562660091, 73612807196, 73662343168, 73711268046, 73759581870,
  73807284680, 73854376515, 73900857415, 73946727420, 73991986570, 74036634905, 74080672465, 74124099290, 74166915419, 74209120891,
  74250715746, 74291700022, 74332073758, 74371836991, 74410989760, 74449532101, 74487464052, 74524785648, 74561496924, 74597597915,
  74633088654, 74667969174, 74702239508, 74735899686, 74768949738, 74801389693, 74833219579, 74864439422, 74895049247, 74925049078,
  74954438937, 74983218845, 75011388820, 75038948880, 75065899040, 75092239313, 75117969711, 75143090244, 75167600918, 75191501739,
  75214792709, 75237473827, 75259545092, 75281006497, 75301858035, 75322099694, 75341731459, 75360753313, 75379165235, 75396967200,
  75414159180, 75430741142, 75446713050, 75462074864, 75476826538, 75490968022, 75504499262, 75517420198, 75529730766, 75541430894,
  75552520506, 75562999519, 75572867844, 75582125385, 75590772039, 75598807694, 75606232230, 75613045519, 75619247423, 75624837814,
  75629816572, 75634183588, 75637938767, 75641082020, 75643613268, 75645532440, 75646839473, 75647534312, 75647616909, 75647087224,
  75645945225, 75644190886, 75641824190, 75638845126, 75635253689, 75631049882, 75626233714, 75620805199, 75614764359, 75608111222,
  75600845821, 75592968195, 75584478388, 75575376450, 75565662439, 75555336416, 75544398448, 75532848606, 75520686967, 75507913611,
  75494528624, 75480532095, 75465924118, 75450704790, 75434874213, 75418432493, 75401379738, 75383716060, 75365441575, 75346556403,
  75327060666, 75306954489, 75286238001, 75264911332, 75242974615, 75220427988, 75197271590, 75173505560, 75149130041, 75124145178,
  75098551116, 75072348003, 75045535988, 75018115222, 74990085857, 74961448046, 74932201943, 74902347702, 74871885479, 74840815431,
  74809137713, 74776852483, 74743959897, 74710460112, 74676353286, 74641639574, 74606319133, 74570392119, 74533858686, 74496718989,
  74458973181, 74420621414, 74381663840, 74342100608, 74301931866, 74261157760, 74219778435, 74177794034, 74135204697, 74092010566,
  74048211786, 74003808498, 73958800840, 73913188948, 73866972954, 73820152986, 73772729168, 73724701621, 73676070465, 73626835814,
  73576997779, 73526556465, 73475511973, 73423864398, 73371613831, 73318760357, 73265304055, 73211245000, 73156583259, 73101318894,
  73045451961, 72988982509, 72931910580, 72874236211, 72815959432, 72757080267, 72697598732, 72637514835, 72576828576, 72515539946,
  72453648930, 72391155501, 72328059625, 72264361259, 72200060349, 72135156832, 72069650635, 72003541674, 71936829856, 71869515076,
  71801597219, 71733076157, 71663951751, 71594223849, 71523892286, 71452956885, 71381417455, 71309273791, 71236525674, 71163172871,
  71089215133, 71014652195, 70939483777, 70863709582, 70787329296, 70710342586, 70632749102, 70554548474, 70475740313, 70396324210,
  70316299735, 70235666436, 70154423838, 70072571442, 69990108726, 69907035141, 69823350111, 69739053033, 69654143274, 69568620171,
  69482483030, 69395731123, 69308363685, 69220379916, 69131778976, 69042559983, 68952722011, 68862264087, 68771185188, 68679484236,
  68587160096, 68494211569, 68400637387, 68306436207, 68211606600, 68116147043, 68020055904, 67923331419, 67825975032, 67727988169,
  67629372600, 67530130243, 67430262451, 67329770558, 67228655854, 67126919636, 67024563182, 66921587752, 66817994587, 66713784884,
  66608959846, 66503520660, 66397468492, 66290804490, 66183529758, 66075645353, 65967152367, 65858051929, 65748345039, 65638032651,
  65527115811, 65415595518, 65303472780, 65190748727, 65077424272, 64963500280, 64848977626, 64733857223, 64618139908, 64501826498,
  64384917790, 64267414563, 64149317576, 64030627599, 63911345381, 63791471623, 63671007005, 63549952219, 63428307937, 63306074872,
  63183253657, 63059844807, 62935848882, 62811266421, 62686098494, 62560345139, 62434006866, 62307084165, 62179577504, 62051487331,
  61922814072, 61793558133, 61663719897, 61533299692, 61402297859, 61270714717, 61138550563, 61005805671, 60872480295, 60738574627,
  60604088876, 60469023226, 60333377839, 60197152853, 60060348344, 59922964404, 59785001101, 59646458477, 59507336552, 59367635319,
  59227354747, 59086494780, 58945055296, 58803036187, 58660437321, 58517258537, 58373499649, 58229160444, 58084241196, 57938742582,
  57792664207, 57646005736, 57498766715, 57350946661, 57202545151, 57053561641, 56903995556, 56753846849, 56603114877, 56451798964,
  56299898403, 56147412452, 55994340334, 55840681239, 55686434421, 55531598996, 55376174045, 55220158610, 55063551800, 54906352579,
  54748559872, 54590172672, 54431189820, 54271610453, 54111433437, 53950657479, 53789281240, 53627303334, 53464722329, 53301536865,
  53137745408, 52973346374, 52808338125, 52642718968, 52476487288, 52309641278, 52142179073, 51974098746, 51805398510, 51636076416,
  51466130143, 51295557621, 51124356636, 50952524770, 50780059770, 50606959044, 50433220221, 50258840507, 50083817250, 49908147644,
  49731828775, 49554857654, 49377231167, 49198946067, 49019999015, 48840386552, 48660105096, 48479150946, 48297520232, 48115209083,
  47932213324, 47748528619, 47564150458, 47379074147, 47193294795, 47006807306, 46819606356, 46631686385, 46443041574, 46253665895,
  46063552931, 45872695939, 45681087820, 45488721083, 45295587805, 45101679588, 44906987501, 44711502043, 44515212995, 44318109366,
  44120179270, 43921409770, 43721786689, 43521294322, 43319915084, 43117628977, 42914411935, 42710807092, 42506812708, 42302488622,
  42097862080, 41892838660, 41687416560, 41481589692, 41275360480, 41068727065, 40861687566, 40654240084, 40446378311, 40238104697,
  40029417283, 39820314086, 39610793105, 39400847795, 39190471526, 38979671340, 38768454364, 38556799987, 38344701350, 38132175000,
  37919214046, 37705821026, 37492017631, 37277768085, 37063065244, 36847911600, 36632314580, 36416261979, 36199751367, 35982780276,
  35765346228, 35547446703, 35329084255, 35110256336, 34890955192, 34671178167, 34450927849, 34230201549, 34009007188, 33787331383,
  33565155148, 33342486421, 33119322319, 32895753534, 32671605763, 32446959290, 32221811099, 31996158135, 31769997299, 31543325450,
  31316139403, 31088435929, 30860205849, 30631451748, 30402170254, 30172357946, 29942011353, 29711126953, 29479694979, 29247718000,
  29015192332, 28782114244, 28548479925, 28314279048, 28079514169, 27844181320, 27608276440, 27371795417, 27134734072, 26897088156,
  26658853349, 26420018332, 26180585573, 25940550529, 25699908576, 25458655009, 25216785041, 24974381573, 24731512978, 24487997911,
  24243845980, 23999036899, 23753565162, 23507440550, 23260641969, 23013163619, 22765094610, 22516333743, 22266874830, 22016711588,
  21765837572, 21514246219, 21261930843, 21008901735, 20755134724, 20500622679, 20245358276, 19989352061, 19732578345, 19475029328,
  19216715709, 18957610539, 18697763002, 18437126228, 18175671950, 17913391151, 17650274542, 17386312615, 17121516467, 16855855174,
  16589318441, 16321895713, 16053576095, 15784370884, 15514246051, 15243189723, 14971189694, 14698267689, 14424394539, 14149504843,
  13873639129, 13596770904, 13318863031, 13039941347, 12759945668, 12478911392, 12196764099, 11913524961, 11629165159, 11343663838,
  11057005057, 10769164508, 10480116678, 10189842631, 9898318692, 9605520319, 9311423740, 9015996595, 8719234795, 8421082952,
  8121509177, 7820479844, 7517959149, 7213908818, 6908288987, 6601056008, 6292164353, 5981564571, 5669215089, 5355043903,
  5038989057, 4720983343, 4400953035, 4078817207, 3754487158, 3427864001, 3098841785, 2767288939, 2433063900, 2096003798,
  1755918025, 1412582627, 1065723796, 715006171, 360002124, 0]

private def c170_out : List Nat :=
[0, 300194061, 599788242, 898782518, 1197176865, 1494971257, 1792165670, 2088760079, 2384754459, 2680148785,
  2974943033, 3269137179, 3562731198, 3855725065, 4148118757, 4439912249, 4731105516, 5021698535, 5311691281, 5601083730,
  5889875858, 6178067642, 6465659057, 6752650079, 7039040685, 7324830850, 7610020552, 7894609766, 8178598469, 8461986637,
  8744774247, 9026961275, 9308547698, 9589533492, 9869918635, 10149703103, 10428886873, 10707469921, 10985452225, 11262833762,
  11539614509, 11815794443, 12091373541, 12366351780, 12640729138, 12914505592, 13187681120, 13460255699, 13732229306, 14003601919,
  14274373516, 14544544075, 14814113573, 15083081989, 15351449300, 15619215484, 15886380520, 16152944386, 16418907059, 16684268518,
  16949028742, 17213187709, 17476745397, 17739701786, 18002056853, 18263810578, 18524962939, 18785513915, 19045463486, 19304811630,
  19563558326, 19821703554, 20079247293, 20336189522, 20592530221, 20848269369, 21103406947, 21357942933, 21611877308, 21865210051,
  22117941143, 22370070563, 22621598292, 22872524310, 23122848597, 23372571134, 23621691902, 23870210881, 24118128051, 24365443394,
  24612156891, 24858268522, 25103778269, 25348686113, 25592992035, 25836696017, 26079798040, 26322298086, 26564196136, 26805492173,
  27046186178, 27286278133, 27525768021, 27764655824, 28002941524, 28240625103, 28477706544, 28714185830, 28950062944, 29185337868,
  29420010586, 29654081080, 29887549334, 30120415331, 30352679055, 30584340488, 30815399615, 31045856419, 31275710884, 31504962994,
  31733612734, 31961660087, 32189105037, 32415947569, 32642187667, 32867825316, 33092860500, 33317293204, 33541123413, 33764351112,
  33986976285, 34208998918, 34430418996, 34651236504, 34871451428, 35091063753, 35310073464, 35528480548, 35746284989, 35963486774,
  36180085888, 36396082317, 36611476047, 36826267064, 37040455354, 37254040903, 37467023698, 37679403724, 37891180968, 38102355416,
  38312927054, 38522895869, 38732261847, 38941024974, 39149185236, 39356742620, 39563697113, 39770048701, 39975797370, 40180943106,
  40385485896, 40589425727, 40792762584, 40995496455, 41197627325, 41399155181, 41600080009, 41800401796, 42000120528, 42199236192,
  42397748774, 42595658260, 42792964636, 42989667889, 43185768006, 43381264973, 43576158776, 43770449402, 43964136837, 44157221067,
  44349702079, 44541579860, 44732854396, 44923525673, 45113593678, 45303058398, 45491919820, 45680177930, 45867832714, 46054884160,
  46241332254, 46427176984, 46612418336, 46797056297, 46981090854, 47164521995, 47347349707, 47529573976, 47711194791, 47892212139,
  48072626007, 48252436383, 48431643254, 48610246609, 48788246435, 48965642721, 49142435454, 49318624623, 49494210217, 49669192224,
  49843570632, 50017345430, 50190516608, 50363084154, 50535048058, 50706408308, 50877164895, 51047317808, 51216867037, 51385812572,
  51554154403, 51721892520, 51889026914, 52055557576, 52221484496, 52386807666, 52551527076, 52715642718, 52879154584, 53042062666,
  53204366955, 53366067444, 53527164125, 53687656991, 53847546034, 54006831248, 54165512626, 54323590161, 54481063847, 54637933677,
  54794199646, 54949861748, 55104919978, 55259374330, 55413224799, 55566471381, 55719114071, 55871152864, 56022587756, 56173418744,
  56323645823, 56473268991, 56622288243, 56770703577, 56918514990, 57065722480, 57212326043, 57358325678, 57503721383, 57648513156,
  57792700995, 57936284899, 58079264867, 58221640898, 58363412991, 58504581145, 58645145360, 58785105636, 58924461972, 59063214369,
  59201362827, 59338907346, 59475847927, 59612184570, 59747917277, 59883046048, 60017570884, 60151491787, 60284808757, 60417521797,
  60549630907, 60681136090, 60812037346, 60942334678, 61072028087, 61201117575, 61329603144, 61457484795, 61584762531, 61711436353,
  61837506263, 61962972262, 62087834352, 62212092535, 62335746812, 62458797185, 62581243654, 62703086221, 62824324887, 62944959653,
  63064990519, 63184417486, 63303240553, 63421459721, 63539074989, 63656086356, 63772493821, 63888297383, 64003497040, 64118092789,
  64232084628, 64345472553, 64458256561, 64570436648, 64682012808, 64792985036, 64903353326, 65013117671, 65122278064, 65230834495,
  65338786956, 65446135436, 65552879925, 65659020412, 65764556885, 65869489332, 65973817740, 66077542097, 66180662389, 66283178603,
  66385090725, 66486398741, 66587102637, 66687202399, 66786698014, 66885589467, 66983876743, 67081559829, 67178638711, 67275113376,
  67370983809, 67466249998, 67560911929, 67654969589, 67748422966, 67841272048, 67933516822, 68025157278, 68116193404, 68206625190,
  68296452625, 68385675700, 68474294406, 68562308734, 68649718677, 68736524227, 68822725377, 68908322121, 68993314453, 69077702368,
  69161485862, 69244664931, 69327239573, 69409209785, 69490575565, 69571336913, 69651493829, 69731046313, 69809994367, 69888337993,
  69966077194, 70043211973, 70119742335, 70195668286, 70270989831, 70345706977, 70419819732, 70493328104, 70566232102, 70638531736,
  70710227017, 70781317957, 70851804568, 70921686862, 70990964854, 71059638558, 71127707990, 71195173166, 71262034102, 71328290816,
  71393943327, 71458991653, 71523435815, 71587275832, 71650511726, 71713143519, 71775171233, 71836594891, 71897414516, 71957630134,
  72017241769, 72076249446, 72134653192, 72192453033, 72249648997, 72306241111, 72362229404, 72417613905, 72472394643, 72526571647,
  72580144948, 72633114576, 72685480563, 72737242939, 72788401736, 72838956986, 72888908721, 72938256973, 72987001774, 73035143157,
  73082681155, 73129615800, 73175947125, 73221675163, 73266799946, 73311321507, 73355239878, 73398555091, 73441267179, 73483376173,
  73524882104, 73565785004, 73606084903, 73645781831, 73684875818, 73723366893, 73761255084, 73798540420, 73835222927, 73871302631,
  73906779558, 73941653733, 73975925178, 74009593917, 74042659971, 74075123360, 74106984103, 74138242217, 74168897719, 74198950623,
  74228400943, 74257248691, 74285493876, 74313136507, 74340176590, 74366614129, 74392449126, 74417681581, 74442311493, 74466338856,
  74489763664, 74512585907, 74534805573, 74556422647, 74577437111, 74597848944, 74617658122, 74636864617, 74655468399, 74673469432,
  74690867679, 74707663097, 74723855639, 74739445255, 74754431890, 74768815483, 74782595970, 74795773281, 74808347341, 74820318069,
  74831685377, 74842449173, 74852609357, 74862165822, 74871118453, 74879467130, 74887211721, 74894352088, 74900888082, 74906819564,
  74912146403, 74916868479, 74920985686, 74924497924, 74927405102, 74929707138, 74931403956, 74932495490, 74932981681, 74932862477,
  74932137833, 74930807712, 74928872084, 74926330925, 74923184219, 74919431956, 74915074131, 74910110748, 74904541815, 74898367347,
  74891587364, 74884201891, 74876210961, 74867614610, 74858412882, 74848605826, 74838193495, 74827175946, 74815553243, 74803325453,
  74790492647, 74777054901, 74763012295, 74748364912, 74733112840, 74717256171, 74700794999, 74683729423, 74666059544, 74647785466,
  74628907298, 74609425152, 74589339141, 74568649381, 74547355990, 74525459093, 74502958812, 74479855274, 74456148605, 74431838936,
  74406926397, 74381411121, 74355293243, 74328572899, 74301250225, 74273325359, 74244798440, 74215669608, 74185939003, 74155606766,
  74124673039, 74093137963, 74061001679, 74028264329, 73994926055, 73960986998, 73926447298, 73891307096, 73855566531, 73819225742,
  73782284866, 73744744041, 73706603402, 73667863083, 73628523216, 73588583932, 73548045360, 73506907626, 73465170856, 73422835176,
  73379900714, 73336367596, 73292235945, 73247505881, 73202177519, 73156250972, 73109726348, 73062603752, 73014883288, 72966565054,
  72917649146, 72868135652, 72818024658, 72767316243, 72716010481, 72664107442, 72611607189, 72558509780, 72504815267, 72450523696,
  72395635106, 72340149531, 72284066998, 72227387526, 72170111130, 72112237818, 72053767589, 71994700436, 71935036343, 71874775285,
  71813917230, 71752462136, 71690409953, 71627760621, 71564514071, 71500670224, 71436228990, 71371190271, 71305553956, 71239319925,
  71172488047, 71105058178, 71037030162, 70968403832, 70899179007, 70829355494, 70758933086, 70687911563, 70616290689, 70544070215,
  70471249877, 70397829394, 70323808469, 70249186790, 70173964027, 70098139831, 70021713837, 69944685658, 69867054891, 69788821109,
  69709983867, 69630542698, 69550497111, 69469846591, 69388590600, 69306728574, 69224259921, 69141184022, 69057500230, 68973207865,
  68888306217, 68802794543, 68716672063, 68629937961, 68542591381, 68454631426, 68366057154, 68276867577, 68187061656, 68096638299,
  68005596354, 67913934608, 67821651777, 67728746502, 67635217339, 67541062750, 67446281088, 67350870573, 67254832624, 67158168640,
  67060880364, 66962969689, 66864437942, 66765286431, 66665516421, 66565129183, 66464125970, 66362508017, 66260276540, 66157432711,
  66053977710, 65949912697, 65845238815, 65739957189, 65634068897, 65527574972, 65420476484, 65312774537, 65204470108, 65095564127,
  64986057618, 64875951556, 64765246926, 64653944836, 64542046175, 64429551787, 64316462523, 64202779275, 64088502858, 63973634066,
  63858173675, 63742122442, 63625481104, 63508250409, 63390431086, 63272023814, 63153029252, 63033448071, 62913280921, 62792528496,
  62671191407, 62549270150, 62426765263, 62303677266, 62180007208, 62055755108, 61930921455, 61805506720, 61679511351, 61552935776,
  61425780402, 61298045615, 61169731780, 61040839205, 60911368212, 60781319101, 60650692151, 60519487617, 60387705734, 60255346677,
  60122410635, 59988897774, 59854808238, 59720142148, 59584899562, 59449080553, 59312685171, 59175713442, 59038165367, 58900040923,
  58761340061, 58622062708, 58482208725, 58341777987, 58200770344, 58059185620, 57917023611, 57774284088, 57630967309, 57487073934,
  57342603552, 57197555810, 57051930240, 56905726342, 56758943678, 56611581688, 56463639781, 56315117894, 56166015368, 56016331514,
  55866065607, 55715216891, 55563784574, 55411767830, 55259165898, 55105977880, 54952202841, 54797839809, 54642887878, 54487345999,
  54331213080, 54174488101, 54017169889, 53859257566, 53700749984, 53541645836, 53381943769, 53221642384, 53060740234, 52899235946,
  52737127972, 52574414714, 52411094521, 52247165687, 52082626583, 51917475389, 51751710227, 51585329157, 51418330378, 51250711929,
  51082471475, 50913606935, 50744116082, 50573996484, 50403245877, 50231861654, 50059841434, 49887182410, 49713881918, 49539937139,
  49365345147, 49190102942, 49014207396, 48837655252, 48660443158, 48482567644, 48304025116, 48124811861, 47944923998, 47764357644,
  47583108613, 47401172557, 47218544955, 47035221103, 46851196098, 46666464832, 46481021970, 46294861942, 46107978918, 45920366859,
  45732019337, 45542929598, 45353090533, 45162494640, 44971133985, 44779000160, 44586084224, 44392376666, 44197867256, 44002544992,
  43806397979, 43609413270, 43411576677, 43212872486, 43013283101, 42812788515, 42611364652, 42409552988, 42207351783, 42004820876,
  41801987513, 41598757273, 41395128353, 41191094664, 40986658631, 40781818395, 40576572076, 40370917773, 40164849179, 39958368745,
  39751474510, 39544164493, 39336436692, 39128284561, 38919701471, 38710694464, 38501270667, 38291409469, 38081104011, 37870370840,
  37659203065, 37447603225, 37235593009, 37023136642, 36810226980, 36596866515, 36383062674, 36168803252, 35954085819, 35738907907,
  35523267038, 35307160692, 35090591424, 34873556684, 34656048719, 34438064873, 34219607734, 34000674613, 33781273431, 33561390806,
  33341007750, 33120132202, 32898761279, 32676985674, 32454631083, 32231777789, 32008422777, 31784562992, 31560195335, 31335316665,
  31109923797, 30884013502, 30657576601, 30430615679, 30203127364, 29975108235, 29746554822, 29517463601, 29287824806, 29057641007,
  28826908518, 28595623610, 28363782470, 28131374773, 27898403074, 27664863404, 27430751703, 27196063859, 26960795693, 26724942956,
  26488501328, 26251459490, 26013819910, 25775578045, 25536729271, 25297268883, 25057192094, 24816581805, 24575506389, 24333784502,
  24091425750, 23848409848, 23604731290, 23360399858, 23115394456, 22869709285, 22623433455, 22376465767, 22128800033, 21880429970,
  21631349133, 21381550959, 21131028763, 20879792834, 20627819002, 20375100136, 20121628912, 19867415876, 19612435339, 19356679501,
  19100159061, 18842847071, 18584792713, 18325949118, 18066288019, 17805800399, 17544476970, 17282308222, 17019305253, 16755437139,
  16490693585, 16225064036, 15958537598, 15691125567, 15422793913, 15153530764, 14883323914, 14612195088, 14340115117, 14067018600,
  13792946065, 13517871019, 13241756325, 12964627820, 12686425320, 12407184224, 12126830110, 11845384152, 11562817529, 11279109388,
  10994243786, 10708196416, 10420941765, 10132460897, 9842730137, 9551724943, 9259421543, 8965787577, 8670818956, 8374460293,
  8076679697, 7777443544, 7476716028, 7174458877, 6870632225, 6565192425, 6258093949, 5949287346, 5638731043, 5326353036,
  5012091369, 4695878834, 4377641705, 4057299056, 3734762186, 3409932208, 3082703172, 2752943505, 2420511645, 2085244723,
  1746952129, 1405409911, 1060344259, 711419813, 358208945, 0]

private def c171_out : List Nat :=
[0, 298121850, 595647373, 892576552, 1188909371, 1484645813, 1779785861, 2074329499, 2368276711, 2661627479,
  2954381788, 3246539621, 3538100961, 3829065793, 4119434099, 4409205864, 4698381071, 4986959704, 5274941746, 5562327182,
  5849115995, 6135308169, 6420903688, 6705902536, 6990304697, 7274110154, 7557318892, 7839930895, 8121946146, 8403364630,
  8684186331, 8964411233, 9244039320, 9523070576, 9801504986, 10079342533, 10356583202, 10633226977, 10909273843, 11184723784,
  11459576784, 11733832828, 12007491900, 12280553985, 12553019067, 12824887131, 13096158162, 13366832144, 13636909062, 13906388900,
  14175271643, 14443557276, 14711245784, 14978337152, 15244831365, 15510728407, 15776028264, 16040730921, 16304836362, 16568344573,
  16831255540, 17093569247, 17355285679, 17616404822, 17876926662, 18136851183, 18396178372, 18654908213, 18913040693, 19170575797,
  19427513510, 19683853819, 19939596709, 20194742166, 20449290176, 20703240725, 20956593799, 21209349384, 21461507466, 21713068031,
  21964031066, 22214396557, 22464164490, 22713334852, 22961907629, 23209882808, 23457260376, 23704040319, 23950222624, 24195807278,
  24440794268, 24685183580, 24928975202, 25172169121, 25414765324, 25656763799, 25898164532, 26138967512, 26379172725, 26618780159,
  26857789802, 27096201642, 27334015666, 27571231862, 27807850218, 28043870722, 28279293362, 28514118126, 28748345003, 28981973980,
  29215005046, 29447438190, 29679273399, 29910510663, 30141149970, 30371191308, 30600634667, 30829480035, 31057727401, 31285376754,
  31512428084, 31738881379, 31964736628, 32189993821, 32414652946, 32638713993, 32862176952, 33085041812, 33307308562, 33528977192,
  33750047692, 33970520051, 34190394258, 34409670304, 34628348178, 34846427870, 35063909370, 35280792668, 35497077753, 35712764616,
  35927853246, 36142343634, 36356235769, 36569529641, 36782225240, 36994322556, 37205821579, 37416722299, 37627024706, 37836728790,
  38045834541, 38254341948, 38462251002, 38669561692, 38876274008, 39082387939, 39287903476, 39492820608, 39697139325, 39900859616,
  40103981471, 40306504879, 40508429830, 40709756314, 40910484319, 41110613836, 41310144853, 41509077360, 41707411347, 41905146802,
  42102283715, 42298822075, 42494761872, 42690103094, 42884845731, 43078989772, 43272535206, 43465482022, 43657830210, 43849579758,
  44040730656, 44231282893, 44421236458, 44610591340, 44799347529, 44987505014, 45175063783, 45362023827, 45548385134, 45734147694,
  45919311496, 46103876530, 46287842785, 46471210250, 46653978915, 46836148770, 47017719804, 47198692007, 47379065369, 47558839880,
  47738015530, 47916592309, 48094570206, 48271949213, 48448729319, 48624910515, 48800492791, 48975476138, 49149860546, 49323646007,
  49496832511, 49669420050, 49841408614, 50012798195, 50183588784, 50353780373, 50523372954, 50692366518, 50860761058, 51028556565,
  51195753032, 51362350452, 51528348817, 51693748119, 51858548352, 52022749509, 52186351583, 52349354567, 52511758455, 52673563241,
  52834768918, 52995375481, 53155382924, 53314791242, 53473600429, 53631810480, 53789421390, 53946433154, 54102845768, 54258659227,
  54413873528, 54568488666, 54722504637, 54875921438, 55028739065, 55180957515, 55332576785, 55483596872, 55634017773, 55783839486,
  55933062008, 56081685338, 56229709473, 56377134412, 56523960153, 56670186695, 56815814036, 56960842176, 57105271113, 57249100847,
  57392331378, 57534962704, 57676994826, 57818427744, 57959261457, 58099495966, 58239131271, 58378167372, 58516604270, 58654441966,
  58791680460, 58928319754, 59064359848, 59199800744, 59334642442, 59468884944, 59602528251, 59735572364, 59868017285, 59999863015,
  60131109555, 60261756907, 60391805072, 60521254052, 60650103848, 60778354461, 60906005893, 61033058144, 61159511216, 61285365110,
  61410619827, 61535275368, 61659331733, 61782788923, 61905646938, 62027905778, 62149565443, 62270625933, 62391087247, 62510949384,
  62630212343, 62748876122, 62866940719, 62984406132, 63101272359, 63217539396, 63333207240, 63448275886, 63562745330, 63676615567,
  63789886591, 63902558395, 64014630972, 64126104315, 64236978414, 64347253261, 64456928844, 64566005153, 64674482177, 64782359903,
  64889638318, 64996317409, 65102397163, 65207877565, 65312758601, 65417040257, 65520722518, 65623805368, 65726288793, 65828172777,
  65929457305, 66030142361, 66130227931, 66229713998, 66328600548, 66426887565, 66524575035, 66621662942, 66718151273, 66814040012,
  66909329146, 67004018661, 67098108544, 67191598781, 67284489360, 67376780269, 67468471496, 67559563030, 67650054860, 67739946975,
  67829239366, 67917932023, 68006024938, 68093518103, 68180411510, 68266705152, 68352399023, 68437493118, 68521987431, 68605881958,
  68689176695, 68771871640, 68853966790, 68935462144, 69016357700, 69096653459, 69176349422, 69255445589, 69333941963, 69411838547,
  69489135345, 69565832360, 69641929598, 69717427065, 69792324768, 69866622713, 69940320909, 70013419365, 70085918091, 70157817097,
  70229116394, 70299815994, 70369915910, 70439416155, 70508316743, 70576617689, 70644319008, 70711420717, 70777922833, 70843825373,
  70909128355, 70973831798, 71037935721, 71101440145, 71164345090, 71226650578, 71288356631, 71349463271, 71409970521, 71469878404,
  71529186945, 71587896169, 71646006101, 71703516766, 71760428191, 71816740402, 71872453426, 71927567291, 71982082024, 72035997653,
  72089314207, 72142031715, 72194150205, 72245669706, 72296590248, 72346911860, 72396634571, 72445758411, 72494283410, 72542209597,
  72589537001, 72636265653, 72682395581, 72727926815, 72772859383, 72817193314, 72860928637, 72904065380, 72946603570, 72988543235,
  73029884402, 73070627096, 73110771344, 73150317170, 73189264599, 73227613655, 73265364360, 73302516736, 73339070804, 73375026584,
  73410384095, 73445143355, 73479304381, 73512867188, 73545831790, 73578198200, 73609966429, 73641136487, 73671708381, 73701682119,
  73731057704, 73759835140, 73788014427, 73815595564, 73842578547, 73868963371, 73894750027, 73919938506, 73944528794, 73968520875,
  73991914731, 74014710340, 74036907678, 74058506718, 74079507428, 74099909774, 74119713718, 74138919219, 74157526231, 74175534704,
  74192944585, 74209755815, 74225968331, 74241582065, 74256596944, 74271012890, 74284829819, 74298047641, 74310666261, 74322685575,
  74334105475, 74344925844, 74355146558, 74364767484, 74373788481, 74382209398, 74390030094, 74397250436, 74403870299, 74409889570,
  74415308148, 74420125939, 74424342857, 74427958824, 74430973770, 74433387632, 74435200355, 74436411891, 74437022199, 74437031245,
  74436439001, 74435245446, 74433450567, 74431054356, 74428056810, 74424457934, 74420257738, 74415456237, 74410053453, 74404049413,
  74397444148, 74390237696, 74382430101, 74374021411, 74365011679, 74355400962, 74345189322, 74334376826, 74322963544, 74310949551,
  74298334925, 74285119748, 74271304106, 74256888088, 74241871787, 74226255298, 74210038721, 74193222158, 74175805714, 74157789497,
  74139173618, 74119958190, 74100143328, 74079729152, 74058715782, 74037103340, 74014891949, 73992081735, 73968672824, 73944665346,
  73920059430, 73894855207, 73869052810, 73842652371, 73815654025, 73788057906, 73759864150, 73731072892, 73701684269, 73671698416,
  73641115470, 73609935566, 73578158841, 73545785430, 73512815468, 73479249089, 73445086427, 73410327615, 73374972784, 73339022065,
  73302475587, 73265333478, 73227595864, 73189262869, 73150334616, 73110811225, 73070692815, 73029979504, 72988671415, 72946768667,
  72904271376, 72861179655, 72817493613, 72773213355, 72728338984, 72682870597, 72636808290, 72590152156, 72542902282, 72495058751,
  72446621641, 72397591024, 72347966967, 72297749533, 72246938779, 72195534756, 72143537508, 72090947075, 72037763489, 71983986777,
  71929616959, 71874654047, 71819098050, 71762948968, 71706206795, 71648871516, 71590943108, 71532421540, 71473306774, 71413598761,
  71353297444, 71292402758, 71230914626, 71168832963, 71106157674, 71042888654, 70979025786, 70914568944, 70849517991, 70783872777,
  70717633141, 70650798910, 70583369898, 70515345906, 70446726721, 70377512118, 70307701857, 70237295683, 70166293327, 70094694503,
  70022498911, 69949706234, 69876316137, 69802328267, 69727742255, 69652557711, 69576774227, 69500391374, 69423408703, 69345825743,
  69267642001, 69188856960, 69109470079, 69029480791, 68948888504, 68867692596, 68785892418, 68703487290, 68620476501, 68536859307,
  68452634928, 68367802549, 68282361314, 68196310327, 68109648648, 68022375291, 67934489219, 67845989343, 67756874515, 67667143525,
  67576795095, 67485827871, 67394240417, 67302031202, 67209198587, 67115740804, 67021659251, 66926955308, 66831630336, 66735686039,
  66639124270, 66541946319, 66444153459, 66345746918, 66246727931, 66147097717, 66046857476, 65946008388, 65844551592, 65742488233,
  65639819439, 65536546318, 65432669961, 65328191415, 65223111681, 65117431795, 65011152830, 64904275732, 64796801400, 64688730825,
  64580064953, 64470804738, 64360951257, 64250505369, 64139467888, 64027839638, 63915621480, 63802814200, 63689418564, 63575435321,
  63460865199, 63345708908, 63229967170, 63113640685, 62996730106, 62879236066, 62761159209, 62642500159, 62523259584, 62403438070,
  62283036087, 62162054150, 62040492753, 61918352918, 61795634643, 61672338393, 61548464615, 61424013734, 61298986154, 61173382260,
  61047202415, 60920446962, 60793116187, 60665210390, 60536729849, 60407674822, 60278045543, 60147842226, 60017065025, 59885714109,
  59753789625, 59621291696, 59488220423, 59354575846, 59220358019, 59085566973, 58950202715, 58814265227, 58677754469, 58540670374,
  58403012851, 58264781744, 58125976911, 57986598185, 57846645373, 57706118256, 57565016588, 57423340608, 57281090956, 57138267205,
  56994868988, 56850895822, 56706347194, 56561222651, 56415521620, 56269243497, 56122388202, 55974955065, 55826943383, 55678352420,
  55529181408, 55379429543, 55229095988, 55078179972, 54926680585, 54774596881, 54621927878, 54468672661, 54314830169, 54160399303,
  54005379033, 53849768176, 53693565844, 53536770881, 53379381972, 53221397757, 53062816830, 52903637737, 52743859097, 52583479357,
  52422496913, 52260910108, 52098717231, 51935916648, 51772506534, 51608485007, 51443850124, 51278600080, 51112732910, 50946246278,
  50779138099, 50611406145, 50443047984, 50274061350, 50104443637, 49934192462, 49763305020, 49591778648, 49419610528, 49246797738,
  49073337278, 48899226026, 48724460727, 48549038035, 48372954485, 48196206489, 48018790341, 47840702167, 47661938092, 47482493940,
  47302365372, 47121547879, 46940036768, 46757827150, 46574913932, 46391291795, 46206955184, 46021898289, 45836115090, 45649599181,
  45462343831, 45274341956, 45085586081, 44896068304, 44705780248, 44514713007, 44322857109, 44130202366, 43936737824, 43742451638,
  43547330920, 43351361546, 43154527875, 42956812394, 42758195194, 42558652319, 42358723375, 42158406630, 41957700344, 41756664356,
  41555325912, 41353590590, 41151456588, 40948917818, 40745976704, 40542631387, 40338879986, 40134720602, 39930146926, 39725161410,
  39519762094, 39313946995, 39107714112, 38901056900, 38693968729, 38486456641, 38278527763, 38070161484, 37861350945, 37652112693,
  37442439837, 37232334915, 37021819618, 36810858170, 36599443427, 36387577881, 36175268959, 35962504456, 35749281942, 35535598949,
  35321452999, 35106841572, 34891767222, 34676227401, 34460214355, 34243725428, 34026763208, 33809325006, 33591418743, 33373031036,
  33154142899, 32934762270, 32714886266, 32494605579, 32273745906, 32052387531, 31830527438, 31608162572, 31385289834, 31161906083,
  30938008134, 30713592758, 30488650776, 30263184773, 30037191377, 29810667167, 29583608672, 29356012370, 29127868494, 28899179613,
  28669942043, 28440152053, 28209805832, 27978893053, 27747416272, 27515371521, 27282754739, 27049561814, 26815788567, 26581430749,
  26346484040, 26110937121, 25874792460, 25638045514, 25400691659, 25162726190, 24924144320, 24685028950, 24445448453, 24205221484,
  23964357651, 23722836668, 23480653029, 23237816515, 22994306032, 22750115780, 22505334869, 22259862100, 22013691285, 21766816141,
  21519230223, 21270926968, 21021899690, 20772158680, 20521679767, 20270455820, 20018479515, 19765761398, 19512275780, 19258014861,
  19002989340, 18747172268, 18490612829, 18233264153, 17975097973, 17716105272, 17456276761, 17195602932, 16934094882, 16671721687,
  16408473052, 16144338422, 15879306902, 15613389789, 15346553054, 15078784824, 14810072893, 14540438986, 14269853934, 13998252336,
  13725674720, 13452094593, 13177474818, 12901841232, 12625133650, 12347387472, 12068528277, 11788577237, 11507505533, 11225292310,
  10941921627, 10657369176, 10371609444, 10084623495, 9796387654, 9506877379, 9216068898, 8923929851, 8630456149, 8335592404,
  8039306727, 7741565492, 7442332895, 7141570662, 6839238929, 6535294048, 6229690491, 5922378807, 5613317423, 5302434335,
  4989667587, 4674949971, 4358207761, 4039360031, 3718318080, 3394983021, 3069248903, 2740984155, 2410047214, 2076275210,
  1739477535, 1399430235, 1055859502, 708429975, 356714026, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 995 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 865 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118578090 119497300 1000000 tailC_130_1024 865 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 808175455339 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    808175455339 * 919210 ^ 300 ≤ 9 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 9 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 995, (runPrimalTours 995 130 1024 300 (gsInitList180 995)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 995) (b := 130) (epsP := 1024) (s_sub_b := 865) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118578090) (bp := 119497300) (p := 919210) (q := 1000000)
    (D := 1000000000) (A := 808175455339) (B := 9) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 995 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 826) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 995 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 825) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 995 170 44000 5 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 825) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 995 170 44000 19 c169_out = c170_out := by
  have ha0 : runPrimalTours 995 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 995 170 44000 19 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 995 170 44000 t c169_out) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 995 170 44000 14 5 c169_out).trans
        ((congrArg (runPrimalTours 995 170 44000 5) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 995 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 824) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 995 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 995 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 296506112 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 995 W14_D_FIN W14_EPS_172 (runCone 995 w14OuterCone c171_out) = 296506112 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 296506112 D24 (68813741 * 68813741) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 995 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 995 995 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 995 995 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 995, (gsSchedUQ24_180 995 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 995 w14OuterStages = (runPrimalTours 995 171 W14_EPS_172 5 (runPrimalTours 995 170 W14_EPS_172 19 (runPrimalTours 995 169 W14_EPS_172 3 (runPrimalTours 995 130 W14_EPS_PRE 300 (gsInitList180 995))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 995 w14OuterStages = (runPrimalTours 995 171 44000 5 (runPrimalTours 995 170 44000 19 (runPrimalTours 995 169 44000 3 (runPrimalTours 995 130 1024 300 (gsInitList180 995))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 995, (runPrimalTours 995 169 44000 3 (runPrimalTours 995 130 1024 300 (gsInitList180 995))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 995, (runPrimalTours 995 170 44000 19 (runPrimalTours 995 169 44000 3 (runPrimalTours 995 130 1024 300 (gsInitList180 995)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 995 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 995) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 995) (le_refl 995)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 995) (le_refl 995)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 296506112 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 995 W14_D_FIN W14_EPS_172
            (runCone 995 w14OuterCone (gsSchedUQ24_180 995 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 995 W14_D_FIN W14_EPS_172 (runCone 995 w14OuterCone c171_out) := hmono_n
      _ = 296506112 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((296506112 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((68813741 * 68813741 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
