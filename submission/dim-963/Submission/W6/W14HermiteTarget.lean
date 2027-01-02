import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 963` Hermite Multiplier (`gamma = 51415159 / 10000 = 5141.515900`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x20 -> 171x7` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `286726085` (`gamma_exact = 5141.515823 <= 5141.515900`).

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
def W14_GAMMA_NUM : Nat := 51415159
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 20 W14_EPS_172
  , .primal 171 7 W14_EPS_172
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
[0, 2429904256, 4854756736, 7274557440, 9689306368, 12099003520, 14503648896, 16903242496, 19297784320, 21687274368,
  24071712640, 26451099136, 28825433856, 31194716800, 33558947968, 35918127360, 38272254976, 40621330816, 42965354880, 45304327168,
  47638247680, 49967116416, 52290933376, 54609698560, 56923411968, 59232073600, 61535683456, 63834241536, 66127747840, 68416202368,
  70699605120, 72977956096, 75251255296, 77519502720, 79782698368, 82040842240, 84293934336, 86541974656, 88784963200, 91022899968,
  93255784960, 95483618176, 97706399616, 99924129280, 102136807168, 104344433280, 106547007616, 108744530176, 110937000960, 113124419968,
  115306787200, 117484102656, 119656366336, 121823578240, 123985738368, 126142846720, 128294903296, 130441908096, 132583861120, 134720762368,
  136852611840, 138979409536, 141101155456, 143217849600, 145329491968, 147436082560, 149537621376, 151634108416, 153725543680, 155811927168,
  157893258880, 159969538816, 162040766976, 164106943360, 166168067968, 168224140800, 170275161856, 172321131136, 174362048640, 176397914368,
  178428728320, 180454490496, 182475200896, 184490859520, 186501466368, 188507021440, 190507524736, 192502976256, 194493376000, 196478723968,
  198459020160, 200434264576, 202404457216, 204369598080, 206329687168, 208284724480, 210234710016, 212179643776, 214119525760, 216054355968,
  217984134400, 219908861056, 221828535936, 223743159040, 225652730368, 227557249920, 229456717696, 231351133696, 233240497920, 235124810368,
  237004071040, 238878279936, 240747437056, 242611542400, 244470595968, 246324597760, 248173547776, 250017446016, 251856292480, 253690087168,
  255518830080, 257342521216, 259161160576, 260974748160, 262783283968, 264586768000, 266385200256, 268178580736, 269966909440, 271750186368,
  273528411520, 275301584896, 277069706496, 278832776320, 280590794368, 282343760640, 284091675136, 285834537856, 287572348800, 289305107968,
  291032815360, 292755470976, 294473074816, 296185626880, 297893127168, 299595575680, 301292972416, 302985317376, 304672610560, 306354851968,
  308032041600, 309704179456, 311371265536, 313033299840, 314690282368, 316342213120, 317989092096, 319630919296, 321267694720, 322899418368,
  324526090240, 326147710336, 327764278656, 329375795200, 330982259968, 332583672960, 334180034176, 335771343616, 337357601280, 338938807168,
  340514961280, 342086063616, 343652114176, 345213112960, 346769059968, 348319955200, 349865798656, 351406590336, 352942330240, 354473018368,
  355998654720, 357519239296, 359034772096, 360545253120, 362050682368, 363551059840, 365046385536, 366536659456, 368021881600, 369502051968,
  370977170560, 372447237376, 373912252416, 375372215680, 376827127168, 378276986880, 379721794816, 381161550976, 382596255360, 384025907968,
  385450508800, 386870057856, 388284555136, 389694000640, 391098394368, 392497736320, 393892026496, 395281264896, 396665451520, 398044586368,
  399418669440, 400787700736, 402151680256, 403510608000, 404864483968, 406213308160, 407557080576, 408895801216, 410229470080, 411558087168,
  412881652480, 414200166016, 415513627776, 416822037760, 418125395968, 419423702400, 420716957056, 422005159936, 423288311040, 424566410368,
  425839457920, 427107453696, 428370397696, 429628289920, 430881130368, 432128919040, 433371655936, 434609341056, 435841974400, 437069555968,
  438292085760, 439509563776, 440721990016, 441929364480, 443131687168, 444328958080, 445521177216, 446708344576, 447890460160, 449067523968,
  450239536000, 451406496256, 452568404736, 453725261440, 454877066368, 456023819520, 457165520896, 458302170496, 459433768320, 460560314368,
  461681808640, 462798251136, 463909641856, 465015980800, 466117267968, 467213503360, 468304686976, 469390818816, 470471898880, 471547927168,
  472618903680, 473684828416, 474745701376, 475801522560, 476852291968, 477898009600, 478938675456, 479974289536, 481004851840, 482030362368,
  483050821120, 484066228096, 485076583296, 486081886720, 487082138368, 488077338240, 489067486336, 490052582656, 491032627200, 492007619968,
  492977560960, 493942450176, 494902287616, 495857073280, 496806807168, 497751489280, 498691119616, 499625698176, 500555224960, 501479699968,
  502399123200, 503313494656, 504222814336, 505127082240, 506026298368, 506920462720, 507809575296, 508693636096, 509572645120, 510446602368,
  511315507840, 512179361536, 513038163456, 513891913600, 514740611968, 515584258560, 516422853376, 517256396416, 518084887680, 518908327168,
  519726714880, 520540050816, 521348334976, 522151567360, 522949747968, 523742876800, 524530953856, 525313979136, 526091952640, 526864874368,
  527632744320, 528395562496, 529153328896, 529906043520, 530653706368, 531396317440, 532133876736, 532866384256, 533593840000, 534316243968,
  535033596160, 535745896576, 536453145216, 537155342080, 537852487168, 538544580480, 539231622016, 539913611776, 540590549760, 541262435968,
  541929270400, 542591053056, 543247783936, 543899463040, 544546090368, 545187665920, 545824189696, 546455661696, 547082081920, 547703450368,
  548319767040, 548931031936, 549537245056, 550138406400, 550734515968, 551325573760, 551911579776, 552492534016, 553068436480, 553639287168,
  554205086080, 554765833216, 555321528576, 555872172160, 556417763968, 556958304000, 557493792256, 558024228736, 558549613440, 559069946368,
  559585227520, 560095456896, 560600634496, 561100760320, 561595834368, 562085856640, 562570827136, 563050745856, 563525612800, 563995427968,
  564460191360, 564919902976, 565374562816, 565824170880, 566268727168, 566708231680, 567142684416, 567572085376, 567996434560, 568415731968,
  568829977600, 569239171456, 569643313536, 570042403840, 570436442368, 570825429120, 571209364096, 571588247296, 571962078720, 572330858368,
  572694586240, 573053262336, 573406886656, 573755459200, 574098979968, 574437448960, 574770866176, 575099231616, 575422545280, 575740807168,
  576054017280, 576362175616, 576665282176, 576963336960, 577256339968, 577544291200, 577827190656, 578105038336, 578377834240, 578645578368,
  578908270720, 579165911296, 579418500096, 579666037120, 579908522368, 580145955840, 580378337536, 580605667456, 580827945600, 581045171968,
  581257346560, 581464469376, 581666540416, 581863559680, 582055527168, 582242442880, 582424306816, 582601118976, 582772879360, 582939587968,
  583101244800, 583257849856, 583409403136, 583555904640, 583697354368, 583833752320, 583965098496, 584091392896, 584212635520, 584328826368,
  584439965440, 584546052736, 584647088256, 584743072000, 584834003968, 584919884160, 585000712576, 585076489216, 585147214080, 585212887168,
  585273508480, 585329078016, 585379595776, 585425061760, 585465475968, 585500838400, 585531149056, 585556407936, 585576615040, 585591770368,
  585601873920, 585606925696, 585606925696, 585601873920, 585591770368, 585576615040, 585556407936, 585531149056, 585500838400, 585465475968,
  585425061760, 585379595776, 585329078016, 585273508480, 585212887168, 585147214080, 585076489216, 585000712576, 584919884160, 584834003968,
  584743072000, 584647088256, 584546052736, 584439965440, 584328826368, 584212635520, 584091392896, 583965098496, 583833752320, 583697354368,
  583555904640, 583409403136, 583257849856, 583101244800, 582939587968, 582772879360, 582601118976, 582424306816, 582242442880, 582055527168,
  581863559680, 581666540416, 581464469376, 581257346560, 581045171968, 580827945600, 580605667456, 580378337536, 580145955840, 579908522368,
  579666037120, 579418500096, 579165911296, 578908270720, 578645578368, 578377834240, 578105038336, 577827190656, 577544291200, 577256339968,
  576963336960, 576665282176, 576362175616, 576054017280, 575740807168, 575422545280, 575099231616, 574770866176, 574437448960, 574098979968,
  573755459200, 573406886656, 573053262336, 572694586240, 572330858368, 571962078720, 571588247296, 571209364096, 570825429120, 570436442368,
  570042403840, 569643313536, 569239171456, 568829977600, 568415731968, 567996434560, 567572085376, 567142684416, 566708231680, 566268727168,
  565824170880, 565374562816, 564919902976, 564460191360, 563995427968, 563525612800, 563050745856, 562570827136, 562085856640, 561595834368,
  561100760320, 560600634496, 560095456896, 559585227520, 559069946368, 558549613440, 558024228736, 557493792256, 556958304000, 556417763968,
  555872172160, 555321528576, 554765833216, 554205086080, 553639287168, 553068436480, 552492534016, 551911579776, 551325573760, 550734515968,
  550138406400, 549537245056, 548931031936, 548319767040, 547703450368, 547082081920, 546455661696, 545824189696, 545187665920, 544546090368,
  543899463040, 543247783936, 542591053056, 541929270400, 541262435968, 540590549760, 539913611776, 539231622016, 538544580480, 537852487168,
  537155342080, 536453145216, 535745896576, 535033596160, 534316243968, 533593840000, 532866384256, 532133876736, 531396317440, 530653706368,
  529906043520, 529153328896, 528395562496, 527632744320, 526864874368, 526091952640, 525313979136, 524530953856, 523742876800, 522949747968,
  522151567360, 521348334976, 520540050816, 519726714880, 518908327168, 518084887680, 517256396416, 516422853376, 515584258560, 514740611968,
  513891913600, 513038163456, 512179361536, 511315507840, 510446602368, 509572645120, 508693636096, 507809575296, 506920462720, 506026298368,
  505127082240, 504222814336, 503313494656, 502399123200, 501479699968, 500555224960, 499625698176, 498691119616, 497751489280, 496806807168,
  495857073280, 494902287616, 493942450176, 492977560960, 492007619968, 491032627200, 490052582656, 489067486336, 488077338240, 487082138368,
  486081886720, 485076583296, 484066228096, 483050821120, 482030362368, 481004851840, 479974289536, 478938675456, 477898009600, 476852291968,
  475801522560, 474745701376, 473684828416, 472618903680, 471547927168, 470471898880, 469390818816, 468304686976, 467213503360, 466117267968,
  465015980800, 463909641856, 462798251136, 461681808640, 460560314368, 459433768320, 458302170496, 457165520896, 456023819520, 454877066368,
  453725261440, 452568404736, 451406496256, 450239536000, 449067523968, 447890460160, 446708344576, 445521177216, 444328958080, 443131687168,
  441929364480, 440721990016, 439509563776, 438292085760, 437069555968, 435841974400, 434609341056, 433371655936, 432128919040, 430881130368,
  429628289920, 428370397696, 427107453696, 425839457920, 424566410368, 423288311040, 422005159936, 420716957056, 419423702400, 418125395968,
  416822037760, 415513627776, 414200166016, 412881652480, 411558087168, 410229470080, 408895801216, 407557080576, 406213308160, 404864483968,
  403510608000, 402151680256, 400787700736, 399418669440, 398044586368, 396665451520, 395281264896, 393892026496, 392497736320, 391098394368,
  389694000640, 388284555136, 386870057856, 385450508800, 384025907968, 382596255360, 381161550976, 379721794816, 378276986880, 376827127168,
  375372215680, 373912252416, 372447237376, 370977170560, 369502051968, 368021881600, 366536659456, 365046385536, 363551059840, 362050682368,
  360545253120, 359034772096, 357519239296, 355998654720, 354473018368, 352942330240, 351406590336, 349865798656, 348319955200, 346769059968,
  345213112960, 343652114176, 342086063616, 340514961280, 338938807168, 337357601280, 335771343616, 334180034176, 332583672960, 330982259968,
  329375795200, 327764278656, 326147710336, 324526090240, 322899418368, 321267694720, 319630919296, 317989092096, 316342213120, 314690282368,
  313033299840, 311371265536, 309704179456, 308032041600, 306354851968, 304672610560, 302985317376, 301292972416, 299595575680, 297893127168,
  296185626880, 294473074816, 292755470976, 291032815360, 289305107968, 287572348800, 285834537856, 284091675136, 282343760640, 280590794368,
  278832776320, 277069706496, 275301584896, 273528411520, 271750186368, 269966909440, 268178580736, 266385200256, 264586768000, 262783283968,
  260974748160, 259161160576, 257342521216, 255518830080, 253690087168, 251856292480, 250017446016, 248173547776, 246324597760, 244470595968,
  242611542400, 240747437056, 238878279936, 237004071040, 235124810368, 233240497920, 231351133696, 229456717696, 227557249920, 225652730368,
  223743159040, 221828535936, 219908861056, 217984134400, 216054355968, 214119525760, 212179643776, 210234710016, 208284724480, 206329687168,
  204369598080, 202404457216, 200434264576, 198459020160, 196478723968, 194493376000, 192502976256, 190507524736, 188507021440, 186501466368,
  184490859520, 182475200896, 180454490496, 178428728320, 176397914368, 174362048640, 172321131136, 170275161856, 168224140800, 166168067968,
  164106943360, 162040766976, 159969538816, 157893258880, 155811927168, 153725543680, 151634108416, 149537621376, 147436082560, 145329491968,
  143217849600, 141101155456, 138979409536, 136852611840, 134720762368, 132583861120, 130441908096, 128294903296, 126142846720, 123985738368,
  121823578240, 119656366336, 117484102656, 115306787200, 113124419968, 110937000960, 108744530176, 106547007616, 104344433280, 102136807168,
  99924129280, 97706399616, 95483618176, 93255784960, 91022899968, 88784963200, 86541974656, 84293934336, 82040842240, 79782698368,
  77519502720, 75251255296, 72977956096, 70699605120, 68416202368, 66127747840, 63834241536, 61535683456, 59232073600, 56923411968,
  54609698560, 52290933376, 49967116416, 47638247680, 45304327168, 42965354880, 40621330816, 38272254976, 35918127360, 33558947968,
  31194716800, 28825433856, 26451099136, 24071712640, 21687274368, 19297784320, 16903242496, 14503648896, 12099003520, 9689306368,
  7274557440, 4854756736, 2429904256, 0]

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
[0, 346674427, 692629349, 1037864766, 1382380678, 1726177085, 2069253987, 2411611384, 2753249276, 3094167663,
  3434366545, 3773845922, 4112605794, 4450646161, 4787967023, 5124568380, 5460450232, 5795612579, 6130055421, 6463778758,
  6796782590, 7129066917, 7460631739, 7791477056, 8121602868, 8451009175, 8779695977, 9107663273, 9434911064, 9761439350,
  10087248131, 10412337406, 10736707176, 11060357441, 11383288201, 11705499455, 12026991204, 12347763448, 12667816186, 12987149419,
  13305763146, 13623657368, 13940832085, 14257287296, 14573023002, 14888039202, 15202335897, 15515913086, 15828770770, 16140908948,
  16452327621, 16763026788, 17073006450, 17382266606, 17690807257, 17998628402, 18305730042, 18612112176, 18917774805, 19222717928,
  19526941546, 19830445658, 20133230265, 20435295367, 20736640963, 21037267054, 21337173639, 21636360719, 21934828294, 22232576364,
  22529604928, 22825913987, 23121503541, 23416373590, 23710524134, 24003955173, 24296666706, 24588658734, 24879931258, 25170484277,
  25460317791, 25749431800, 26037826304, 26325501303, 26612456798, 26898692788, 27184209273, 27469006254, 27753083730, 28036441702,
  28319080169, 28600999132, 28882198591, 29162678545, 29442438995, 29721479941, 29999801382, 30277403319, 30554285752, 30830448681,
  31105892106, 31380616027, 31654620443, 31927905355, 32200470763, 32472316667, 32743443067, 33013849963, 33283537355, 33552505243,
  33820753627, 34088282507, 34355091883, 34621181754, 34886552121, 35151202984, 35415134343, 35678346198, 35940838548, 36202611394,
  36463664735, 36723998572, 36983612904, 37242507732, 37500683055, 37758138873, 38014875187, 38270891996, 38526189300, 38780767099,
  39034625393, 39287764181, 39540183464, 39791883242, 40042863514, 40293124281, 40542665542, 40791487297, 41039589546, 41286972289,
  41533635526, 41779579257, 42024803482, 42269308201, 42513093413, 42756159119, 42998505318, 43240132010, 43481039196, 43721226875,
  43960695047, 44199443712, 44437472869, 44674782519, 44911372662, 45147243298, 45382394426, 45616826047, 45850538161, 46083530767,
  46315803866, 46547357457, 46778191540, 47008306116, 47237701184, 47466376745, 47694332798, 47921569344, 48148086383, 48373883914,
  48598961938, 48823320455, 49046959465, 49269878968, 49492078964, 49713559453, 49934320435, 50154361911, 50373683881, 50592286344,
  50810169301, 51027332753, 51243776699, 51459501140, 51674506075, 51888791505, 52102357431, 52315203852, 52527330769, 52738738182,
  52949426091, 53159394497, 53368643399, 53577172798, 53784982695, 53992073089, 54198443981, 54404095371, 54609027259, 54813239646,
  55016732532, 55219505917, 55421559801, 55622894185, 55823509068, 56023404451, 56222580334, 56421036718, 56618773602, 56815790987,
  57012088872, 57207667258, 57402526145, 57596665533, 57790085422, 57982785811, 58174766701, 58366028092, 58556569984, 58746392377,
  58935495271, 59123878665, 59311542559, 59498486954, 59684711849, 59870217243, 60055003137, 60239069530, 60422416422, 60605043813,
  60786951702, 60968140089, 61148608974, 61328358356, 61507388235, 61685698610, 61863289481, 62040160848, 62216312710, 62391745066,
  62566457916, 62740451260, 62913725096, 63086279425, 63258114246, 63429229558, 63599625361, 63769301654, 63938258436, 64106495707,
  64274013467, 64440811715, 64606890450, 64772249672, 64936889381, 65100809576, 65264010256, 65426491421, 65588253070, 65749295203,
  65909617820, 66069220920, 66228104503, 66386268569, 66543713117, 66700438147, 66856443659, 67011729652, 67166296126, 67320143082,
  67473270519, 67625678437, 67777366836, 67928335717, 68078585079, 68228114922, 68376925247, 68525016054, 68672387343, 68819039115,
  68964971370, 69110184109, 69254677332, 69398451039, 69541505232, 69683839911, 69825455077, 69966350730, 70106526872, 70245983503,
  70384720624, 70522738237, 70660036342, 70796614941, 70932474034, 71067613623, 71202033710, 71335734295, 71468715380, 71600976967,
  71732519056, 71863341650, 71993444749, 72122828356, 72251492472, 72379437098, 72506662236, 72633167887, 72758954053, 72884020736,
  73008367937, 73131995657, 73254903898, 73377092662, 73498561949, 73619311761, 73739342099, 73858652965, 73977244359, 74095116282,
  74212268735, 74328701719, 74444415234, 74559409281, 74673683859, 74787238969, 74900074611, 75012190784, 75123587488, 75234264723,
  75344222487, 75453460780, 75561979601, 75669778948, 75776858820, 75883219215, 75988860131, 76093781567, 76197983521, 76301465990,
  76404228972, 76506272465, 76607596466, 76708200972, 76808085981, 76907251490, 77005697496, 77103423996, 77200430987, 77296718465,
  77392286428, 77487134872, 77581263794, 77674673191, 77767363059, 77859333395, 77950584196, 78041115459, 78130927180, 78220019356,
  78308391984, 78396045061, 78482978584, 78569192550, 78654686957, 78739461801, 78823517080, 78906852792, 78989468935, 79071365506,
  79152542503, 79232999925, 79312737770, 79391756036, 79470054723, 79547633829, 79624493353, 79700633295, 79776053655, 79850754432,
  79924735627, 79997997240, 80070539272, 80142361723, 80213464595, 80283847890, 80353511608, 80422455752, 80490680325, 80558185328,
  80624970765, 80691036639, 80756382953, 80821009711, 80884916916, 80948104573, 81010572687, 81072321262, 81133350303, 81193659816,
  81253249806, 81312120279, 81370271240, 81427702697, 81484414655, 81540407122, 81595680104, 81650233609, 81704067643, 81757182214,
  81809577330, 81861252998, 81912209227, 81962446024, 82011963397, 82060761354, 82108839904, 82156199054, 82202838812, 82248759187,
  82293960186, 82338441818, 82382204090, 82425247009, 82467570583, 82509174820, 82550059726, 82590225307, 82629671570, 82668398521,
  82706406165, 82743694507, 82780263551, 82816113301, 82851243760, 82885654931, 82919346816, 82952319415, 82984572728, 83016106754,
  83046921491, 83077016936, 83106393084, 83135049930, 83162987466, 83190205684, 83216704574, 83242484123, 83267544318, 83291885144,
  83315506584, 83338408621, 83360591236, 83382054410, 83402798123, 83422822353, 83442127079, 83460712280, 83478577933, 83495724015,
  83512150505, 83527857379, 83542844616, 83557112193, 83570660088, 83583488280, 83595596748, 83606985471, 83617654429, 83627603603,
  83636832974, 83645342524, 83653132237, 83660202096, 83666552086, 83672182193, 83677092405, 83681282709, 83684753095, 83687503553,
  83689534075, 83690844654, 83691435284, 83691305961, 83690456682, 83688887445, 83686598250, 83683589098, 83679859991, 83675410933,
  83670241931, 83664352991, 83657744122, 83650415334, 83642366638, 83633598048, 83624109579, 83613901246, 83602973068, 83591325063,
  83578957252, 83565869657, 83552062301, 83537535209, 83522288406, 83506321920, 83489635778, 83472230011, 83454104648, 83435259722,
  83415695265, 83395411310, 83374407892, 83352685047, 83330242810, 83307081218, 83283200309, 83258600121, 83233280692, 83207242062,
  83180484270, 83153007355, 83124811357, 83095896317, 83066262274, 83035909268, 83004837338, 82973046524, 82940536865, 82907308399,
  82873361164, 82838695197, 82803310535, 82767207212, 82730385263, 82692844721, 82654585617, 82615607981, 82575911841, 82535497224,
  82494364155, 82452512656, 82409942747, 82366654446, 82322647768, 82277922725, 82232479326, 82186317577, 82139437481, 82091839036,
  82043522238, 81994487078, 81944733543, 81894261614, 81843071270, 81791162482, 81738535217, 81685189437, 81631125096, 81576342144,
  81520840523, 81464620168, 81407681007, 81350022960, 81291645938, 81232549845, 81172734574, 81112200009, 81050946024, 80988972482,
  80926279234, 80862866118, 80798732960, 80733879572, 80668305749, 80602011271, 80534995899, 80467259414, 80398801613, 80329622312,
  80259721342, 80189098551, 80117753802, 80045686979, 79972897977, 79899386705, 79825153087, 79750197061, 79674518578, 79598117603,
  79520994114, 79443148101, 79364579566, 79285288522, 79205274995, 79124539020, 79043080645, 78960899926, 78877996929, 78794371730,
  78710024415, 78624955077, 78539163818, 78452650748, 78365415984, 78277459651, 78188781881, 78099382813, 78009262590, 77918421364,
  77826859290, 77734576530, 77641573248, 77547849615, 77453405806, 77358241998, 77262358373, 77165755120, 77068432442, 76970390541,
  76871629623, 76772149893, 76671951557, 76571034821, 76469399892, 76367046974, 76263976277, 76160188009, 76055682376, 75950459581,
  75844519825, 75737863306, 75630490219, 75522400755, 75413595101, 75304073440, 75193835950, 75082882805, 74971214173, 74858830216,
  74745731090, 74631916946, 74517387929, 74402144178, 74286185824, 74169512990, 74052125789, 73934024325, 73815208694, 73695678981,
  73575435259, 73454477592, 73332806031, 73210420617, 73087321376, 72963508324, 72838981460, 72713740773, 72587786238, 72461117811,
  72333735435, 72205639036, 72076828521, 71947303783, 71817064693, 71686111107, 71554442858, 71422059760, 71288961606, 71155148168,
  71020619193, 70885374406, 70749413507, 70612736170, 70475342043, 70337230747, 70198401873, 70058854983, 69918589610, 69777605253,
  69635901379, 69493477418, 69350332764, 69206466772, 69061878757, 68916567993, 68770533709, 68623775087, 68476291262, 68328081317,
  68179144281, 68029479126, 67879084763, 67727960037, 67576103727, 67423514536, 67270191090, 67116131930, 66961335504, 66805800161,
  66649524141, 66492505561, 66334742405, 66176232503, 66016973511, 65856962875, 65696202717, 65534695205, 65372442387, 65209446150,
  65045708426, 64881231111, 64716016784, 64550066663, 64383382575, 64215966309, 64047819617, 63878944214, 63709341778, 63539013948,
  63367962327, 63196188435, 63023693799, 62850479910, 62676548221, 62501900146, 62326537062, 62150460259, 61973671039, 61796170664,
  61617960359, 61439041309, 61259414610, 61079081372, 60898042663, 60716299513, 60533852912, 60350703811, 60166853120, 59982301710,
  59797050357, 59611099851, 59424450941, 59237104334, 59049060696, 58860320651, 58670885456, 58480756884, 58289935299, 58098421137,
  57906214675, 57713316144, 57519725851, 57325443936, 57130470494, 56934806305, 56738451365, 56541405622, 56343668976, 56145241279,
  55946122333, 55746311890, 55545809784, 55344615664, 55142729126, 54940149714, 54736877057, 54532910588, 54328249685, 54122893814,
  53916842237, 53710094600, 53502650191, 53294508087, 53085667302, 52876126788, 52665885429, 52454942206, 52243295868, 52030945096,
  51817888499, 51604124614, 51389652075, 51174469265, 50958574490, 50741965973, 50524642120, 50306601123, 50087840686, 49868358843,
  49648153439, 49427222050, 49205562469, 48983172045, 48760048418, 48536188675, 48311590087, 48086249727, 47860164528, 47633331326,
  47405746793, 47177407432, 46948309627, 46718449607, 46487823444, 46256427055, 46024256142, 45791306407, 45557573161, 45323051506,
  45087736324, 44851622260, 44614703707, 44376974796, 44138429367, 43899060958, 43658862778, 43417827769, 43175948374, 42933216620,
  42689624079, 42445161822, 42199820368, 41953589629, 41706458837, 41458416493, 41209450181, 40959546493, 40708690879, 40456867443,
  40204058698, 39950245203, 39695405113, 39439513519, 39182540723, 38925092279, 38667176109, 38408778834, 38149881469, 37890491957,
  37630607416, 37370318542, 37109451034, 36848085179, 36586217964, 36323846337, 36060967202, 35797577422, 35533673814, 35269253153,
  35004306263, 34738835732, 34472838191, 34206310224, 33939248363, 33671649088, 33403502638, 33134811585, 32865572247, 32595780900,
  32325433734, 32054520428, 31783043541, 31510999109, 31238383076, 30965191334, 30691419708, 30417063955, 30142119758, 29866575803,
  29590434564, 29313691502, 29036341998, 28758381352, 28479804783, 28200695197, 27921120972, 27640900770, 27360044203, 27078530992,
  26796355636, 26513527923, 26230026765, 25945846369, 25661075851, 25375614019, 25089454692, 24802591594, 24515018287, 24226728216,
  23937714703, 23647988046, 23357524083, 23066315692, 22774355557, 22481654232, 22188186038, 21893943185, 21598936381, 21303138688,
  21006599298, 20709271353, 20411126598, 20112156027, 19812350362, 19511700107, 19210216372, 18907868246, 18604645447, 18300537435,
  17995533329, 17689644441, 17382836756, 17075098419, 16766417241, 16456814964, 16146262438, 15834694280, 15522151038, 15208606240,
  14894022771, 14578426490, 14261757237, 13944050436, 13625231692, 13305322205, 12984293184, 12662123807, 12338798163, 12014291979,
  11688579778, 11361642662, 11033456997, 10703998284, 10373242798, 10041158228, 9707740538, 9372934397, 9036707976, 8699027716,
  8359857884, 8019160286, 7676895141, 7333018894, 6987486120, 6640247480, 6291261528, 5940456400, 5587770297, 5233136192,
  4876480562, 4517722718, 4156774234, 3793536550, 3427904104, 3059745803, 2688920681, 2315266635, 1938594081, 1558680497,
  1175254223, 787983480, 396447803, 0]

private def eVec130 : List Nat :=
[0, 4034409, 8065030, 12091822, 16114746, 20133762, 24148829, 28159907, 32166958, 36169940,
  40168815, 44163544, 48154086, 52140402, 56122453, 60100200, 64073604, 68042626, 72007226, 75967366,
  79923006, 83874110, 87820637, 91762549, 95699808, 99632376, 103560213, 107483283, 111401547, 115314966,
  119223503, 123127121, 127025781, 130919446, 134808078, 138691639, 142570093, 146443402, 150311529, 154174436,
  158032088, 161884446, 165731474, 169573135, 173409392, 177240210, 181065551, 184885379, 188699658, 192508352,
  196311424, 200108839, 203900561, 207686553, 211466780, 215241207, 219009798, 222772518, 226529331, 230280201,
  234025095, 237763976, 241496811, 245223563, 248944199, 252658683, 256366981, 260069059, 263764883, 267454417,
  271137628, 274814483, 278484946, 282148984, 285806563, 289457650, 293102212, 296740213, 300371623, 303996406,
  307614530, 311225963, 314830670, 318428619, 322019778, 325604114, 329181594, 332752186, 336315857, 339872576,
  343422311, 346965028, 350500698, 354029286, 357550763, 361065096, 364572254, 368072206, 371564921, 375050366,
  378528512, 381999327, 385462780, 388918841, 392367480, 395808665, 399242366, 402668554, 406087197, 409498267,
  412901732, 416297563, 419685731, 423066205, 426438957, 429803956, 433161175, 436510582, 439852150, 443185849,
  446511651, 449829527, 453139449, 456441387, 459735313, 463021200, 466299018, 469568741, 472830340, 476083787,
  479329054, 482566114, 485794940, 489015505, 492227780, 495431738, 498627354, 501814600, 504993448, 508163873,
  511325848, 514479347, 517624343, 520760809, 523888721, 527008052, 530118775, 533220866, 536314299, 539399049,
  542475089, 545542394, 548600941, 551650703, 554691655, 557723773, 560747033, 563761409, 566766877, 569763413,
  572750993, 575729592, 578699187, 581659755, 584611270, 587553710, 590487050, 593411269, 596326342, 599232247,
  602128960, 605016459, 607894720, 610763722, 613623442, 616473856, 619314944, 622146683, 624969051, 627782026,
  630585586, 633379710, 636164376, 638939563, 641705249, 644461414, 647208036, 649945094, 652672568, 655390436,
  658098679, 660797276, 663486207, 666165451, 668834988, 671494799, 674144864, 676785163, 679415676, 682036385,
  684647269, 687248310, 689839488, 692420785, 694992182, 697553660, 700105200, 702646785, 705178395, 707700014,
  710211621, 712713201, 715204734, 717686204, 720157592, 722618881, 725070054, 727511094, 729941984, 732362707,
  734773245, 737173583, 739563703, 741943590, 744313227, 746672597, 749021686, 751360476, 753688952, 756007099,
  758314901, 760612342, 762899407, 765176082, 767442350, 769698197, 771943609, 774178571, 776403067, 778617084,
  780820608, 783013624, 785196119, 787368077, 789529487, 791680333, 793820603, 795950283, 798069360, 800177821,
  802275652, 804362841, 806439376, 808505243, 810560429, 812604924, 814638714, 816661787, 818674132, 820675736,
  822666587, 824646675, 826615988, 828574514, 830522242, 832459161, 834385260, 836300528, 838204955, 840098530,
  841981243, 843853082, 845714039, 847564102, 849403263, 851231511, 853048836, 854855229, 856650681, 858435182,
  860208723, 861971294, 863722889, 865463496, 867193108, 868911716, 870619312, 872315887, 874001434, 875675943,
  877339408, 878991821, 880633174, 882263459, 883882669, 885490797, 887087835, 888673777, 890248616, 891812344,
  893364957, 894906445, 896436805, 897956029, 899464110, 900961044, 902446824, 903921445, 905384900, 906837185,
  908278294, 909708222, 911126963, 912534513, 913930866, 915316019, 916689967, 918052704, 919404227, 920744531,
  922073612, 923391467, 924698091, 925993481, 927277633, 928550543, 929812208, 931062626, 932301792, 933529704,
  934746359, 935951754, 937145887, 938328755, 939500355, 940660686, 941809746, 942947531, 944074041, 945189274,
  946293228, 947385901, 948467292, 949537401, 950596225, 951643763, 952680016, 953704981, 954718659, 955721049,
  956712150, 957691963, 958660486, 959617721, 960563666, 961498323, 962421691, 963333772, 964234565, 965124072,
  966002292, 966869228, 967724880, 968569250, 969402338, 970224146, 971034676, 971833930, 972621908, 973398614,
  974164049, 974918215, 975661114, 976392750, 977113124, 977822240, 978520099, 979206705, 979882062, 980546171,
  981199036, 981840661, 982471049, 983090204, 983698129, 984294828, 984880306, 985454566, 986017613, 986569451,
  987110084, 987639516, 988157754, 988664801, 989160662, 989645343, 990118848, 990581183, 991032353, 991472364,
  991901221, 992318930, 992725497, 993120927, 993505228, 993878405, 994240465, 994591413, 994931257, 995260002,
  995577657, 995884227, 996179721, 996464144, 996737504, 996999808, 997251065, 997491281, 997720464, 997938621,
  998145762, 998341893, 998527024, 998701161, 998864314, 999016491, 999157700, 999287950, 999407250, 999515609,
  999613036, 999699539, 999775129, 999839814, 999893603, 999936507, 999968534, 999989696, 1000000000, 999999458,
  999988079, 999965874, 999932852, 999889024, 999834401, 999768993, 999692811, 999605865, 999508166, 999399725,
  999280554, 999150663, 999010064, 998858767, 998696785, 998524130, 998340811, 998146843, 997942235, 997727001,
  997501153, 997264702, 997017661, 996760042, 996491858, 996213122, 995923846, 995624043, 995313726, 994992908,
  994661603, 994319823, 993967582, 993604893, 993231770, 992848227, 992454278, 992049936, 991635216, 991210131,
  990774696, 990328925, 989872833, 989406434, 988929743, 988442774, 987945544, 987438065, 986920355, 986392427,
  985854297, 985305980, 984747493, 984178850, 983600067, 983011160, 982412146, 981803039, 981183856, 980554614,
  979915328, 979266015, 978606692, 977937374, 977258079, 976568824, 975869625, 975160499, 974441464, 973712537,
  972973734, 972225073, 971466572, 970698248, 969920118, 969132201, 968334515, 967527076, 966709903, 965883015,
  965046428, 964200162, 963344235, 962478665, 961603470, 960718670, 959824282, 958920326, 958006820, 957083783,
  956151235, 955209193, 954257677, 953296707, 952326302, 951346480, 950357262, 949358667, 948350713, 947333422,
  946306813, 945270904, 944225717, 943171271, 942107586, 941034682, 939952579, 938861297, 937760857, 936651278,
  935532582, 934404787, 933267916, 932121988, 930967024, 929803044, 928630070, 927448121, 926257219, 925057385,
  923848639, 922631003, 921404497, 920169143, 918924961, 917671972, 916410199, 915139661, 913860381, 912572380,
  911275679, 909970299, 908656262, 907333590, 906002304, 904662425, 903313976, 901956977, 900591452, 899217421,
  897834908, 896443935, 895044525, 893636699, 892220482, 890795896, 889362965, 887921711, 886472159, 885014331,
  883548252, 882073946, 880591436, 879100747, 877601902, 876094927, 874579845, 873056681, 871525460, 869986207,
  868438945, 866883701, 865320500, 863749365, 862170324, 860583400, 858988619, 857386007, 855775589, 854157391,
  852531438, 850897757, 849256372, 847607310, 845950596, 844286257, 842614319, 840934807, 839247747, 837553167,
  835851091, 834141547, 832424561, 830700158, 828968365, 827229209, 825482716, 823728913, 821967825, 820199480,
  818423903, 816641122, 814851163, 813054053, 811249818, 809438485, 807620080, 805794630, 803962162, 802122702,
  800276277, 798422914, 796562639, 794695478, 792821460, 790940610, 789052955, 787158521, 785257335, 783349424,
  781434815, 779513534, 777585607, 775651062, 773709924, 771762221, 769807978, 767847223, 765879981, 763906280,
  761926146, 759939605, 757946683, 755947408, 753941804, 751929899, 749911719, 747887290, 745856638, 743819790,
  741776772, 739727609, 737672328, 735610954, 733543515, 731470035, 729390541, 727305059, 725213614, 723116232,
  721012939, 718903761, 716788723, 714667851, 712541171, 710408708, 708270487, 706126533, 703976873, 701821532,
  699660535, 697493906, 695321672, 693143857, 690960486, 688771584, 686577177, 684377289, 682171945, 679961170,
  677744988, 675523424, 673296503, 671064249, 668826687, 666583841, 664335752, 662082459, 659824004, 657560426,
  655291763, 653018056, 650739344, 648455664, 646167054, 643873554, 641575200, 639272029, 636964080, 634651387,
  632333989, 630011921, 627685220, 625353920, 623018057, 620677666, 618332783, 615983441, 613629675, 611271519,
  608909007, 606542172, 604171047, 601795666, 599416062, 597032266, 594644311, 592252228, 589856051, 587455810,
  585051536, 582643261, 580231015, 577814829, 575394733, 572970757, 570542931, 568111285, 565675848, 563236649,
  560793717, 558347081, 555896770, 553442811, 550985232, 548524063, 546059329, 543591059, 541119280, 538644018,
  536165301, 533683156, 531197607, 528708683, 526216408, 523720808, 521221909, 518719737, 516214317, 513705672,
  511193830, 508678813, 506160646, 503639354, 501114961, 498587490, 496056966, 493523411, 490986849, 488447303,
  485904796, 483359351, 480810990, 478259736, 475705612, 473148638, 470588838, 468026232, 465460843, 462892692,
  460321799, 457748187, 455171876, 452592887, 450011240, 447426957, 444840056, 442250559, 439658485, 437063854,
  434466686, 431867000, 429264816, 426660152, 424053029, 421443465, 418831478, 416217087, 413600311, 410981169,
  408359677, 405735855, 403109721, 400481291, 397850584, 395217618, 392582409, 389944975, 387305333, 384663500,
  382019493, 379373329, 376725023, 374074594, 371422056, 368767427, 366110722, 363451957, 360791148, 358128311,
  355463462, 352796615, 350127787, 347456992, 344784246, 342111500, 339438754, 336766008, 334093262, 331420516,
  328747770, 326075024, 323402278, 320729532, 318056786, 315384040, 312711294, 310038548, 307365802, 304693056,
  302020310, 299347564, 296674818, 294002072, 291329326, 288656580, 285983834, 283311088, 280638342, 277965596,
  275292850, 272620104, 269947358, 267274612, 264601866, 261929120, 259256374, 256583628, 253910882, 251238136,
  248565390, 245892644, 243219898, 240547152, 237874406, 235201660, 232528914, 229856168, 227183422, 224510676,
  221837930, 219165184, 216492438, 213819692, 211146946, 208474200, 205801454, 203128708, 200455962, 197783216,
  195110470, 192437724, 189764978, 187092232, 184419486, 181746740, 179073994, 176401248, 173728502, 171055756,
  168383010, 165710264, 163037518, 160364772, 157692026, 155019280, 152346534, 149673788, 147001042, 144328296,
  141655550, 138982804, 136310058, 133637312, 130964566, 128291820, 125619074, 122946328, 120273582, 117600836,
  114928090, 112255344, 109582598, 106909852, 104237106, 101564360, 98891614, 96218868, 93546122, 90873376,
  88200630, 85527884, 82855138, 80182392, 77509646, 74836900, 72164154, 69491408, 66818662, 64145916,
  61473170, 58800424, 56127678, 53454932, 50782186, 48109440, 45436694, 42763948, 40091202, 37418456,
  34745710, 32072964, 29400217, 26727470, 24054723, 21381976, 18709229, 16036482, 13363735, 10690988,
  8018241, 5345494, 2672747, 0]

private def u130 : List Nat :=
[0, 346674428, 692629350, 1037864767, 1382380679, 1726177086, 2069253988, 2411611385, 2753249277, 3094167664,
  3434366546, 3773845923, 4112605795, 4450646162, 4787967024, 5124568381, 5460450233, 5795612580, 6130055422, 6463778759,
  6796782591, 7129066918, 7460631740, 7791477057, 8121602869, 8451009176, 8779695978, 9107663274, 9434911065, 9761439351,
  10087248132, 10412337407, 10736707177, 11060357442, 11383288202, 11705499456, 12026991205, 12347763449, 12667816187, 12987149420,
  13305763147, 13623657369, 13940832086, 14257287297, 14573023003, 14888039203, 15202335898, 15515913087, 15828770771, 16140908949,
  16452327622, 16763026789, 17073006451, 17382266607, 17690807258, 17998628403, 18305730043, 18612112177, 18917774806, 19222717929,
  19526941547, 19830445659, 20133230266, 20435295368, 20736640964, 21037267055, 21337173640, 21636360720, 21934828295, 22232576365,
  22529604929, 22825913988, 23121503542, 23416373591, 23710524135, 24003955174, 24296666707, 24588658735, 24879931259, 25170484278,
  25460317792, 25749431801, 26037826305, 26325501304, 26612456799, 26898692789, 27184209274, 27469006255, 27753083731, 28036441703,
  28319080170, 28600999133, 28882198592, 29162678546, 29442438996, 29721479942, 29999801383, 30277403320, 30554285753, 30830448682,
  31105892107, 31380616028, 31654620444, 31927905356, 32200470764, 32472316668, 32743443068, 33013849964, 33283537356, 33552505244,
  33820753628, 34088282508, 34355091884, 34621181755, 34886552122, 35151202985, 35415134344, 35678346199, 35940838549, 36202611395,
  36463664736, 36723998573, 36983612905, 37242507733, 37500683056, 37758138874, 38014875188, 38270891997, 38526189301, 38780767100,
  39034625394, 39287764182, 39540183465, 39791883243, 40042863515, 40293124282, 40542665543, 40791487299, 41039589548, 41286972291,
  41533635528, 41779579259, 42024803484, 42269308203, 42513093415, 42756159121, 42998505320, 43240132012, 43481039198, 43721226877,
  43960695049, 44199443714, 44437472871, 44674782521, 44911372664, 45147243300, 45382394428, 45616826049, 45850538163, 46083530769,
  46315803868, 46547357459, 46778191542, 47008306118, 47237701186, 47466376747, 47694332800, 47921569346, 48148086385, 48373883916,
  48598961940, 48823320457, 49046959467, 49269878970, 49492078966, 49713559455, 49934320437, 50154361913, 50373683883, 50592286346,
  50810169303, 51027332755, 51243776701, 51459501142, 51674506077, 51888791507, 52102357433, 52315203854, 52527330771, 52738738184,
  52949426093, 53159394499, 53368643401, 53577172800, 53784982697, 53992073091, 54198443983, 54404095373, 54609027261, 54813239648,
  55016732534, 55219505919, 55421559803, 55622894187, 55823509070, 56023404453, 56222580336, 56421036720, 56618773604, 56815790989,
  57012088874, 57207667260, 57402526147, 57596665535, 57790085424, 57982785813, 58174766703, 58366028094, 58556569986, 58746392379,
  58935495273, 59123878667, 59311542561, 59498486956, 59684711851, 59870217245, 60055003139, 60239069532, 60422416424, 60605043815,
  60786951704, 60968140091, 61148608976, 61328358358, 61507388237, 61685698612, 61863289483, 62040160850, 62216312712, 62391745068,
  62566457918, 62740451262, 62913725098, 63086279427, 63258114248, 63429229560, 63599625363, 63769301656, 63938258438, 64106495709,
  64274013469, 64440811717, 64606890452, 64772249674, 64936889383, 65100809578, 65264010258, 65426491423, 65588253072, 65749295205,
  65909617822, 66069220922, 66228104505, 66386268571, 66543713119, 66700438149, 66856443661, 67011729654, 67166296128, 67320143084,
  67473270521, 67625678439, 67777366838, 67928335719, 68078585081, 68228114924, 68376925249, 68525016056, 68672387345, 68819039117,
  68964971372, 69110184111, 69254677334, 69398451041, 69541505234, 69683839913, 69825455079, 69966350732, 70106526874, 70245983505,
  70384720626, 70522738239, 70660036344, 70796614943, 70932474036, 71067613625, 71202033712, 71335734297, 71468715382, 71600976969,
  71732519058, 71863341652, 71993444751, 72122828358, 72251492474, 72379437100, 72506662238, 72633167889, 72758954055, 72884020738,
  73008367939, 73131995659, 73254903900, 73377092664, 73498561951, 73619311763, 73739342101, 73858652967, 73977244361, 74095116284,
  74212268737, 74328701721, 74444415236, 74559409283, 74673683861, 74787238971, 74900074613, 75012190786, 75123587490, 75234264725,
  75344222489, 75453460782, 75561979603, 75669778950, 75776858822, 75883219217, 75988860133, 76093781569, 76197983523, 76301465992,
  76404228974, 76506272467, 76607596468, 76708200974, 76808085983, 76907251492, 77005697498, 77103423998, 77200430989, 77296718467,
  77392286430, 77487134874, 77581263796, 77674673193, 77767363061, 77859333397, 77950584198, 78041115461, 78130927182, 78220019358,
  78308391986, 78396045063, 78482978586, 78569192552, 78654686959, 78739461803, 78823517082, 78906852794, 78989468937, 79071365508,
  79152542505, 79232999927, 79312737772, 79391756038, 79470054725, 79547633831, 79624493355, 79700633297, 79776053657, 79850754434,
  79924735629, 79997997242, 80070539274, 80142361725, 80213464597, 80283847892, 80353511610, 80422455754, 80490680327, 80558185330,
  80624970767, 80691036641, 80756382955, 80821009713, 80884916918, 80948104575, 81010572689, 81072321264, 81133350305, 81193659818,
  81253249808, 81312120281, 81370271242, 81427702699, 81484414657, 81540407124, 81595680106, 81650233611, 81704067645, 81757182216,
  81809577332, 81861253000, 81912209229, 81962446026, 82011963399, 82060761356, 82108839906, 82156199056, 82202838814, 82248759189,
  82293960188, 82338441820, 82382204092, 82425247011, 82467570585, 82509174822, 82550059728, 82590225309, 82629671572, 82668398523,
  82706406167, 82743694509, 82780263553, 82816113303, 82851243762, 82885654933, 82919346818, 82952319417, 82984572730, 83016106756,
  83046921493, 83077016938, 83106393086, 83135049932, 83162987468, 83190205686, 83216704576, 83242484125, 83267544320, 83291885146,
  83315506586, 83338408623, 83360591238, 83382054412, 83402798125, 83422822355, 83442127081, 83460712282, 83478577935, 83495724017,
  83512150507, 83527857381, 83542844618, 83557112195, 83570660090, 83583488282, 83595596750, 83606985473, 83617654431, 83627603605,
  83636832976, 83645342526, 83653132239, 83660202098, 83666552088, 83672182195, 83677092407, 83681282711, 83684753097, 83687503555,
  83689534077, 83690844656, 83691435286, 83691305963, 83690456684, 83688887447, 83686598252, 83683589100, 83679859993, 83675410935,
  83670241933, 83664352993, 83657744124, 83650415336, 83642366640, 83633598050, 83624109581, 83613901248, 83602973070, 83591325065,
  83578957254, 83565869659, 83552062303, 83537535211, 83522288408, 83506321922, 83489635780, 83472230013, 83454104650, 83435259724,
  83415695267, 83395411312, 83374407894, 83352685049, 83330242812, 83307081220, 83283200311, 83258600123, 83233280694, 83207242064,
  83180484272, 83153007357, 83124811359, 83095896319, 83066262276, 83035909270, 83004837340, 82973046526, 82940536867, 82907308401,
  82873361166, 82838695199, 82803310537, 82767207214, 82730385265, 82692844723, 82654585619, 82615607983, 82575911843, 82535497226,
  82494364157, 82452512658, 82409942749, 82366654448, 82322647770, 82277922727, 82232479328, 82186317579, 82139437483, 82091839038,
  82043522240, 81994487080, 81944733545, 81894261616, 81843071272, 81791162484, 81738535219, 81685189439, 81631125098, 81576342146,
  81520840525, 81464620170, 81407681009, 81350022962, 81291645940, 81232549847, 81172734576, 81112200011, 81050946026, 80988972484,
  80926279236, 80862866120, 80798732962, 80733879574, 80668305751, 80602011273, 80534995901, 80467259416, 80398801615, 80329622314,
  80259721344, 80189098553, 80117753804, 80045686981, 79972897979, 79899386707, 79825153089, 79750197063, 79674518580, 79598117605,
  79520994116, 79443148103, 79364579568, 79285288524, 79205274997, 79124539022, 79043080647, 78960899928, 78877996931, 78794371732,
  78710024417, 78624955079, 78539163820, 78452650750, 78365415986, 78277459653, 78188781883, 78099382815, 78009262592, 77918421366,
  77826859292, 77734576532, 77641573250, 77547849617, 77453405808, 77358242000, 77262358375, 77165755122, 77068432444, 76970390543,
  76871629625, 76772149895, 76671951559, 76571034823, 76469399894, 76367046976, 76263976279, 76160188011, 76055682378, 75950459583,
  75844519827, 75737863308, 75630490221, 75522400757, 75413595103, 75304073442, 75193835952, 75082882807, 74971214175, 74858830218,
  74745731092, 74631916948, 74517387931, 74402144180, 74286185826, 74169512992, 74052125791, 73934024327, 73815208696, 73695678983,
  73575435261, 73454477594, 73332806033, 73210420619, 73087321378, 72963508326, 72838981462, 72713740775, 72587786240, 72461117813,
  72333735437, 72205639038, 72076828523, 71947303785, 71817064695, 71686111109, 71554442860, 71422059762, 71288961608, 71155148170,
  71020619195, 70885374408, 70749413509, 70612736172, 70475342045, 70337230749, 70198401875, 70058854985, 69918589612, 69777605255,
  69635901381, 69493477420, 69350332766, 69206466774, 69061878759, 68916567995, 68770533711, 68623775089, 68476291264, 68328081319,
  68179144283, 68029479128, 67879084765, 67727960039, 67576103729, 67423514538, 67270191092, 67116131932, 66961335506, 66805800163,
  66649524143, 66492505563, 66334742407, 66176232505, 66016973513, 65856962877, 65696202719, 65534695207, 65372442389, 65209446152,
  65045708428, 64881231113, 64716016786, 64550066665, 64383382577, 64215966311, 64047819619, 63878944216, 63709341780, 63539013950,
  63367962329, 63196188437, 63023693801, 62850479912, 62676548223, 62501900148, 62326537064, 62150460261, 61973671041, 61796170666,
  61617960361, 61439041311, 61259414612, 61079081374, 60898042665, 60716299515, 60533852914, 60350703813, 60166853122, 59982301712,
  59797050359, 59611099853, 59424450943, 59237104336, 59049060698, 58860320653, 58670885458, 58480756886, 58289935301, 58098421139,
  57906214677, 57713316146, 57519725853, 57325443938, 57130470496, 56934806307, 56738451367, 56541405624, 56343668978, 56145241281,
  55946122335, 55746311892, 55545809786, 55344615666, 55142729128, 54940149716, 54736877059, 54532910590, 54328249687, 54122893816,
  53916842239, 53710094602, 53502650193, 53294508089, 53085667304, 52876126789, 52665885430, 52454942207, 52243295869, 52030945097,
  51817888500, 51604124615, 51389652076, 51174469266, 50958574491, 50741965974, 50524642121, 50306601124, 50087840687, 49868358844,
  49648153440, 49427222051, 49205562470, 48983172046, 48760048419, 48536188676, 48311590088, 48086249728, 47860164529, 47633331327,
  47405746794, 47177407433, 46948309628, 46718449608, 46487823445, 46256427056, 46024256143, 45791306408, 45557573162, 45323051507,
  45087736325, 44851622261, 44614703708, 44376974797, 44138429368, 43899060959, 43658862779, 43417827770, 43175948375, 42933216621,
  42689624080, 42445161823, 42199820369, 41953589630, 41706458838, 41458416494, 41209450182, 40959546494, 40708690880, 40456867444,
  40204058699, 39950245204, 39695405114, 39439513520, 39182540724, 38925092280, 38667176110, 38408778835, 38149881470, 37890491958,
  37630607417, 37370318543, 37109451035, 36848085180, 36586217965, 36323846338, 36060967203, 35797577423, 35533673815, 35269253154,
  35004306264, 34738835733, 34472838192, 34206310225, 33939248364, 33671649089, 33403502639, 33134811586, 32865572248, 32595780901,
  32325433735, 32054520429, 31783043542, 31510999110, 31238383077, 30965191335, 30691419709, 30417063956, 30142119759, 29866575804,
  29590434565, 29313691503, 29036341999, 28758381353, 28479804784, 28200695198, 27921120973, 27640900771, 27360044204, 27078530993,
  26796355637, 26513527924, 26230026766, 25945846370, 25661075852, 25375614020, 25089454693, 24802591595, 24515018288, 24226728217,
  23937714704, 23647988047, 23357524084, 23066315693, 22774355558, 22481654233, 22188186039, 21893943186, 21598936382, 21303138689,
  21006599299, 20709271354, 20411126599, 20112156028, 19812350363, 19511700108, 19210216373, 18907868247, 18604645448, 18300537436,
  17995533330, 17689644442, 17382836757, 17075098420, 16766417242, 16456814965, 16146262439, 15834694281, 15522151039, 15208606241,
  14894022772, 14578426491, 14261757238, 13944050437, 13625231693, 13305322206, 12984293185, 12662123808, 12338798164, 12014291980,
  11688579779, 11361642663, 11033456998, 10703998285, 10373242799, 10041158229, 9707740539, 9372934398, 9036707977, 8699027717,
  8359857885, 8019160287, 7676895142, 7333018895, 6987486121, 6640247481, 6291261529, 5940456401, 5587770298, 5233136193,
  4876480563, 4517722719, 4156774235, 3793536551, 3427904105, 3059745804, 2688920682, 2315266636, 1938594082, 1558680498,
  1175254224, 787983481, 396447804, 0]

private def c170_m0 : List Nat :=
[0, 295379735, 590153588, 884321488, 1177883363, 1470839143, 1763188758, 2054932137, 2346069209, 2636599905,
  2926524154, 3215841887, 3504553035, 3792657528, 4080155296, 4367046271, 4653330384, 4939007567, 5224077751, 5508540867,
  5792396848, 6075645626, 6358287133, 6640321302, 6921748066, 7202567357, 7482779109, 7762383255, 8041379728, 8319768462,
  8597549391, 8874722450, 9151287572, 9427244692, 9702593745, 9977334666, 10251467390, 10524991853, 10797907990, 11070215737,
  11341915030, 11613005805, 11883487999, 12153361548, 12422626389, 12691282460, 12959329697, 13226768039, 13493597423, 13759817787,
  14025429069, 14290431208, 14554824143, 14818607812, 15081782155, 15344347111, 15606302619, 15867648620, 16128385054, 16388511861,
  16648028981, 16906936356, 17165233926, 17422921633, 17679999418, 17936467223, 18192324990, 18447572662, 18702210180, 18956237488,
  19209654529, 19462461246, 19714657582, 19966243481, 20217218887, 20467583744, 20717337997, 20966481591, 21215014470, 21462936580,
  21710247866, 21956948274, 22203037750, 22448516240, 22693383691, 22937640050, 23181285263, 23424319277, 23666742041, 23908553501,
  24149753606, 24390342304, 24630319544, 24869685274, 25108439443, 25346582000, 25584112895, 25821032077, 26057339497, 26293035104,
  26528118849, 26762590682, 26996450555, 27229698418, 27462334223, 27694357921, 27925769464, 28156568805, 28386755895, 28616330687,
  28845293133, 29073643186, 29301380799, 29528505926, 29755018520, 29980918535, 30206205924, 30430880642, 30654942642, 30878391879,
  31101228308, 31323451884, 31545062561, 31766060294, 31986445039, 32206216751, 32425375385, 32643920898, 32861853245, 33079172382,
  33295878265, 33511970850, 33727450094, 33942315954, 34156568386, 34370207347, 34583232795, 34795644686, 35007442978, 35218627629,
  35429198596, 35639155837, 35848499310, 36057228973, 36265344784, 36472846702, 36679734686, 36886008694, 37091668685, 37296714619,
  37501146455, 37704964153, 37908167672, 38110756972, 38312732014, 38514092757, 38714839163, 38914971192, 39114488804, 39313391962,
  39511680626, 39709354758, 39906414320, 40102859274, 40298689582, 40493905207, 40688506111, 40882492258, 41075863610, 41268620132,
  41460761786, 41652288537, 41843200350, 42033497189, 42223179018, 42412245803, 42600697509, 42788534102, 42975755548, 43162361813,
  43348352863, 43533728666, 43718489188, 43902634397, 44086164261, 44269078748, 44451377827, 44633061466, 44814129634, 44994582301,
  45174419436, 45353641010, 45532246992, 45710237354, 45887612067, 46064371102, 46240514431, 46416042026, 46590953860, 46765249906,
  46938930137, 47111994526, 47284443048, 47456275677, 47627492387, 47798093154, 47968077953, 48137446760, 48306199551, 48474336303,
  48641856993, 48808761598, 48975050096, 49140722465, 49305778684, 49470218732, 49634042588, 49797250231, 49959841642, 50121816801,
  50283175688, 50443918286, 50604044575, 50763554538, 50922448157, 51080725414, 51238386293, 51395430777, 51551858850, 51707670496,
  51862865699, 52017444445, 52171406718, 52324752505, 52477481791, 52629594562, 52781090805, 52931970507, 53082233655, 53231880237,
  53380910240, 53529323653, 53677120464, 53824300662, 53970864236, 54116811175, 54262141469, 54406855107, 54550952080, 54694432377,
  54837295990, 54979542909, 55121173125, 55262186629, 55402583412, 55542363466, 55681526783, 55820073354, 55958003171, 56095316226,
  56232012511, 56368092019, 56503554741, 56638400670, 56772629799, 56906242119, 57039237623, 57171616303, 57303378152, 57434523162,
  57565051324, 57694962631, 57824257075, 57952934647, 58080995339, 58208439142, 58335266048, 58461476047, 58587069129, 58712045285,
  58836404504, 58960146776, 59083272090, 59205780434, 59327671796, 59448946164, 59569603524, 59689643862, 59809067164, 59927873414,
  60046062597, 60163634697, 60280589698, 60396927583, 60512648335, 60627751937, 60742238371, 60856107620, 60969359667, 61081994495,
  61194012085, 61305412421, 61416195485, 61526361261, 61635909731, 61744840878, 61853154687, 61960851141, 62067930224, 62174391921,
  62280236217, 62385463097, 62490072547, 62594064553, 62697439103, 62800196184, 62902335784, 63003857891, 63104762495, 63205049585,
  63304719153, 63403771189, 63502205686, 63600022636, 63697222033, 63793803870, 63889768143, 63985114848, 64079843981, 64173955540,
  64267449523, 64360325930, 64452584760, 64544226014, 64635249694, 64725655803, 64815444344, 64904615322, 64993168742, 65081104610,
  65168422934, 65255123722, 65341206983, 65426672727, 65511520965, 65595751709, 65679364972, 65762360768, 65844739112, 65926500019,
  66007643506, 66088169590, 66168078290, 66247369625, 66326043615, 66404100282, 66481539647, 66558361734, 66634566566, 66710154168,
  66785124565, 66859477784, 66933213852, 67006332797, 67078834648, 67150719435, 67221987188, 67292637937, 67362671715, 67432088554,
  67500888488, 67569071551, 67636637777, 67703587202, 67769919862, 67835635794, 67900735035, 67965217623, 68029083597, 68092332995,
  68154965857, 68216982223, 68278382134, 68339165630, 68399332752, 68458883542, 68517818041, 68576136292, 68633838336, 68690924217,
  68747393976, 68803247657, 68858485302, 68913106954, 68967112656, 69020502450, 69073276379, 69125434486, 69176976813, 69227903402,
  69278214295, 69327909533, 69376989157, 69425453207, 69473301724, 69520534748, 69567152317, 69613154469, 69658541242, 69703312672,
  69747468796, 69791009648, 69833935262, 69876245671, 69917940907, 69959021000, 69999485980, 70039335874, 70078570709, 70117190509,
  70155195298, 70192585098, 70229359929, 70265519808, 70301064752, 70335994775, 70370309888, 70404010101, 70437095422, 70469565855,
  70501421402, 70532662063, 70563287835, 70593298711, 70622694682, 70651475735, 70679641855, 70707193022, 70734129212, 70760450399,
  70786156552, 70811247635, 70835723609, 70859584430, 70882830048, 70905460410, 70927475456, 70948875121, 70969659334, 70989828018,
  71009381090, 71028318459, 71046640028, 71064345691, 71081435335, 71097908837, 71113766065, 71129006897, 71143631220, 71157638931,
  71171029941, 71183804169, 71195961541, 71207501993, 71218425469, 71228731921, 71238421307, 71247493596, 71255948761, 71263786785,
  71271007657, 71277611374, 71283597938, 71288967360, 71293719656, 71297854849, 71301372968, 71304274048, 71306558130, 71308225262,
  71309275495, 71309708889, 71309525508, 71308725422, 71307308707, 71305275442, 71302625711, 71299359605, 71295477217, 71290978645,
  71285863991, 71280133362, 71273786868, 71266824623, 71259246745, 71251053356, 71242244580, 71232820545, 71222781383, 71212127229,
  71200858220, 71188974495, 71176476197, 71163363474, 71149636474, 71135295346, 71120340242, 71104771315, 71088588721, 71071792618,
  71054383165, 71036360522, 71017724850, 70998476312, 70978615073, 70958141296, 70937055148, 70915356794, 70893046400, 70870124134,
  70846590162, 70822444652, 70797687770, 70772319684, 70746340559, 70719750561, 70692549856, 70664738608, 70636316981, 70607285137,
  70577643238, 70547391443, 70516529911, 70485058799, 70452978262, 70420288453, 70386989523, 70353081624, 70318564911, 70283439536,
  70247705649, 70211363395, 70174412917, 70136854354, 70098687841, 70059913508, 70020531487, 69980541902, 69939944875, 69898740522,
  69856928955, 69814510279, 69771484596, 69727852002, 69683612587, 69638766436, 69593313627, 69547254233, 69500588321, 69453315950,
  69405437175, 69356952042, 69307860592, 69258162860, 69207858873, 69156948650, 69105432202, 69053309531, 69000580632, 68947245490,
  68893304082, 68838756374, 68783602324, 68727841881, 68671474982, 68614501555, 68556921516, 68498734772, 68439941219, 68380540740,
  68320533206, 68259918477, 68198696399, 68136866806, 68074429517, 68011384339, 67947731063, 67883469467, 67818599313, 67753120348,
  67687032302, 67620334889, 67553027805, 67485110729, 67416583322, 67347445225, 67277696060, 67207335428, 67136362910, 67064778065,
  66992580429, 66919769514, 66846344809, 66772305775, 66697651848, 66622382435, 66546496915, 66469994635, 66392874911, 66315137026,
  66236780227, 66157803725, 66078206689, 65997988249, 65917147489, 65835683448, 65753595112, 65670881415, 65587541232, 65503573375,
  65418976587, 65333749535, 65247890801, 65161398873, 65074272129, 64986508816, 64898110397, 64809078317, 64719414364, 64629120476,
  64538198023, 64446648358, 64354472790, 64261672633, 64168249184, 64074203720, 63979537501, 63884251741, 63788347661, 63691826465,
  63594689337, 63496937443, 63398571903, 63299593791, 63200004218, 63099804328, 62998995139, 62897577621, 62795552837, 62692921802,
  62589685541, 62485845200, 62381401709, 62276355949, 62170708810, 62064461222, 61957614038, 61850168090, 61742124192, 61633483137,
  61524245701, 61414412668, 61303984804, 61192962824, 61081347423, 60969139309, 60856339168, 60742947729, 60628965638, 60514393426,
  60399231667, 60283480916, 60167142256, 60050215740, 59932701892, 59814601216, 59695914195, 59576641290, 59456782942, 59336339570,
  59215311571, 59093699287, 58971503072, 58848723259, 58725360158, 58601414057, 58476885223, 58351773862, 58226080195, 58099804419,
  57972946710, 57845507218, 57717486033, 57588883259, 57459698977, 57329933241, 57199586084, 57068657511, 56937147504, 56805056020,
  56672382948, 56539128193, 56405291634, 56270873123, 56135872485, 56000289519, 55864124513, 55727378154, 55590050059, 55452139903,
  55313647245, 55174571614, 55034912598, 54894669664, 54753842249, 54612430316, 54470433234, 54327850339, 54184680933, 54040924286,
  53896579633, 53751646173, 53606123171, 53460009755, 53313305015, 53166008004, 53018117842, 52869633504, 52720553924, 52570878106,
  52420604901, 52269733457, 52118262649, 51966191195, 51813517766, 51660240986, 51506359432, 51351871755, 51196776430, 51041071883,
  50884756485, 50727828554, 50570286484, 50412128477, 50253352678, 50093957169, 49933940172, 49773299748, 49612033585, 49450139622,
  49287615655, 49124459274, 48960668236, 48796239957, 48631172075, 48465461806, 48299106506, 48132103377, 47964449515, 47796141939,
  47627177543, 47457553089, 47287265247, 47116310566, 46944685473, 46772386275, 46599409110, 46425750115, 46251405124, 46076369809,
  45900639668, 45724210015, 45547075967, 45369232436, 45190674105, 45011395423, 44831390579, 44650653552, 44469177934, 44286956988,
  44103983624, 43920250358, 43735749274, 43550471982, 43364409559, 43177552511, 42989890626, 42801412920, 42612107515, 42421961482,
  42230960650, 42039089322, 41846329919, 41652662451, 41458062859, 41263075466, 41067698532, 40871991896, 40675982804, 40479576835,
  40282772185, 40085562767, 39887951005, 39689935040, 39491512991, 39292682959, 39093438636, 38893782473, 38693712509, 38493226763,
  38292323233, 38090995373, 37889236554, 37687053818, 37484454292, 37281417365, 37077936178, 36874027278, 36669683774, 36464908205,
  36259722260, 36054090164, 35848004773, 35641468579, 35434489009, 35227053858, 35019160696, 34810807055, 34601990457, 34392708382,
  34182963385, 33972752916, 33762069222, 33550909647, 33339276779, 33127167929, 32914591018, 32701532663, 32487973878, 32273922601,
  32059375949, 31844424615, 31628894295, 31412865272, 31196334531, 30979299017, 30761755631, 30543701232, 30325132635, 30106046611,
  29886433981, 29666297330, 29445633286, 29224438428, 29002709286, 28780442336, 28557627812, 28334268284, 28110360066, 27885899429,
  27660882560, 27435299134, 27209151706, 26982436307, 26755148877, 26527285304, 26298841409, 26069812943, 25840195586, 25609978019,
  25379162710, 25147745116, 24915720613, 24683084496, 24449831978, 24216045960, 23981794815, 23746897199, 23511362718, 23275171087,
  23038316800, 22800809639, 22562628508, 22323767608, 22084316049, 21844172632, 21603331169, 21361785377, 21119528811, 20876554908,
  20632856983, 20388445325, 20143295764, 19897401169, 19650754216, 19403365451, 19155209185, 18906277618, 18656581449, 18406093730,
  18154863643, 17902844319, 17650007491, 17396344142, 17141844983, 16886500506, 16630321808, 16373277965, 16115358682, 15856553404,
  15596851237, 15336263476, 15074756093, 14812317215, 14548934636, 14284630081, 14019374381, 13753102135, 13485853871, 13217603096,
  12948312673, 12678008439, 12406630210, 12134213385, 11860683542, 11586061855, 11310319503, 11033435633, 10755394302, 10476171203,
  10195740823, 9914084226, 9631177737, 9346996814, 9061517685, 8774707990, 8486563640, 8197029248, 7906072923, 7613661041,
  7319757796, 7024324916, 6727322535, 6428707006, 6128432801, 5826450469, 5522718437, 5217164701, 4909727305, 4600339041,
  4288926183, 3975407805, 3659695206, 3341689499, 3021284734, 2698349338, 2372741749, 2044299097, 1712830774, 1378112827,
  1039871446, 697771271, 351384674, 0]

private def c170_out : List Nat :=
[0, 290832766, 581065236, 870697381, 1159729173, 1448160584, 1735991586, 2023222152, 2309852253, 2595881861,
  2881310949, 3166139488, 3450367451, 3733994811, 4017021540, 4299447611, 4581272996, 4862497668, 5143121599, 5423144763,
  5702567132, 5981388680, 6259609379, 6537229203, 6814248125, 7090666118, 7366483155, 7641699210, 7916314257, 8190328269,
  8463741220, 8736553083, 9008763833, 9280373443, 9551381888, 9821789141, 10091595177, 10360799970, 10629403495, 10897405726,
  11164806637, 11431606203, 11697804399, 11963401200, 12228396581, 12492790517, 12756582983, 13019773954, 13282363405, 13544351312,
  13805737651, 14066522397, 14326705526, 14586287013, 14845266835, 15103644967, 15361421386, 15618596068, 15875168990, 16131140128,
  16386509458, 16641276957, 16895442602, 17149006370, 17401968238, 17654328183, 17906086182, 18157242213, 18407796253, 18657748280,
  18907098271, 19155846204, 19403992058, 19651535810, 19898477438, 20144816921, 20390554237, 20635689364, 20880222281, 21124152967,
  21367481401, 21610207562, 21852331429, 22093852980, 22334772196, 22575089056, 22814803539, 23053915625, 23292425294, 23530332525,
  23767637299, 24004339595, 24240439394, 24475936677, 24710831423, 24945123614, 25178813229, 25411900250, 25644384658, 25876266433,
  26107545556, 26338222009, 26568295773, 26797766829, 27026635159, 27254900744, 27482563566, 27709623606, 27936080847, 28161935270,
  28387186857, 28611835590, 28835881451, 29059324422, 29282164485, 29504401623, 29726035818, 29947067052, 30167495308, 30387320568,
  30606542815, 30825162031, 31043178198, 31260591299, 31477401317, 31693608234, 31909212033, 32124212696, 32338610206, 32552404546,
  32765595698, 32978183645, 33190168370, 33401549855, 33612328083, 33822503037, 34032074699, 34241043052, 34449408079, 34657169762,
  34864328085, 35070883030, 35276834580, 35482182717, 35686927425, 35891068686, 36094606483, 36297540799, 36499871617, 36701598920,
  36902722691, 37103242914, 37303159571, 37502472645, 37701182120, 37899287978, 38096790204, 38293688780, 38489983690, 38685674917,
  38880762445, 39075246258, 39269126339, 39462402672, 39655075241, 39847144031, 40038609025, 40229470207, 40419727561, 40609381072,
  40798430725, 40986876504, 41174718394, 41361956379, 41548590445, 41734620577, 41920046760, 42104868979, 42289087220, 42472701468,
  42655711710, 42838117931, 43019920118, 43201118257, 43381712334, 43561702336, 43741088250, 43919870063, 44098047761, 44275621333,
  44452590766, 44628956047, 44804717165, 44979874107, 45154426862, 45328375419, 45501719766, 45674459892, 45846595786, 46018127438,
  46189054837, 46359377973, 46529096836, 46698211417, 46866721705, 47034627692, 47201929368, 47368626724, 47534719752, 47700208444,
  47865092791, 48029372785, 48193048419, 48356119685, 48518586576, 48680449085, 48841707205, 49002360930, 49162410254, 49321855170,
  49480695672, 49638931755, 49796563414, 49953590644, 50110013439, 50265831795, 50421045708, 50575655173, 50729660186, 50883060744,
  51035856843, 51188048479, 51339635650, 51490618352, 51640996583, 51790770340, 51939939620, 52088504422, 52236464743, 52383820581,
  52530571935, 52676718804, 52822261185, 52967199078, 53111532482, 53255261395, 53398385817, 53540905746, 53682821183, 53824132126,
  53964838575, 54104940530, 54244437990, 54383330955, 54521619425, 54659303400, 54796382879, 54932857862, 55068728349, 55203994339,
  55338655832, 55472712828, 55606165327, 55739013327, 55871256828, 56002895830, 56133930331, 56264360330, 56394185826, 56523406818,
  56652023304, 56780035281, 56907442748, 57034245702, 57160444140, 57286038059, 57411027455, 57535412325, 57659192663, 57782368465,
  57904939726, 58026906439, 58148268598, 58269026196, 58389179225, 58508727677, 58627671542, 58746010810, 58863745470, 58980875511,
  59097400920, 59213321685, 59328637792, 59443349228, 59557455979, 59670958031, 59783855369, 59896147978, 60007835842, 60118918947,
  60229397277, 60339270817, 60448539551, 60557203464, 60665262540, 60772716764, 60879566121, 60985810596, 61091450174, 61196484840,
  61300914580, 61404739380, 61507959226, 61610574104, 61712584002, 61813988907, 61914788806, 62014983688, 62114573542, 62213558357,
  62311938123, 62409712830, 62506882469, 62603447031, 62699406509, 62794760895, 62889510183, 62983654367, 63077193441, 63170127401,
  63262456243, 63354179964, 63445298561, 63535812032, 63625720377, 63715023595, 63803721687, 63891814654, 63979302498, 64066185222,
  64152462830, 64238135326, 64323202715, 64407665003, 64491522197, 64574774305, 64657421335, 64739463297, 64820900200, 64901732056,
  64981958876, 65061580672, 65140597457, 65219009246, 65296816053, 65374017893, 65450614783, 65526606740, 65601993782, 65676775927,
  65750953194, 65824525603, 65897493175, 65969855931, 66041613893, 66112767084, 66183315527, 66253259245, 66322598263, 66391332607,
  66459462302, 66526987374, 66593907850, 66660223758, 66725935125, 66791041981, 66855544354, 66919442273, 66982735768, 67045424870,
  67107509609, 67168990016, 67229866123, 67290137961, 67349805561, 67408868956, 67467328178, 67525183260, 67582434233, 67639081130,
  67695123984, 67750562828, 67805397693, 67859628613, 67913255619, 67966278743, 68018698018, 68070513475, 68121725145, 68172333060,
  68222337250, 68271737745, 68320534575, 68368727769, 68416317355, 68463303361, 68509685814, 68555464741, 68600640167, 68645212116,
  68689180612, 68732545678, 68775307335, 68817465603, 68859020502, 68899972049, 68940320261, 68980065153, 69019206738, 69057745028,
  69095680033, 69133011761, 69169740219, 69205865411, 69241387340, 69276306006, 69310621407, 69344333539, 69377442395, 69409947966,
  69441850240, 69473149202, 69503844835, 69533937118, 69563426027, 69592311535, 69620593611, 69648272221, 69675347327, 69701818887,
  69727686855, 69752951181, 69777611810, 69801668682, 69825121733, 69847970894, 69870216089, 69891857238, 69912894255, 69933327047,
  69953155514, 69972379551, 69990999043, 70009013870, 70026423901, 70043228999, 70059429014, 70075023808, 70090013252, 70104397226,
  70118175623, 70131348345, 70143915302, 70155876411, 70167231599, 70177980799, 70188123953, 70197661010, 70206591926, 70214916664,
  70222635195, 70229747496, 70236253552, 70242153353, 70247446896, 70252134185, 70256215229, 70259690044, 70262558650, 70264821075,
  70266477351, 70267527516, 70267971614, 70267809695, 70267041813, 70265668027, 70263688401, 70261103003, 70257911906, 70254115186,
  70249712925, 70244705207, 70239092120, 70232873757, 70226050214, 70218621590, 70210587988, 70201949514, 70192706277, 70182858389,
  70172405966, 70161349124, 70149687983, 70137422668, 70124553304, 70111080018, 70097002938, 70082322195, 70067037921, 70051150250,
  70034659318, 70017565262, 69999868220, 69981568332, 69962665737, 69943160576, 69923052991, 69902343124, 69881031118, 69859117116,
  69836601260, 69813483694, 69789764560, 69765444001, 69740522158, 69714999174, 69688875189, 69662150343, 69634824776, 69606898625,
  69578372028, 69549245119, 69519518033, 69489190901, 69458263854, 69426737020, 69394610526, 69361884499, 69328559069, 69294634363,
  69260110505, 69224987617, 69189265815, 69152945214, 69116025924, 69078508050, 69040391698, 69001676968, 68962363957, 68922452755,
  68881943448, 68840836118, 68799130840, 68756827685, 68713926718, 68670427999, 68626331581, 68581637511, 68536345830, 68490456574,
  68443969770, 68396885440, 68349203600, 68300924259, 68252047418, 68202573072, 68152501205, 68101831795, 68050564811, 67998700213,
  67946237952, 67893177969, 67839520197, 67785264558, 67730410965, 67674959320, 67618909515, 67562261430, 67505014936, 67447169891,
  67388726141, 67329683520, 67270041849, 67209800936, 67148960575, 67087520548, 67025480621, 66962840546, 66899600060, 66835758885,
  66771316725, 66706273269, 66640628189, 66574381138, 66507531751, 66440079645, 66372024416, 66303365641, 66234102875, 66164235652,
  66093763483, 66022685856, 65951002234, 65878712053, 65805814724, 65732309630, 65658196123, 65583473527, 65508141133, 65432198199,
  65355643947, 65278477563, 65200698192, 65122304938, 65043296862, 64963672976, 64883432244, 64802573574, 64721095817, 64638997760,
  64556278121, 64472935543, 64388968584, 64304375707, 64219155266, 64133305484, 64046827782, 63959723562, 63871994569, 63783642700,
  63694669284, 63605075632, 63514863012, 63424032698, 63332585946, 63240523993, 63147848058, 63054559315, 62960658947, 62866148118,
  62771027972, 62675299637, 62578964193, 62482022677, 62384476161, 62286325752, 62187572429, 62088217125, 61988260865, 61887704628,
  61786549402, 61684796296, 61582446202, 61479499966, 61375958443, 61271822527, 61167093034, 61061770761, 60955856487, 60849350970,
  60742254951, 60634569180, 60526294388, 60417431256, 60307980446, 60197942630, 60087318462, 59976108638, 59864313770, 59751934356,
  59638970938, 59525424037, 59411294705, 59296582962, 59181289301, 59065414193, 58948958089, 58831921420, 58714304594, 58596108000,
  58477332004, 58357976917, 58238043063, 58117530744, 57996440240, 57874771810, 57752525689, 57629702055, 57506301099, 57382322989,
  57257767871, 57132635867, 57006927038, 56880641459, 56753779182, 56626340234, 56498324619, 56369732314, 56240563274, 56110817427,
  55980494635, 55849594777, 55718117703, 55586063239, 55453431184, 55320221309, 55186433876, 55052069545, 54917127907, 54781608612,
  54645511193, 54508835152, 54371580052, 54233745335, 54095330412, 53956335221, 53816759106, 53676601378, 53535861315, 53394538162,
  53252631129, 53110139391, 52967062190, 52823398629, 52679147774, 52534308655, 52388880368, 52242861864, 52096252055, 51949049921,
  51801254290, 51652864287, 51503878765, 51354296419, 51204115897, 51053335801, 50901954686, 50749971181, 50597383739, 50444190764,
  50290390605, 50135981559, 49980961998, 49825330103, 49669083997, 49512221742, 49354741539, 49196641428, 49037919076, 48878572402,
  48718599181, 48557996983, 48396763545, 48234896262, 48072392753, 47909250213, 47745465979, 47581037233, 47415961052, 47250234436,
  47083854259, 46916817264, 46749120101, 46580759302, 46411731274, 46242032305, 46071658515, 45900606022, 45728870642, 45556448028,
  45383333660, 45209522835, 45035010652, 44859792004, 44683861557, 44507213742, 44329842731, 44151742485, 43972906578, 43793328257,
  43613000414, 43431915548, 43250065727, 43067442543, 42884037057, 42699839758, 42514840419, 42329028038, 42142390721, 41954915522,
  41766588255, 41577393206, 41387312780, 41196326972, 41004411706, 40812108639, 40619416031, 40426393721, 40233068955, 40039347312,
  39845226989, 39650701897, 39455774461, 39260442822, 39064705100, 38868559394, 38671999397, 38475027560, 38277641922, 38079840502,
  37881621298, 37682977764, 37483903271, 37284404861, 37084489661, 36884137060, 36683340199, 36482115626, 36280456448, 36078365205,
  35875863587, 35672915818, 35469514753, 35265662885, 35061367641, 34856616817, 34651407982, 34445738667, 34239606395, 34033008646,
  33825947975, 33618421833, 33410422466, 33201947218, 32992998677, 32783574154, 32573681569, 32363307541, 32152433082, 31941066132,
  31729203806, 31516936798, 31304090804, 31090746107, 30876899693, 30662548505, 30447689446, 30232319374, 30016435104, 29800033406,
  29583105103, 29365652778, 29147673060, 28929162528, 28710117712, 28490535088, 28270404891, 28049729689, 27828505797, 27606729486,
  27384396944, 27161497844, 26938034742, 26714003669, 26489400566, 26264221320, 26038461751, 25812117611, 25585184580, 25357651339,
  25129520356, 24900787088, 24671446911, 24441495120, 24210926928, 23979825237, 23748258418, 23516045128, 23283194973, 23049687669,
  22815517709, 22580694874, 22345198070, 22109021497, 21872254265, 21634795174, 21396638038, 21157776572, 20918204332, 20677914755,
  20436901156, 20195173824, 19952708589, 19709498321, 19465535695, 19220831257, 18975359317, 18729112076, 18482100233, 18234296840,
  17985751079, 17736416081, 17486263579, 17235284557, 16983469725, 16730809574, 16477315202, 16222955685, 15967720728, 15711599776,
  15454581935, 15196678501, 14937855444, 14678100892, 14417402640, 14155782412, 13893211039, 13629623120, 13365059183, 13099492734,
  12832886638, 12565266730, 12296572827, 12026840328, 11755994811, 11484057450, 11210999424, 10936799880, 10661442876, 10384904104,
  10107158050, 9828185780, 9547963618, 9266467021, 8983672218, 8699546850, 8414086827, 8127236761, 7838964762, 7549237206,
  7258018287, 6965269733, 6670951679, 6375020477, 6077430599, 5778132593, 5477084887, 5174215478, 4869462408, 4562758470,
  4254029938, 3943195886, 3630167613, 3314846233, 2997125794, 2676874724, 2353951462, 2028193137, 1699409141, 1367375520,
  1031818465, 692402617, 348700347, 0]

private def c171_out : List Nat :=
[0, 288108709, 575621525, 862538434, 1148859422, 1434584476, 1719713583, 2004246729, 2288183900, 2571525084,
  2854270267, 3136419435, 3417972576, 3698929676, 3979290722, 4259055700, 4538224598, 4816797402, 5094774099, 5372154677,
  5648939122, 5925127421, 6200719561, 6475715529, 6750115313, 7023918899, 7297126275, 7569737428, 7841752345, 8113171013,
  8383993420, 8654219553, 8923849399, 9192882946, 9461320182, 9729161094, 9996405669, 10263053896, 10529105762, 10794561254,
  11059420361, 11323683070, 11587349369, 11850419246, 12112892690, 12374769688, 12636050228, 12896734298, 13156821887, 13416312983,
  13675207574, 13933505649, 14191207196, 14448312203, 14704820659, 14960732553, 15216047873, 15470766609, 15724888749, 15978414281,
  16231343195, 16483675480, 16735411125, 16986550119, 17237092451, 17487038110, 17736387086, 17985139368, 18233294945, 18480853807,
  18727815944, 18974181345, 19219950000, 19465121899, 19709697031, 19953675387, 20197056956, 20439841729, 20682029696, 20923620846,
  21164615170, 21405012659, 21644813303, 21884017092, 22122624017, 22360634068, 22598047236, 22834863511, 23071082885, 23306705348,
  23541730891, 23776159505, 24009991181, 24243225909, 24475863681, 24707904488, 24939348322, 25170195173, 25400445033, 25630097893,
  25859153744, 26087612578, 26315474386, 26542739160, 26769406891, 26995477570, 27220951189, 27445827740, 27670107214, 27893789602,
  28116874897, 28339363089, 28561254171, 28782548134, 29003244969, 29223344668, 29442847223, 29661752625, 29880060865, 30097771935,
  30314885826, 30531402530, 30747322038, 30962644341, 31177369430, 31391497297, 31605027933, 31817961329, 32030297476, 32242036366,
  32453177989, 32663722336, 32873669398, 33083019166, 33291771631, 33499926784, 33707484616, 33914445117, 34120808278, 34326574090,
  34531742544, 34736313630, 34940287339, 35143663661, 35346442587, 35548624108, 35750208214, 35951194896, 36151584145, 36351375951,
  36550570304, 36749167196, 36947166616, 37144568556, 37341373006, 37537579956, 37733189398, 37928201322, 38122615719, 38316432579,
  38509651894, 38702273654, 38894297850, 39085724473, 39276553514, 39466784964, 39656418814, 39845455055, 40033893679, 40221734677,
  40408978040, 40595623760, 40781671829, 40967122238, 41151974978, 41336230042, 41519887422, 41702947109, 41885409096, 42067273376,
  42248539940, 42429208781, 42609279892, 42788753265, 42967628894, 43145906771, 43323586890, 43500669244, 43677153826, 43853040630,
  44028329649, 44203020878, 44377114311, 44550609941, 44723507764, 44895807773, 45067509964, 45238614331, 45409120869, 45579029574,
  45748340441, 45917053465, 46085168642, 46252685968, 46419605439, 46585927051, 46751650801, 46916776686, 47081304702, 47245234846,
  47408567115, 47571301507, 47733438019, 47894976649, 48055917395, 48216260254, 48376005225, 48535152307, 48693701498, 48851652797,
  49009006203, 49165761715, 49321919332, 49477479054, 49632440880, 49786804811, 49940570846, 50093738985, 50246309229, 50398281578,
  50549656032, 50700432592, 50850611259, 51000192034, 51149174919, 51297559914, 51445347020, 51592536240, 51739127574, 51885121024,
  52030516592, 52175314280, 52319514089, 52463116022, 52606120080, 52748526265, 52890334579, 53031545025, 53172157604, 53312172318,
  53451589170, 53590408161, 53728629294, 53866252570, 54003277991, 54139705559, 54275535276, 54410767143, 54545401162, 54679437334,
  54812875660, 54945716142, 55077958780, 55209603574, 55340650525, 55471099633, 55600950898, 55730204320, 55858859897, 55986917629,
  56114377514, 56241239550, 56367503735, 56493170066, 56618238540, 56742709154, 56866581902, 56989856781, 57112533784, 57234612906,
  57356094139, 57476977476, 57597262909, 57716950429, 57836040025, 57954531687, 58072425404, 58189721163, 58306418952, 58422518758,
  58538020568, 58652924368, 58767230144, 58880937881, 58994047565, 59106559180, 59218472712, 59329788146, 59440505466, 59550624657,
  59660145704, 59769068592, 59877393305, 59985119829, 60092248148, 60198778248, 60304710115, 60410043734, 60514779091, 60618916172,
  60722454964, 60825395454, 60927737629, 61029481477, 61130626986, 61231174145, 61331122942, 61430473368, 61529225412, 61627379065,
  61724934318, 61821891163, 61918249593, 62014009600, 62109171177, 62203734319, 62297699021, 62391065278, 62483833086, 62576002442,
  62667573344, 62758545790, 62848919778, 62938695309, 63027872382, 63116450999, 63204431161, 63291812871, 63378596132, 63464780948,
  63550367324, 63635355266, 63719744779, 63803535871, 63886728549, 63969322822, 64051318699, 64132716190, 64213515305, 64293716056,
  64373318455, 64452322515, 64530728249, 64608535672, 64685744798, 64762355643, 64838368223, 64913782556, 64988598658, 65062816548,
  65136436245, 65209457768, 65281881138, 65353706375, 65424933500, 65495562534, 65565593501, 65635026423, 65703861323, 65772098225,
  65839737154, 65906778135, 65973221193, 66039066354, 66104313644, 66168963089, 66233014716, 66296468553, 66359324627, 66421582966,
  66483243597, 66544306549, 66604771850, 66664639529, 66723909614, 66782582134, 66840657117, 66898134592, 66955014588, 67011297132,
  67066982254, 67122069981, 67176560341, 67230453362, 67283749071, 67336447495, 67388548661, 67440052595, 67490959323, 67541268869,
  67590981259, 67640096516, 67688614663, 67736535723, 67783859717, 67830586666, 67876716590, 67922249508, 67967185437, 68011524394,
  68055266395, 68098411453, 68140959582, 68182910792, 68224265094, 68265022496, 68305183005, 68344746626, 68383713362, 68422083215,
  68459856184, 68497032266, 68533611456, 68569593747, 68604979130, 68639767593, 68673959122, 68707553699, 68740551304, 68772951915,
  68804755505, 68835962046, 68866571505, 68896583847, 68925999032, 68954817016, 68983037753, 69010661192, 69037687277, 69064115948,
  69089947141, 69115180786, 69139816809, 69163855130, 69187295663, 69210138317, 69232382995, 69254029592, 69275077998, 69295528094,
  69315379755, 69334632846, 69353287225, 69371342739, 69388799244, 69405656607, 69421914701, 69437573411, 69452632634, 69467092274,
  69480952244, 69494212464, 69506872862, 69518933374, 69530393942, 69541254516, 69551515053, 69561175518, 69570235880, 69578696118,
  69586556215, 69593816161, 69600475952, 69606535590, 69611995084, 69616854447, 69621113698, 69624772862, 69627831969, 69630291054,
  69632150158, 69633409328, 69634068614, 69634128072, 69633587761, 69632447746, 69630708095, 69628368880, 69625430177, 69621892066,
  69617754630, 69613017957, 69607682136, 69601747262, 69595213430, 69588080741, 69580349298, 69572019207, 69563090576, 69553563515,
  69543438137, 69532714560, 69521392901, 69509473280, 69496955817, 69483840636, 69470127861, 69455817618, 69440910035, 69425405241,
  69409303365, 69392604537, 69375308890, 69357416555, 69338927665, 69319842353, 69300160753, 69279882999, 69259009224, 69237539561,
  69215474144, 69192813106, 69169556579, 69145704694, 69121257583, 69096215376, 69070578202, 69044346189, 69017519464, 68990098151,
  68962082374, 68933472255, 68904267914, 68874469469, 68844077035, 68813090729, 68781510670, 68749336975, 68716569757, 68683209126,
  68649255189, 68614708048, 68579567803, 68543834548, 68507508378, 68470589382, 68433077645, 68394973247, 68356276262, 68316986761,
  68277104809, 68236630465, 68195563783, 68153904811, 68111653592, 68068810162, 68025374551, 67981346782, 67936726873, 67891514834,
  67845710671, 67799314381, 67752325955, 67704745376, 67656572618, 67607807647, 67558450422, 67508500892, 67457958997, 67406824669,
  67355097829, 67302778389, 67249866251, 67196361307, 67142263437, 67087572513, 67032288396, 66976410932, 66919939958, 66862875298,
  66805216763, 66746964151, 66688117248, 66628675825, 66568639639, 66508008433, 66446781935, 66384959857, 66322541895, 66259527729,
  66195917022, 66131709420, 66066904549, 66001502017, 65935501413, 65868902306, 65801704244, 65733906753, 65665509338, 65596511479,
  65526912632, 65456712227, 65385909669, 65314504335, 65242495572, 65169882698, 65096664999, 65022841728, 64948412103, 64873375306,
  64797730479, 64721476722, 64644613093, 64567138603, 64489052213, 64410352831, 64331039306, 64251110426, 64170564910, 64089401403,
  64007618464, 63925214560, 63842188050, 63758537163, 63674263292, 63589367812, 63503852081, 63417717798, 63330966811, 63243600406,
  63155619850, 63067026368, 62977821191, 62888005533, 62797580589, 62706547536, 62614907507, 62522661644, 62429811070, 62336356889,
  62242300188, 62147642010, 62052383351, 61956525244, 61860068757, 61763014832, 61665364364, 61567118341, 61468277704, 61368843403,
  61268816511, 61168197883, 61066988330, 60965188670, 60862799762, 60759822388, 60656257310, 60552105272, 60447367000, 60342043200,
  60236134588, 60129641863, 60022565673, 59914906647, 59806665426, 59697842631, 59588438926, 59478454892, 59367890997, 59256747752,
  59145025647, 59032725702, 58919847909, 58806392732, 58692360613, 58577751974, 58462567216, 58346806720, 58230470846, 58113559933,
  57996074264, 57878014136, 57759379824, 57640171582, 57520389642, 57400034213, 57279105447, 57157603510, 57035528545, 56912880672,
  56789659989, 56665866532, 56541500353, 56416561480, 56291049916, 56164965641, 56038308611, 55911078757, 55783275984, 55654900133,
  55525951060, 55396428595, 55266332542, 55135662679, 55004418756, 54872601011, 54740210079, 54607245532, 54473706999, 54339593995,
  54204906004, 54069642570, 53933803117, 53797387039, 53660394253, 53522824086, 53384675832, 53245948753, 53106642078, 52966755000,
  52826286680, 52685236344, 52543603079, 52401385938, 52258583935, 52115196153, 51971221529, 51826658960, 51681507414, 51535765706,
  51389432946, 51242507975, 51094989475, 50946876084, 50798166393, 50648858946, 50498952360, 50348445079, 50197335497, 50045621954,
  49893302738, 49740376212, 49586840549, 49432693864, 49277934211, 49122559784, 48966568615, 48809958367, 48652726952, 48494872140,
  48336391497, 48177282754, 48017543303, 47857170759, 47696162315, 47534515305, 47372226910, 47209294205, 47045714189, 46881483737,
  46716599592, 46551058406, 46384856713, 46217990922, 46050457324, 45882252044, 45713371205, 45543810629, 45373565975, 45202632732,
  45031006205, 44858681503, 44685653531, 44511916968, 44337466258, 44162295588, 43986398936, 43809769894, 43632401730, 43454287358,
  43275419302, 43095789656, 42915390042, 42734211553, 42552244714, 42369479337, 42185904464, 42001508250, 41816277804, 41630199002,
  41443256199, 41255431882, 41066706139, 40877055013, 40687017818, 40496592822, 40305778285, 40114634046, 39923187351, 39731343778,
  39539101525, 39346454503, 39153405138, 38959951570, 38766091918, 38571824283, 38377142356, 38182048589, 37986541022, 37790617672,
  37594276538, 37397511075, 37200314652, 37002694313, 36804657184, 36606182653, 36407263863, 36207917360, 36008136253, 35807923080,
  35607299532, 35406229833, 35204706839, 35002733042, 34800315869, 34597443115, 34394112350, 34190321106, 33986066905, 33781347227,
  33576164626, 33370516554, 33164395257, 32957798079, 32750727608, 32543181155, 32335166641, 32126670683, 31917674295, 31708185415,
  31498201160, 31287812222, 31076844298, 30865377672, 30653409328, 30440936210, 30227955221, 30014463219, 29800457019, 29585933392,
  29370883159, 29155308905, 28939207257, 28722574796, 28505408050, 28287703496, 28069451369, 27850654237, 27631308415, 27411410174,
  27190955702, 26969934672, 26748349640, 26526196638, 26303471605, 26080170429, 25856288930, 25631822861, 25406767901, 25181112730,
  24954859818, 24728004620, 24500542514, 24272468794, 24043778673, 23814555052, 23584866304, 23354531084, 23123559000, 22891929766,
  22659637876, 22426693111, 22193074377, 21958775874, 21723886712, 21488305692, 21252026626, 21015043231, 20777349062, 20538937556,
  20299802027, 20059952766, 19819365601, 19578033403, 19335948847, 19093122479, 18849528610, 18605159440, 18360025667, 18114100344,
  17867432654, 17619975726, 17371701295, 17122600343, 16872663581, 16621881501, 16370265200, 16117783753, 15864426866, 15610183985,
  15355044214, 15099018850, 14842073863, 14584197381, 14325377199, 14065635041, 13804941738, 13543231889, 13280546022, 13016857644,
  12752129618, 12486387781, 12219571948, 11951717519, 11682750073, 11412690782, 11141510827, 10869189353, 10595710419, 10321049717,
  10045181734, 9768087534, 9489743442, 9210124915, 8929208183, 8646960885, 8363378932, 8078406936, 7792013007, 7504163521,
  7214822672, 6923952188, 6631512204, 6337459072, 6041747264, 5744327328, 5445157692, 5144166353, 4841291353, 4536465486,
  4229615024, 3920659043, 3609508841, 3296065531, 2980223162, 2661850163, 2340804971, 2016924716, 1690018790, 1359863239,
  1026184255, 688646477, 346822277, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 963 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 833 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117899550 118813500 1000000 tailC_130_1024 833 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 760811424726 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    760811424726 * 913950 ^ 300 ≤ 2 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 963, (runPrimalTours 963 130 1024 300 (gsInitList180 963)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 963) (b := 130) (epsP := 1024) (s_sub_b := 833) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117899550) (bp := 118813500) (p := 913950) (q := 1000000)
    (D := 1000000000) (A := 760811424726) (B := 2) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 963 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 793) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 963 170 44000 6 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 793) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 963 170 44000 20 u130 = c170_out := by
  have ha0 : runPrimalTours 963 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 963 170 44000 20 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 963 170 44000 t u130) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 963 170 44000 14 6 u130).trans
        ((congrArg (runPrimalTours 963 170 44000 6) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 963 171 44000 7 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 792) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 963 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 963 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 286726085 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 963 W14_D_FIN W14_EPS_172 (runCone 963 w14OuterCone c171_out) = 286726085 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 286726085 D24 (51415159 * 51415159) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 963 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 963 963 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 963 963 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 963, (gsSchedUQ24_180 963 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 963 w14OuterStages = (runPrimalTours 963 171 W14_EPS_172 7 (runPrimalTours 963 170 W14_EPS_172 20 (runPrimalTours 963 130 W14_EPS_PRE 300 (gsInitList180 963)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 963 w14OuterStages = (runPrimalTours 963 171 44000 7 (runPrimalTours 963 170 44000 20 (runPrimalTours 963 130 1024 300 (gsInitList180 963)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 963, (runPrimalTours 963 170 44000 20 (runPrimalTours 963 130 1024 300 (gsInitList180 963))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 963 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 963) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 963) (le_refl 963)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 963) (le_refl 963)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 286726085 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 963 W14_D_FIN W14_EPS_172
            (runCone 963 w14OuterCone (gsSchedUQ24_180 963 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 963 W14_D_FIN W14_EPS_172 (runCone 963 w14OuterCone c171_out) := hmono_n
      _ = 286726085 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((286726085 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((51415159 * 51415159 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
