import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 976` Hermite Multiplier (`gamma = 57866761 / 10000 = 5786.676100`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x21 -> 171x6` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `290692557` (`gamma_exact = 5786.675925 <= 5786.676100`).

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
def W14_GAMMA_NUM : Nat := 57866761
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 21 W14_EPS_172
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
[0, 2462740800, 4920429824, 7373067072, 9820652544, 12263186240, 14700668160, 17133098304, 19560476672, 21982803264,
  24400078080, 26812301120, 29219472384, 31621591872, 34018659584, 36410675520, 38797639680, 41179552064, 43556412672, 45928221504,
  48294978560, 50656683840, 53013337344, 55364939072, 57711489024, 60052987200, 62389433600, 64720828224, 67047171072, 69368462144,
  71684701440, 73995888960, 76302024704, 78603108672, 80899140864, 83190121280, 85476049920, 87756926784, 90032751872, 92303525184,
  94569246720, 96829916480, 99085534464, 101336100672, 103581615104, 105822077760, 108057488640, 110287847744, 112513155072, 114733410624,
  116948614400, 119158766400, 121363866624, 123563915072, 125758911744, 127948856640, 130133749760, 132313591104, 134488380672, 136658118464,
  138822804480, 140982438720, 143137021184, 145286551872, 147431030784, 149570457920, 151704833280, 153834156864, 155958428672, 158077648704,
  160191816960, 162300933440, 164404998144, 166504011072, 168597972224, 170686881600, 172770739200, 174849545024, 176923299072, 178992001344,
  181055651840, 183114250560, 185167797504, 187216292672, 189259736064, 191298127680, 193331467520, 195359755584, 197382991872, 199401176384,
  201414309120, 203422390080, 205425419264, 207423396672, 209416322304, 211404196160, 213387018240, 215364788544, 217337507072, 219305173824,
  221267788800, 223225352000, 225177863424, 227125323072, 229067730944, 231005087040, 232937391360, 234864643904, 236786844672, 238703993664,
  240616090880, 242523136320, 244425129984, 246322071872, 248213961984, 250100800320, 251982586880, 253859321664, 255731004672, 257597635904,
  259459215360, 261315743040, 263167218944, 265013643072, 266855015424, 268691336000, 270522604800, 272348821824, 274169987072, 275986100544,
  277797162240, 279603172160, 281404130304, 283200036672, 284990891264, 286776694080, 288557445120, 290333144384, 292103791872, 293869387584,
  295629931520, 297385423680, 299135864064, 300881252672, 302621589504, 304356874560, 306087107840, 307812289344, 309532419072, 311247497024,
  312957523200, 314662497600, 316362420224, 318057291072, 319747110144, 321431877440, 323111592960, 324786256704, 326455868672, 328120428864,
  329779937280, 331434393920, 333083798784, 334728151872, 336367453184, 338001702720, 339630900480, 341255046464, 342874140672, 344488183104,
  346097173760, 347701112640, 349299999744, 350893835072, 352482618624, 354066350400, 355645030400, 357218658624, 358787235072, 360350759744,
  361909232640, 363462653760, 365011023104, 366554340672, 368092606464, 369625820480, 371153982720, 372677093184, 374195151872, 375708158784,
  377216113920, 378719017280, 380216868864, 381709668672, 383197416704, 384680112960, 386157757440, 387630350144, 389097891072, 390560380224,
  392017817600, 393470203200, 394917537024, 396359819072, 397797049344, 399229227840, 400656354560, 402078429504, 403495452672, 404907424064,
  406314343680, 407716211520, 409113027584, 410504791872, 411891504384, 413273165120, 414649774080, 416021331264, 417387836672, 418749290304,
  420105692160, 421457042240, 422803340544, 424144587072, 425480781824, 426811924800, 428138016000, 429459055424, 430775043072, 432085978944,
  433391863040, 434692695360, 435988475904, 437279204672, 438564881664, 439845506880, 441121080320, 442391601984, 443657071872, 444917489984,
  446172856320, 447423170880, 448668433664, 449908644672, 451143803904, 452373911360, 453598967040, 454818970944, 456033923072, 457243823424,
  458448672000, 459648468800, 460843213824, 462032907072, 463217548544, 464397138240, 465571676160, 466741162304, 467905596672, 469064979264,
  470219310080, 471368589120, 472512816384, 473651991872, 474786115584, 475915187520, 477039207680, 478158176064, 479272092672, 480380957504,
  481484770560, 482583531840, 483677241344, 484765899072, 485849505024, 486928059200, 488001561600, 489070012224, 490133411072, 491191758144,
  492245053440, 493293296960, 494336488704, 495374628672, 496407716864, 497435753280, 498458737920, 499476670784, 500489551872, 501497381184,
  502500158720, 503497884480, 504490558464, 505478180672, 506460751104, 507438269760, 508410736640, 509378151744, 510340515072, 511297826624,
  512250086400, 513197294400, 514139450624, 515076555072, 516008607744, 516935608640, 517857557760, 518774455104, 519686300672, 520593094464,
  521494836480, 522391526720, 523283165184, 524169751872, 525051286784, 525927769920, 526799201280, 527665580864, 528526908672, 529383184704,
  530234408960, 531080581440, 531921702144, 532757771072, 533588788224, 534414753600, 535235667200, 536051529024, 536862339072, 537668097344,
  538468803840, 539264458560, 540055061504, 540840612672, 541621112064, 542396559680, 543166955520, 543932299584, 544692591872, 545447832384,
  546198021120, 546943158080, 547683243264, 548418276672, 549148258304, 549873188160, 550593066240, 551307892544, 552017667072, 552722389824,
  553422060800, 554116680000, 554806247424, 555490763072, 556170226944, 556844639040, 557513999360, 558178307904, 558837564672, 559491769664,
  560140922880, 560785024320, 561424073984, 562058071872, 562687017984, 563310912320, 563929754880, 564543545664, 565152284672, 565755971904,
  566354607360, 566948191040, 567536722944, 568120203072, 568698631424, 569272008000, 569840332800, 570403605824, 570961827072, 571514996544,
  572063114240, 572606180160, 573144194304, 573677156672, 574205067264, 574727926080, 575245733120, 575758488384, 576266191872, 576768843584,
  577266443520, 577758991680, 578246488064, 578728932672, 579206325504, 579678666560, 580145955840, 580608193344, 581065379072, 581517513024,
  581964595200, 582406625600, 582843604224, 583275531072, 583702406144, 584124229440, 584541000960, 584952720704, 585359388672, 585761004864,
  586157569280, 586549081920, 586935542784, 587316951872, 587693309184, 588064614720, 588430868480, 588792070464, 589148220672, 589499319104,
  589845365760, 590186360640, 590522303744, 590853195072, 591179034624, 591499822400, 591815558400, 592126242624, 592431875072, 592732455744,
  593027984640, 593318461760, 593603887104, 593884260672, 594159582464, 594429852480, 594695070720, 594955237184, 595210351872, 595460414784,
  595705425920, 595945385280, 596180292864, 596410148672, 596634952704, 596854704960, 597069405440, 597279054144, 597483651072, 597683196224,
  597877689600, 598067131200, 598251521024, 598430859072, 598605145344, 598774379840, 598938562560, 599097693504, 599251772672, 599400800064,
  599544775680, 599683699520, 599817571584, 599946391872, 600070160384, 600188877120, 600302542080, 600411155264, 600514716672, 600613226304,
  600706684160, 600795090240, 600878444544, 600956747072, 601029997824, 601098196800, 601161344000, 601219439424, 601272483072, 601320474944,
  601363415040, 601401303360, 601434139904, 601461924672, 601484657664, 601502338880, 601514968320, 601522545984, 601525071872, 601522545984,
  601514968320, 601502338880, 601484657664, 601461924672, 601434139904, 601401303360, 601363415040, 601320474944, 601272483072, 601219439424,
  601161344000, 601098196800, 601029997824, 600956747072, 600878444544, 600795090240, 600706684160, 600613226304, 600514716672, 600411155264,
  600302542080, 600188877120, 600070160384, 599946391872, 599817571584, 599683699520, 599544775680, 599400800064, 599251772672, 599097693504,
  598938562560, 598774379840, 598605145344, 598430859072, 598251521024, 598067131200, 597877689600, 597683196224, 597483651072, 597279054144,
  597069405440, 596854704960, 596634952704, 596410148672, 596180292864, 595945385280, 595705425920, 595460414784, 595210351872, 594955237184,
  594695070720, 594429852480, 594159582464, 593884260672, 593603887104, 593318461760, 593027984640, 592732455744, 592431875072, 592126242624,
  591815558400, 591499822400, 591179034624, 590853195072, 590522303744, 590186360640, 589845365760, 589499319104, 589148220672, 588792070464,
  588430868480, 588064614720, 587693309184, 587316951872, 586935542784, 586549081920, 586157569280, 585761004864, 585359388672, 584952720704,
  584541000960, 584124229440, 583702406144, 583275531072, 582843604224, 582406625600, 581964595200, 581517513024, 581065379072, 580608193344,
  580145955840, 579678666560, 579206325504, 578728932672, 578246488064, 577758991680, 577266443520, 576768843584, 576266191872, 575758488384,
  575245733120, 574727926080, 574205067264, 573677156672, 573144194304, 572606180160, 572063114240, 571514996544, 570961827072, 570403605824,
  569840332800, 569272008000, 568698631424, 568120203072, 567536722944, 566948191040, 566354607360, 565755971904, 565152284672, 564543545664,
  563929754880, 563310912320, 562687017984, 562058071872, 561424073984, 560785024320, 560140922880, 559491769664, 558837564672, 558178307904,
  557513999360, 556844639040, 556170226944, 555490763072, 554806247424, 554116680000, 553422060800, 552722389824, 552017667072, 551307892544,
  550593066240, 549873188160, 549148258304, 548418276672, 547683243264, 546943158080, 546198021120, 545447832384, 544692591872, 543932299584,
  543166955520, 542396559680, 541621112064, 540840612672, 540055061504, 539264458560, 538468803840, 537668097344, 536862339072, 536051529024,
  535235667200, 534414753600, 533588788224, 532757771072, 531921702144, 531080581440, 530234408960, 529383184704, 528526908672, 527665580864,
  526799201280, 525927769920, 525051286784, 524169751872, 523283165184, 522391526720, 521494836480, 520593094464, 519686300672, 518774455104,
  517857557760, 516935608640, 516008607744, 515076555072, 514139450624, 513197294400, 512250086400, 511297826624, 510340515072, 509378151744,
  508410736640, 507438269760, 506460751104, 505478180672, 504490558464, 503497884480, 502500158720, 501497381184, 500489551872, 499476670784,
  498458737920, 497435753280, 496407716864, 495374628672, 494336488704, 493293296960, 492245053440, 491191758144, 490133411072, 489070012224,
  488001561600, 486928059200, 485849505024, 484765899072, 483677241344, 482583531840, 481484770560, 480380957504, 479272092672, 478158176064,
  477039207680, 475915187520, 474786115584, 473651991872, 472512816384, 471368589120, 470219310080, 469064979264, 467905596672, 466741162304,
  465571676160, 464397138240, 463217548544, 462032907072, 460843213824, 459648468800, 458448672000, 457243823424, 456033923072, 454818970944,
  453598967040, 452373911360, 451143803904, 449908644672, 448668433664, 447423170880, 446172856320, 444917489984, 443657071872, 442391601984,
  441121080320, 439845506880, 438564881664, 437279204672, 435988475904, 434692695360, 433391863040, 432085978944, 430775043072, 429459055424,
  428138016000, 426811924800, 425480781824, 424144587072, 422803340544, 421457042240, 420105692160, 418749290304, 417387836672, 416021331264,
  414649774080, 413273165120, 411891504384, 410504791872, 409113027584, 407716211520, 406314343680, 404907424064, 403495452672, 402078429504,
  400656354560, 399229227840, 397797049344, 396359819072, 394917537024, 393470203200, 392017817600, 390560380224, 389097891072, 387630350144,
  386157757440, 384680112960, 383197416704, 381709668672, 380216868864, 378719017280, 377216113920, 375708158784, 374195151872, 372677093184,
  371153982720, 369625820480, 368092606464, 366554340672, 365011023104, 363462653760, 361909232640, 360350759744, 358787235072, 357218658624,
  355645030400, 354066350400, 352482618624, 350893835072, 349299999744, 347701112640, 346097173760, 344488183104, 342874140672, 341255046464,
  339630900480, 338001702720, 336367453184, 334728151872, 333083798784, 331434393920, 329779937280, 328120428864, 326455868672, 324786256704,
  323111592960, 321431877440, 319747110144, 318057291072, 316362420224, 314662497600, 312957523200, 311247497024, 309532419072, 307812289344,
  306087107840, 304356874560, 302621589504, 300881252672, 299135864064, 297385423680, 295629931520, 293869387584, 292103791872, 290333144384,
  288557445120, 286776694080, 284990891264, 283200036672, 281404130304, 279603172160, 277797162240, 275986100544, 274169987072, 272348821824,
  270522604800, 268691336000, 266855015424, 265013643072, 263167218944, 261315743040, 259459215360, 257597635904, 255731004672, 253859321664,
  251982586880, 250100800320, 248213961984, 246322071872, 244425129984, 242523136320, 240616090880, 238703993664, 236786844672, 234864643904,
  232937391360, 231005087040, 229067730944, 227125323072, 225177863424, 223225352000, 221267788800, 219305173824, 217337507072, 215364788544,
  213387018240, 211404196160, 209416322304, 207423396672, 205425419264, 203422390080, 201414309120, 199401176384, 197382991872, 195359755584,
  193331467520, 191298127680, 189259736064, 187216292672, 185167797504, 183114250560, 181055651840, 178992001344, 176923299072, 174849545024,
  172770739200, 170686881600, 168597972224, 166504011072, 164404998144, 162300933440, 160191816960, 158077648704, 155958428672, 153834156864,
  151704833280, 149570457920, 147431030784, 145286551872, 143137021184, 140982438720, 138822804480, 136658118464, 134488380672, 132313591104,
  130133749760, 127948856640, 125758911744, 123563915072, 121363866624, 119158766400, 116948614400, 114733410624, 112513155072, 110287847744,
  108057488640, 105822077760, 103581615104, 101336100672, 99085534464, 96829916480, 94569246720, 92303525184, 90032751872, 87756926784,
  85476049920, 83190121280, 80899140864, 78603108672, 76302024704, 73995888960, 71684701440, 69368462144, 67047171072, 64720828224,
  62389433600, 60052987200, 57711489024, 55364939072, 53013337344, 50656683840, 48294978560, 45928221504, 43556412672, 41179552064,
  38797639680, 36410675520, 34018659584, 31621591872, 29219472384, 26812301120, 24400078080, 21982803264, 19560476672, 17133098304,
  14700668160, 12263186240, 9820652544, 7373067072, 4920429824, 2462740800, 0]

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
[0, 351343316, 701967127, 1051871433, 1401056234, 1749521530, 2097267321, 2444293607, 2790600389, 3136187666,
  3481055438, 3825203705, 4168632467, 4511341724, 4853331476, 5194601723, 5535152465, 5874983702, 6214095434, 6552487662,
  6890160385, 7227113603, 7563347316, 7898861524, 8233656227, 8567731425, 8901087118, 9233723306, 9565639989, 9896837167,
  10227314840, 10557073008, 10886111671, 11214430829, 11542030482, 11868910629, 12195071271, 12520512408, 12845234040, 13169236167,
  13492518789, 13815081906, 14136925517, 14458049623, 14778454224, 15098139320, 15417104910, 15735350995, 16052877575, 16369684649,
  16685772218, 17001140282, 17315788840, 17629717893, 17942927440, 18255417482, 18567188019, 18878239050, 19188570576, 19498182596,
  19807075111, 20115248120, 20422701624, 20729435622, 21035450115, 21340745102, 21645320584, 21949176560, 22252313031, 22554729996,
  22856427456, 23157405410, 23457663859, 23757202802, 24056022240, 24354122172, 24651502599, 24948163521, 25244104937, 25539326848,
  25833829253, 26127612153, 26420675548, 26713019438, 27004643822, 27295548701, 27585734075, 27875199944, 28163946308, 28451973167,
  28739280521, 29025868370, 29311736714, 29596885553, 29881314887, 30165024716, 30448015041, 30730285861, 31011837176, 31292668987,
  31572781293, 31852174095, 32130847392, 32408801185, 32686035473, 32962550257, 33238345537, 33513421312, 33787777583, 34061414350,
  34334331612, 34606529370, 34878007624, 35148766374, 35418805620, 35688125362, 35956725600, 36224606334, 36491767564, 36758209289,
  37023931510, 37288934227, 37553217440, 37816781149, 38079625354, 38341750055, 38603155252, 38863840945, 39123807133, 39383053817,
  39641580997, 39899388673, 40156476844, 40412845511, 40668494673, 40923424331, 41177634484, 41431125133, 41683896277, 41935947916,
  42187280050, 42437892679, 42687785803, 42936959422, 43185413536, 43433148145, 43680163248, 43926458846, 44172034938, 44416891524,
  44661028605, 44904446180, 45147144249, 45389122812, 45630381869, 45870921419, 46110741463, 46349842001, 46588223032, 46825884556,
  47062826574, 47299049085, 47534552089, 47769335586, 48003399576, 48236744059, 48469369035, 48701274503, 48932460464, 49162926918,
  49392673864, 49621701303, 49850009234, 50077597658, 50304466574, 50530615983, 50756045884, 50980756278, 51204747164, 51428018543,
  51650570414, 51872402778, 52093515635, 52313908984, 52533582826, 52752537161, 52970771989, 53188287310, 53405083124, 53621159432,
  53836516233, 54051153528, 54265071317, 54478269600, 54690748377, 54902507648, 55113547414, 55323867675, 55533468431, 55742349682,
  55950511428, 56157953670, 56364676408, 56570679642, 56775963373, 56980527601, 57184372326, 57387497548, 57589903267, 57791589484,
  57992556199, 58192803413, 58392331125, 58591139336, 58789228046, 58986597255, 59183246964, 59379177173, 59574387882, 59768879091,
  59962650800, 60155703009, 60348035719, 60539648930, 60730542641, 60920716853, 61110171566, 61298906780, 61486922495, 61674218711,
  61860795428, 62046652645, 62231790363, 62416208582, 62599907301, 62782886521, 62965146241, 63146686461, 63327507181, 63507608400,
  63686990119, 63865652337, 64043595053, 64220818268, 64397321981, 64573106191, 64748170898, 64922516102, 65096141803, 65269048000,
  65441234692, 65612701879, 65783449560, 65953477735, 66122786404, 66291375566, 66459245220, 66626395366, 66792826003, 66958537131,
  67123528749, 67287800857, 67451353454, 67614186539, 67776300112, 67937694173, 68098368721, 68258323755, 68417559275, 68576075280,
  68733871770, 68890948745, 69047306204, 69202944146, 69357862571, 69512061479, 69665540870, 69818300743, 69970341098, 70121661935,
  70272263253, 70422145053, 70571307334, 70719750096, 70867473339, 71014477064, 71160761270, 71306325957, 71451171126, 71595296776,
  71738702908, 71881389523, 72023356620, 72164604200, 72305132264, 72444940812, 72584029845, 72722399363, 72860049367, 72996979858,
  73133190836, 73268682303, 73403454259, 73537506706, 73670839644, 73803453074, 73935346998, 74066521417, 74196976332, 74326711744,
  74455727655, 74584024066, 74711600978, 74838458393, 74964596312, 75090014737, 75214713669, 75338693110, 75461953061, 75584493524,
  75706314500, 75827415991, 75947797999, 76067460525, 76186403571, 76304627137, 76422131226, 76538915839, 76654980977, 76770326641,
  76884952832, 76998859551, 77112046800, 77224514579, 77336262888, 77447291728, 77557601100, 77667191004, 77776061440, 77884212407,
  77991643906, 78098355936, 78204348496, 78309621586, 78414175204, 78518009350, 78621124022, 78723519219, 78825194939, 78926151181,
  79026387942, 79125905221, 79224703015, 79322781322, 79420140140, 79516779466, 79612699298, 79707899632, 79802380466, 79896141797,
  79989183622, 80081505938, 80173108742, 80263992030, 80354155799, 80443600046, 80532324768, 80620329961, 80707615622, 80794181748,
  80880028336, 80965155382, 81049562883, 81133250836, 81216219238, 81298468086, 81379997378, 81460807110, 81540897280, 81620267885,
  81698918922, 81776850390, 81854062286, 81930554608, 82006327355, 82081380525, 82155714117, 82229328129, 82302222560, 82374397410,
  82445852678, 82516588363, 82586604466, 82655900986, 82724477924, 82792335281, 82859473058, 82925891256, 82991589876, 83056568920,
  83120828390, 83184368288, 83247188617, 83309289379, 83370670578, 83431332217, 83491274300, 83550496831, 83608999813, 83666783252,
  83723847152, 83780191518, 83835816356, 83890721671, 83944907469, 83998373756, 84051120538, 84103147822, 84154455614, 84205043921,
  84254912751, 84304062111, 84352492008, 84400202449, 84447193443, 84493464997, 84539017119, 84583849817, 84627963100, 84671356975,
  84714031450, 84755986534, 84797222234, 84837738559, 84877535516, 84916613113, 84954971358, 84992610258, 85029529820, 85065730051,
  85101210958, 85135972546, 85170014822, 85203337791, 85235941458, 85267825827, 85298990903, 85329436688, 85359163184, 85388170394,
  85416458318, 85444026956, 85470876307, 85497006369, 85522417139, 85547108612, 85571080783, 85594333645, 85616867188, 85638681403,
  85659776278, 85680151798, 85699807949, 85718744715, 85736962077, 85754460018, 85771238517, 85787297555, 85802637111, 85817257163,
  85831157689, 85844338667, 85856800075, 85868541890, 85879564090, 85889866652, 85899449554, 85908312775, 85916456292, 85923880085,
  85930584133, 85936568416, 85941832915, 85946377611, 85950202486, 85953307524, 85955692708, 85957358024, 85958303457, 85958528994,
  85958034624, 85956820335, 85954886119, 85952231966, 85948857870, 85944763826, 85939949829, 85934415875, 85928161963, 85921188093,
  85913494266, 85905080484, 85895946752, 85886093075, 85875519460, 85864225916, 85852212453, 85839479083, 85826025819, 85811852675,
  85796959668, 85781346815, 85765014136, 85747961650, 85730189380, 85711697349, 85692485582, 85672554104, 85651902943, 85630532127,
  85608441685, 85585631648, 85562102047, 85537852915, 85512884286, 85487196194, 85460788674, 85433661762, 85405815496, 85377249912,
  85347965049, 85317960946, 85287237641, 85255795174, 85223633584, 85190752912, 85157153197, 85122834479, 85087796798, 85052040194,
  85015564705, 84978370371, 84940457231, 84901825322, 84862474681, 84822405344, 84781617347, 84740110723, 84697885506, 84654941727,
  84611279416, 84566898602, 84521799311, 84475981567, 84429445393, 84382190809, 84334217833, 84285526480, 84236116762, 84185988688,
  84135142264, 84083577493, 84031294374, 83978292902, 83924573067, 83870134857, 83814978254, 83759103235, 83702509772, 83645197833,
  83587167378, 83528418363, 83468950736, 83408764440, 83347859410, 83286235574, 83223892852, 83160831155, 83097050387, 83032550441,
  82967331202, 82901392543, 82834734326, 82767356403, 82699258613, 82630440781, 82560902718, 82490644220, 82419665067, 82347965021,
  82275543861, 82202401385, 82128537409, 82053951764, 81978644298, 81902614874, 81825863377, 81748389700, 81670193754, 81591275461,
  81511634760, 81431271602, 81350185953, 81268377789, 81185847101, 81102593891, 81018618173, 80933919971, 80848499322, 80762356272,
  80675490878, 80587903206, 80499593333, 80410561343, 80320807330, 80230331396, 80139133651, 80047214212, 79954573205, 79861210761,
  79767127018, 79672322121, 79576796220, 79480549472, 79383582037, 79285894081, 79187485774, 79088357290, 78988508807, 78887940507,
  78786652580, 78684645227, 78581918652, 78478473059, 78374308654, 78269425643, 78163824233, 78057504629, 77950467036, 77842711664,
  77734238721, 77625048413, 77515140943, 77404516513, 77293175320, 77181117558, 77068343419, 76954853090, 76840646755, 76725724591,
  76610086772, 76493733465, 76376664833, 76258881033, 76140382214, 76021168522, 75901240096, 75780597067, 75659239558, 75537167682,
  75414381544, 75290881238, 75166666850, 75041738454, 74916096112, 74789739876, 74662669787, 74534885872, 74406388145, 74277176607,
  74147251246, 74016612036, 73885258935, 73753191884, 73620410810, 73486915621, 73352706208, 73217782444, 73082144183, 72945791259,
  72808723487, 72670940659, 72532442546, 72393228896, 72253299434, 72112653860, 71971291848, 71829213046, 71686417075, 71542903526,
  71398671962, 71253721914, 71108052883, 70961664334, 70814555698, 70666726369, 70518175702, 70368903013, 70218907574, 70068188615,
  69916745318, 69764576818, 69611682199, 69458060489, 69303710659, 69148631621, 68992822221, 68836281236, 68679007370, 68520999249,
  68362255414, 68202774313, 68042554296, 67881593601, 67719890346, 67557442515, 67394247939, 67230304273, 67065608962, 66900164129,
  66733971942, 66567034450, 66399353538, 66230931139, 66061769149, 65891870147, 65721235352, 65549866589, 65377765649, 65204934283,
  65031374206, 64857087095, 64682074590, 64506338294, 64329879727, 64152700417, 63974801853, 63796185489, 63616852739, 63436804980,
  63256043503, 63074569608, 62892384558, 62709489578, 62525885853, 62341574480, 62156556567, 61970833183, 61784405358, 61597274082,
  61409440306, 61220904941, 61031668856, 60841732829, 60651097649, 60459764064, 60267732783, 60075004470, 59881579750, 59687459880,
  59492646633, 59297140373, 59100941537, 58904050400, 58706467195, 58508192227, 58309225637, 58109567520, 57909218656, 57708179041,
  57506448623, 57304027302, 57100914930, 56897111309, 56692616191, 56487429410, 56281550615, 56074979403, 55867715317, 55659757985,
  55451106841, 55241761264, 55031720718, 54820984466, 54609552154, 54397423070, 54184596291, 53971070832, 53756845643, 53541919610,
  53326291712, 53109960700, 52892925253, 52675183981, 52456735421, 52237578207, 52017710723, 51797131273, 51575838081, 51353829553,
  51131103881, 50907658770, 50683492252, 50458602173, 50232986109, 50006641854, 49779566755, 49551758453, 49323214035, 49093930773,
  48863905738, 48633135864, 48401617987, 48169348779, 47936324743, 47702542263, 47467997569, 47232686731, 46996605667, 46759750079,
  46522115669, 46283697749, 46044491420, 45804491563, 45563692824, 45322089596, 45079676010, 44836445906, 44592392822, 44347509967,
  44101790283, 43855226214, 43607809785, 43359532569, 43110385637, 42860359508, 42609444094, 42357628627, 42104901609, 41851250622,
  41596662259, 41341121971, 41084613860, 40827120440, 40568622270, 40309097506, 40048521237, 39786863767, 39524730648, 39262129803,
  38999047853, 38735465814, 38471391627, 38206822411, 37941848862, 37676296679, 37410246149, 37143694259, 36876637957, 36609074147,
  36340999692, 36072411409, 35803306073, 35533674508, 35263519302, 34992837087, 34721624445, 34449877909, 34177593960, 33904762835,
  33631387107, 33357463095, 33082987073, 32807955233, 32532357252, 32256195691, 31979466584, 31702165877, 31424289461, 31145833161,
  30866792733, 30587163862, 30306935233, 30026109319, 29744681582, 29462647403, 29180002082, 28896740838, 28612946577, 28328687677,
  28043782800, 27758241558, 27472043672, 27185183642, 26897671254, 26609485421, 26320620350, 26031165157, 25741018650, 25450174648,
  25158626875, 24866368893, 24573394147, 24279695960, 23985284629, 23690135991, 23394242925, 23097598115, 22800212116, 22502059247,
  22203131719, 21903440240, 21602957872, 21301733808, 20999721189, 20696891759, 20393236513, 20088746173, 19783411243, 19477242833,
  19170210032, 18862302558, 18553509871, 18243821090, 17933247527, 17621755168, 17309332156, 16995966303, 16681679351, 16366442150,
  16050189317, 15732961400, 15414731927, 15095463783, 14775182827, 14453828899, 14131437423, 13807934004, 13483339843, 13157626148,
  12830772096, 12502761777, 12173570918, 11843174042, 11511552252, 11178681913, 10844538525, 10509098364, 10172329119, 9834226754,
  9494735938, 9153824842, 8811459908, 8467605402, 8122223129, 7775273309, 7426712387, 7076494938, 6724571623, 6370900996,
  6015411193, 5658040416, 5298721636, 4937381332, 4573938813, 4208305655, 3840383296, 3470066176, 3097223200, 2721713403,
  2343374683, 1962017454, 1577419195, 1189308246, 797352829, 401132477, 0]

private def eVec130 : List Nat :=
[0, 3969811, 7935994, 11898510, 15857321, 19812389, 23763674, 27711140, 31654748, 35594459,
  39530236, 43462040, 47389834, 51313580, 55233241, 59148778, 63060154, 66967332, 70870273, 74768942,
  78663300, 82553311, 86438936, 90320141, 94196886, 98069136, 101936853, 105800002, 109658545, 113512446,
  117361668, 121206175, 125045931, 128880899, 132711044, 136536329, 140356719, 144172177, 147982668, 151788157,
  155588606, 159383982, 163174248, 166959369, 170739310, 174514036, 178283511, 182047701, 185806570, 189560085,
  193308209, 197050909, 200788150, 204519897, 208246116, 211966773, 215681833, 219391262, 223095027, 226793093,
  230485427, 234171994, 237852761, 241527695, 245196762, 248859928, 252517161, 256168427, 259813693, 263452926,
  267086093, 270713161, 274334097, 277948869, 281557445, 285159791, 288755876, 292345667, 295929131, 299506238,
  303076955, 306641250, 310199091, 313750446, 317295285, 320833575, 324365285, 327890383, 331408840, 334920623,
  338425701, 341924044, 345415620, 348900400, 352378352, 355849446, 359313651, 362770938, 366221275, 369664634,
  373100983, 376530293, 379952534, 383367677, 386775692, 390176549, 393570219, 396956672, 400335880, 403707813,
  407072443, 410429740, 413779676, 417122221, 420457348, 423785029, 427105233, 430417934, 433723104, 437020713,
  440310734, 443593140, 446867903, 450134994, 453394387, 456646054, 459889967, 463126100, 466354426, 469574916,
  472787546, 475992287, 479189113, 482377998, 485558914, 488731837, 491896738, 495053593, 498202376, 501343060,
  504475619, 507600028, 510716262, 513824294, 516924100, 520015654, 523098930, 526173905, 529240553, 532298850,
  535348769, 538390288, 541423381, 544448024, 547464193, 550471864, 553471012, 556461614, 559443646, 562417084,
  565381904, 568338083, 571285599, 574224426, 577154543, 580075926, 582988553, 585892400, 588787445, 591673665,
  594551038, 597419541, 600279153, 603129851, 605971612, 608804416, 611628241, 614443064, 617248864, 620045620,
  622833310, 625611913, 628381409, 631141776, 633892993, 636635039, 639367894, 642091538, 644805950, 647511109,
  650206996, 652893590, 655570872, 658238821, 660897419, 663546645, 666186479, 668816904, 671437898, 674049444,
  676651522, 679244114, 681827200, 684400761, 686964780, 689519239, 692064117, 694599398, 697125064, 699641096,
  702147477, 704644188, 707131213, 709608534, 712076133, 714533993, 716982097, 719420429, 721848970, 724267706,
  726676618, 729075690, 731464906, 733844249, 736213704, 738573255, 740922884, 743262577, 745592319, 747912092,
  750221882, 752521674, 754811452, 757091201, 759360906, 761620553, 763870126, 766109611, 768338994, 770558259,
  772767393, 774966382, 777155212, 779333868, 781502337, 783660606, 785808660, 787946486, 790074072, 792191403,
  794298466, 796395250, 798481740, 800557925, 802623791, 804679326, 806724518, 808759355, 810783824, 812797914,
  814801612, 816794907, 818777787, 820750241, 822712258, 824663825, 826604933, 828535569, 830455723, 832365385,
  834264543, 836153187, 838031307, 839898892, 841755932, 843602417, 845438337, 847263683, 849078444, 850882611,
  852676175, 854459126, 856231455, 857993153, 859744211, 861484620, 863214372, 864933457, 866641868, 868339595,
  870026631, 871702968, 873368597, 875023510, 876667701, 878301160, 879923882, 881535857, 883137080, 884727542,
  886307238, 887876159, 889434299, 890981651, 892518209, 894043967, 895558917, 897063055, 898556373, 900038865,
  901510527, 902971352, 904421334, 905860468, 907288749, 908706172, 910112731, 911508421, 912893237, 914267175,
  915630230, 916982398, 918323673, 919654053, 920973531, 922282105, 923579771, 924866525, 926142362, 927407280,
  928661274, 929904342, 931136481, 932357687, 933567957, 934767288, 935955677, 937133123, 938299622, 939455172,
  940599770, 941733415, 942856104, 943967836, 945068608, 946158420, 947237268, 948305152, 949362071, 950408022,
  951443006, 952467021, 953480066, 954482140, 955473242, 956453373, 957422532, 958380717, 959327930, 960264170,
  961189437, 962103731, 963007052, 963899401, 964780779, 965651185, 966510621, 967359088, 968196585, 969023115,
  969838679, 970643278, 971436913, 972219586, 972991298, 973752052, 974501848, 975240690, 975968579, 976685517,
  977391507, 978086552, 978770653, 979443813, 980106035, 980757323, 981397679, 982027105, 982645607, 983253186,
  983849846, 984435591, 985010425, 985574351, 986127373, 986669496, 987200723, 987721059, 988230508, 988729074,
  989216763, 989693578, 990159525, 990614609, 991058834, 991492206, 991914730, 992326411, 992727256, 993117268,
  993496455, 993864822, 994222375, 994569120, 994905063, 995230210, 995544568, 995848143, 996140941, 996422970,
  996694237, 996954747, 997204508, 997443528, 997671813, 997889371, 998096209, 998292334, 998477755, 998652479,
  998816514, 998969868, 999112548, 999244564, 999365923, 999476634, 999576705, 999666145, 999744962, 999813165,
  999870764, 999917766, 999954182, 999980020, 999995289, 1000000000, 999994161, 999977782, 999950873, 999913443,
  999865503, 999807062, 999738130, 999658718, 999568836, 999468494, 999357703, 999236472, 999104814, 998962738,
  998810256, 998647377, 998474115, 998290478, 998096479, 997892129, 997677440, 997452422, 997217088, 996971449,
  996715517, 996449304, 996172821, 995886082, 995589097, 995281880, 994964443, 994636798, 994298958, 993950936,
  993592744, 993224395, 992845903, 992457280, 992058540, 991649696, 991230761, 990801748, 990362673, 989913547,
  989454385, 988985202, 988506010, 988016824, 987517658, 987008527, 986489444, 985960426, 985421485, 984872636,
  984313896, 983745277, 983166797, 982578468, 981980308, 981372330, 980754551, 980126985, 979489649, 978842558,
  978185728, 977519174, 976842913, 976156961, 975461333, 974756047, 974041117, 973316562, 972582396, 971838638,
  971085303, 970322408, 969549970, 968768006, 967976533, 967175568, 966365128, 965545231, 964715893, 963877133,
  963028968, 962171415, 961304492, 960428217, 959542608, 958647682, 957743458, 956829953, 955907186, 954975175,
  954033938, 953083494, 952123861, 951155058, 950177103, 949190015, 948193812, 947188513, 946174138, 945150705,
  944118233, 943076741, 942026249, 940966775, 939898339, 938820960, 937734657, 936639450, 935535359, 934422403,
  933300601, 932169974, 931030541, 929882321, 928725336, 927559603, 926385145, 925201980, 924010129, 922809611,
  921600448, 920382658, 919156263, 917921283, 916677738, 915425649, 914165036, 912895919, 911618319, 910332257,
  909037753, 907734828, 906423503, 905103799, 903775736, 902439335, 901094617, 899741603, 898380314, 897010771,
  895632995, 894247007, 892852829, 891450483, 890039990, 888621373, 887194653, 885759852, 884316993, 882866099,
  881407192, 879940294, 878465429, 876982620, 875491890, 873993262, 872486759, 870972405, 869450223, 867920238,
  866382472, 864836950, 863283695, 861722733, 860154086, 858577778, 856993836, 855402281, 853803140, 852196437,
  850582195, 848960441, 847331198, 845694492, 844050347, 842398788, 840739840, 839073528, 837399878, 835718914,
  834030661, 832335145, 830632392, 828922425, 827205272, 825480956, 823749504, 822010941, 820265292, 818512583,
  816752840, 814986088, 813212352, 811431659, 809644033, 807849501, 806048088, 804239820, 802424722, 800602820,
  798774141, 796938709, 795096550, 793247690, 791392155, 789529971, 787661163, 785785756, 783903777, 782015252,
  780120206, 778218664, 776310653, 774396198, 772475325, 770548059, 768614426, 766674452, 764728163, 762775583,
  760816738, 758851655, 756880358, 754902872, 752919225, 750929440, 748933544, 746931561, 744923517, 742909438,
  740889349, 738863274, 736831240, 734793271, 732749393, 730699630, 728644008, 726582552, 724515287, 722442238,
  720363430, 718278887, 716188635, 714092698, 711991101, 709883869, 707771027, 705652599, 703528609, 701399083,
  699264045, 697123518, 694977529, 692826100, 690669256, 688507022, 686339422, 684166479, 681988218, 679804663,
  677615837, 675421766, 673222472, 671017979, 668808312, 666593493, 664373547, 662148496, 659918365, 657683193,
  655443018, 653197879, 650947814, 648692861, 646433058, 644168441, 641899048, 639624916, 637346081, 635062579,
  632774446, 630481718, 628184430, 625882617, 623576314, 621265555, 618950376, 616630809, 614306889, 611978649,
  609646122, 607309341, 604968339, 602623149, 600273803, 597920332, 595562768, 593201143, 590835488, 588465835,
  586092213, 583714653, 581333187, 578947843, 576558651, 574165641, 571768843, 569368286, 566963998, 564556009,
  562144346, 559729038, 557310113, 554887599, 552461524, 550031914, 547598797, 545162201, 542722151, 540278674,
  537831798, 535381547, 532927948, 530471026, 528010807, 525547318, 523080581, 520610623, 518137469, 515661143,
  513181669, 510699072, 508213375, 505724603, 503232779, 500737926, 498240069, 495739229, 493235430, 490728696,
  488219047, 485706507, 483191098, 480672842, 478151761, 475627877, 473101211, 470571785, 468039619, 465504735,
  462967154, 460426897, 457883984, 455338436, 452790272, 450239513, 447686180, 445130291, 442571866, 440010925,
  437447488, 434881573, 432313200, 429742387, 427169153, 424593518, 422015498, 419435113, 416852381, 414267320,
  411679948, 409090282, 406498340, 403904141, 401307700, 398709036, 396108165, 393505104, 390899871, 388292482,
  385682953, 383071302, 380457544, 377841695, 375223772, 372603790, 369981766, 367357716, 364731653, 362103595,
  359473557, 356841554, 354207600, 351571711, 348933902, 346294188, 343652583, 341009102, 338365621, 335722140,
  333078659, 330435178, 327791697, 325148216, 322504735, 319861254, 317217773, 314574292, 311930811, 309287330,
  306643849, 304000368, 301356887, 298713406, 296069925, 293426444, 290782963, 288139482, 285496001, 282852520,
  280209039, 277565558, 274922077, 272278596, 269635115, 266991634, 264348153, 261704672, 259061191, 256417710,
  253774229, 251130748, 248487267, 245843786, 243200305, 240556824, 237913343, 235269862, 232626381, 229982900,
  227339419, 224695938, 222052457, 219408976, 216765495, 214122014, 211478533, 208835052, 206191571, 203548090,
  200904609, 198261128, 195617647, 192974166, 190330685, 187687204, 185043723, 182400242, 179756761, 177113280,
  174469799, 171826318, 169182837, 166539356, 163895875, 161252394, 158608913, 155965432, 153321951, 150678470,
  148034989, 145391508, 142748027, 140104546, 137461064, 134817582, 132174100, 129530618, 126887136, 124243654,
  121600172, 118956690, 116313208, 113669726, 111026244, 108382762, 105739280, 103095798, 100452316, 97808834,
  95165352, 92521870, 89878388, 87234906, 84591424, 81947942, 79304460, 76660978, 74017496, 71374014,
  68730532, 66087050, 63443568, 60800086, 58156604, 55513122, 52869640, 50226158, 47582676, 44939194,
  42295712, 39652230, 37008748, 34365266, 31721784, 29078302, 26434820, 23791338, 21147856, 18504374,
  15860892, 13217410, 10573928, 7930446, 5286964, 2643482, 0]

private def u130 : List Nat :=
[0, 351343317, 701967128, 1051871434, 1401056235, 1749521531, 2097267322, 2444293608, 2790600390, 3136187667,
  3481055439, 3825203706, 4168632468, 4511341725, 4853331477, 5194601724, 5535152466, 5874983703, 6214095435, 6552487663,
  6890160386, 7227113604, 7563347317, 7898861525, 8233656228, 8567731426, 8901087119, 9233723307, 9565639990, 9896837168,
  10227314841, 10557073009, 10886111672, 11214430830, 11542030483, 11868910630, 12195071272, 12520512409, 12845234041, 13169236168,
  13492518790, 13815081907, 14136925518, 14458049624, 14778454225, 15098139321, 15417104911, 15735350996, 16052877576, 16369684650,
  16685772219, 17001140283, 17315788841, 17629717894, 17942927441, 18255417483, 18567188020, 18878239051, 19188570577, 19498182597,
  19807075112, 20115248121, 20422701625, 20729435623, 21035450116, 21340745103, 21645320586, 21949176562, 22252313033, 22554729998,
  22856427458, 23157405412, 23457663861, 23757202804, 24056022242, 24354122174, 24651502601, 24948163523, 25244104939, 25539326850,
  25833829255, 26127612155, 26420675550, 26713019440, 27004643824, 27295548703, 27585734077, 27875199946, 28163946310, 28451973169,
  28739280523, 29025868372, 29311736716, 29596885555, 29881314889, 30165024718, 30448015043, 30730285863, 31011837178, 31292668989,
  31572781295, 31852174097, 32130847394, 32408801187, 32686035475, 32962550259, 33238345539, 33513421314, 33787777585, 34061414352,
  34334331614, 34606529372, 34878007626, 35148766376, 35418805622, 35688125364, 35956725602, 36224606336, 36491767566, 36758209291,
  37023931512, 37288934229, 37553217442, 37816781151, 38079625356, 38341750057, 38603155254, 38863840947, 39123807135, 39383053819,
  39641580999, 39899388675, 40156476846, 40412845513, 40668494675, 40923424333, 41177634486, 41431125135, 41683896279, 41935947919,
  42187280053, 42437892682, 42687785806, 42936959425, 43185413539, 43433148148, 43680163251, 43926458849, 44172034941, 44416891527,
  44661028608, 44904446183, 45147144252, 45389122815, 45630381872, 45870921422, 46110741466, 46349842004, 46588223035, 46825884559,
  47062826577, 47299049088, 47534552092, 47769335589, 48003399579, 48236744062, 48469369038, 48701274506, 48932460467, 49162926921,
  49392673867, 49621701306, 49850009237, 50077597661, 50304466577, 50530615986, 50756045887, 50980756281, 51204747167, 51428018546,
  51650570417, 51872402781, 52093515638, 52313908987, 52533582829, 52752537164, 52970771992, 53188287313, 53405083127, 53621159435,
  53836516236, 54051153531, 54265071320, 54478269603, 54690748380, 54902507651, 55113547417, 55323867678, 55533468434, 55742349685,
  55950511431, 56157953673, 56364676411, 56570679645, 56775963376, 56980527604, 57184372329, 57387497551, 57589903270, 57791589487,
  57992556202, 58192803416, 58392331128, 58591139339, 58789228049, 58986597258, 59183246967, 59379177176, 59574387885, 59768879094,
  59962650803, 60155703012, 60348035722, 60539648933, 60730542644, 60920716856, 61110171569, 61298906783, 61486922498, 61674218714,
  61860795432, 62046652649, 62231790367, 62416208586, 62599907305, 62782886525, 62965146245, 63146686465, 63327507185, 63507608404,
  63686990123, 63865652341, 64043595057, 64220818272, 64397321985, 64573106195, 64748170902, 64922516106, 65096141807, 65269048004,
  65441234696, 65612701883, 65783449564, 65953477739, 66122786408, 66291375570, 66459245224, 66626395370, 66792826007, 66958537135,
  67123528753, 67287800861, 67451353458, 67614186543, 67776300116, 67937694177, 68098368725, 68258323759, 68417559279, 68576075284,
  68733871774, 68890948749, 69047306208, 69202944150, 69357862575, 69512061483, 69665540874, 69818300747, 69970341102, 70121661939,
  70272263257, 70422145057, 70571307338, 70719750100, 70867473343, 71014477068, 71160761274, 71306325961, 71451171130, 71595296780,
  71738702912, 71881389527, 72023356624, 72164604204, 72305132268, 72444940816, 72584029849, 72722399367, 72860049371, 72996979862,
  73133190840, 73268682307, 73403454263, 73537506710, 73670839648, 73803453078, 73935347002, 74066521421, 74196976336, 74326711748,
  74455727659, 74584024070, 74711600982, 74838458397, 74964596316, 75090014741, 75214713673, 75338693114, 75461953065, 75584493528,
  75706314504, 75827415995, 75947798003, 76067460529, 76186403575, 76304627141, 76422131230, 76538915843, 76654980981, 76770326645,
  76884952836, 76998859555, 77112046804, 77224514583, 77336262892, 77447291732, 77557601104, 77667191008, 77776061444, 77884212411,
  77991643910, 78098355940, 78204348500, 78309621590, 78414175208, 78518009354, 78621124026, 78723519223, 78825194943, 78926151185,
  79026387946, 79125905225, 79224703019, 79322781326, 79420140144, 79516779470, 79612699302, 79707899636, 79802380470, 79896141801,
  79989183626, 80081505942, 80173108746, 80263992034, 80354155803, 80443600050, 80532324772, 80620329965, 80707615626, 80794181752,
  80880028340, 80965155386, 81049562887, 81133250840, 81216219242, 81298468090, 81379997382, 81460807114, 81540897284, 81620267889,
  81698918926, 81776850394, 81854062290, 81930554612, 82006327359, 82081380529, 82155714121, 82229328133, 82302222564, 82374397414,
  82445852682, 82516588367, 82586604470, 82655900990, 82724477928, 82792335285, 82859473062, 82925891260, 82991589880, 83056568924,
  83120828394, 83184368292, 83247188621, 83309289383, 83370670582, 83431332221, 83491274304, 83550496835, 83608999817, 83666783256,
  83723847156, 83780191522, 83835816360, 83890721675, 83944907473, 83998373760, 84051120542, 84103147826, 84154455618, 84205043925,
  84254912755, 84304062115, 84352492012, 84400202453, 84447193447, 84493465001, 84539017123, 84583849821, 84627963104, 84671356979,
  84714031454, 84755986538, 84797222238, 84837738563, 84877535520, 84916613117, 84954971362, 84992610262, 85029529824, 85065730055,
  85101210962, 85135972550, 85170014826, 85203337795, 85235941462, 85267825831, 85298990907, 85329436692, 85359163188, 85388170398,
  85416458322, 85444026960, 85470876311, 85497006373, 85522417143, 85547108616, 85571080787, 85594333649, 85616867192, 85638681407,
  85659776282, 85680151802, 85699807953, 85718744719, 85736962081, 85754460022, 85771238521, 85787297559, 85802637115, 85817257167,
  85831157693, 85844338671, 85856800079, 85868541894, 85879564094, 85889866656, 85899449558, 85908312779, 85916456296, 85923880089,
  85930584137, 85936568420, 85941832919, 85946377615, 85950202490, 85953307528, 85955692712, 85957358028, 85958303461, 85958528998,
  85958034628, 85956820339, 85954886123, 85952231970, 85948857874, 85944763830, 85939949833, 85934415879, 85928161967, 85921188097,
  85913494270, 85905080488, 85895946756, 85886093079, 85875519464, 85864225920, 85852212457, 85839479087, 85826025823, 85811852679,
  85796959672, 85781346819, 85765014140, 85747961654, 85730189384, 85711697353, 85692485586, 85672554108, 85651902947, 85630532131,
  85608441689, 85585631652, 85562102051, 85537852919, 85512884290, 85487196198, 85460788678, 85433661766, 85405815500, 85377249916,
  85347965053, 85317960950, 85287237645, 85255795178, 85223633588, 85190752916, 85157153201, 85122834483, 85087796802, 85052040198,
  85015564709, 84978370375, 84940457235, 84901825326, 84862474685, 84822405348, 84781617351, 84740110727, 84697885510, 84654941731,
  84611279420, 84566898606, 84521799315, 84475981571, 84429445397, 84382190813, 84334217837, 84285526484, 84236116766, 84185988692,
  84135142268, 84083577497, 84031294378, 83978292906, 83924573071, 83870134861, 83814978258, 83759103239, 83702509776, 83645197837,
  83587167382, 83528418367, 83468950740, 83408764444, 83347859414, 83286235578, 83223892856, 83160831159, 83097050391, 83032550445,
  82967331206, 82901392547, 82834734330, 82767356407, 82699258617, 82630440785, 82560902722, 82490644224, 82419665071, 82347965025,
  82275543865, 82202401389, 82128537413, 82053951768, 81978644302, 81902614878, 81825863381, 81748389704, 81670193758, 81591275465,
  81511634764, 81431271606, 81350185957, 81268377793, 81185847105, 81102593895, 81018618177, 80933919975, 80848499326, 80762356276,
  80675490882, 80587903210, 80499593337, 80410561347, 80320807334, 80230331400, 80139133655, 80047214216, 79954573209, 79861210765,
  79767127022, 79672322125, 79576796224, 79480549476, 79383582041, 79285894085, 79187485778, 79088357294, 78988508811, 78887940511,
  78786652584, 78684645231, 78581918656, 78478473063, 78374308658, 78269425647, 78163824237, 78057504633, 77950467040, 77842711668,
  77734238725, 77625048417, 77515140947, 77404516517, 77293175324, 77181117562, 77068343423, 76954853094, 76840646759, 76725724595,
  76610086776, 76493733469, 76376664837, 76258881037, 76140382218, 76021168526, 75901240100, 75780597071, 75659239562, 75537167686,
  75414381548, 75290881242, 75166666854, 75041738458, 74916096116, 74789739880, 74662669791, 74534885876, 74406388149, 74277176611,
  74147251250, 74016612040, 73885258939, 73753191888, 73620410814, 73486915625, 73352706211, 73217782447, 73082144186, 72945791262,
  72808723490, 72670940662, 72532442549, 72393228899, 72253299437, 72112653863, 71971291851, 71829213049, 71686417078, 71542903529,
  71398671965, 71253721917, 71108052886, 70961664337, 70814555701, 70666726372, 70518175705, 70368903016, 70218907577, 70068188618,
  69916745321, 69764576821, 69611682202, 69458060492, 69303710662, 69148631624, 68992822224, 68836281239, 68679007373, 68520999252,
  68362255417, 68202774316, 68042554299, 67881593604, 67719890349, 67557442518, 67394247942, 67230304276, 67065608965, 66900164132,
  66733971945, 66567034453, 66399353541, 66230931142, 66061769152, 65891870150, 65721235355, 65549866592, 65377765652, 65204934286,
  65031374209, 64857087098, 64682074593, 64506338297, 64329879730, 64152700420, 63974801856, 63796185492, 63616852742, 63436804983,
  63256043506, 63074569611, 62892384561, 62709489581, 62525885856, 62341574483, 62156556570, 61970833186, 61784405361, 61597274085,
  61409440309, 61220904944, 61031668859, 60841732832, 60651097652, 60459764067, 60267732786, 60075004473, 59881579753, 59687459883,
  59492646636, 59297140376, 59100941540, 58904050403, 58706467198, 58508192230, 58309225640, 58109567523, 57909218659, 57708179044,
  57506448626, 57304027305, 57100914933, 56897111312, 56692616194, 56487429413, 56281550618, 56074979406, 55867715320, 55659757988,
  55451106844, 55241761267, 55031720721, 54820984469, 54609552157, 54397423073, 54184596293, 53971070834, 53756845645, 53541919612,
  53326291714, 53109960702, 52892925255, 52675183983, 52456735423, 52237578209, 52017710725, 51797131275, 51575838083, 51353829555,
  51131103883, 50907658772, 50683492254, 50458602175, 50232986111, 50006641856, 49779566757, 49551758455, 49323214037, 49093930775,
  48863905740, 48633135866, 48401617989, 48169348781, 47936324745, 47702542265, 47467997571, 47232686733, 46996605669, 46759750081,
  46522115671, 46283697751, 46044491422, 45804491565, 45563692826, 45322089598, 45079676012, 44836445908, 44592392824, 44347509969,
  44101790285, 43855226216, 43607809787, 43359532571, 43110385639, 42860359510, 42609444096, 42357628629, 42104901611, 41851250624,
  41596662261, 41341121973, 41084613862, 40827120442, 40568622272, 40309097508, 40048521239, 39786863769, 39524730650, 39262129805,
  38999047855, 38735465816, 38471391629, 38206822413, 37941848864, 37676296681, 37410246151, 37143694261, 36876637959, 36609074149,
  36340999694, 36072411411, 35803306075, 35533674510, 35263519304, 34992837089, 34721624447, 34449877911, 34177593962, 33904762837,
  33631387109, 33357463097, 33082987075, 32807955235, 32532357254, 32256195693, 31979466586, 31702165879, 31424289463, 31145833163,
  30866792735, 30587163864, 30306935234, 30026109320, 29744681583, 29462647404, 29180002083, 28896740839, 28612946578, 28328687678,
  28043782801, 27758241559, 27472043673, 27185183643, 26897671255, 26609485422, 26320620351, 26031165158, 25741018651, 25450174649,
  25158626876, 24866368894, 24573394148, 24279695961, 23985284630, 23690135992, 23394242926, 23097598116, 22800212117, 22502059248,
  22203131720, 21903440241, 21602957873, 21301733809, 20999721190, 20696891760, 20393236514, 20088746174, 19783411244, 19477242834,
  19170210033, 18862302559, 18553509872, 18243821091, 17933247528, 17621755169, 17309332157, 16995966304, 16681679352, 16366442151,
  16050189318, 15732961401, 15414731928, 15095463784, 14775182828, 14453828900, 14131437424, 13807934005, 13483339844, 13157626149,
  12830772097, 12502761778, 12173570919, 11843174043, 11511552253, 11178681914, 10844538526, 10509098365, 10172329120, 9834226755,
  9494735939, 9153824843, 8811459909, 8467605403, 8122223130, 7775273310, 7426712388, 7076494939, 6724571624, 6370900997,
  6015411194, 5658040417, 5298721637, 4937381333, 4573938814, 4208305656, 3840383297, 3470066177, 3097223201, 2721713404,
  2343374684, 1962017455, 1577419196, 1189308247, 797352830, 401132478, 0]

private def c170_m0 : List Nat :=
[0, 299765325, 598924401, 897477154, 1195423510, 1492763395, 1789496735, 2085623457, 2381143488, 2676056755,
  2970363185, 3264062705, 3557155243, 3849640726, 4141519082, 4432790239, 4723454126, 5013510670, 5302959801, 5591801447,
  5880035537, 6167662000, 6454680766, 6741091764, 7026894923, 7312090174, 7596677447, 7880656672, 8164027780, 8446790701,
  8728945366, 9010491707, 9291429654, 9571759139, 9851480094, 10130592451, 10409096142, 10686991099, 10964277254, 11240954541,
  11517022892, 11792482240, 12067332519, 12341573662, 12615205603, 12888228276, 13160641615, 13432445555, 13703640030, 13974224975,
  14244200326, 14513566017, 14782321984, 15050468163, 15318004490, 15584930901, 15851247332, 16116953720, 16382050002, 16646536115,
  16910411996, 17173677583, 17436332814, 17698377626, 17959811959, 18220635750, 18480848938, 18740451463, 18999443263, 19257824278,
  19515594448, 19772753713, 20029302013, 20285239288, 20540565479, 20795280527, 21049384373, 21302876959, 21555758226, 21808028117,
  22059686573, 22310733537, 22561168952, 22810992761, 23060204906, 23308805332, 23556793982, 23804170800, 24050935730, 24297088717,
  24542629706, 24787558641, 25031875468, 25275580132, 25518672580, 25761152757, 26003020609, 26244276083, 26484919126, 26724949685,
  26964367707, 27203173140, 27441365932, 27678946030, 27915913384, 28152267941, 28388009651, 28623138462, 28857654324, 29091557187,
  29324847001, 29557523715, 29789587280, 30021037647, 30251874766, 30482098588, 30711709065, 30940706148, 31169089790, 31396859942,
  31624016556, 31850559585, 32076488981, 32301804698, 32526506688, 32750594905, 32974069303, 33196929835, 33419176455, 33640809118,
  33861827777, 34082232388, 34302022905, 34521199282, 34739761475, 34957709440, 35175043131, 35391762505, 35607867517, 35823358123,
  36038234279, 36252495941, 36466143066, 36679175610, 36891593531, 37103396784, 37314585328, 37525159119, 37735118114, 37944462271,
  38153191548, 38361305903, 38568805294, 38775689678, 38981959015, 39187613262, 39392652379, 39597076324, 39800885056, 40004078534,
  40206656718, 40408619568, 40609967043, 40810699103, 41010815708, 41210316819, 41409202396, 41607472399, 41805126790, 42002165530,
  42198588580, 42394395902, 42589587457, 42784163208, 42978123116, 43171467144, 43364195255, 43556307412, 43747803578, 43938683716,
  44128947791, 44318595766, 44507627605, 44696043272, 44883842733, 45071025952, 45257592895, 45443543527, 45628877814, 45813595722,
  45997697217, 46181182267, 46364050838, 46546302898, 46727938414, 46908957354, 47089359686, 47269145379, 47448314402, 47626866724,
  47804802315, 47982121144, 48158823182, 48334908399, 48510376767, 48685228256, 48859462838, 49033080485, 49206081170, 49378464865,
  49550231543, 49721381177, 49891913741, 50061829210, 50231127558, 50399808760, 50567872791, 50735319626, 50902149242, 51068361615,
  51233956722, 51398934540, 51563295047, 51727038220, 51890164038, 52052672479, 52214563523, 52375837149, 52536493337, 52696532068,
  52855953322, 53014757080, 53172943323, 53330512033, 53487463193, 53643796785, 53799512792, 53954611197, 54109091984, 54262955138,
  54416200642, 54568828482, 54720838643, 54872231110, 55023005869, 55173162907, 55322702210, 55471623765, 55619927560, 55767613582,
  55914681819, 56061132260, 56206964893, 56352179707, 56496776692, 56640755837, 56784117131, 56926860565, 57068986130, 57210493816,
  57351383614, 57491655515, 57631309511, 57770345594, 57908763755, 58046563986, 58183746280, 58320310629, 58456257026, 58591585464,
  58726295936, 58860388434, 58993862952, 59126719484, 59258958022, 59390578560, 59521581092, 59651965611, 59781732111, 59910880586,
  60039411028, 60167323432, 60294617791, 60421294098, 60547352347, 60672792531, 60797614642, 60921818674, 61045404619, 61168372469,
  61290722217, 61412453854, 61533567372, 61654062762, 61773940015, 61893199120, 62011840068, 62129862848, 62247267448, 62364053857,
  62480222062, 62595772050, 62710703807, 62825017318, 62938712570, 63051789547, 63164248234, 63276088615, 63387310675, 63497914397,
  63607899766, 63717266766, 63826015380, 63934145593, 64041657388, 64148550750, 64254825663, 64360482112, 64465520081, 64569939556,
  64673740521, 64776922963, 64879486867, 64981432220, 65082759008, 65183467219, 65283556841, 65383027862, 65481880272, 65580114059,
  65677729214, 65774725727, 65871103590, 65966862795, 66062003335, 66156525203, 66250428394, 66343712902, 66436378723, 66528425854,
  66619854292, 66710664036, 66800855084, 66890427436, 66979381093, 67067716056, 67155432328, 67242529912, 67329008812, 67414869034,
  67500110584, 67584733468, 67668737695, 67752123273, 67834890213, 67917038524, 67998568219, 68079479310, 68159771811, 68239445736,
  68318501101, 68396937922, 68474756216, 68551956002, 68628537299, 68704500127, 68779844506, 68854570459, 68928678009, 69002167179,
  69075037994, 69147290479, 69218924661, 69289940567, 69360338225, 69430117664, 69499278913, 69567822003, 69635746965, 69703053832,
  69769742636, 69835813410, 69901266189, 69966101008, 70030317903, 70093916910, 70156898067, 70219261411, 70281006981, 70342134816,
  70402644955, 70462537439, 70521812308, 70580469604, 70638509368, 70695931643, 70752736471, 70808923895, 70864493958, 70919446704,
  70973782176, 71027500419, 71080601477, 71133085394, 71184952214, 71236201983, 71286834744, 71336850543, 71386249423, 71435031430,
  71483196607, 71530744999, 71577676649, 71623991601, 71669689898, 71714771584, 71759236700, 71803085288, 71846317390, 71888933047,
  71930932298, 71972315183, 72013081740, 72053232007, 72092766021, 72131683817, 72169985430, 72207670894, 72244740241, 72281193502,
  72317030707, 72352251884, 72386857060, 72420846260, 72454219508, 72486976826, 72519118233, 72550643747, 72581553384, 72611847158,
  72641525080, 72670587160, 72699033404, 72726863816, 72754078398, 72780677148, 72806660062, 72832027132, 72856778348, 72880913695,
  72904433156, 72927336710, 72949624332, 72971295992, 72992351657, 73012791290, 73032614848, 73051822283, 73070413544, 73088388573,
  73105747307, 73122489677, 73138615609, 73154125020, 73169017822, 73183293919, 73196953208, 73209995577, 73222420906, 73234229065,
  73245419933, 73255993398, 73265949361, 73275287734, 73284008437, 73292111400, 73299596560, 73306463863, 73312713262, 73318344719,
  73323358203, 73327753690, 73331531165, 73334690619, 73337232050, 73339155464, 73340460873, 73341148295, 73341217755, 73340669284,
  73339502920, 73337718705, 73335316689, 73332296926, 73328659477, 73324404409, 73319531794, 73314041709, 73307934236, 73301209462,
  73293867478, 73285908380, 73277332269, 73268139249, 73258329428, 73247902919, 73236859838, 73225200305, 73212924444, 73200032381,
  73186524247, 73172400175, 73157660303, 73142304770, 73126333718, 73109747291, 73092545639, 73074728912, 73056297262, 73037250843,
  73017589810, 72997314322, 72976424538, 72954920619, 72932802728, 72910071028, 72886725685, 72862766864, 72838194732, 72813009457,
  72787211207, 72760800151, 72733776458, 72706140297, 72677891837, 72649031247, 72619558696, 72589474353, 72558778386, 72527470962,
  72495552248, 72463022409, 72429881611, 72396130017, 72361767789, 72326795087, 72291212071, 72255018898, 72218215723, 72180802700,
  72142779983, 72104147729, 72064906092, 72025055224, 71984595273, 71943526383, 71901848696, 71859562349, 71816667475, 71773164206,
  71729052670, 71684332991, 71639005287, 71593069671, 71546526252, 71499375133, 71451616413, 71403250184, 71354276532, 71304695539,
  71254507279, 71203711821, 71152309227, 71100299554, 71047682849, 70994459157, 70940628514, 70886190950, 70831146485, 70775495133,
  70719236898, 70662371776, 70604899755, 70546820814, 70488134922, 70428842039, 70368942115, 70308435090, 70247320894, 70185599445,
  70123270652, 70060334413, 69996790614, 69932639128, 69867879816, 69802512526, 69736537095, 69669953344, 69602761082, 69534960103,
  69466550186, 69397531095, 69327902579, 69257664370, 69186816185, 69115357722, 69043288661, 68970608666, 68897317379, 68823414425,
  68748899407, 68673771908, 68598031489, 68521677688, 68444710020, 68367127975, 68288931016, 68210118581, 68130690079, 68050644891,
  67969982367, 67888701824, 67806802548, 67724283787, 67641144754, 67557384621, 67473002519, 67387997535, 67302368708, 67216115028,
  67129235430, 67041728792, 66953593927, 66864829580, 66775434420, 66685407031, 66594745903, 66503449416, 66411515819, 66318946579,
  66225743143, 66131907303, 66037440999, 65942345605, 65846622477, 65750272926, 65653298270, 65555699809, 65457478824, 65358636576,
  65259174283, 65159093170, 65058394442, 64957079287, 64855148874, 64752604325, 64649446718, 64545677166, 64441296817, 64336306690,
  64230707759, 64124501090, 64017687701, 63910268619, 63802244993, 63693617755, 63584387789, 63474555989, 63364123287, 63253090538,
  63141458577, 63029228221, 62916400266, 62802975489, 62688954678, 62574338601, 62459127975, 62343323499, 62226925882, 62109935813,
  61992354024, 61874181164, 61755417765, 61636064405, 61516121640, 61395590556, 61274471209, 61152764125, 61030469810, 60907588749,
  60784121406, 60660068224, 60535429625, 60410206008, 60284397717, 60158005109, 60031028518, 59903468257, 59775324617, 59646597866,
  59517288213, 59387395881, 59256921070, 59125863956, 58994224693, 58862003373, 58729200102, 58595814962, 58461848011, 58327299282,
  58192168784, 58056456501, 57920162390, 57783286344, 57645828269, 57507788046, 57369165530, 57229960548, 57090172901, 56949802878,
  56808851168, 56667317391, 56525201224, 56382502227, 56239219931, 56095353926, 55950903682, 55805868637, 55660248756, 55514043409,
  55367251935, 55219873638, 55071907789, 54923353624, 54774210345, 54624477220, 54474153377, 54323237908, 54171729868, 54019628379,
  53866932418, 53713640920, 53559752891, 53405267184, 53250182948, 53094499061, 52938214242, 52781327163, 52623836451, 52465740684,
  52307038514, 52147728419, 51987808825, 51827278106, 51666134581, 51504376645, 51342002503, 51179010301, 51015398122, 50851164191,
  50686306569, 50520822946, 50354711263, 50187969317, 50020594700, 49852585170, 49683938145, 49514651265, 49344721746, 49174146946,
  49002924069, 48831050212, 48658522396, 48485337516, 48311492335, 48136983525, 47961807637, 47785961098, 47609440217, 47432241134,
  47254359987, 47075792612, 46896534681, 46716581694, 46535928966, 46354571616, 46172504557, 45989722474, 45806219816, 45621990774,
  45437029329, 45251329073, 45064883272, 44877684835, 44689726280, 44500999694, 44311496686, 44121208336, 43930125150, 43738236919,
  43545532658, 43352000492, 43157627492, 42962399489, 42766300786, 42569313806, 42371418560, 42172590991, 41973375621, 41773770710,
  41573836097, 41373599028, 41172965081, 40971932454, 40770495059, 40568655320, 40366411378, 40163761352, 39960703343, 39757231043,
  39553346903, 39349048962, 39144335238, 38939203730, 38733647893, 38527661097, 38321250384, 38114422881, 37907157977, 37699448813,
  37491311936, 37282740455, 37073736909, 36864322987, 36654462914, 36444149546, 36233385375, 36022177828, 35810514700, 35598393561,
  35385811943, 35172767368, 34959257316, 34745284342, 34530845896, 34315934225, 34100546673, 33884685828, 33668349001, 33451544113,
  33234257781, 33016471019, 32798191765, 32579417136, 32360237824, 32140479526, 31920222526, 31699463808, 31478200317, 31256428954,
  31034146578, 30811350004, 30588036003, 30364195396, 30139830768, 29914938747, 29689515912, 29463558792, 29237063865, 29010021364,
  28782433859, 28554297664, 28325609049, 28096364203, 27866552800, 27636177394, 27405234018, 27173718611, 26941627061, 26708955189,
  26475698746, 26241853412, 26007407868, 25772364582, 25536719011, 25300466531, 25063602437, 24826121942, 24588107947, 24349628825,
  24110503231, 23870740773, 23630321165, 23389238901, 23147503762, 22905094654, 22662005777, 22418326241, 22173954847, 21928885407,
  21683111638, 21436627095, 21189425215, 20941499313, 20692859678, 20443482140, 20193359568, 19942484638, 19690867896, 19438483653,
  19185324109, 18931399963, 18676684266, 18421226202, 18164978901, 17907914096, 17650022770, 17391295634, 17131723180, 16871316505,
  16610044685, 16347897425, 16084864170, 15820934025, 15556118287, 15290382927, 15023716072, 14756105516, 14487572984, 14218089307,
  13947589084, 13676112843, 13403634091, 13130115691, 12855583480, 12579977274, 12303332471, 12025574651, 11746724987, 11466754658,
  11185642810, 10903373502, 10619922426, 10335264069, 10049379495, 9762245029, 9473836129, 9184129023, 8893091351, 8600719024,
  8306956654, 8011772352, 7715132492, 7417001270, 7117340412, 6816110054, 6513266548, 6208764366, 5902554057, 5594594048,
  5284812335, 4973146962, 4659530721, 4343889886, 4026143531, 3706202955, 3383969271, 3059336528, 2732173155, 2402337589,
  2069666960, 1733970660, 1395024735, 1052555377, 706227225, 355612651, 0]

private def c170_out : List Nat :=
[0, 294529248, 588458504, 881787742, 1174516936, 1466646060, 1758175088, 2049103995, 2339432755, 2629161343,
  2918289733, 3206817899, 3494745817, 3782073461, 4068800805, 4354927825, 4640454495, 4925380790, 5209706686, 5493432157,
  5776557178, 6059081725, 6341005772, 6622329295, 6903052269, 7183174670, 7462696473, 7741617654, 8019938188, 8297658051,
  8574777218, 8851295666, 9127213370, 9402530306, 9677246450, 9951361778, 10224876267, 10497789892, 10770102630, 11041814457,
  11312925350, 11583435285, 11853344238, 12122652186, 12391359106, 12659464975, 12926969770, 13193873467, 13460176044, 13725877478,
  13990977745, 14255476824, 14519374691, 14782671324, 15045366701, 15307460799, 15568953596, 15829845069, 16090135197, 16349823957,
  16608911328, 16867397288, 17125281815, 17382564887, 17639246483, 17895326581, 18150805160, 18405682199, 18659957676, 18913631570,
  19166703861, 19419174527, 19671043548, 19922310903, 20172976572, 20423040534, 20672502768, 20921363255, 21169621974, 21417278905,
  21664334028, 21910787324, 22156638772, 22401888353, 22646536048, 22890581837, 23134025701, 23376867620, 23619107576, 23860745549,
  24101781521, 24342215473, 24582047386, 24821277242, 25059905022, 25297930708, 25535354281, 25772175724, 26008395018, 26244012146,
  26479027090, 26713439832, 26947250354, 27180458639, 27413064670, 27645068429, 27876469900, 28107269065, 28337465907, 28567060409,
  28796052555, 29024442327, 29252229710, 29479414686, 29705997239, 29931977353, 30157355012, 30382130200, 30606302900, 30829873096,
  31052840773, 31275205915, 31496968506, 31718128530, 31938685971, 32158640814, 32377993043, 32596742643, 32814889599, 33032433895,
  33249375516, 33465714446, 33681450670, 33896584173, 34111114939, 34325042954, 34538368202, 34751090668, 34963210337, 35174727193,
  35385641222, 35595952408, 35805660736, 36014766191, 36223268757, 36431168420, 36638465164, 36845158975, 37051249837, 37256737735,
  37461622653, 37665904577, 37869583491, 38072659381, 38275132231, 38477002026, 38678268751, 38878932391, 39078992931, 39278450355,
  39477304649, 39675555798, 39873203787, 40070248600, 40266690223, 40462528641, 40657763839, 40852395802, 41046424516, 41239849965,
  41432672135, 41624891012, 41816506581, 42007518827, 42197927736, 42387733294, 42576935486, 42765534298, 42953529716, 43140921726,
  43327710314, 43513895466, 43699477168, 43884455407, 44068830169, 44252601441, 44435769209, 44618333460, 44800294181, 44981651360,
  45162404983, 45342555037, 45522101510, 45701044390, 45879383664, 46057119321, 46234251348, 46410779733, 46586704465, 46762025532,
  46936742923, 47110856627, 47284366633, 47457272930, 47629575507, 47801274355, 47972369462, 48142860819, 48312748416, 48482032243,
  48650712291, 48818788550, 48986261012, 49153129667, 49319394507, 49485055523, 49650112708, 49814566053, 49978415550, 50141661192,
  50304302972, 50466340882, 50627774916, 50788605066, 50948831327, 51108453692, 51267472155, 51425886710, 51583697352, 51740904075,
  51897506874, 52053505745, 52208900682, 52363691682, 52517878740, 52671461852, 52824441014, 52976816223, 53128587475, 53279754768,
  53430318098, 53580277463, 53729632860, 53878384287, 54026531742, 54174075223, 54321014728, 54467350256, 54613081805, 54758209374,
  54902732962, 55046652569, 55189968193, 55332679835, 55474787493, 55616291168, 55757190860, 55897486568, 56037178293, 56176266035,
  56314749794, 56452629571, 56589905366, 56726577180, 56862645014, 56998108868, 57132968743, 57267224640, 57400876560, 57533924503,
  57666368470, 57798208462, 57929444480, 58060076525, 58190104597, 58319528696, 58448348823, 58576564979, 58704177163, 58831185376,
  58957589617, 59083389886, 59208586183, 59333178506, 59457166855, 59580551228, 59703331624, 59825508041, 59947080476, 60068048926,
  60188413389, 60308173860, 60427330336, 60545882812, 60663831283, 60781175743, 60897916186, 61014052605, 61129584992, 61244513338,
  61358837634, 61472557870, 61585674036, 61698186120, 61810094109, 61921397992, 62032097755, 62142193385, 62251684869, 62360572192,
  62468855341, 62576534300, 62683609055, 62790079592, 62895945896, 63001207951, 63105865743, 63209919257, 63313368479, 63416213393,
  63518453986, 63620090243, 63721122149, 63821549691, 63921372856, 64020591630, 64119206001, 64217215955, 64314621481, 64411422567,
  64507619202, 64603211375, 64698199076, 64792582295, 64886361022, 64979535250, 65072104970, 65164070174, 65255430856, 65346187009,
  65436338628, 65525885708, 65614828245, 65703166235, 65790899675, 65878028564, 65964552899, 66050472681, 66135787909, 66220498584,
  66304604708, 66388106283, 66471003312, 66553295799, 66634983749, 66716067167, 66796546060, 66876420434, 66955690298, 67034355660,
  67112416529, 67189872916, 67266724832, 67342972288, 67418615298, 67493653874, 67568088031, 67641917783, 67715143146, 67787764137,
  67859780772, 67931193070, 68002001049, 68072204728, 68141804127, 68210799267, 68279190170, 68346976857, 68414159351, 68480737675,
  68546711853, 68612081910, 68676847871, 68741009761, 68804567607, 68867521436, 68929871275, 68991617152, 69052759095, 69113297134,
  69173231298, 69232561616, 69291288119, 69349410837, 69406929801, 69463845043, 69520156593, 69575864484, 69630968747, 69685469415,
  69739366520, 69792660093, 69845350168, 69897436776, 69948919951, 69999799724, 70050076127, 70099749193, 70148818954, 70197285441,
  70245148686, 70292408719, 70339065572, 70385119275, 70430569858, 70475417350, 70519661780, 70563303176, 70606341566, 70648776977,
  70690609434, 70731838963, 70772465588, 70812489332, 70851910218, 70890728267, 70928943498, 70966555931, 71003565583, 71039972470,
  71075776606, 71110978005, 71145576678, 71179572635, 71212965883, 71245756429, 71277944277, 71309529429, 71340511885, 71370891643,
  71400668698, 71429843043, 71458414668, 71486383560, 71513749705, 71540513084, 71566673677, 71592231459, 71617186402, 71641538475,
  71665287644, 71688433870, 71710977110, 71732917318, 71754254443, 71774988430, 71795119219, 71814646745, 71833570938, 71851891723,
  71869609018, 71886722736, 71903232785, 71919139064, 71934441466, 71949139878, 71963234177, 71976724233, 71989609907, 72001891050,
  72013567523, 72024639195, 72035105947, 72044967671, 72054224268, 72062875647, 72070921726, 72078362430, 72085197691, 72091427451,
  72097051658, 72102070267, 72106483241, 72110290550, 72113492170, 72116088085, 72118078285, 72119462766, 72120241530, 72120414587,
  72119981951, 72118943642, 72117299686, 72115050115, 72112194966, 72108734283, 72104668114, 72099996513, 72094719538, 72088837251,
  72082349720, 72075257017, 72067559217, 72059256400, 72050348650, 72040836055, 72030718707, 72019996700, 72008670132, 71996739106,
  71984203726, 71971064101, 71957320342, 71942972562, 71928020878, 71912465409, 71896306279, 71879543611, 71862177531, 71844208166,
  71825635647, 71806460105, 71786681672, 71766300484, 71745316676, 71723730385, 71701541750, 71678750909, 71655358002, 71631363170,
  71606766554, 71581568296, 71555768537, 71529367419, 71502365084, 71474761674, 71446557330, 71417752193, 71388346403, 71358340101,
  71327733425, 71296526513, 71264719502, 71232312528, 71199305725, 71165699225, 71131493160, 71096687659, 71061282849, 71025278855,
  70988675803, 70951473823, 70913673040, 70875273577, 70836275555, 70796679089, 70756484292, 70715691273, 70674300137, 70632310988,
  70589723925, 70546539042, 70502756430, 70458376174, 70413398353, 70367823042, 70321650311, 70274880224, 70227512839, 70179548207,
  70130986376, 70081827385, 70032071267, 69981718050, 69930767754, 69879220394, 69827075977, 69774334504, 69720995968, 69667060352,
  69612527633, 69557397778, 69501670746, 69445346488, 69388424943, 69330906042, 69272789707, 69214075850, 69154764371, 69094855160,
  69034348097, 68973243052, 68911539881, 68849238429, 68786338528, 68722839998, 68658742647, 68594046267, 68528750639, 68462855528,
  68396360684, 68329265843, 68261570726, 68193275036, 68124378461, 68054880671, 67984781318, 67914080036, 67842776440, 67770870126,
  67698360668, 67625247622, 67551530520, 67477208872, 67402282164, 67326749857, 67250611388, 67173866165, 67096513570, 67018552955,
  66939983642, 66860804921, 66781016048, 66700616245, 66619604695, 66537980543, 66455742892, 66372890801, 66289423282, 66205339297,
  66120637753, 66035317499, 65949377322, 65862815939, 65775631991, 65687824035, 65599390532, 65510329836, 65420640168, 65330322947,
  65239379572, 65147811788, 65055621488, 64962810000, 64869378633, 64775328652, 64680661329, 64585377918, 64489479654, 64392967754,
  64295843390, 64198107743, 64099761975, 64000807228, 63901244628, 63801075254, 63700300140, 63598920355, 63496937005, 63394351067,
  63291163473, 63187375246, 63082987362, 62978000807, 62872416689, 62766235899, 62659459280, 62552087685, 62444122006, 62335563057,
  62226411634, 62116668514, 62006334454, 61895410192, 61783896476, 61671794036, 61559103552, 61445825683, 61331961100, 61217510454,
  61102474440, 60986853669, 60870648637, 60753859884, 60636487930, 60518533825, 60399997587, 60280879707, 60161180655, 60040900881,
  59920040813, 59798600859, 59676581405, 59553982816, 59430805401, 59307049483, 59182715362, 59057803317, 58932313605, 58806246460,
  58679602058, 58552380588, 58424582218, 58296207091, 58167255329, 58037726990, 57907622149, 57776940855, 57645683135, 57513848990,
  57381438398, 57248451310, 57114887654, 56980747291, 56846030096, 56710735921, 56574864589, 56438415897, 56301389616, 56163786005,
  56025605724, 55886848363, 55747513570, 55607600876, 55467109782, 55326039850, 55184390521, 55042161204, 54899351837, 54755961762,
  54611990288, 54467436693, 54322300219, 54176580076, 54030275438, 53883385545, 53735909499, 53587846366, 53439195173, 53289955016,
  53140124844, 52989703568, 52838690167, 52687083468, 52534882594, 52382086398, 52228693573, 52074702766, 51920112579, 51764921564,
  51609128349, 51452731387, 51295729080, 51138119777, 50979901773, 50821073439, 50661632956, 50501578445, 50340907967, 50179619722,
  50017711748, 49855181712, 49692027531, 49528246980, 49363837628, 49198797210, 49033123120, 48866812977, 48699863975, 48532273449,
  48364038581, 48195156446, 48025624044, 47855438247, 47684595798, 47513093346, 47340927421, 47168094429, 46994590658, 46820412227,
  46645555253, 46470015551, 46293788773, 46116870398, 45939255722, 45760939843, 45581917653, 45402183818, 45221732767, 45040558671,
  44858655491, 44676016800, 44492635844, 44308505513, 44123618307, 43937966292, 43751541060, 43564333670, 43376334611, 43187533654,
  42997919797, 42807481145, 42616204752, 42424076430, 42231080464, 42037199260, 41842412810, 41646697039, 41450593468, 41254100355,
  41057277540, 40860152269, 40662630121, 40464709293, 40266383696, 40067655755, 39868523611, 39668985384, 39469039173, 39268678671,
  39067906329, 38866720187, 38665118262, 38463098553, 38260654514, 38057779516, 37854480602, 37650764897, 37446611791, 37242014425,
  37036989347, 36831529664, 36625637916, 36419335793, 36212587519, 36005385950, 35797733577, 35589637829, 35381086500, 35172077160,
  34962607340, 34752674563, 34542276310, 34331415134, 34120088487, 33908288615, 33696012862, 33483263816, 33270038788, 33056345698,
  32842171165, 32627496201, 32412328746, 32196665916, 31980598403, 31763951904, 31546806702, 31329159783, 31111008090, 30892348526,
  30673177949, 30453493174, 30233290971, 30012562163, 29791309333, 29569529110, 29347218073, 29124372752, 28900989623, 28677058921,
  28452583214, 28227558817, 28001982001, 27775848954, 27549149349, 27321885742, 27094054164, 26865650556, 26636670805, 26407110731,
  26176966087, 25946232551, 25714898805, 25482967317, 25250433544, 25017292862, 24783540566, 24549171870, 24314269674, 24078902350,
  23842888555, 23606237895, 23368930086, 23130959621, 22892336281, 22653038972, 22413061894, 22172494157, 21931234561, 21689276920,
  21446614949, 21203242205, 20959152123, 20714338019, 20468810182, 20222544442, 19975533669, 19727770538, 19479265595, 19229993150,
  18979945404, 18729133056, 18477529158, 18225182892, 17972047389, 17718094382, 17463314855, 17207699518, 16951238862, 16693943985,
  16435783963, 16176748501, 15916827044, 15656008698, 15394304759, 15131681197, 14868126140, 14603627383, 14338206650, 14071834772,
  13804446348, 13536081906, 13266714952, 12996308351, 12724887938, 12452393530, 12178860526, 11904214504, 11628476638, 11351618107,
  11073618058, 10794460549, 10514121272, 10232574714, 9949801939, 9665779272, 9380482170, 9093886862, 8805960989, 8516700461,
  8226049890, 7933977386, 7640449325, 7345429901, 7048880842, 6750762283, 6451030576, 6149640193, 5846541682, 5541693471,
  5235023557, 4926469982, 4615965539, 4303436502, 3988801945, 3671973167, 3352851282, 3031330338, 2707278763, 2380554996,
  2050996166, 1718411665, 1382577539, 1043219980, 700003627, 352500852, 0]

private def c171_out : List Nat :=
[0, 292169711, 583743360, 874720931, 1165102410, 1454887782, 1744077032, 2032670146, 2320667109, 2608067906,
  2894872522, 3181080943, 3466693155, 3751709142, 4036128890, 4319952385, 4603179612, 4885810556, 5167845203, 5449283539,
  5730125549, 6010371219, 6290020534, 6569073480, 6847530043, 7125390209, 7402653963, 7679321291, 7955392179, 8230866612,
  8505744577, 8780026059, 9053711045, 9326799520, 9599291471, 9871186883, 10142485743, 10413188037, 10683293751, 10952802871,
  11221715383, 11490031274, 11757750530, 12024873138, 12291399084, 12557328354, 12822660935, 13087396813, 13351535975, 13615078408,
  13878024098, 14140373032, 14402125197, 14663280580, 14923839168, 15183800948, 15443165906, 15701934030, 15960105307, 16217679724,
  16474657268, 16731037927, 16986821688, 17242008538, 17496598465, 17750591457, 18003987501, 18256786584, 18508988695, 18760593821,
  19011601950, 19262013070, 19511827169, 19761044235, 20009664256, 20257687220, 20505113115, 20751941930, 20998173653, 21243808273,
  21488845778, 21733286157, 21977129398, 22220375490, 22463024422, 22705076183, 22946530761, 23187388146, 23427648327, 23667311292,
  23906377031, 24144845534, 24382716789, 24619990786, 24856667515, 25092746965, 25328229125, 25563113986, 25797401537, 26031091768,
  26264184668, 26496680228, 26728578437, 26959879286, 27190582765, 27420688864, 27650197573, 27879108882, 28107422782, 28335139263,
  28562258315, 28788779929, 29014704096, 29240030806, 29464760049, 29688891816, 29912426098, 30135362885, 30357702169, 30579443940,
  30800588188, 31021134905, 31241084081, 31460435707, 31679189774, 31897346272, 32114905193, 32331866527, 32548230265, 32763996398,
  32979164916, 33193735810, 33407709071, 33621084690, 33833862657, 34046042962, 34257625597, 34468610552, 34678997817, 34888787383,
  35097979240, 35306573378, 35514569788, 35721968460, 35928769385, 36134972553, 36340577954, 36545585578, 36749995415, 36953807455,
  37157021689, 37359638106, 37561656697, 37763077451, 37963900359, 38164125410, 38363752595, 38562781903, 38761213325, 38959046850,
  39156282468, 39352920169, 39548959943, 39744401780, 39939245670, 40133491603, 40327139569, 40520189557, 40712641558, 40904495562,
  41095751559, 41286409539, 41476469492, 41665931408, 41854795278, 42043061091, 42230728839, 42417798511, 42604270098, 42790143591,
  42975418980, 43160096255, 43344175408, 43527656429, 43710539309, 43892824039, 44074510610, 44255599014, 44436089242, 44615981285,
  44795275134, 44973970781, 45152068218, 45329567437, 45506468430, 45682771189, 45858475706, 46033581973, 46208089983, 46381999729,
  46555311203, 46728024398, 46900139308, 47071655925, 47242574243, 47412894256, 47582615957, 47751739340, 47920264399, 48088191129,
  48255519523, 48422249576, 48588381283, 48753914639, 48918849639, 49083186278, 49246924552, 49410064456, 49572605986, 49734549138,
  49895893908, 50056640293, 50216788289, 50376337892, 50535289100, 50693641910, 50851396319, 51008552324, 51165109923, 51321069114,
  51476429895, 51631192265, 51785356221, 51938921763, 52091888889, 52244257597, 52396027887, 52547199759, 52697773211, 52847748243,
  52997124855, 53145903047, 53294082819, 53441664172, 53588647105, 53735031619, 53880817715, 54026005393, 54170594654, 54314585500,
  54457977931, 54600771948, 54742967553, 54884564748, 55025563533, 55165963910, 55305765881, 55444969448, 55583574612, 55721581375,
  55858989738, 55995799704, 56132011274, 56267624450, 56402639234, 56537055627, 56670873632, 56804093249, 56936714481, 57068737328,
  57200161792, 57330987875, 57461215577, 57590844900, 57719875844, 57848308409, 57976142597, 58103378407, 58230015839, 58356054893,
  58481495568, 58606337864, 58730581779, 58854227311, 58977274458, 59099723218, 59221573588, 59342825565, 59463479144, 59583534321,
  59702991092, 59821849450, 59940109390, 60057770904, 60174833985, 60291298624, 60407164812, 60522432539, 60637101794, 60751172565,
  60864644841, 60977518609, 61089793856, 61201470568, 61312548732, 61423028333, 61532909357, 61642191789, 61750875614, 61858960817,
  61966447383, 62073335297, 62179624543, 62285315106, 62390406971, 62494900123, 62598794546, 62702090226, 62804787148, 62906885297,
  63008384660, 63109285222, 63209586969, 63309289888, 63408393966, 63506899190, 63604805549, 63702113030, 63798821622, 63894931314,
  63990442096, 64085353958, 64179666890, 64273380884, 64366495932, 64459012026, 64550929159, 64642247324, 64732966516, 64823086730,
  64912607962, 65001530207, 65089853463, 65177577727, 65264702997, 65351229273, 65437156554, 65522484841, 65607214135, 65691344438,
  65774875752, 65857808081, 65940141430, 66021875803, 66103011205, 66183547644, 66263485126, 66342823659, 66421563252, 66499703914,
  66577245656, 66654188488, 66730532422, 66806277470, 66881423646, 66955970963, 67029919435, 67103269078, 67176019907, 67248171939,
  67319725192, 67390679683, 67461035430, 67530792453, 67599950771, 67668510405, 67736471376, 67803833705, 67870597414, 67936762526,
  68002329064, 68067297052, 68131666514, 68195437475, 68258609960, 68321183995, 68383159606, 68444536819, 68505315661, 68565496160,
  68625078343, 68684062238, 68742447873, 68800235276, 68857424476, 68914015501, 68970008381, 69025403144, 69080199820, 69134398437,
  69187999025, 69241001612, 69293406227, 69345212899, 69396421657, 69447032528, 69497045541, 69546460724, 69595278104, 69643497709,
  69691119564, 69738143697, 69784570132, 69830398895, 69875630010, 69920263501, 69964299390, 70007737700, 70050578452, 70092821666,
  70134467361, 70175515556, 70215966268, 70255819513, 70295075305, 70333733658, 70371794584, 70409258093, 70446124195, 70482392896,
  70518064202, 70553138117, 70587614643, 70621493779, 70654775524, 70687459873, 70719546820, 70751036356, 70781928470, 70812223148,
  70841920373, 70871020126, 70899522384, 70927427123, 70954734313, 70981443924, 71007555919, 71033070261, 71057986906, 71082305808,
  71106026917, 71129150177, 71151675530, 71173602911, 71194932252, 71215663479, 71235796513, 71255331269, 71274267656, 71292605577,
  71310344929, 71327485602, 71344027478, 71359970432, 71375314331, 71390059032, 71404204383, 71417750242, 71430696475, 71443042957,
  71454789574, 71465936222, 71476482807, 71486429243, 71495775450, 71504521357, 71512666900, 71520212022, 71527156675, 71533500816,
  71539244410, 71544387429, 71548929850, 71552871659, 71556212846, 71558953408, 71561093348, 71562632675, 71563571403, 71563909553,
  71563647149, 71562784223, 71561320811, 71559256955, 71556592702, 71553328104, 71549463217, 71544998102, 71539932823, 71534267450,
  71528002056, 71521136718, 71513671517, 71505606537, 71496941866, 71487677595, 71477813819, 71467350635, 71456288144, 71444626450,
  71432365660, 71419505884, 71406047232, 71391989818, 71377333761, 71362079180, 71346226194, 71329774926, 71312725499, 71295078040,
  71276832675, 71257989533, 71238548743, 71218510436, 71197874744, 71176641799, 71154811735, 71132384685, 71109360783, 71085740164,
  71061522963, 71036709314, 71011299352, 70985293211, 70958691025, 70931492927, 70903699050, 70875309526, 70846324487, 70816744062,
  70786568381, 70755797571, 70724431758, 70692471067, 70659915620, 70626765539, 70593020942, 70558681947, 70523748670, 70488221233,
  70452099753, 70415384344, 70378075117, 70340172180, 70301675637, 70262585588, 70222902129, 70182625355, 70141755357, 70100292221,
  70058236027, 70015586852, 69972344767, 69928509838, 69884082125, 69839061683, 69793448562, 69747242805, 69700444449, 69653053526,
  69605070060, 69556494070, 69507325567, 69457564557, 69407211040, 69356265007, 69304726442, 69252595320, 69199871609, 69146555268,
  69092646248, 69038144490, 68983049926, 68927362478, 68871082060, 68814208576, 68756741917, 68698681966, 68640028596, 68580781667,
  68520941028, 68460506517, 68399477958, 68337855164, 68275637934, 68212826054, 68149419298, 68085417423, 68020820173, 67955627277,
  67889838448, 67823453384, 67756471766, 67688893258, 67620717505, 67551944136, 67482572760, 67412602967, 67342034327, 67270866389,
  67199098681, 67126730707, 67053761950, 66980191866, 66906019887, 66831245418, 66755867838, 66679886494, 66603300706, 66526109761,
  66448312913, 66369909381, 66290898348, 66211278956, 66131050308, 66050211462, 65968761430, 65886699175, 65804023605, 65720733571,
  65636827861, 65552305196, 65467164220, 65381403496, 65295021490, 65208016563, 65120386944, 65032134029, 64943259195, 64853763801,
  64763649548, 64672918286, 64581571302, 64489609866, 64397035204, 64303848549, 64210051116, 64115644103, 64020628688, 63925006006,
  63828777201, 63731943397, 63634505700, 63536465199, 63437822937, 63338579914, 63238737163, 63138295755, 63037256632, 62935620692,
  62833388924, 62730562270, 62627141683, 62523128236, 62418522787, 62313326147, 62207539137, 62101162617, 61994197370, 61886644161,
  61778503735, 61669776818, 61560464119, 61450566355, 61340084227, 61229018384, 61117369456, 61005138086, 60892324897, 60778930553,
  60664955638, 60550400620, 60435266012, 60319552306, 60203260522, 60086390655, 59968943169, 59850918508, 59732317095, 59613139334,
  59493385606, 59373056272, 59252151673, 59130672093, 59008617830, 58885989161, 58762786341, 58639009603, 58514659158, 58389735159,
  58264237772, 58138167143, 58011523393, 57884306621, 57756516864, 57628154175, 57499218583, 57369710094, 57239628688, 57108974322,
  56977746928, 56845946413, 56713572619, 56580625403, 56447104596, 56313010003, 56178341403, 56043098548, 55907281676, 55770891424,
  55633927365, 55496389130, 55358276234, 55219588162, 55080324460, 54940484552, 54800067834, 54659074224, 54517503049, 54375353606,
  54232625156, 54089316930, 53945428123, 53800957896, 53655905475, 53510269950, 53364050374, 53217245763, 53069855199, 52921877621,
  52773311928, 52624157088, 52474411917, 52324075527, 52173146759, 52021624296, 51869506777, 51716792795, 51563480893, 51409569690,
  51255057632, 51099943112, 50944224473, 50787900002, 50630968063, 50473426831, 50315274422, 50156508891, 49997128432, 49837131079,
  49676514494, 49515276591, 49353415141, 49190927711, 49027812032, 48864065498, 48699685725, 48534669906, 48369015376, 48202719317,
  48035778805, 47868190840, 47699952297, 47531059921, 47361510364, 47191300160, 47020425720, 46848883336, 46676669133, 46503779235,
  46330209465, 46155955483, 45981012778, 45805376657, 45629042229, 45452004400, 45274257849, 45095797022, 44916616106, 44736709080,
  44556069537, 44374690745, 44192565619, 44009686684, 43826046034, 43641635293, 43456445554, 43270467343, 43083690472, 42896103985,
  42707696037, 42518453737, 42328362962, 42137408068, 41945571543, 41752833475, 41559169909, 41365120273, 41170682836, 40975855858,
  40780699178, 40585240042, 40389384029, 40193129336, 39996469874, 39799408068, 39601942059, 39404069967, 39205789891, 39007095524,
  38807989317, 38608469309, 38408533519, 38208179945, 38007402041, 37806193178, 37604560398, 37402510828, 37200023857, 36997092626,
  36793733682, 36589940134, 36385714521, 36181078532, 35975996392, 35770460957, 35564474719, 35358045105, 35151159910, 34943816704,
  34736013019, 34527746377, 34319014258, 34109819217, 33900158704, 33690024966, 33479415347, 33268332435, 33056773542, 32844746587,
  32632238189, 32419229360, 32205728040, 31991731344, 31777329966, 31562349602, 31346870535, 31130889750, 30914404192, 30697410762,
  30479906319, 30261887678, 30043351610, 29824288936, 29604702241, 29384588153, 29163943251, 28942764065, 28721047071, 28498782503,
  28275972931, 28052614669, 27828703988, 27604237075, 27379203605, 27153606133, 26927440690, 26700703217, 26473389601, 26245495662,
  26017017152, 25787949751, 25558282140, 25328016787, 25097149149, 24865674602, 24633588441, 24400885879, 24167649817, 23933948628,
  23699600968, 23464616443, 23228974768, 22992670438, 22755713233, 22518082059, 22279771115, 22040869513, 21801276052, 21560984545,
  21319988709, 21078282099, 20835858152, 20592710183, 20348848481, 20104248876, 19858904238, 19612807242, 19365968433, 19118362123,
  18869980512, 18620834299, 18370896536, 18120216405, 17868747037, 17616460165, 17363346773, 17109397571, 16854603050, 16598974308,
  16342480421, 16085111094, 15826855772, 15567703561, 15307665757, 15046708330, 14784819408, 14521986785, 14258232186, 13993526443,
  13727804153, 13461105845, 13193405026, 12924664559, 12654910281, 12384082008, 12112215139, 11839235252, 11565163521, 11289971125,
  11013637211, 10736145837, 10457472695, 10177592271, 9896485630, 9614129098, 9330498131, 9045568958, 8759309220, 8471714826,
  8182730390, 7892324021, 7600462095, 7307108806, 7012225882, 6715773457, 6417707884, 6117983635, 5816551259, 5513369183,
  5208365403, 4901477963, 4592639655, 4281776753, 3968808331, 3653645688, 3336189937, 3016335128, 2693949688, 2368892055,
  2040999360, 1710080993, 1375913002, 1038221577, 696671358, 350834717, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 976 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 846 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118182963 119099110 1000000 tailC_130_1024 846 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 779883624326 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    779883624326 * 916147 ^ 300 ≤ 4 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 4 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 976, (runPrimalTours 976 130 1024 300 (gsInitList180 976)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 976) (b := 130) (epsP := 1024) (s_sub_b := 846) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118182963) (bp := 119099110) (p := 916147) (q := 1000000)
    (D := 1000000000) (A := 779883624326) (B := 4) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 976 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 806) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 976 170 44000 7 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 806) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 976 170 44000 21 u130 = c170_out := by
  have ha0 : runPrimalTours 976 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 976 170 44000 21 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 976 170 44000 t u130) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 976 170 44000 14 7 u130).trans
        ((congrArg (runPrimalTours 976 170 44000 7) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 976 171 44000 6 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 805) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 976 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 976 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 290692557 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 976 W14_D_FIN W14_EPS_172 (runCone 976 w14OuterCone c171_out) = 290692557 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 290692557 D24 (57866761 * 57866761) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 976 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 976 976 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 976 976 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 976, (gsSchedUQ24_180 976 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 976 w14OuterStages = (runPrimalTours 976 171 W14_EPS_172 6 (runPrimalTours 976 170 W14_EPS_172 21 (runPrimalTours 976 130 W14_EPS_PRE 300 (gsInitList180 976)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 976 w14OuterStages = (runPrimalTours 976 171 44000 6 (runPrimalTours 976 170 44000 21 (runPrimalTours 976 130 1024 300 (gsInitList180 976)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 976, (runPrimalTours 976 170 44000 21 (runPrimalTours 976 130 1024 300 (gsInitList180 976))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 976 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 976) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 976) (le_refl 976)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 976) (le_refl 976)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 290692557 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 976 W14_D_FIN W14_EPS_172
            (runCone 976 w14OuterCone (gsSchedUQ24_180 976 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 976 W14_D_FIN W14_EPS_172 (runCone 976 w14OuterCone c171_out) := hmono_n
      _ = 290692557 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((290692557 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((57866761 * 57866761 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
