import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 951` Hermite Multiplier (`gamma = 46115566 / 10000 = 4611.556600`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x19 -> 171x8` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `283075479` (`gamma_exact = 4611.491803 <= 4611.556600`).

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
def W14_GAMMA_NUM : Nat := 46115566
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
[0, 2399593600, 4794135424, 7183625472, 9568063744, 11947450240, 14321784960, 16691067904, 19055299072, 21414478464,
  23768606080, 26117681920, 28461705984, 30800678272, 33134598784, 35463467520, 37787284480, 40106049664, 42419763072, 44728424704,
  47032034560, 49330592640, 51624098944, 53912553472, 56195956224, 58474307200, 60747606400, 63015853824, 65279049472, 67537193344,
  69790285440, 72038325760, 74281314304, 76519251072, 78752136064, 80979969280, 83202750720, 85420480384, 87633158272, 89840784384,
  92043358720, 94240881280, 96433352064, 98620771072, 100803138304, 102980453760, 105152717440, 107319929344, 109482089472, 111639197824,
  113791254400, 115938259200, 118080212224, 120217113472, 122348962944, 124475760640, 126597506560, 128714200704, 130825843072, 132932433664,
  135033972480, 137130459520, 139221894784, 141308278272, 143389609984, 145465889920, 147537118080, 149603294464, 151664419072, 153720491904,
  155771512960, 157817482240, 159858399744, 161894265472, 163925079424, 165950841600, 167971552000, 169987210624, 171997817472, 174003372544,
  176003875840, 177999327360, 179989727104, 181975075072, 183955371264, 185930615680, 187900808320, 189865949184, 191826038272, 193781075584,
  195731061120, 197675994880, 199615876864, 201550707072, 203480485504, 205405212160, 207324887040, 209239510144, 211149081472, 213053601024,
  214953068800, 216847484800, 218736849024, 220621161472, 222500422144, 224374631040, 226243788160, 228107893504, 229966947072, 231820948864,
  233669898880, 235513797120, 237352643584, 239186438272, 241015181184, 242838872320, 244657511680, 246471099264, 248279635072, 250083119104,
  251881551360, 253674931840, 255463260544, 257246537472, 259024762624, 260797936000, 262566057600, 264329127424, 266087145472, 267840111744,
  269588026240, 271330888960, 273068699904, 274801459072, 276529166464, 278251822080, 279969425920, 281681977984, 283389478272, 285091926784,
  286789323520, 288481668480, 290168961664, 291851203072, 293528392704, 295200530560, 296867616640, 298529650944, 300186633472, 301838564224,
  303485443200, 305127270400, 306764045824, 308395769472, 310022441344, 311644061440, 313260629760, 314872146304, 316478611072, 318080024064,
  319676385280, 321267694720, 322853952384, 324435158272, 326011312384, 327582414720, 329148465280, 330709464064, 332265411072, 333816306304,
  335362149760, 336902941440, 338438681344, 339969369472, 341495005824, 343015590400, 344531123200, 346041604224, 347547033472, 349047410944,
  350542736640, 352033010560, 353518232704, 354998403072, 356473521664, 357943588480, 359408603520, 360868566784, 362323478272, 363773337984,
  365218145920, 366657902080, 368092606464, 369522259072, 370946859904, 372366408960, 373780906240, 375190351744, 376594745472, 377994087424,
  379388377600, 380777616000, 382161802624, 383540937472, 384915020544, 386284051840, 387648031360, 389006959104, 390360835072, 391709659264,
  393053431680, 394392152320, 395725821184, 397054438272, 398378003584, 399696517120, 401009978880, 402318388864, 403621747072, 404920053504,
  406213308160, 407501511040, 408784662144, 410062761472, 411335809024, 412603804800, 413866748800, 415124641024, 416377481472, 417625270144,
  418868007040, 420105692160, 421338325504, 422565907072, 423788436864, 425005914880, 426218341120, 427425715584, 428628038272, 429825309184,
  431017528320, 432204695680, 433386811264, 434563875072, 435735887104, 436902847360, 438064755840, 439221612544, 440373417472, 441520170624,
  442661872000, 443798521600, 444930119424, 446056665472, 447178159744, 448294602240, 449405992960, 450512331904, 451613619072, 452709854464,
  453801038080, 454887169920, 455968249984, 457044278272, 458115254784, 459181179520, 460242052480, 461297873664, 462348643072, 463394360704,
  464435026560, 465470640640, 466501202944, 467526713472, 468547172224, 469562579200, 470572934400, 471578237824, 472578489472, 473573689344,
  474563837440, 475548933760, 476528978304, 477503971072, 478473912064, 479438801280, 480398638720, 481353424384, 482303158272, 483247840384,
  484187470720, 485122049280, 486051576064, 486976051072, 487895474304, 488809845760, 489719165440, 490623433344, 491522649472, 492416813824,
  493305926400, 494189987200, 495068996224, 495942953472, 496811858944, 497675712640, 498534514560, 499388264704, 500236963072, 501080609664,
  501919204480, 502752747520, 503581238784, 504404678272, 505223065984, 506036401920, 506844686080, 507647918464, 508446099072, 509239227904,
  510027304960, 510810330240, 511588303744, 512361225472, 513129095424, 513891913600, 514649680000, 515402394624, 516150057472, 516892668544,
  517630227840, 518362735360, 519090191104, 519812595072, 520529947264, 521242247680, 521949496320, 522651693184, 523348838272, 524040931584,
  524727973120, 525409962880, 526086900864, 526758787072, 527425621504, 528087404160, 528744135040, 529395814144, 530042441472, 530684017024,
  531320540800, 531952012800, 532578433024, 533199801472, 533816118144, 534427383040, 535033596160, 535634757504, 536230867072, 536821924864,
  537407930880, 537988885120, 538564787584, 539135638272, 539701437184, 540262184320, 540817879680, 541368523264, 541914115072, 542454655104,
  542990143360, 543520579840, 544045964544, 544566297472, 545081578624, 545591808000, 546096985600, 546597111424, 547092185472, 547582207744,
  548067178240, 548547096960, 549021963904, 549491779072, 549956542464, 550416254080, 550870913920, 551320521984, 551765078272, 552204582784,
  552639035520, 553068436480, 553492785664, 553912083072, 554326328704, 554735522560, 555139664640, 555538754944, 555932793472, 556321780224,
  556705715200, 557084598400, 557458429824, 557827209472, 558190937344, 558549613440, 558903237760, 559251810304, 559595331072, 559933800064,
  560267217280, 560595582720, 560918896384, 561237158272, 561550368384, 561858526720, 562161633280, 562459688064, 562752691072, 563040642304,
  563323541760, 563601389440, 563874185344, 564141929472, 564404621824, 564662262400, 564914851200, 565162388224, 565404873472, 565642306944,
  565874688640, 566102018560, 566324296704, 566541523072, 566753697664, 566960820480, 567162891520, 567359910784, 567551878272, 567738793984,
  567920657920, 568097470080, 568269230464, 568435939072, 568597595904, 568754200960, 568905754240, 569052255744, 569193705472, 569330103424,
  569461449600, 569587744000, 569708986624, 569825177472, 569936316544, 570042403840, 570143439360, 570239423104, 570330355072, 570416235264,
  570497063680, 570572840320, 570643565184, 570709238272, 570769859584, 570825429120, 570875946880, 570921412864, 570961827072, 570997189504,
  571027500160, 571052759040, 571072966144, 571088121472, 571098225024, 571103276800, 571103276800, 571098225024, 571088121472, 571072966144,
  571052759040, 571027500160, 570997189504, 570961827072, 570921412864, 570875946880, 570825429120, 570769859584, 570709238272, 570643565184,
  570572840320, 570497063680, 570416235264, 570330355072, 570239423104, 570143439360, 570042403840, 569936316544, 569825177472, 569708986624,
  569587744000, 569461449600, 569330103424, 569193705472, 569052255744, 568905754240, 568754200960, 568597595904, 568435939072, 568269230464,
  568097470080, 567920657920, 567738793984, 567551878272, 567359910784, 567162891520, 566960820480, 566753697664, 566541523072, 566324296704,
  566102018560, 565874688640, 565642306944, 565404873472, 565162388224, 564914851200, 564662262400, 564404621824, 564141929472, 563874185344,
  563601389440, 563323541760, 563040642304, 562752691072, 562459688064, 562161633280, 561858526720, 561550368384, 561237158272, 560918896384,
  560595582720, 560267217280, 559933800064, 559595331072, 559251810304, 558903237760, 558549613440, 558190937344, 557827209472, 557458429824,
  557084598400, 556705715200, 556321780224, 555932793472, 555538754944, 555139664640, 554735522560, 554326328704, 553912083072, 553492785664,
  553068436480, 552639035520, 552204582784, 551765078272, 551320521984, 550870913920, 550416254080, 549956542464, 549491779072, 549021963904,
  548547096960, 548067178240, 547582207744, 547092185472, 546597111424, 546096985600, 545591808000, 545081578624, 544566297472, 544045964544,
  543520579840, 542990143360, 542454655104, 541914115072, 541368523264, 540817879680, 540262184320, 539701437184, 539135638272, 538564787584,
  537988885120, 537407930880, 536821924864, 536230867072, 535634757504, 535033596160, 534427383040, 533816118144, 533199801472, 532578433024,
  531952012800, 531320540800, 530684017024, 530042441472, 529395814144, 528744135040, 528087404160, 527425621504, 526758787072, 526086900864,
  525409962880, 524727973120, 524040931584, 523348838272, 522651693184, 521949496320, 521242247680, 520529947264, 519812595072, 519090191104,
  518362735360, 517630227840, 516892668544, 516150057472, 515402394624, 514649680000, 513891913600, 513129095424, 512361225472, 511588303744,
  510810330240, 510027304960, 509239227904, 508446099072, 507647918464, 506844686080, 506036401920, 505223065984, 504404678272, 503581238784,
  502752747520, 501919204480, 501080609664, 500236963072, 499388264704, 498534514560, 497675712640, 496811858944, 495942953472, 495068996224,
  494189987200, 493305926400, 492416813824, 491522649472, 490623433344, 489719165440, 488809845760, 487895474304, 486976051072, 486051576064,
  485122049280, 484187470720, 483247840384, 482303158272, 481353424384, 480398638720, 479438801280, 478473912064, 477503971072, 476528978304,
  475548933760, 474563837440, 473573689344, 472578489472, 471578237824, 470572934400, 469562579200, 468547172224, 467526713472, 466501202944,
  465470640640, 464435026560, 463394360704, 462348643072, 461297873664, 460242052480, 459181179520, 458115254784, 457044278272, 455968249984,
  454887169920, 453801038080, 452709854464, 451613619072, 450512331904, 449405992960, 448294602240, 447178159744, 446056665472, 444930119424,
  443798521600, 442661872000, 441520170624, 440373417472, 439221612544, 438064755840, 436902847360, 435735887104, 434563875072, 433386811264,
  432204695680, 431017528320, 429825309184, 428628038272, 427425715584, 426218341120, 425005914880, 423788436864, 422565907072, 421338325504,
  420105692160, 418868007040, 417625270144, 416377481472, 415124641024, 413866748800, 412603804800, 411335809024, 410062761472, 408784662144,
  407501511040, 406213308160, 404920053504, 403621747072, 402318388864, 401009978880, 399696517120, 398378003584, 397054438272, 395725821184,
  394392152320, 393053431680, 391709659264, 390360835072, 389006959104, 387648031360, 386284051840, 384915020544, 383540937472, 382161802624,
  380777616000, 379388377600, 377994087424, 376594745472, 375190351744, 373780906240, 372366408960, 370946859904, 369522259072, 368092606464,
  366657902080, 365218145920, 363773337984, 362323478272, 360868566784, 359408603520, 357943588480, 356473521664, 354998403072, 353518232704,
  352033010560, 350542736640, 349047410944, 347547033472, 346041604224, 344531123200, 343015590400, 341495005824, 339969369472, 338438681344,
  336902941440, 335362149760, 333816306304, 332265411072, 330709464064, 329148465280, 327582414720, 326011312384, 324435158272, 322853952384,
  321267694720, 319676385280, 318080024064, 316478611072, 314872146304, 313260629760, 311644061440, 310022441344, 308395769472, 306764045824,
  305127270400, 303485443200, 301838564224, 300186633472, 298529650944, 296867616640, 295200530560, 293528392704, 291851203072, 290168961664,
  288481668480, 286789323520, 285091926784, 283389478272, 281681977984, 279969425920, 278251822080, 276529166464, 274801459072, 273068699904,
  271330888960, 269588026240, 267840111744, 266087145472, 264329127424, 262566057600, 260797936000, 259024762624, 257246537472, 255463260544,
  253674931840, 251881551360, 250083119104, 248279635072, 246471099264, 244657511680, 242838872320, 241015181184, 239186438272, 237352643584,
  235513797120, 233669898880, 231820948864, 229966947072, 228107893504, 226243788160, 224374631040, 222500422144, 220621161472, 218736849024,
  216847484800, 214953068800, 213053601024, 211149081472, 209239510144, 207324887040, 205405212160, 203480485504, 201550707072, 199615876864,
  197675994880, 195731061120, 193781075584, 191826038272, 189865949184, 187900808320, 185930615680, 183955371264, 181975075072, 179989727104,
  177999327360, 176003875840, 174003372544, 171997817472, 169987210624, 167971552000, 165950841600, 163925079424, 161894265472, 159858399744,
  157817482240, 155771512960, 153720491904, 151664419072, 149603294464, 147537118080, 145465889920, 143389609984, 141308278272, 139221894784,
  137130459520, 135033972480, 132932433664, 130825843072, 128714200704, 126597506560, 124475760640, 122348962944, 120217113472, 118080212224,
  115938259200, 113791254400, 111639197824, 109482089472, 107319929344, 105152717440, 102980453760, 100803138304, 98620771072, 96433352064,
  94240881280, 92043358720, 89840784384, 87633158272, 85420480384, 83202750720, 80979969280, 78752136064, 76519251072, 74281314304,
  72038325760, 69790285440, 67537193344, 65279049472, 63015853824, 60747606400, 58474307200, 56195956224, 53912553472, 51624098944,
  49330592640, 47032034560, 44728424704, 42419763072, 40106049664, 37787284480, 35463467520, 33134598784, 30800678272, 28461705984,
  26117681920, 23768606080, 21414478464, 19055299072, 16691067904, 14321784960, 11947450240, 9568063744, 7183625472, 4794135424,
  2399593600, 0]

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
[0, 342364874, 684010243, 1024936107, 1365142466, 1704629320, 2043396669, 2381444513, 2718772852, 3055381686,
  3391271015, 3726440838, 4060891156, 4394621969, 4727633277, 5059925080, 5391497378, 5722350170, 6052483457, 6381897239,
  6710591516, 7038566287, 7365821553, 7692357314, 8018173570, 8343270320, 8667647565, 8991305304, 9314243538, 9636462267,
  9957961490, 10278741208, 10598801420, 10918142127, 11236763328, 11554665024, 11871847214, 12188309899, 12504053078, 12819076752,
  13133380920, 13446965583, 13759830740, 14071976392, 14383402538, 14694109179, 15004096314, 15313363944, 15621912068, 15929740687,
  16236849801, 16543239409, 16848909512, 17153860109, 17458091201, 17761602788, 18064394869, 18366467445, 18667820516, 18968454082,
  19268368142, 19567562697, 19866037747, 20163793292, 20460829332, 20757145867, 21052742897, 21347620422, 21641778442, 21935216957,
  22227935968, 22519935474, 22811215475, 23101775972, 23391616964, 23680738451, 23969140434, 24256822912, 24543785886, 24830029355,
  25115553320, 25400357781, 25684442737, 25967808189, 26250454137, 26532380581, 26813587521, 27094074956, 27373842887, 27652891314,
  27931220237, 28208829656, 28485719571, 28761889982, 29037340889, 29312072292, 29586084191, 29859376586, 30131949476, 30403802862,
  30674936744, 30945351122, 31215045996, 31484021366, 31752277231, 32019813592, 32286630449, 32552727801, 32818105649, 33082763993,
  33346702832, 33609922166, 33872421996, 34134202321, 34395263141, 34655604456, 34915226266, 35174128571, 35432311371, 35689774666,
  35946518456, 36202542740, 36457847519, 36712432792, 36966298560, 37219444822, 37471871578, 37723578828, 37974566572, 38224834810,
  38474383542, 38723212767, 38971322486, 39218712698, 39465383404, 39711334603, 39956566295, 40201078480, 40444871158, 40687944329,
  40930297993, 41171932150, 41412846800, 41653041942, 41892517577, 42131273705, 42369310325, 42606627438, 42843225043, 43079103141,
  43314261731, 43548700814, 43782420389, 44015420457, 44247701017, 44479262070, 44710103615, 44940225653, 45169628184, 45398311207,
  45626274723, 45853518732, 46080043234, 46305848230, 46530933719, 46755299702, 46978946178, 47201873148, 47424080612, 47645568570,
  47866337023, 48086385970, 48305715412, 48524325349, 48742215781, 48959386709, 49175838132, 49391570051, 49606582467, 49820875379,
  50034448788, 50247302694, 50459437097, 50670851998, 50881547397, 51091523294, 51300779689, 51509316583, 51717133975, 51924231866,
  52130610257, 52336269147, 52541208537, 52745428427, 52948928817, 53151709707, 53353771098, 53555112989, 53755735381, 53955638274,
  54154821667, 54353285561, 54551029956, 54748054852, 54944360249, 55139946147, 55334812546, 55528959446, 55722386846, 55915094747,
  56107083148, 56298352049, 56488901450, 56678731351, 56867841752, 57056232652, 57243904051, 57430855949, 57617088345, 57802601239,
  57987394631, 58171468520, 58354822906, 58537457788, 58719373166, 58900569039, 59081045407, 59260802270, 59439839627, 59618157477,
  59795755820, 59972634655, 60148793982, 60324233801, 60498954110, 60672954909, 60846236198, 61018797976, 61190640243, 61361762998,
  61532166240, 61701849969, 61870814184, 62039058885, 62206584072, 62373389743, 62539475899, 62704842539, 62869489663, 63033417270,
  63196625360, 63359113932, 63520882986, 63681932522, 63842262540, 64001873040, 64160764021, 64318935483, 64476387427, 64633119852,
  64789132758, 64944426145, 65099000014, 65252854364, 65405989196, 65558404510, 65710100306, 65861076585, 66011333347, 66160870592,
  66309688321, 66457786535, 66605165234, 66751824419, 66897764091, 67042984251, 67187484899, 67331266036, 67474327664, 67616669783,
  67758292395, 67899195500, 68039379100, 68178843196, 68317587789, 68455612881, 68592918473, 68729504566, 68865371162, 69000518262,
  69134945868, 69268653981, 69401642603, 69533911735, 69665461379, 69796291537, 69926402210, 70055793399, 70184465106, 70312417333,
  70439650081, 70566163351, 70691957145, 70817031464, 70941386309, 71065021681, 71187937582, 71310134012, 71431610972, 71552368463,
  71672406485, 71791725038, 71910324123, 72028203740, 72145363889, 72261804569, 72377525780, 72492527521, 72606809792, 72720372592,
  72833215919, 72945339772, 73056744150, 73167429052, 73277394475, 73386640418, 73495166878, 73602973854, 73710061343, 73816429342,
  73922077850, 74027006863, 74131216379, 74234706395, 74337476908, 74439527914, 74540859411, 74641471396, 74741363865, 74840536816,
  74938990245, 75036724148, 75133738523, 75230033366, 75325608674, 75420464443, 75514600670, 75608017353, 75700714488, 75792692072,
  75883950102, 75974488575, 76064307488, 76153406839, 76241786625, 76329446844, 76416387493, 76502608570, 76588110074, 76672892002,
  76756954353, 76840297126, 76922920319, 77004823931, 77086007962, 77166472411, 77246217278, 77325242562, 77403548264, 77481134384,
  77558000922, 77634147880, 77709575259, 77784283060, 77858271285, 77931539936, 78004089015, 78075918525, 78147028469, 78217418849,
  78287089669, 78356040933, 78424272645, 78491784809, 78558577429, 78624650510, 78690004058, 78754638077, 78818552573, 78881747552,
  78944223020, 79005978983, 79067015448, 79127332421, 79186929910, 79245807921, 79303966462, 79361405540, 79418125163, 79474125338,
  79529406073, 79583967377, 79637809257, 79690931721, 79743334777, 79795018434, 79845982699, 79896227581, 79945753087, 79994559225,
  80042646003, 80090013429, 80136661510, 80182590253, 80227799665, 80272289753, 80316060523, 80359111980, 80401444130, 80443056978,
  80483950529, 80524124786, 80563579752, 80602315430, 80640331821, 80677628926, 80714206745, 80750065278, 80785204522, 80819624473,
  80853325128, 80886306480, 80918568523, 80950111248, 80980934644, 81011038700, 81040423402, 81069088735, 81097034682, 81124261226,
  81150768348, 81176556029, 81201624248, 81225972985, 81249602218, 81272511925, 81294702084, 81316172673, 81336923669, 81356955050,
  81376266794, 81394858878, 81412731280, 81429883979, 81446316953, 81462030182, 81477023647, 81491297327, 81504851204, 81517685261,
  81529799480, 81541193846, 81551868343, 81561822957, 81571057675, 81579572486, 81587367379, 81594442344, 81600797373, 81606432459,
  81611347596, 81615542780, 81619018008, 81621773278, 81623808589, 81625123943, 81625719343, 81625594792, 81624750296, 81623185862,
  81620901499, 81617897217, 81614173028, 81609728945, 81604564982, 81598681156, 81592077484, 81584753986, 81576710682, 81567947594,
  81558464745, 81548262159, 81537339863, 81525697883, 81513336248, 81500254987, 81486454131, 81471933712, 81456693761, 81440734313,
  81424055402, 81406657063, 81388539333, 81369702248, 81350145846, 81329870165, 81308875243, 81287161119, 81264727833, 81241575425,
  81217703934, 81193113400, 81167803863, 81141775363, 81115027940, 81087561633, 81059376481, 81030472522, 81000849794, 80970508334,
  80939448178, 80907669362, 80875171920, 80841955884, 80808021286, 80773368157, 80737996524, 80701906414, 80665097852, 80627570860,
  80589325458, 80550361663, 80510679491, 80470278954, 80429160061, 80387322819, 80344767229, 80301493291, 80257501000, 80212790347,
  80167361318, 80121213896, 80074348058, 80026763777, 79978461019, 79929439745, 79879699911, 79829241466, 79778064351, 79726168503,
  79673553848, 79620220307, 79566167792, 79511396205, 79455905441, 79399695383, 79342765905, 79285116870, 79226748129, 79167659520,
  79107850869, 79047321987, 78986072671, 78924102699, 78861411834, 78797999855, 78733866561, 78669011766, 78603435303, 78537137019,
  78470116777, 78402374461, 78333909966, 78264723201, 78194814090, 78124182571, 78052828595, 77980752127, 77907953145, 77834431638,
  77760187609, 77685221072, 77609532051, 77533120583, 77455986714, 77378130501, 77299552011, 77220251319, 77140228510, 77059483678,
  76978016925, 76895828361, 76812918104, 76729286278, 76644933015, 76559858453, 76474062737, 76387546018, 76300308451, 76212350197,
  76123671422, 76034272296, 75944152993, 75853313692, 75761754574, 75669475828, 75576477656, 75482760262, 75388323851, 75293168628,
  75197294799, 75100702570, 75003392147, 74905363736, 74806617546, 74707153785, 74606972658, 74506074370, 74404459121, 74302127109,
  74199078528, 74095313570, 73990832423, 73885635269, 73779722286, 73673093648, 73565749523, 73457690073, 73348915454, 73239425816,
  73129221305, 73018302060, 72906668213, 72794319885, 72681257191, 72567480234, 72452989110, 72337783903, 72221864688, 72105231528,
  71987884474, 71869823566, 71751048832, 71631560286, 71511357929, 71390441749, 71268811720, 71146467800, 71023409931, 70899638038,
  70775152030, 70649951798, 70524037215, 70397408135, 70270064393, 70142005802, 70013232155, 69883743223, 69753538754, 69622618474,
  69490982081, 69358629251, 69225559631, 69091772841, 68957268474, 68822046091, 68686105225, 68549445375, 68412066007, 68273966552,
  68135146404, 67995604918, 67855341410, 67714355153, 67572645375, 67430211260, 67287051942, 67143166504, 66998553975, 66853213327,
  66707143470, 66560343251, 66412811447, 66264546763, 66115547824, 65965813170, 65815341251, 65664130415, 65512178901, 65359484828,
  65206046179, 65051860784, 64896926299, 64741240169, 64584804518, 64427621513, 64269693202, 64111021471, 63951608254, 63791455446,
  63630565626, 63468940012, 63306580431, 63143488672, 62979666487, 62815115591, 62649837661, 62483834338, 62317107224, 62149657838,
  61981487709, 61812598327, 61642991144, 61472667575, 61301628997, 61129876701, 60957411988, 60784236120, 60610350321, 60435755777,
  60260453585, 60084444853, 59907730650, 59730312006, 59552189912, 59373365318, 59193839134, 59013612231, 58832685385, 58651059386,
  58468734983, 58285712883, 58101993752, 57917578214, 57732467525, 57546663459, 57360166381, 57172976726, 56985094770, 56796520746,
  56607254959, 56417297550, 56226648614, 56035308932, 55843278498, 55650557262, 55457145123, 55263041933, 55068247493, 54872761557,
  54676583958, 54479714344, 54282152313, 54083897408, 53884949258, 53685307296, 53484970900, 53283939536, 53082212465, 52879789334,
  52676669432, 52472851835, 52268335557, 52063119549, 51857202697, 51650583981, 51443262150, 51235235885, 51026503795, 50817064416,
  50606916383, 50396058080, 50184487811, 49972203801, 49759204454, 49545487964, 49331052034, 49115894698, 48900013800, 48683406917,
  48466071843, 48248005925, 48029206804, 47809671567, 47589397486, 47368381632, 47146620940, 46924112244, 46700852218, 46476837363,
  46252064064, 46026528551, 45800226894, 45573155012, 45345308605, 45116683377, 44887274638, 44657077490, 44426086814, 44194297256,
  43961703209, 43728298804, 43494077881, 43259033979, 43023160306, 42786449804, 42548894916, 42310487669, 42071219634, 41831081883,
  41590064936, 41348158704, 41105352418, 40861634581, 40616992775, 40371413594, 40124882487, 39877383557, 39628899318, 39379410329,
  39128894746, 38877327658, 38624679369, 38371555431, 38117963768, 37863890999, 37609318141, 37354253135, 37098693101, 36842728733,
  36586185732, 36329144383, 36071601675, 35813554554, 35554999926, 35295934652, 35036355551, 34776259396, 34515637013, 34254490988,
  33992817954, 33730614493, 33467877139, 33204602371, 32940780428, 32676413881, 32411499050, 32146032209, 31880009550, 31613420751,
  31346268371, 31078548446, 30810256920, 30541389685, 30271942566, 30001911319, 29731291629, 29460072181, 29188255448, 28915836892,
  28642811895, 28369175756, 28094923694, 27820138615, 27544888897, 27268993201, 26992461140, 26715272435, 26437421586, 26158918380,
  25879741729, 25599885839, 25319439827, 25038302501, 24756467680, 24473929088, 24190680288, 23906714724, 23622025718, 23336623568,
  23050484112, 22763600228, 22475964600, 22187587782, 21898444095, 21608525748, 21317843450, 21026370263, 20734155380, 20441151942,
  20147331693, 19852685628, 19557204470, 19260878722, 18963719494, 18665695874, 18366797582, 18067014076, 17766334477, 17464770095,
  17162286917, 16858873087, 16554516416, 16249238646, 15943010626, 15635766974, 15327548239, 15018327947, 14708068984, 14396797210,
  14084452464, 13771070170, 13456575932, 13140990952, 12824286438, 12506441567, 12187440430, 11867258753, 11545871058, 11223258449,
  10899397291, 10574263084, 10247832104, 9920072041, 9590978857, 9260497222, 8928595307, 8595239554, 8260394229, 7924021137,
  7586080498, 7246528758, 6905320491, 6562406358, 6217744912, 5871264291, 5522902695, 5172593096, 4820261973, 4465828636,
  4109204659, 3750291481, 3388983542, 3025149747, 2658649132, 2289319593, 1916971546, 1541382469, 1162280702, 779334466,
  392123296, 0]

private def eVec130 : List Nat :=
[0, 4095892, 8187839, 12275800, 16359732, 20439595, 24515347, 28586947, 32654352, 36717523,
  40776417, 44830995, 48881214, 52927033, 56968413, 61005313, 65037691, 69065508, 73088722, 77107294,
  81121182, 85130348, 89134751, 93134351, 97129108, 101118983, 105103935, 109083924, 113058913, 117028860,
  120993727, 124953474, 128908062, 132857453, 136801607, 140740485, 144674049, 148602260, 152525079, 156442468,
  160354389, 164260802, 168161671, 172056957, 175946621, 179830627, 183708935, 187581510, 191448312, 195309304,
  199164450, 203013712, 206857051, 210694433, 214525819, 218351172, 222170456, 225983635, 229790671, 233591527,
  237386169, 241174559, 244956661, 248732439, 252501858, 256264881, 260021472, 263771596, 267515218, 271252302,
  274982812, 278706714, 282423972, 286134552, 289838418, 293535535, 297225870, 300909387, 304586051, 308255830,
  311918687, 315574590, 319223504, 322865396, 326500230, 330127975, 333748595, 337362059, 340968331, 344567380,
  348159172, 351743673, 355320852, 358890674, 362453109, 366008122, 369555681, 373095755, 376628311, 380153316,
  383670739, 387180548, 390682712, 394177197, 397663974, 401143010, 404614274, 408077735, 411533362, 414981124,
  418420990, 421852929, 425276912, 428692906, 432100882, 435500810, 438892659, 442276400, 445652002, 449019436,
  452378673, 455729681, 459072433, 462406899, 465733049, 469050855, 472360288, 475661318, 478953917, 482238057,
  485513709, 488780845, 492039436, 495289455, 498530873, 501763663, 504987796, 508203246, 511409984, 514607984,
  517797218, 520977659, 524149281, 527312055, 530465956, 533610956, 536747030, 539874151, 542992293, 546101429,
  549201534, 552292582, 555374547, 558447403, 561511125, 564565687, 567611065, 570647233, 573674166, 576691839,
  579700228, 582699308, 585689054, 588669443, 591640449, 594602050, 597554220, 600496936, 603430174, 606353911,
  609268123, 612172788, 615067880, 617953379, 620829260, 623695501, 626552079, 629398972, 632236157, 635063612,
  637881314, 640689243, 643487375, 646275688, 649054163, 651822776, 654581506, 657330333, 660069234, 662798190,
  665517178, 668226179, 670925172, 673614136, 676293051, 678961897, 681620653, 684269300, 686907818, 689536187,
  692154388, 694762401, 697360207, 699947786, 702525120, 705092190, 707648977, 710195462, 712731627, 715257454,
  717772924, 720278018, 722772721, 725257012, 727730875, 730194292, 732647245, 735089718, 737521693, 739943153,
  742354081, 744754460, 747144274, 749523506, 751892140, 754250159, 756597548, 758934290, 761260370, 763575772,
  765880480, 768174479, 770457753, 772730288, 774992068, 777243078, 779483304, 781712731, 783931345, 786139130,
  788336073, 790522161, 792697377, 794861710, 797015145, 799157669, 801289268, 803409928, 805519638, 807618383,
  809706151, 811782929, 813848705, 815903465, 817947199, 819979892, 822001534, 824012112, 826011614, 828000029,
  829977346, 831943552, 833898637, 835842590, 837775399, 839697053, 841607542, 843506855, 845394982, 847271912,
  849137636, 850992142, 852835422, 854667465, 856488262, 858297803, 860096078, 861883080, 863658797, 865423222,
  867176345, 868918158, 870648653, 872367820, 874075651, 875772139, 877457275, 879131051, 880793460, 882444493,
  884084144, 885712404, 887329268, 888934726, 890528774, 892111403, 893682606, 895242379, 896790713, 898327603,
  899853042, 901367025, 902869545, 904360596, 905840174, 907308272, 908764885, 910210008, 911643636, 913065763,
  914476386, 915875498, 917263096, 918639174, 920003730, 921356757, 922698254, 924028214, 925346636, 926653514,
  927948845, 929232627, 930504855, 931765527, 933014639, 934252189, 935478173, 936692590, 937895437, 939086710,
  940266409, 941434531, 942591073, 943736035, 944869414, 945991209, 947101418, 948200041, 949287075, 950362519,
  951426374, 952478637, 953519309, 954548388, 955565875, 956571769, 957566070, 958548777, 959519891, 960479413,
  961427342, 962363679, 963288425, 964201580, 965103145, 965993122, 966871511, 967738313, 968593531, 969437165,
  970269217, 971089689, 971898583, 972695902, 973481646, 974255818, 975018422, 975769458, 976508931, 977236842,
  977953195, 978657993, 979351239, 980032936, 980703088, 981361698, 982008770, 982644308, 983268316, 983880797,
  984481757, 985071198, 985649126, 986215546, 986770462, 987313878, 987845800, 988366233, 988875182, 989372652,
  989858648, 990333178, 990796245, 991247855, 991688016, 992116732, 992534010, 992939856, 993334277, 993717278,
  994088868, 994449052, 994797837, 995135231, 995461241, 995775873, 996079135, 996371035, 996651580, 996920778,
  997178636, 997425164, 997660368, 997884257, 998096839, 998298123, 998488117, 998666830, 998834271, 998990448,
  999135370, 999269047, 999391487, 999502701, 999602697, 999691485, 999769074, 999835475, 999890697, 999934751,
  999967646, 999989392, 1000000000, 999999480, 999987843, 999965100, 999931260, 999886336, 999830337, 999763276,
  999685162, 999596008, 999495824, 999384623, 999262416, 999129214, 998985030, 998829875, 998663762, 998486702,
  998298708, 998099793, 997889968, 997669247, 997437642, 997195166, 996941832, 996677654, 996402643, 996116815,
  995820181, 995512756, 995194554, 994865587, 994525870, 994175418, 993814243, 993442361, 993059785, 992666531,
  992262612, 991848043, 991422840, 990987017, 990540589, 990083571, 989615978, 989137826, 988649131, 988149907,
  987640171, 987119938, 986589224, 986048045, 985496418, 984934358, 984361882, 983779006, 983185746, 982582120,
  981968145, 981343836, 980709211, 980064287, 979409081, 978743610, 978067892, 977381944, 976685784, 975979429,
  975262897, 974536205, 973799373, 973052417, 972295356, 971528208, 970750992, 969963725, 969166427, 968359115,
  967541809, 966714527, 965877289, 965030112, 964173016, 963306020, 962429144, 961542406, 960645826, 959739423,
  958823217, 957897228, 956961475, 956015977, 955060755, 954095829, 953121218, 952136943, 951143023, 950139480,
  949126332, 948103601, 947071307, 946029471, 944978112, 943917252, 942846911, 941767111, 940677871, 939579213,
  938471158, 937353726, 936226940, 935090819, 933945385, 932790660, 931626664, 930453420, 929270948, 928079270,
  926878407, 925668382, 924449215, 923220929, 921983545, 920737085, 919481571, 918217025, 916943468, 915660924,
  914369413, 913068957, 911759580, 910441303, 909114148, 907778138, 906433296, 905079643, 903717204, 902346000,
  900966056, 899577395, 898180041, 896774016, 895359346, 893936053, 892504163, 891063699, 889614686, 888157149,
  886691112, 885216601, 883733639, 882242252, 880742466, 879234305, 877717795, 876192962, 874659831, 873118428,
  871568778, 870010908, 868444843, 866870610, 865288234, 863697742, 862099161, 860492516, 858877835, 857255143,
  855624467, 853985834, 852339271, 850684804, 849022460, 847352266, 845674250, 843988438, 842294856, 840593533,
  838884496, 837167771, 835443385, 833711367, 831971743, 830224540, 828469787, 826707509, 824937736, 823160493,
  821375809, 819583712, 817784227, 815977384, 814163209, 812341731, 810512975, 808676972, 806833746, 804983327,
  803125742, 801261018, 799389183, 797510265, 795624290, 793731287, 791831283, 789924306, 788010383, 786089542,
  784161810, 782227215, 780285784, 778337544, 776382524, 774420750, 772452250, 770477051, 768495180, 766506666,
  764511535, 762509815, 760501532, 758486714, 756465389, 754437583, 752403323, 750362637, 748315551, 746262094,
  744202290, 742136169, 740063756, 737985078, 735900162, 733809036, 731711725, 729608256, 727498657, 725382953,
  723261171, 721133338, 718999481, 716859624, 714713796, 712562022, 710404329, 708240743, 706071289, 703895994,
  701714885, 699527986, 697335325, 695136926, 692932816, 690723021, 688507565, 686286476, 684059778, 681827497,
  679589658, 677346288, 675097410, 672843051, 670583252, 668318056, 666047504, 663771637, 661490496, 659204122,
  656912555, 654615834, 652314000, 650007092, 647695149, 645378209, 643056311, 640729493, 638397794, 636061250,
  633719898, 631373777, 629022922, 626667370, 624307157, 621942319, 619572891, 617198909, 614820408, 612437422,
  610049987, 607658135, 605261902, 602861321, 600456426, 598047249, 595633823, 593216182, 590794357, 588368381,
  585938286, 583504103, 581065865, 578623601, 576177343, 573727122, 571272969, 568814912, 566352984, 563887212,
  561417628, 558944260, 556467137, 553986288, 551501742, 549013527, 546521672, 544026205, 541527152, 539024543,
  536518404, 534008762, 531495644, 528979078, 526459089, 523935704, 521408950, 518878851, 516345434, 513808724,
  511268746, 508725526, 506179089, 503629460, 501076662, 498520720, 495961659, 493399503, 490834275, 488265998,
  485694698, 483120395, 480543115, 477962879, 475379710, 472793632, 470204665, 467612833, 465018158, 462420661,
  459820365, 457217290, 454611458, 452002890, 449391608, 446777631, 444160982, 441541680, 438919746, 436295201,
  433668063, 431038353, 428406092, 425771298, 423133991, 420494190, 417851915, 415207185, 412560018, 409910433,
  407258449, 404604085, 401947358, 399288286, 396626889, 393963183, 391297187, 388628917, 385958393, 383285630,
  380610646, 377933459, 375254084, 372572540, 369888842, 367203007, 364515052, 361824993, 359132847, 356438628,
  353742354, 351044039, 348343701, 345643363, 342943025, 340242687, 337542349, 334842011, 332141673, 329441335,
  326740997, 324040659, 321340321, 318639983, 315939645, 313239307, 310538969, 307838631, 305138293, 302437955,
  299737617, 297037279, 294336941, 291636603, 288936265, 286235927, 283535589, 280835251, 278134913, 275434575,
  272734237, 270033899, 267333561, 264633222, 261932883, 259232544, 256532205, 253831866, 251131527, 248431188,
  245730849, 243030510, 240330171, 237629832, 234929493, 232229154, 229528815, 226828476, 224128137, 221427798,
  218727459, 216027120, 213326781, 210626442, 207926103, 205225764, 202525425, 199825086, 197124747, 194424408,
  191724069, 189023730, 186323391, 183623052, 180922713, 178222374, 175522035, 172821696, 170121357, 167421018,
  164720679, 162020340, 159320001, 156619662, 153919323, 151218984, 148518645, 145818306, 143117967, 140417628,
  137717289, 135016950, 132316611, 129616272, 126915933, 124215594, 121515255, 118814916, 116114577, 113414238,
  110713899, 108013560, 105313221, 102612882, 99912543, 97212204, 94511865, 91811526, 89111187, 86410848,
  83710509, 81010170, 78309831, 75609492, 72909153, 70208814, 67508475, 64808136, 62107797, 59407458,
  56707119, 54006780, 51306441, 48606102, 45905763, 43205424, 40505085, 37804746, 35104407, 32404068,
  29703729, 27003390, 24303051, 21602712, 18902373, 16202034, 13501695, 10801356, 8101017, 5400678,
  2700339, 0]

private def u130 : List Nat :=
[0, 342364875, 684010244, 1024936108, 1365142467, 1704629321, 2043396670, 2381444514, 2718772853, 3055381687,
  3391271016, 3726440839, 4060891157, 4394621970, 4727633278, 5059925081, 5391497379, 5722350171, 6052483458, 6381897240,
  6710591517, 7038566288, 7365821554, 7692357315, 8018173571, 8343270321, 8667647566, 8991305305, 9314243539, 9636462268,
  9957961491, 10278741209, 10598801421, 10918142128, 11236763329, 11554665025, 11871847215, 12188309900, 12504053079, 12819076753,
  13133380921, 13446965584, 13759830741, 14071976393, 14383402539, 14694109180, 15004096315, 15313363945, 15621912069, 15929740688,
  16236849802, 16543239410, 16848909513, 17153860110, 17458091202, 17761602789, 18064394870, 18366467446, 18667820517, 18968454083,
  19268368143, 19567562698, 19866037748, 20163793293, 20460829333, 20757145868, 21052742898, 21347620423, 21641778443, 21935216958,
  22227935969, 22519935475, 22811215476, 23101775973, 23391616965, 23680738452, 23969140435, 24256822913, 24543785887, 24830029356,
  25115553321, 25400357782, 25684442738, 25967808190, 26250454138, 26532380582, 26813587522, 27094074957, 27373842888, 27652891315,
  27931220238, 28208829657, 28485719572, 28761889983, 29037340890, 29312072293, 29586084192, 29859376587, 30131949477, 30403802863,
  30674936745, 30945351123, 31215045997, 31484021367, 31752277232, 32019813593, 32286630450, 32552727802, 32818105650, 33082763994,
  33346702833, 33609922167, 33872421997, 34134202322, 34395263142, 34655604457, 34915226267, 35174128572, 35432311372, 35689774667,
  35946518457, 36202542741, 36457847520, 36712432793, 36966298561, 37219444823, 37471871579, 37723578829, 37974566573, 38224834811,
  38474383543, 38723212768, 38971322487, 39218712699, 39465383405, 39711334604, 39956566296, 40201078481, 40444871159, 40687944330,
  40930297994, 41171932151, 41412846801, 41653041943, 41892517578, 42131273706, 42369310326, 42606627439, 42843225044, 43079103142,
  43314261732, 43548700815, 43782420390, 44015420458, 44247701018, 44479262071, 44710103616, 44940225654, 45169628185, 45398311208,
  45626274724, 45853518733, 46080043235, 46305848231, 46530933720, 46755299703, 46978946179, 47201873149, 47424080613, 47645568571,
  47866337024, 48086385971, 48305715413, 48524325350, 48742215782, 48959386710, 49175838133, 49391570052, 49606582468, 49820875380,
  50034448789, 50247302695, 50459437098, 50670851999, 50881547398, 51091523295, 51300779690, 51509316584, 51717133976, 51924231867,
  52130610258, 52336269148, 52541208538, 52745428428, 52948928818, 53151709708, 53353771099, 53555112990, 53755735382, 53955638275,
  54154821668, 54353285562, 54551029957, 54748054853, 54944360250, 55139946148, 55334812547, 55528959447, 55722386847, 55915094748,
  56107083149, 56298352050, 56488901451, 56678731352, 56867841753, 57056232653, 57243904052, 57430855950, 57617088346, 57802601240,
  57987394632, 58171468521, 58354822907, 58537457789, 58719373167, 58900569040, 59081045408, 59260802271, 59439839628, 59618157478,
  59795755821, 59972634656, 60148793983, 60324233802, 60498954111, 60672954910, 60846236199, 61018797977, 61190640244, 61361762999,
  61532166241, 61701849970, 61870814185, 62039058886, 62206584073, 62373389744, 62539475900, 62704842540, 62869489664, 63033417271,
  63196625361, 63359113933, 63520882987, 63681932523, 63842262541, 64001873041, 64160764022, 64318935484, 64476387428, 64633119853,
  64789132759, 64944426146, 65099000015, 65252854365, 65405989197, 65558404511, 65710100307, 65861076586, 66011333348, 66160870593,
  66309688322, 66457786536, 66605165235, 66751824420, 66897764092, 67042984252, 67187484900, 67331266037, 67474327665, 67616669784,
  67758292396, 67899195501, 68039379101, 68178843197, 68317587790, 68455612882, 68592918474, 68729504567, 68865371163, 69000518263,
  69134945869, 69268653982, 69401642604, 69533911736, 69665461380, 69796291538, 69926402211, 70055793400, 70184465107, 70312417334,
  70439650082, 70566163352, 70691957146, 70817031465, 70941386310, 71065021682, 71187937583, 71310134013, 71431610973, 71552368464,
  71672406486, 71791725039, 71910324124, 72028203741, 72145363890, 72261804570, 72377525781, 72492527522, 72606809793, 72720372593,
  72833215920, 72945339773, 73056744151, 73167429053, 73277394476, 73386640419, 73495166879, 73602973855, 73710061344, 73816429343,
  73922077851, 74027006864, 74131216380, 74234706396, 74337476909, 74439527915, 74540859412, 74641471397, 74741363866, 74840536817,
  74938990246, 75036724149, 75133738524, 75230033367, 75325608675, 75420464444, 75514600671, 75608017354, 75700714489, 75792692073,
  75883950103, 75974488576, 76064307489, 76153406840, 76241786626, 76329446845, 76416387494, 76502608571, 76588110075, 76672892003,
  76756954354, 76840297127, 76922920320, 77004823932, 77086007963, 77166472412, 77246217279, 77325242563, 77403548265, 77481134385,
  77558000923, 77634147881, 77709575260, 77784283061, 77858271286, 77931539937, 78004089016, 78075918526, 78147028470, 78217418850,
  78287089670, 78356040934, 78424272646, 78491784810, 78558577430, 78624650511, 78690004059, 78754638078, 78818552574, 78881747553,
  78944223021, 79005978984, 79067015449, 79127332422, 79186929911, 79245807922, 79303966463, 79361405541, 79418125164, 79474125339,
  79529406074, 79583967378, 79637809258, 79690931722, 79743334778, 79795018435, 79845982700, 79896227582, 79945753088, 79994559226,
  80042646004, 80090013430, 80136661511, 80182590254, 80227799666, 80272289754, 80316060524, 80359111981, 80401444131, 80443056979,
  80483950530, 80524124787, 80563579753, 80602315431, 80640331822, 80677628927, 80714206746, 80750065279, 80785204523, 80819624474,
  80853325129, 80886306481, 80918568524, 80950111249, 80980934645, 81011038701, 81040423403, 81069088736, 81097034683, 81124261227,
  81150768349, 81176556030, 81201624249, 81225972986, 81249602219, 81272511926, 81294702085, 81316172674, 81336923670, 81356955051,
  81376266795, 81394858879, 81412731281, 81429883980, 81446316954, 81462030183, 81477023648, 81491297328, 81504851205, 81517685262,
  81529799481, 81541193847, 81551868344, 81561822958, 81571057676, 81579572487, 81587367380, 81594442345, 81600797374, 81606432460,
  81611347597, 81615542781, 81619018009, 81621773279, 81623808590, 81625123944, 81625719344, 81625594793, 81624750297, 81623185863,
  81620901500, 81617897218, 81614173029, 81609728946, 81604564983, 81598681157, 81592077485, 81584753987, 81576710683, 81567947595,
  81558464746, 81548262160, 81537339864, 81525697884, 81513336249, 81500254988, 81486454132, 81471933713, 81456693762, 81440734314,
  81424055403, 81406657064, 81388539334, 81369702249, 81350145847, 81329870166, 81308875244, 81287161120, 81264727834, 81241575426,
  81217703935, 81193113401, 81167803864, 81141775364, 81115027941, 81087561634, 81059376482, 81030472523, 81000849795, 80970508335,
  80939448179, 80907669363, 80875171921, 80841955885, 80808021287, 80773368158, 80737996525, 80701906415, 80665097853, 80627570861,
  80589325459, 80550361664, 80510679492, 80470278955, 80429160062, 80387322820, 80344767230, 80301493292, 80257501001, 80212790348,
  80167361319, 80121213897, 80074348059, 80026763778, 79978461020, 79929439746, 79879699912, 79829241467, 79778064352, 79726168504,
  79673553849, 79620220308, 79566167793, 79511396206, 79455905442, 79399695384, 79342765906, 79285116871, 79226748130, 79167659521,
  79107850870, 79047321988, 78986072672, 78924102700, 78861411835, 78797999856, 78733866562, 78669011767, 78603435304, 78537137020,
  78470116778, 78402374462, 78333909967, 78264723202, 78194814091, 78124182572, 78052828596, 77980752128, 77907953146, 77834431639,
  77760187610, 77685221073, 77609532052, 77533120584, 77455986715, 77378130502, 77299552012, 77220251320, 77140228511, 77059483679,
  76978016926, 76895828362, 76812918105, 76729286279, 76644933016, 76559858454, 76474062738, 76387546019, 76300308452, 76212350198,
  76123671423, 76034272297, 75944152994, 75853313693, 75761754575, 75669475829, 75576477657, 75482760263, 75388323852, 75293168629,
  75197294800, 75100702571, 75003392148, 74905363737, 74806617547, 74707153786, 74606972659, 74506074371, 74404459122, 74302127110,
  74199078529, 74095313571, 73990832424, 73885635270, 73779722287, 73673093649, 73565749524, 73457690074, 73348915455, 73239425817,
  73129221306, 73018302061, 72906668214, 72794319886, 72681257192, 72567480235, 72452989111, 72337783904, 72221864689, 72105231529,
  71987884475, 71869823567, 71751048833, 71631560287, 71511357930, 71390441750, 71268811721, 71146467801, 71023409932, 70899638039,
  70775152031, 70649951799, 70524037216, 70397408136, 70270064394, 70142005803, 70013232156, 69883743224, 69753538755, 69622618475,
  69490982082, 69358629252, 69225559632, 69091772842, 68957268475, 68822046092, 68686105226, 68549445376, 68412066008, 68273966553,
  68135146405, 67995604919, 67855341411, 67714355154, 67572645376, 67430211261, 67287051943, 67143166505, 66998553976, 66853213328,
  66707143471, 66560343252, 66412811448, 66264546764, 66115547825, 65965813171, 65815341252, 65664130416, 65512178902, 65359484829,
  65206046180, 65051860785, 64896926300, 64741240170, 64584804519, 64427621514, 64269693203, 64111021472, 63951608255, 63791455447,
  63630565627, 63468940013, 63306580432, 63143488673, 62979666488, 62815115592, 62649837662, 62483834339, 62317107225, 62149657839,
  61981487710, 61812598328, 61642991145, 61472667576, 61301628998, 61129876702, 60957411989, 60784236121, 60610350322, 60435755778,
  60260453586, 60084444854, 59907730651, 59730312007, 59552189913, 59373365319, 59193839135, 59013612232, 58832685386, 58651059387,
  58468734984, 58285712884, 58101993753, 57917578215, 57732467526, 57546663460, 57360166382, 57172976727, 56985094771, 56796520747,
  56607254960, 56417297551, 56226648615, 56035308933, 55843278499, 55650557263, 55457145124, 55263041934, 55068247494, 54872761558,
  54676583959, 54479714345, 54282152314, 54083897409, 53884949259, 53685307297, 53484970901, 53283939537, 53082212466, 52879789335,
  52676669433, 52472851836, 52268335558, 52063119550, 51857202698, 51650583982, 51443262151, 51235235886, 51026503796, 50817064417,
  50606916384, 50396058081, 50184487812, 49972203802, 49759204455, 49545487965, 49331052035, 49115894699, 48900013801, 48683406918,
  48466071844, 48248005926, 48029206805, 47809671568, 47589397487, 47368381633, 47146620941, 46924112245, 46700852219, 46476837364,
  46252064065, 46026528552, 45800226895, 45573155013, 45345308606, 45116683378, 44887274639, 44657077491, 44426086815, 44194297257,
  43961703210, 43728298805, 43494077882, 43259033980, 43023160307, 42786449805, 42548894917, 42310487670, 42071219635, 41831081884,
  41590064937, 41348158705, 41105352419, 40861634582, 40616992776, 40371413595, 40124882488, 39877383558, 39628899319, 39379410330,
  39128894747, 38877327659, 38624679370, 38371555432, 38117963769, 37863891000, 37609318142, 37354253136, 37098693102, 36842728734,
  36586185733, 36329144384, 36071601676, 35813554555, 35554999927, 35295934653, 35036355552, 34776259397, 34515637014, 34254490989,
  33992817955, 33730614494, 33467877140, 33204602372, 32940780429, 32676413882, 32411499051, 32146032210, 31880009551, 31613420752,
  31346268372, 31078548447, 30810256921, 30541389686, 30271942567, 30001911320, 29731291630, 29460072182, 29188255449, 28915836893,
  28642811896, 28369175757, 28094923695, 27820138616, 27544888898, 27268993202, 26992461141, 26715272436, 26437421587, 26158918381,
  25879741730, 25599885840, 25319439828, 25038302502, 24756467681, 24473929089, 24190680289, 23906714725, 23622025719, 23336623569,
  23050484113, 22763600229, 22475964601, 22187587783, 21898444096, 21608525749, 21317843451, 21026370264, 20734155381, 20441151943,
  20147331694, 19852685629, 19557204471, 19260878723, 18963719495, 18665695875, 18366797583, 18067014077, 17766334478, 17464770096,
  17162286918, 16858873088, 16554516417, 16249238647, 15943010627, 15635766975, 15327548240, 15018327948, 14708068985, 14396797211,
  14084452465, 13771070171, 13456575933, 13140990953, 12824286439, 12506441568, 12187440431, 11867258754, 11545871059, 11223258450,
  10899397292, 10574263085, 10247832105, 9920072042, 9590978858, 9260497223, 8928595308, 8595239555, 8260394230, 7924021138,
  7586080499, 7246528759, 6905320492, 6562406359, 6217744913, 5871264292, 5522902696, 5172593097, 4820261974, 4465828637,
  4109204660, 3750291482, 3388983543, 3025149748, 2658649133, 2289319594, 1916971547, 1541382470, 1162280703, 779334467,
  392123297, 0]

private def c170_m0 : List Nat :=
[0, 291345914, 582086288, 872221053, 1161750141, 1450673484, 1738991015, 2026702665, 2313808368, 2600308056,
  2886201661, 3171489118, 3456170359, 3740245318, 4023713928, 4306576123, 4588831838, 4870481006, 5151523563, 5431959442,
  5711788579, 5991010908, 6269626365, 6547634886, 6825036405, 7101830859, 7378018184, 7653598316, 7928571191, 8202936747,
  8476694920, 8749845647, 9022388865, 9294324512, 9565652525, 9836372843, 10106485404, 10375990146, 10644887007, 10913175927,
  11180856844, 11447929698, 11714394428, 11980250974, 12245499276, 12510139274, 12774170908, 13037594119, 13300408848, 13562615035,
  13824212622, 14085201551, 14345581763, 14605353201, 14864515806, 15123069522, 15381014290, 15638350054, 15895076757, 16151194342,
  16406702753, 16661601934, 16915891829, 17169572382, 17422643538, 17675105242, 17926957439, 18178200074, 18428833093, 18678856441,
  18928270065, 19177073911, 19425267926, 19672852056, 19919826248, 20166190450, 20411944609, 20657088673, 20901622590, 21145546308,
  21388859775, 21631562941, 21873655754, 22115138163, 22356010118, 22596271568, 22835922464, 23074962755, 23313392392, 23551211325,
  23788419505, 24025016883, 24261003411, 24496379039, 24731143720, 24965297405, 25198840047, 25431771597, 25664092009, 25895801234,
  26126899226, 26357385938, 26587261324, 26816525336, 27045177929, 27273219056, 27500648671, 27727466729, 27953673184, 28179267990,
  28404251102, 28628622475, 28852382064, 29075529824, 29298065710, 29519989678, 29741301684, 29962001683, 30182089631, 30401565484,
  30620429198, 30838680729, 31056320034, 31273347070, 31489761793, 31705564160, 31920754129, 32135331656, 32349296699, 32562649215,
  32775389162, 32987516498, 33199031180, 33409933167, 33620222417, 33829898889, 34038962541, 34247413332, 34455251221, 34662476167,
  34869088129, 35075087067, 35280472941, 35485245710, 35689405335, 35892951776, 36095884993, 36298204947, 36499911599, 36701004910,
  36901484842, 37101351356, 37300604413, 37499243976, 37697270007, 37894682468, 38091481322, 38287666533, 38483238063, 38678195876,
  38872539935, 39066270205, 39259386650, 39451889234, 39643777922, 39835052680, 40025713472, 40215760264, 40405193023, 40594011714,
  40782216304, 40969806760, 41156783049, 41343145139, 41528892997, 41714026592, 41898545892, 42082450865, 42265741481, 42448417709,
  42630479519, 42811926881, 42992759765, 43172978142, 43352581984, 43531571261, 43709945946, 43887706011, 44064851428, 44241382170,
  44417298210, 44592599523, 44767286082, 44941357861, 45114814835, 45287656979, 45459884269, 45631496680, 45802494189, 45972876772,
  46142644406, 46311797069, 46480334738, 46648257392, 46815565009, 46982257567, 47148335046, 47313797426, 47478644686, 47642876807,
  47806493770, 47969495556, 48131882146, 48293653522, 48454809666, 48615350561, 48775276189, 48934586534, 49093281580, 49251361310,
  49408825709, 49565674762, 49721908453, 49877526768, 50032529693, 50186917213, 50340689315, 50493845985, 50646387211, 50798312979,
  50949623277, 51100318093, 51250397414, 51399861229, 51548709527, 51696942297, 51844559527, 51991561207, 52137947326, 52283717874,
  52428872841, 52573412217, 52717335993, 52860644158, 53003336704, 53145413621, 53286874900, 53427720532, 53567950508, 53707564819,
  53846563456, 53984946410, 54122713673, 54259865236, 54396401090, 54532321227, 54667625637, 54802314312, 54936387243, 55069844421,
  55202685836, 55334911479, 55466521340, 55597515410, 55727893679, 55857656136, 55986802770, 56115333571, 56243248527, 56370547626,
  56497230856, 56623298205, 56748749659, 56873585204, 56997804826, 57121408510, 57244396240, 57366768000, 57488523773, 57609663541,
  57730187288, 57850094995, 57969386644, 58088062217, 58206121696, 58323565061, 58440392295, 58556603378, 58672198292, 58787177018,
  58901539538, 59015285833, 59128415885, 59240929676, 59352827189, 59464108406, 59574773310, 59684821884, 59794254113, 59903069980,
  60011269470, 60118852568, 60225819259, 60332169530, 60437903367, 60543020758, 60647521690, 60751406153, 60854674135, 60957325626,
  61059360617, 61160779100, 61261581066, 61361766509, 61461335422, 61560287799, 61658623636, 61756342929, 61853445675, 61949931871,
  62045801516, 62141054610, 62235691153, 62329711147, 62423114593, 62515901495, 62608071857, 62699625683, 62790562980, 62880883754,
  62970588013, 63059675766, 63148147022, 63236001791, 63323240085, 63409861917, 63495867300, 63581256248, 63666028776, 63750184900,
  63833724637, 63916648005, 63998955023, 64080645710, 64161720087, 64242178176, 64322019998, 64401245577, 64479854937, 64557848103,
  64635225101, 64711985957, 64788130698, 64863659352, 64938571949, 65012868517, 65086549087, 65159613690, 65232062358, 65303895124,
  65375112021, 65445713082, 65515698342, 65585067837, 65653821602, 65721959673, 65789482088, 65856388883, 65922680097, 65988355768,
  66053415935, 66117860637, 66181689913, 66244903804, 66307502349, 66369485589, 66430853565, 66491606318, 66551743888, 66611266317,
  66670173646, 66728465915, 66786143166, 66843205441, 66899652780, 66955485224, 67010702813, 67065305588, 67119293590, 67172666858,
  67225425431, 67277569348, 67329098648, 67380013368, 67430313546, 67479999219, 67529070422, 67577527190, 67625369557, 67672597557,
  67719211222, 67765210583, 67810595670, 67855366511, 67899523135, 67943065567, 67985993833, 68028307955, 68070007956, 68111093855,
  68151565670, 68191423418, 68230667113, 68269296767, 68307312391, 68344713992, 68381501576, 68417675147, 68453234704, 68488180246,
  68522511767, 68556229259, 68589332712, 68621822111, 68653697438, 68684958672, 68715605788, 68745638758, 68775057549, 68803862123,
  68832052440, 68859628453, 68886590112, 68912937361, 68938670138, 68963788377, 68988292006, 69012180945, 69035455110, 69058114408,
  69080158740, 69101587999, 69122402069, 69142600827, 69162184138, 69181151878, 69199503933, 69217240198, 69234360582, 69250865002,
  69266753384, 69282025660, 69296681773, 69310721673, 69324145317, 69336952671, 69349143707, 69360718406, 69371676755, 69382018749,
  69391744389, 69400853683, 69409346645, 69417223297, 69424483666, 69431127785, 69437155693, 69442567436, 69447363064, 69451542634,
  69455106208, 69458053855, 69460385648, 69462101665, 69463201988, 69463686706, 69463555909, 69462809695, 69461448163, 69459471418,
  69456879568, 69453672725, 69449851005, 69445414528, 69440363416, 69434697796, 69428417797, 69421523552, 69414015197, 69405892869,
  69397156708, 69387806861, 69377843473, 69367266691, 69356076666, 69344273549, 69331857493, 69318828655, 69305187191, 69290933259,
  69276067019, 69260588632, 69244498260, 69227796065, 69210482211, 69192556861, 69174020181, 69154872335, 69135113488, 69114743804,
  69093763449, 69072172588, 69049971385, 69027160004, 69003738608, 68979707359, 68955066419, 68929815949, 68903956108, 68877487054,
  68850408943, 68822721930, 68794426168, 68765521808, 68736009000, 68705887893, 68675158641, 68643821393, 68611876297, 68579323497,
  68546163132, 68512395340, 68478020254, 68443038003, 68407448716, 68371252516, 68334449522, 68297039848, 68259023603, 68220400892,
  68181171814, 68141336463, 68100894927, 68059847289, 68018193626, 67975934008, 67933068500, 67889597160, 67845520039, 67800837182,
  67755548629, 67709654412, 67663154557, 67616049080, 67568337990, 67520021287, 67471098964, 67421571005, 67371437384, 67320698066,
  67269353007, 67217402153, 67164845440, 67111682793, 67057914127, 67003539347, 66948558346, 66892971006, 66836777196, 66779976774,
  66722569584, 66664555457, 66605934212, 66546705653, 66486869570, 66426425738, 66365373917, 66303713852, 66241445272, 66178567888,
  66115081396, 66050985472, 65986279774, 65920963942, 65855037596, 65788500335, 65721351738, 65653591363, 65585218744, 65516233391,
  65446634790, 65376422401, 65305595658, 65234153966, 65162096702, 65089423212, 65016132810, 64942224777, 64867698358, 64792552761,
  64716787155, 64640400667, 64563392380, 64485761329, 64407506501, 64328626827, 64249121180, 64168988370, 64088227139, 64006836151,
  63924813987, 63842159133, 63758869965, 63674944729, 63590384885, 63505191874, 63419367482, 63332913643, 63245831726, 63158123080,
  63069789010, 62980830829, 62891249830, 62801047289, 62710224461, 62618782558, 62526722800, 62434046386, 62340754498, 62246848300,
  62152328908, 62057197395, 61961454867, 61865102468, 61768141211, 61670572065, 61572396090, 61473614299, 61374227714, 61274237478,
  61173644518, 61072449713, 60970653952, 60868258161, 60765263191, 60661669871, 60557479013, 60452691408, 60347307828, 60241329056,
  60134755855, 60027588938, 59919828999, 59811476741, 59702532849, 59592998050, 59482872987, 59372158190, 59260854230, 59148961658,
  59036481557, 58923413977, 58809759440, 58695518448, 58580691481, 58465278999, 58349281439, 58232699219, 58115532734, 57997782324,
  57879448340, 57760531113, 57641030952, 57520948143, 57400282949, 57279035576, 57157206242, 57034795143, 56911802451, 56788228315,
  56664072823, 56539336078, 56414018157, 56288119114, 56161638978, 56034577754, 55906935422, 55778711935, 55649907182, 55520521066,
  55390553463, 55260004224, 55128873173, 54997160106, 54864865309, 54731989467, 54598532196, 54464493170, 54329871945, 54194668047,
  54058881064, 53922510461, 53785555673, 53648016662, 53509892794, 53371183404, 53231887792, 53092005227, 52951534941, 52810476132,
  52668828064, 52526589862, 52383760615, 52240339375, 52096325260, 51951717243, 51806514257, 51660715303, 51514319232, 51367325189,
  51219732049, 51071538527, 50922743293, 50773344970, 50623342133, 50472733431, 50321517339, 50169692280, 50017256624, 49864208687,
  49710546862, 49556269350, 49401374293, 49245859773, 49089724011, 48932965065, 48775580622, 48617568620, 48458926854, 48299652912,
  48139744549, 47979199180, 47818014442, 47656187549, 47493715856, 47330596564, 47166826767, 47002403484, 46837323606, 46671583895,
  46505181018, 46338111525, 46170371840, 46001958269, 45832866949, 45663094015, 45492635301, 45321486476, 45149643038, 44977100300,
  44803853377, 44629897180, 44455226391, 44279835457, 44103718567, 43926869698, 43749282441, 43570950058, 43391865457, 43212021153,
  43031409230, 42850021296, 42667848426, 42484881126, 42301109183, 42116521612, 41931106533, 41744851016, 41557740889, 41369760454,
  41180892131, 40991115928, 40800407786, 40609311843, 40417826359, 40226011173, 40033893531, 39841379012, 39648465813, 39455147845,
  39261427533, 39067303018, 38872772420, 38677833838, 38482480965, 38286716252, 38090537738, 37893943442, 37696931362, 37499494952,
  37301627583, 37103336297, 36904628221, 36705482744, 36505893007, 36305875557, 36105423503, 35904539384, 35703244889, 35501504243,
  35299310302, 35096665558, 34893577438, 34690033737, 34486032025, 34281569834, 34076644686, 33871254061, 33665400514, 33459081495,
  33252289251, 33045021126, 32837279708, 32629062309, 32420376848, 32211209944, 32001542609, 31791382783, 31580727581, 31369667697,
  31158028827, 30945891254, 30733251963, 30520107899, 30306455963, 30092293014, 29877615867, 29662421293, 29446700113, 29230454912,
  29013682318, 28796378910, 28578541218, 28360165718, 28141242644, 27921774566, 27701757798, 27481188611, 27260063192, 27038371216,
  26816115238, 26593291289, 26369895310, 26145923188, 25921370743, 25696233727, 25470507820, 25244181703, 25017257844, 24789731700,
  24561598647, 24332853980, 24103492912, 23873598344, 23643238649, 23412232483, 23180589452, 22948289271, 22715326435, 22481710724,
  22247421044, 22012451594, 21776891486, 21540639519, 21303689506, 21066035164, 20827670048, 20588587595, 20348781120, 20108260912,
  19867002801, 19624999657, 19382244155, 19138746840, 18894482024, 18649441907, 18403637188, 18157040919, 17909702282, 17661574408,
  17412629030, 17162857132, 16912249424, 16660796397, 16408509149, 16155356756, 15901328923, 15646415095, 15390604378, 15133908068,
  14876292135, 14617744707, 14358253578, 14097840473, 13836476224, 13574095428, 13310738614, 13046379289, 12780980316, 12514567532,
  12247080753, 11978555378, 11708916985, 11438186748, 11166335846, 10893343426, 10619193546, 10343861898, 10067322968, 9789557822,
  9510542784, 9230253311, 8948665632, 8665747388, 8381494488, 8095851546, 7808786671, 7520266239, 7230254444, 6938713014,
  6645602083, 6350878004, 6054495249, 5756404367, 5456563785, 5154901499, 4851355553, 4545858739, 4238337331, 3928710403,
  3616889254, 3302774997, 2986261682, 2667217736, 2345501597, 2020950396, 1693373523, 1362547026, 1028197095, 689988370,
  347493223, 0]

private def c170_out : List Nat :=
[0, 287482479, 574364288, 860645396, 1146325771, 1431405383, 1715884201, 1999762194, 2283039332, 2565715584,
  2847790919, 3129265307, 3410138718, 3690411121, 3970082486, 4249152783, 4527621982, 4805490053, 5082756967, 5359422693,
  5635487202, 5910950465, 6185812452, 6460073133, 6733732479, 7006790461, 7279247050, 7551102217, 7822355934, 8093008171,
  8363058900, 8632508092, 8901355718, 9169601751, 9437246162, 9704288923, 9970730005, 10236569381, 10501807023, 10766442904,
  11030476995, 11293909270, 11556739700, 11818968259, 12080594919, 12341619653, 12602042435, 12861863237, 13121082033, 13379698796,
  13637713500, 13895126119, 14151936626, 14408144995, 14663751200, 14918755215, 15173157015, 15426956574, 15680153866, 15932748866,
  16184741549, 16436131889, 16686919862, 16937105443, 17186688607, 17435669329, 17684047585, 17931823351, 18178996602, 18425567314,
  18671535463, 18916901025, 19161663977, 19405824295, 19649381955, 19892336934, 20134689209, 20376438756, 20617585553, 20858129576,
  21098070803, 21337409212, 21576144779, 21814277482, 22051807299, 22288734208, 22525058187, 22760779213, 22995897265, 23230412321,
  23464324360, 23697633360, 23930339299, 24162442156, 24393941910, 24624838540, 24855132024, 25084822342, 25313909472, 25542393394,
  25770274087, 25997551531, 26224225705, 26450296588, 26675764160, 26900628400, 27124889289, 27348546805, 27571600929, 27794051640,
  28015898918, 28237142743, 28457783095, 28677819954, 28897253300, 29116083112, 29334309371, 29551932056, 29768951148, 29985366627,
  30201178472, 30416386664, 30630991183, 30844992009, 31058389122, 31271182502, 31483372130, 31694957985, 31905940048, 32116318300,
  32326092720, 32535263289, 32743829987, 32951792795, 33159151693, 33365906661, 33572057680, 33777604731, 33982547794, 34186886849,
  34390621878, 34593752861, 34796279779, 34998202613, 35199521344, 35400235953, 35600346421, 35799852729, 35998754859, 36197052791,
  36394746508, 36591835990, 36788321220, 36984202179, 37179478849, 37374151212, 37568219250, 37761682945, 37954542280, 38146797236,
  38338447797, 38529493945, 38719935663, 38909772934, 39099005741, 39287634067, 39475657896, 39663077211, 39849891996, 40036102235,
  40221707912, 40406709012, 40591105518, 40774897416, 40958084690, 41140667325, 41322645306, 41504018619, 41684787249, 41864951182,
  42044510404, 42223464901, 42401814660, 42579559667, 42756699909, 42933235373, 43109166046, 43284491916, 43459212970, 43633329197,
  43806840584, 43979747120, 44152048794, 44323745594, 44494837510, 44665324531, 44835206646, 45004483846, 45173156120, 45341223459,
  45508685853, 45675543294, 45841795772, 46007443278, 46172485805, 46336923343, 46500755886, 46663983425, 46826605953, 46988623462,
  47150035946, 47310843398, 47471045811, 47630643180, 47789635498, 47948022759, 48105804958, 48262982090, 48419554149, 48575521131,
  48730883031, 48885639844, 49039791566, 49193338193, 49346279722, 49498616148, 49650347468, 49801473679, 49951994778, 50101910762,
  50251221628, 50399927373, 50548027995, 50695523491, 50842413860, 50988699099, 51134379206, 51279454179, 51423924017, 51567788718,
  51711048280, 51853702702, 51995751982, 52137196118, 52278035109, 52418268954, 52557897651, 52696921199, 52835339596, 52973152841,
  53110360932, 53246963867, 53382961645, 53518354263, 53653141720, 53787324013, 53920901140, 54053873098, 54186239885, 54318001497,
  54449157931, 54579709184, 54709655252, 54838996130, 54967731814, 55095862299, 55223387579, 55350307649, 55476622502, 55602332131,
  55727436529, 55851935687, 55975829597, 56099118250, 56221801635, 56343879741, 56465352556, 56586220068, 56706482264, 56826139131,
  56945190654, 57063636819, 57181477611, 57298713015, 57415343016, 57531367598, 57646786744, 57761600439, 57875808667, 57989411412,
  58102408657, 58214800386, 58326586583, 58437767232, 58548342317, 58658311823, 58767675733, 58876434033, 58984586707, 59092133741,
  59199075121, 59305410832, 59411140861, 59516265194, 59620783819, 59724696724, 59828003896, 59930705325, 60032800999, 60134290909,
  60235175045, 60335453398, 60435125959, 60534192721, 60632653677, 60730508820, 60827758145, 60924401646, 61020439319, 61115871161,
  61210697169, 61304917340, 61398531673, 61491540168, 61583942825, 61675739645, 61766930629, 61857515780, 61947495102, 62036868599,
  62125636275, 62213798136, 62301354189, 62388304442, 62474648902, 62560387579, 62645520482, 62730047622, 62813969010, 62897284659,
  62979994581, 63062098791, 63143597303, 63224490132, 63304777295, 63384458808, 63463534689, 63542004956, 63619869629, 63697128727,
  63773782271, 63849830282, 63925272782, 64000109793, 64074341339, 64147967444, 64220988132, 64293403428, 64365213358, 64436417948,
  64507017225, 64577011217, 64646399952, 64715183458, 64783361765, 64850934902, 64917902898, 64984265785, 65050023593, 65115176353,
  65179724096, 65243666854, 65307004659, 65369737544, 65431865540, 65493388681, 65554306999, 65614620526, 65674329295, 65733433340,
  65791932692, 65849827385, 65907117451, 65963802922, 66019883831, 66075360209, 66130232088, 66184499500, 66238162475, 66291221044,
  66343675236, 66395525082, 66446770609, 66497411847, 66547448822, 66596881561, 66645710090, 66693934434, 66741554617, 66788570662,
  66834982591, 66880790425, 66925994183, 66970593884, 67014589544, 67057981178, 67100768801, 67142952425, 67184532060, 67225507715,
  67265879397, 67305647112, 67344810862, 67383370648, 67421326469, 67458678321, 67495426197, 67531570089, 67567109986, 67602045874,
  67636377735, 67670105549, 67703229293, 67735748941, 67767664462, 67798975823, 67829682987, 67859785912, 67889284553, 67918178860,
  67946468779, 67974154251, 68001235212, 68027711594, 68053583322, 68078850316, 68103512491, 68127569755, 68151022009, 68173869147,
  68196111057, 68217747618, 68238778701, 68259204168, 68279023872, 68298237674, 68316845446, 68334847069, 68352242438, 68369031454,
  68385214029, 68400790081, 68415759537, 68430122331, 68443878406, 68457027711, 68469570204, 68481505849, 68492834618, 68503556489,
  68513671447, 68523179484, 68532080598, 68540374793, 68548062080, 68555142475, 68561616000, 68567482683, 68572742558, 68577395664,
  68581442046, 68584881755, 68587714846, 68589941379, 68591561419, 68592575035, 68592982302, 68592783297, 68591978102, 68590566802,
  68588549488, 68585926253, 68582697194, 68578862412, 68574422011, 68569376098, 68563724783, 68557468180, 68550606405, 68543139576,
  68535067814, 68526391246, 68517109997, 68507224196, 68496733972, 68485639457, 68473940785, 68461638092, 68448731514, 68435221190,
  68421107259, 68406389861, 68391069138, 68375145233, 68358618288, 68341488447, 68323755853, 68305420651, 68286482985, 68266943000,
  68246800839, 68226056647, 68204710567, 68182762742, 68160213314, 68137062424, 68113310214, 68088956822, 68064002387, 68038447046,
  68012290933, 67985534183, 67958176927, 67930219295, 67901661414, 67872503414, 67842745426, 67812387578, 67781429996, 67749872803,
  67717716117, 67684960054, 67651604725, 67617650238, 67583096699, 67547944211, 67512192870, 67475842769, 67438893996, 67401346634,
  67363200759, 67324456444, 67285113755, 67245172754, 67204633495, 67163496027, 67121760392, 67079426627, 67036494762, 66992964819,
  66948836816, 66904110764, 66858786666, 66812864517, 66766344304, 66719226005, 66671509591, 66623195024, 66574282256, 66524771230,
  66474661880, 66423954130, 66372647894, 66320743076, 66268239569, 66215137255, 66161436006, 66107135682, 66052236130, 65996737186,
  65940638672, 65883940398, 65826642159, 65768743739, 65710244905, 65651145411, 65591444996, 65531143382, 65470240276, 65408735368,
  65346628331, 65283918820, 65220606472, 65156690904, 65092171715, 65027048483, 64961320764, 64894988095, 64828049987, 64760505930,
  64692355388, 64623597800, 64554232577, 64484259104, 64413676735, 64342484795, 64270682576, 64198269338, 64125244305, 64051606663,
  63977355560, 63902490102, 63827009350, 63750912318, 63674197971, 63596865220, 63518912916, 63440339848, 63361144736, 63281326224,
  63200882871, 63119813142, 63038115393, 62955787847, 62872831929, 62789249043, 62705040937, 62620209511, 62534756096, 62448682006,
  62361988511, 62274676887, 62186748393, 62098204269, 62009045737, 61919273974, 61828890164, 61737895473, 61646291049, 61554078022,
  61461257475, 61367830447, 61273798011, 61179161277, 61083921227, 60988078797, 60891635014, 60794590859, 60696947322, 60598705515,
  60499866332, 60400430621, 60300399239, 60199773083, 60098552970, 59996739701, 59894334056, 59791336797, 59687748665, 59583570413,
  59478802774, 59373446432, 59267502050, 59160970303, 59053851846, 58946147377, 58837857512, 58728982750, 58619523635, 58509480690,
  58398854969, 58287646494, 58175855760, 58063483240, 57950529388, 57836994635, 57722879393, 57608184052, 57492908980, 57377054490,
  57260620907, 57143608536, 57026017659, 56907848536, 56789101405, 56669776445, 56549873849, 56429393788, 56308336408, 56186701834,
  56064490128, 55941701368, 55818335607, 55694392874, 55569873174, 55444776487, 55319102769, 55192851950, 55066023894, 54938618480,
  54810635562, 54682074967, 54552936495, 54423219920, 54292925504, 54162053910, 54030604730, 53898577616, 53765972101, 53632787690,
  53499023948, 53364680318, 53229756213, 53094251573, 52958165743, 52821498035, 52684247730, 52546414073, 52407996276, 52268993516,
  52129405036, 51989229940, 51848467297, 51707116137, 51565175559, 51422644515, 51279521918, 51135806749, 50991497839, 50846594313,
  50701095026, 50554998674, 50408303907, 50261009328, 50113113494, 49964615034, 49815512404, 49665804008, 49515488198, 49364563271,
  49213027600, 49060879369, 48908116702, 48754737662, 48600740451, 48446123110, 48290883308, 48135018964, 47978527856, 47821407555,
  47663655798, 47505269982, 47346247728, 47186586232, 47026282831, 46865334710, 46703738946, 46541492540, 46378592368, 46215035174,
  46050817610, 45885936208, 45720387376, 45554167404, 45387272413, 45219698522, 45051441549, 44882497147, 44712860798, 44542527799,
  44371493251, 44199752047, 44027298856, 43854128109, 43680233979, 43505610429, 43330251033, 43154149040, 42977297342, 42799688440,
  42621314403, 42442166824, 42262236764, 42081514715, 41899990449, 41717652966, 41534490373, 41350489725, 41165636837, 40979915996,
  40793309609, 40605797670, 40417356106, 40228526741, 40039307835, 39849759227, 39659908163, 39469660222, 39279013601, 39087962211,
  38896508477, 38704650540, 38512386520, 38319714516, 38126628221, 37933130086, 37739218150, 37544890432, 37350144930, 37154975098,
  36959374307, 36763349599, 36566908101, 36370029202, 36172706043, 35974955171, 35776769695, 35578152154, 35379124237, 35179650169,
  34979722806, 34779344640, 34578523098, 34377245975, 34175510841, 33973315228, 33770656658, 33567532611, 33363945642, 33159893201,
  32955367535, 32750365988, 32544891148, 32338940327, 32132521444, 31925621118, 31718220361, 31510327113, 31301938489, 31093145183,
  30883772891, 30673901896, 30463529183, 30252651697, 30041266339, 29829369968, 29616959399, 29404031403, 29190576801, 28976598178,
  28762092162, 28547055332, 28331484218, 28115375296, 27898718800, 27681517300, 27463767110, 27245464501, 27026605660, 26807180262,
  26587190862, 26366633491, 26145504090, 25923798546, 25701512679, 25478642241, 25255182912, 25031123373, 24806466092, 24581206526,
  24355340051, 24128861962, 23901767472, 23674139482, 23446046365, 23217306777, 22987930324, 22757896721, 22527200463, 22295851330,
  22063828228, 21831125356, 21597831826, 21363846437, 21129163002, 20893775238, 20657676700, 20420860825, 20183320928, 19945067298,
  19706075765, 19466339199, 19225850275, 18984619538, 18742621300, 18499847761, 18256309620, 18011979929, 17766907870, 17521046574,
  17274367774, 17026862454, 16778521324, 16529334875, 16279314205, 16028428390, 15776667135, 15524019885, 15270475746, 15016046014,
  14760696659, 14504415809, 14247191258, 13989044731, 13729947060, 13469832842, 13208742606, 12946649859, 12683517464, 12419371258,
  12154151057, 11887892260, 11620520445, 11352056786, 11082472462, 10811746620, 10539863317, 10266798247, 9992525895, 9717027326,
  9440278866, 9162255971, 8882934870, 8602283204, 8320296882, 8036920518, 7752122221, 7465868367, 7178123150, 6888848298,
  6598003945, 6305546444, 6011430267, 5715605963, 5418031959, 5118636251, 4817356883, 4514126647, 4208871817, 3901511467,
  3591956896, 3280109217, 2965862480, 2649085112, 2329635551, 2007350928, 1682040633, 1353480714, 1021397361, 685455214,
  345226645, 0]

private def c171_out : List Nat :=
[0, 284371755, 568147779, 851328059, 1133912583, 1415901338, 1697294313, 1978091496, 2258292874, 2537898436,
  2816908169, 3095322062, 3373140103, 3650362279, 3926988579, 4203018991, 4478453504, 4753292105, 5027534783, 5301181526,
  5574232323, 5846687161, 6118546030, 6389808918, 6660475813, 6930546704, 7200021580, 7468900429, 7737183240, 8004870002,
  8271960703, 8538455333, 8804353880, 9069656333, 9334362682, 9598472915, 9861987021, 10124904990, 10387226811, 10648952473,
  10910081966, 11170615278, 11430552400, 11689893321, 11948638030, 12206786517, 12464338772, 12721294784, 12977654544, 13233418041,
  13488585265, 13743156206, 13997130854, 14250509199, 14503291231, 14755476941, 15007066319, 15258059355, 15508456040, 15758256364,
  16007460318, 16256067892, 16504079077, 16751493864, 16998312244, 17244534207, 17490159745, 17735188848, 17979621507, 18223457714,
  18466697460, 18709340736, 18951387533, 19192837843, 19433691657, 19673948966, 19913609763, 20152674038, 20391141784, 20629012992,
  20866287653, 21102965760, 21339047304, 21574532278, 21809420673, 22043712481, 22277407694, 22510506305, 22743008305, 22974913686,
  23206222441, 23436934562, 23667050041, 23896568870, 24125491041, 24353816547, 24581545380, 24808677532, 25035212996, 25261151764,
  25486493828, 25711239180, 25935387813, 26158939719, 26381894890, 26604253318, 26826014995, 27047179914, 27267748066, 27487719444,
  27707094040, 27925871845, 28144052852, 28361637052, 28578624438, 28795015001, 29010808733, 29226005625, 29440605669, 29654608857,
  29868015181, 30080824632, 30293037201, 30504652880, 30715671661, 30926093534, 31135918492, 31345146525, 31553777625, 31761811783,
  31969248990, 32176089238, 32382332518, 32587978821, 32793028138, 32997480461, 33201335780, 33404594087, 33607255373, 33809319629,
  34010786846, 34211657015, 34411930128, 34611606176, 34810685150, 35009167041, 35207051841, 35404339540, 35601030131, 35797123604,
  35992619951, 36187519164, 36381821233, 36575526151, 36768633909, 36961144499, 37153057913, 37344374142, 37535093179, 37725215015,
  37914739642, 38103667053, 38291997240, 38479730195, 38666865911, 38853404380, 39039345594, 39224689547, 39409436231, 39593585640,
  39777137766, 39960092603, 40142450144, 40324210383, 40505373313, 40685938928, 40865907221, 41045278187, 41224051820, 41402228114,
  41579807064, 41756788664, 41933172909, 42108959795, 42284149316, 42458741467, 42632736244, 42806133642, 42978933657, 43151136285,
  43322741523, 43493749366, 43664159811, 43833972854, 44003188493, 44171806724, 44339827544, 44507250951, 44674076942, 44840305515,
  45005936668, 45170970398, 45335406704, 45499245585, 45662487039, 45825131064, 45987177660, 46148626826, 46309478561, 46469732864,
  46629389735, 46788449174, 46946911180, 47104775754, 47262042896, 47418712606, 47574784885, 47730259734, 47885137153, 48039417144,
  48193099707, 48346184844, 48498672556, 48650562844, 48801855710, 48952551156, 49102649183, 49252149793, 49401052988, 49549358770,
  49697067141, 49844178104, 49990691660, 50136607811, 50281926560, 50426647909, 50570771860, 50714298416, 50857227578, 50999559349,
  51141293731, 51282430726, 51422970336, 51562912563, 51702257409, 51841004875, 51979154963, 52116707675, 52253663012, 52390020975,
  52525781565, 52660944782, 52795510627, 52929479101, 53062850203, 53195623933, 53327800290, 53459379273, 53590360881, 53720745112,
  53850531964, 53979721434, 54108313519, 54236308216, 54363705520, 54490505426, 54616707929, 54742313023, 54867320701, 54991730956,
  55115543779, 55238759161, 55361377092, 55483397562, 55604820559, 55725646071, 55845874086, 55965504590, 56084537571, 56202973014,
  56320810906, 56438051232, 56554693977, 56670739127, 56786186666, 56901036579, 57015288851, 57128943467, 57242000411, 57354459669,
  57466321225, 57577585063, 57688251169, 57798319528, 57907790126, 58016662948, 58124937980, 58232615209, 58339694620, 58446176201,
  58552059939, 58657345821, 58762033836, 58866123972, 58969616218, 59072510564, 59174806999, 59276505514, 59377606100, 59478108749,
  59578013453, 59677320205, 59776028998, 59874139826, 59971652683, 60068567565, 60164884468, 60260603389, 60355724325, 60450247274,
  60544172234, 60637499205, 60730228187, 60822359181, 60913892189, 61004827213, 61095164256, 61184903322, 61274044415, 61362587540,
  61450532704, 61537879913, 61624629175, 61710780498, 61796333891, 61881289363, 61965646925, 62049406588, 62132568364, 62215132266,
  62297098306, 62378466499, 62459236859, 62539409402, 62618984143, 62697961099, 62776340288, 62854121727, 62931305435, 63007891431,
  63083879735, 63159270367, 63234063348, 63308258699, 63381856442, 63454856600, 63527259196, 63599064253, 63670271796, 63740881849,
  63810894437, 63880309586, 63949127321, 64017347668, 64084970654, 64151996306, 64218424651, 64284255716, 64349489528, 64414126116,
  64478165507, 64541607730, 64604452812, 64666700782, 64728351668, 64789405498, 64849862301, 64909722104, 64968984935, 65027650822,
  65085719792, 65143191872, 65200067090, 65256345472, 65312027044, 65367111832, 65421599861, 65475491155, 65528785739, 65581483636,
  65633584869, 65685089460, 65735997430, 65786308799, 65836023586, 65885141810, 65933663488, 65981588636, 66028917269, 66075649401,
  66121785044, 66167324209, 66212266905, 66256613140, 66300362921, 66343516251, 66386073134, 66428033571, 66469397560, 66510165098,
  66550336180, 66589910798, 66628888942, 66667270600, 66705055756, 66742244393, 66778836491, 66814832026, 66850230971, 66885033297,
  66919238971, 66952847957, 66985860214, 67018275699, 67050094365, 67081316159, 67111941025, 67141968903, 67171399728, 67200233430,
  67228469934, 67256109159, 67283151019, 67309595423, 67335442272, 67360691461, 67385342879, 67409396407, 67432851919, 67455709280,
  67477968346, 67499628964, 67520690991, 67541154291, 67561018738, 67580284216, 67598950620, 67617017855, 67634485833, 67651354473,
  67667623702, 67683293455, 67698363674, 67712834309, 67726705315, 67739976656, 67752648302, 67764720230, 67776192423, 67787064870,
  67797337566, 67807010513, 67816083718, 67824557194, 67832430960, 67839705039, 67846379460, 67852454258, 67857929473, 67862805151,
  67867081342, 67870758101, 67873835486, 67876313561, 67878192393, 67879472054, 67880152618, 67880234165, 67879716778, 67878600542,
  67876885547, 67874571886, 67871659655, 67868148952, 67864039880, 67859332544, 67854027052, 67848123513, 67841622038, 67834522745,
  67826825750, 67818531171, 67809639129, 67800149746, 67790063146, 67779379454, 67768098796, 67756221300, 67743747095, 67730676311,
  67717009078, 67702745528, 67687885793, 67672430004, 67656378295, 67639730798, 67622487646, 67604648971, 67586214906, 67567185583,
  67547561133, 67527341687, 67506527375, 67485118326, 67463114669, 67440516530, 67417324036, 67393537310, 67369156475, 67344181652,
  67318612959, 67292450514, 67265694431, 67238344826, 67210401818, 67181865522, 67152736051, 67123013513, 67092698014, 67061789656,
  67030288538, 66998194753, 66965508394, 66932229550, 66898358305, 66863894738, 66828838923, 66793190929, 66756950819, 66720118653,
  66682694483, 66644678357, 66606070315, 66566870394, 66527078622, 66486695022, 66445719611, 66404152398, 66361993387, 66319242575,
  66275899952, 66231965499, 66187439191, 66142320992, 66096610860, 66050308743, 66003414580, 65955928302, 65907849829, 65859179072,
  65809915933, 65760060302, 65709612060, 65658571076, 65606937210, 65554710308, 65501890206, 65448476727, 65394469680, 65339868864,
  65284674062, 65228885045, 65172501569, 65115523377, 65057950194, 64999781733, 64941017688, 64881657739, 64821701548, 64761148758,
  64699998996, 64638251869, 64575906965, 64512963851, 64449422075, 64385281162, 64320540616, 64255199916, 64189258517, 64122715849,
  64055571315, 63987824291, 63919474124, 63850520130, 63780961595, 63710797771, 63640027875, 63568651087, 63496666548, 63424073359,
  63350870576, 63277057209, 63202632219, 63127594512, 63051942937, 62975676280, 62898793260, 62821292520, 62743172619, 62664432023,
  62585069090, 62505082048, 62424472288, 62343241185, 62261390094, 62178920712, 62095834887, 62012133903, 61927819025, 61842891477,
  61757352488, 61671203271, 61584445019, 61497078908, 61409106070, 61320527644, 61231344753, 61141558499, 61051169968, 60960180201,
  60868590193, 60776400975, 60683613615, 60590229052, 60496248180, 60401671986, 60306501409, 60210737399, 60114381026, 60017433145,
  59919894565, 59821766103, 59723048617, 59623742887, 59523849674, 59423369721, 59322303752, 59220652472, 59118416596, 59015596821,
  58912193795, 58808208145, 58703640510, 58598491511, 58492761810, 58386451988, 58279562510, 58172093887, 58064046608, 57955421690,
  57846219126, 57736439378, 57626082886, 57515150072, 57403641336, 57291557057, 57178897594, 57065663285, 56951854412, 56837471271,
  56722514136, 56606983259, 56490878871, 56374201181, 56256950339, 56139126510, 56020729836, 55901760437, 55782218408, 55662103786,
  55541416620, 55420156938, 55298324742, 55175920011, 55052942699, 54929392737, 54805270029, 54680574415, 54555305749, 54429463861,
  54303048554, 54176059604, 54048496761, 53920360261, 53791650739, 53662367766, 53532510970, 53402079865, 53271073934, 53139492720,
  53007335646, 52874602105, 52741292013, 52607404696, 52472939448, 52337895530, 52202272169, 52066068558, 51929283857, 51791917290,
  51653967945, 51515434872, 51376317086, 51236613668, 51096323554, 50955445642, 50813978897, 50671922134, 50529274462, 50386034721,
  50242201593, 50097773715, 49952749676, 49807128020, 49660907363, 49514086149, 49366662770, 49218635567, 49070002825, 48920762907,
  48770913986, 48620454175, 48469381529, 48317694239, 48165390338, 48012467487, 47858923598, 47704756440, 47549963578, 47394542742,
  47238491325, 47081806940, 46924486779, 46766528176, 46607928311, 46448684258, 46288793016, 46128251458, 45967056327, 45805204275,
  45642691834, 45479515412, 45315671302, 45151155626, 44985964507, 44820093766, 44653539062, 44486295882, 44318359532, 44149725119,
  43980387548, 43810341497, 43639581409, 43468101471, 43295895661, 43122957570, 42949280465, 42774857259, 42599680475, 42423742208,
  42247034078, 42069547178, 41891272033, 41712198453, 41532315480, 41351611269, 41170072928, 40987686331, 40804435834, 40620303923,
  40435270686, 40249312165, 40062967575, 39876235184, 39689113252, 39501661618, 39313907528, 39125756560, 38937206912, 38748252495,
  38558895735, 38369134772, 38178967725, 37988392695, 37797403373, 37606002211, 37414187249, 37221956504, 37029307975, 36836235117,
  36642731299, 36448803565, 36254459041, 36059677115, 35864450930, 35668797032, 35472708530, 35276187962, 35079257019, 34881879925,
  34684049536, 34485768344, 34287043776, 34087863627, 33888225467, 33688126828, 33487565232, 33286538159, 33085048163, 32883092696,
  32680664004, 32477759431, 32274381565, 32070527717, 31866205808, 31661402455, 31456098672, 31250302397, 31044010747, 30837314414,
  30630039095, 30422265074, 30213989335, 30005208822, 29795920438, 29586121041, 29375807446, 29164976424, 28953618796, 28741737146,
  28529328103, 28316388247, 28102914106, 27888902157, 27674342635, 27459238108, 27243584891, 27027379255, 26810617388, 26593288963,
  26375396536, 26156936139, 25937903711, 25718295140, 25498106246, 25277332782, 25055970427, 24834007861, 24611447554, 24388284961,
  24164515460, 23940134345, 23715136829, 23489605813, 23263609670, 23036967055, 22809687576, 22581750947, 22353151662, 22123899502,
  21893973373, 21663367475, 21432170918, 21200282503, 20967696042, 20734405252, 20500403688, 20265684787, 20030241863, 19794085207,
  19557190647, 19319551054, 19081159103, 18842025340, 18602124076, 18361447511, 18120006343, 17877773625, 17634798540, 17391034217,
  17146452391, 16901044044, 16654799887, 16407710412, 16159786716, 15910997874, 15661333592, 15410783316, 15159336150, 14907003391,
  14653751009, 14399567132, 14144439555, 13888390002, 13631389304, 13373372060, 13114378798, 12854383025, 12593347604, 12331298372,
  12068175144, 11804013320, 11538738478, 11272371792, 11004884442, 10736255573, 10466469244, 10195501147, 9923325769, 9649924174,
  9375272687, 9099346765, 8822122638, 8543567945, 8263678597, 7982399206, 7699697882, 7415541001, 7129892757, 6842714878,
  6553967499, 6263606972, 5971587769, 5677860438, 5382383407, 5085084673, 4785902278, 4484769016, 4181611159, 3876347783,
  3568890186, 3259139481, 2946989717, 2632309323, 2314956736, 1994769086, 1671555765, 1345092819, 1015106440, 681261267,
  343129672, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 951 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 821 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117628263 118540110 1000000 tailC_130_1024 821 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 743414180220 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    743414180220 * 911847 ^ 300 ≤ 1 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 951, (runPrimalTours 951 130 1024 300 (gsInitList180 951)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 951) (b := 130) (epsP := 1024) (s_sub_b := 821) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117628263) (bp := 118540110) (p := 911847) (q := 1000000)
    (D := 1000000000) (A := 743414180220) (B := 1) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 951 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 781) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 951 170 44000 5 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 781) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 951 170 44000 19 u130 = c170_out := by
  have ha0 : runPrimalTours 951 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 951 170 44000 19 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 951 170 44000 t u130) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 951 170 44000 14 5 u130).trans
        ((congrArg (runPrimalTours 951 170 44000 5) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 951 171 44000 8 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 780) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 951 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 951 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 283075479 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 951 W14_D_FIN W14_EPS_172 (runCone 951 w14OuterCone c171_out) = 283075479 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 283075479 D24 (46115566 * 46115566) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 951 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 951 951 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 951 951 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 951, (gsSchedUQ24_180 951 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 951 w14OuterStages = (runPrimalTours 951 171 W14_EPS_172 8 (runPrimalTours 951 170 W14_EPS_172 19 (runPrimalTours 951 130 W14_EPS_PRE 300 (gsInitList180 951)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 951 w14OuterStages = (runPrimalTours 951 171 44000 8 (runPrimalTours 951 170 44000 19 (runPrimalTours 951 130 1024 300 (gsInitList180 951)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 951, (runPrimalTours 951 170 44000 19 (runPrimalTours 951 130 1024 300 (gsInitList180 951))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 951 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 951) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 951) (le_refl 951)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 951) (le_refl 951)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 283075479 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 951 W14_D_FIN W14_EPS_172
            (runCone 951 w14OuterCone (gsSchedUQ24_180 951 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 951 W14_D_FIN W14_EPS_172 (runCone 951 w14OuterCone c171_out) := hmono_n
      _ = 283075479 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((283075479 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((46115566 * 46115566 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
