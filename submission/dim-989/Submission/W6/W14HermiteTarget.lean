import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 989` Hermite Multiplier (`gamma = 65157653 / 10000 = 6515.765300`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x22 -> 171x5` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `294674317` (`gamma_exact = 6515.759075 <= 6515.765300`).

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
def W14_GAMMA_NUM : Nat := 65157653
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 22 W14_EPS_172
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
[0, 2495577344, 4986102912, 7471576704, 9951998720, 12427368960, 14897687424, 17362954112, 19823169024, 22278332160,
  24728443520, 27173503104, 29613510912, 32048466944, 34478371200, 36903223680, 39323024384, 41737773312, 44147470464, 46552115840,
  48951709440, 51346251264, 53735741312, 56120179584, 58499566080, 60873900800, 63243183744, 65607414912, 67966594304, 70320721920,
  72669797760, 75013821824, 77352794112, 79686714624, 82015583360, 84339400320, 86658165504, 88971878912, 91280540544, 93584150400,
  95882708480, 98176214784, 100464669312, 102748072064, 105026423040, 107299722240, 109567969664, 111831165312, 114089309184, 116342401280,
  118590441600, 120833430144, 123071366912, 125304251904, 127532085120, 129754866560, 131972596224, 134185274112, 136392900224, 138595474560,
  140792997120, 142985467904, 145172886912, 147355254144, 149532569600, 151704833280, 153872045184, 156034205312, 158191313664, 160343370240,
  162490375040, 164632328064, 166769229312, 168901078784, 171027876480, 173149622400, 175266316544, 177377958912, 179484549504, 181586088320,
  183682575360, 185774010624, 187860394112, 189941725824, 192018005760, 194089233920, 196155410304, 198216534912, 200272607744, 202323628800,
  204369598080, 206410515584, 208446381312, 210477195264, 212502957440, 214523667840, 216539326464, 218549933312, 220555488384, 222555991680,
  224551443200, 226541842944, 228527190912, 230507487104, 232482731520, 234452924160, 236418065024, 238378154112, 240333191424, 242283176960,
  244228110720, 246167992704, 248102822912, 250032601344, 251957328000, 253877002880, 255791625984, 257701197312, 259605716864, 261505184640,
  263399600640, 265288964864, 267173277312, 269052537984, 270926746880, 272795904000, 274660009344, 276519062912, 278373064704, 280222014720,
  282065912960, 283904759424, 285738554112, 287567297024, 289390988160, 291209627520, 293023215104, 294831750912, 296635234944, 298433667200,
  300227047680, 302015376384, 303798653312, 305576878464, 307350051840, 309118173440, 310881243264, 312639261312, 314392227584, 316140142080,
  317883004800, 319620815744, 321353574912, 323081282304, 324803937920, 326521541760, 328234093824, 329941594112, 331644042624, 333341439360,
  335033784320, 336721077504, 338403318912, 340080508544, 341752646400, 343419732480, 345081766784, 346738749312, 348390680064, 350037559040,
  351679386240, 353316161664, 354947885312, 356574557184, 358196177280, 359812745600, 361424262144, 363030726912, 364632139904, 366228501120,
  367819810560, 369406068224, 370987274112, 372563428224, 374134530560, 375700581120, 377261579904, 378817526912, 380368422144, 381914265600,
  383455057280, 384990797184, 386521485312, 388047121664, 389567706240, 391083239040, 392593720064, 394099149312, 395599526784, 397094852480,
  398585126400, 400070348544, 401550518912, 403025637504, 404495704320, 405960719360, 407420682624, 408875594112, 410325453824, 411770261760,
  413210017920, 414644722304, 416074374912, 417498975744, 418918524800, 420333022080, 421742467584, 423146861312, 424546203264, 425940493440,
  427329731840, 428713918464, 430093053312, 431467136384, 432836167680, 434200147200, 435559074944, 436912950912, 438261775104, 439605547520,
  440944268160, 442277937024, 443606554112, 444930119424, 446248632960, 447562094720, 448870504704, 450173862912, 451472169344, 452765424000,
  454053626880, 455336777984, 456614877312, 457887924864, 459155920640, 460418864640, 461676756864, 462929597312, 464177385984, 465420122880,
  466657808000, 467890441344, 469118022912, 470340552704, 471558030720, 472770456960, 473977831424, 475180154112, 476377425024, 477569644160,
  478756811520, 479938927104, 481115990912, 482288002944, 483454963200, 484616871680, 485773728384, 486925533312, 488072286464, 489213987840,
  490350637440, 491482235264, 492608781312, 493730275584, 494846718080, 495958108800, 497064447744, 498165734912, 499261970304, 500353153920,
  501439285760, 502520365824, 503596394112, 504667370624, 505733295360, 506794168320, 507849989504, 508900758912, 509946476544, 510987142400,
  512022756480, 513053318784, 514078829312, 515099288064, 516114695040, 517125050240, 518130353664, 519130605312, 520125805184, 521115953280,
  522101049600, 523081094144, 524056086912, 525026027904, 525990917120, 526950754560, 527905540224, 528855274112, 529799956224, 530739586560,
  531674165120, 532603691904, 533528166912, 534447590144, 535361961600, 536271281280, 537175549184, 538074765312, 538968929664, 539858042240,
  540742103040, 541621112064, 542495069312, 543363974784, 544227828480, 545086630400, 545940380544, 546789078912, 547632725504, 548471320320,
  549304863360, 550133354624, 550956794112, 551775181824, 552588517760, 553396801920, 554200034304, 554998214912, 555791343744, 556579420800,
  557362446080, 558140419584, 558913341312, 559681211264, 560444029440, 561201795840, 561954510464, 562702173312, 563444784384, 564182343680,
  564914851200, 565642306944, 566364710912, 567082063104, 567794363520, 568501612160, 569203809024, 569900954112, 570593047424, 571280088960,
  571962078720, 572639016704, 573310902912, 573977737344, 574639520000, 575296250880, 575947929984, 576594557312, 577236132864, 577872656640,
  578504128640, 579130548864, 579751917312, 580368233984, 580979498880, 581585712000, 582186873344, 582782982912, 583374040704, 583960046720,
  584541000960, 585116903424, 585687754112, 586253553024, 586814300160, 587369995520, 587920639104, 588466230912, 589006770944, 589542259200,
  590072695680, 590598080384, 591118413312, 591633694464, 592143923840, 592649101440, 593149227264, 593644301312, 594134323584, 594619294080,
  595099212800, 595574079744, 596043894912, 596508658304, 596968369920, 597423029760, 597872637824, 598317194112, 598756698624, 599191151360,
  599620552320, 600044901504, 600464198912, 600878444544, 601287638400, 601691780480, 602090870784, 602484909312, 602873896064, 603257831040,
  603636714240, 604010545664, 604379325312, 604743053184, 605101729280, 605455353600, 605803926144, 606147446912, 606485915904, 606819333120,
  607147698560, 607471012224, 607789274112, 608102484224, 608410642560, 608713749120, 609011803904, 609304806912, 609592758144, 609875657600,
  610153505280, 610426301184, 610694045312, 610956737664, 611214378240, 611466967040, 611714504064, 611956989312, 612194422784, 612426804480,
  612654134400, 612876412544, 613093638912, 613305813504, 613512936320, 613715007360, 613912026624, 614103994112, 614290909824, 614472773760,
  614649585920, 614821346304, 614988054912, 615149711744, 615306316800, 615457870080, 615604371584, 615745821312, 615882219264, 616013565440,
  616139859840, 616261102464, 616377293312, 616488432384, 616594519680, 616695555200, 616791538944, 616882470912, 616968351104, 617049179520,
  617124956160, 617195681024, 617261354112, 617321975424, 617377544960, 617428062720, 617473528704, 617513942912, 617549305344, 617579616000,
  617604874880, 617625081984, 617640237312, 617650340864, 617655392640, 617655392640, 617650340864, 617640237312, 617625081984, 617604874880,
  617579616000, 617549305344, 617513942912, 617473528704, 617428062720, 617377544960, 617321975424, 617261354112, 617195681024, 617124956160,
  617049179520, 616968351104, 616882470912, 616791538944, 616695555200, 616594519680, 616488432384, 616377293312, 616261102464, 616139859840,
  616013565440, 615882219264, 615745821312, 615604371584, 615457870080, 615306316800, 615149711744, 614988054912, 614821346304, 614649585920,
  614472773760, 614290909824, 614103994112, 613912026624, 613715007360, 613512936320, 613305813504, 613093638912, 612876412544, 612654134400,
  612426804480, 612194422784, 611956989312, 611714504064, 611466967040, 611214378240, 610956737664, 610694045312, 610426301184, 610153505280,
  609875657600, 609592758144, 609304806912, 609011803904, 608713749120, 608410642560, 608102484224, 607789274112, 607471012224, 607147698560,
  606819333120, 606485915904, 606147446912, 605803926144, 605455353600, 605101729280, 604743053184, 604379325312, 604010545664, 603636714240,
  603257831040, 602873896064, 602484909312, 602090870784, 601691780480, 601287638400, 600878444544, 600464198912, 600044901504, 599620552320,
  599191151360, 598756698624, 598317194112, 597872637824, 597423029760, 596968369920, 596508658304, 596043894912, 595574079744, 595099212800,
  594619294080, 594134323584, 593644301312, 593149227264, 592649101440, 592143923840, 591633694464, 591118413312, 590598080384, 590072695680,
  589542259200, 589006770944, 588466230912, 587920639104, 587369995520, 586814300160, 586253553024, 585687754112, 585116903424, 584541000960,
  583960046720, 583374040704, 582782982912, 582186873344, 581585712000, 580979498880, 580368233984, 579751917312, 579130548864, 578504128640,
  577872656640, 577236132864, 576594557312, 575947929984, 575296250880, 574639520000, 573977737344, 573310902912, 572639016704, 571962078720,
  571280088960, 570593047424, 569900954112, 569203809024, 568501612160, 567794363520, 567082063104, 566364710912, 565642306944, 564914851200,
  564182343680, 563444784384, 562702173312, 561954510464, 561201795840, 560444029440, 559681211264, 558913341312, 558140419584, 557362446080,
  556579420800, 555791343744, 554998214912, 554200034304, 553396801920, 552588517760, 551775181824, 550956794112, 550133354624, 549304863360,
  548471320320, 547632725504, 546789078912, 545940380544, 545086630400, 544227828480, 543363974784, 542495069312, 541621112064, 540742103040,
  539858042240, 538968929664, 538074765312, 537175549184, 536271281280, 535361961600, 534447590144, 533528166912, 532603691904, 531674165120,
  530739586560, 529799956224, 528855274112, 527905540224, 526950754560, 525990917120, 525026027904, 524056086912, 523081094144, 522101049600,
  521115953280, 520125805184, 519130605312, 518130353664, 517125050240, 516114695040, 515099288064, 514078829312, 513053318784, 512022756480,
  510987142400, 509946476544, 508900758912, 507849989504, 506794168320, 505733295360, 504667370624, 503596394112, 502520365824, 501439285760,
  500353153920, 499261970304, 498165734912, 497064447744, 495958108800, 494846718080, 493730275584, 492608781312, 491482235264, 490350637440,
  489213987840, 488072286464, 486925533312, 485773728384, 484616871680, 483454963200, 482288002944, 481115990912, 479938927104, 478756811520,
  477569644160, 476377425024, 475180154112, 473977831424, 472770456960, 471558030720, 470340552704, 469118022912, 467890441344, 466657808000,
  465420122880, 464177385984, 462929597312, 461676756864, 460418864640, 459155920640, 457887924864, 456614877312, 455336777984, 454053626880,
  452765424000, 451472169344, 450173862912, 448870504704, 447562094720, 446248632960, 444930119424, 443606554112, 442277937024, 440944268160,
  439605547520, 438261775104, 436912950912, 435559074944, 434200147200, 432836167680, 431467136384, 430093053312, 428713918464, 427329731840,
  425940493440, 424546203264, 423146861312, 421742467584, 420333022080, 418918524800, 417498975744, 416074374912, 414644722304, 413210017920,
  411770261760, 410325453824, 408875594112, 407420682624, 405960719360, 404495704320, 403025637504, 401550518912, 400070348544, 398585126400,
  397094852480, 395599526784, 394099149312, 392593720064, 391083239040, 389567706240, 388047121664, 386521485312, 384990797184, 383455057280,
  381914265600, 380368422144, 378817526912, 377261579904, 375700581120, 374134530560, 372563428224, 370987274112, 369406068224, 367819810560,
  366228501120, 364632139904, 363030726912, 361424262144, 359812745600, 358196177280, 356574557184, 354947885312, 353316161664, 351679386240,
  350037559040, 348390680064, 346738749312, 345081766784, 343419732480, 341752646400, 340080508544, 338403318912, 336721077504, 335033784320,
  333341439360, 331644042624, 329941594112, 328234093824, 326521541760, 324803937920, 323081282304, 321353574912, 319620815744, 317883004800,
  316140142080, 314392227584, 312639261312, 310881243264, 309118173440, 307350051840, 305576878464, 303798653312, 302015376384, 300227047680,
  298433667200, 296635234944, 294831750912, 293023215104, 291209627520, 289390988160, 287567297024, 285738554112, 283904759424, 282065912960,
  280222014720, 278373064704, 276519062912, 274660009344, 272795904000, 270926746880, 269052537984, 267173277312, 265288964864, 263399600640,
  261505184640, 259605716864, 257701197312, 255791625984, 253877002880, 251957328000, 250032601344, 248102822912, 246167992704, 244228110720,
  242283176960, 240333191424, 238378154112, 236418065024, 234452924160, 232482731520, 230507487104, 228527190912, 226541842944, 224551443200,
  222555991680, 220555488384, 218549933312, 216539326464, 214523667840, 212502957440, 210477195264, 208446381312, 206410515584, 204369598080,
  202323628800, 200272607744, 198216534912, 196155410304, 194089233920, 192018005760, 189941725824, 187860394112, 185774010624, 183682575360,
  181586088320, 179484549504, 177377958912, 175266316544, 173149622400, 171027876480, 168901078784, 166769229312, 164632328064, 162490375040,
  160343370240, 158191313664, 156034205312, 153872045184, 151704833280, 149532569600, 147355254144, 145172886912, 142985467904, 140792997120,
  138595474560, 136392900224, 134185274112, 131972596224, 129754866560, 127532085120, 125304251904, 123071366912, 120833430144, 118590441600,
  116342401280, 114089309184, 111831165312, 109567969664, 107299722240, 105026423040, 102748072064, 100464669312, 98176214784, 95882708480,
  93584150400, 91280540544, 88971878912, 86658165504, 84339400320, 82015583360, 79686714624, 77352794112, 75013821824, 72669797760,
  70320721920, 67966594304, 65607414912, 63243183744, 60873900800, 58499566080, 56120179584, 53735741312, 51346251264, 48951709440,
  46552115840, 44147470464, 41737773312, 39323024384, 36903223680, 34478371200, 32048466944, 29613510912, 27173503104, 24728443520,
  22278332160, 19823169024, 17362954112, 14897687424, 12427368960, 9951998720, 7471576704, 4986102912, 2495577344, 0]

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
[0, 356012413, 711305321, 1065878724, 1419732622, 1772867015, 2125281903, 2476977286, 2827953164, 3178209537,
  3527746405, 3876563768, 4224661627, 4572039981, 4918698830, 5264638174, 5609858013, 5954358347, 6298139176, 6641200500,
  6983542319, 7325164633, 7666067442, 8006250746, 8345714546, 8684458841, 9022483631, 9359788916, 9696374696, 10032240971,
  10367387741, 10701815006, 11035522766, 11368511021, 11700779771, 12032329016, 12363158756, 12693268992, 13022659723, 13351330949,
  13679282670, 14006514886, 14333027597, 14658820803, 14983894503, 15308248698, 15631883388, 15954798573, 16276994253, 16598470428,
  16919227098, 17239264263, 17558581923, 17877180077, 18195058726, 18512217870, 18828657509, 19144377643, 19459378271, 19773659394,
  20087221012, 20400063124, 20712185731, 21023588833, 21334272429, 21644236520, 21953481106, 22262006186, 22569811761, 22876897830,
  23183264394, 23488911452, 23793839005, 24098047052, 24401535594, 24704304631, 25006354162, 25307684188, 25608294708, 25908185722,
  26207357231, 26505809234, 26803541732, 27100554724, 27396848211, 27692422193, 27987276669, 28281411640, 28574827105, 28867523065,
  29159499519, 29450756468, 29741293912, 30031111850, 30320210283, 30608589211, 30896248633, 31183188550, 31469408962, 31754909869,
  32039691271, 32323753168, 32607095560, 32889718447, 33171621829, 33452805706, 33733270078, 34013014945, 34292040307, 34570346164,
  34847932517, 35124799365, 35400946708, 35676374547, 35951082881, 36225071711, 36498341036, 36770890857, 37042721174, 37313831986,
  37584223294, 37853895098, 38122847398, 38391080193, 38658593484, 38925387271, 39191461554, 39456816333, 39721451608, 39985367378,
  40248563644, 40511040406, 40772797664, 41033835418, 41294153668, 41553752414, 41812631656, 42070791394, 42328231628, 42584952358,
  42840953583, 43096235304, 43350797521, 43604640234, 43857763442, 44110167146, 44361851346, 44612816041, 44863061232, 45112586918,
  45361393099, 45609479776, 45856846948, 46103494615, 46349422777, 46594631434, 46839120586, 47082890233, 47325940374, 47568271010,
  47809882140, 48050773765, 48290945884, 48530398497, 48769131605, 49007145207, 49244439303, 49481013892, 49716868975, 49952004552,
  50186420622, 50420117186, 50653094243, 50885351793, 51116889837, 51347708374, 51577807404, 51807186927, 52035846943, 52263787451,
  52491008452, 52717509946, 52943291932, 53168354411, 53392697383, 53616320847, 53839224804, 54061409253, 54282874195, 54503619629,
  54723645556, 54942951975, 55161538887, 55379406291, 55596554188, 55812982577, 56028691459, 56243680834, 56457950702, 56671501063,
  56884331917, 57096443264, 57307835105, 57518507439, 57728460267, 57937693589, 58146207405, 58354001715, 58561076519, 58767431818,
  58973067611, 59177983899, 59382180683, 59585657962, 59788415737, 59990454008, 60191772775, 60392372039, 60592251799, 60791412056,
  60989852811, 61187574063, 61384575813, 61580858061, 61776420807, 61971264052, 62165387796, 62358792039, 62551476781, 62743442023,
  62934687764, 63125214005, 63315020746, 63504107988, 63692475730, 63880123973, 64067052716, 64253261960, 64438751705, 64623521951,
  64807572698, 64990903946, 65173515695, 65355407944, 65536580694, 65717033945, 65896767697, 66075781949, 66254076702, 66431651955,
  66608507708, 66784643961, 66960060713, 67134757964, 67308735714, 67481993963, 67654532710, 67826351955, 67997451698, 68167831938,
  68337492675, 68506433908, 68674655637, 68842157862, 69008940582, 69175003796, 69340347504, 69504971706, 69668876401, 69832061588,
  69994527267, 70156273437, 70317300098, 70477607249, 70637194890, 70796063020, 70954211638, 71111640744, 71268350337, 71424340417,
  71579610984, 71734162037, 71887993575, 72041105598, 72193498105, 72345171096, 72496124571, 72646358529, 72795872970, 72944667894,
  73092743300, 73240099188, 73386735558, 73532652409, 73677849742, 73822327556, 73966085851, 74109124627, 74251443884, 74393043623,
  74533923843, 74674084545, 74813525728, 74952247393, 75090249541, 75227532171, 75364095284, 75499938881, 75635062962, 75769467528,
  75903152579, 76036118116, 76168364140, 76299890651, 76430697651, 76560785140, 76690153119, 76818801590, 76946730553, 77073940010,
  77200429962, 77326200410, 77451251355, 77575582798, 77699194741, 77822087186, 77944260134, 78065713586, 78186447544, 78306462009,
  78425756983, 78544332467, 78662188463, 78779324972, 78895741996, 79011439537, 79126417596, 79240676174, 79354215273, 79467034895,
  79579135040, 79690515710, 79801176907, 79911118631, 80020340883, 80128843664, 80236626975, 80343690817, 80450035190, 80555660095,
  80660565532, 80764751500, 80868218000, 80970965031, 81072992593, 81174300686, 81274889308, 81374758459, 81473908138, 81572338343,
  81670049073, 81767040326, 81863312101, 81958864395, 82053697207, 82147810534, 82241204374, 82333878725, 82425833584, 82517068949,
  82607584816, 82697381183, 82786458047, 82874815405, 82962453254, 83049371590, 83135570411, 83221049713, 83305809493, 83389849748,
  83473170474, 83555771668, 83637653327, 83718815448, 83799258027, 83878981061, 83957984547, 84036268482, 84113832863, 84190677687,
  84266802952, 84342208654, 84416894791, 84490861361, 84564108362, 84636635791, 84708443646, 84779531926, 84849900629, 84919549753,
  84988479298, 85056689262, 85124179644, 85190950444, 85257001662, 85322333298, 85386945351, 85450837822, 85514010712, 85576464022,
  85638197752, 85699211905, 85759506482, 85819081485, 85877936916, 85936072777, 85993489072, 86050185804, 86106162976, 86161420592,
  86215958655, 86269777170, 86322876142, 86375255575, 86426915474, 86477855845, 86528076693, 86577578024, 86626359844, 86674422159,
  86721764975, 86768388300, 86814292140, 86859476503, 86903941395, 86947686824, 86990712798, 87033019325, 87074606412, 87115474067,
  87155622298, 87195051113, 87233760521, 87271750529, 87309021145, 87345572378, 87381404235, 87416516725, 87450909855, 87484583632,
  87517538065, 87549773160, 87581288924, 87612085363, 87642162484, 87671520293, 87700158795, 87728077995, 87755277897, 87781758505,
  87807519823, 87832561852, 87856884595, 87880488052, 87903372223, 87925537107, 87946982702, 87967709005, 87987716011, 88007003715,
  88025572109, 88043421185, 88060550933, 88076961340, 88092652393, 88107624077, 88121876375, 88135409270, 88148222743, 88160316775,
  88171691346, 88182346434, 88192282018, 88201498077, 88209994588, 88217771529, 88224828877, 88231166610, 88236784705, 88241683140,
  88245861893, 88249320943, 88252060269, 88254079850, 88255379666, 88255959698, 88255819927, 88254960335, 88253380906, 88251081623,
  88248062471, 88244323437, 88239864507, 88234685669, 88228786913, 88222168229, 88214829609, 88206771046, 88197992534, 88188494069,
  88178275648, 88167337269, 88155678932, 88143300638, 88130202389, 88116384190, 88101846046, 88086587964, 88070609953, 88053912023,
  88036494185, 88018356453, 87999498842, 87979921368, 87959624048, 87938606901, 87916869948, 87894413211, 87871236713, 87847340479,
  87822724534, 87797388906, 87771333622, 87744558713, 87717064209, 87688850141, 87659916542, 87630263445, 87599890885, 87568798898,
  87536987519, 87504456785, 87471206734, 87437237404, 87402548833, 87367141061, 87331014127, 87294168070, 87256602930, 87218318748,
  87179315563, 87139593415, 87099152343, 87057992387, 87016113586, 86973515978, 86930199601, 86886164492, 86841410688, 86795938223,
  86749747132, 86702837448, 86655209202, 86606862424, 86557797142, 86508013383, 86457511172, 86406290531, 86354351480, 86301694037,
  86248318217, 86194224032, 86139411491, 86083880600, 86027631362, 85970663775, 85912977835, 85854573533, 85795450856, 85735609786,
  85675050300, 85613772370, 85551775963, 85489061041, 85425627558, 85361475464, 85296604701, 85231015204, 85164706901, 85097679712,
  85029933548, 84961468313, 84892283900, 84822380193, 84751757066, 84680414382, 84608351992, 84535569735, 84462067436, 84387844906,
  84312901941, 84237238321, 84160853807, 84083748180, 84005921237, 83927372794, 83848102682, 83768110749, 83687396858, 83605960893,
  83523802749, 83440922335, 83357319575, 83272994407, 83187946782, 83102176665, 83015684034, 82928468879, 82840531202, 82751871016,
  82662488347, 82572383230, 82481555713, 82390005852, 82297733713, 82204739373, 82111022916, 82016584436, 81921424035, 81825541823,
  81728937917, 81631612442, 81533565530, 81434797320, 81335307956, 81235097588, 81134166372, 81032514470, 80930142047, 80827049273,
  80723236322, 80618703372, 80513450605, 80407478210, 80300786390, 80193375348, 80085245288, 79976396416, 79866828938, 79756543060,
  79645538989, 79533816929, 79421377090, 79308219680, 79194344905, 79079752968, 78964444070, 78848418409, 78731676180, 78614217574,
  78496042778, 78377151975, 78257545343, 78137223056, 78016185282, 77894432183, 77771963916, 77648780630, 77524882471, 77400269578,
  77274942082, 77148900106, 77022143763, 76894673157, 76766488384, 76637589529, 76507976665, 76377649856, 76246609153, 76114854597,
  75982386215, 75849204021, 75715308015, 75580698186, 75445374509, 75309336940, 75172585422, 75035119881, 74896940224, 74758046344,
  74618438112, 74478115384, 74337077993, 74195325753, 74052858458, 73909675878, 73765777761, 73621163832, 73475833791, 73329787312,
  73183024043, 73035543605, 72887345589, 72738429557, 72588795042, 72438441543, 72287368527, 72135575424, 71983061628, 71829826494,
  71675869337, 71521189431, 71365786005, 71209658241, 71052805274, 70895226187, 70736920010, 70577885713, 70418122208, 70257628341,
  70096402889, 69934444556, 69771751968, 69608323666, 69444158098, 69279253613, 69113608451, 68947220729, 68780088431, 68612209387,
  68443581254, 68274201476, 68104072176, 67933195522, 67761573562, 67589208183, 67416101317, 67242254860, 67067671391, 66892352129,
  66716298899, 66539513491, 66361997658, 66183753113, 66004781535, 65825084563, 65644663800, 65463520766, 65281656988, 65099073957,
  64915773126, 64731755909, 64547023683, 64361577738, 64175419376, 63988549859, 63800970412, 63612682220, 63423686380, 63233984000,
  63043576149, 62852463857, 62660648114, 62468129871, 62274910038, 62080989486, 61886368992, 61691049345, 61495031293, 61298315544,
  61100902764, 60902793577, 60703989240, 60504491526, 60304300799, 60103417495, 59901841891, 59699574219, 59496614784, 59292963727,
  59088621143, 58883587812, 58677863730, 58471448845, 58264343057, 58056546218, 57848058130, 57638878545, 57429007297, 57218444035,
  57007188355, 56795239802, 56582598003, 56369262392, 56155232348, 55940507335, 55725086616, 55508969837, 55292156286, 55074645040,
  54856435114, 54637525458, 54417914958, 54197602593, 53976587114, 53754867200, 53532441461, 53309308434, 53085466753, 52860914802,
  52635650885, 52409673226, 52182980231, 51955570092, 51727440513, 51498589528, 51269014982, 51038714451, 50807685728, 50575926162,
  50343433393, 50110204508, 49876236778, 49641527276, 49406072935, 49169870591, 48932916916, 48695208413, 48456741466, 48217512304,
  47977516999, 47736751468, 47495211413, 47252892536, 47009790148, 46765899351, 46521215027, 46275731821, 46029444126, 45782346073,
  45534431502, 45285693951, 45036126629, 44785722478, 44534473942, 44282373046, 44029411363, 43775579964, 43520869368, 43265269487,
  43008769553, 42751358068, 42493022614, 42233749784, 41973525028, 41712332450, 41450154563, 41186971926, 40922762695, 40657501959,
  40391160021, 40124342435, 39857057123, 39589290706, 39321024200, 39052265546, 38783011863, 38513353847, 38243117197, 37972382200,
  37701145843, 37429405074, 37157156797, 36884397875, 36611125125, 36337335322, 36063019290, 35788179617, 35512812934, 35236915825,
  34960484822, 34683516406, 34406000814, 34127940619, 33849332140, 33570171651, 33290455343, 33010172895, 32729326866, 32447913292,
  32165928118, 31883367235, 31600226467, 31316501572, 31032188233, 30747275137, 30461764756, 30175652552, 29888933906, 29601604118,
  29313658407, 29025179679, 28736236312, 28446646968, 28156421259, 27865538906, 27573994408, 27281797553, 26988927253, 26695377715,
  26401238055, 26106407081, 25810878612, 25514646372, 25217703923, 24920044710, 24621662056, 24322566258, 24022733153, 23722155620,
  23420826343, 23118755877, 22815918541, 22512306546, 22207930600, 21902763765, 21596855234, 21290158148, 20982644251, 20674304538,
  20365129731, 20055110334, 19744257457, 19432540189, 19119948248, 18806471094, 18492097846, 18176839816, 17860662990, 17543555511,
  17225505191, 16906533772, 16586612104, 16265674804, 15943762420, 15620848480, 15296895869, 14971930446, 14645892051, 14318816108,
  13990628222, 13661349593, 13330951431, 12999412912, 12666718126, 12332842800, 11997761457, 11661455199, 11323900392, 10985072537,
  10644947909, 10303494197, 9960707365, 9616532082, 9270936519, 8923887118, 8575348145, 8225281405, 7873647118, 7520401729,
  7165499813, 6808892031, 6450536937, 6090362667, 5728307423, 5364304176, 4998279404, 4630152418, 4259834793, 3887227967,
  3512226380, 3134698937, 2754504673, 2371481486, 1985439790, 1596157064, 1203361648, 806721764, 405816945, 0]

private def eVec130 : List Nat :=
[0, 3907220, 7810963, 11711193, 15607872, 19500963, 23390429, 27276235, 31158343, 35036716,
  38911319, 42782114, 46649065, 50512136, 54371291, 58226493, 62077707, 65924895, 69768024, 73607055,
  77441955, 81272686, 85099214, 88921502, 92739516, 96553219, 100362577, 104167554, 107968114, 111764224,
  115555847, 119342949, 123125495, 126903450, 130676779, 134445447, 138209421, 141968665, 145723145, 149472827,
  153217676, 156957659, 160692740, 164422887, 168148065, 171868240, 175583379, 179293447, 182998411, 186698239,
  190392895, 194082347, 197766561, 201445504, 205119144, 208787447, 212450379, 216107909, 219760004, 223406630,
  227047755, 230683346, 234313372, 237937799, 241556596, 245169730, 248777169, 252378881, 255974834, 259564997,
  263149337, 266727823, 270300423, 273867106, 277427840, 280982594, 284531337, 288074038, 291610665, 295141188,
  298665575, 302183797, 305695821, 309201619, 312701158, 316194410, 319681342, 323161926, 326636131, 330103927,
  333565284, 337020172, 340468561, 343910422, 347345725, 350774440, 354196539, 357611991, 361020768, 364422841,
  367818180, 371206757, 374588542, 377963507, 381331624, 384692863, 388047197, 391394597, 394735034, 398068481,
  401394909, 404714290, 408026598, 411331803, 414629878, 417920795, 421204528, 424481048, 427750329, 431012343,
  434267062, 437514461, 440754512, 443987189, 447212464, 450430311, 453640703, 456843615, 460039020, 463226891,
  466407203, 469579929, 472745044, 475902522, 479052337, 482194464, 485328877, 488455550, 491574459, 494685577,
  497788881, 500884345, 503971945, 507051654, 510123450, 513187307, 516243200, 519291106, 522331000, 525362858,
  528386655, 531402369, 534409975, 537409449, 540400767, 543383907, 546358845, 549325556, 552284020, 555234211,
  558176107, 561109685, 564034923, 566951797, 569860285, 572760365, 575652014, 578535210, 581409931, 584276154,
  587133858, 589983021, 592823621, 595655637, 598479047, 601293829, 604099963, 606897426, 609686199, 612466259,
  615237587, 618000161, 620753961, 623498966, 626235155, 628962509, 631681007, 634390629, 637091355, 639783166,
  642466040, 645139959, 647804903, 650460853, 653107789, 655745692, 658374543, 660994322, 663605012, 666206592,
  668799045, 671382352, 673956494, 676521454, 679077211, 681623750, 684161051, 686689097, 689207869, 691717351,
  694217524, 696708371, 699189875, 701662018, 704124784, 706578155, 709022114, 711456644, 713881730, 716297354,
  718703499, 721100150, 723487290, 725864903, 728232973, 730591484, 732940420, 735279766, 737609506, 739929624,
  742240106, 744540935, 746832097, 749113577, 751385360, 753647431, 755899775, 758142378, 760375225, 762598303,
  764811596, 767015091, 769208773, 771392630, 773566646, 775730809, 777885104, 780029519, 782164040, 784288653,
  786403346, 788508107, 790602920, 792687775, 794762659, 796827558, 798882461, 800927355, 802962228, 804987068,
  807001862, 809006600, 811001270, 812985859, 814960356, 816924750, 818879029, 820823183, 822757201, 824681070,
  826594781, 828498324, 830391686, 832274858, 834147829, 836010590, 837863129, 839705438, 841537505, 843359322,
  845170878, 846972164, 848763171, 850543889, 852314309, 854074421, 855824218, 857563689, 859292826, 861011621,
  862720065, 864418149, 866105866, 867783206, 869450163, 871106727, 872752891, 874388648, 876013989, 877628907,
  879233395, 880827445, 882411051, 883984205, 885546900, 887099129, 888640886, 890172164, 891692957, 893203257,
  894703060, 896192358, 897671146, 899139418, 900597168, 902044389, 903481078, 904907228, 906322833, 907727889,
  909122390, 910506332, 911879709, 913242517, 914594751, 915936406, 917267478, 918587962, 919897855, 921197153,
  922485850, 923763944, 925031430, 926288305, 927534565, 928770207, 929995228, 931209624, 932413392, 933606529,
  934789032, 935960899, 937122126, 938272712, 939412653, 940541948, 941660594, 942768589, 943865931, 944952619,
  946028649, 947094022, 948148734, 949192786, 950226174, 951248899, 952260958, 953262352, 954253078, 955233137,
  956202527, 957161248, 958109300, 959046682, 959973393, 960889435, 961794806, 962689507, 963573537, 964446898,
  965309590, 966161613, 967002968, 967833655, 968653675, 969463030, 970261720, 971049747, 971827112, 972593815,
  973349860, 974095247, 974829977, 975554054, 976267478, 976970252, 977662378, 978343858, 979014695, 979674890,
  980324447, 980963369, 981591657, 982209316, 982816347, 983412754, 983998541, 984573710, 985138265, 985692210,
  986235548, 986768283, 987290419, 987801960, 988302910, 988793272, 989273052, 989742254, 990200882, 990648941,
  991086436, 991513371, 991929751, 992335581, 992730868, 993115614, 993489827, 993853511, 994206673, 994549317,
  994881449, 995203076, 995514203, 995814837, 996104983, 996384647, 996653837, 996912559, 997160819, 997398624,
  997625980, 997842896, 998049376, 998245430, 998431063, 998606284, 998771099, 998925516, 999069542, 999203186,
  999326456, 999439358, 999541901, 999634093, 999715943, 999787458, 999848647, 999899518, 999940080, 999970342,
  999990312, 1000000000, 999999414, 999988563, 999967456, 999936103, 999894514, 999842696, 999780660, 999708416,
  999625974, 999533342, 999430531, 999317551, 999194413, 999061125, 998917699, 998764144, 998600472, 998426693,
  998242816, 998048854, 997844817, 997630715, 997406561, 997172364, 996928135, 996673887, 996409631, 996135377,
  995851137, 995556924, 995252748, 994938622, 994614557, 994280565, 993936659, 993582851, 993219152, 992845575,
  992462133, 992068838, 991665702, 991252740, 990829962, 990397383, 989955015, 989502871, 989040965, 988569310,
  988087919, 987596806, 987095984, 986585467, 986065269, 985535403, 984995884, 984446725, 983887942, 983319547,
  982741556, 982153982, 981556841, 980950146, 980333913, 979708156, 979072891, 978428132, 977773894, 977110192,
  976437042, 975754459, 975062459, 974361056, 973650267, 972930107, 972200592, 971461737, 970713560, 969956075,
  969189298, 968413247, 967627938, 966833385, 966029607, 965216620, 964394439, 963563083, 962722567, 961872909,
  961014125, 960146232, 959269248, 958383189, 957488074, 956583918, 955670740, 954748557, 953817386, 952877245,
  951928152, 950970125, 950003180, 949027337, 948042613, 947049026, 946046595, 945035336, 944015269, 942986412,
  941948783, 940902401, 939847284, 938783450, 937710919, 936629708, 935539837, 934441324, 933334189, 932218449,
  931094125, 929961234, 928819797, 927669832, 926511358, 925344395, 924168962, 922985078, 921792763, 920592035,
  919382916, 918165423, 916939577, 915705397, 914462903, 913212115, 911953052, 910685735, 909410183, 908126415,
  906834453, 905534315, 904226023, 902909596, 901585053, 900252416, 898911704, 897562938, 896206138, 894841324,
  893468517, 892087736, 890699003, 889302338, 887897760, 886485293, 885064955, 883636770, 882200757, 880756938,
  879305334, 877845969, 876378862, 874904037, 873421515, 871931318, 870433469, 868927990, 867414904, 865894233,
  864366000, 862830227, 861286938, 859736156, 858177904, 856612204, 855039081, 853458557, 851870656, 850275401,
  848672817, 847062926, 845445753, 843821321, 842189654, 840550777, 838904712, 837251484, 835591117, 833923635,
  832249063, 830567425, 828878745, 827183047, 825480355, 823770695, 822054091, 820330566, 818600146, 816862855,
  815118718, 813367760, 811610004, 809845476, 808074201, 806296202, 804511506, 802720135, 800922117, 799117474,
  797306232, 795488416, 793664051, 791833161, 789995771, 788151906, 786301591, 784444850, 782581709, 780712192,
  778836324, 776954131, 775065636, 773170864, 771269841, 769362591, 767449139, 765529510, 763603728, 761671819,
  759733806, 757789715, 755839570, 753883396, 751921218, 749953060, 747978947, 745998903, 744012953, 742021121,
  740023432, 738019911, 736010582, 733995469, 731974596, 729947988, 727915670, 725877665, 723833997, 721784692,
  719729773, 717669264, 715603189, 713531573, 711454438, 709371811, 707283713, 705190170, 703091204, 700986840,
  698877102, 696762012, 694641596, 692515876, 690384876, 688248619, 686107129, 683960430, 681808544, 679651495,
  677489307, 675322002, 673149603, 670972134, 668789618, 666602078, 664409536, 662212016, 660009541, 657802132,
  655589813, 653372607, 651150550, 648923681, 646692037, 644455653, 642214568, 639968816, 637718433, 635463456,
  633203919, 630939859, 628671308, 626398303, 624120877, 621839064, 619552898, 617262413, 614967642, 612668617,
  610365372, 608057938, 605746349, 603430636, 601110830, 598786964, 596459069, 594127175, 591791313, 589451514,
  587107808, 584760226, 582408796, 580053549, 577694513, 575331719, 572965195, 570594969, 568221071, 565843528,
  563462368, 561077620, 558689310, 556297467, 553902117, 551503288, 549101006, 546695297, 544286189, 541873707,
  539457876, 537038724, 534616276, 532190556, 529761590, 527329404, 524894021, 522455466, 520013764, 517568939,
  515121015, 512670016, 510215966, 507758887, 505298803, 502835738, 500369715, 497900755, 495428882, 492954118,
  490476485, 487996005, 485512701, 483026594, 480537705, 478046056, 475551669, 473054563, 470554761, 468052283,
  465547149, 463039380, 460528996, 458016018, 455500464, 452982356, 450461712, 447938553, 445412897, 442884764,
  440354173, 437821142, 435285691, 432747838, 430207602, 427665001, 425120052, 422572775, 420023187, 417471306,
  414917149, 412360734, 409802079, 407241200, 404678115, 402112840, 399545393, 396975791, 394404049, 391830184,
  389254213, 386676152, 384096017, 381513823, 378929587, 376343325, 373755051, 371164782, 368572533, 365978319,
  363382154, 360784055, 358184036, 355582112, 352978297, 350372606, 347765054, 345155654, 342544421, 339931370,
  337316514, 334701658, 332086802, 329471946, 326857090, 324242234, 321627378, 319012522, 316397666, 313782810,
  311167954, 308553098, 305938242, 303323386, 300708530, 298093674, 295478818, 292863962, 290249106, 287634250,
  285019394, 282404538, 279789682, 277174826, 274559970, 271945114, 269330258, 266715402, 264100546, 261485690,
  258870834, 256255978, 253641122, 251026266, 248411410, 245796554, 243181698, 240566842, 237951986, 235337130,
  232722273, 230107416, 227492559, 224877702, 222262845, 219647988, 217033131, 214418274, 211803417, 209188560,
  206573703, 203958846, 201343989, 198729132, 196114275, 193499418, 190884561, 188269704, 185654847, 183039990,
  180425133, 177810276, 175195419, 172580562, 169965705, 167350848, 164735991, 162121134, 159506277, 156891420,
  154276563, 151661706, 149046849, 146431992, 143817135, 141202278, 138587421, 135972564, 133357707, 130742850,
  128127993, 125513136, 122898279, 120283422, 117668565, 115053708, 112438851, 109823994, 107209137, 104594280,
  101979423, 99364566, 96749709, 94134852, 91519995, 88905138, 86290281, 83675424, 81060567, 78445710,
  75830853, 73215996, 70601139, 67986282, 65371425, 62756568, 60141711, 57526854, 54911997, 52297140,
  49682283, 47067426, 44452569, 41837712, 39222855, 36607998, 33993141, 31378284, 28763427, 26148570,
  23533713, 20918856, 18303999, 15689142, 13074285, 10459428, 7844571, 5229714, 2614857, 0]

private def u130 : List Nat :=
[0, 356012414, 711305322, 1065878725, 1419732623, 1772867016, 2125281904, 2476977287, 2827953165, 3178209538,
  3527746406, 3876563769, 4224661628, 4572039982, 4918698831, 5264638175, 5609858014, 5954358348, 6298139177, 6641200501,
  6983542320, 7325164634, 7666067443, 8006250747, 8345714547, 8684458842, 9022483632, 9359788917, 9696374697, 10032240972,
  10367387742, 10701815007, 11035522767, 11368511022, 11700779772, 12032329017, 12363158757, 12693268993, 13022659725, 13351330951,
  13679282672, 14006514888, 14333027599, 14658820805, 14983894505, 15308248700, 15631883390, 15954798575, 16276994255, 16598470430,
  16919227100, 17239264265, 17558581925, 17877180079, 18195058728, 18512217872, 18828657511, 19144377645, 19459378273, 19773659396,
  20087221014, 20400063126, 20712185733, 21023588835, 21334272431, 21644236522, 21953481108, 22262006188, 22569811763, 22876897832,
  23183264396, 23488911454, 23793839007, 24098047054, 24401535596, 24704304633, 25006354164, 25307684191, 25608294711, 25908185725,
  26207357234, 26505809237, 26803541735, 27100554727, 27396848214, 27692422196, 27987276672, 28281411643, 28574827108, 28867523068,
  29159499522, 29450756471, 29741293915, 30031111853, 30320210286, 30608589214, 30896248636, 31183188553, 31469408965, 31754909872,
  32039691274, 32323753171, 32607095563, 32889718450, 33171621832, 33452805709, 33733270081, 34013014948, 34292040310, 34570346167,
  34847932520, 35124799368, 35400946711, 35676374550, 35951082884, 36225071714, 36498341039, 36770890860, 37042721177, 37313831990,
  37584223298, 37853895102, 38122847402, 38391080197, 38658593488, 38925387275, 39191461558, 39456816337, 39721451612, 39985367382,
  40248563648, 40511040410, 40772797668, 41033835422, 41294153672, 41553752418, 41812631660, 42070791398, 42328231632, 42584952362,
  42840953587, 43096235308, 43350797525, 43604640238, 43857763446, 44110167150, 44361851350, 44612816045, 44863061236, 45112586922,
  45361393103, 45609479780, 45856846952, 46103494619, 46349422781, 46594631438, 46839120590, 47082890237, 47325940378, 47568271014,
  47809882144, 48050773769, 48290945888, 48530398501, 48769131609, 49007145212, 49244439308, 49481013897, 49716868980, 49952004557,
  50186420627, 50420117191, 50653094248, 50885351798, 51116889842, 51347708379, 51577807409, 51807186932, 52035846948, 52263787456,
  52491008457, 52717509951, 52943291937, 53168354416, 53392697388, 53616320852, 53839224809, 54061409258, 54282874200, 54503619634,
  54723645561, 54942951980, 55161538892, 55379406296, 55596554193, 55812982582, 56028691464, 56243680839, 56457950707, 56671501068,
  56884331922, 57096443269, 57307835110, 57518507444, 57728460272, 57937693594, 58146207410, 58354001720, 58561076524, 58767431823,
  58973067616, 59177983904, 59382180688, 59585657967, 59788415742, 59990454013, 60191772780, 60392372044, 60592251804, 60791412062,
  60989852817, 61187574069, 61384575819, 61580858067, 61776420813, 61971264058, 62165387802, 62358792045, 62551476787, 62743442029,
  62934687770, 63125214011, 63315020752, 63504107994, 63692475736, 63880123979, 64067052722, 64253261966, 64438751711, 64623521957,
  64807572704, 64990903952, 65173515701, 65355407950, 65536580700, 65717033951, 65896767703, 66075781955, 66254076708, 66431651961,
  66608507714, 66784643967, 66960060719, 67134757970, 67308735720, 67481993969, 67654532716, 67826351961, 67997451704, 68167831944,
  68337492681, 68506433914, 68674655643, 68842157868, 69008940588, 69175003802, 69340347510, 69504971712, 69668876407, 69832061594,
  69994527273, 70156273443, 70317300104, 70477607255, 70637194896, 70796063026, 70954211644, 71111640750, 71268350343, 71424340423,
  71579610990, 71734162043, 71887993581, 72041105604, 72193498111, 72345171102, 72496124577, 72646358536, 72795872977, 72944667901,
  73092743307, 73240099195, 73386735565, 73532652416, 73677849749, 73822327563, 73966085858, 74109124634, 74251443891, 74393043630,
  74533923850, 74674084552, 74813525735, 74952247400, 75090249548, 75227532178, 75364095291, 75499938888, 75635062969, 75769467535,
  75903152586, 76036118123, 76168364147, 76299890658, 76430697658, 76560785147, 76690153126, 76818801597, 76946730560, 77073940017,
  77200429969, 77326200417, 77451251362, 77575582805, 77699194748, 77822087193, 77944260141, 78065713593, 78186447551, 78306462016,
  78425756990, 78544332474, 78662188470, 78779324979, 78895742003, 79011439544, 79126417603, 79240676181, 79354215280, 79467034902,
  79579135047, 79690515717, 79801176914, 79911118638, 80020340890, 80128843671, 80236626982, 80343690824, 80450035197, 80555660102,
  80660565539, 80764751507, 80868218007, 80970965038, 81072992600, 81174300693, 81274889315, 81374758466, 81473908145, 81572338350,
  81670049080, 81767040333, 81863312108, 81958864402, 82053697214, 82147810541, 82241204381, 82333878732, 82425833591, 82517068956,
  82607584823, 82697381190, 82786458054, 82874815412, 82962453261, 83049371597, 83135570418, 83221049720, 83305809500, 83389849755,
  83473170481, 83555771675, 83637653334, 83718815455, 83799258034, 83878981068, 83957984554, 84036268489, 84113832870, 84190677694,
  84266802959, 84342208661, 84416894798, 84490861368, 84564108369, 84636635798, 84708443653, 84779531933, 84849900636, 84919549760,
  84988479305, 85056689269, 85124179651, 85190950451, 85257001669, 85322333305, 85386945358, 85450837829, 85514010719, 85576464029,
  85638197759, 85699211912, 85759506489, 85819081492, 85877936923, 85936072784, 85993489079, 86050185811, 86106162983, 86161420599,
  86215958662, 86269777177, 86322876149, 86375255582, 86426915481, 86477855852, 86528076700, 86577578031, 86626359851, 86674422166,
  86721764982, 86768388307, 86814292147, 86859476510, 86903941402, 86947686831, 86990712805, 87033019332, 87074606419, 87115474074,
  87155622305, 87195051120, 87233760528, 87271750536, 87309021152, 87345572385, 87381404242, 87416516732, 87450909862, 87484583639,
  87517538072, 87549773167, 87581288931, 87612085370, 87642162491, 87671520300, 87700158802, 87728078002, 87755277904, 87781758512,
  87807519830, 87832561859, 87856884602, 87880488059, 87903372230, 87925537114, 87946982709, 87967709012, 87987716018, 88007003722,
  88025572116, 88043421192, 88060550940, 88076961347, 88092652400, 88107624084, 88121876382, 88135409277, 88148222750, 88160316782,
  88171691353, 88182346441, 88192282025, 88201498084, 88209994595, 88217771536, 88224828884, 88231166617, 88236784712, 88241683147,
  88245861900, 88249320950, 88252060276, 88254079857, 88255379673, 88255959705, 88255819934, 88254960342, 88253380913, 88251081630,
  88248062478, 88244323444, 88239864514, 88234685676, 88228786920, 88222168236, 88214829616, 88206771053, 88197992541, 88188494076,
  88178275655, 88167337276, 88155678939, 88143300645, 88130202396, 88116384197, 88101846053, 88086587971, 88070609960, 88053912030,
  88036494192, 88018356460, 87999498849, 87979921375, 87959624055, 87938606908, 87916869955, 87894413218, 87871236720, 87847340486,
  87822724541, 87797388913, 87771333629, 87744558720, 87717064216, 87688850148, 87659916549, 87630263452, 87599890892, 87568798905,
  87536987526, 87504456792, 87471206741, 87437237411, 87402548840, 87367141068, 87331014134, 87294168077, 87256602937, 87218318755,
  87179315570, 87139593422, 87099152350, 87057992394, 87016113593, 86973515985, 86930199608, 86886164499, 86841410695, 86795938230,
  86749747139, 86702837455, 86655209209, 86606862431, 86557797149, 86508013390, 86457511179, 86406290538, 86354351487, 86301694044,
  86248318224, 86194224039, 86139411498, 86083880607, 86027631369, 85970663782, 85912977842, 85854573540, 85795450863, 85735609793,
  85675050307, 85613772377, 85551775970, 85489061048, 85425627565, 85361475471, 85296604708, 85231015211, 85164706908, 85097679719,
  85029933555, 84961468320, 84892283907, 84822380200, 84751757073, 84680414389, 84608351999, 84535569742, 84462067443, 84387844913,
  84312901948, 84237238328, 84160853814, 84083748187, 84005921244, 83927372801, 83848102689, 83768110756, 83687396865, 83605960900,
  83523802756, 83440922342, 83357319582, 83272994414, 83187946789, 83102176672, 83015684041, 82928468886, 82840531209, 82751871023,
  82662488354, 82572383237, 82481555720, 82390005859, 82297733720, 82204739379, 82111022922, 82016584442, 81921424041, 81825541829,
  81728937923, 81631612448, 81533565536, 81434797326, 81335307962, 81235097594, 81134166378, 81032514476, 80930142053, 80827049279,
  80723236328, 80618703378, 80513450611, 80407478216, 80300786396, 80193375354, 80085245294, 79976396422, 79866828944, 79756543066,
  79645538995, 79533816935, 79421377096, 79308219686, 79194344911, 79079752974, 78964444076, 78848418415, 78731676186, 78614217580,
  78496042784, 78377151981, 78257545349, 78137223062, 78016185288, 77894432189, 77771963922, 77648780636, 77524882477, 77400269584,
  77274942088, 77148900112, 77022143769, 76894673163, 76766488390, 76637589535, 76507976671, 76377649862, 76246609159, 76114854603,
  75982386221, 75849204027, 75715308021, 75580698192, 75445374515, 75309336946, 75172585428, 75035119887, 74896940230, 74758046350,
  74618438118, 74478115390, 74337077999, 74195325759, 74052858464, 73909675884, 73765777767, 73621163838, 73475833797, 73329787318,
  73183024049, 73035543611, 72887345595, 72738429562, 72588795047, 72438441548, 72287368532, 72135575429, 71983061633, 71829826499,
  71675869342, 71521189436, 71365786010, 71209658246, 71052805279, 70895226192, 70736920015, 70577885718, 70418122213, 70257628346,
  70096402894, 69934444561, 69771751973, 69608323671, 69444158103, 69279253618, 69113608456, 68947220734, 68780088436, 68612209392,
  68443581259, 68274201481, 68104072181, 67933195527, 67761573567, 67589208188, 67416101322, 67242254865, 67067671396, 66892352134,
  66716298904, 66539513496, 66361997663, 66183753118, 66004781540, 65825084568, 65644663805, 65463520771, 65281656993, 65099073962,
  64915773131, 64731755914, 64547023688, 64361577743, 64175419381, 63988549864, 63800970417, 63612682225, 63423686385, 63233984005,
  63043576154, 62852463862, 62660648119, 62468129876, 62274910043, 62080989491, 61886368997, 61691049349, 61495031297, 61298315548,
  61100902768, 60902793581, 60703989244, 60504491530, 60304300803, 60103417499, 59901841895, 59699574223, 59496614788, 59292963731,
  59088621147, 58883587816, 58677863734, 58471448849, 58264343061, 58056546222, 57848058134, 57638878549, 57429007301, 57218444039,
  57007188359, 56795239806, 56582598007, 56369262396, 56155232352, 55940507339, 55725086620, 55508969841, 55292156290, 55074645044,
  54856435118, 54637525462, 54417914962, 54197602597, 53976587118, 53754867204, 53532441465, 53309308438, 53085466757, 52860914806,
  52635650889, 52409673230, 52182980235, 51955570096, 51727440517, 51498589532, 51269014986, 51038714455, 50807685732, 50575926166,
  50343433397, 50110204512, 49876236782, 49641527280, 49406072939, 49169870594, 48932916919, 48695208416, 48456741469, 48217512307,
  47977517002, 47736751471, 47495211416, 47252892539, 47009790151, 46765899354, 46521215030, 46275731824, 46029444129, 45782346076,
  45534431505, 45285693954, 45036126632, 44785722481, 44534473945, 44282373049, 44029411366, 43775579967, 43520869371, 43265269490,
  43008769556, 42751358071, 42493022617, 42233749787, 41973525031, 41712332453, 41450154566, 41186971929, 40922762698, 40657501962,
  40391160024, 40124342438, 39857057126, 39589290709, 39321024203, 39052265549, 38783011866, 38513353850, 38243117200, 37972382203,
  37701145846, 37429405077, 37157156800, 36884397878, 36611125128, 36337335325, 36063019293, 35788179620, 35512812937, 35236915828,
  34960484824, 34683516408, 34406000816, 34127940621, 33849332142, 33570171653, 33290455345, 33010172897, 32729326868, 32447913294,
  32165928120, 31883367237, 31600226469, 31316501574, 31032188235, 30747275139, 30461764758, 30175652554, 29888933908, 29601604120,
  29313658409, 29025179681, 28736236314, 28446646970, 28156421261, 27865538908, 27573994410, 27281797555, 26988927255, 26695377717,
  26401238057, 26106407083, 25810878614, 25514646374, 25217703925, 24920044712, 24621662058, 24322566260, 24022733155, 23722155622,
  23420826345, 23118755879, 22815918543, 22512306548, 22207930602, 21902763767, 21596855236, 21290158150, 20982644253, 20674304540,
  20365129733, 20055110336, 19744257459, 19432540191, 19119948250, 18806471095, 18492097847, 18176839817, 17860662991, 17543555512,
  17225505192, 16906533773, 16586612105, 16265674805, 15943762421, 15620848481, 15296895870, 14971930447, 14645892052, 14318816109,
  13990628223, 13661349594, 13330951432, 12999412913, 12666718127, 12332842801, 11997761458, 11661455200, 11323900393, 10985072538,
  10644947910, 10303494198, 9960707366, 9616532083, 9270936520, 8923887119, 8575348146, 8225281406, 7873647119, 7520401730,
  7165499814, 6808892032, 6450536938, 6090362668, 5728307424, 5364304177, 4998279405, 4630152419, 4259834794, 3887227968,
  3512226381, 3134698938, 2754504674, 2371481487, 1985439791, 1596157065, 1203361649, 806721765, 405816946, 0]

private def c170_m0 : List Nat :=
[0, 304166691, 607726770, 910680160, 1213026784, 1514766565, 1815899427, 2116425294, 2416344089, 2715655736,
  3014360159, 3312457283, 3609947032, 3906829331, 4203104105, 4498771279, 4793830779, 5088282530, 5382126457, 5675362486,
  5967990544, 6260010556, 6551422449, 6842226150, 7132421585, 7422008682, 7710987367, 7999357568, 8287119212, 8574272228,
  8860816543, 9146752085, 9432078783, 9716796565, 10000905360, 10284405097, 10567295705, 10849577114, 11131249253, 11412312051,
  11692765439, 11972609347, 12251843705, 12530468444, 12808483494, 13085888787, 13362684253, 13638869824, 13914445432, 14189411009,
  14463766486, 14737511796, 15010646871, 15283171644, 15555086048, 15826390016, 16097083481, 16367166377, 16636638638, 16905500198,
  17173750991, 17441390951, 17708420013, 17974838112, 18240645183, 18505841162, 18770425984, 19034399585, 19297761901, 19560512868,
  19822652423, 20084180503, 20345097045, 20605401986, 20865095263, 21124176815, 21382646579, 21640504494, 21897750498, 22154384529,
  22410406527, 22665816431, 22920614181, 23174799716, 23428372976, 23681333901, 23933682432, 24185418510, 24436542075, 24687053069,
  24936951434, 25186237111, 25434910042, 25682970170, 25930417437, 26177251786, 26423473160, 26669081502, 26914076756, 27158458866,
  27402227776, 27645383430, 27887925773, 28129854750, 28371170306, 28611872386, 28851960936, 29091435903, 29330297232, 29568544870,
  29806178764, 30043198860, 30279605106, 30515397450, 30750575840, 30985140223, 31219090548, 31452426764, 31685148819, 31917256663,
  32148750245, 32379629514, 32609894421, 32839544915, 33068580948, 33297002469, 33524809430, 33752001782, 33978579477, 34204542466,
  34429890701, 34654624134, 34878742717, 35102246403, 35325135145, 35547408896, 35769067610, 35990111240, 36210539740, 36430353063,
  36649551164, 36868133998, 37086101519, 37303453682, 37520190441, 37736311752, 37951817571, 38166707853, 38380982554, 38594641629,
  38807685035, 39020112728, 39231924665, 39443120802, 39653701096, 39863665504, 40073013983, 40281746490, 40489862983, 40697363419,
  40904247756, 41110515953, 41316167967, 41521203756, 41725623279, 41929426495, 42132613362, 42335183840, 42537137887, 42738475463,
  42939196527, 43139301039, 43338788959, 43537660247, 43735914863, 43933552767, 44130573920, 44326978283, 44522765817, 44717936483,
  44912490243, 45106427058, 45299746890, 45492449701, 45684535454, 45876004111, 46066855634, 46257089987, 46446707133, 46635707035,
  46824089657, 47011854963, 47199002917, 47385533484, 47571446628, 47756742315, 47941420509, 48125481176, 48308924282, 48491749793,
  48673957676, 48855547897, 49036520423, 49216875221, 49396612259, 49575731505, 49754232927, 49932116493, 50109382172, 50286029934,
  50462059748, 50637471583, 50812265410, 50986441199, 51159998921, 51332938548, 51505260050, 51676963400, 51848048569, 52018515531,
  52188364258, 52357594723, 52526206900, 52694200763, 52861576287, 53028333446, 53194472215, 53359992570, 53524894487, 53689177942,
  53852842911, 54015889372, 54178317302, 54340126679, 54501317481, 54661889686, 54821843274, 54981178224, 55139894516, 55297992130,
  55455471046, 55612331246, 55768572710, 55924195421, 56079199360, 56233584510, 56387350854, 56540498376, 56693027059, 56844936887,
  56996227845, 57146899917, 57296953089, 57446387346, 57595202674, 57743399060, 57890976490, 58037934952, 58184274432, 58329994919,
  58475096401, 58619578866, 58763442304, 58906686703, 59049312053, 59191318344, 59332705566, 59473473709, 59613622764, 59753152723,
  59892063576, 60030355315, 60168027933, 60305081421, 60441515772, 60577330978, 60712527033, 60847103930, 60981061661, 61114400221,
  61247119603, 61379219802, 61510700811, 61641562624, 61771805236, 61901428642, 62030432836, 62158817813, 62286583567, 62413730093,
  62540257387, 62666165443, 62791454256, 62916123821, 63040174133, 63163605186, 63286416976, 63408609497, 63530182743, 63651136709,
  63771471389, 63891186777, 64010282866, 64128759650, 64246617122, 64363855275, 64480474102, 64596473595, 64711853745, 64826614543,
  64940755980, 65054278046, 65167180731, 65279464023, 65391127911, 65502172382, 65612597424, 65722403023, 65831589166, 65940155839,
  66048103028, 66155430718, 66262138895, 66368227545, 66473696653, 66578546204, 66682776184, 66786386578, 66889377372, 66991748552,
  67093500104, 67194632014, 67295144268, 67395036853, 67494309757, 67592962967, 67690996471, 67788410257, 67885204314, 67981378632,
  68076933200, 68171868009, 68266183050, 68359878315, 68452953796, 68545409485, 68637245377, 68728461466, 68819057747, 68909034215,
  68998390867, 69087127701, 69175244715, 69262741907, 69349619278, 69435876828, 69521514558, 69606532471, 69690930570, 69774708858,
  69857867341, 69940406025, 70022324917, 70103624024, 70184303355, 70264362919, 70343802727, 70422622791, 70500823123, 70578403736,
  70655364644, 70731705863, 70807427408, 70882529297, 70957011548, 71030874180, 71104117213, 71176740667, 71248744565, 71320128929,
  71390893783, 71461039151, 71530565058, 71599471531, 71667758597, 71735426285, 71802474623, 71868903641, 71934713369, 71999903839,
  72064475083, 72128427134, 72191760026, 72254473793, 72316568471, 72378044096, 72438900705, 72499138335, 72558757024, 72617756812,
  72676137738, 72733899842, 72791043165, 72847567748, 72903473634, 72958760865, 73013429484, 73067479534, 73120911060, 73173724106,
  73225918716, 73277494936, 73328452811, 73378792386, 73428513707, 73477616821, 73526101773, 73573968610, 73621217378, 73667848124,
  73713860894, 73759255734, 73804032691, 73848191811, 73891733139, 73934656722, 73976962604, 74018650831, 74059721448, 74100174499,
  74140010027, 74179228076, 74217828688, 74255811906, 74293177770, 74329926321, 74366057598, 74401571640, 74436468485, 74470748169,
  74504410727, 74537456194, 74569884603, 74601695985, 74632890371, 74663467789, 74693428266, 74722771828, 74751498498, 74779608299,
  74807101250, 74833977368, 74860236670, 74885879169, 74910904876, 74935313799, 74959105944, 74982281315, 75004839912, 75026781733,
  75048106772, 75068815021, 75088906467, 75108381094, 75127238884, 75145479813, 75163103853, 75180110974, 75196501139, 75212274308,
  75227430436, 75241969473, 75255891363, 75269196045, 75281883452, 75293953511, 75305406142, 75316241258, 75326458766, 75336058564,
  75345040543, 75353404584, 75361150559, 75368278349, 75374787845, 75380678949, 75385951575, 75390605645, 75394641091, 75398057852,
  75400855876, 75403035118, 75404595542, 75405537119, 75405859828, 75405563655, 75404648593, 75403114642, 75400961810, 75398190111,
  75394799566, 75390790201, 75386162050, 75380915152, 75375049552, 75368565302, 75361462458, 75353741083, 75345401246, 75336443021,
  75326866488, 75316671730, 75305858836, 75294427900, 75282379021, 75269712300, 75256427844, 75242525763, 75228006173, 75212869191,
  75197114940, 75180743545, 75163755136, 75146149844, 75127927806, 75109089161, 75089634051, 75069562619, 75048875013, 75027571384,
  75005651884, 74983116668, 74959965891, 74936199712, 74911818290, 74886821787, 74861210367, 74834984194, 74808143435, 74780688256,
  74752618825, 74723935312, 74694637886, 74664726718, 74634201979, 74603063840, 74571312472, 74538948047, 74505970736, 74472380710,
  74438178140, 74403363196, 74367936047, 74331896863, 74295245811, 74257983059, 74220108772, 74181623115, 74142526250, 74102818339,
  74062499541, 74021570013, 73980029911, 73937879392, 73895118615, 73851747736, 73807766909, 73763176285, 73717976009, 73672166226,
  73625747075, 73578718691, 73531081209, 73482834759, 73433979466, 73384515451, 73334442830, 73283761713, 73232472205, 73180574407,
  73128068414, 73074954315, 73021232192, 72966902123, 72911964179, 72856418424, 72800264916, 72743503706, 72686134839, 72628158355,
  72569574285, 72510382652, 72450583471, 72390176749, 72329162485, 72267540668, 72205311279, 72142474290, 72079029662, 72014977348,
  71950317290, 71885049419, 71819173657, 71752689914, 71685598091, 71617898075, 71549589741, 71480672953, 71411147562, 71341013405,
  71270270306, 71198918076, 71126956511, 71054385392, 70981204486, 70907413543, 70833012298, 70758000469, 70682377757, 70606143845,
  70529298397, 70451841058, 70373771455, 70295089193, 70215793857, 70135885010, 70055362193, 69974224922, 69892472688, 69810104958,
  69727121172, 69643520740, 69559303045, 69474467439, 69389013243, 69302939742, 69216246188, 69128931795, 69040995738, 68952437149,
  68863255117, 68773448684, 68683016842, 68591958527, 68500272619, 68407957934, 68315013218, 68221437142, 68127228293, 68032385162,
  67936906131, 67840789451, 67744036592, 67646649005, 67548628484, 67449976973, 67350695849, 67250786470, 67150250151, 67049088214,
  66947301960, 66844892674, 66741861620, 66638210019, 66533939099, 66429050068, 66323544117, 66217422417, 66110686094, 66003336229,
  65895373936, 65786800367, 65677616545, 65567823446, 65457422137, 65346413641, 65234798987, 65122579327, 65009755595, 64896328679,
  64782299474, 64667668916, 64552437862, 64436607150, 64320177598, 64203150007, 64085525155, 63967303834, 63848486813, 63729074813,
  63609068535, 63488468690, 63367275970, 63245491110, 63123114760, 63000147456, 62876589777, 62752442282, 62627706060, 62502381169,
  62376468137, 62249967473, 62122879665, 61995205178, 61866944458, 61738097929, 61608665992, 61478648994, 61348047294, 61216861228,
  61085091112, 60952737239, 60819799879, 60686279243, 60552175556, 60417489020, 60282219815, 60146368096, 60009933956, 59872917504,
  59735318825, 59597137978, 59458374999, 59319029899, 59179102663, 59038593251, 58897501557, 58755827491, 58613570935, 58470731745,
  58327309751, 58183304756, 58038717050, 57893547326, 57747795204, 57601460364, 57454542368, 57307040748, 57158955097, 57010284886,
  56861029555, 56711189071, 56560762806, 56409750101, 56258150261, 56105962560, 55953186236, 55799820492, 55645864597, 55491317682,
  55336178841, 55180447130, 55024121673, 54867201449, 54709685395, 54551572518, 54392861673, 54233552010, 54073642410, 53913131592,
  53752018231, 53590300956, 53427978346, 53265049054, 53101511561, 52937364294, 52772605628, 52607233884, 52441247460, 52274644561,
  52107423334, 51939581865, 51771118380, 51602030942, 51432317242, 51261975223, 51091002683, 50919397216, 50747156581, 50574278197,
  50400759706, 50226598326, 50051791417, 49876336183, 49700229723, 49523469060, 49346051090, 49167972578, 48989230196, 48809820498,
  48629739912, 48448984747, 48267551146, 48085435248, 47902632889, 47719139744, 47534951314, 47350062916, 47164469669, 46978166488,
  46791148059, 46603408833, 46414943002, 46225744548, 46035807064, 45845123818, 45653687720, 45461491290, 45268526615, 45074785306,
  44880258444, 44684936537, 44488809375, 44291865977, 44094094467, 43895481919, 43696014164, 43495675507, 43294448372, 43092312771,
  42889244648, 42685788724, 42481943259, 42277768092, 42073290469, 41868415968, 41663142787, 41457464838, 41251384545, 41044900049,
  40838009469, 40630710906, 40422998051, 40214873356, 40006334861, 39797380583, 39588008521, 39378212130, 39167984779, 38957333512,
  38746265455, 38534759996, 38322810278, 38110432847, 37897620812, 37684376711, 37470722235, 37256621608, 37042067686, 36827062961,
  36611614860, 36395711178, 36179349485, 35962527313, 35745242184, 35527491578, 35309278049, 35090599049, 34871446824, 34651818718,
  34431717319, 34211139938, 33990094496, 33768567610, 33546540294, 33324020486, 33101005303, 32877585437, 32653586585, 32429089031,
  32204089759, 31978585713, 31752573796, 31526050866, 31299013738, 31071459183, 30843378022, 30614772840, 30385640264, 30155976875,
  29925779201, 29695043719, 29463760664, 29231932604, 28999555854, 28766626685, 28533141285, 28299089327, 28064473367, 27829289437,
  27593533476, 27357201372, 27120288945, 26882791948, 26644706060, 26406019961, 26166736121, 25926849996, 25686356962, 25445252314,
  25203531265, 24961276716, 24718557040, 24475190892, 24231187880, 23986527718, 23741204900, 23495229207, 23248579545, 23001250114,
  22753330024, 22504718076, 22255408082, 22005393759, 21754668662, 21503226228, 21251059771, 20998179582, 20744561489, 20490198363,
  20235082879, 19979225583, 19722600786, 19465200688, 19207035987, 18948079736, 18688381118, 18427893262, 18166587903, 17904456023,
  17641488333, 17377675325, 17113028096, 16847515721, 16581127906, 16313854097, 16045683398, 15776627106, 15506651191, 15235743781,
  14963892671, 14691119585, 14417395354, 14142654577, 13866937782, 13590218476, 13312459522, 13033686757, 12753839996, 12472954639,
  12190956265, 11907866046, 11623655163, 11338302761, 11051792899, 10764101269, 10475202358, 10185077230, 9893702210, 9601052755,
  9307105095, 9011826869, 8715213988, 8417211064, 8117786207, 7816905793, 7514534016, 7210632604, 6905161692, 6598077632,
  6289334896, 5978884032, 5666683468, 5352661201, 5036755273, 4718898478, 4399017088, 4077030179, 3752849049, 3426374811,
  3097501514, 2766097587, 2432021467, 2095110284, 1755173430, 1411986951, 1065277039, 714708333, 359853205, 0]

private def c170_out : List Nat :=
[0, 298247971, 595896211, 892944697, 1189393404, 1485242309, 1780491389, 2075140619, 2369189976, 2662639437,
  2955488978, 3247738576, 3539388207, 3830437848, 4120887476, 4410737068, 4699986600, 4988636049, 5276685392, 5564134607,
  5850983670, 6137232558, 6422881249, 6707929719, 6992377946, 7276225907, 7559473580, 7842120942, 8124167970, 8405614642,
  8686460936, 8966706829, 9246352298, 9525397322, 9803841878, 10081685944, 10358929498, 10635572518, 10911614982, 11187056868,
  11461898154, 11736138819, 12009778840, 12282818196, 12555256865, 12827094826, 13098332057, 13368968537, 13639004244, 13908439157,
  14177273255, 14445506517, 14713138921, 14980170447, 15246601073, 15512430779, 15777659543, 16042287345, 16306314164, 16569739980,
  16832564772, 17094788520, 17356411203, 17617432801, 17877853293, 18137672660, 18396890881, 18655507936, 18913523806, 19170938470,
  19427751909, 19683964103, 19939575033, 20194584679, 20448993022, 20702800042, 20956005720, 21208610037, 21460612973, 21712014510,
  21962814629, 22213013311, 22462610537, 22711606289, 22960000548, 23207793296, 23454984514, 23701574185, 23947562290, 24192948811,
  24437733730, 24681917029, 24925498691, 25168478697, 25410857031, 25652633674, 25893808610, 26134381821, 26374353290, 26613723000,
  26852490934, 27090657075, 27328221407, 27565183913, 27801544576, 28037303380, 28272460308, 28507015345, 28740968474, 28974319679,
  29207068944, 29439216254, 29670761592, 29901704943, 30132046292, 30361785623, 30590922920, 30819458169, 31047391354, 31274722460,
  31501451473, 31727578377, 31953103158, 32178025801, 32402346291, 32626064614, 32849180755, 33071694700, 33293606435, 33514915946,
  33735623218, 33955728238, 34175230991, 34394131464, 34612429643, 34830125514, 35047219063, 35263710277, 35479599142, 35694885645,
  35909569772, 36123651509, 36337130843, 36550007761, 36762282249, 36973954294, 37185023883, 37395491002, 37605355638, 37814617778,
  38023277409, 38231334517, 38438789089, 38645641111, 38851890571, 39057537455, 39262581749, 39467023441, 39670862517, 39874098964,
  40076732768, 40278763916, 40480192395, 40681018191, 40881241291, 41080861682, 41279879351, 41478294284, 41676106467, 41873315888,
  42069922533, 42265926388, 42461327441, 42656125678, 42850321086, 43043913651, 43236903361, 43429290202, 43621074161, 43812255224,
  44002833379, 44192808612, 44382180911, 44570950262, 44759116653, 44946680070, 45133640501, 45319997933, 45505752353, 45690903748,
  45875452106, 46059397415, 46242739662, 46425478834, 46607614919, 46789147905, 46970077780, 47150404532, 47330128149, 47509248620,
  47687765932, 47865680074, 48042991035, 48219698803, 48395803367, 48571304716, 48746202839, 48920497726, 49094189365, 49267277746,
  49439762859, 49611644694, 49782923240, 49953598488, 50123670427, 50293139049, 50462004344, 50630266302, 50797924915, 50964980174,
  51131432070, 51297280595, 51462525740, 51627167497, 51791205858, 51954640816, 52117472363, 52279700491, 52441325194, 52602346465,
  52762764296, 52922578682, 53081789616, 53240397092, 53398401104, 53555801646, 53712598713, 53868792300, 54024382402, 54179369014,
  54333752131, 54487531749, 54640707864, 54793280472, 54945249570, 55096615153, 55247377219, 55397535765, 55547090787, 55696042283,
  55844390251, 55992134688, 56139275592, 56285812962, 56431746796, 56577077092, 56721803850, 56865927068, 57009446746, 57152362882,
  57294675477, 57436384530, 57577490041, 57717992010, 57857890437, 57997185322, 58135876666, 58273964470, 58411448734, 58548329460,
  58684606648, 58820280299, 58955350415, 59089816997, 59223680046, 59356939564, 59489595552, 59621648012, 59753096946, 59883942355,
  60014184241, 60143822605, 60272857449, 60401288775, 60529116585, 60656340880, 60782961662, 60908978932, 61034392691, 61159202941,
  61283409682, 61407012916, 61530012644, 61652408866, 61774201583, 61895390795, 62015976501, 62135958702, 62255337397, 62374112585,
  62492284264, 62609852434, 62726817092, 62843178235, 62958935861, 63074089966, 63188640547, 63302587599, 63415931117, 63528671095,
  63640807526, 63752340404, 63863269721, 63973595468, 64083317636, 64192436214, 64300951192, 64408862558, 64516170300, 64622874406,
  64728974864, 64834471660, 64939364781, 65043654213, 65147339942, 65250421954, 65352900235, 65454774770, 65556045546, 65656712548,
  65756775761, 65856235172, 65955090766, 66053342529, 66150990447, 66248034507, 66344474695, 66440310999, 66535543405, 66630171901,
  66724196475, 66817617115, 66910433810, 67002646549, 67094255322, 67185260119, 67275660930, 67365457747, 67454650561, 67543239365,
  67631224151, 67718604913, 67805381645, 67891554341, 67977122997, 68062087610, 68146448175, 68230204691, 68313357155, 68395905567,
  68477849925, 68559190231, 68639926485, 68720058689, 68799586846, 68878510959, 68956831032, 69034547071, 69111659081, 69188167068,
  69264071039, 69339371003, 69414066968, 69488158944, 69561646942, 69634530972, 69706811047, 69778487179, 69849559381, 69920027668,
  69989892055, 70059152558, 70127809193, 70195861977, 70263310928, 70330156065, 70396397407, 70462034974, 70527068787, 70591498867,
  70655325236, 70718547917, 70781166933, 70843182308, 70904594067, 70965402235, 71025606837, 71085207900, 71144205450, 71202599515,
  71260390123, 71317577303, 71374161083, 71430141492, 71485518560, 71540292317, 71594462794, 71648030022, 71700994031, 71753354853,
  71805112520, 71856267063, 71906818514, 71956766905, 72006112269, 72054854637, 72102994042, 72150530516, 72197464091, 72243794800,
  72289522674, 72334647745, 72379170044, 72423089603, 72466406452, 72509120622, 72551232143, 72592741045, 72633647357, 72673951108,
  72713652325, 72752751036, 72791247267, 72829141045, 72866432394, 72903121338, 72939207900, 72974692102, 73009573964, 73043853507,
  73077530749, 73110605707, 73143078397, 73174948833, 73206217028, 73236882993, 73266946737, 73296408268, 73325267592, 73353524712,
  73381179630, 73408232346, 73434682857, 73460531158, 73485777241, 73510421097, 73534462712, 73557902071, 73580739155, 73602973943,
  73624606411, 73645636530, 73666064268, 73685889591, 73705112459, 73723732830, 73741750656, 73759165887, 73775978466, 73792188333,
  73807795423, 73822799665, 73837200984, 73850999297, 73864194518, 73876786552, 73888775299, 73900160652, 73910942496, 73921120709,
  73930695160, 73939665709, 73948032207, 73955794514, 73962952499, 73969506042, 73975455034, 73980799377, 73985538978, 73989673755,
  73993203632, 73996128541, 73998448422, 74000163223, 74001272899, 74001777412, 74001676732, 74000970834, 73999659701, 73997743322,
  73995221693, 73992094815, 73988362697, 73984025353, 73979082802, 73973535069, 73967382185, 73960624187, 73953261118, 73945293025,
  73936719961, 73927541983, 73917759154, 73907371540, 73896379211, 73884782243, 73872580715, 73859774710, 73846364315, 73832349620,
  73817730720, 73802507712, 73786680697, 73770249779, 73753215066, 73735576668, 73717334698, 73698489271, 73679040505, 73658988523,
  73638333448, 73617075405, 73595214521, 73572750924, 73549684745, 73526016116, 73501745171, 73476872044, 73451396872, 73425319792,
  73398640942, 73371360461, 73343478488, 73314995164, 73285910630, 73256225026, 73225938493, 73195051172, 73163563203, 73131474727,
  73098785884, 73065496814, 73031607655, 72997118545, 72962029622, 72926341021, 72890052877, 72853165323, 72815678491, 72777592511,
  72738907511, 72699623617, 72659740953, 72619259644, 72578179819, 72536501602, 72494225116, 72451350479, 72407877807, 72363807211,
  72319138799, 72273872675, 72228008941, 72181547696, 72134489034, 72086833044, 72038579809, 71989729408, 71940281915, 71890237399,
  71839595922, 71788357541, 71736522308, 71684090267, 71631061458, 71577435913, 71523213658, 71468394712, 71412979089, 71356966796,
  71300357833, 71243152190, 71185349851, 71126950790, 71067954975, 71008362363, 70948172903, 70887386534, 70826003186, 70764022780,
  70701445226, 70638270423, 70574498261, 70510128619, 70445161364, 70379596353, 70313433429, 70246672424, 70179313156, 70111355431,
  70042799042, 69973643767, 69903889371, 69833535603, 69762582198, 69691028875, 69618875337, 69546121270, 69472766343, 69398810208,
  69324252497, 69249092825, 69173330785, 69096965952, 69019997879, 68942426098, 68864250118, 68785469424, 68706083476, 68626091710,
  68545493533, 68464288325, 68382475438, 68300054192, 68217023876, 68133383746, 68049133022, 67964270887, 67878796484, 67792708915,
  67706007239, 67618690465, 67530757555, 67442207415, 67353038893, 67263250775, 67172841776, 67081810537, 66990155614, 66897875467,
  66804968448, 66711432778, 66617269873, 66522481132, 66427068296, 66331033258, 66234377343, 66137101858, 66039208066, 65940697238,
  65841570626, 65741829464, 65641474966, 65540508304, 65438930655, 65336743180, 65233947020, 65130543298, 65026533092, 64921917434,
  64816697392, 64710874070, 64604448444, 64497421443, 64389794088, 64281567355, 64172742228, 64063319813, 63953300999, 63842686628,
  63731477551, 63619674658, 63507278763, 63394290659, 63280711122, 63166540907, 63051780750, 62936431399, 62820493582, 62703967976,
  62586855240, 62469156044, 62350871037, 62232000912, 62112546279, 61992507632, 61871885510, 61750680431, 61628893443, 61506524564,
  61383574284, 61260043070, 61135931371, 61011239614, 60885968206, 60760117531, 60633687953, 60506679779, 60379093331, 60250928908,
  60122186787, 59992867224, 59862970452, 59732496645, 59601445992, 59469818658, 59337614786, 59204834495, 59071477844, 58937544905,
  58803035727, 58667950335, 58532288729, 58396050885, 58259236754, 58121846262, 57983879268, 57845335648, 57706215251, 57566517899,
  57426243389, 57285391489, 57143962458, 57001956955, 56859374568, 56716214944, 56572477613, 56428162076, 56283267893, 56137794504,
  55991741316, 55845108266, 55697894696, 55550099914, 55401723195, 55252763782, 55103220883, 54953093671, 54802381385, 54651083126,
  54499197958, 54346724908, 54193663070, 54040011393, 53885768787, 53730934229, 53575506546, 53419484860, 53262868022, 53105654724,
  52947843613, 52789433289, 52630422304, 52470809285, 52310592683, 52149770900, 51988342284, 51826305128, 51663657803, 51500398488,
  51336525304, 51172036311, 51006929708, 50841203533, 50674855451, 50507883378, 50340285089, 50172058151, 50003200298, 49833708924,
  49663581647, 49492815660, 49321408297, 49149356739, 48976658060, 48803309259, 48629307208, 48454648648, 48279330228, 48103348478,
  47926699802, 47749380487, 47571386651, 47392714411, 47213359581, 47033317812, 46852584583, 46671155188, 46489024724, 46306188083,
  46122639930, 45938374694, 45753386544, 45567669441, 45381216957, 45194022337, 45006078471, 44817377857, 44627912561, 44437674174,
  44246653755, 44054841792, 43862228055, 43668801541, 43474550355, 43279461549, 43083520936, 42886712800, 42689019545, 42490421163,
  42290893579, 42090978194, 41890673268, 41690038640, 41489101555, 41287767593, 41086034951, 40883897540, 40681357786, 40478413829,
  40275063788, 40071305764, 39867133448, 39662549292, 39457551336, 39252137597, 39046306074, 38840050222, 38633363410, 38426252682,
  38218725164, 38010760244, 37802351064, 37593514172, 37384242675, 37174539113, 36964425176, 36753865088, 36542851705, 36331387518,
  36119479956, 35907116813, 35694295659, 35481014025, 35267269434, 35053059367, 34838386377, 34623247916, 34407636230, 34191548663,
  33974987803, 33757950961, 33540446058, 33322459711, 33103972934, 32884993665, 32665519021, 32445639694, 32225181381, 32004224365,
  31782765632, 31560802125, 31338330747, 31115348356, 30891851767, 30667837751, 30443297129, 30218232485, 29992640448, 29766517597,
  29539860462, 29312665519, 29084923003, 28856635482, 28627799271, 28398410641, 28168465780, 27937954361, 27706878940, 27475235548,
  27243020126, 27010228561, 26776856673, 26542900215, 26308354866, 26073209306, 25837466004, 25601120417, 25364167921, 25126603811,
  24888423301, 24649709291, 24410530154, 24170704545, 23930242071, 23689122448, 23447340169, 23204905015, 22961795892, 22718007000,
  22473627449, 22228556040, 21982786585, 21736312801, 21489128243, 21241226348, 20992600430, 20743260780, 20493183226, 20242360639,
  19990785694, 19738468937, 19485384678, 19231525119, 18976900957, 18721485245, 18465327166, 18208379849, 17950615029, 17692023688,
  17432596537, 17172324068, 16911217378, 16649245542, 16386398266, 16122664996, 15858034836, 15592519083, 15326083707, 15058716836,
  14790406265, 14521173718, 14250990026, 13979789788, 13707613532, 13434434764, 13160216349, 12884984122, 12608677900, 12331333082,
  12052875246, 11773325566, 11492655221, 11210843358, 10927874035, 10643722944, 10358364572, 10071779983, 9783945502, 9494836586,
  9204429465, 8912691778, 8619619436, 8325157051, 8029272733, 7731932858, 7433101620, 7132740747, 6830810374, 6527266853,
  6222064656, 5915154331, 5606494306, 5296012578, 4983647189, 4669330933, 4352990082, 4034543712, 3713903120, 3390969421,
  3065636663, 2737773275, 2407237694, 2073867050, 1737470735, 1397824795, 1054655422, 707627255, 356312666, 0]

private def c171_out : List Nat :=
[0, 296248132, 591900022, 886955655, 1181415014, 1475278084, 1768544848, 2061215291, 2353289396, 2644767148,
  2935648531, 3225933529, 3515622126, 3804714306, 4093210054, 4381109354, 4668412190, 4955118546, 5241228407, 5526741757,
  5811658581, 6095978863, 6379702587, 6662829738, 6945360300, 7227294258, 7508631597, 7789372301, 8069516354, 8349063742,
  8628014448, 8906368458, 9184125756, 9461286328, 9737850157, 10013817229, 10289187529, 10563961041, 10838137751, 11111717643,
  11384700702, 11657086913, 11928876262, 12200068733, 12470664312, 12740662984, 13010064734, 13278869547, 13547077408, 13814688303,
  14081702217, 14348119136, 14613939045, 14879161929, 15143787774, 15407816566, 15671248290, 15934082932, 16196320478, 16457960913,
  16719004223, 16979450394, 17239299412, 17498551263, 17757205933, 18015263408, 18272723675, 18529586719, 18785852526, 19041521083,
  19296592377, 19551066393, 19804943118, 20058222539, 20310904642, 20562989414, 20814476841, 21065366911, 21315659610, 21565354925,
  21814452843, 22062953351, 22310856436, 22558162085, 22804870285, 23050981024, 23296494289, 23541410067, 23785728346, 24029449114,
  24272572358, 24515098065, 24757026224, 24998356822, 25239089847, 25479225288, 25718763132, 25957703367, 26196045982, 26433790964,
  26670938302, 26907487985, 27143440001, 27378794338, 27613550985, 27847709931, 28081271164, 28314234673, 28546600447, 28778368475,
  29009538746, 29240111249, 29470085973, 29699462908, 29928242042, 30156423365, 30384006866, 30610992535, 30837380361, 31063170334,
  31288362443, 31512956678, 31736953029, 31960351485, 32183152037, 32405354674, 32626959386, 32847966162, 33068374993, 33288185869,
  33507398780, 33726013716, 33944030667, 34161449623, 34378270574, 34594493510, 34810118422, 35025145299, 35239574132, 35453404911,
  35666637626, 35879272267, 36091308824, 36302747287, 36513587647, 36723829893, 36933474015, 37142520004, 37350967849, 37558817540,
  37766069067, 37972722420, 38178777589, 38384234563, 38589093332, 38793353886, 38997016215, 39200080308, 39402546155, 39604413745,
  39805683068, 40006354113, 40206426870, 40405901329, 40604777478, 40803055307, 41000734806, 41197815963, 41394298769, 41590183212,
  41785469282, 41980156968, 42174246259, 42367737144, 42560629613, 42752923655, 42944619260, 43135716417, 43326215115, 43516115343,
  43705417091, 43894120348, 44082225103, 44269731346, 44456639066, 44642948253, 44828658897, 45013770987, 45198284512, 45382199463,
  45565515829, 45748233600, 45930352765, 46111873315, 46292795240, 46473118530, 46652843175, 46831969165, 47010496491, 47188425143,
  47365755112, 47542486389, 47718618964, 47894152828, 48069087972, 48243424388, 48417162066, 48590300998, 48762841176, 48934782591,
  49106125234, 49276869098, 49447014175, 49616560457, 49785507936, 49953856605, 50121606456, 50288757482, 50455309676, 50621263032,
  50786617542, 50951373200, 51115530000, 51279087935, 51442047000, 51604407188, 51766168494, 51927330912, 52087894437, 52247859064,
  52407224788, 52565991604, 52724159508, 52881728495, 53038698561, 53195069702, 53350841914, 53506015194, 53660589538, 53814564943,
  53967941406, 54120718923, 54272897493, 54424477112, 54575457779, 54725839491, 54875622246, 55024806043, 55173390880, 55321376755,
  55468763668, 55615551617, 55761740601, 55907330620, 56052321673, 56196713759, 56340506878, 56483701031, 56626296217, 56768292436,
  56909689688, 57050487974, 57190687295, 57330287651, 57469289043, 57607691471, 57745494937, 57882699441, 58019304985, 58155311570,
  58290719196, 58425527866, 58559737580, 58693348340, 58826360147, 58958773003, 59090586909, 59221801866, 59352417875, 59482434938,
  59611853056, 59740672230, 59868892461, 59996513750, 60123536098, 60249959506, 60375783974, 60501009502, 60625636091, 60749663741,
  60873092451, 60995922221, 61118153051, 61239784939, 61360817884, 61481251885, 61601086939, 61720323044, 61838960197, 61956998395,
  62074437634, 62191277910, 62307519218, 62423161553, 62538204909, 62652649280, 62766494658, 62879741035, 62992388402, 63104436750,
  63215886068, 63326736345, 63436987570, 63546639730, 63655692812, 63764146803, 63872001689, 63979257456, 64085914090, 64191971576,
  64297429899, 64402289043, 64506548993, 64610209734, 64713271251, 64815733528, 64917596549, 65018860299, 65119524762, 65219589924,
  65319055769, 65417922282, 65516189448, 65613857253, 65710925683, 65807394724, 65903264362, 65998534584, 66093205378, 66187276731,
  66280748631, 66373621066, 66465894026, 66557567500, 66648641478, 66739115950, 66828990908, 66918266344, 67006942249, 67095018617,
  67182495441, 67269372715, 67355650435, 67441328595, 67526407192, 67610886223, 67694765685, 67778045577, 67860725897, 67942806645,
  68024287822, 68105169429, 68185451468, 68265133941, 68344216852, 68422700205, 68500584005, 68577868258, 68654552970, 68730638148,
  68806123800, 68881009935, 68955296562, 69028983692, 69102071335, 69174559503, 69246448209, 69317737465, 69388427286, 69458517686,
  69528008680, 69596900284, 69665192515, 69732885390, 69799978927, 69866473145, 69932368063, 69997663701, 70062360079, 70126457219,
  70189955142, 70252853870, 70315153426, 70376853833, 70437955115, 70498457297, 70558360404, 70617664461, 70676369494, 70734475529,
  70791982593, 70848890714, 70905199918, 70960910234, 71016021689, 71070534312, 71124448132, 71177763177, 71230479476, 71282597059,
  71334115954, 71385036191, 71435357799, 71485080808, 71534205246, 71582731143, 71630658528, 71677987430, 71724717877, 71770849898,
  71816383521, 71861318774, 71905655684, 71949394279, 71992534584, 72035076626, 72077020430, 72118366021, 72159113422, 72199262658,
  72238813750, 72277766720, 72316121589, 72353878377, 72391037102, 72427597782, 72463560433, 72498925070, 72533691707, 72567860357,
  72601431030, 72634403736, 72666778482, 72698555275, 72729734119, 72760315016, 72790297966, 72819682968, 72848470018, 72876659110,
  72904250236, 72931243385, 72957638544, 72983435696, 73008634823, 73033235903, 73057238911, 73080643819, 73103450596, 73125659207,
  73147269615, 73168281777, 73188695647, 73208511175, 73227728307, 73246346984, 73264367143, 73281788716, 73298611629, 73314835804,
  73330461156, 73345487596, 73359915027, 73373743346, 73386972444, 73399602204, 73411632501, 73423063203, 73433894167, 73444125243,
  73453756289, 73462787171, 73471217765, 73479047957, 73486277646, 73492906737, 73498935144, 73504362789, 73509189601, 73513415517,
  73517040481, 73520064445, 73522487368, 73524309215, 73525529958, 73526149576, 73526168055, 73525585386, 73524401567, 73522616602,
  73520230501, 73517243279, 73513654956, 73509465559, 73504675120, 73499283676, 73493291270, 73486697950, 73479503768, 73471708781,
  73463313051, 73454316644, 73444719631, 73434522085, 73423724084, 73412325709, 73400327046, 73387728184, 73374529215, 73360730235,
  73346331342, 73331332638, 73315734228, 73299536220, 73282738724, 73265341852, 73247345719, 73228750445, 73209556149, 73189762952,
  73169370978, 73148380351, 73126791198, 73104603647, 73081817828, 73058433872, 73034451910, 73009872075, 72984694500, 72958919320,
  72932546670, 72905576685, 72878009500, 72849845251, 72821084074, 72791726105, 72761771479, 72731220330, 72700072794, 72668329004,
  72635989094, 72603053195, 72569521440, 72535393958, 72500670878, 72465352327, 72429438431, 72392929313, 72355825096, 72318125900,
  72279831843, 72240943043, 72201459623, 72161381700, 72120709391, 72079442808, 72037582059, 71995127249, 71952078480, 71908435849,
  71864199452, 71819369381, 71773945723, 71727928561, 71681317971, 71634114026, 71586316793, 71537926333, 71488942703, 71439365953,
  71389196128, 71338433266, 71287077400, 71235128556, 71182586753, 71129452004, 71075724316, 71021403689, 70966490117, 70910983584,
  70854884067, 70798191535, 70740905948, 70683027258, 70624555407, 70565490329, 70505831947, 70445580176, 70384734920, 70323296074,
  70261263520, 70198637132, 70135416773, 70071602292, 70007193528, 69942190307, 69876592442, 69810399734, 69743611971, 69676228926,
  69608250359, 69539676015, 69470505623, 69400738899, 69330375541, 69259415231, 69187857634, 69115702398, 69042949152, 68969597506,
  68895647052, 68821097360, 68745947981, 68670198443, 68593848253, 68516896894, 68439343824, 68361188475, 68282430255, 68203068542,
  68123102686, 68042532007, 67961355794, 67879573302, 67797183751, 67714186324, 67630580166, 67546364381, 67461538028, 67376100120,
  67290049620, 67203385438, 67116106427, 67028211376, 66939699006, 66850567964, 66760816812, 66670444019, 66579447946, 66487826824,
  66395582051, 66302715005, 66209227048, 66115119883, 66020395362, 65925054774, 65829099391, 65732530441, 65635349159, 65537556762,
  65439154449, 65340143402, 65240524757, 65140299659, 65039469235, 64938034593, 64835996823, 64733356971, 64630116038, 64526275059,
  64421835107, 64316797126, 64211162015, 64104930766, 63998104322, 63890683638, 63782669789, 63674063635, 63564865989, 63455077673,
  63344699549, 63233732402, 63122176998, 63010034084, 62897304389, 62783988622, 62670087503, 62555601733, 62440531964, 62324878828,
  62208642969, 62091825011, 61974425620, 61856445382, 61737884767, 61618744289, 61499024442, 61378726247, 61257849701, 61136395269,
  61014363397, 60891754510, 60768569012, 60644807287, 60520469698, 60395556586, 60270068238, 60144004952, 60017367007, 59890154660,
  59762368145, 59634007674, 59505073402, 59375565497, 59245484106, 59114829351, 58983601332, 58851800089, 58719425676, 58586478123,
  58452957436, 58318863598, 58184196567, 58048956277, 57913142636, 57776755487, 57639794688, 57502260072, 57364151445, 57225468588,
  57086211254, 56946379682, 56805974511, 56664995314, 56523441724, 56381313257, 56238609399, 56095329698, 55951473579, 55807040439,
  55662030197, 55516442182, 55370275691, 55223529989, 55076204305, 54928297837, 54779809746, 54630739261, 54481085471, 54330847431,
  54180024158, 54028614737, 53876618106, 53724033166, 53570858886, 53417094083, 53262737870, 53107789089, 52952246425, 52796108518,
  52639373960, 52482041298, 52324109151, 52165575965, 52006440135, 51846700005, 51686353863, 51525400075, 51363836816, 51201662203,
  51038874292, 50875471278, 50711451196, 50546811710, 50381550734, 50215666041, 50049155197, 49882015936, 49714245652, 49545841962,
  49376802061, 49207123284, 49036802814, 48865837728, 48694225027, 48521961587, 48349044154, 48175469381, 48001233803, 47826333832,
  47650765761, 47474525716, 47297609821, 47120013900, 46941733615, 46762764455, 46583101728, 46402740544, 46221675809, 46039902205,
  45857414176, 45674205912, 45490271392, 45305604211, 45120197637, 44934044586, 44747137583, 44559468724, 44371029633, 44181811404,
  43991804564, 43800998926, 43609383534, 43416946545, 43223675069, 43029554982, 42834570642, 42638704538, 42441936759, 42244243349,
  42046163869, 41847696588, 41648839766, 41449653242, 41250164262, 41050278405, 40849993868, 40649304562, 40448212912, 40246717059,
  40044815123, 39842505203, 39639780992, 39436644941, 39233095089, 39029129455, 38824746037, 38619938289, 38414699582, 38209036959,
  38002957545, 37796440730, 37589479655, 37382090868, 37174267476, 36966012019, 36757346187, 36548234204, 36338668925, 36128652843,
  35918193385, 35707278347, 35495905298, 35284071769, 35071775283, 34859013320, 34645788435, 34432098079, 34217934498, 34003295036,
  33788182281, 33572593544, 33356536745, 33139998503, 32922959830, 32705428666, 32487402127, 32268970905, 32049960697, 31830451786,
  31610441158, 31389925756, 31168902483, 30947368197, 30725319713, 30502753801, 30279661284, 30056044745, 29831900813, 29607226067,
  29382017037, 29156270199, 28929975788, 28703136372, 28475748266, 28247807741, 28019310985, 27790247671, 27560620355, 27330425068,
  27099657751, 26868314291, 26636390508, 26403882154, 26170784909, 25937087454, 25702792257, 25467894775, 25232390384, 24996274379,
  24759541974, 24522276069, 24284545036, 24046167532, 23807153163, 23567481645, 23327147471, 23086160422, 22844499404, 22602158617,
  22359227171, 22115603866, 21871282516, 21626256836, 21380520382, 21134066591, 20886888778, 20638997232, 20390367783, 20140993301,
  19890866461, 19639997809, 19388361655, 19135950200, 18882774143, 18628806536, 18374096561, 18118597349, 17862280633, 17605137397,
  17347158351, 17088333986, 16828675400, 16568151669, 16306752498, 16044467332, 15781285277, 15517217629, 15252230358, 14986311592,
  14719449126, 14451664684, 14182929097, 13913176964, 13642448813, 13370718150, 13097947840, 12824163718, 12549305601, 12273408888,
  11996399157, 11718297582, 11439075342, 11158711584, 10877190366, 10594487380, 10310577112, 10025440628, 9739054252, 9451393441,
  9162434424, 8872144842, 8580520605, 8287506325, 7993070112, 7697178342, 7399795209, 7100882441, 6800400173, 6498304757,
  6194550665, 5889088445, 5581876525, 5272842902, 4961925618, 4649057466, 4334164720, 4017166454, 3697973967, 3376488373,
  3052603720, 2726188436, 2397100960, 2065178421, 1730230211, 1392032376, 1050311107, 704731045, 354864561, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 989 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 859 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118455669 119373930 1000000 tailC_130_1024 859 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 799187259189 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    799187259189 * 918261 ^ 300 ≤ 7 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 7 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 989, (runPrimalTours 989 130 1024 300 (gsInitList180 989)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 989) (b := 130) (epsP := 1024) (s_sub_b := 859) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118455669) (bp := 119373930) (p := 918261) (q := 1000000)
    (D := 1000000000) (A := 799187259189) (B := 7) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 989 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 819) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 989 170 44000 8 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 819) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 989 170 44000 22 u130 = c170_out := by
  have ha0 : runPrimalTours 989 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 989 170 44000 22 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 989 170 44000 t u130) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 989 170 44000 14 8 u130).trans
        ((congrArg (runPrimalTours 989 170 44000 8) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 989 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 818) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 989 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 989 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 294674317 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 989 W14_D_FIN W14_EPS_172 (runCone 989 w14OuterCone c171_out) = 294674317 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 294674317 D24 (65157653 * 65157653) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 989 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 989 989 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 989 989 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 989, (gsSchedUQ24_180 989 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 989 w14OuterStages = (runPrimalTours 989 171 W14_EPS_172 5 (runPrimalTours 989 170 W14_EPS_172 22 (runPrimalTours 989 130 W14_EPS_PRE 300 (gsInitList180 989)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 989 w14OuterStages = (runPrimalTours 989 171 44000 5 (runPrimalTours 989 170 44000 22 (runPrimalTours 989 130 1024 300 (gsInitList180 989)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 989, (runPrimalTours 989 170 44000 22 (runPrimalTours 989 130 1024 300 (gsInitList180 989))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 989 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 989) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 989) (le_refl 989)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 989) (le_refl 989)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 294674317 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 989 W14_D_FIN W14_EPS_172
            (runCone 989 w14OuterCone (gsSchedUQ24_180 989 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 989 W14_D_FIN W14_EPS_172 (runCone 989 w14OuterCone c171_out) := hmono_n
      _ = 294674317 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((294674317 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((65157653 * 65157653 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
