import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 974` Hermite Multiplier (`gamma = 56831973 / 10000 = 5683.197300`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x21 -> 171x6` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `290087099` (`gamma_exact = 5683.197224 <= 5683.197300`).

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
def W14_GAMMA_NUM : Nat := 56831973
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
[0, 2457689024, 4910326272, 7357911744, 9800445440, 12237927360, 14670357504, 17097735872, 19520062464, 21937337280,
  24349560320, 26756731584, 29158851072, 31555918784, 33947934720, 36334898880, 38716811264, 41093671872, 43465480704, 45832237760,
  48193943040, 50550596544, 52902198272, 55248748224, 57590246400, 59926692800, 62258087424, 64584430272, 66905721344, 69221960640,
  71533148160, 73839283904, 76140367872, 78436400064, 80727380480, 83013309120, 85294185984, 87570011072, 89840784384, 92106505920,
  94367175680, 96622793664, 98873359872, 101118874304, 103359336960, 105594747840, 107825106944, 110050414272, 112270669824, 114485873600,
  116696025600, 118901125824, 121101174272, 123296170944, 125486115840, 127671008960, 129850850304, 132025639872, 134195377664, 136360063680,
  138519697920, 140674280384, 142823811072, 144968289984, 147107717120, 149242092480, 151371416064, 153495687872, 155614907904, 157729076160,
  159838192640, 161942257344, 164041270272, 166135231424, 168224140800, 170307998400, 172386804224, 174460558272, 176529260544, 178592911040,
  180651509760, 182705056704, 184753551872, 186796995264, 188835386880, 190868726720, 192897014784, 194920251072, 196938435584, 198951568320,
  200959649280, 202962678464, 204960655872, 206953581504, 208941455360, 210924277440, 212902047744, 214874766272, 216842433024, 218805048000,
  220762611200, 222715122624, 224662582272, 226604990144, 228542346240, 230474650560, 232401903104, 234324103872, 236241252864, 238153350080,
  240060395520, 241962389184, 243859331072, 245751221184, 247638059520, 249519846080, 251396580864, 253268263872, 255134895104, 256996474560,
  258853002240, 260704478144, 262550902272, 264392274624, 266228595200, 268059864000, 269886081024, 271707246272, 273523359744, 275334421440,
  277140431360, 278941389504, 280737295872, 282528150464, 284313953280, 286094704320, 287870403584, 289641051072, 291406646784, 293167190720,
  294922682880, 296673123264, 298418511872, 300158848704, 301894133760, 303624367040, 305349548544, 307069678272, 308784756224, 310494782400,
  312199756800, 313899679424, 315594550272, 317284369344, 318969136640, 320648852160, 322323515904, 323993127872, 325657688064, 327317196480,
  328971653120, 330621057984, 332265411072, 333904712384, 335538961920, 337168159680, 338792305664, 340411399872, 342025442304, 343634432960,
  345238371840, 346837258944, 348431094272, 350019877824, 351603609600, 353182289600, 354755917824, 356324494272, 357888018944, 359446491840,
  360999912960, 362548282304, 364091599872, 365629865664, 367163079680, 368691241920, 370214352384, 371732411072, 373245417984, 374753373120,
  376256276480, 377754128064, 379246927872, 380734675904, 382217372160, 383695016640, 385167609344, 386635150272, 388097639424, 389555076800,
  391007462400, 392454796224, 393897078272, 395334308544, 396766487040, 398193613760, 399615688704, 401032711872, 402444683264, 403851602880,
  405253470720, 406650286784, 408042051072, 409428763584, 410810424320, 412187033280, 413558590464, 414925095872, 416286549504, 417642951360,
  418994301440, 420340599744, 421681846272, 423018041024, 424349184000, 425675275200, 426996314624, 428312302272, 429623238144, 430929122240,
  432229954560, 433525735104, 434816463872, 436102140864, 437382766080, 438658339520, 439928861184, 441194331072, 442454749184, 443710115520,
  444960430080, 446205692864, 447445903872, 448681063104, 449911170560, 451136226240, 452356230144, 453571182272, 454781082624, 455985931200,
  457185728000, 458380473024, 459570166272, 460754807744, 461934397440, 463108935360, 464278421504, 465442855872, 466602238464, 467756569280,
  468905848320, 470050075584, 471189251072, 472323374784, 473452446720, 474576466880, 475695435264, 476809351872, 477918216704, 479022029760,
  480120791040, 481214500544, 482303158272, 483386764224, 484465318400, 485538820800, 486607271424, 487670670272, 488729017344, 489782312640,
  490830556160, 491873747904, 492911887872, 493944976064, 494973012480, 495995997120, 497013929984, 498026811072, 499034640384, 500037417920,
  501035143680, 502027817664, 503015439872, 503998010304, 504975528960, 505947995840, 506915410944, 507877774272, 508835085824, 509787345600,
  510734553600, 511676709824, 512613814272, 513545866944, 514472867840, 515394816960, 516311714304, 517223559872, 518130353664, 519032095680,
  519928785920, 520820424384, 521707011072, 522588545984, 523465029120, 524336460480, 525202840064, 526064167872, 526920443904, 527771668160,
  528617840640, 529458961344, 530295030272, 531126047424, 531952012800, 532772926400, 533588788224, 534399598272, 535205356544, 536006063040,
  536801717760, 537592320704, 538377871872, 539158371264, 539933818880, 540704214720, 541469558784, 542229851072, 542985091584, 543735280320,
  544480417280, 545220502464, 545955535872, 546685517504, 547410447360, 548130325440, 548845151744, 549554926272, 550259649024, 550959320000,
  551653939200, 552343506624, 553028022272, 553707486144, 554381898240, 555051258560, 555715567104, 556374823872, 557029028864, 557678182080,
  558322283520, 558961333184, 559595331072, 560224277184, 560848171520, 561467014080, 562080804864, 562689543872, 563293231104, 563891866560,
  564485450240, 565073982144, 565657462272, 566235890624, 566809267200, 567377592000, 567940865024, 568499086272, 569052255744, 569600373440,
  570143439360, 570681453504, 571214415872, 571742326464, 572265185280, 572782992320, 573295747584, 573803451072, 574306102784, 574803702720,
  575296250880, 575783747264, 576266191872, 576743584704, 577215925760, 577683215040, 578145452544, 578602638272, 579054772224, 579501854400,
  579943884800, 580380863424, 580812790272, 581239665344, 581661488640, 582078260160, 582489979904, 582896647872, 583298264064, 583694828480,
  584086341120, 584472801984, 584854211072, 585230568384, 585601873920, 585968127680, 586329329664, 586685479872, 587036578304, 587382624960,
  587723619840, 588059562944, 588390454272, 588716293824, 589037081600, 589352817600, 589663501824, 589969134272, 590269714944, 590565243840,
  590855720960, 591141146304, 591421519872, 591696841664, 591967111680, 592232329920, 592492496384, 592747611072, 592997673984, 593242685120,
  593482644480, 593717552064, 593947407872, 594172211904, 594391964160, 594606664640, 594816313344, 595020910272, 595220455424, 595414948800,
  595604390400, 595788780224, 595968118272, 596142404544, 596311639040, 596475821760, 596634952704, 596789031872, 596938059264, 597082034880,
  597220958720, 597354830784, 597483651072, 597607419584, 597726136320, 597839801280, 597948414464, 598051975872, 598150485504, 598243943360,
  598332349440, 598415703744, 598494006272, 598567257024, 598635456000, 598698603200, 598756698624, 598809742272, 598857734144, 598900674240,
  598938562560, 598971399104, 598999183872, 599021916864, 599039598080, 599052227520, 599059805184, 599062331072, 599059805184, 599052227520,
  599039598080, 599021916864, 598999183872, 598971399104, 598938562560, 598900674240, 598857734144, 598809742272, 598756698624, 598698603200,
  598635456000, 598567257024, 598494006272, 598415703744, 598332349440, 598243943360, 598150485504, 598051975872, 597948414464, 597839801280,
  597726136320, 597607419584, 597483651072, 597354830784, 597220958720, 597082034880, 596938059264, 596789031872, 596634952704, 596475821760,
  596311639040, 596142404544, 595968118272, 595788780224, 595604390400, 595414948800, 595220455424, 595020910272, 594816313344, 594606664640,
  594391964160, 594172211904, 593947407872, 593717552064, 593482644480, 593242685120, 592997673984, 592747611072, 592492496384, 592232329920,
  591967111680, 591696841664, 591421519872, 591141146304, 590855720960, 590565243840, 590269714944, 589969134272, 589663501824, 589352817600,
  589037081600, 588716293824, 588390454272, 588059562944, 587723619840, 587382624960, 587036578304, 586685479872, 586329329664, 585968127680,
  585601873920, 585230568384, 584854211072, 584472801984, 584086341120, 583694828480, 583298264064, 582896647872, 582489979904, 582078260160,
  581661488640, 581239665344, 580812790272, 580380863424, 579943884800, 579501854400, 579054772224, 578602638272, 578145452544, 577683215040,
  577215925760, 576743584704, 576266191872, 575783747264, 575296250880, 574803702720, 574306102784, 573803451072, 573295747584, 572782992320,
  572265185280, 571742326464, 571214415872, 570681453504, 570143439360, 569600373440, 569052255744, 568499086272, 567940865024, 567377592000,
  566809267200, 566235890624, 565657462272, 565073982144, 564485450240, 563891866560, 563293231104, 562689543872, 562080804864, 561467014080,
  560848171520, 560224277184, 559595331072, 558961333184, 558322283520, 557678182080, 557029028864, 556374823872, 555715567104, 555051258560,
  554381898240, 553707486144, 553028022272, 552343506624, 551653939200, 550959320000, 550259649024, 549554926272, 548845151744, 548130325440,
  547410447360, 546685517504, 545955535872, 545220502464, 544480417280, 543735280320, 542985091584, 542229851072, 541469558784, 540704214720,
  539933818880, 539158371264, 538377871872, 537592320704, 536801717760, 536006063040, 535205356544, 534399598272, 533588788224, 532772926400,
  531952012800, 531126047424, 530295030272, 529458961344, 528617840640, 527771668160, 526920443904, 526064167872, 525202840064, 524336460480,
  523465029120, 522588545984, 521707011072, 520820424384, 519928785920, 519032095680, 518130353664, 517223559872, 516311714304, 515394816960,
  514472867840, 513545866944, 512613814272, 511676709824, 510734553600, 509787345600, 508835085824, 507877774272, 506915410944, 505947995840,
  504975528960, 503998010304, 503015439872, 502027817664, 501035143680, 500037417920, 499034640384, 498026811072, 497013929984, 495995997120,
  494973012480, 493944976064, 492911887872, 491873747904, 490830556160, 489782312640, 488729017344, 487670670272, 486607271424, 485538820800,
  484465318400, 483386764224, 482303158272, 481214500544, 480120791040, 479022029760, 477918216704, 476809351872, 475695435264, 474576466880,
  473452446720, 472323374784, 471189251072, 470050075584, 468905848320, 467756569280, 466602238464, 465442855872, 464278421504, 463108935360,
  461934397440, 460754807744, 459570166272, 458380473024, 457185728000, 455985931200, 454781082624, 453571182272, 452356230144, 451136226240,
  449911170560, 448681063104, 447445903872, 446205692864, 444960430080, 443710115520, 442454749184, 441194331072, 439928861184, 438658339520,
  437382766080, 436102140864, 434816463872, 433525735104, 432229954560, 430929122240, 429623238144, 428312302272, 426996314624, 425675275200,
  424349184000, 423018041024, 421681846272, 420340599744, 418994301440, 417642951360, 416286549504, 414925095872, 413558590464, 412187033280,
  410810424320, 409428763584, 408042051072, 406650286784, 405253470720, 403851602880, 402444683264, 401032711872, 399615688704, 398193613760,
  396766487040, 395334308544, 393897078272, 392454796224, 391007462400, 389555076800, 388097639424, 386635150272, 385167609344, 383695016640,
  382217372160, 380734675904, 379246927872, 377754128064, 376256276480, 374753373120, 373245417984, 371732411072, 370214352384, 368691241920,
  367163079680, 365629865664, 364091599872, 362548282304, 360999912960, 359446491840, 357888018944, 356324494272, 354755917824, 353182289600,
  351603609600, 350019877824, 348431094272, 346837258944, 345238371840, 343634432960, 342025442304, 340411399872, 338792305664, 337168159680,
  335538961920, 333904712384, 332265411072, 330621057984, 328971653120, 327317196480, 325657688064, 323993127872, 322323515904, 320648852160,
  318969136640, 317284369344, 315594550272, 313899679424, 312199756800, 310494782400, 308784756224, 307069678272, 305349548544, 303624367040,
  301894133760, 300158848704, 298418511872, 296673123264, 294922682880, 293167190720, 291406646784, 289641051072, 287870403584, 286094704320,
  284313953280, 282528150464, 280737295872, 278941389504, 277140431360, 275334421440, 273523359744, 271707246272, 269886081024, 268059864000,
  266228595200, 264392274624, 262550902272, 260704478144, 258853002240, 256996474560, 255134895104, 253268263872, 251396580864, 249519846080,
  247638059520, 245751221184, 243859331072, 241962389184, 240060395520, 238153350080, 236241252864, 234324103872, 232401903104, 230474650560,
  228542346240, 226604990144, 224662582272, 222715122624, 220762611200, 218805048000, 216842433024, 214874766272, 212902047744, 210924277440,
  208941455360, 206953581504, 204960655872, 202962678464, 200959649280, 198951568320, 196938435584, 194920251072, 192897014784, 190868726720,
  188835386880, 186796995264, 184753551872, 182705056704, 180651509760, 178592911040, 176529260544, 174460558272, 172386804224, 170307998400,
  168224140800, 166135231424, 164041270272, 161942257344, 159838192640, 157729076160, 155614907904, 153495687872, 151371416064, 149242092480,
  147107717120, 144968289984, 142823811072, 140674280384, 138519697920, 136360063680, 134195377664, 132025639872, 129850850304, 127671008960,
  125486115840, 123296170944, 121101174272, 118901125824, 116696025600, 114485873600, 112270669824, 110050414272, 107825106944, 105594747840,
  103359336960, 101118874304, 98873359872, 96622793664, 94367175680, 92106505920, 89840784384, 87570011072, 85294185984, 83013309120,
  80727380480, 78436400064, 76140367872, 73839283904, 71533148160, 69221960640, 66905721344, 64584430272, 62258087424, 59926692800,
  57590246400, 55248748224, 52902198272, 50550596544, 48193943040, 45832237760, 43465480704, 41093671872, 38716811264, 36334898880,
  33947934720, 31555918784, 29158851072, 26756731584, 24349560320, 21937337280, 19520062464, 17097735872, 14670357504, 12237927360,
  9800445440, 7357911744, 4910326272, 2457689024, 0]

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
[0, 350625011, 700530518, 1049716520, 1398183017, 1745930009, 2092957496, 2439265478, 2784853955, 3129722927,
  3473872394, 3817302356, 4160012813, 4502003766, 4843275214, 5183827157, 5523659595, 5862772528, 6201165956, 6538839879,
  6875794297, 7212029210, 7547544618, 7882340521, 8216416919, 8549773812, 8882411200, 9214329083, 9545527461, 9876006334,
  10205765702, 10534805565, 10863125923, 11190726776, 11517608124, 11843769967, 12169212304, 12493935136, 12817938463, 13141222285,
  13463786602, 13785631413, 14106756719, 14427162520, 14746848816, 15065815606, 15384062891, 15701590671, 16018398945, 16334487714,
  16649856978, 16964506736, 17278436989, 17591647736, 17904138978, 18215910715, 18526962946, 18837295672, 19146908892, 19455802607,
  19763976816, 20071431520, 20378166718, 20684182411, 20989478598, 21294055280, 21597912456, 21901050127, 22203468292, 22505166952,
  22806146106, 23106405755, 23405945898, 23704766536, 24002867668, 24300249295, 24596911417, 24892854033, 25188077144, 25482580750,
  25776364850, 26069429445, 26361774535, 26653400120, 26944306199, 27234492773, 27523959842, 27812707406, 28100735465, 28388044019,
  28674633068, 28960502612, 29245652652, 29530083187, 29813794217, 30096785742, 30379057763, 30660610279, 30941443291, 31221556798,
  31500950801, 31779625299, 32057580293, 32334815782, 32611331767, 32887128248, 33162205224, 33436562696, 33710200664, 33983119128,
  34255318088, 34526797543, 34797557494, 35067597941, 35336918884, 35605520323, 35873402258, 36140564689, 36407007616, 36672731039,
  36937734958, 37202019373, 37465584283, 37728429689, 37990555591, 38251961989, 38512648883, 38772616273, 39031864158, 39290392539,
  39548201416, 39805290788, 40061660656, 40317311019, 40572241878, 40826453232, 41079945081, 41332717425, 41584770265, 41836103600,
  42086717430, 42336611754, 42585786573, 42834241887, 43081977696, 43328993999, 43575290797, 43820868089, 44065725875, 44309864155,
  44553282929, 44795982197, 45037961959, 45279222215, 45519762964, 45759584207, 45998685943, 46237068173, 46474730896, 46711674112,
  46947897821, 47183402023, 47418186718, 47652251906, 47885597587, 48118223761, 48350130428, 48581317587, 48811785239, 49041533383,
  49270562020, 49498871149, 49726460771, 49953330885, 50179481492, 50404912591, 50629624183, 50853616267, 51076888844, 51299441913,
  51521275475, 51742389530, 51962784078, 52182459119, 52401414653, 52619650680, 52837167200, 53053964213, 53270041720, 53485399720,
  53700038214, 53913957202, 54127156684, 54339636661, 54551397132, 54762438098, 54972759559, 55182361515, 55391243967, 55599406915,
  55806850359, 56013574299, 56219578735, 56424863668, 56629429098, 56833275025, 57036401450, 57238808373, 57440495794, 57641463713,
  57841712131, 58041241048, 58240050464, 58438140379, 58635510793, 58832161707, 59028093121, 59223305035, 59417797449, 59611570364,
  59804623779, 59996957695, 60188572112, 60379467030, 60569642448, 60759098367, 60947834787, 61135851708, 61323149130, 61509727053,
  61695585477, 61880724401, 62065143826, 62248843751, 62431824176, 62614085101, 62795626526, 62976448451, 63156550875, 63335933798,
  63514597220, 63692541140, 63869765558, 64046270474, 64222055887, 64397121797, 64571468203, 64745095105, 64918002503, 65090190395,
  65261658782, 65432407663, 65602437037, 65771746904, 65940337264, 66108208115, 66275359458, 66441791291, 66607503615, 66772496428,
  66936769730, 67100323521, 67263157800, 67425272566, 67586667819, 67747343558, 67907299783, 68066536494, 68225053690, 68382851370,
  68539929534, 68696288182, 68851927313, 69006846927, 69161047023, 69314527602, 69467288663, 69619330205, 69770652229, 69921254734,
  70071137721, 70220301189, 70368745138, 70516469568, 70663474479, 70809759872, 70955325746, 71100172102, 71244298940, 71387706260,
  71530394063, 71672362349, 71813611118, 71954140372, 72093950110, 72233040334, 72371411044, 72509062240, 72645993924, 72782206096,
  72917698758, 73052471910, 73186525553, 73319859689, 73452474318, 73584369442, 73715545062, 73846001179, 73975737795, 74104754911,
  74233052528, 74360630648, 74487489273, 74613628403, 74739048041, 74863748187, 74987728844, 75110990013, 75233531695, 75355353892,
  75476456605, 75596839836, 75716503587, 75835447859, 75953672653, 76071177971, 76187963814, 76304030183, 76419377080, 76534004505,
  76647912459, 76761100943, 76873569958, 76985319504, 77096349582, 77206660191, 77316251332, 77425123005, 77533275209, 77640707944,
  77747421210, 77853415005, 77958689329, 78063244180, 78167079558, 78270195460, 78372591886, 78474268833, 78575226300, 78675464284,
  78774982784, 78873781797, 78971861321, 79069221353, 79165861890, 79261782930, 79356984470, 79451466507, 79545229038, 79638272059,
  79730595568, 79822199562, 79913084037, 80003248990, 80092694417, 80181420316, 80269426683, 80356713515, 80443280808, 80529128560,
  80614256767, 80698665426, 80782354534, 80865324088, 80947574085, 81029104522, 81109915397, 81190006707, 81269378450, 81348030623,
  81425963225, 81503176253, 81579669706, 81655443581, 81730497878, 81804832595, 81878447732, 81951343287, 82023519260, 82094975651,
  82165712459, 82235729685, 82305027329, 82373605392, 82441463874, 82508602777, 82575022102, 82640721851, 82705702026, 82769962629,
  82833503663, 82896325131, 82958427035, 83019809380, 83080472168, 83140415404, 83199639092, 83258143236, 83315927842, 83372992914,
  83429338457, 83484964477, 83539870980, 83594057972, 83647525459, 83700273448, 83752301946, 83803610959, 83854200494, 83904070559,
  83953221161, 84001652308, 84049364007, 84096356267, 84142629095, 84188182499, 84233016487, 84277131067, 84320526248, 84363202037,
  84405158443, 84446395473, 84486913136, 84526711439, 84565790389, 84604149994, 84641790261, 84678711197, 84714912809, 84750395103,
  84785158085, 84819201760, 84852526133, 84885131208, 84917016989, 84948183479, 84978630681, 85008358596, 85037367225, 85065656569,
  85093226626, 85120077394, 85146208870, 85171621049, 85196313926, 85220287493, 85243541742, 85266076662, 85287892242, 85308988468,
  85329365325, 85349022796, 85367960864, 85386179510, 85403678715, 85420458458, 85436518719, 85451859476, 85466480707, 85480382391,
  85493564504, 85506027025, 85517769930, 85528793198, 85539096806, 85548680732, 85557544955, 85565689454, 85573114208, 85579819197,
  85585804401, 85591069803, 85595615384, 85599441127, 85602547017, 85604933038, 85606599176, 85607545419, 85607771754, 85607278171,
  85606064660, 85604131213, 85601477823, 85598104484, 85594011192, 85589197944, 85583664738, 85577411574, 85570438452, 85562745376,
  85554332349, 85545199377, 85535346467, 85524773628, 85513480870, 85501468205, 85488735646, 85475283208, 85461110906, 85446218759,
  85430606785, 85414275005, 85397223441, 85379452116, 85360961054, 85341750282, 85321819826, 85301169715, 85279799978, 85257710646,
  85234901751, 85211373325, 85187125401, 85162158014, 85136471199, 85110064993, 85082939432, 85055094554, 85026530397, 84997246999,
  84967244400, 84936522638, 84905081754, 84872921787, 84840042777, 84806444765, 84772127789, 84737091890, 84701337107, 84664863479,
  84627671044, 84589759840, 84551129904, 84511781273, 84471713981, 84430928063, 84389423551, 84347200478, 84304258873, 84260598764,
  84216220178, 84171123140, 84125307672, 84078773794, 84031521523, 83983550875, 83934861862, 83885454494, 83835328776, 83784484710,
  83732922296, 83680641529, 83627642400, 83573924895, 83519488997, 83464334683, 83408461926, 83351870692, 83294560943, 83236532633,
  83177785712, 83118320122, 83058135798, 82997232667, 82935610650, 82873269659, 82810209596, 82746430356, 82681931822, 82616713868,
  82550776357, 82484119140, 82416742055, 82348644928, 82279827570, 82210289778, 82140031331, 82069051990, 81997351535, 81924929765,
  81851786495, 81777921556, 81703334796, 81628026078, 81551995286, 81475242315, 81397767074, 81319569487, 81240649492, 81161007040,
  81080642096, 80999554638, 80917744656, 80835212151, 80751957138, 80667979642, 80583279698, 80497857353, 80411712664, 80324845698,
  80237256530, 80148945245, 80059911937, 79970156709, 79879679669, 79788480936, 79696560634, 79603918895, 79510555857, 79416471665,
  79321666470, 79226140427, 79129893697, 79032926446, 78935238844, 78836831065, 78737703288, 78637855694, 78537288472, 78436001825,
  78333995955, 78231271068, 78127827369, 78023665064, 77918784359, 77813185460, 77706868573, 77599833907, 77492081670, 77383612068,
  77274425304, 77164521579, 77053901091, 76942564035, 76830510601, 76717740978, 76604255348, 76490053889, 76375136775, 76259504174,
  76143156248, 76026093153, 75908315039, 75789822052, 75670614332, 75550692009, 75430055206, 75308704036, 75186638603, 75063859003,
  74940365320, 74816157629, 74691235993, 74565600463, 74439251079, 74312187869, 74184410847, 74055920014, 73926715358, 73796796854,
  73666164458, 73534818113, 73402757744, 73269983260, 73136494552, 73002291493, 72867373938, 72731741720, 72595394653, 72458332530,
  72320555122, 72182062178, 72042853422, 71902928554, 71762287248, 71620929152, 71478853886, 71336061043, 71192550184, 71048320842,
  70903372516, 70757704672, 70611316741, 70464208117, 70316378156, 70167826172, 70018551439, 69868553185, 69717830594, 69566382800,
  69414208886, 69261307881, 69107678757, 68953320424, 68798231729, 68642411449, 68485858289, 68328570874, 68170547744, 68011787349,
  67852288037, 67692048047, 67531065498, 67369338373, 67206864502, 67043641541, 66879666935, 66714942808, 66549471327, 66383254540,
  66216294333, 66048592640, 65880151356, 65710973060, 65541058970, 65370410913, 65199030678, 65026920017, 64854080645, 64680514239,
  64506222440, 64331206850, 64155468989, 63979010384, 63801832526, 63623936867, 63445324822, 63265997768, 63085956996, 62905203807,
  62723739463, 62541565188, 62358682168, 62175091500, 61990794292, 61805791614, 61620084495, 61433673925, 61246560855, 61058746195,
  60870230816, 60681015494, 60491101019, 60300488140, 60109177564, 59917169957, 59724465943, 59531066779, 59336974237, 59142188683,
  58946710552, 58750540121, 58553677621, 58356123358, 58157877473, 57958940061, 57759311903, 57558992994, 57357983282, 57156282667,
  56953891001, 56750808086, 56547033674, 56342567599, 56137409510, 55931559003, 55725015622, 55517778996, 55309848558, 55101223686,
  54891903846, 54681888299, 54471176692, 54259768314, 54047662241, 53834857487, 53621353003, 53407147675, 53192240483, 52976630176,
  52760315435, 52543294869, 52325567014, 52107130506, 51887983727, 51668124983, 51447552497, 51226264674, 51004259708, 50781535302,
  50558089490, 50333920117, 50109024759, 49883401209, 49657046815, 49429959219, 49202135506, 48973572949, 48744268620, 48514219452,
  48283422280, 48051873778, 47819570448, 47586508673, 47352684684, 47118094551, 46882734193, 46646599310, 46409685606, 46171988391,
  45933502767, 45694223615, 45454145581, 45213263059, 44971570178, 44729060779, 44485728401, 44241566252, 43996567274, 43750723910,
  43504028187, 43256471677, 43008045451, 42758740028, 42508545320, 42257450558, 42005444245, 41752513963, 41498646306, 41243826723,
  40988039317, 40731266603, 40473489138, 40214685079, 39954829516, 39693892751, 39432480338, 39170600199, 38908238955, 38645377621,
  38382024140, 38118175630, 37853922787, 37589091310, 37323761485, 37057930301, 36791594704, 36524751600, 36257397850, 35989530273,
  35721145642, 35452234783, 35182800282, 34912838772, 34642346835, 34371321005, 34099757761, 33827647342, 33554992320, 33281789013,
  33008033696, 32733722561, 32458845286, 32183404430, 31907396029, 31630816027, 31353660316, 31075924721, 30797604999, 30518696833,
  30239188909, 29959083700, 29678376669, 29397063196, 29115138581, 28832598043, 28549524488, 28265986294, 27981802122, 27696981585,
  27411504404, 27125365079, 26838573397, 26551108270, 26262963904, 25974229417, 25684803615, 25394680318, 25103853250, 24812315974,
  24520061934, 24227084452, 23933393826, 23638965894, 23343793534, 23047869430, 22751204136, 22453771973, 22155565151, 21856594377,
  21556832714, 21256329355, 20955037441, 20652928717, 20349994177, 20046224543, 19741610319, 19436162615, 19129850519, 18822663751,
  18514591769, 18205623694, 17895770837, 17584999183, 17273296877, 16960651730, 16647085484, 16332568989, 16017036862, 15700529651,
  15383020884, 15064473445, 14744913195, 14424279973, 14102609203, 13779826489, 13455953033, 13130960043, 12804826696, 12477537083,
  12149066930, 11819390760, 11488489675, 11156340041, 10822917359, 10488197903, 10152149364, 9814767704, 9475997593, 9135807203,
  8794162974, 8451029173, 8106367605, 7760138491, 7412298275, 7062801532, 6711598923, 6358649002, 6003879905, 5647229833,
  5288631759, 4928012160, 4565290347, 4200377894, 3833176241, 3463579826, 3091457555, 2716668464, 2339050449, 1958413926,
  1574536373, 1187146130, 795911418, 400411772, 0]

private def eVec130 : List Nat :=
[0, 3979616, 7955580, 11927853, 15896396, 19861171, 23822139, 27779262, 31732501, 35681818,
  39627175, 43568533, 47505854, 51439101, 55368235, 59293219, 63214014, 67130583, 71042889, 74950893,
  78854558, 82753847, 86648723, 90539148, 94425085, 98306497, 102183348, 106055599, 109923214, 113786158,
  117644391, 121497880, 125346586, 129190473, 133029505, 136863646, 140692860, 144517110, 148336360, 152150575,
  155959719, 159763756, 163562650, 167356366, 171144869, 174928122, 178706091, 182478740, 186246035, 190007940,
  193764420, 197515440, 201260967, 205000964, 208735397, 212464233, 216187436, 219904972, 223616807, 227322906,
  231023237, 234717764, 238406454, 242089274, 245766188, 249437165, 253102170, 256761170, 260414132, 264061022,
  267701808, 271336456, 274964933, 278587207, 282203245, 285813014, 289416482, 293013616, 296604384, 300188754,
  303766693, 307338169, 310903151, 314461607, 318013505, 321558812, 325097498, 328629532, 332154881, 335673515,
  339185402, 342690511, 346188811, 349680272, 353164863, 356642553, 360113311, 363577107, 367033910, 370483691,
  373926419, 377362064, 380790596, 384211985, 387626202, 391033217, 394433000, 397825522, 401210754, 404588665,
  407959228, 411322413, 414678192, 418026534, 421367412, 424700798, 428026662, 431344976, 434655712, 437958841,
  441254336, 444542169, 447822312, 451094736, 454359415, 457616321, 460865426, 464106703, 467340125, 470565664,
  473783294, 476992988, 480194719, 483388460, 486574185, 489751867, 492921480, 496082997, 499236393, 502381642,
  505518717, 508647592, 511768243, 514880643, 517984768, 521080591, 524168087, 527247231, 530317999, 533380365,
  536434304, 539479792, 542516804, 545545316, 548565303, 551576741, 554579606, 557573874, 560559521, 563536524,
  566504857, 569464499, 572415425, 575357613, 578291038, 581215678, 584131510, 587038510, 589936657, 592825927,
  595706298, 598577748, 601440254, 604293793, 607138345, 609973887, 612800396, 615617852, 618426233, 621225516,
  624015682, 626796708, 629568573, 632331257, 635084738, 637828995, 640564009, 643289758, 646006221, 648713379,
  651411212, 654099698, 656778819, 659448554, 662108883, 664759787, 667401247, 670033243, 672655755, 675268765,
  677872253, 680466201, 683050589, 685625400, 688190614, 690746212, 693292178, 695828492, 698355136, 700872092,
  703379343, 705876871, 708364658, 710842686, 713310938, 715769397, 718218046, 720656868, 723085846, 725504962,
  727914201, 730313546, 732702980, 735082487, 737452051, 739811655, 742161285, 744500923, 746830555, 749150164,
  751459735, 753759254, 756048703, 758328070, 760597338, 762856492, 765105518, 767344402, 769573128, 771791683,
  774000051, 776198220, 778386174, 780563900, 782731385, 784888614, 787035574, 789172251, 791298633, 793414706,
  795520457, 797615872, 799700940, 801775648, 803839983, 805893932, 807937483, 809970624, 811993343, 814005628,
  816007467, 817998848, 819979760, 821950192, 823910131, 825859566, 827798488, 829726884, 831644743, 833552055,
  835448810, 837334996, 839210604, 841075623, 842930042, 844773853, 846607044, 848429607, 850241532, 852042808,
  853833427, 855613380, 857382656, 859141248, 860889146, 862626341, 864352825, 866068589, 867773624, 869467924,
  871151478, 872824279, 874486319, 876137591, 877778086, 879407797, 881026717, 882634838, 884232153, 885818654,
  887394336, 888959190, 890513210, 892056391, 893588724, 895110204, 896620824, 898120579, 899609462, 901087467,
  902554589, 904010822, 905456161, 906890599, 908314132, 909726755, 911128462, 912519249, 913899110, 915268042,
  916626038, 917973096, 919309211, 920634377, 921948593, 923251852, 924544152, 925825489, 927095859, 928355258,
  929603684, 930841133, 932067602, 933283087, 934487586, 935681096, 936863615, 938035139, 939195667, 940345196,
  941483724, 942611249, 943727768, 944833281, 945927785, 947011278, 948083759, 949145227, 950195681, 951235119,
  952263540, 953280944, 954287329, 955282695, 956267042, 957240368, 958202674, 959153959, 960094224, 961023468,
  961941691, 962848894, 963745077, 964630241, 965504385, 966367512, 967219621, 968060714, 968890792, 969709856,
  970517907, 971314947, 972100977, 972875998, 973640014, 974393025, 975135033, 975866041, 976586051, 977295065,
  977993086, 978680116, 979356158, 980021215, 980675290, 981318385, 981950504, 982571650, 983181827, 983781038,
  984369286, 984946576, 985512911, 986068295, 986612733, 987146227, 987668784, 988180406, 988681100, 989170868,
  989649717, 990117650, 990574673, 991020791, 991456009, 991880333, 992293767, 992696318, 993087991, 993468791,
  993838726, 994197799, 994546019, 994883390, 995209919, 995525613, 995830478, 996124521, 996407748, 996680166,
  996941783, 997192605, 997432639, 997661893, 997880375, 998088091, 998285049, 998471257, 998646722, 998811454,
  998965459, 999108746, 999241322, 999363198, 999474379, 999574877, 999664698, 999743852, 999812347, 999870193,
  999917398, 999953972, 999979925, 999995264, 1000000000, 999994142, 999977701, 999950685, 999913105, 999864970,
  999806290, 999737077, 999657339, 999567088, 999466333, 999355086, 999233357, 999101156, 998958495, 998805384,
  998641834, 998467857, 998283463, 998088664, 997883472, 997667898, 997441953, 997205649, 996958998, 996702012,
  996434703, 996157082, 995869163, 995570958, 995262478, 994943736, 994614745, 994275518, 993926068, 993566407,
  993196548, 992816504, 992426290, 992025917, 991615400, 991194752, 990763986, 990323117, 989872157, 989411122,
  988940025, 988458880, 987967702, 987466504, 986955302, 986434109, 985902941, 985361812, 984810737, 984249731,
  983678808, 983097985, 982507275, 981906696, 981296261, 980675987, 980045889, 979405983, 978756284, 978096809,
  977427573, 976748593, 976059884, 975361463, 974653347, 973935552, 973208093, 972470989, 971724255, 970967909,
  970201967, 969426446, 968641364, 967846737, 967042583, 966228919, 965405763, 964573131, 963731042, 962879513,
  962018562, 961148207, 960268465, 959379355, 958480894, 957573101, 956655994, 955729592, 954793912, 953848973,
  952894793, 951931392, 950958787, 949976998, 948986044, 947985942, 946976712, 945958374, 944930945, 943894446,
  942848895, 941794312, 940730716, 939658127, 938576564, 937486046, 936386593, 935278224, 934160960, 933034821,
  931899825, 930755993, 929603345, 928441900, 927271680, 926092703, 924904990, 923708562, 922503438, 921289639,
  920067186, 918836098, 917596396, 916348100, 915091232, 913825811, 912551859, 911269396, 909978442, 908679020,
  907371148, 906054849, 904730143, 903397051, 902055594, 900705793, 899347670, 897981244, 896606538, 895223573,
  893832371, 892432953, 891025340, 889609556, 888185623, 886753562, 885313396, 883865148, 882408840, 880944496,
  879472138, 877991789, 876503474, 875007214, 873503034, 871990956, 870471006, 868943206, 867407580, 865864153,
  864312948, 862753990, 861187303, 859612910, 858030838, 856441109, 854843749, 853238783, 851626234, 850006128,
  848378490, 846743344, 845100716, 843450631, 841793113, 840128188, 838455882, 836776218, 835089223, 833394923,
  831693341, 829984505, 828268439, 826545169, 824814720, 823077118, 821332389, 819580558, 817821650, 816055693,
  814282711, 812502730, 810715776, 808921874, 807121051, 805313332, 803498743, 801677310, 799849059, 798014015,
  796172205, 794323654, 792468388, 790606433, 788737815, 786862560, 784980694, 783092241, 781197230, 779295684,
  777387630, 775473095, 773552102, 771624679, 769690852, 767750645, 765804085, 763851197, 761892007, 759926541,
  757954825, 755976884, 753992743, 752002429, 750005966, 748003381, 745994699, 743979945, 741959145, 739932324,
  737899507, 735860721, 733815990, 731765339, 729708795, 727646381, 725578123, 723504046, 721424176, 719338537,
  717247155, 715150054, 713047258, 710938794, 708824686, 706704959, 704579637, 702448745, 700312307, 698170349,
  696022895, 693869969, 691711595, 689547799, 687378604, 685204035, 683024115, 680838870, 678648322, 676452497,
  674251418, 672045109, 669833594, 667616897, 665395041, 663168051, 660935950, 658698776, 656456570, 654209370,
  651957215, 649700141, 647438188, 645171393, 642899793, 640623426, 638342326, 636056532, 633766080, 631471004,
  629171341, 626867126, 624558393, 622245179, 619927516, 617605440, 615278985, 612948183, 610613069, 608273675,
  605930035, 603582181, 601230146, 598873962, 596513660, 594149273, 591780831, 589408366, 587031910, 584651492,
  582267143, 579878894, 577486773, 575090812, 572691040, 570287486, 567880178, 565469147, 563054420, 560636027,
  558213994, 555788351, 553359125, 550926343, 548490033, 546050223, 543606938, 541160206, 538710053, 536256506,
  533799590, 531339332, 528875758, 526408892, 523938760, 521465387, 518988798, 516509019, 514026073, 511539984,
  509050778, 506558477, 504063107, 501564689, 499063249, 496558808, 494051391, 491541019, 489027717, 486511506,
  483992408, 481470446, 478945642, 476418018, 473887596, 471354396, 468818441, 466279751, 463738348, 461194253,
  458647485, 456098067, 453546017, 450991357, 448434106, 445874285, 443311912, 440747009, 438179594, 435609686,
  433037305, 430462470, 427885199, 425305512, 422723426, 420138962, 417552135, 414962966, 412371472, 409777670,
  407181579, 404583216, 401982599, 399379744, 396774670, 394167393, 391557930, 388946298, 386332514, 383716594,
  381098555, 378478413, 375856184, 373231884, 370605529, 367977135, 365346718, 362714293, 360079876, 357443481,
  354805125, 352164822, 349522587, 346878435, 344232382, 341584441, 338936500, 336288559, 333640618, 330992677,
  328344736, 325696795, 323048854, 320400913, 317752972, 315105031, 312457090, 309809149, 307161208, 304513267,
  301865326, 299217385, 296569444, 293921503, 291273562, 288625621, 285977680, 283329739, 280681798, 278033857,
  275385916, 272737975, 270090034, 267442093, 264794152, 262146211, 259498270, 256850329, 254202388, 251554447,
  248906506, 246258565, 243610624, 240962683, 238314742, 235666801, 233018860, 230370919, 227722978, 225075037,
  222427096, 219779155, 217131214, 214483273, 211835332, 209187391, 206539450, 203891509, 201243568, 198595627,
  195947686, 193299745, 190651804, 188003863, 185355922, 182707981, 180060040, 177412099, 174764158, 172116217,
  169468276, 166820335, 164172394, 161524453, 158876512, 156228571, 153580630, 150932689, 148284748, 145636807,
  142988866, 140340925, 137692984, 135045042, 132397100, 129749158, 127101216, 124453274, 121805332, 119157390,
  116509448, 113861506, 111213564, 108565622, 105917680, 103269738, 100621796, 97973854, 95325912, 92677970,
  90030028, 87382086, 84734144, 82086202, 79438260, 76790318, 74142376, 71494434, 68846492, 66198550,
  63550608, 60902666, 58254724, 55606782, 52958840, 50310898, 47662956, 45015014, 42367072, 39719130,
  37071188, 34423246, 31775304, 29127362, 26479420, 23831478, 21183536, 18535594, 15887652, 13239710,
  10591768, 7943826, 5295884, 2647942, 0]

private def u130 : List Nat :=
[0, 350625012, 700530519, 1049716521, 1398183018, 1745930010, 2092957497, 2439265479, 2784853956, 3129722928,
  3473872395, 3817302357, 4160012814, 4502003767, 4843275215, 5183827158, 5523659596, 5862772529, 6201165957, 6538839880,
  6875794298, 7212029211, 7547544619, 7882340522, 8216416920, 8549773813, 8882411201, 9214329084, 9545527462, 9876006335,
  10205765703, 10534805566, 10863125924, 11190726777, 11517608125, 11843769968, 12169212305, 12493935137, 12817938464, 13141222286,
  13463786603, 13785631414, 14106756720, 14427162521, 14746848817, 15065815607, 15384062892, 15701590672, 16018398946, 16334487715,
  16649856979, 16964506737, 17278436990, 17591647737, 17904138979, 18215910716, 18526962947, 18837295673, 19146908893, 19455802608,
  19763976817, 20071431521, 20378166719, 20684182412, 20989478599, 21294055281, 21597912457, 21901050128, 22203468293, 22505166953,
  22806146107, 23106405756, 23405945899, 23704766537, 24002867669, 24300249296, 24596911418, 24892854034, 25188077145, 25482580751,
  25776364851, 26069429446, 26361774536, 26653400121, 26944306200, 27234492774, 27523959843, 27812707407, 28100735466, 28388044021,
  28674633070, 28960502614, 29245652654, 29530083189, 29813794219, 30096785744, 30379057765, 30660610281, 30941443293, 31221556800,
  31500950803, 31779625301, 32057580295, 32334815784, 32611331769, 32887128250, 33162205226, 33436562698, 33710200666, 33983119130,
  34255318090, 34526797545, 34797557496, 35067597943, 35336918886, 35605520325, 35873402260, 36140564691, 36407007618, 36672731041,
  36937734960, 37202019375, 37465584285, 37728429691, 37990555593, 38251961991, 38512648885, 38772616275, 39031864160, 39290392541,
  39548201418, 39805290790, 40061660658, 40317311021, 40572241880, 40826453234, 41079945083, 41332717427, 41584770267, 41836103602,
  42086717432, 42336611756, 42585786575, 42834241889, 43081977698, 43328994001, 43575290799, 43820868091, 44065725877, 44309864157,
  44553282931, 44795982199, 45037961961, 45279222217, 45519762966, 45759584209, 45998685945, 46237068175, 46474730898, 46711674114,
  46947897823, 47183402025, 47418186720, 47652251908, 47885597589, 48118223763, 48350130430, 48581317589, 48811785241, 49041533385,
  49270562022, 49498871151, 49726460773, 49953330887, 50179481494, 50404912593, 50629624185, 50853616269, 51076888846, 51299441915,
  51521275477, 51742389532, 51962784080, 52182459121, 52401414655, 52619650682, 52837167202, 53053964215, 53270041722, 53485399722,
  53700038216, 53913957204, 54127156686, 54339636663, 54551397134, 54762438100, 54972759562, 55182361518, 55391243970, 55599406918,
  55806850362, 56013574302, 56219578738, 56424863671, 56629429101, 56833275028, 57036401453, 57238808376, 57440495797, 57641463716,
  57841712134, 58041241051, 58240050467, 58438140382, 58635510796, 58832161710, 59028093124, 59223305038, 59417797452, 59611570367,
  59804623782, 59996957698, 60188572115, 60379467033, 60569642451, 60759098370, 60947834790, 61135851711, 61323149133, 61509727056,
  61695585480, 61880724404, 62065143829, 62248843754, 62431824179, 62614085104, 62795626529, 62976448454, 63156550878, 63335933801,
  63514597223, 63692541143, 63869765561, 64046270477, 64222055890, 64397121800, 64571468206, 64745095108, 64918002506, 65090190398,
  65261658785, 65432407666, 65602437040, 65771746907, 65940337267, 66108208118, 66275359461, 66441791294, 66607503618, 66772496431,
  66936769733, 67100323524, 67263157803, 67425272569, 67586667822, 67747343561, 67907299786, 68066536497, 68225053693, 68382851373,
  68539929537, 68696288185, 68851927316, 69006846930, 69161047026, 69314527605, 69467288666, 69619330208, 69770652232, 69921254737,
  70071137724, 70220301192, 70368745141, 70516469571, 70663474482, 70809759875, 70955325749, 71100172105, 71244298943, 71387706263,
  71530394066, 71672362352, 71813611121, 71954140375, 72093950113, 72233040337, 72371411047, 72509062243, 72645993927, 72782206099,
  72917698761, 73052471913, 73186525556, 73319859692, 73452474321, 73584369445, 73715545065, 73846001182, 73975737798, 74104754914,
  74233052531, 74360630651, 74487489276, 74613628406, 74739048044, 74863748190, 74987728847, 75110990016, 75233531698, 75355353895,
  75476456608, 75596839839, 75716503590, 75835447862, 75953672656, 76071177974, 76187963817, 76304030186, 76419377083, 76534004508,
  76647912462, 76761100946, 76873569961, 76985319507, 77096349585, 77206660194, 77316251335, 77425123008, 77533275212, 77640707947,
  77747421213, 77853415008, 77958689332, 78063244183, 78167079561, 78270195463, 78372591889, 78474268836, 78575226303, 78675464287,
  78774982787, 78873781800, 78971861324, 79069221356, 79165861893, 79261782933, 79356984473, 79451466510, 79545229041, 79638272062,
  79730595571, 79822199565, 79913084040, 80003248993, 80092694420, 80181420319, 80269426686, 80356713518, 80443280811, 80529128563,
  80614256770, 80698665429, 80782354537, 80865324091, 80947574088, 81029104525, 81109915400, 81190006710, 81269378453, 81348030626,
  81425963228, 81503176256, 81579669709, 81655443584, 81730497881, 81804832598, 81878447735, 81951343290, 82023519263, 82094975654,
  82165712462, 82235729688, 82305027332, 82373605395, 82441463877, 82508602780, 82575022105, 82640721854, 82705702029, 82769962632,
  82833503666, 82896325134, 82958427038, 83019809383, 83080472171, 83140415407, 83199639095, 83258143239, 83315927845, 83372992917,
  83429338460, 83484964480, 83539870983, 83594057975, 83647525462, 83700273451, 83752301949, 83803610962, 83854200497, 83904070562,
  83953221164, 84001652311, 84049364010, 84096356270, 84142629098, 84188182502, 84233016490, 84277131070, 84320526251, 84363202040,
  84405158446, 84446395476, 84486913139, 84526711442, 84565790392, 84604149997, 84641790264, 84678711200, 84714912812, 84750395106,
  84785158088, 84819201763, 84852526136, 84885131211, 84917016992, 84948183482, 84978630684, 85008358599, 85037367228, 85065656572,
  85093226629, 85120077397, 85146208873, 85171621052, 85196313929, 85220287496, 85243541745, 85266076665, 85287892245, 85308988471,
  85329365328, 85349022799, 85367960867, 85386179513, 85403678718, 85420458461, 85436518722, 85451859479, 85466480710, 85480382394,
  85493564507, 85506027028, 85517769933, 85528793201, 85539096809, 85548680735, 85557544958, 85565689457, 85573114211, 85579819200,
  85585804404, 85591069806, 85595615387, 85599441130, 85602547020, 85604933041, 85606599179, 85607545422, 85607771757, 85607278174,
  85606064663, 85604131216, 85601477826, 85598104487, 85594011195, 85589197947, 85583664741, 85577411577, 85570438455, 85562745379,
  85554332352, 85545199380, 85535346470, 85524773631, 85513480873, 85501468208, 85488735649, 85475283211, 85461110909, 85446218762,
  85430606788, 85414275008, 85397223444, 85379452119, 85360961057, 85341750285, 85321819829, 85301169718, 85279799981, 85257710649,
  85234901754, 85211373328, 85187125404, 85162158017, 85136471202, 85110064996, 85082939435, 85055094557, 85026530400, 84997247002,
  84967244403, 84936522641, 84905081757, 84872921790, 84840042780, 84806444768, 84772127792, 84737091893, 84701337110, 84664863482,
  84627671047, 84589759843, 84551129907, 84511781276, 84471713984, 84430928066, 84389423554, 84347200481, 84304258876, 84260598767,
  84216220181, 84171123143, 84125307675, 84078773797, 84031521526, 83983550878, 83934861865, 83885454497, 83835328779, 83784484713,
  83732922299, 83680641532, 83627642403, 83573924898, 83519489000, 83464334686, 83408461929, 83351870695, 83294560946, 83236532636,
  83177785715, 83118320125, 83058135801, 82997232670, 82935610653, 82873269662, 82810209599, 82746430359, 82681931825, 82616713871,
  82550776360, 82484119143, 82416742058, 82348644931, 82279827573, 82210289781, 82140031334, 82069051993, 81997351538, 81924929768,
  81851786498, 81777921559, 81703334799, 81628026081, 81551995289, 81475242318, 81397767077, 81319569490, 81240649495, 81161007043,
  81080642099, 80999554641, 80917744659, 80835212154, 80751957141, 80667979645, 80583279701, 80497857356, 80411712667, 80324845701,
  80237256533, 80148945248, 80059911940, 79970156712, 79879679672, 79788480939, 79696560637, 79603918898, 79510555860, 79416471668,
  79321666473, 79226140430, 79129893700, 79032926449, 78935238847, 78836831068, 78737703291, 78637855697, 78537288475, 78436001828,
  78333995958, 78231271071, 78127827372, 78023665067, 77918784362, 77813185463, 77706868576, 77599833910, 77492081673, 77383612071,
  77274425307, 77164521582, 77053901094, 76942564038, 76830510604, 76717740981, 76604255351, 76490053892, 76375136778, 76259504177,
  76143156251, 76026093156, 75908315042, 75789822055, 75670614335, 75550692012, 75430055209, 75308704039, 75186638606, 75063859006,
  74940365323, 74816157632, 74691235996, 74565600466, 74439251082, 74312187872, 74184410850, 74055920017, 73926715361, 73796796857,
  73666164461, 73534818116, 73402757747, 73269983263, 73136494555, 73002291496, 72867373941, 72731741723, 72595394656, 72458332533,
  72320555125, 72182062181, 72042853425, 71902928557, 71762287251, 71620929155, 71478853889, 71336061046, 71192550187, 71048320845,
  70903372519, 70757704675, 70611316744, 70464208120, 70316378159, 70167826175, 70018551442, 69868553188, 69717830597, 69566382803,
  69414208889, 69261307884, 69107678760, 68953320427, 68798231732, 68642411452, 68485858292, 68328570877, 68170547747, 68011787352,
  67852288040, 67692048050, 67531065501, 67369338376, 67206864504, 67043641543, 66879666937, 66714942810, 66549471329, 66383254542,
  66216294335, 66048592642, 65880151358, 65710973062, 65541058972, 65370410915, 65199030680, 65026920019, 64854080647, 64680514241,
  64506222442, 64331206852, 64155468991, 63979010386, 63801832528, 63623936869, 63445324824, 63265997770, 63085956998, 62905203809,
  62723739465, 62541565190, 62358682170, 62175091502, 61990794294, 61805791616, 61620084497, 61433673927, 61246560857, 61058746197,
  60870230818, 60681015496, 60491101021, 60300488142, 60109177566, 59917169959, 59724465945, 59531066781, 59336974239, 59142188685,
  58946710554, 58750540123, 58553677623, 58356123360, 58157877475, 57958940063, 57759311905, 57558992996, 57357983284, 57156282669,
  56953891003, 56750808088, 56547033676, 56342567601, 56137409512, 55931559005, 55725015624, 55517778998, 55309848560, 55101223688,
  54891903848, 54681888301, 54471176694, 54259768316, 54047662243, 53834857489, 53621353005, 53407147677, 53192240485, 52976630178,
  52760315437, 52543294871, 52325567016, 52107130508, 51887983729, 51668124985, 51447552499, 51226264676, 51004259710, 50781535304,
  50558089492, 50333920119, 50109024761, 49883401211, 49657046817, 49429959221, 49202135508, 48973572951, 48744268622, 48514219454,
  48283422282, 48051873780, 47819570450, 47586508675, 47352684686, 47118094553, 46882734195, 46646599312, 46409685608, 46171988393,
  45933502769, 45694223617, 45454145583, 45213263061, 44971570180, 44729060781, 44485728403, 44241566254, 43996567276, 43750723912,
  43504028189, 43256471679, 43008045453, 42758740030, 42508545322, 42257450560, 42005444247, 41752513965, 41498646308, 41243826725,
  40988039319, 40731266605, 40473489140, 40214685081, 39954829518, 39693892753, 39432480340, 39170600201, 38908238957, 38645377622,
  38382024141, 38118175631, 37853922788, 37589091311, 37323761486, 37057930302, 36791594705, 36524751601, 36257397851, 35989530274,
  35721145643, 35452234784, 35182800283, 34912838773, 34642346836, 34371321006, 34099757762, 33827647343, 33554992321, 33281789014,
  33008033697, 32733722562, 32458845287, 32183404431, 31907396030, 31630816028, 31353660317, 31075924722, 30797605000, 30518696834,
  30239188910, 29959083701, 29678376670, 29397063197, 29115138582, 28832598044, 28549524489, 28265986295, 27981802123, 27696981586,
  27411504405, 27125365080, 26838573398, 26551108271, 26262963905, 25974229418, 25684803616, 25394680319, 25103853251, 24812315975,
  24520061935, 24227084453, 23933393827, 23638965895, 23343793535, 23047869431, 22751204137, 22453771974, 22155565152, 21856594378,
  21556832715, 21256329356, 20955037442, 20652928718, 20349994178, 20046224544, 19741610320, 19436162616, 19129850520, 18822663752,
  18514591770, 18205623695, 17895770838, 17584999184, 17273296878, 16960651731, 16647085485, 16332568990, 16017036863, 15700529652,
  15383020885, 15064473446, 14744913196, 14424279974, 14102609204, 13779826490, 13455953034, 13130960044, 12804826697, 12477537084,
  12149066931, 11819390761, 11488489676, 11156340042, 10822917360, 10488197904, 10152149365, 9814767705, 9475997594, 9135807204,
  8794162975, 8451029174, 8106367606, 7760138492, 7412298276, 7062801533, 6711598924, 6358649003, 6003879906, 5647229834,
  5288631760, 4928012161, 4565290348, 4200377895, 3833176242, 3463579827, 3091457556, 2716668465, 2339050450, 1958413927,
  1574536374, 1187146131, 795911419, 400411773, 0]

private def c170_m0 : List Nat :=
[0, 299089580, 597572967, 895450087, 1192720867, 1489385234, 1785443115, 2080894436, 2375739125, 2669977109,
  2963608316, 3256632673, 3549050109, 3840860551, 4132063928, 4422660168, 4712649200, 5002030953, 5290805356, 5578972338,
  5866531828, 6153483757, 6439828053, 6725564647, 7010693469, 7295214450, 7579127520, 7862432609, 8145129649, 8427218571,
  8708699306, 8989571786, 9269835942, 9549491707, 9828539012, 10106977790, 10384807974, 10662029496, 10938642289, 11214646287,
  11490041423, 11764827630, 12039004843, 12312572995, 12585532020, 12857881853, 13129622429, 13400753683, 13671275549, 13941187964,
  14210490862, 14479184179, 14747267852, 15014741816, 15281606008, 15547860365, 15813504824, 16078539322, 16342963796, 16606778183,
  16869982422, 17132576451, 17394560208, 17655933631, 17916696659, 18176849231, 18436391287, 18695322766, 18953643608, 19211353752,
  19468453139, 19724941710, 19980819405, 20236086165, 20490741931, 20744786645, 20998220248, 21251042683, 21503253891, 21754853815,
  22005842398, 22256219583, 22505985312, 22755139530, 23003682180, 23251613206, 23498932552, 23745640163, 23991735983, 24237219958,
  24482092033, 24726352153, 24970000264, 25213036312, 25455460243, 25697272004, 25938471542, 26179058804, 26419033737, 26658396288,
  26897146406, 27135284038, 27372809133, 27609721639, 27846021505, 28081708681, 28316783115, 28551244757, 28785093557, 29018329465,
  29250952431, 29482962406, 29714359341, 29945143187, 30175313895, 30404871416, 30633815702, 30862146706, 31089864379, 31316968674,
  31543459543, 31769336939, 31994600816, 32219251126, 32443287824, 32666710863, 32889520196, 33111715778, 33333297563, 33554265506,
  33774619562, 33994359685, 34213485830, 34431997952, 34649896007, 34867179951, 35083849739, 35299905327, 35515346671, 35730173727,
  35944386451, 36157984800, 36370968731, 36583338200, 36795093164, 37006233581, 37216759408, 37426670602, 37635967121, 37844648923,
  38052715965, 38260168206, 38467005604, 38673228117, 38878835704, 39083828324, 39288205935, 39491968497, 39695115969, 39897648311,
  40099565482, 40300867442, 40501554151, 40701625569, 40901081657, 41099922375, 41298147684, 41495757545, 41692751920, 41889130769,
  42084894055, 42280041739, 42474573784, 42668490152, 42861790805, 43054475706, 43246544819, 43437998107, 43628835533, 43819057061,
  44008662655, 44197652279, 44386025898, 44573783477, 44760924982, 44947450377, 45133359628, 45318652702, 45503329564, 45687390181,
  45870834520, 46053662548, 46235874233, 46417469543, 46598448445, 46778810908, 46958556901, 47137686393, 47316199354, 47494095753,
  47671375560, 47848038746, 48024085281, 48199515137, 48374328285, 48548524696, 48722104343, 48895067199, 49067413237, 49239142429,
  49410254750, 49580750173, 49750628673, 49919890224, 50088534802, 50256562382, 50423972940, 50590766452, 50756942895, 50922502245,
  51087444481, 51251769580, 51415477520, 51578568280, 51741041838, 51902898174, 52064137268, 52224759100, 52384763650, 52544150900,
  52702920830, 52861073422, 53018608659, 53175526522, 53331826995, 53487510060, 53642575701, 53797023903, 53950854649, 54104067924,
  54256663713, 54408642002, 54560002776, 54710746022, 54860871726, 55010379875, 55159270456, 55307543456, 55455198863, 55602236666,
  55748656853, 55894459412, 56039644333, 56184211605, 56328161218, 56471493162, 56614207427, 56756304004, 56897782883, 57038644055,
  57178887512, 57318513245, 57457521246, 57595911507, 57733684020, 57870838777, 58007375771, 58143294994, 58278596439, 58413280099,
  58547345967, 58680794036, 58813624299, 58945836750, 59077431382, 59208408188, 59338767162, 59468508297, 59597631586, 59726137023,
  59854024601, 59981294313, 60107946153, 60233980113, 60359396186, 60484194364, 60608374640, 60731937006, 60854881454, 60977207976,
  61098916563, 61220007205, 61340479894, 61460334619, 61579571370, 61698190135, 61816190904, 61933573664, 62050338402, 62166485105,
  62282013759, 62396924350, 62511216862, 62624891281, 62737947591, 62850385776, 62962205820, 63073407707, 63183991421, 63293956946,
  63403304265, 63512033362, 63620144221, 63727636826, 63834511161, 63940767210, 64046404958, 64151424389, 64255825489, 64359608243,
  64462772637, 64565318657, 64667246290, 64768555523, 64869246343, 64969318739, 65068772699, 65167608213, 65265825270, 65363423861,
  65460403977, 65556765610, 65652508753, 65747633398, 65842139540, 65936027174, 66029296295, 66121946899, 66213978983, 66305392546,
  66396187586, 66486364102, 66575922096, 66664861568, 66753182521, 66840884958, 66927968882, 67014434299, 67100281215, 67185509636,
  67270119570, 67354111026, 67437484013, 67520238541, 67602374622, 67683892269, 67764791494, 67845072312, 67924734738, 68003778789,
  68082204481, 68160011832, 68237200861, 68313771588, 68389724034, 68465058220, 68539774169, 68613871904, 68687351450, 68760212832,
  68832456076, 68904081209, 68975088259, 69045477254, 69115248224, 69184401199, 69252936210, 69320853289, 69388152468, 69454833781,
  69520897261, 69586342944, 69651170865, 69715381060, 69778973566, 69841948421, 69904305662, 69966045329, 70027167461, 70087672098,
  70147559280, 70206829049, 70265481446, 70323516512, 70380934290, 70437734823, 70493918153, 70549484324, 70604433379, 70658765363,
  70712480319, 70765578291, 70818059323, 70869923459, 70921170744, 70971801222, 71021814938, 71071211935, 71119992258, 71168155950,
  71215703055, 71262633616, 71308947677, 71354645279, 71399726465, 71444191277, 71488039755, 71531271940, 71573887872, 71615887589,
  71657271130, 71698038533, 71738189833, 71777725067, 71816644268, 71854947470, 71892634705, 71929706004, 71966161396, 72002000909,
  72037224570, 72071832404, 72105824434, 72139200681, 72171961165, 72204105903, 72235634912, 72266548204, 72296845791, 72326527682,
  72355593883, 72384044397, 72411879226, 72439098369, 72465701820, 72491689572, 72517061614, 72541817931, 72565958505, 72589483315,
  72612392336, 72634685538, 72656362887, 72677424346, 72697869872, 72717699417, 72736912929, 72755510350, 72773491617, 72790856660,
  72807605404, 72823737767, 72839253661, 72854152989, 72868435648, 72882101525, 72895150500, 72907582443, 72919397233, 72930594758,
  72941174917, 72951137623, 72960482796, 72969210365, 72977320266, 72984812446, 72991686857, 72997943461, 73003582226, 73008603129,
  73013006154, 73016791292, 73019958540, 73022507904, 73024439395, 73025753032, 73026448839, 73026526847, 73025987093, 73024829620,
  73023054476, 73020661716, 73017651400, 73014023595, 73009778372, 73004915808, 72999435985, 72993338990, 72986624913, 72979293850,
  72971345902, 72962781172, 72953599768, 72943801802, 72933387391, 72922356654, 72910709714, 72898446697, 72885567734, 72872072958,
  72857962506, 72843236517, 72827895132, 72811938496, 72795366758, 72778180068, 72760378577, 72741962438, 72722931808, 72703286843,
  72683027703, 72662154549, 72640667543, 72618566849, 72595852631, 72572525054, 72548584285, 72524030492, 72498863842, 72473084504,
  72446692646, 72419688437, 72392072046, 72363843642, 72335003394, 72305551469, 72275488035, 72244813260, 72213527309, 72181630348,
  72149122542, 72116004054, 72082275046, 72047935677, 72012986107, 71977426492, 71941256988, 71904477747, 71867088923, 71829090674,
  71790483153, 71751266511, 71711440896, 71671006452, 71629963320, 71588311637, 71546051536, 71503183149, 71459706603, 71415622022,
  71370929523, 71325629220, 71279721220, 71233205627, 71186082538, 71138352046, 71090014237, 71041069192, 70991516985, 70941357685,
  70890591353, 70839218045, 70787237809, 70734650689, 70681456721, 70627655934, 70573248348, 70518233976, 70462612823, 70406384885,
  70349550149, 70292108593, 70234060186, 70175404888, 70116142648, 70056273406, 69995797092, 69934713624, 69873022910, 69810724848,
  69747819323, 69684306208, 69620185364, 69555456639, 69490119869, 69424174875, 69357621465, 69290459433, 69222688558, 69154308604,
  69085319319, 69015720436, 68945511670, 68874692719, 68803263264, 68731222967, 68658571471, 68585308400, 68511433356, 68436945923,
  68361845661, 68286132108, 68209804778, 68132863161, 68055306720, 67977134893, 67898347089, 67818942687, 67738921037, 67658281457,
  67577023232, 67495145610, 67412647803, 67329528983, 67245788281, 67161424783, 67076437528, 66990825506, 66904587652, 66817722843,
  66730229892, 66642107543, 66553354466, 66463969244, 66373950366, 66283296213, 66192005033, 66100078293, 66007517439, 65914324262,
  65820500703, 65726048135, 65630967912, 65535261346, 65438929755, 65341974438, 65244396674, 65146197726, 65047378810, 64947941151,
  64847885954, 64747214406, 64645927675, 64544026884, 64441513110, 64338387465, 64234651096, 64130305023, 64025350219, 63919787749,
  63813618631, 63706843892, 63599464681, 63491481929, 63382896519, 63273709345, 63163921339, 63053533355, 62942546228, 62830960774,
  62718777789, 62605998049, 62492622342, 62378651436, 62264086048, 62148926876, 62033174629, 61916829995, 61799893706, 61682366410,
  61564248640, 61445540972, 61326243962, 61206358697, 61085885231, 60964824090, 60843175780, 60720940786, 60598119571, 60474712578,
  60350720228, 60226142920, 60100980998, 59975234818, 59848904715, 59721991001, 59594493966, 59466413878, 59337750945, 59208505390,
  59078677413, 58948267190, 58817274875, 58685700558, 58553544346, 58420806320, 58287486538, 58153585033, 58019101813, 57884036862,
  57748390137, 57612161530, 57475350948, 57337958271, 57199983353, 57061426021, 56922286076, 56782563806, 56642259901, 56501373979,
  56359905718, 56217854678, 56075220388, 55932002440, 55788200302, 55643813411, 55498841733, 55353284639, 55207141465, 55060411516,
  54913094063, 54765188342, 54616693554, 54467608966, 54317933707, 54167666869, 54016807506, 53865354740, 53713307547, 53560664863,
  53407425693, 53253588890, 53099153602, 52944118707, 52788482924, 52632244925, 52475403336, 52317956735, 52159903774, 52001242931,
  51841972631, 51682091249, 51521597102, 51360488586, 51198763906, 51036421206, 50873458571, 50709874224, 50545666227, 50380832269,
  50215370291, 50049278090, 49882553258, 49715193552, 49547196389, 49378559410, 49209279831, 49039355009, 48868782148, 48697558345,
  48525680621, 48353145871, 48179950857, 48006092251, 47831566604, 47656370343, 47480499776, 47303951043, 47126720282, 46948803328,
  46770195854, 46590893359, 46410891159, 46230184372, 46048767910, 45866636459, 45683784467, 45500206126, 45315895415, 45130845927,
  44945050927, 44758503325, 44571195638, 44383119952, 44194267878, 44004630493, 43814198305, 43622961104, 43430907906, 43238026834,
  43044304960, 42849728114, 42654280599, 42457944839, 42260700844, 42062524556, 41863960467, 41665006837, 41465723505, 41266137716,
  41066155050, 40865773704, 40664987589, 40463799131, 40262206470, 40060207725, 39857800997, 39654979977, 39451747117, 39248100457,
  39044038014, 38839557787, 38634653231, 38429317715, 38223558283, 38017382061, 37810768437, 37603710553, 37396224957, 37188304756,
  36979952490, 36771189849, 36561981057, 36352318970, 36142206079, 35931649813, 35720637966, 35509168108, 35297237770, 35084844475,
  34871985704, 34658664010, 34444876845, 34230616455, 34015880184, 33800670620, 33584985074, 33368831467, 33152196416, 32935060935,
  32717432962, 32499309614, 32280781583, 32061674566, 31842068846, 31621961409, 31401349198, 31180229116, 30958598021, 30736452728,
  30513790008, 30290600682, 30066887334, 29842646593, 29617875038, 29392569199, 29166725552, 28940334332, 28713398107, 28485913192,
  28257875858, 28029282293, 27800122170, 27570398045, 27340105949, 27109241823, 26877801554, 26645780962, 26413175800, 26179981747,
  25946187483, 25711795477, 25476801186, 25241199986, 25004987172, 24768157958, 24530795244, 24292967403, 24054493090, 23815381912,
  23575613585, 23335182602, 23094098744, 22852340917, 22609903321, 22366875066, 22123154953, 21878736794, 21633614306, 21387781044,
  21141230445, 20893955823, 20645967469, 20397241211, 20147769920, 19897546271, 19646580810, 19394847847, 19142339583, 18889066717,
  18635002301, 18380195518, 18124599497, 17868185973, 17610945928, 17352870073, 17093948900, 16834193506, 16573572966, 16312076986,
  16049695012, 15786416148, 15522251691, 15257167611, 14991152036, 14724192761, 14456311510, 14187479114, 13917630172, 13646805212,
  13374977740, 13102110621, 12828229690, 12553274764, 12277281242, 12000174702, 11721976318, 11442657269, 11162196702, 10880578675,
  10597778880, 10313771804, 10028538511, 9742055326, 9454297706, 9165241881, 8874855490, 8583134444, 8290023355, 7995490333,
  7699501754, 7402021812, 7103012235, 6802433158, 6500240933, 6196390032, 5890831003, 5583522274, 5274391842, 4963377749,
  4650412789, 4335423234, 4018328160, 3699038864, 3377456461, 3053474999, 2726962907, 2397778622, 2065759274, 1730714255,
  1392419611, 1050601534, 704924663, 354961370, 0]

private def c170_out : List Nat :=
[0, 293894038, 587188118, 879882215, 1171976303, 1463470356, 1754364349, 2044658256, 2334352053, 2623445714,
  2911939213, 3199832526, 3487125627, 3773818491, 4059911093, 4345403409, 4630295413, 4914587081, 5198278388, 5481369309,
  5763859819, 6045749894, 6327039509, 6607728640, 6887817262, 7167305351, 7446192883, 7724479834, 8002166179, 8279251894,
  8555736955, 8831621339, 9106905021, 9381587978, 9655670186, 9929151621, 10202032259, 10474312077, 10745991052, 11017069160,
  11287546378, 11557422683, 11826698051, 12095372459, 12363445885, 12630918305, 12897789697, 13164060037, 13429729303, 13694797473,
  13959264524, 14223130433, 14486395178, 14749058737, 15011121088, 15272582209, 15533442077, 15793700671, 16053357969, 16312413949,
  16570868589, 16828721868, 17085973764, 17342624256, 17598673323, 17854120944, 18108967097, 18363211762, 18616854917, 18869896542,
  19122336616, 19374175119, 19625412030, 19876047329, 20126080995, 20375513008, 20624343349, 20872571997, 21120198932, 21367224135,
  21613647586, 21859469265, 22104689153, 22349307231, 22593323479, 22836737878, 23079550410, 23321761055, 23563369795, 23804376611,
  24044781484, 24284584396, 24523785328, 24762384262, 25000381180, 25237776064, 25474568896, 25710759659, 25946348334, 26181334904,
  26415719351, 26649501658, 26882681808, 27115259783, 27347235567, 27578609142, 27809380491, 28039549598, 28269116446, 28498081018,
  28726443298, 28954203269, 29181360915, 29407916220, 29633869167, 29859219740, 30083967924, 30308113702, 30531657058, 30754597977,
  30976936443, 31198672440, 31419805953, 31640336966, 31860265464, 32079591431, 32298314852, 32516435711, 32733953994, 32950869685,
  33167182768, 33382893229, 33598001052, 33812506222, 34026408724, 34239708543, 34452405663, 34664500070, 34875991748, 35086880682,
  35297166857, 35506850258, 35715930870, 35924408678, 36132283666, 36339555820, 36546225124, 36752291563, 36957755122, 37162615786,
  37366873540, 37570528369, 37773580257, 37976029190, 38177875152, 38379118129, 38579758105, 38779795065, 38979228995, 39178059879,
  39376287702, 39573912450, 39770934107, 39967352659, 40163168091, 40358380388, 40552989535, 40746995517, 40940398320, 41133197930,
  41325394331, 41516987509, 41707977450, 41898364140, 42088147564, 42277327708, 42465904558, 42653878100, 42841248320, 43028015204,
  43214178738, 43399738909, 43584695703, 43769049107, 43952799107, 44135945690, 44318488843, 44500428553, 44681764808, 44862497594,
  45042626899, 45222152711, 45401075017, 45579393806, 45757109065, 45934220782, 46110728946, 46286633546, 46461934570, 46636632006,
  46810725844, 46984216073, 47157102683, 47329385663, 47501065003, 47672140692, 47842612721, 48012481080, 48181745760, 48350406751,
  48518464045, 48685917632, 48852767504, 49019013652, 49184656069, 49349694746, 49514129675, 49677960849, 49841188260, 50003811901,
  50165831765, 50327247846, 50488060137, 50648268632, 50807873325, 50966874210, 51125271281, 51283064533, 51440253961, 51596839560,
  51752821325, 51908199252, 52062973337, 52217143575, 52370709963, 52523672497, 52676031174, 52827785991, 52978936944, 53129484031,
  53279427250, 53428766598, 53577502073, 53725633673, 53873161397, 54020085242, 54166405208, 54312121293, 54457233496, 54601741817,
  54745646254, 54888946807, 55031643476, 55173736260, 55315225160, 55456110175, 55596391305, 55736068551, 55875141913, 56013611391,
  56151476986, 56288738698, 56425396528, 56561450477, 56696900545, 56831746734, 56965989043, 57099627474, 57232662028, 57365092705,
  57496919505, 57628142430, 57758761480, 57888776655, 58018187956, 58146995383, 58275198937, 58402798617, 58529794423, 58656186354,
  58781974410, 58907158590, 59031738893, 59155715318, 59279087863, 59401856525, 59524021303, 59645582193, 59766539193, 59886892298,
  60006641505, 60125786809, 60244328205, 60362265686, 60479599247, 60596328880, 60712454578, 60827976331, 60942894131, 61057207967,
  61170917829, 61284023705, 61396525583, 61508423450, 61619717293, 61730407099, 61840492855, 61949974546, 62058852158, 62167125676,
  62274795086, 62381860372, 62488321520, 62594178515, 62699431342, 62804079987, 62908124434, 63011564669, 63114400677, 63216632444,
  63318259955, 63419283197, 63519702156, 63619516819, 63718727172, 63817333203, 63915334900, 64012732251, 64109525245, 64205713871,
  64301298119, 64396277979, 64490653441, 64584424497, 64677591138, 64770153357, 64862111147, 64953464502, 65044213416, 65134357884,
  65223897902, 65312833466, 65401164573, 65488891221, 65576013408, 65662531134, 65748444398, 65833753202, 65918457547, 66002557435,
  66086052869, 66168943853, 66251230391, 66332912489, 66413990154, 66494463392, 66574332211, 66653596619, 66732256626, 66810312242,
  66887763477, 66964610344, 67040852855, 67116491023, 67191524862, 67265954387, 67339779613, 67413000557, 67485617236, 67557629667,
  67629037869, 67699841861, 67770041663, 67839637296, 67908628781, 67977016139, 68044799393, 68111978567, 68178553684, 68244524768,
  68309891845, 68374654940, 68438814079, 68502369290, 68565320599, 68627668034, 68689411624, 68750551397, 68811087383, 68871019611,
  68930348111, 68989072914, 69047194051, 69104711552, 69161625449, 69217935774, 69273642558, 69328745833, 69383245631, 69437141985,
  69490434927, 69543124488, 69595210702, 69646693600, 69697573214, 69747849577, 69797522720, 69846592675, 69895059473, 69942923145,
  69990183722, 70036841233, 70082895709, 70128347179, 70173195672, 70217441215, 70261083836, 70304123562, 70346560419, 70388394432,
  70429625624, 70470254019, 70510279639, 70549702506, 70588522638, 70626740055, 70664354774, 70701366811, 70737776180, 70773582894,
  70808786965, 70843388402, 70877387213, 70910783403, 70943576977, 70975767937, 71007356283, 71038342012, 71068725119, 71098505597,
  71127683436, 71156258624, 71184231145, 71211600981, 71238368111, 71264532510, 71290094151, 71315053002, 71339409028, 71363162191,
  71386312448, 71408859753, 71430804054, 71452145296, 71472883419, 71493018358, 71512550043, 71531478398, 71549803342, 71567524788,
  71584642642, 71601156804, 71617067168, 71632373619, 71647076035, 71661174285, 71674668231, 71687557723, 71699842622, 71711522797,
  71722598128, 71733068508, 71742933837, 71752194025, 71760848989, 71768898653, 71776342951, 71783181823, 71789415217, 71795043089,
  71800065401, 71804482123, 71808293231, 71811498708, 71814098545, 71816092737, 71817481287, 71818264203, 71818441500, 71818013198,
  71816979323, 71815339906, 71813094985, 71810244602, 71806788807, 71802727652, 71798061195, 71792789499, 71786912631, 71780430663,
  71773343670, 71765651732, 71757354933, 71748453360, 71738947104, 71728836260, 71718120927, 71706801206, 71694877201, 71682349021,
  71669216778, 71655480584, 71641140556, 71626196812, 71610649476, 71594498672, 71577744525, 71560387162, 71542426713, 71523863310,
  71504697085, 71484928172, 71464556708, 71443582829, 71422006673, 71399828379, 71377048086, 71353665935, 71329682068, 71305096625,
  71279909748, 71254121578, 71227732257, 71200741927, 71173150729, 71144958803, 71116166290, 71086773330, 71056780061, 71026186621,
  70994993147, 70963199774, 70930806637, 70897813868, 70864221597, 70830029954, 70795239066, 70759849057, 70723860054, 70687272185,
  70650085576, 70612300351, 70573916628, 70534934524, 70495354151, 70455175619, 70414399031, 70373024492, 70331052100, 70288481950,
  70245314132, 70201548731, 70157185826, 70112225491, 70066667796, 70020512805, 69973760576, 69926411161, 69878464605, 69829920949,
  69780780226, 69731042463, 69680707679, 69629775890, 69578247103, 69526121319, 69473398529, 69420078718, 69366161861, 69311647926,
  69256536872, 69200828648, 69144523195, 69087620443, 69030120314, 68972022719, 68913327558, 68854034721, 68794144089, 68733655530,
  68672568901, 68610884046, 68548600798, 68485718976, 68422238388, 68358158826, 68293480070, 68228201885, 68162324022, 68095846216,
  68028768187, 67961089639, 67892810260, 67823929719, 67754447668, 67684363741, 67613677553, 67542388700, 67470496756, 67398001275,
  67324901790, 67251197811, 67176888824, 67101974290, 67026453645, 66950326298, 66873591630, 66796248993, 66718297708, 66639737065,
  66560566321, 66480784697, 66400391376, 66319385503, 66237766181, 66155532469, 66072683378, 65989217870, 65905134852, 65820433173,
  65735111619, 65649168908, 65562603680, 65475414492, 65387599805, 65299157973, 65210087217, 65120388955, 65030064587, 64939115856,
  64847544656, 64755352314, 64662540138, 64569109394, 64475061354, 64380397271, 64285118380, 64189225898, 64092720997, 63995604857,
  63897878639, 63799543486, 63700600523, 63601050829, 63500895438, 63400135419, 63298771877, 63196805789, 63094238087, 62991069793,
  62887301884, 62782935345, 62677971284, 62572410591, 62466254110, 62359502693, 62252157232, 62144218541, 62035687415, 61926564631,
  61816850946, 61706547098, 61595653835, 61484171886, 61372101930, 61259444627, 61146200648, 61032370644, 60917955309, 60802955254,
  60687370975, 60571203012, 60454451883, 60337118639, 60219203298, 60100706351, 59981628268, 59861969498, 59741730469, 59620911589,
  59499513243, 59377535797, 59254979559, 59131844852, 59008131976, 58883841210, 58758972810, 58633527010, 58507503986, 58380903928,
  58253727002, 58125973352, 57997643098, 57868736300, 57739253031, 57609193342, 57478557258, 57347344780, 57215555886, 57083190528,
  56950248632, 56816730059, 56682634686, 56547962362, 56412712911, 56276886131, 56140481791, 56003500151, 55865941870, 55727806538,
  55589093803, 55449803196, 55309934218, 55169486431, 55028459275, 54886852159, 54744665021, 54601897202, 54458548013, 54314616730,
  54170102596, 54025004820, 53879322576, 53733055104, 53586201505, 53438760845, 53290732152, 53142114521, 52992906902, 52843108204,
  52692717407, 52541733338, 52390155120, 52237981605, 52085211486, 51931843410, 51777875978, 51623307744, 51468137334, 51312363202,
  51155983749, 50998997325, 50841402223, 50683196815, 50524379282, 50364947744, 50204900263, 50044235038, 49882950108, 49721043139,
  49558512048, 49395354610, 49231568393, 49067151132, 48902100222, 48736413281, 48570087503, 48403120224, 48235508624, 48067249779,
  47898340688, 47728778224, 47558559129, 47387680052, 47216137524, 47043927950, 46871047618, 46697492646, 46523259152, 46348342950,
  46172739692, 45996444858, 45819453743, 45641761445, 45463362856, 45284252641, 45104425230, 44923874794, 44742595293, 44560580300,
  44377823062, 44194316468, 44010053018, 43825024778, 43639223339, 43452639761, 43265264533, 43077087425, 42888097435, 42698282669,
  42507630180, 42316125780, 42123753754, 41930496507, 41736334033, 41541242255, 41345762676, 41149893556, 40953694734, 40757193456,
  40560295301, 40362998466, 40165296862, 39967192914, 39768684763, 39569770529, 39370448311, 39170711802, 38970563453, 38770001303,
  38569023371, 38367627655, 38165807609, 37963556604, 37760881682, 37557789970, 37354260857, 37150287484, 36945886398, 36741050708,
  36535782953, 36330104823, 36123980541, 35917402964, 35710374584, 35502902828, 35294975491, 35086590144, 34877744317, 34668435533,
  34458661272, 34248424089, 34037721434, 33826545554, 33614893794, 33402768740, 33190167705, 32977098608, 32763548068, 32549497097,
  32334953635, 32119914797, 31904471277, 31688448771, 31471927562, 31254904635, 31037376935, 30819341363, 30600794778, 30381733996,
  30162155786, 29942050971, 29721422134, 29500265904, 29278578860, 29056357532, 28833598396, 28610291687, 28386439973, 28162039569,
  27937086746, 27711577691, 27485502079, 27258862465, 27031654880, 26803875265, 26575519507, 26346583426, 26117062774, 25886953231,
  25656243478, 25424935983, 25193026203, 24960509514, 24727381211, 24493636507, 24259358304, 24024614973, 23789225171, 23553198504,
  23316514688, 23079168216, 22841168869, 22602495553, 22363142468, 22123198724, 21882563121, 21641229472, 21399191494, 21156442742,
  20912976653, 20668786542, 20423882698, 20178240951, 19931854171, 19684715033, 19436834082, 19188185630, 18938761877, 18688573522,
  18437593617, 18185871344, 17933359834, 17680030820, 17425875286, 17170883942, 16915047279, 16658376395, 16400840366, 16142428897,
  15883131433, 15622937080, 15361857134, 15099857565, 14836926501, 14573051736, 14308254995, 14042507110, 13775742678, 13508002229,
  13239259268, 12969476659, 12698680239, 12426809824, 12153900813, 11879878784, 11604764911, 11328530373, 11051154317, 10772620801,
  10492905517, 10211982951, 9929834169, 9646435495, 9361762386, 9075791071, 8788489191, 8499852656, 8209826078, 7918377567,
  7625473499, 7331078068, 7035153002, 6737658436, 6438550722, 6137784331, 5835309813, 5531085595, 5225039673, 4917110091,
  4607229641, 4295324597, 3981314033, 3665109248, 3346611356, 3025714405, 2702286823, 2376187049, 2047252212, 1715291703,
  1380081570, 1041348003, 698755642, 351876859, 0]

private def c171_out : List Nat :=
[0, 291554492, 582512941, 872875331, 1162641648, 1451811877, 1740386004, 2028364014, 2315745892, 2602531624,
  2888721195, 3174314591, 3459311798, 3743712800, 4027517584, 4310726135, 4593338438, 4875354480, 5156774246, 5437597721,
  5717824892, 5997455744, 6276490262, 6554928433, 6832770242, 7110015676, 7386664720, 7662717360, 7938173582, 8213033372,
  8487296717, 8760963602, 9034034013, 9306507936, 9578385358, 9849666265, 10120350643, 10390438478, 10659929757, 10928824466,
  11197122591, 11464824119, 11731929037, 11998437331, 12264348987, 12529663992, 12794382333, 13058503997, 13322028970, 13584957239,
  13847288791, 14109023613, 14370161692, 14630703015, 14890647569, 15149995341, 15408746318, 15666900488, 15924457838, 16181418355,
  16437782027, 16693548841, 16948718785, 17203291846, 17457268012, 17710647270, 17963429609, 18215615016, 18467203479, 18718194986,
  18968589526, 19218387086, 19467587654, 19716191219, 19964197769, 20211607292, 20458419777, 20704635212, 20950253586, 21195274888,
  21439699106, 21683526229, 21926756245, 22169389144, 22411424915, 22652863546, 22893705027, 23133949347, 23373596495, 23612646461,
  23851099234, 24088954803, 24326213158, 24562874289, 24798938185, 25034404835, 25269274230, 25503546360, 25737221214, 25970298782,
  26202779055, 26434662022, 26665947674, 26896636000, 27126726991, 27356220638, 27585116930, 27813415858, 28041117413, 28268221585,
  28494728364, 28720637742, 28945949708, 29170664254, 29394781370, 29618301047, 29841223275, 30063548046, 30285275350, 30506405178,
  30726937520, 30946872368, 31166209712, 31384949544, 31603091854, 31820636632, 32037583870, 32253933559, 32469685689, 32684840251,
  32899397235, 33113356633, 33326718435, 33539482632, 33751649214, 33963218172, 34174189496, 34384563177, 34594339205, 34803517571,
  35012098265, 35220081277, 35427466598, 35634254218, 35840444127, 36046036315, 36251030773, 36455427490, 36659226457, 36862427664,
  37065031101, 37267036758, 37468444625, 37669254691, 37869466947, 38069081383, 38268097989, 38466516755, 38664337670, 38861560725,
  39058185910, 39254213214, 39449642628, 39644474141, 39838707743, 40032343425, 40225381176, 40417820987, 40609662847, 40800906747,
  40991552677, 41181600627, 41371050587, 41559902547, 41748156498, 41935812430, 42122870334, 42309330200, 42495192019, 42680455782,
  42865121479, 43049189101, 43232658639, 43415530084, 43597803427, 43779478659, 43960555772, 44141034757, 44320915605, 44500198308,
  44678882858, 44856969246, 45034457465, 45211347507, 45387639364, 45563333028, 45738428492, 45912925748, 46086824789, 46260125609,
  46432828200, 46604932555, 46776438668, 46947346533, 47117656143, 47287367492, 47456480574, 47624995383, 47792911913, 47960230159,
  48126950116, 48293071779, 48458595143, 48623520203, 48787846954, 48951575392, 49114705513, 49277237313, 49439170788, 49600505934,
  49761242748, 49921381226, 50080921366, 50239863164, 50398206618, 50555951725, 50713098483, 50869646890, 51025596944, 51180948643,
  51335701985, 51489856969, 51643413594, 51796371858, 51948731761, 52100493302, 52251656480, 52402221295, 52552187746, 52701555834,
  52850325558, 52998496919, 53146069917, 53293044553, 53439420827, 53585198740, 53730378293, 53874959486, 54018942321, 54162326799,
  54305112921, 54447300689, 54588890104, 54729881167, 54870273881, 55010068246, 55149264265, 55287861939, 55425861270, 55563262259,
  55700064909, 55836269221, 55971875197, 56106882838, 56241292147, 56375103124, 56508315772, 56640930092, 56772946085, 56904363752,
  57035183094, 57165404113, 57295026809, 57424051182, 57552477233, 57680304962, 57807534369, 57934165454, 58060198216, 58185632654,
  58310468766, 58434706551, 58558346007, 58681387132, 58803829922, 58925674374, 59046920484, 59167568248, 59287617660, 59407068715,
  59525921407, 59644175729, 59761831673, 59878889230, 59995348391, 60111209146, 60226471484, 60341135394, 60455200864, 60568667881,
  60681536431, 60793806502, 60905478079, 61016551148, 61127025695, 61236901705, 61346179163, 61454858053, 61562938361, 61670420071,
  61777303168, 61883587637, 61989273462, 62094360628, 62198849120, 62302738923, 62406030023, 62508722404, 62610816053, 62712310955,
  62813207096, 62913504464, 63013203045, 63112302826, 63210803795, 63308705940, 63406009250, 63502713714, 63598819322, 63694326063,
  63789233928, 63883542909, 63977252997, 64070364185, 64162876465, 64254789831, 64346104278, 64436819800, 64526936392, 64616454051,
  64705372774, 64793692558, 64881413402, 64968535305, 65055058266, 65140982285, 65226307364, 65311033505, 65395160710, 65478688983,
  65561618328, 65643948750, 65725680254, 65806812846, 65887346534, 65967281326, 66046617230, 66125354256, 66203492413, 66281031713,
  66357972167, 66434313787, 66510056586, 66585200578, 66659745777, 66733692199, 66807039859, 66879788774, 66951938961, 67023490437,
  67094443221, 67164797333, 67234552791, 67303709616, 67372267829, 67440227452, 67507588506, 67574351014, 67640514999, 67706080485,
  67771047495, 67835416055, 67899186190, 67962357925, 68024931287, 68086906302, 68148282996, 68209061397, 68269241532, 68328823430,
  68387807118, 68446192624, 68503979977, 68561169206, 68617760339, 68673753405, 68729148434, 68783945454, 68838144494, 68891745583,
  68944748749, 68997154022, 69048961430, 69100171001, 69150782763, 69200796744, 69250212971, 69299031471, 69347252271, 69394875397,
  69441900875, 69488328729, 69534158984, 69579391663, 69624026789, 69668064384, 69711504469, 69754347065, 69796592190, 69838239863,
  69879290101, 69919742920, 69959598334, 69998856357, 70037517000, 70075580274, 70113046188, 70149914749, 70186185963, 70221859833,
  70256936361, 70291415547, 70325297389, 70358581882, 70391269020, 70423358794, 70454851192, 70485746201, 70516043804, 70545743981,
  70574846710, 70603351966, 70631259720, 70658569940, 70685282591, 70711397634, 70736915027, 70761834723, 70786156671, 70809880817,
  70833007101, 70855535459, 70877465823, 70898798118, 70919532265, 70939668179, 70959205770, 70978144940, 70996485586, 71014227598,
  71031370858, 71047915241, 71063860613, 71079206832, 71093953746, 71108101212, 71121649096, 71134597273, 71146945629, 71158694061,
  71169842474, 71180390781, 71190338903, 71199686769, 71208434315, 71216581484, 71224128227, 71231074502, 71237420273, 71243165512,
  71248310197, 71252854312, 71256797848, 71260140802, 71262883177, 71265024981, 71266566229, 71267506941, 71267847143, 71267586864,
  71266726141, 71265265017, 71263203538, 71260541756, 71257279726, 71253417510, 71248955172, 71243892782, 71238230412, 71231968139,
  71225106044, 71217644211, 71209582728, 71200921687, 71191661181, 71181801308, 71171342169, 71160283868, 71148626511, 71136370208,
  71123515070, 71110061210, 71096008747, 71081357799, 71066108487, 71050260932, 71033815258, 71016771591, 70999130058, 70980890787,
  70962053908, 70942619551, 70922587848, 70901958931, 70880732933, 70858909988, 70836490230, 70813473794, 70789860814, 70765651424,
  70740845759, 70715443953, 70689446140, 70662852453, 70635663025, 70607877988, 70579497473, 70550521610, 70520950528, 70490784355,
  70460023216, 70428667236, 70396716537, 70364171241, 70331031466, 70297297329, 70262968947, 70228046441, 70192529928, 70156419523,
  70119715336, 70082417475, 70044526044, 70006041143, 69966962868, 69927291314, 69887026571, 69846168725, 69804717857, 69762674043,
  69720037354, 69676807855, 69632985607, 69588570666, 69543563080, 69497962892, 69451770140, 69404984855, 69357607062, 69309636779,
  69261074017, 69211918782, 69162171073, 69111830882, 69060898192, 69009372980, 68957255212, 68904544847, 68851241836, 68797346120,
  68742857631, 68687776292, 68632102016, 68575834706, 68518974254, 68461520543, 68403473444, 68344832819, 68285598516, 68225770373,
  68165348214, 68104331852, 68042721086, 67980515702, 67917715473, 67854320156, 67790329496, 67725743221, 67660561044, 67594782663,
  67528407759, 67461435996, 67393867019, 67325700457, 67256935918, 67187572993, 67117611251, 67047050241, 66975889491, 66904128506,
  66831766767, 66758803731, 66685238830, 66611071469, 66536301026, 66460926849, 66384948257, 66308364537, 66231174943, 66153378694,
  66074974973, 65995962922, 65916341644, 65836110197, 65755267593, 65673812793, 65591744707, 65509062185, 65425764016, 65341848919,
  65257315540, 65172162440, 65086388086, 64999990839, 64912968928, 64825323748, 64737056676, 64648169071, 64558662634, 64468539215,
  64377800101, 64286446561, 64194479821, 64101901115, 64008711657, 63914912644, 63820505255, 63725490625, 63629869897, 63533644195,
  63436814626, 63339382277, 63241348193, 63142713372, 63043478848, 62943645691, 62843214843, 62742187202, 62640563757, 62538345450,
  62435533234, 62332128181, 62228131150, 62123542951, 62018364406, 61912596374, 61806239637, 61699294961, 61591763090, 61483644751,
  61374940652, 61265651511, 61155778027, 61045320850, 60934280611, 60822657951, 60710453493, 60597667902, 60484301761, 60370355539,
  60255829748, 60140724880, 60025041955, 59908780967, 59791942381, 59674526640, 59556534168, 59437965367, 59318820620, 59199100287,
  59078804709, 58957934170, 58836488968, 58714469379, 58591875658, 58468708038, 58344966730, 58220651887, 58095763676, 57970302241,
  57844267704, 57717660163, 57590479656, 57462726236, 57334399931, 57205500747, 57076028664, 56945983639, 56815365604, 56684174466,
  56552410067, 56420072263, 56287160885, 56153675739, 56019616603, 55884983229, 55749775856, 55613995120, 55477640594, 55340711908,
  55203208578, 55065130088, 54926475985, 54787245693, 54647438606, 54507054643, 54366093132, 54224553368, 54082434614, 53939736099,
  53796457019, 53652596535, 53508153873, 53363128122, 53217518335, 53071323528, 52924542784, 52777175041, 52629219198, 52480674223,
  52331538932, 52181812436, 52031493576, 51880581037, 51729073456, 51576969426, 51424267491, 51270966269, 51117064205, 50962559694,
  50807451077, 50651736643, 50495414755, 50338483588, 50180941257, 50022785817, 49864015463, 49704628228, 49544621775, 49383994017,
  49222742725, 49060865466, 48898359972, 48735223635, 48571454072, 48407048476, 48242004182, 48076318371, 47909988120, 47743010428,
  47575382171, 47407100093, 47238160846, 47068560965, 46898296859, 46727364822, 46555760978, 46383481451, 46210522064, 46036878477,
  45862546179, 45687520476, 45511796478, 45335369090, 45158232992, 44980382628, 44801812187, 44622515647, 44442486601, 44261718318,
  44080203712, 43897935307, 43714905199, 43531105010, 43346525834, 43161158197, 42974991911, 42788016019, 42600218676, 42411586993,
  42222106844, 42031762587, 41840536709, 41648409299, 41455356400, 41261917432, 41068090663, 40873874353, 40679328341, 40484479873,
  40289234527, 40093590501, 39897541707, 39701090569, 39504235228, 39306973803, 39109304395, 38911220695, 38712725155, 38513815815,
  38314490692, 38114747785, 37914580549, 37713982354, 37512960242, 37311521340, 37109645037, 36907324474, 36704576198, 36501393318,
  36297778372, 36093753051, 35889281579, 35684356812, 35478981242, 35273162296, 35066887769, 34860155231, 34652962214, 34445306240,
  34237184789, 34028600415, 33819550570, 33610027500, 33400028549, 33189556305, 32978608079, 32767191792, 32555294061, 32342895900,
  32130005247, 31916619219, 31702828508, 31488458811, 31273590412, 31058220295, 30842345405, 30625962643, 30409068868, 30191660895,
  29973735495, 29755283489, 29536307462, 29316804042, 29096769808, 28876201289, 28655094963, 28433441063, 28211242158, 27988494564,
  27765194550, 27541338305, 27316915502, 27091928697, 26866373922, 26640247116, 26413544167, 26186260896, 25958393054, 25729936321,
  25500879378, 25271224693, 25040967723, 24810103844, 24578628351, 24346536457, 24113911063, 23880820542, 23647083549, 23412709692,
  23177678685, 22941985022, 22705638484, 22468617977, 22230917701, 21992626766, 21753643973, 21513963134, 21273577966, 21032482024,
  20790668745, 20548131443, 20304880409, 20060891472, 19816157501, 19570671172, 19324443031, 19077447389, 18829676446, 18581140901,
  18331813805, 18081744342, 17830885642, 17579209438, 17326706713, 17073368178, 16819184325, 16564166251, 16308283032, 16051524373,
  15793879719, 15535338175, 15275911038, 15015564279, 14754286024, 14492064069, 14228920138, 13964825062, 13699713440, 13433625800,
  13166535649, 12898405850, 12629262240, 12359044634, 12087788432, 11815419213, 11541958149, 11267376421, 10991653174, 10714772467,
  10436709992, 10157440236, 9876944263, 9595198398, 9312178099, 9027859594, 8742210523, 8455226797, 8166853028, 7877057327,
  7585806068, 7293063447, 6998791190, 6702949433, 6405494528, 6106380947, 5805559239, 5502987831, 5198594719, 4892317947,
  4584090307, 4273838073, 3961480319, 3646928344, 3330083261, 3010839119, 2689064347, 2364617382, 2037335354, 1707027655,
  1373470331, 1036389574, 695450023, 350224050, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 974 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 844 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118140006 119055820 1000000 tailC_130_1024 844 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 776934408685 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    776934408685 * 915814 ^ 300 ≤ 3 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 974, (runPrimalTours 974 130 1024 300 (gsInitList180 974)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 974) (b := 130) (epsP := 1024) (s_sub_b := 844) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118140006) (bp := 119055820) (p := 915814) (q := 1000000)
    (D := 1000000000) (A := 776934408685) (B := 3) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 974 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 804) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 974 170 44000 7 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 804) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 974 170 44000 21 u130 = c170_out := by
  have ha0 : runPrimalTours 974 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 974 170 44000 21 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 974 170 44000 t u130) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 974 170 44000 14 7 u130).trans
        ((congrArg (runPrimalTours 974 170 44000 7) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 974 171 44000 6 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 803) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 974 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 974 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 290087099 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 974 W14_D_FIN W14_EPS_172 (runCone 974 w14OuterCone c171_out) = 290087099 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 290087099 D24 (56831973 * 56831973) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 974 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 974 974 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 974 974 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 974, (gsSchedUQ24_180 974 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 974 w14OuterStages = (runPrimalTours 974 171 W14_EPS_172 6 (runPrimalTours 974 170 W14_EPS_172 21 (runPrimalTours 974 130 W14_EPS_PRE 300 (gsInitList180 974)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 974 w14OuterStages = (runPrimalTours 974 171 44000 6 (runPrimalTours 974 170 44000 21 (runPrimalTours 974 130 1024 300 (gsInitList180 974)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 974, (runPrimalTours 974 170 44000 21 (runPrimalTours 974 130 1024 300 (gsInitList180 974))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 974 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 974) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 974) (le_refl 974)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 974) (le_refl 974)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 290087099 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 974 W14_D_FIN W14_EPS_172
            (runCone 974 w14OuterCone (gsSchedUQ24_180 974 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 974 W14_D_FIN W14_EPS_172 (runCone 974 w14OuterCone c171_out) := hmono_n
      _ = 290087099 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((290087099 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((56831973 * 56831973 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
