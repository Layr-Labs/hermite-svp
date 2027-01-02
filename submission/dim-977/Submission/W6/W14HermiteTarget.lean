import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 977` Hermite Multiplier (`gamma = 58391320 / 10000 = 5839.132000`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x21 -> 171x6` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `290995355` (`gamma_exact = 5839.131699 <= 5839.132000`).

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
def W14_GAMMA_NUM : Nat := 58391320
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
[0, 2465266688, 4925481600, 7380644736, 9830756096, 12275815680, 14715823488, 17150779520, 19580683776, 22005536256,
  24425336960, 26840085888, 29249783040, 31654428416, 34054022016, 36448563840, 38838053888, 41222492160, 43601878656, 45976213376,
  48345496320, 50709727488, 53068906880, 55423034496, 57772110336, 60116134400, 62455106688, 64789027200, 67117895936, 69441712896,
  71760478080, 74074191488, 76382853120, 78686462976, 80985021056, 83278527360, 85566981888, 87850384640, 90128735616, 92402034816,
  94670282240, 96933477888, 99191621760, 101444713856, 103692754176, 105935742720, 108173679488, 110406564480, 112634397696, 114857179136,
  117074908800, 119287586688, 121495212800, 123697787136, 125895309696, 128087780480, 130275199488, 132457566720, 134634882176, 136807145856,
  138974357760, 141136517888, 143293626240, 145445682816, 147592687616, 149734640640, 151871541888, 154003391360, 156130189056, 158251934976,
  160368629120, 162480271488, 164586862080, 166688400896, 168784887936, 170876323200, 172962706688, 175044038400, 177120318336, 179191546496,
  181257722880, 183318847488, 185374920320, 187425941376, 189471910656, 191512828160, 193548693888, 195579507840, 197605270016, 199625980416,
  201641639040, 203652245888, 205657800960, 207658304256, 209653755776, 211644155520, 213629503488, 215609799680, 217585044096, 219555236736,
  221520377600, 223480466688, 225435504000, 227385489536, 229330423296, 231270305280, 233205135488, 235134913920, 237059640576, 238979315456,
  240893938560, 242803509888, 244708029440, 246607497216, 248501913216, 250391277440, 252275589888, 254154850560, 256029059456, 257898216576,
  259762321920, 261621375488, 263475377280, 265324327296, 267168225536, 269007072000, 270840866688, 272669609600, 274493300736, 276311940096,
  278125527680, 279934063488, 281737547520, 283535979776, 285329360256, 287117688960, 288900965888, 290679191040, 292452364416, 294220486016,
  295983555840, 297741573888, 299494540160, 301242454656, 302985317376, 304723128320, 306455887488, 308183594880, 309906250496, 311623854336,
  313336406400, 315043906688, 316746355200, 318443751936, 320136096896, 321823390080, 323505631488, 325182821120, 326854958976, 328522045056,
  330184079360, 331841061888, 333492992640, 335139871616, 336781698816, 338418474240, 340050197888, 341676869760, 343298489856, 344915058176,
  346526574720, 348133039488, 349734452480, 351330813696, 352922123136, 354508380800, 356089586688, 357665740800, 359236843136, 360802893696,
  362363892480, 363919839488, 365470734720, 367016578176, 368557369856, 370093109760, 371623797888, 373149434240, 374670018816, 376185551616,
  377696032640, 379201461888, 380701839360, 382197165056, 383687438976, 385172661120, 386652831488, 388127950080, 389598016896, 391063031936,
  392522995200, 393977906688, 395427766400, 396872574336, 398312330496, 399747034880, 401176687488, 402601288320, 404020837376, 405435334656,
  406844780160, 408249173888, 409648515840, 411042806016, 412432044416, 413816231040, 415195365888, 416569448960, 417938480256, 419302459776,
  420661387520, 422015263488, 423364087680, 424707860096, 426046580736, 427380249600, 428708866688, 430032432000, 431350945536, 432664407296,
  433972817280, 435276175488, 436574481920, 437867736576, 439155939456, 440439090560, 441717189888, 442990237440, 444258233216, 445521177216,
  446779069440, 448031909888, 449279698560, 450522435456, 451760120576, 452992753920, 454220335488, 455442865280, 456660343296, 457872769536,
  459080144000, 460282466688, 461479737600, 462671956736, 463859124096, 465041239680, 466218303488, 467390315520, 468557275776, 469719184256,
  470876040960, 472027845888, 473174599040, 474316300416, 475452950016, 476584547840, 477711093888, 478832588160, 479949030656, 481060421376,
  482166760320, 483268047488, 484364282880, 485455466496, 486541598336, 487622678400, 488698706688, 489769683200, 490835607936, 491896480896,
  492952302080, 494003071488, 495048789120, 496089454976, 497125069056, 498155631360, 499181141888, 500201600640, 501217007616, 502227362816,
  503232666240, 504232917888, 505228117760, 506218265856, 507203362176, 508183406720, 509158399488, 510128340480, 511093229696, 512053067136,
  513007852800, 513957586688, 514902268800, 515841899136, 516776477696, 517706004480, 518630479488, 519549902720, 520464274176, 521373593856,
  522277861760, 523177077888, 524071242240, 524960354816, 525844415616, 526723424640, 527597381888, 528466287360, 529330141056, 530188942976,
  531042693120, 531891391488, 532735038080, 533573632896, 534407175936, 535235667200, 536059106688, 536877494400, 537690830336, 538499114496,
  539302346880, 540100527488, 540893656320, 541681733376, 542464758656, 543242732160, 544015653888, 544783523840, 545546342016, 546304108416,
  547056823040, 547804485888, 548547096960, 549284656256, 550017163776, 550744619520, 551467023488, 552184375680, 552896676096, 553603924736,
  554306121600, 555003266688, 555695360000, 556382401536, 557064391296, 557741329280, 558413215488, 559080049920, 559741832576, 560398563456,
  561050242560, 561696869888, 562338445440, 562974969216, 563606441216, 564232861440, 564854229888, 565470546560, 566081811456, 566688024576,
  567289185920, 567885295488, 568476353280, 569062359296, 569643313536, 570219216000, 570790066688, 571355865600, 571916612736, 572472308096,
  573022951680, 573568543488, 574109083520, 574644571776, 575175008256, 575700392960, 576220725888, 576736007040, 577246236416, 577751414016,
  578251539840, 578746613888, 579236636160, 579721606656, 580201525376, 580676392320, 581146207488, 581610970880, 582070682496, 582525342336,
  582974950400, 583419506688, 583859011200, 584293463936, 584722864896, 585147214080, 585566511488, 585980757120, 586389950976, 586794093056,
  587193183360, 587587221888, 587976208640, 588360143616, 588739026816, 589112858240, 589481637888, 589845365760, 590204041856, 590557666176,
  590906238720, 591249759488, 591588228480, 591921645696, 592250011136, 592573324800, 592891586688, 593204796800, 593512955136, 593816061696,
  594114116480, 594407119488, 594695070720, 594977970176, 595255817856, 595528613760, 595796357888, 596059050240, 596316690816, 596569279616,
  596816816640, 597059301888, 597296735360, 597529117056, 597756446976, 597978725120, 598195951488, 598408126080, 598615248896, 598817319936,
  599014339200, 599206306688, 599393222400, 599575086336, 599751898496, 599923658880, 600090367488, 600252024320, 600408629376, 600560182656,
  600706684160, 600848133888, 600984531840, 601115878016, 601242172416, 601363415040, 601479605888, 601590744960, 601696832256, 601797867776,
  601893851520, 601984783488, 602070663680, 602151492096, 602227268736, 602297993600, 602363666688, 602424288000, 602479857536, 602530375296,
  602575841280, 602616255488, 602651617920, 602681928576, 602707187456, 602727394560, 602742549888, 602752653440, 602757705216, 602757705216,
  602752653440, 602742549888, 602727394560, 602707187456, 602681928576, 602651617920, 602616255488, 602575841280, 602530375296, 602479857536,
  602424288000, 602363666688, 602297993600, 602227268736, 602151492096, 602070663680, 601984783488, 601893851520, 601797867776, 601696832256,
  601590744960, 601479605888, 601363415040, 601242172416, 601115878016, 600984531840, 600848133888, 600706684160, 600560182656, 600408629376,
  600252024320, 600090367488, 599923658880, 599751898496, 599575086336, 599393222400, 599206306688, 599014339200, 598817319936, 598615248896,
  598408126080, 598195951488, 597978725120, 597756446976, 597529117056, 597296735360, 597059301888, 596816816640, 596569279616, 596316690816,
  596059050240, 595796357888, 595528613760, 595255817856, 594977970176, 594695070720, 594407119488, 594114116480, 593816061696, 593512955136,
  593204796800, 592891586688, 592573324800, 592250011136, 591921645696, 591588228480, 591249759488, 590906238720, 590557666176, 590204041856,
  589845365760, 589481637888, 589112858240, 588739026816, 588360143616, 587976208640, 587587221888, 587193183360, 586794093056, 586389950976,
  585980757120, 585566511488, 585147214080, 584722864896, 584293463936, 583859011200, 583419506688, 582974950400, 582525342336, 582070682496,
  581610970880, 581146207488, 580676392320, 580201525376, 579721606656, 579236636160, 578746613888, 578251539840, 577751414016, 577246236416,
  576736007040, 576220725888, 575700392960, 575175008256, 574644571776, 574109083520, 573568543488, 573022951680, 572472308096, 571916612736,
  571355865600, 570790066688, 570219216000, 569643313536, 569062359296, 568476353280, 567885295488, 567289185920, 566688024576, 566081811456,
  565470546560, 564854229888, 564232861440, 563606441216, 562974969216, 562338445440, 561696869888, 561050242560, 560398563456, 559741832576,
  559080049920, 558413215488, 557741329280, 557064391296, 556382401536, 555695360000, 555003266688, 554306121600, 553603924736, 552896676096,
  552184375680, 551467023488, 550744619520, 550017163776, 549284656256, 548547096960, 547804485888, 547056823040, 546304108416, 545546342016,
  544783523840, 544015653888, 543242732160, 542464758656, 541681733376, 540893656320, 540100527488, 539302346880, 538499114496, 537690830336,
  536877494400, 536059106688, 535235667200, 534407175936, 533573632896, 532735038080, 531891391488, 531042693120, 530188942976, 529330141056,
  528466287360, 527597381888, 526723424640, 525844415616, 524960354816, 524071242240, 523177077888, 522277861760, 521373593856, 520464274176,
  519549902720, 518630479488, 517706004480, 516776477696, 515841899136, 514902268800, 513957586688, 513007852800, 512053067136, 511093229696,
  510128340480, 509158399488, 508183406720, 507203362176, 506218265856, 505228117760, 504232917888, 503232666240, 502227362816, 501217007616,
  500201600640, 499181141888, 498155631360, 497125069056, 496089454976, 495048789120, 494003071488, 492952302080, 491896480896, 490835607936,
  489769683200, 488698706688, 487622678400, 486541598336, 485455466496, 484364282880, 483268047488, 482166760320, 481060421376, 479949030656,
  478832588160, 477711093888, 476584547840, 475452950016, 474316300416, 473174599040, 472027845888, 470876040960, 469719184256, 468557275776,
  467390315520, 466218303488, 465041239680, 463859124096, 462671956736, 461479737600, 460282466688, 459080144000, 457872769536, 456660343296,
  455442865280, 454220335488, 452992753920, 451760120576, 450522435456, 449279698560, 448031909888, 446779069440, 445521177216, 444258233216,
  442990237440, 441717189888, 440439090560, 439155939456, 437867736576, 436574481920, 435276175488, 433972817280, 432664407296, 431350945536,
  430032432000, 428708866688, 427380249600, 426046580736, 424707860096, 423364087680, 422015263488, 420661387520, 419302459776, 417938480256,
  416569448960, 415195365888, 413816231040, 412432044416, 411042806016, 409648515840, 408249173888, 406844780160, 405435334656, 404020837376,
  402601288320, 401176687488, 399747034880, 398312330496, 396872574336, 395427766400, 393977906688, 392522995200, 391063031936, 389598016896,
  388127950080, 386652831488, 385172661120, 383687438976, 382197165056, 380701839360, 379201461888, 377696032640, 376185551616, 374670018816,
  373149434240, 371623797888, 370093109760, 368557369856, 367016578176, 365470734720, 363919839488, 362363892480, 360802893696, 359236843136,
  357665740800, 356089586688, 354508380800, 352922123136, 351330813696, 349734452480, 348133039488, 346526574720, 344915058176, 343298489856,
  341676869760, 340050197888, 338418474240, 336781698816, 335139871616, 333492992640, 331841061888, 330184079360, 328522045056, 326854958976,
  325182821120, 323505631488, 321823390080, 320136096896, 318443751936, 316746355200, 315043906688, 313336406400, 311623854336, 309906250496,
  308183594880, 306455887488, 304723128320, 302985317376, 301242454656, 299494540160, 297741573888, 295983555840, 294220486016, 292452364416,
  290679191040, 288900965888, 287117688960, 285329360256, 283535979776, 281737547520, 279934063488, 278125527680, 276311940096, 274493300736,
  272669609600, 270840866688, 269007072000, 267168225536, 265324327296, 263475377280, 261621375488, 259762321920, 257898216576, 256029059456,
  254154850560, 252275589888, 250391277440, 248501913216, 246607497216, 244708029440, 242803509888, 240893938560, 238979315456, 237059640576,
  235134913920, 233205135488, 231270305280, 229330423296, 227385489536, 225435504000, 223480466688, 221520377600, 219555236736, 217585044096,
  215609799680, 213629503488, 211644155520, 209653755776, 207658304256, 205657800960, 203652245888, 201641639040, 199625980416, 197605270016,
  195579507840, 193548693888, 191512828160, 189471910656, 187425941376, 185374920320, 183318847488, 181257722880, 179191546496, 177120318336,
  175044038400, 172962706688, 170876323200, 168784887936, 166688400896, 164586862080, 162480271488, 160368629120, 158251934976, 156130189056,
  154003391360, 151871541888, 149734640640, 147592687616, 145445682816, 143293626240, 141136517888, 138974357760, 136807145856, 134634882176,
  132457566720, 130275199488, 128087780480, 125895309696, 123697787136, 121495212800, 119287586688, 117074908800, 114857179136, 112634397696,
  110406564480, 108173679488, 105935742720, 103692754176, 101444713856, 99191621760, 96933477888, 94670282240, 92402034816, 90128735616,
  87850384640, 85566981888, 83278527360, 80985021056, 78686462976, 76382853120, 74074191488, 71760478080, 69441712896, 67117895936,
  64789027200, 62455106688, 60116134400, 57772110336, 55423034496, 53068906880, 50709727488, 48345496320, 45976213376, 43601878656,
  41222492160, 38838053888, 36448563840, 34054022016, 31654428416, 29249783040, 26840085888, 24425336960, 22005536256, 19580683776,
  17150779520, 14715823488, 12275815680, 9830756096, 7380644736, 4925481600, 2465266688, 0]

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
[0, 351702470, 702685435, 1052948895, 1402492850, 1751317300, 2099422245, 2446807685, 2793473621, 3139420052,
  3484646978, 3829154399, 4172942315, 4516010726, 4858359632, 5199989033, 5540898929, 5881089320, 6220560206, 6559311588,
  6897343465, 7234655837, 7571248704, 7907122066, 8242275923, 8576710275, 8910425122, 9243420464, 9575696301, 9907252633,
  10238089460, 10568206782, 10897604599, 11226282911, 11554241718, 11881481020, 12208000817, 12533801108, 12858881894, 13183243175,
  13506884951, 13829807222, 14152009988, 14473493248, 14794257003, 15114301253, 15433625998, 15752231237, 16070116971, 16387283200,
  16703729923, 17019457141, 17334464854, 17648753061, 17962321763, 18275170960, 18587300651, 18898710837, 19209401517, 19519372692,
  19828624361, 20137156525, 20444969183, 20752062336, 21058435983, 21364090125, 21669024761, 21973239892, 22276735517, 22579511637,
  22881568251, 23182905360, 23483522963, 23783421061, 24082599653, 24381058740, 24678798321, 24975818397, 25272118968, 25567700033,
  25862561593, 26156703648, 26450126197, 26742829241, 27034812780, 27326076814, 27616621342, 27906446365, 28195551883, 28483937896,
  28771604404, 29058551407, 29344778905, 29630286898, 29915075386, 30199144369, 30482493848, 30765123822, 31047034291, 31328225255,
  31608696715, 31888448670, 32167481121, 32445794067, 32723387509, 33000261446, 33276415879, 33551850808, 33826566232, 34100562152,
  34373838568, 34646395480, 34918232887, 35189350790, 35459749189, 35729428084, 35998387475, 36266627362, 36534147745, 36800948624,
  37067029999, 37332391870, 37597034236, 37860957098, 38124160456, 38386644310, 38648408660, 38909453506, 39169778848, 39429384686,
  39688271019, 39946437848, 40203885173, 40460612993, 40716621309, 40971910120, 41226479427, 41480329229, 41733459527, 41985870320,
  42237561608, 42488533391, 42738785669, 42988318442, 43237131710, 43485225473, 43732599731, 43979254483, 44225189730, 44470405471,
  44714901707, 44958678437, 45201735661, 45444073379, 45685691591, 45926590297, 46166769496, 46406229189, 46644969376, 46882990056,
  47120291230, 47356872897, 47592735057, 47827877710, 48062300856, 48296004495, 48528988627, 48761253252, 48992798370, 49223623980,
  49453730083, 49683116678, 49911783766, 50139731347, 50366959420, 50593467985, 50819257043, 51044326593, 51268676636, 51492307171,
  51715218199, 51937409720, 52158881733, 52379634239, 52599667238, 52818980729, 53037574713, 53255449190, 53472604160, 53689039624,
  53904755581, 54119752031, 54334028975, 54547586413, 54760424345, 54972542771, 55183941691, 55394621106, 55604581016, 55813821421,
  56022342321, 56230143717, 56437225608, 56643587995, 56849230879, 57054154259, 57258358136, 57461842510, 57664607381, 57866652750,
  58067978616, 58268584981, 58468471844, 58667639205, 58866087065, 59063815424, 59260824283, 59457113641, 59652683499, 59847533857,
  60041664715, 60235076073, 60427767932, 60619740291, 60810993151, 61001526511, 61191340372, 61380434734, 61568809597, 61756464961,
  61943400826, 62129617192, 62315114059, 62499891426, 62683949294, 62867287663, 63049906532, 63231805901, 63412985770, 63593446139,
  63773187008, 63952208376, 64130510243, 64308092608, 64484955472, 64661098834, 64836522693, 65011227050, 65185211903, 65358477253,
  65531023099, 65702849440, 65873956276, 66044343607, 66214011432, 66382959750, 66551188561, 66718697864, 66885487659, 67051557945,
  67216908722, 67381539989, 67545451746, 67708643992, 67871116726, 68032869948, 68193903658, 68354217855, 68513812538, 68672687707,
  68830843361, 68988279500, 69144996124, 69300993232, 69456270823, 69610828898, 69764667455, 69917786495, 70070186017, 70221866021,
  70372826507, 70523067475, 70672588924, 70821390854, 70969473265, 71116836158, 71263479532, 71409403387, 71554607723, 71699092541,
  71842857841, 71985903623, 72128229887, 72269836634, 72410723864, 72550891577, 72690339774, 72829068456, 72967077623, 73104367276,
  73240937416, 73376788044, 73511919160, 73646330765, 73780022861, 73912995448, 74045248527, 74176782100, 74307596168, 74437690732,
  74567065793, 74695721353, 74823657413, 74950873974, 75077371038, 75203148606, 75328206680, 75452545261, 75576164351, 75699063951,
  75821244063, 75942704689, 76063445830, 76183467487, 76302769662, 76421352357, 76539215573, 76656359311, 76772783573, 76888488360,
  77003473673, 77117739513, 77231285882, 77344112780, 77456220208, 77567608166, 77678276656, 77788225677, 77897455230, 78005965315,
  78113755931, 78220827079, 78327178758, 78432810967, 78537723706, 78641916973, 78745390768, 78848145089, 78950179935, 79051495304,
  79152091195, 79251967606, 79351124534, 79449561978, 79547279935, 79644278402, 79740557377, 79836116858, 79930956842, 80025077325,
  80118478305, 80211159779, 80303121744, 80394364197, 80484887134, 80574690552, 80663774448, 80752138819, 80839783661, 80926708972,
  81012914747, 81098400984, 81183167679, 81267214829, 81350542432, 81433150484, 81515038982, 81596207923, 81676657304, 81756387123,
  81835397377, 81913688064, 81991259181, 82068110726, 82144242698, 82219655094, 82294347913, 82368321154, 82441574815, 82514108895,
  82585923394, 82657018311, 82727393645, 82797049397, 82865985567, 82934202155, 83001699161, 83068476587, 83134534434, 83199872703,
  83264491396, 83328390515, 83391570062, 83454030040, 83515770451, 83576791299, 83637092587, 83696674319, 83755536499, 83813679131,
  83871102219, 83927805768, 83983789783, 84039054270, 84093599234, 84147424681, 84200530617, 84252917048, 84304583981, 84355531422,
  84405759379, 84455267858, 84504056867, 84552126413, 84599476503, 84646107146, 84692018349, 84737210120, 84781682467, 84825435399,
  84868468923, 84910783047, 84952377780, 84993253129, 85033409103, 85072845709, 85111562955, 85149560849, 85186839398, 85223398609,
  85259238489, 85294359045, 85328760282, 85362442207, 85395404825, 85427648141, 85459172159, 85489976884, 85520062318, 85549428464,
  85578075323, 85606002896, 85633211183, 85659700183, 85685469894, 85710520313, 85734851436, 85758463256, 85781355767, 85803528960,
  85824982824, 85845717348, 85865732517, 85885028317, 85903604732, 85921461744, 85938599334, 85955017482, 85970716169, 85985695374,
  85999955075, 86013495250, 86026315877, 86038416934, 86049798398, 86060460247, 86070402458, 86079625009, 86088127879, 86095911046,
  86102974488, 86109318185, 86114942117, 86119846265, 86124030610, 86127495134, 86130239821, 86132264654, 86133569619, 86134154701,
  86134019887, 86133165166, 86131590526, 86129295959, 86126281456, 86122547010, 86118092615, 86112918267, 86107023962, 86100409699,
  86093075478, 86085021300, 86076247167, 86066753084, 86056539056, 86045605090, 86033951195, 86021577381, 86008483660, 85994670045,
  85980136550, 85964883192, 85948909988, 85932216958, 85914804122, 85896671501, 85877819119, 85858247001, 85837955172, 85816943660,
  85795212493, 85772761700, 85749591312, 85725701360, 85701091877, 85675762897, 85649714454, 85622946583, 85595459320, 85567252703,
  85538326768, 85508681554, 85478317100, 85447233444, 85415430626, 85382908685, 85349667662, 85315707596, 85281028527, 85245630495,
  85209513540, 85172677701, 85135123016, 85096849525, 85057857265, 85018146273, 84977716585, 84936568237, 84894701262, 84852115694,
  84808811564, 84764788902, 84720047737, 84674588095, 84628410000, 84581513475, 84533898540, 84485565213, 84436513509, 84386743440,
  84336255015, 84285048240, 84233123118, 84180479648, 84127117825, 84073037639, 84018239078, 83962722124, 83906486754, 83849532940,
  83791860650, 83733469844, 83674360478, 83614532500, 83553985853, 83492720472, 83430736285, 83368033212, 83304611164, 83240470045,
  83175609748, 83110030158, 83043731148, 82976712580, 82908974306, 82840516165, 82771337982, 82701439568, 82630820719, 82559481215,
  82487420818, 82414639307, 82341136480, 82266912153, 82191966157, 82116298340, 82039908565, 81962796717, 81884962690, 81806406393,
  81727127750, 81647126698, 81566403190, 81484957190, 81402788675, 81319897636, 81236284075, 81151948006, 81066889453, 80981108453,
  80894605052, 80807379307, 80719431285, 80630761061, 80541368720, 80451254356, 80360418071, 80268859975, 80176580186, 80083578828,
  79989856033, 79895411939, 79800246691, 79704360439, 79607753340, 79510425554, 79412377247, 79313608589, 79214119754, 79113910920,
  79012982269, 78911333991, 78808966287, 78705879361, 78602073417, 78497548662, 78392305300, 78286343539, 78179663584, 78072265640,
  77964149917, 77855316623, 77745765964, 77635498144, 77524513363, 77412811819, 77300393706, 77187259216, 77073408536, 76958841850,
  76843559335, 76727561165, 76610847507, 76493418524, 76375274373, 76256415203, 76136841160, 76016552383, 75895549003, 75773831143,
  75651398916, 75528252427, 75404391770, 75279817031, 75154528284, 75028525592, 74901809006, 74774378566, 74646234300, 74517376222,
  74387804333, 74257518621, 74126519060, 73994805608, 73862378206, 73729236781, 73595381241, 73460811477, 73325527362, 73189528750,
  73052815475, 72915387352, 72777244173, 72638385709, 72498811708, 72358521895, 72217515970, 72075793607, 71933354454, 71790198132,
  71646324232, 71501732317, 71356421918, 71210392536, 71063643636, 70916174649, 70767984969, 70619073951, 70469440911, 70319085121,
  70168005811, 70016202163, 69863673312, 69710418342, 69556436281, 69401726100, 69246286711, 69090116960, 68933215624, 68775581407,
  68617212935, 68458108749, 68298267297, 68137686929, 67976365883, 67814302278, 67651494096, 67487939169, 67323635152, 67158579490,
  66992774306, 66826221769, 66658923926, 66490882663, 66322099913, 66152577572, 65982318219, 65811323073, 65639593960, 65467132669,
  65293940952, 65120020524, 64945373062, 64770000206, 64593903559, 64417084641, 64239544980, 64061286066, 63882309351, 63702616250,
  63522208140, 63341086312, 63159252066, 62976706666, 62793451335, 62609487259, 62424815535, 62239437271, 62053353536, 61866565360,
  61679073733, 61490879606, 61301983890, 61112387454, 60922091076, 60731095545, 60539401609, 60347009977, 60153921314, 59960136243,
  59765656022, 59570482424, 59374615813, 59178056626, 58980805138, 58782861582, 58584226263, 58384899322, 58184880854, 57984171639,
  57782771673, 57580680904, 57377899233, 57174426510, 56970262538, 56765407070, 56559859938, 56353620792, 56146689229, 55939064792,
  55730747109, 55521735615, 55312029687, 55101628790, 54890532187, 54678739524, 54466250089, 54253062959, 54039177149, 53824591609,
  53609305225, 53393316976, 53176625613, 52959229815, 52741128192, 52522319281, 52302801716, 52082573881, 51861634080, 51639980538,
  51417611659, 51194525636, 50970720174, 50746193305, 50520942875, 50294966460, 50068261854, 49840826404, 49612657751, 49383752982,
  49154109369, 48923723983, 48692593758, 48460715530, 48228085971, 47994701584, 47760558753, 47525653708, 47289982519, 47053541104,
  46816325165, 46578330404, 46339552133, 46099985453, 45859625245, 45618466155, 45376502576, 45133728639, 44890138184, 44645724749,
  44400481543, 44154401508, 43907477088, 43659700308, 43411062741, 43161555458, 42911168978, 42659893213, 42407717395, 42154630026,
  41900618688, 41645669974, 41389769335, 41132900873, 40875047102, 40616188581, 40356303466, 40095366846, 39833349025, 39570855555,
  39307894359, 39044452058, 38780509668, 38516075130, 38251145563, 37985811663, 37719899129, 37453488248, 37186576007, 36919159354,
  36651235194, 36382800388, 36113851755, 35844386068, 35574394152, 35303878595, 35032836029, 34761263036, 34489156149, 34216511849,
  33943320373, 33669584294, 33395299931, 33120463558, 32845071367, 32569113035, 32292591123, 32015501666, 31737840608, 31459603841,
  31180787190, 30901386411, 30621397189, 30340808209, 30059621944, 29777833856, 29495439326, 29212433655, 28928812060, 28644657448,
  28360038197, 28074772969, 27788871376, 27502313139, 27215092758, 26927220020, 26638673837, 26349448415, 26059632871, 25769126013,
  25477921660, 25186013536, 24893395204, 24600060107, 24306001569, 24011229887, 23715720898, 23419467481, 23122462320, 22824715970,
  22526202751, 22226914872, 21926863042, 21626020323, 21324435908, 21022062938, 20718873157, 20414857560, 20110006869, 19804311588,
  19497782827, 19190389675, 18882121851, 18572968813, 18262919682, 17951985768, 17640133058, 17327349696, 17013623493, 16698976190,
  16383378638, 16066765454, 15749177187, 15430587363, 15110958868, 14790317561, 14468603282, 14145851455, 13821987685, 13497033173,
  13170959127, 12843744724, 12515374055, 12185822846, 11855065619, 11523083478, 11189852788, 10855349049, 10519548537, 10182418941,
  9843956225, 9504105058, 9162833611, 8820108326, 8475893469, 8130150845, 7782840674, 7433919402, 7083341602, 6731057937,
  6377026959, 6021176806, 5663445678, 5303766547, 4942065892, 4578263023, 4212269514, 3843986804, 3473309333, 3100106006,
  2724235859, 2345536788, 1963819208, 1578860599, 1190389299, 798073531, 401492828, 0]

private def eVec130 : List Nat :=
[0, 3964930, 7926244, 11883904, 15837870, 19788106, 23734572, 27677230, 31616043, 35550973,
  39481981, 43409029, 47332081, 51251097, 55166042, 59076876, 62983563, 66886066, 70784346, 74678367,
  78568092, 82453483, 86334504, 90211117, 94083286, 97950975, 101814145, 105672762, 109526788, 113376187,
  117220922, 121060958, 124896258, 128726786, 132552506, 136373382, 140189378, 144000459, 147806588, 151607731,
  155403852, 159194915, 162980884, 166761726, 170537404, 174307883, 178073129, 181833107, 185587781, 189337117,
  193081081, 196819637, 200552752, 204280390, 208002518, 211719102, 215430107, 219135499, 222835245, 226529310,
  230217661, 233900264, 237577085, 241248092, 244913250, 248572527, 252225888, 255873302, 259514735, 263150153,
  266779525, 270402818, 274019998, 277631033, 281235891, 284834540, 288426947, 292013080, 295592907, 299166395,
  302733514, 306294231, 309848514, 313396332, 316937654, 320472448, 324000682, 327522326, 331037348, 334545717,
  338047403, 341542374, 345030601, 348512051, 351986695, 355454502, 358915442, 362369485, 365816600, 369256758,
  372689928, 376116082, 379535188, 382947217, 386352141, 389749928, 393140551, 396523980, 399900185, 403269138,
  406630810, 409985172, 413332196, 416671851, 420004112, 423328947, 426646331, 429956233, 433258627, 436553484,
  439840776, 443120476, 446392556, 449656988, 452913744, 456162799, 459404123, 462637691, 465863474, 469081447,
  472291582, 475493853, 478688232, 481874694, 485053212, 488223760, 491386312, 494540841, 497687321, 500825727,
  503956033, 507078214, 510192243, 513298095, 516395746, 519485169, 522566340, 525639234, 528703825, 531760090,
  534808003, 537847540, 540878676, 543901387, 546915650, 549921439, 552918731, 555907502, 558887728, 561859385,
  564822450, 567776900, 570722711, 573659860, 576588324, 579508079, 582419104, 585321374, 588214869, 591099564,
  593975438, 596842468, 599700632, 602549908, 605390274, 608221709, 611044189, 613857695, 616662203, 619457694,
  622244145, 625021536, 627789844, 630549051, 633299133, 636040072, 638771846, 641494434, 644207817, 646911974,
  649606885, 652292530, 654968889, 657635942, 660293670, 662942052, 665581071, 668210705, 670830937, 673441746,
  676043114, 678635023, 681217452, 683790385, 686353801, 688907684, 691452013, 693986773, 696511943, 699027507,
  701533446, 704029743, 706516381, 708993341, 711460606, 713918160, 716365985, 718804064, 721232381, 723650918,
  726059658, 728458586, 730847685, 733226939, 735596331, 737955846, 740305467, 742645179, 744974966, 747294813,
  749604703, 751904622, 754194555, 756474485, 758744400, 761004282, 763254119, 765493895, 767723595, 769943205,
  772152712, 774352100, 776541357, 778720467, 780889417, 783048194, 785196783, 787335172, 789463348, 791581296,
  793689004, 795786459, 797873648, 799950559, 802017178, 804073494, 806119493, 808155164, 810180495, 812195474,
  814200088, 816194327, 818178177, 820151629, 822114670, 824067289, 826009475, 827941217, 829862504, 831773325,
  833673670, 835563528, 837442889, 839311742, 841170077, 843017884, 844855153, 846681874, 848498037, 850303634,
  852098654, 853883088, 855656927, 857420161, 859172783, 860914782, 862646150, 864366879, 866076959, 867776384,
  869465143, 871143230, 872810635, 874467352, 876113372, 877748688, 879373292, 880987177, 882590335, 884182759,
  885764442, 887335378, 888895558, 890444978, 891983629, 893511506, 895028602, 896534911, 898030427, 899515143,
  900989055, 902452155, 903904440, 905345902, 906776536, 908196338, 909605302, 911003423, 912390696, 913767117,
  915132680, 916487381, 917831216, 919164180, 920486269, 921797479, 923097805, 924387245, 925665794, 926933449,
  928190206, 929436062, 930671013, 931895056, 933108189, 934310408, 935501710, 936682094, 937851555, 939010092,
  940157703, 941294385, 942420135, 943534953, 944638836, 945731783, 946813791, 947884859, 948944986, 949994171,
  951032411, 952059707, 953076058, 954081461, 955075918, 956059426, 957031986, 957993597, 958944259, 959883972,
  960812736, 961730550, 962637416, 963533332, 964418301, 965292321, 966155395, 967007523, 967848705, 968678942,
  969498237, 970306589, 971104000, 971890473, 972666007, 973430606, 974184271, 974927003, 975658805, 976379679,
  977089627, 977788651, 978476755, 979153940, 979820210, 980475567, 981120014, 981753554, 982376190, 982987926,
  983588766, 984178711, 984757767, 985325937, 985883224, 986429633, 986965168, 987489833, 988003632, 988506569,
  988998650, 989479879, 989950260, 990409798, 990858499, 991296367, 991723408, 992139626, 992545028, 992939619,
  993323404, 993696389, 994058580, 994409984, 994750605, 995080450, 995399526, 995707838, 996005394, 996292200,
  996568262, 996833588, 997088184, 997332058, 997565216, 997787666, 997999414, 998200470, 998390839, 998570531,
  998739551, 998897909, 999045613, 999182670, 999309088, 999424877, 999530044, 999624597, 999708546, 999781899,
  999844664, 999896852, 999938470, 999969528, 999990035, 1000000000, 999999433, 999988343, 999966740, 999934633,
  999892033, 999838949, 999775390, 999701368, 999616893, 999521974, 999416622, 999300847, 999174660, 999038072,
  998891094, 998733735, 998566008, 998387923, 998199491, 998000724, 997791632, 997572228, 997342522, 997102527,
  996852254, 996591714, 996320921, 996039884, 995748618, 995447134, 995135444, 994813560, 994481496, 994139263,
  993786875, 993424345, 993051684, 992668906, 992276025, 991873053, 991460004, 991036891, 990603728, 990160528,
  989707304, 989244072, 988770844, 988287634, 987794458, 987291328, 986778260, 986255267, 985722364, 985179566,
  984626887, 984064343, 983491947, 982909715, 982317663, 981715805, 981104156, 980482732, 979851549, 979210621,
  978559965, 977899597, 977229531, 976549785, 975860373, 975161313, 974452620, 973734311, 973006401, 972268909,
  971521849, 970765239, 969999095, 969223435, 968438274, 967643631, 966839522, 966025965, 965202975, 964370572,
  963528772, 962677593, 961817053, 960947168, 960067957, 959179437, 958281627, 957374544, 956458207, 955532633,
  954597841, 953653849, 952700675, 951738338, 950766856, 949786248, 948796532, 947797727, 946789852, 945772925,
  944746966, 943711994, 942668027, 941615085, 940553186, 939482351, 938402597, 937313945, 936216415, 935110024,
  933994794, 932870744, 931737892, 930596260, 929445866, 928286731, 927118874, 925942315, 924757075, 923563173,
  922360629, 921149464, 919929698, 918701350, 917464442, 916218993, 914965024, 913702556, 912431608, 911152202,
  909864357, 908568095, 907263436, 905950401, 904629010, 903299285, 901961246, 900614913, 899260308, 897897452,
  896526366, 895147070, 893759586, 892363936, 890960141, 889548223, 888128203, 886700104, 885263948, 883819757,
  882367554, 880907360, 879439200, 877963096, 876479070, 874987146, 873487347, 871979695, 870464216, 868940932,
  867409866, 865871043, 864324486, 862770218, 861208265, 859638650, 858061398, 856476532, 854884076, 853284056,
  851676495, 850061419, 848438851, 846808817, 845171341, 843526448, 841874162, 840214510, 838547515, 836873203,
  835191598, 833502727, 831806613, 830103283, 828392761, 826675073, 824950243, 823218299, 821479264, 819733164,
  817980025, 816219872, 814452731, 812678626, 810897585, 809109631, 807314792, 805513092, 803704556, 801889212,
  800067083, 798238197, 796402577, 794560251, 792711244, 790855581, 788993289, 787124392, 785248916, 783366888,
  781478332, 779583274, 777681740, 775773756, 773859347, 771938539, 770011357, 768077827, 766137975, 764191825,
  762239404, 760280737, 758315849, 756344766, 754367514, 752384117, 750394601, 748398992, 746397315, 744389594,
  742375856, 740356125, 738330428, 736298788, 734261231, 732217782, 730168466, 728113309, 726052335, 723985569,
  721913036, 719834761, 717750769, 715661084, 713565732, 711464736, 709358122, 707245915, 705128138, 703004816,
  700875975, 698741637, 696601828, 694456572, 692305893, 690149815, 687988363, 685821560, 683649432, 681472000,
  679289291, 677101327, 674908133, 672709731, 670506147, 668297403, 666083523, 663864532, 661640451, 659411305,
  657177133, 654937973, 652693864, 650444843, 648190949, 645932220, 643668691, 641400400, 639127385, 636849680,
  634567323, 632280348, 629988792, 627692690, 625392077, 623086987, 620777455, 618463514, 616145200, 613822545,
  611495584, 609164348, 606828871, 604489186, 602145325, 599797320, 597445203, 595089006, 592728759, 590364495,
  587996244, 585624036, 583247903, 580867873, 578483979, 576096248, 573704711, 571309396, 568910334, 566507552,
  564101079, 561690945, 559277176, 556859801, 554438847, 552014343, 549586315, 547154791, 544719797, 542281360,
  539839506, 537394263, 534945655, 532493710, 530038452, 527579907, 525118100, 522653056, 520184801, 517713359,
  515238754, 512761011, 510280154, 507796207, 505309193, 502819137, 500326062, 497829990, 495330945, 492828950,
  490324028, 487816201, 485305491, 482791920, 480275511, 477756286, 475234265, 472709471, 470181925, 467651648,
  465118661, 462582985, 460044641, 457503648, 454960028, 452413801, 449864987, 447313605, 444759676, 442203218,
  439644252, 437082797, 434518872, 431952495, 429383687, 426812465, 424238847, 421662854, 419084502, 416503809,
  413920795, 411335477, 408747871, 406157997, 403565872, 400971512, 398374935, 395776159, 393175199, 390572073,
  387966797, 385359389, 382749864, 380138238, 377524528, 374908750, 372290920, 369671054, 367049166, 364425274,
  361799391, 359171534, 356541718, 353909958, 351276268, 348640663, 346003159, 343363770, 340722511, 338081252,
  335439993, 332798734, 330157475, 327516216, 324874957, 322233698, 319592439, 316951180, 314309921, 311668662,
  309027403, 306386144, 303744885, 301103626, 298462367, 295821108, 293179849, 290538590, 287897331, 285256072,
  282614813, 279973554, 277332295, 274691036, 272049777, 269408518, 266767259, 264126000, 261484740, 258843480,
  256202220, 253560960, 250919700, 248278440, 245637180, 242995920, 240354660, 237713400, 235072140, 232430880,
  229789620, 227148360, 224507100, 221865840, 219224580, 216583320, 213942060, 211300800, 208659540, 206018280,
  203377020, 200735760, 198094500, 195453240, 192811980, 190170720, 187529460, 184888200, 182246940, 179605680,
  176964420, 174323160, 171681900, 169040640, 166399380, 163758120, 161116860, 158475600, 155834340, 153193080,
  150551820, 147910560, 145269300, 142628040, 139986780, 137345520, 134704260, 132063000, 129421740, 126780480,
  124139220, 121497960, 118856700, 116215440, 113574180, 110932920, 108291660, 105650400, 103009140, 100367880,
  97726620, 95085360, 92444100, 89802840, 87161580, 84520320, 81879060, 79237800, 76596540, 73955280,
  71314020, 68672760, 66031500, 63390240, 60748980, 58107720, 55466460, 52825200, 50183940, 47542680,
  44901420, 42260160, 39618900, 36977640, 34336380, 31695120, 29053860, 26412600, 23771340, 21130080,
  18488820, 15847560, 13206300, 10565040, 7923780, 5282520, 2641260, 0]

private def u130 : List Nat :=
[0, 351702471, 702685436, 1052948896, 1402492851, 1751317301, 2099422246, 2446807686, 2793473622, 3139420053,
  3484646979, 3829154400, 4172942316, 4516010727, 4858359633, 5199989034, 5540898930, 5881089321, 6220560207, 6559311589,
  6897343466, 7234655838, 7571248705, 7907122067, 8242275924, 8576710276, 8910425123, 9243420465, 9575696302, 9907252634,
  10238089461, 10568206783, 10897604600, 11226282912, 11554241719, 11881481021, 12208000818, 12533801109, 12858881895, 13183243176,
  13506884952, 13829807223, 14152009989, 14473493249, 14794257004, 15114301254, 15433625999, 15752231238, 16070116972, 16387283201,
  16703729924, 17019457142, 17334464855, 17648753062, 17962321764, 18275170961, 18587300652, 18898710838, 19209401518, 19519372693,
  19828624362, 20137156526, 20444969184, 20752062337, 21058435984, 21364090126, 21669024763, 21973239894, 22276735519, 22579511639,
  22881568253, 23182905362, 23483522965, 23783421063, 24082599655, 24381058742, 24678798323, 24975818399, 25272118970, 25567700035,
  25862561595, 26156703650, 26450126199, 26742829243, 27034812782, 27326076816, 27616621344, 27906446367, 28195551885, 28483937898,
  28771604406, 29058551409, 29344778907, 29630286900, 29915075388, 30199144371, 30482493850, 30765123824, 31047034293, 31328225257,
  31608696717, 31888448672, 32167481123, 32445794069, 32723387511, 33000261448, 33276415881, 33551850810, 33826566234, 34100562154,
  34373838570, 34646395482, 34918232889, 35189350792, 35459749191, 35729428086, 35998387477, 36266627364, 36534147747, 36800948626,
  37067030001, 37332391872, 37597034238, 37860957100, 38124160458, 38386644312, 38648408662, 38909453508, 39169778850, 39429384688,
  39688271021, 39946437850, 40203885175, 40460612995, 40716621311, 40971910122, 41226479429, 41480329231, 41733459529, 41985870323,
  42237561611, 42488533394, 42738785672, 42988318445, 43237131713, 43485225476, 43732599734, 43979254486, 44225189733, 44470405474,
  44714901710, 44958678440, 45201735664, 45444073382, 45685691594, 45926590300, 46166769499, 46406229192, 46644969379, 46882990059,
  47120291233, 47356872900, 47592735060, 47827877713, 48062300859, 48296004498, 48528988630, 48761253255, 48992798373, 49223623983,
  49453730086, 49683116681, 49911783769, 50139731350, 50366959423, 50593467988, 50819257046, 51044326596, 51268676639, 51492307174,
  51715218202, 51937409723, 52158881736, 52379634242, 52599667241, 52818980732, 53037574716, 53255449193, 53472604163, 53689039627,
  53904755584, 54119752034, 54334028978, 54547586416, 54760424348, 54972542774, 55183941694, 55394621109, 55604581019, 55813821424,
  56022342324, 56230143720, 56437225611, 56643587998, 56849230882, 57054154262, 57258358139, 57461842513, 57664607384, 57866652753,
  58067978619, 58268584984, 58468471847, 58667639208, 58866087068, 59063815427, 59260824286, 59457113644, 59652683502, 59847533860,
  60041664718, 60235076076, 60427767935, 60619740294, 60810993154, 61001526514, 61191340375, 61380434737, 61568809600, 61756464964,
  61943400829, 62129617196, 62315114063, 62499891430, 62683949298, 62867287667, 63049906536, 63231805905, 63412985774, 63593446143,
  63773187012, 63952208380, 64130510247, 64308092612, 64484955476, 64661098838, 64836522697, 65011227054, 65185211907, 65358477257,
  65531023103, 65702849444, 65873956280, 66044343611, 66214011436, 66382959754, 66551188565, 66718697868, 66885487663, 67051557949,
  67216908726, 67381539993, 67545451750, 67708643996, 67871116730, 68032869952, 68193903662, 68354217859, 68513812542, 68672687711,
  68830843365, 68988279504, 69144996128, 69300993236, 69456270827, 69610828902, 69764667459, 69917786499, 70070186021, 70221866025,
  70372826511, 70523067479, 70672588928, 70821390858, 70969473269, 71116836162, 71263479536, 71409403391, 71554607727, 71699092545,
  71842857845, 71985903627, 72128229891, 72269836638, 72410723868, 72550891581, 72690339778, 72829068460, 72967077627, 73104367280,
  73240937420, 73376788048, 73511919164, 73646330769, 73780022865, 73912995452, 74045248531, 74176782104, 74307596172, 74437690736,
  74567065797, 74695721357, 74823657417, 74950873978, 75077371042, 75203148610, 75328206684, 75452545265, 75576164355, 75699063955,
  75821244067, 75942704693, 76063445834, 76183467491, 76302769666, 76421352361, 76539215577, 76656359315, 76772783577, 76888488364,
  77003473677, 77117739517, 77231285886, 77344112784, 77456220212, 77567608170, 77678276660, 77788225681, 77897455234, 78005965319,
  78113755935, 78220827083, 78327178762, 78432810971, 78537723710, 78641916977, 78745390772, 78848145093, 78950179939, 79051495308,
  79152091199, 79251967610, 79351124538, 79449561982, 79547279939, 79644278406, 79740557381, 79836116862, 79930956846, 80025077329,
  80118478309, 80211159783, 80303121748, 80394364201, 80484887138, 80574690556, 80663774452, 80752138823, 80839783665, 80926708976,
  81012914751, 81098400988, 81183167683, 81267214833, 81350542436, 81433150488, 81515038986, 81596207927, 81676657308, 81756387127,
  81835397381, 81913688068, 81991259185, 82068110730, 82144242702, 82219655098, 82294347917, 82368321158, 82441574819, 82514108899,
  82585923398, 82657018315, 82727393649, 82797049401, 82865985571, 82934202159, 83001699165, 83068476591, 83134534438, 83199872707,
  83264491400, 83328390519, 83391570066, 83454030044, 83515770455, 83576791303, 83637092591, 83696674323, 83755536503, 83813679135,
  83871102223, 83927805772, 83983789787, 84039054274, 84093599238, 84147424685, 84200530621, 84252917052, 84304583985, 84355531426,
  84405759383, 84455267862, 84504056871, 84552126417, 84599476507, 84646107150, 84692018353, 84737210124, 84781682471, 84825435403,
  84868468927, 84910783051, 84952377784, 84993253133, 85033409107, 85072845713, 85111562959, 85149560853, 85186839402, 85223398613,
  85259238493, 85294359049, 85328760286, 85362442211, 85395404829, 85427648145, 85459172163, 85489976888, 85520062322, 85549428468,
  85578075327, 85606002900, 85633211187, 85659700187, 85685469898, 85710520317, 85734851440, 85758463260, 85781355771, 85803528964,
  85824982828, 85845717352, 85865732521, 85885028321, 85903604736, 85921461748, 85938599338, 85955017486, 85970716173, 85985695378,
  85999955079, 86013495254, 86026315881, 86038416938, 86049798402, 86060460251, 86070402462, 86079625013, 86088127883, 86095911050,
  86102974492, 86109318189, 86114942121, 86119846269, 86124030614, 86127495138, 86130239825, 86132264658, 86133569623, 86134154705,
  86134019891, 86133165170, 86131590530, 86129295963, 86126281460, 86122547014, 86118092619, 86112918271, 86107023966, 86100409703,
  86093075482, 86085021304, 86076247171, 86066753088, 86056539060, 86045605094, 86033951199, 86021577385, 86008483664, 85994670049,
  85980136554, 85964883196, 85948909992, 85932216962, 85914804126, 85896671505, 85877819123, 85858247005, 85837955176, 85816943664,
  85795212497, 85772761704, 85749591316, 85725701364, 85701091881, 85675762901, 85649714458, 85622946587, 85595459324, 85567252707,
  85538326772, 85508681558, 85478317104, 85447233448, 85415430630, 85382908689, 85349667666, 85315707600, 85281028531, 85245630499,
  85209513544, 85172677705, 85135123020, 85096849529, 85057857269, 85018146277, 84977716589, 84936568241, 84894701266, 84852115698,
  84808811568, 84764788906, 84720047741, 84674588099, 84628410004, 84581513479, 84533898544, 84485565217, 84436513513, 84386743444,
  84336255019, 84285048244, 84233123122, 84180479652, 84127117829, 84073037643, 84018239082, 83962722128, 83906486758, 83849532944,
  83791860654, 83733469848, 83674360482, 83614532504, 83553985857, 83492720476, 83430736289, 83368033216, 83304611168, 83240470049,
  83175609752, 83110030162, 83043731152, 82976712584, 82908974310, 82840516169, 82771337986, 82701439572, 82630820723, 82559481219,
  82487420822, 82414639311, 82341136484, 82266912157, 82191966161, 82116298344, 82039908569, 81962796721, 81884962694, 81806406397,
  81727127754, 81647126702, 81566403194, 81484957194, 81402788679, 81319897640, 81236284079, 81151948010, 81066889457, 80981108457,
  80894605056, 80807379311, 80719431289, 80630761065, 80541368724, 80451254360, 80360418075, 80268859979, 80176580190, 80083578832,
  79989856037, 79895411943, 79800246695, 79704360443, 79607753344, 79510425558, 79412377251, 79313608593, 79214119758, 79113910924,
  79012982273, 78911333995, 78808966291, 78705879365, 78602073421, 78497548666, 78392305304, 78286343543, 78179663588, 78072265644,
  77964149921, 77855316627, 77745765968, 77635498148, 77524513367, 77412811823, 77300393710, 77187259220, 77073408540, 76958841854,
  76843559339, 76727561169, 76610847511, 76493418528, 76375274377, 76256415207, 76136841164, 76016552387, 75895549007, 75773831147,
  75651398920, 75528252431, 75404391774, 75279817035, 75154528288, 75028525596, 74901809010, 74774378570, 74646234304, 74517376226,
  74387804337, 74257518625, 74126519064, 73994805612, 73862378210, 73729236785, 73595381245, 73460811480, 73325527365, 73189528753,
  73052815478, 72915387355, 72777244176, 72638385712, 72498811711, 72358521898, 72217515973, 72075793610, 71933354457, 71790198135,
  71646324235, 71501732320, 71356421921, 71210392539, 71063643639, 70916174652, 70767984972, 70619073954, 70469440914, 70319085124,
  70168005814, 70016202166, 69863673315, 69710418345, 69556436284, 69401726103, 69246286714, 69090116963, 68933215627, 68775581410,
  68617212938, 68458108752, 68298267300, 68137686932, 67976365886, 67814302281, 67651494099, 67487939172, 67323635155, 67158579493,
  66992774309, 66826221772, 66658923929, 66490882666, 66322099916, 66152577575, 65982318222, 65811323076, 65639593963, 65467132672,
  65293940955, 65120020527, 64945373065, 64770000209, 64593903562, 64417084644, 64239544983, 64061286069, 63882309354, 63702616253,
  63522208143, 63341086315, 63159252069, 62976706669, 62793451338, 62609487262, 62424815538, 62239437274, 62053353539, 61866565363,
  61679073736, 61490879609, 61301983893, 61112387457, 60922091079, 60731095548, 60539401612, 60347009980, 60153921317, 59960136246,
  59765656025, 59570482427, 59374615816, 59178056629, 58980805141, 58782861585, 58584226266, 58384899325, 58184880857, 57984171642,
  57782771676, 57580680907, 57377899236, 57174426513, 56970262541, 56765407073, 56559859941, 56353620795, 56146689232, 55939064795,
  55730747112, 55521735618, 55312029690, 55101628793, 54890532190, 54678739527, 54466250092, 54253062961, 54039177151, 53824591611,
  53609305227, 53393316978, 53176625615, 52959229817, 52741128194, 52522319283, 52302801718, 52082573883, 51861634082, 51639980540,
  51417611661, 51194525638, 50970720176, 50746193307, 50520942877, 50294966462, 50068261856, 49840826406, 49612657753, 49383752984,
  49154109371, 48923723985, 48692593760, 48460715532, 48228085973, 47994701586, 47760558755, 47525653710, 47289982521, 47053541106,
  46816325167, 46578330406, 46339552135, 46099985455, 45859625247, 45618466157, 45376502578, 45133728641, 44890138186, 44645724751,
  44400481545, 44154401510, 43907477090, 43659700310, 43411062743, 43161555460, 42911168980, 42659893215, 42407717397, 42154630028,
  41900618690, 41645669976, 41389769337, 41132900875, 40875047104, 40616188583, 40356303468, 40095366848, 39833349027, 39570855557,
  39307894361, 39044452060, 38780509670, 38516075132, 38251145565, 37985811665, 37719899131, 37453488250, 37186576009, 36919159356,
  36651235196, 36382800390, 36113851757, 35844386070, 35574394154, 35303878597, 35032836031, 34761263038, 34489156151, 34216511851,
  33943320375, 33669584296, 33395299933, 33120463560, 32845071369, 32569113037, 32292591125, 32015501668, 31737840610, 31459603843,
  31180787192, 30901386413, 30621397191, 30340808210, 30059621945, 29777833857, 29495439327, 29212433656, 28928812061, 28644657449,
  28360038198, 28074772970, 27788871377, 27502313140, 27215092759, 26927220021, 26638673838, 26349448416, 26059632872, 25769126014,
  25477921661, 25186013537, 24893395205, 24600060108, 24306001570, 24011229888, 23715720899, 23419467482, 23122462321, 22824715971,
  22526202752, 22226914873, 21926863043, 21626020324, 21324435909, 21022062939, 20718873158, 20414857561, 20110006870, 19804311589,
  19497782828, 19190389676, 18882121852, 18572968814, 18262919683, 17951985769, 17640133059, 17327349697, 17013623494, 16698976191,
  16383378639, 16066765455, 15749177188, 15430587364, 15110958869, 14790317562, 14468603283, 14145851456, 13821987686, 13497033174,
  13170959128, 12843744725, 12515374056, 12185822847, 11855065620, 11523083479, 11189852789, 10855349050, 10519548538, 10182418942,
  9843956226, 9504105059, 9162833612, 8820108327, 8475893470, 8130150846, 7782840675, 7433919403, 7083341603, 6731057938,
  6377026960, 6021176807, 5663445679, 5303766548, 4942065893, 4578263024, 4212269515, 3843986805, 3473309334, 3100106007,
  2724235860, 2345536789, 1963819209, 1578860600, 1190389300, 798073532, 401492829, 0]

private def c170_m0 : List Nat :=
[0, 300103338, 599600399, 898491108, 1196775392, 1494453176, 1791524386, 2087988949, 2383846792, 2679097841,
  2973742023, 3267779265, 3561209494, 3854032638, 4146248624, 4437857380, 4728858834, 5019252915, 5309039550, 5598218668,
  5886790198, 6174754069, 6462110210, 6748858550, 7034999019, 7320531547, 7605456063, 7889772497, 8173480780, 8456580842,
  8739072614, 9020956026, 9302231010, 9582897497, 9862955419, 10142404707, 10421245293, 10699477109, 10977100087, 11254114160,
  11530519260, 11806315321, 12081502275, 12356080056, 12630048597, 12903407832, 13176157695, 13448298121, 13719829043, 13990750397,
  14261062117, 14530764138, 14799856395, 15068338824, 15336211361, 15603473941, 15870126501, 16136168977, 16401601306, 16666423425,
  16930635271, 17194236781, 17457227893, 17719608544, 17981378673, 18242538217, 18503087116, 18763025308, 19022352732, 19281069327,
  19539175033, 19796669789, 20053553536, 20309826213, 20565487761, 20820538121, 21074977234, 21328805041, 21582021483, 21834626502,
  22086620040, 22338002040, 22588772443, 22838931193, 23088478232, 23337413504, 23585736952, 23833448520, 24080548152, 24327035792,
  24572911384, 24818174873, 25062826205, 25306865324, 25550292177, 25793106708, 26035308864, 26276898592, 26517875838, 26758240548,
  26997992670, 27237132151, 27475658939, 27713572981, 27950874226, 28187562622, 28423638118, 28659100662, 28893950204, 29128186693,
  29361810079, 29594820311, 29827217340, 30059001116, 30290171590, 30520728712, 30750672434, 30980002707, 31208719482, 31436822711,
  31664312347, 31891188341, 32117450646, 32343099215, 32568134001, 32792554957, 33016362036, 33239555192, 33462134379, 33684099551,
  33905450661, 34126187665, 34346310517, 34565819171, 34784713583, 35002993707, 35220659499, 35437710915, 35654147910, 35869970440,
  36085178461, 36299771929, 36513750800, 36727115031, 36939864578, 37151999398, 37363519448, 37574424685, 37784715067, 37994390551,
  38203451094, 38411896654, 38619727189, 38826942657, 39033543016, 39239528225, 39444898242, 39649653026, 39853792536, 40057316731,
  40260225570, 40462519012, 40664197017, 40865259545, 41065706556, 41265538010, 41464753868, 41663354090, 41861338637, 42058707470,
  42255460549, 42451597837, 42647119295, 42842024885, 43036314568, 43229988308, 43423046066, 43615487806, 43807313490, 43998523082,
  44189116545, 44379093843, 44568454939, 44757199798, 44945328385, 45132840664, 45319736601, 45506016161, 45691679309, 45876726011,
  46061156234, 46244969943, 46428167106, 46610747690, 46792711662, 46974058990, 47154789642, 47334903586, 47514400790, 47693281224,
  47871544857, 48049191659, 48226221599, 48402634648, 48578430777, 48753609956, 48928172157, 49102117352, 49275445512, 49448156610,
  49620250619, 49791727511, 49962587261, 50132829842, 50302455228, 50471463394, 50639854315, 50807627966, 50974784323, 51141323362,
  51307245059, 51472549391, 51637236336, 51801305871, 51964757974, 52127592624, 52289809799, 52451409479, 52612391643, 52772756271,
  52932503343, 53091632841, 53250144745, 53408039037, 53565315698, 53721974711, 53878016059, 54033439725, 54188245692, 54342433944,
  54496004465, 54648957240, 54801292253, 54953009490, 55104108937, 55254590579, 55404454404, 55553700397, 55702328546, 55850338838,
  55997731261, 56144505803, 56290662453, 56436201199, 56581122030, 56725424936, 56869109906, 57012176931, 57154626000, 57296457104,
  57437670234, 57578265381, 57718242536, 57857601691, 57996342837, 58134465967, 58271971073, 58408858147, 58545127181, 58680778169,
  58815811103, 58950225976, 59084022782, 59217201514, 59349762165, 59481704729, 59613029199, 59743735569, 59873823833, 60003293984,
  60132146016, 60260379923, 60387995698, 60514993335, 60641372827, 60767134168, 60892277351, 61016802369, 61140709215, 61263997882,
  61386668362, 61508720647, 61630154729, 61750970600, 61871168251, 61990747672, 62109708855, 62228051788, 62345776462, 62462882865,
  62579370985, 62695240810, 62810492326, 62925125520, 63039140378, 63152536886, 63265315028, 63377474789, 63489016154, 63599939107,
  63710243633, 63819929715, 63928997338, 64037446486, 64145277143, 64252489292, 64359082919, 64465058007, 64570414541, 64675152507,
  64779271889, 64882772672, 64985654843, 65087918387, 65189563291, 65290589543, 65390997129, 65490786038, 65589956258, 65688507778,
  65786440587, 65883754676, 65980450036, 66076526658, 66171984535, 66266823659, 66361044024, 66454645624, 66547628454, 66639992511,
  66731737791, 66822864291, 66913372010, 67003260946, 67092531100, 67181182473, 67269215066, 67356628882, 67443423924, 67529600197,
  67615157706, 67700096457, 67784416457, 67868117715, 67951200239, 68033664039, 68115509126, 68196735512, 68277343210, 68357332233,
  68436702596, 68515454315, 68593587406, 68671101886, 68747997774, 68824275089, 68899933851, 68974974081, 69049395802, 69123199036,
  69196383807, 69268950140, 69340898061, 69412227596, 69482938772, 69553031618, 69622506162, 69691362435, 69759600467, 69827220289,
  69894221933, 69960605433, 70026370822, 70091518135, 70156047406, 70219958672, 70283251970, 70345927336, 70407984809, 70469424427,
  70530246229, 70590450256, 70650036547, 70709005144, 70767356087, 70825089419, 70882205182, 70938703418, 70994584171, 71049847484,
  71104493401, 71158521965, 71211933221, 71264727213, 71316903986, 71368463584, 71419406052, 71469731435, 71519439777, 71568531123,
  71617005518, 71664863006, 71712103631, 71758727437, 71804734468, 71850124767, 71894898378, 71939055342, 71982595702, 72025519500,
  72067826776, 72109517570, 72150591922, 72191049870, 72230891453, 72270116707, 72308725668, 72346718371, 72384094849, 72420855136,
  72456999262, 72492527257, 72527439150, 72561734967, 72595414734, 72628478475, 72660926211, 72692757963, 72723973748, 72754573583,
  72784557481, 72813925455, 72842677513, 72870813662, 72898333907, 72925238249, 72951526686, 72977199215, 73002255828, 73026696514,
  73050521260, 73073730048, 73096322857, 73118299662, 73139660435, 73160405141, 73180533744, 73200046201, 73218942465, 73237222484,
  73254886201, 73271933553, 73288364471, 73304178880, 73319376698, 73333957838, 73347922203, 73361269691, 73374000190, 73386113579,
  73397609729, 73408488519, 73418749838, 73428393587, 73437419677, 73445828029, 73453618573, 73460791246, 73467345994, 73473282770,
  73478601537, 73483302264, 73487384927, 73490849511, 73493696007, 73495924414, 73497534737, 73498526988, 73498901186, 73498657356,
  73497795529, 73496315743, 73494218041, 73491502472, 73488169091, 73484217959, 73479649143, 73474462716, 73468658754, 73462237340,
  73455198560, 73447542506, 73439269275, 73430378967, 73420871686, 73410747541, 73400006644, 73388649112, 73376675065, 73364084627,
  73350877925, 73337055089, 73322616253, 73307561555, 73291891134, 73275605132, 73258703693, 73241186968, 73223055107, 73204308262,
  73184946586, 73164970236, 73144379370, 73123174148, 73101354731, 73078921281, 73055873963, 73032212942, 73007938383, 72983050454,
  72957549323, 72931435158, 72904708128, 72877368402, 72849416149, 72820851539, 72791674741, 72761885924, 72731485257, 72700472907,
  72668849043, 72636613831, 72603767438, 72570310028, 72536241765, 72501562812, 72466273329, 72430373475, 72393863408, 72356743283,
  72319013254, 72280673475, 72241724103, 72202165293, 72161997197, 72121219962, 72079833734, 72037838654, 71995234859, 71952022483,
  71908201658, 71863772512, 71818735169, 71773089747, 71726836360, 71679975117, 71632506121, 71584429470, 71535745257, 71486453569,
  71436554487, 71386048086, 71334934435, 71283213596, 71230885625, 71177950571, 71124408478, 71070259383, 71015503315, 70960140296,
  70904170338, 70847593447, 70790409619, 70732618842, 70674221094, 70615216345, 70555604555, 70495385674, 70434559643, 70373126391,
  70311085837, 70248437890, 70185182449, 70121319398, 70056848611, 69991769950, 69926083264, 69859788388, 69792885144, 69725373341,
  69657252773, 69588523220, 69519184446, 69449236200, 69378678214, 69307510205, 69235731871, 69163342893, 69090342934, 69016731638,
  68942508629, 68867673510, 68792225864, 68716165253, 68639491214, 68562203263, 68484300889, 68405783557, 68326650704, 68246901740,
  68166536045, 68085552969, 68003951831, 67921731915, 67838892471, 67755432711, 67671351807, 67586648891, 67501323050, 67415373323,
  67328798700, 67241598117, 67153770450, 67065314514, 66976229054, 66886512739, 66796164153, 66705181786, 66613564019, 66521309100,
  66428418496, 66334893656, 66240736370, 66145948580, 66050531660, 65954486966, 65857815809, 65760519508, 65662599362, 65564056652,
  65464892641, 65365108546, 65264705592, 65163684986, 65062047915, 64959795547, 64856929006, 64753449370, 64649357751, 64544655298,
  64439343031, 64333421924, 64226893042, 64119757404, 64012016037, 63903670091, 63794720497, 63685168140, 63575013914, 63464258751,
  63352903506, 63240949015, 63128396094, 63015245541, 62901498132, 62787154655, 62672215879, 62556682521, 62440555280, 62323834865,
  62206521966, 62088617314, 61970121559, 61851035233, 61731358914, 61611093158, 61490239052, 61368796651, 61246766482, 61124149051,
  61000944844, 60877154325, 60752777936, 60627816099, 60502269215, 60376137627, 60249421692, 60122121745, 59994238099, 59865771044,
  59736720849, 59607087723, 59476871890, 59346073549, 59214692877, 59082730028, 58950185094, 58817058181, 58683349371, 58549058723,
  58414186270, 58278732020, 58142695958, 58006078042, 57868878163, 57731096229, 57592732121, 57453785694, 57314256775, 57174145165,
  57033451153, 56892175429, 56750317612, 56607877379, 56464854292, 56321247880, 56177057735, 56032283326, 55886924091, 55740979995,
  55594450410, 55447334673, 55299632089, 55151341929, 55002463430, 54852995794, 54702938287, 54552290039, 54401050143, 54249217653,
  54096791691, 53943771233, 53790155216, 53635942646, 53481132376, 53325723554, 53169715059, 53013105610, 52855893879, 52698078493,
  52539658031, 52380631144, 52220996311, 52060751958, 51899896459, 51738428133, 51576345375, 51413646391, 51250329325, 51086392263,
  50921833428, 50756650882, 50590842315, 50424405668, 50257338738, 50089639117, 49921304564, 49752332495, 49582720552, 49412465951,
  49241566050, 49070018053, 48897819057, 48724966083, 48551456026, 48377285650, 48202451626, 48026950506, 47850778717, 47673932567,
  47496408197, 47318201745, 47139309047, 46959725775, 46779447429, 46598469326, 46416786583, 46234394113, 46051286602, 45867458499,
  45682903996, 45497617072, 45311591320, 45124820006, 44937296040, 44749011940, 44559959792, 44370131206, 44179517261, 43988108465,
  43795894607, 43602864704, 43409006879, 43214308204, 43018754511, 42822330102, 42625017401, 42426796419, 42227643098, 42028101976,
  41828171313, 41627910948, 41427348127, 41226388428, 41025030049, 40823266902, 40621101411, 40418531717, 40215555939, 40012172178,
  39808374125, 39604164232, 39399540539, 39194501063, 38989043803, 38783162214, 38576849666, 38370113201, 38162959946, 37955369290,
  37747334374, 37538871745, 37329974512, 37120645213, 36910905539, 36700719714, 36490080594, 36278990671, 36067457372, 35855468492,
  35643021601, 35430114231, 35216743904, 35002908100, 34788609373, 34573845175, 34358607752, 34142894448, 33926707851, 33710045272,
  33492914632, 33275302548, 33057190034, 32838585028, 32619484647, 32399979583, 32179895533, 31959312781, 31738228311, 31516639068,
  31294541953, 31071933825, 30848811499, 30625171746, 30401005387, 30176315007, 29951097234, 29725348647, 29499065775, 29272245096,
  29044876843, 28816963585, 28588501637, 28359487270, 28129916672, 27899779516, 27669078358, 27437809230, 27205968071, 26973550769,
  26740553145, 26506970950, 26272799864, 26038028567, 25802659529, 25566688206, 25330109974, 25092920128, 24855113881, 24616774134,
  24377969260, 24138517914, 23898429704, 23657684344, 23416276328, 23174215437, 22931480577, 22688065948, 22444060660, 22199363514,
  21953968322, 21707868801, 21461058506, 21213530874, 20965279219, 20716313832, 20466610541, 20216162217, 19964961535, 19713019041,
  19460309046, 19206823750, 18952573851, 18697532402, 18441748586, 18185175532, 17927784975, 17669567897, 17410515009, 17150616803,
  16889884376, 16628286804, 16365813792, 16102454785, 15838198888, 15573057398, 15306996285, 15040003677, 14772067369, 14503209085,
  14233399656, 13962573681, 13690771688, 13417967184, 13144123032, 12869265069, 12593333110, 12316362555, 12038278983, 11759103566,
  11478807485, 11197369885, 10914774825, 10630997997, 10346013888, 10059803562, 9772343344, 9483608691, 9193575833, 8902212409,
  8609514330, 8315426208, 8019916154, 7722950542, 7424493568, 7124506958, 6822950848, 6519781590, 6214953656, 5908417594,
  5600131833, 5290024368, 4978033242, 4664091249, 4348124662, 4030052555, 3709786227, 3387226791, 3062268296, 2734779171,
  2404617853, 2071621472, 1735599420, 1396327743, 1053532633, 706878729, 355938403, 0]

private def c170_out : List Nat :=
[0, 294846990, 589093970, 882740914, 1175787796, 1468234591, 1760081273, 2051327815, 2341974192, 2632020379,
  2921466349, 3210312078, 3498557539, 3786202708, 4073247558, 4359692065, 4645536203, 4930779947, 5215423272, 5499466153,
  5782908564, 6065750481, 6347991879, 6629632733, 6910673018, 7191112709, 7470951782, 7750190212, 8028827975, 8306865046,
  8584301400, 8861137014, 9137371863, 9413005923, 9688039169, 9962471578, 10236303126, 10509533788, 10782163541, 11054192361,
  11325620224, 11596447107, 11866672986, 12136297838, 12405321639, 12673744366, 12941565995, 13208786504, 13475405869, 13741424067,
  14006841076, 14271656872, 14535871433, 14799484736, 15062496758, 15324907477, 15586716871, 15847924917, 16108531593, 16368536876,
  16627940745, 16886743178, 17144944152, 17402543646, 17659541638, 17915938107, 18171733031, 18426926389, 18681518159, 18935508320,
  19188896851, 19441683731, 19693868939, 19945452455, 20196434257, 20446814325, 20696592638, 20945769176, 21194343919, 21442316846,
  21689687938, 21936457174, 22182624534, 22428189999, 22673153549, 22917515165, 23161274826, 23404432514, 23646988210, 23888941894,
  24130293547, 24371043150, 24611190685, 24850736133, 25089679475, 25328020693, 25565759768, 25802896682, 26039431417, 26275363955,
  26510694278, 26745422368, 26979548207, 27213071778, 27445993064, 27678312046, 27910028708, 28141143032, 28371655001, 28601564599,
  28830871808, 29059576611, 29287678992, 29515178934, 29742076421, 29968371436, 30194063963, 30419153985, 30643641487, 30867526452,
  31090808864, 31313488707, 31535565966, 31757040624, 31977912666, 32198182076, 32417848839, 32636912939, 32855374360, 33073233087,
  33290489104, 33507142397, 33723192949, 33938640746, 34153485772, 34367728012, 34581367451, 34794404073, 35006837864, 35218668808,
  35429896889, 35640522093, 35850544404, 36059963808, 36268780289, 36476993832, 36684604421, 36891612042, 37098016679, 37303818317,
  37509016941, 37713612536, 37917605087, 38120994578, 38323780995, 38525964322, 38727544544, 38928521646, 39128895613, 39328666430,
  39527834081, 39726398552, 39924359827, 40121717892, 40318472732, 40514624331, 40710172675, 40905117749, 41099459538, 41293198027,
  41486333202, 41678865048, 41870793550, 42062118694, 42252840465, 42442958849, 42632473831, 42821385397, 43009693533, 43197398225,
  43384499458, 43570997219, 43756891494, 43942182269, 44126869530, 44310953264, 44494433458, 44677310098, 44859583171, 45041252664,
  45222318563, 45402780856, 45582639531, 45761894574, 45940545974, 46118593718, 46296037794, 46472878190, 46649114894, 46824747894,
  46999777179, 47174202738, 47348024560, 47521242633, 47693856947, 47865867491, 48037274255, 48208077228, 48378276401, 48547871764,
  48716863306, 48885251019, 49053034893, 49220214919, 49386791089, 49552763393, 49718131824, 49882896373, 50047057032, 50210613793,
  50373566649, 50535915592, 50697660615, 50858801711, 51019338874, 51179272097, 51338601374, 51497326699, 51655448066, 51812965470,
  51969878905, 52126188367, 52281893850, 52436995350, 52591492862, 52745386382, 52898675906, 53051361430, 53203442951, 53354920466,
  53505793971, 53656063464, 53805728941, 53954790401, 54103247841, 54251101259, 54398350653, 54544996021, 54691037362, 54836474675,
  54981307958, 55125537211, 55269162432, 55412183621, 55554600778, 55696413902, 55837622993, 55978228051, 56118229076, 56257626068,
  56396419027, 56534607954, 56672192850, 56809173714, 56945550548, 57081323352, 57216492127, 57351056874, 57485017593, 57618374286,
  57751126953, 57883275595, 58014820212, 58145760806, 58276097377, 58405829926, 58534958454, 58663482961, 58791403447, 58918719912,
  59045432357, 59171540781, 59297045184, 59421945566, 59546241925, 59669934261, 59793022573, 59915506858, 60037387115, 60158663342,
  60279335535, 60399403692, 60518867809, 60637727882, 60755983907, 60873635878, 60990683790, 61107127636, 61222967409, 61338203102,
  61452834706, 61566862212, 61680285609, 61793104887, 61905320035, 62016931040, 62127937891, 62238340574, 62348139076, 62457333383,
  62565923482, 62673909358, 62781290997, 62888068384, 62994241504, 63099810343, 63204774886, 63309135118, 63412891025, 63516042591,
  63618589802, 63720532644, 63821871102, 63922605163, 64022734812, 64122260036, 64221180822, 64319497157, 64417209028, 64514316424,
  64610819333, 64706717743, 64802011644, 64896701026, 64990785879, 65084266193, 65177141960, 65269413173, 65361079823, 65452141904,
  65542599410, 65632452335, 65721700674, 65810344423, 65898383579, 65985818139, 66072648100, 66158873462, 66244494223, 66329510384,
  66413921946, 66497728910, 66580931279, 66663529056, 66745522245, 66826910851, 66907694879, 66987874336, 67067449228, 67146419564,
  67224785352, 67302546602, 67379703324, 67456255529, 67532203229, 67607546437, 67682285166, 67756419430, 67829949244, 67902874624,
  67975195586, 68046912147, 68118024326, 68188532141, 68258435611, 68327734756, 68396429597, 68464520155, 68532006453, 68598888513,
  68665166359, 68730840014, 68795909503, 68860374851, 68924236084, 68987493229, 69050146312, 69112195361, 69173640403, 69234481468,
  69294718584, 69354351781, 69413381088, 69471806536, 69529628155, 69586845977, 69643460032, 69699470352, 69754876969, 69809679915,
  69863879222, 69917474922, 69970467048, 70022855632, 70074640706, 70125822303, 70176400455, 70226375195, 70275746554, 70324514565,
  70372679259, 70420240668, 70467198823, 70513553755, 70559305494, 70604454071, 70648999514, 70692941853, 70736281116, 70779017330,
  70821150523, 70862680720, 70903607947, 70943932228, 70983653586, 71022772044, 71061287623, 71099200343, 71136510222, 71173217279,
  71209321529, 71244822987, 71279721666, 71314017578, 71347710732, 71380801137, 71413288799, 71445173721, 71476455906, 71507135354,
  71537212063, 71566686028, 71595557242, 71623825696, 71651491377, 71678554270, 71705014357, 71730871617, 71756126025, 71780777554,
  71804826173, 71828271848, 71851114540, 71873354207, 71894990802, 71916024274, 71936454568, 71956281625, 71975505379, 71994125760,
  72012142693, 72029556097, 72046365886, 72062571965, 72078174236, 72093172591, 72107566916, 72121357090, 72134542982, 72147124453,
  72159101355, 72170473548, 72181240901, 72191403296, 72200960624, 72209912787, 72218259694, 72226001262, 72233137417, 72239668092,
  72245593227, 72250912771, 72255626680, 72259734916, 72263237449, 72266134256, 72268425320, 72270110632, 72271190188, 72271663990,
  72271532047, 72270794374, 72269450991, 72267501925, 72264947207, 72261786874, 72258020970, 72253649544, 72248672649, 72243090343,
  72236902690, 72230109756, 72222711614, 72214708339, 72206100011, 72196886715, 72187068538, 72176645571, 72165617910, 72153985653,
  72141748902, 72128907762, 72115462341, 72101412751, 72086759106, 72071501522, 72055640117, 72039175016, 72022106343, 72004434223,
  71986158784, 71967280156, 71947798470, 71927713860, 71907026460, 71885736406, 71863843835, 71841348886, 71818251697, 71794552409,
  71770251162, 71745348098, 71719843358, 71693737084, 71667029417, 71639720500, 71611810475, 71583299483, 71554187665, 71524475161,
  71494162112, 71463248656, 71431734932, 71399621076, 71366907225, 71333593513, 71299680072, 71265167033, 71230054526, 71194342678,
  71158031615, 71121121462, 71083612349, 71045504402, 71006797744, 70967492494, 70927588769, 70887086682, 70845986342, 70804287854,
  70761991322, 70719096845, 70675604518, 70631514431, 70586826669, 70541541312, 70495658435, 70449178108, 70402100394, 70354425352,
  70306153033, 70257283485, 70207816747, 70157752853, 70107091830, 70055833698, 70003978472, 69951526161, 69898476765, 69844830276,
  69790586678, 69735745948, 69680308053, 69624272953, 69567640597, 69510410926, 69452583871, 69394159353, 69335137284, 69275517565,
  69215300086, 69154484727, 69093071358, 69031059835, 68968450003, 68905241695, 68841434730, 68777028916, 68712024046, 68646419900,
  68580216244, 68513412828, 68446009388, 68378005645, 68309401302, 68240196047, 68170389550, 68099981464, 68028971422, 67957359040,
  67885143913, 67812325616, 67738903704, 67664877710, 67590247144, 67515011492, 67439170216, 67362722752, 67285668508, 67208006867,
  67129737180, 67050858769, 66971370925, 66891272904, 66810563928, 66729243180, 66647309805, 66564762906, 66481601543, 66397824727,
  66313431420, 66228420529, 66142790904, 66056541331, 65969670528, 65882177136, 65794059711, 65705316716, 65615946503, 65525947295,
  65435320510, 65344067548, 65252190153, 65159690219, 65066569073, 64972828025, 64878468340, 64783491290, 64687898129, 64591690093,
  64494868399, 64397434219, 64299388734, 64200733105, 64101468476, 64001595972, 63901116672, 63800031611, 63698341858, 63596048518,
  63493152569, 63389654943, 63285556663, 63180858706, 63075562057, 62969667825, 62863176900, 62756090126, 62648408355, 62540132480,
  62431263316, 62321801658, 62211748283, 62101103948, 61989869392, 61878045363, 61765632591, 61652631755, 61539043515, 61424868543,
  61310107490, 61194761050, 61078829834, 60962314339, 60845215104, 60727532650, 60609268026, 60490421252, 60370992818, 60250983194,
  60130392830, 60009222155, 59887471576, 59765141480, 59642232232, 59518744141, 59394677529, 59270032697, 59144809925, 59019009469,
  58892631563, 58765676383, 58638144119, 58510034939, 58381348986, 58252086381, 58122247183, 57991831467, 57860839282, 57729270655,
  57597125588, 57464404058, 57331106017, 57197231392, 57062780044, 56927751850, 56792146660, 56655964298, 56519204561, 56381867220,
  56243952535, 56105461165, 55966392700, 55826746788, 55686522961, 55545720720, 55404339627, 55262379122, 55119838615, 54976718044,
  54833016751, 54688734045, 54543869204, 54398421471, 54252390055, 54105774131, 53958572938, 53810785579, 53662411119, 53513448586,
  53363897075, 53213755537, 53063022882, 52911698089, 52759779985, 52607267693, 52454160066, 52300455797, 52146153534, 51991251878,
  51835749383, 51679644675, 51522936208, 51365622384, 51207701552, 51049172006, 50890032118, 50730280069, 50569913980, 50408931913,
  50247332067, 50085112481, 49922270821, 49758805005, 49594712807, 49429991797, 49264639709, 49098653939, 48932032104, 48764771399,
  48596869159, 48428322566, 48259128695, 48089284546, 47918786991, 47747632773, 47575818542, 47403340827, 47230196035, 47056380453,
  46881890201, 46706721396, 46530869852, 46354331222, 46177100985, 45999174437, 45820546675, 45641212593, 45461166855, 45280403892,
  45098917874, 44916702762, 44733752129, 44550059222, 44365616931, 44180417755, 43994453760, 43807716539, 43620197151, 43431886084,
  43242773110, 43052847227, 42862096540, 42670508103, 42478067728, 42284759700, 42090566425, 41895467895, 41699440036, 41503024376,
  41306219175, 41109084272, 40911646913, 40713812676, 40515579759, 40316942073, 40117902044, 39918457812, 39718607496, 39518349197,
  39317676606, 39116592175, 38915093944, 38713179930, 38510848132, 38308092005, 38104904918, 37901293915, 37697266122, 37492800927,
  37287891473, 37082554306, 36876782535, 36670578698, 36463964486, 36256904123, 36049390465, 35841426004, 35633018167, 35424154749,
  35214833320, 35005051412, 34794806547, 34584096205, 34372922940, 34161284204, 33949172243, 33736584401, 33523523266, 33309986149,
  33095980971, 32881494349, 32666507297, 32451027753, 32235052834, 32018673232, 31801714644, 31584257354, 31366298346, 31147834564,
  30928862911, 30709380245, 30489383381, 30268869090, 30047828193, 29826263274, 29604170962, 29381547837, 29158390427, 28934695209,
  28710452418, 28485664622, 28260328136, 28034439231, 27807994095, 27580982401, 27353406705, 27125263039, 26896547342, 26667255502,
  26437383339, 26206926606, 25975880982, 25744235147, 25511991571, 25279145709, 25045692939, 24811628555, 24576947770, 24341733485,
  24106054073, 23869728189, 23632765441, 23395145543, 23156862989, 22917927560, 22678318162, 22438028995, 22197149169, 21955577485,
  21713307755, 21470333696, 21226648863, 20982246693, 20737120500, 20491280575, 20244702746, 19997379884, 19749304664, 19500487632,
  19250903099, 19000543265, 18749418828, 18497502841, 18244844487, 17991396895, 17737131800, 17482040184, 17226112758, 16969340014,
  16711733049, 16453260938, 16193913387, 15933679842, 15672549407, 15410533379, 15147597728, 14883730582, 14618919736, 14353186914,
  14086502947, 13818802434, 13550125903, 13280446861, 13009728171, 12737995670, 12465189173, 12191344080, 11916385969, 11640336014,
  11363165395, 11084853257, 10805383659, 10524732293, 10242873646, 9959788782, 9675454026, 9389844835, 9102937439, 8814699477,
  8525126860, 8234164200, 7941779607, 7647939457, 7352607944, 7055746796, 6757316148, 6457272352, 6155569880, 5852159280,
  5546998980, 5240016977, 4931151313, 4620334782, 4307493656, 3992547011, 3675406145, 3355972171, 3034139138, 2709775475,
  2382739619, 2052868700, 1719972110, 1383825895, 1044156247, 700627805, 352812941, 0]

private def c171_out : List Nat :=
[0, 292477419, 584358766, 875644026, 1166333184, 1456426225, 1745923135, 2034823899, 2323128502, 2610836929,
  2897949166, 3184465197, 3470385009, 3755708586, 4040435914, 4324566978, 4608101764, 4891040257, 5173382442, 5455128305,
  5736277832, 6016831008, 6296787818, 6576148249, 6854912285, 7133079913, 7410651118, 7687625886, 7964004203, 8239786054,
  8514971425, 8789560303, 9063552673, 9336948520, 9609747831, 9881950592, 10153556789, 10424566408, 10694979435, 10964795856,
  11234015658, 11502638826, 11770665347, 12038095207, 12304928393, 12571164890, 12836804686, 13101847767, 13366294119, 13630143729,
  13893396583, 14156052669, 14418111973, 14679574481, 14940440181, 15200709059, 15460381103, 15719456299, 15977934634, 16235816096,
  16493100671, 16749788347, 17005879111, 17261372951, 17516269853, 17770569806, 18024272796, 18277378812, 18529887841, 18781799870,
  19033114888, 19283832882, 19533953840, 19783477750, 20032404600, 20280734378, 20528467072, 20775602671, 21022141163, 21268082536,
  21513426778, 21758173878, 22002323825, 22245876607, 22488832213, 22731190632, 22972951852, 23214115863, 23454682653, 23694652212,
  23934024528, 24172799591, 24410977390, 24648557914, 24885541153, 25121927096, 25357715732, 25592907051, 25827501043, 26061497698,
  26294897005, 26527698954, 26759903535, 26991510738, 27222520553, 27452932970, 27682747980, 27911965572, 28140585737, 28368608465,
  28596033746, 28822861570, 29049091929, 29274724812, 29499760210, 29724198114, 29948038514, 30171281401, 30393926766, 30615974599,
  30837424891, 31058277633, 31278532815, 31498190429, 31717250465, 31935712913, 32153577765, 32370845011, 32587514642, 32803586649,
  33019061023, 33233937754, 33448216833, 33661898251, 33874981998, 34087468065, 34299356443, 34510647122, 34721340093, 34931435346,
  35140932871, 35349832659, 35558134701, 35765838986, 35972945505, 36179454248, 36385365206, 36590678368, 36795393725, 36999511267,
  37203030984, 37405952866, 37608276903, 37810003086, 38011131404, 38211661847, 38411594405, 38610929068, 38809665826, 39007804669,
  39205345587, 39402288569, 39598633606, 39794380688, 39989529804, 40184080944, 40378034099, 40571389258, 40764146411, 40956305548,
  41147866660, 41338829736, 41529194767, 41718961742, 41908130652, 42096701487, 42284674237, 42472048893, 42658825444, 42845003882,
  43030584197, 43215566379, 43399950419, 43583736308, 43766924037, 43949513596, 44131504977, 44312898170, 44493693167, 44673889959,
  44853488538, 45032488895, 45210891021, 45388694909, 45565900550, 45742507936, 45918517059, 46093927912, 46268740486, 46442954775,
  46616570771, 46789588466, 46962007854, 47133828928, 47305051681, 47475676106, 47645702197, 47815129947, 47983959351, 48152190402,
  48319823095, 48486857424, 48653293384, 48819130969, 48984370174, 49149010994, 49313053425, 49476497462, 49639343100, 49801590336,
  49963239165, 50124289584, 50284741589, 50444595176, 50603850342, 50762507084, 50920565399, 51078025285, 51234886739, 51391149758,
  51546814341, 51701880485, 51856348189, 52010217451, 52163488270, 52316160644, 52468234573, 52619710055, 52770587090, 52920865677,
  53070545816, 53219627506, 53368110748, 53515995541, 53663281886, 53809969783, 53956059232, 54101550235, 54246442792, 54390736903,
  54534432570, 54677529794, 54820028576, 54961928918, 55103230821, 55243934286, 55384039315, 55523545909, 55662454070, 55800763800,
  55938475101, 56075587974, 56212102421, 56348018444, 56483336045, 56618055226, 56752175988, 56885698333, 57018622262, 57150947777,
  57282674880, 57413803572, 57544333854, 57674265727, 57803599193, 57932334252, 58060470904, 58188009150, 58314948991, 58441290426,
  58567033455, 58692178077, 58816724291, 58940672096, 59064021491, 59186772473, 59308925040, 59430479189, 59551434916, 59671792218,
  59791551090, 59910711528, 60029273526, 60147237077, 60264602175, 60381368812, 60497536979, 60613106667, 60728077866, 60842450566,
  60956224755, 61069400420, 61181977550, 61293956131, 61405336150, 61516117593, 61626300445, 61735884693, 61844870321, 61953257315,
  62061045659, 62168235339, 62274826339, 62380818644, 62486212239, 62591007108, 62695203236, 62798800608, 62901799210, 63004199026,
  63106000043, 63207202245, 63307805619, 63407810151, 63507215828, 63606022637, 63704230565, 63801839600, 63898849730, 63995260944,
  64091073231, 64186286581, 64280900984, 64374916430, 64468332911, 64561150419, 64653368946, 64744988485, 64836009030, 64926430575,
  65016253115, 65105476646, 65194101164, 65282126665, 65369553148, 65456380611, 65542609052, 65628238472, 65713268871, 65797700251,
  65881532613, 65964765960, 66047400296, 66129435624, 66210871950, 66291709279, 66371947618, 66451586974, 66530627355, 66609068769,
  66686911226, 66764154737, 66840799312, 66916844962, 66992291700, 67067139540, 67141388495, 67215038579, 67288089808, 67360542197,
  67432395763, 67503650523, 67574306496, 67644363699, 67713822152, 67782681875, 67850942888, 67918605212, 67985668868, 68052133879,
  68118000267, 68183268055, 68247937267, 68312007928, 68375480062, 68438353695, 68500628852, 68562305559, 68623383843, 68683863731,
  68743745250, 68803028428, 68861713293, 68919799872, 68977288195, 69034178289, 69090470184, 69146163908, 69201259491, 69255756961,
  69309656347, 69362957679, 69415660985, 69467766295, 69519273637, 69570183039, 69620494530, 69670208139, 69719323893, 69767841819,
  69815761945, 69863084297, 69909808902, 69955935785, 70001464971, 70046396484, 70090730349, 70134466588, 70177605223, 70220146276,
  70262089767, 70303435715, 70344184139, 70384335055, 70423888480, 70462844428, 70501202913, 70538963947, 70576127540, 70612693702,
  70648662439, 70684033757, 70718807661, 70752984152, 70786563230, 70819544892, 70851929135, 70883715952, 70914905335, 70945497272,
  70975491749, 71004888750, 71033688255, 71061890243, 71089494688, 71116501561, 71142910831, 71168722463, 71193936417, 71218552652,
  71242571121, 71265991773, 71288814554, 71311039404, 71332666260, 71353695053, 71374125709, 71393958149, 71413192288, 71431828036,
  71449865295, 71467303963, 71484143929, 71500385075, 71516027277, 71531070401, 71545514305, 71559358837, 71572603854, 71585249223,
  71597294818, 71608740526, 71619586243, 71629831875, 71639477335, 71648522544, 71656967431, 71664811932, 71672055991, 71678699559,
  71684742593, 71690185059, 71695026927, 71699268176, 71702908791, 71705948763, 71708388088, 71710226769, 71711464816, 71712102243,
  71712139070, 71711575322, 71710411031, 71708646232, 71706280968, 71703315286, 71699749238, 71695582880, 71690816273, 71685449482,
  71679482576, 71672915628, 71665748715, 71657981918, 71649615321, 71640649012, 71631083083, 71620917628, 71610152745, 71598788535,
  71586825102, 71574262552, 71561100995, 71547340542, 71532981307, 71518023409, 71502466966, 71486312099, 71469558930, 71452207582,
  71434258182, 71415710856, 71396565733, 71376822943, 71356482616, 71335544884, 71314009880, 71291877737, 71269148589, 71245822570,
  71221899814, 71197380456, 71172264631, 71146552474, 71120244119, 71093339700, 71065839350, 71037743202, 71009051388, 70979764040,
  70949881287, 70919403259, 70888330083, 70856661886, 70824398792, 70791540924, 70758088403, 70724041348, 70689399876, 70654164104,
  70618334153, 70581910141, 70544892182, 70507280387, 70469074864, 70430275717, 70390883046, 70350896947, 70310317515, 70269144841,
  70227379011, 70185020106, 70142068202, 70098523370, 70054385676, 70009655181, 69964331940, 69918416002, 69871907410, 69824806203,
  69777112411, 69728826059, 69679947165, 69630475741, 69580411793, 69529755321, 69478506316, 69426664762, 69374230635, 69321203902,
  69267584522, 69213372446, 69158567615, 69103169962, 69047179409, 68990595869, 68933419246, 68875649433, 68817286311, 68758329753,
  68698779621, 68638635763, 68577898016, 68516566205, 68454640143, 68392119629, 68329004450, 68265294378, 68200989171, 68136088574,
  68070592315, 68004500108, 67937811650, 67870526622, 67802644688, 67734165495, 67665088670, 67595413823, 67525140543, 67454268401,
  67382796946, 67310725705, 67238054184, 67164781864, 67090908202, 67016432630, 66941354554, 66865673351, 66789388370, 66712498930,
  66635004318, 66556903789, 66478196561, 66398881817, 66318958700, 66238426313, 66157283713, 66075529913, 65993163875, 65910184508,
  65826590663, 65742381128, 65657554623, 65572109794, 65486045202, 65399359315, 65312050493, 65224116965, 65135560127, 65046381356,
  64956582012, 64866163795, 64775128556, 64683477582, 64591212142, 64498333463, 64404842778, 64310741302, 64216030232, 64120710748,
  64024783984, 63928251084, 63831113172, 63733371355, 63635026721, 63536080314, 63436533133, 63336386212, 63235640621, 63134297303,
  63032357156, 62929821169, 62826690284, 62722965454, 62618647752, 62513738037, 62408237119, 62302145820, 62195464999, 62088195439,
  61980337906, 61871893144, 61762861880, 61653244823, 61543042690, 61432256181, 61320885946, 61208932616, 61096396833, 60983279219,
  60869580440, 60755301079, 60640441605, 60525002530, 60408984347, 60292388075, 60175213710, 60057461716, 59939132536, 59820226594,
  59700744293, 59580686016, 59460052123, 59338842955, 59217058796, 59094699944, 58971766676, 58848259247, 58724177890, 58599522817,
  58474294180, 58348492146, 58222116860, 58095168444, 57967646996, 57839552554, 57710885171, 57581644876, 57451831674, 57321445546,
  57190486449, 57058954315, 56926849052, 56794170501, 56660918519, 56527092937, 56392693560, 56257720168, 56122172512, 55986050831,
  55849355761, 55712086876, 55574243806, 55435826067, 55296833143, 55157264581, 55017119805, 54876398210, 54735099715, 54593223648,
  54450769304, 54307735946, 54164122803, 54019929071, 53875153912, 53729796551, 53583856078, 53437331546, 53290221971, 53142526436,
  52994243880, 52845373201, 52695913368, 52545863196, 52395221797, 52243988013, 52092160527, 51939737978, 51786718958, 51633102012,
  51478885757, 51324068640, 51168649054, 51012625342, 50855995791, 50698758765, 50540912439, 50382454929, 50223384290, 50063698717,
  49903396242, 49742474529, 49580931492, 49418764901, 49255972323, 49092551490, 48928499795, 48763814854, 48598493862, 48432534152,
  48265932907, 48098687202, 47930794038, 47762250290, 47593052702, 47423197927, 47252682499, 47081502829, 46909655209, 46737135764,
  46563940618, 46390065594, 46215506352, 46040258382, 45864316989, 45687677284, 45510334172, 45332282332, 45153516210, 44974029993,
  44793817661, 44612872806, 44431188697, 44248758248, 44065573984, 43881628001, 43696911921, 43511416837, 43325133276, 43138051050,
  42950159202, 42761445887, 42571898216, 42381502064, 42190241788, 41998099876, 41805056416, 41611087452, 41416732419, 41221989585,
  41026857210, 40831395133, 40635630600, 40439469189, 40242909098, 40045944239, 39848577036, 39650805630, 39452628140, 39254042667,
  39055042902, 38855631297, 38655805892, 38455564704, 38254905732, 38053822431, 37852308171, 37650369994, 37448015027, 37245222659,
  37041986031, 36838321690, 36634222745, 36429691734, 36224750348, 36019362811, 35813521979, 35607230344, 35400495333, 35193304741,
  34985656138, 34777547056, 34568975017, 34359937501, 34150437062, 33940471152, 33730032017, 33519117001, 33307728692, 33095864401,
  32883532049, 32670718253, 32457404027, 32243597309, 32029295216, 31814588440, 31599302678, 31383518214, 31167232032, 30950441077,
  30733142250, 30515332410, 30297008372, 30078166907, 29858798836, 29638906744, 29418487259, 29197536960, 28976052376, 28754029985,
  28531460020, 28308345050, 28084681391, 27860465312, 27635693002, 27410354134, 27184451264, 26957980424, 26730937553, 26503318539,
  26275119203, 26046335296, 25816962498, 25586989490, 25356418740, 25125245705, 24893465761, 24661074203, 24428066244, 24194524785,
  23960518199, 23725865141, 23490575219, 23254628147, 23018018419, 22780755816, 22542819244, 22304202903, 22064995903, 21825097045,
  21584500141, 21343198908, 21101186901, 20858457557, 20615004190, 20370837091, 20125932089, 19880282053, 19633879659, 19386735453,
  19138823746, 18890136738, 18640685127, 18390441966, 18139456438, 17887681673, 17635089404, 17381670614, 17127416014, 16872316096,
  16616381957, 16359582673, 16101907949, 15843347230, 15583889621, 15323546419, 15062283595, 14800089275, 14536951255, 14272891259,
  14007880118, 13741852431, 13474848726, 13206842510, 12937796646, 12667736971, 12396603300, 12124431033, 11851145749, 11576768620,
  11301270827, 11024631515, 10746834743, 10467856203, 10187670382, 9906258344, 9623596414, 9339660049, 9054425479, 8767860343,
  8479960552, 8190670718, 7899958952, 7607791628, 7314132942, 7018944620, 6722186798, 6423815828, 6123786182, 5822048409,
  5518560936, 5213251759, 4906058922, 4596915217, 4285746918, 3972473099, 3657005059, 3339243911, 3019083704, 2696392867,
  2371029837, 2042831744, 1711607980, 1377134591, 1039137769, 697282153, 351140115, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 977 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 847 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118204248 119120560 1000000 tailC_130_1024 847 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 781359601100 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    781359601100 * 916312 ^ 300 ≤ 4 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 4 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 977, (runPrimalTours 977 130 1024 300 (gsInitList180 977)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 977) (b := 130) (epsP := 1024) (s_sub_b := 847) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118204248) (bp := 119120560) (p := 916312) (q := 1000000)
    (D := 1000000000) (A := 781359601100) (B := 4) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 977 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 807) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 977 170 44000 7 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 807) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 977 170 44000 21 u130 = c170_out := by
  have ha0 : runPrimalTours 977 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 977 170 44000 21 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 977 170 44000 t u130) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 977 170 44000 14 7 u130).trans
        ((congrArg (runPrimalTours 977 170 44000 7) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 977 171 44000 6 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 806) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 977 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 977 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 290995355 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 977 W14_D_FIN W14_EPS_172 (runCone 977 w14OuterCone c171_out) = 290995355 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 290995355 D24 (58391320 * 58391320) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 977 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 977 977 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 977 977 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 977, (gsSchedUQ24_180 977 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 977 w14OuterStages = (runPrimalTours 977 171 W14_EPS_172 6 (runPrimalTours 977 170 W14_EPS_172 21 (runPrimalTours 977 130 W14_EPS_PRE 300 (gsInitList180 977)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 977 w14OuterStages = (runPrimalTours 977 171 44000 6 (runPrimalTours 977 170 44000 21 (runPrimalTours 977 130 1024 300 (gsInitList180 977)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 977, (runPrimalTours 977 170 44000 21 (runPrimalTours 977 130 1024 300 (gsInitList180 977))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 977 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 977) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 977) (le_refl 977)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 977) (le_refl 977)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 290995355 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 977 W14_D_FIN W14_EPS_172
            (runCone 977 w14OuterCone (gsSchedUQ24_180 977 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 977 W14_D_FIN W14_EPS_172 (runCone 977 w14OuterCone c171_out) := hmono_n
      _ = 290995355 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((290995355 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((58391320 * 58391320 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
