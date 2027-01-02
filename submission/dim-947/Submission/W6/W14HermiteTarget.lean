import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 947` Hermite Multiplier (`gamma = 44476179 / 10000 = 4447.617900`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x1 -> 170x20 -> 171x5 -> 172x1` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `281861107` (`gamma_exact = 4447.580767 <= 4447.617900`).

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
def W14_GAMMA_NUM : Nat := 44476179
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 20 W14_EPS_172
  , .primal 171 5 W14_EPS_172
  , .primal 172 1 W14_EPS_172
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
[0, 2389490048, 4773928320, 7153314816, 9527649536, 11896932480, 14261163648, 16620343040, 18974470656, 21323546496,
  23667570560, 26006542848, 28340463360, 30669332096, 32993149056, 35311914240, 37625627648, 39934289280, 42237899136, 44536457216,
  46829963520, 49118418048, 51401820800, 53680171776, 55953470976, 58221718400, 60484914048, 62743057920, 64996150016, 67244190336,
  69487178880, 71725115648, 73958000640, 76185833856, 78408615296, 80626344960, 82839022848, 85046648960, 87249223296, 89446745856,
  91639216640, 93826635648, 96009002880, 98186318336, 100358582016, 102525793920, 104687954048, 106845062400, 108997118976, 111144123776,
  113286076800, 115422978048, 117554827520, 119681625216, 121803371136, 123920065280, 126031707648, 128138298240, 130239837056, 132336324096,
  134427759360, 136514142848, 138595474560, 140671754496, 142742982656, 144809159040, 146870283648, 148926356480, 150977377536, 153023346816,
  155064264320, 157100130048, 159130944000, 161156706176, 163177416576, 165193075200, 167203682048, 169209237120, 171209740416, 173205191936,
  175195591680, 177180939648, 179161235840, 181136480256, 183106672896, 185071813760, 187031902848, 188986940160, 190936925696, 192881859456,
  194821741440, 196756571648, 198686350080, 200611076736, 202530751616, 204445374720, 206354946048, 208259465600, 210158933376, 212053349376,
  213942713600, 215827026048, 217706286720, 219580495616, 221449652736, 223313758080, 225172811648, 227026813440, 228875763456, 230719661696,
  232558508160, 234392302848, 236221045760, 238044736896, 239863376256, 241676963840, 243485499648, 245288983680, 247087415936, 248880796416,
  250669125120, 252452402048, 254230627200, 256003800576, 257771922176, 259534992000, 261293010048, 263045976320, 264793890816, 266536753536,
  268274564480, 270007323648, 271735031040, 273457686656, 275175290496, 276887842560, 278595342848, 280297791360, 281995188096, 283687533056,
  285374826240, 287057067648, 288734257280, 290406395136, 292073481216, 293735515520, 295392498048, 297044428800, 298691307776, 300333134976,
  301969910400, 303601634048, 305228305920, 306849926016, 308466494336, 310078010880, 311684475648, 313285888640, 314882249856, 316473559296,
  318059816960, 319641022848, 321217176960, 322788279296, 324354329856, 325915328640, 327471275648, 329022170880, 330568014336, 332108806016,
  333644545920, 335175234048, 336700870400, 338221454976, 339736987776, 341247468800, 342752898048, 344253275520, 345748601216, 347238875136,
  348724097280, 350204267648, 351679386240, 353149453056, 354614468096, 356074431360, 357529342848, 358979202560, 360424010496, 361863766656,
  363298471040, 364728123648, 366152724480, 367572273536, 368986770816, 370396216320, 371800610048, 373199952000, 374594242176, 375983480576,
  377367667200, 378746802048, 380120885120, 381489916416, 382853895936, 384212823680, 385566699648, 386915523840, 388259296256, 389598016896,
  390931685760, 392260302848, 393583868160, 394902381696, 396215843456, 397524253440, 398827611648, 400125918080, 401419172736, 402707375616,
  403990526720, 405268626048, 406541673600, 407809669376, 409072613376, 410330505600, 411583346048, 412831134720, 414073871616, 415311556736,
  416544190080, 417771771648, 418994301440, 420211779456, 421424205696, 422631580160, 423833902848, 425031173760, 426223392896, 427410560256,
  428592675840, 429769739648, 430941751680, 432108711936, 433270620416, 434427477120, 435579282048, 436726035200, 437867736576, 439004386176,
  440135984000, 441262530048, 442384024320, 443500466816, 444611857536, 445718196480, 446819483648, 447915719040, 449006902656, 450093034496,
  451174114560, 452250142848, 453321119360, 454387044096, 455447917056, 456503738240, 457554507648, 458600225280, 459640891136, 460676505216,
  461707067520, 462732578048, 463753036800, 464768443776, 465778798976, 466784102400, 467784354048, 468779553920, 469769702016, 470754798336,
  471734842880, 472709835648, 473679776640, 474644665856, 475604503296, 476559288960, 477509022848, 478453704960, 479393335296, 480327913856,
  481257440640, 482181915648, 483101338880, 484015710336, 484925030016, 485829297920, 486728514048, 487622678400, 488511790976, 489395851776,
  490274860800, 491148818048, 492017723520, 492881577216, 493740379136, 494594129280, 495442827648, 496286474240, 497125069056, 497958612096,
  498787103360, 499610542848, 500428930560, 501242266496, 502050550656, 502853783040, 503651963648, 504445092480, 505233169536, 506016194816,
  506794168320, 507567090048, 508334960000, 509097778176, 509855544576, 510608259200, 511355922048, 512098533120, 512836092416, 513568599936,
  514296055680, 515018459648, 515735811840, 516448112256, 517155360896, 517857557760, 518554702848, 519246796160, 519933837696, 520615827456,
  521292765440, 521964651648, 522631486080, 523293268736, 523949999616, 524601678720, 525248306048, 525889881600, 526526405376, 527157877376,
  527784297600, 528405666048, 529021982720, 529633247616, 530239460736, 530840622080, 531436731648, 532027789440, 532613795456, 533194749696,
  533770652160, 534341502848, 534907301760, 535468048896, 536023744256, 536574387840, 537119979648, 537660519680, 538196007936, 538726444416,
  539251829120, 539772162048, 540287443200, 540797672576, 541302850176, 541802976000, 542298050048, 542788072320, 543273042816, 543752961536,
  544227828480, 544697643648, 545162407040, 545622118656, 546076778496, 546526386560, 546970942848, 547410447360, 547844900096, 548274301056,
  548698650240, 549117947648, 549532193280, 549941387136, 550345529216, 550744619520, 551138658048, 551527644800, 551911579776, 552290462976,
  552664294400, 553033074048, 553396801920, 553755478016, 554109102336, 554457674880, 554801195648, 555139664640, 555473081856, 555801447296,
  556124760960, 556443022848, 556756232960, 557064391296, 557367497856, 557665552640, 557958555648, 558246506880, 558529406336, 558807254016,
  559080049920, 559347794048, 559610486400, 559868126976, 560120715776, 560368252800, 560610738048, 560848171520, 561080553216, 561307883136,
  561530161280, 561747387648, 561959562240, 562166685056, 562368756096, 562565775360, 562757742848, 562944658560, 563126522496, 563303334656,
  563475095040, 563641803648, 563803460480, 563960065536, 564111618816, 564258120320, 564399570048, 564535968000, 564667314176, 564793608576,
  564914851200, 565031042048, 565142181120, 565248268416, 565349303936, 565445287680, 565536219648, 565622099840, 565702928256, 565778704896,
  565849429760, 565915102848, 565975724160, 566031293696, 566081811456, 566127277440, 566167691648, 566203054080, 566233364736, 566258623616,
  566278830720, 566293986048, 566304089600, 566309141376, 566309141376, 566304089600, 566293986048, 566278830720, 566258623616, 566233364736,
  566203054080, 566167691648, 566127277440, 566081811456, 566031293696, 565975724160, 565915102848, 565849429760, 565778704896, 565702928256,
  565622099840, 565536219648, 565445287680, 565349303936, 565248268416, 565142181120, 565031042048, 564914851200, 564793608576, 564667314176,
  564535968000, 564399570048, 564258120320, 564111618816, 563960065536, 563803460480, 563641803648, 563475095040, 563303334656, 563126522496,
  562944658560, 562757742848, 562565775360, 562368756096, 562166685056, 561959562240, 561747387648, 561530161280, 561307883136, 561080553216,
  560848171520, 560610738048, 560368252800, 560120715776, 559868126976, 559610486400, 559347794048, 559080049920, 558807254016, 558529406336,
  558246506880, 557958555648, 557665552640, 557367497856, 557064391296, 556756232960, 556443022848, 556124760960, 555801447296, 555473081856,
  555139664640, 554801195648, 554457674880, 554109102336, 553755478016, 553396801920, 553033074048, 552664294400, 552290462976, 551911579776,
  551527644800, 551138658048, 550744619520, 550345529216, 549941387136, 549532193280, 549117947648, 548698650240, 548274301056, 547844900096,
  547410447360, 546970942848, 546526386560, 546076778496, 545622118656, 545162407040, 544697643648, 544227828480, 543752961536, 543273042816,
  542788072320, 542298050048, 541802976000, 541302850176, 540797672576, 540287443200, 539772162048, 539251829120, 538726444416, 538196007936,
  537660519680, 537119979648, 536574387840, 536023744256, 535468048896, 534907301760, 534341502848, 533770652160, 533194749696, 532613795456,
  532027789440, 531436731648, 530840622080, 530239460736, 529633247616, 529021982720, 528405666048, 527784297600, 527157877376, 526526405376,
  525889881600, 525248306048, 524601678720, 523949999616, 523293268736, 522631486080, 521964651648, 521292765440, 520615827456, 519933837696,
  519246796160, 518554702848, 517857557760, 517155360896, 516448112256, 515735811840, 515018459648, 514296055680, 513568599936, 512836092416,
  512098533120, 511355922048, 510608259200, 509855544576, 509097778176, 508334960000, 507567090048, 506794168320, 506016194816, 505233169536,
  504445092480, 503651963648, 502853783040, 502050550656, 501242266496, 500428930560, 499610542848, 498787103360, 497958612096, 497125069056,
  496286474240, 495442827648, 494594129280, 493740379136, 492881577216, 492017723520, 491148818048, 490274860800, 489395851776, 488511790976,
  487622678400, 486728514048, 485829297920, 484925030016, 484015710336, 483101338880, 482181915648, 481257440640, 480327913856, 479393335296,
  478453704960, 477509022848, 476559288960, 475604503296, 474644665856, 473679776640, 472709835648, 471734842880, 470754798336, 469769702016,
  468779553920, 467784354048, 466784102400, 465778798976, 464768443776, 463753036800, 462732578048, 461707067520, 460676505216, 459640891136,
  458600225280, 457554507648, 456503738240, 455447917056, 454387044096, 453321119360, 452250142848, 451174114560, 450093034496, 449006902656,
  447915719040, 446819483648, 445718196480, 444611857536, 443500466816, 442384024320, 441262530048, 440135984000, 439004386176, 437867736576,
  436726035200, 435579282048, 434427477120, 433270620416, 432108711936, 430941751680, 429769739648, 428592675840, 427410560256, 426223392896,
  425031173760, 423833902848, 422631580160, 421424205696, 420211779456, 418994301440, 417771771648, 416544190080, 415311556736, 414073871616,
  412831134720, 411583346048, 410330505600, 409072613376, 407809669376, 406541673600, 405268626048, 403990526720, 402707375616, 401419172736,
  400125918080, 398827611648, 397524253440, 396215843456, 394902381696, 393583868160, 392260302848, 390931685760, 389598016896, 388259296256,
  386915523840, 385566699648, 384212823680, 382853895936, 381489916416, 380120885120, 378746802048, 377367667200, 375983480576, 374594242176,
  373199952000, 371800610048, 370396216320, 368986770816, 367572273536, 366152724480, 364728123648, 363298471040, 361863766656, 360424010496,
  358979202560, 357529342848, 356074431360, 354614468096, 353149453056, 351679386240, 350204267648, 348724097280, 347238875136, 345748601216,
  344253275520, 342752898048, 341247468800, 339736987776, 338221454976, 336700870400, 335175234048, 333644545920, 332108806016, 330568014336,
  329022170880, 327471275648, 325915328640, 324354329856, 322788279296, 321217176960, 319641022848, 318059816960, 316473559296, 314882249856,
  313285888640, 311684475648, 310078010880, 308466494336, 306849926016, 305228305920, 303601634048, 301969910400, 300333134976, 298691307776,
  297044428800, 295392498048, 293735515520, 292073481216, 290406395136, 288734257280, 287057067648, 285374826240, 283687533056, 281995188096,
  280297791360, 278595342848, 276887842560, 275175290496, 273457686656, 271735031040, 270007323648, 268274564480, 266536753536, 264793890816,
  263045976320, 261293010048, 259534992000, 257771922176, 256003800576, 254230627200, 252452402048, 250669125120, 248880796416, 247087415936,
  245288983680, 243485499648, 241676963840, 239863376256, 238044736896, 236221045760, 234392302848, 232558508160, 230719661696, 228875763456,
  227026813440, 225172811648, 223313758080, 221449652736, 219580495616, 217706286720, 215827026048, 213942713600, 212053349376, 210158933376,
  208259465600, 206354946048, 204445374720, 202530751616, 200611076736, 198686350080, 196756571648, 194821741440, 192881859456, 190936925696,
  188986940160, 187031902848, 185071813760, 183106672896, 181136480256, 179161235840, 177180939648, 175195591680, 173205191936, 171209740416,
  169209237120, 167203682048, 165193075200, 163177416576, 161156706176, 159130944000, 157100130048, 155064264320, 153023346816, 150977377536,
  148926356480, 146870283648, 144809159040, 142742982656, 140671754496, 138595474560, 136514142848, 134427759360, 132336324096, 130239837056,
  128138298240, 126031707648, 123920065280, 121803371136, 119681625216, 117554827520, 115422978048, 113286076800, 111144123776, 108997118976,
  106845062400, 104687954048, 102525793920, 100358582016, 98186318336, 96009002880, 93826635648, 91639216640, 89446745856, 87249223296,
  85046648960, 82839022848, 80626344960, 78408615296, 76185833856, 73958000640, 71725115648, 69487178880, 67244190336, 64996150016,
  62743057920, 60484914048, 58221718400, 55953470976, 53680171776, 51401820800, 49118418048, 46829963520, 44536457216, 42237899136,
  39934289280, 37625627648, 35311914240, 32993149056, 30669332096, 28340463360, 26006542848, 23667570560, 21323546496, 18974470656,
  16620343040, 14261163648, 11896932480, 9527649536, 7153314816, 4773928320, 2389490048, 0]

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

private def tailC_172_44000 : List Nat :=
[50593546, 50505050, 50416069, 50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153,
  49829983, 49735283, 49640045, 49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762,
  48839834, 48739360, 48647499, 48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395,
  47816652, 47704974, 47602348, 47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293,
  46685646, 46566144, 46451052, 46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998,
  45489553, 45366797, 45243136, 45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065,
  44213610, 44081117, 43947570, 43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831,
  42826092, 42682142, 42536933, 42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628,
  41320552, 41163010, 41003976, 40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920,
  39877523, 39690069, 39595536, 39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218,
  38023290, 37813796, 37601635, 37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114,
  35918725, 35681036, 35439910, 35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451,
  33420760, 33144574, 32863765, 32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316,
  30479114, 30183911, 29825491, 29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246,
  26908643, 26502229, 26087431, 25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458,
  22285115, 21733163, 21161145, 20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020,
  15571384, 14693857, 13764184, 12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640,
  2499038]

private def sStar130 : List Nat :=
[0, 340928398, 681137291, 1020626679, 1359396562, 1697446940, 2034777813, 2371389181, 2707281044, 3042453402,
  3376906254, 3710639601, 4043653443, 4375947780, 4707522612, 5038377938, 5368513759, 5697930075, 6026626885, 6354604190,
  6681861990, 7008400284, 7334219073, 7659318357, 7983698135, 8307358408, 8630299175, 8952520437, 9274022194, 9594804445,
  9914867191, 10234210431, 10552834166, 10870738395, 11187923119, 11504388337, 11820134050, 12135160257, 12449466959, 12763054155,
  13075921846, 13388070031, 13699498711, 14010207885, 14320197554, 14629467717, 14938018375, 15245849527, 15552961174, 15859353316,
  16165025952, 16469979083, 16774212709, 17077726829, 17380521444, 17682596554, 17983952159, 18284588259, 18584504853, 18883701942,
  19182179526, 19479937605, 19776976179, 20073295248, 20368894813, 20663774873, 20957935428, 21251376478, 21544098024, 21836100065,
  22127382601, 22417945633, 22707789160, 22996913183, 23285317701, 23573002715, 23859968224, 24146214229, 24431740730, 24716547726,
  25000635218, 25284003206, 25566651690, 25848580670, 26129790146, 26410280117, 26690050584, 26969101547, 27247433006, 27525044961,
  27801937412, 28078110359, 28353563802, 28628297741, 28902312176, 29175607107, 29448182533, 29720038455, 29991174873, 30261591787,
  30531289197, 30800267102, 31068525503, 31336064400, 31602883792, 31868983680, 32134364063, 32399024942, 32662966316, 32926188185,
  33188690550, 33450473410, 33711536765, 33971880615, 34231504960, 34490409799, 34748595133, 35006060962, 35262807285, 35518834103,
  35774141415, 36028729221, 36282597521, 36535746315, 36788175603, 37039885385, 37290875661, 37541146431, 37790697694, 38039529451,
  38287641701, 38535034444, 38781707680, 39027661410, 39272895633, 39517410348, 39761205556, 40004281257, 40246637451, 40488274138,
  40729191317, 40969388989, 41208867153, 41447625810, 41685664959, 41922984601, 42159584735, 42395465362, 42630626481, 42865068093,
  43098790197, 43331792794, 43564075884, 43795639466, 44026483541, 44256608109, 44486013170, 44714698724, 44942664771, 45169911311,
  45396438344, 45622245871, 45847333892, 46071702406, 46295351414, 46518280917, 46740490914, 46961981405, 47182752391, 47402803872,
  47622135849, 47840748321, 48058641289, 48275814753, 48492268713, 48708003169, 48923018122, 49137313572, 49350889519, 49563745964,
  49775882907, 49987300348, 50197998287, 50407976725, 50617235662, 50825775098, 51033595033, 51240695468, 51447076402, 51652737836,
  51857679770, 52061902205, 52265405140, 52468188575, 52670252511, 52871596948, 53072221886, 53272127325, 53471313264, 53669779704,
  53867526645, 54064554087, 54260862030, 54456450474, 54651319418, 54845468863, 55038898808, 55231609254, 55423600200, 55614871645,
  55805423590, 55995256034, 56184368977, 56372762419, 56560436359, 56747390797, 56933625733, 57119141166, 57303937096, 57488013522,
  57671370444, 57854007862, 58035925775, 58217124182, 58397603083, 58577362477, 58756402364, 58934722744, 59112323616, 59289204979,
  59465366833, 59640809177, 59815532010, 59989535332, 60162819143, 60335383442, 60507228228, 60678353501, 60848759261, 61018445506,
  61187412237, 61355659453, 61523187153, 61689995337, 61856084005, 62021453156, 62186102790, 62350032906, 62513243505, 62675734586,
  62837506148, 62998558192, 63158890717, 63318503724, 63477397212, 63635571181, 63793025631, 63949760563, 64105775976, 64261071870,
  64415648246, 64569505104, 64722642444, 64875060267, 65026758573, 65177737363, 65327996637, 65477536395, 65626356639, 65774457369,
  65921838585, 66068500289, 66214442481, 66359665163, 66504168335, 66647951999, 66791016155, 66933360805, 67074985949, 67215891589,
  67356077727, 67495544363, 67634291499, 67772319137, 67909627277, 68046215922, 68182085072, 68317234730, 68451664896, 68585375573,
  68718366762, 68850638464, 68982190681, 69113023415, 69243136667, 69372530438, 69501204730, 69629159544, 69756394882, 69882910745,
  70008707134, 70133784051, 70258141496, 70381779470, 70504697974, 70626897009, 70748376575, 70869136673, 70989177302, 71108498463,
  71227100156, 71344982380, 71462145135, 71578588421, 71694312236, 71809316580, 71923601451, 72037166849, 72150012772, 72262139218,
  72373546185, 72484233672, 72594201677, 72703450197, 72811979230, 72919788774, 73026878826, 73133249383, 73238900443, 73343832003,
  73448044060, 73551536611, 73654309653, 73756363182, 73857697196, 73958311691, 74058206664, 74157382112, 74255838031, 74353574418,
  74450591270, 74546888583, 74642466355, 74737324582, 74831463261, 74924882389, 75017581963, 75109561980, 75200822438, 75291363333,
  75381184663, 75470286426, 75558668619, 75646331241, 75733274289, 75819497762, 75905001658, 75989785975, 76073850712, 76157195869,
  76239821444, 76321727437, 76402913848, 76483380676, 76563127922, 76642155586, 76720463669, 76798052171, 76874921094, 76951070439,
  77026500208, 77101210403, 77175201027, 77248472081, 77321023569, 77392855494, 77463967859, 77534360667, 77604033923, 77672987631,
  77741221796, 77808736422, 77875531514, 77941607078, 78006963119, 78071599643, 78135516655, 78198714163, 78261192172, 78322950690,
  78383989723, 78444309278, 78503909363, 78562789985, 78620951152, 78678392871, 78735115151, 78791117999, 78846401423, 78900965431,
  78954810032, 79007935233, 79060341042, 79112027468, 79162994518, 79213242201, 79262770524, 79311579494, 79359669119, 79407039407,
  79453690364, 79499621996, 79544834310, 79589327312, 79633101007, 79676155400, 79718490495, 79760106296, 79801002806, 79841180028,
  79880637963, 79919376613, 79957395977, 79994696054, 80031276842, 80067138338, 80102280537, 80136703434, 80170407021, 80203391290,
  80235656231, 80267201831, 80298028077, 80328134954, 80357522445, 80386190533, 80414139199, 80441368424, 80467878188, 80493668469,
  80518739246, 80543090498, 80566722202, 80589634335, 80611826876, 80633299801, 80654053089, 80674086717, 80693400663, 80711994906,
  80729869425, 80747024199, 80763459208, 80779174433, 80794169855, 80808445456, 80822001219, 80834837129, 80846953170, 80858349328,
  80869025591, 80878981946, 80888218383, 80896734892, 80904531465, 80911608095, 80917964776, 80923601504, 80928518276, 80932715090,
  80936191946, 80938948845, 80940985789, 80942302782, 80942899831, 80942776942, 80941934124, 80940371387, 80938088742, 80935086203,
  80931363785, 80926921503, 80921759376, 80915877422, 80909275662, 80901954118, 80893912813, 80885151772, 80875671020, 80865470585,
  80854550494, 80842910778, 80830551466, 80817472591, 80803674185, 80789156281, 80773918914, 80757962120, 80741285934, 80723890393,
  80705775535, 80686941398, 80667388020, 80647115441, 80626123700, 80604412836, 80581982889, 80558833900, 80534965908, 80510378953,
  80485073074, 80459048311, 80432304703, 80404842288, 80376661104, 80347761188, 80318142577, 80287805305, 80256749407, 80224974916,
  80192481863, 80159270278, 80125340189, 80090691623, 80055324605, 80019239157, 79982435299, 79944913049, 79906672421, 79867713428,
  79828036080, 79787640382, 79746526337, 79704693943, 79662143196, 79618874087, 79574886603, 79530180725, 79484756432, 79438613695,
  79391752481, 79344172752, 79295874462, 79246857561, 79197121991, 79146667687, 79095494577, 79043602580, 78990991609, 78937661567,
  78883612347, 78828843833, 78773355899, 78717148408, 78660221211, 78602574146, 78544207039, 78485119702, 78425311930, 78364783503,
  78303534182, 78241563747, 78178871997, 78115458747, 78051323828, 77986467088, 77920888390, 77854587618, 77787564667, 77719819446,
  77651351879, 77582161904, 77512249472, 77441614548, 77370257110, 77298177148, 77225374664, 77151849671, 77077602195, 77002632271,
  76926939947, 76850525279, 76773388333, 76695529185, 76616947921, 76537644634, 76457619426, 76376872407, 76295403694, 76213213412,
  76130301693, 76046668676, 75962314504, 75877239329, 75791443306, 75704926596, 75617689365, 75529731783, 75441054025, 75351656268,
  75261538694, 75170701492, 75079144865, 74986869015, 74893874148, 74800160469, 74705728184, 74610577499, 74514708621, 74418121754,
  74320817108, 74222794891, 74124055309, 74024598565, 73924424860, 73823534392, 73721927356, 73619603943, 73516564340, 73412808730,
  73308337291, 73203150197, 73097247616, 72990629710, 72883296635, 72775248541, 72666485574, 72557007874, 72446815571, 72335908788,
  72224287638, 72111952225, 71998902645, 71885138982, 71770661311, 71655469695, 71539564185, 71422944821, 71305611631, 71187564630,
  71068803817, 70949329181, 70829140697, 70708238321, 70586621996, 70464291648, 70341247184, 70217488497, 70093015458, 69967827923,
  69841925725, 69715308678, 69587976575, 69459929187, 69331166263, 69201687527, 69071492679, 68940581393, 68808953317, 68676608072,
  68543545249, 68409764410, 68275265088, 68140046782, 68004108959, 67867451049, 67730072445, 67591972504, 67453150540, 67313605827,
  67173337594, 67032345023, 66890627249, 66748183355, 66605012370, 66461113266, 66316484954, 66171126279, 66025036020, 65878212880,
  65730655485, 65582362376, 65433332001, 65283562709, 65133052740, 64981800211, 64829803106, 64677059255, 64523566314, 64369321729,
  64214327622, 64058586161, 63902099394, 63744869208, 63586897535, 63428186271, 63268737995, 63108553925, 62947635888, 62785985673,
  62623605032, 62460495680, 62296659295, 62132097516, 61966811946, 61800804105, 61634075520, 61466627682, 61298462044, 61129580020,
  60959982986, 60789672234, 60618649065, 60446914741, 60274470487, 60101317488, 59927456840, 59752889653, 59577616995, 59401639896,
  59224959346, 59047576296, 58869491656, 58690706297, 58511220995, 58331036540, 58150153681, 57968573125, 57786295538, 57603321544,
  57419652400, 57235289879, 57050234345, 56864486234, 56678045823, 56490913343, 56303089100, 56114573235, 55925365844, 55735467706,
  55544878817, 55353599125, 55161628530, 54968966884, 54775613989, 54581569597, 54386833542, 54191405473, 53995284986, 53798471625,
  53600965019, 53402764601, 53203869749, 53004279929, 52803994403, 52603012817, 52401334459, 52198958406, 51995883672, 51792109209,
  51587633901, 51382456729, 51176576442, 50969991721, 50762701175, 50554703341, 50345996853, 50136580094, 49926451370, 49715608904,
  49504051102, 49291776156, 49078781770, 48865065978, 48650626625, 48435461287, 48219567757, 48002943384, 47785585808, 47567492115,
  47348659578, 47129085269, 46908766121, 46687698970, 46465880488, 46243307178, 46019975424, 45795881455, 45571021342, 45345391004,
  45118986141, 44891802457, 44663835262, 44435079658, 44205530527, 43975182514, 43744030012, 43512067151, 43279287773, 43045685415,
  42811253286, 42575984328, 42339870984, 42102905281, 41865078791, 41626382585, 41386807182, 41146342494, 40904977753, 40662701460,
  40419501199, 40175363562, 39930273999, 39684216614, 39437173920, 39189126476, 38940052437, 38689926894, 38438720149, 38187037756,
  37934887637, 37682256413, 37429125099, 37175501638, 36921383148, 36666860325, 36411758868, 36156159063, 35900057899, 35643452323,
  35386339239, 35128715510, 34870577953, 34611923343, 34352742504, 34093038024, 33832806534, 33572044618, 33310748808, 33048915584,
  32786535185, 32523610183, 32260136896, 31996111599, 31731530484, 31466383229, 31200672393, 30934394012, 30667544030, 30400118339,
  30132112764, 29863523062, 29594344916, 29324567012, 29054191824, 28783214813, 28511631360, 28239436765, 27966626247, 27693282712,
  27419474538, 27145020386, 26869929870, 26594182709, 26317773404, 26040711742, 25762976635, 25484562290, 25205557823, 24925862042,
  24645468766, 24364371719, 24082564463, 23800040443, 23516792981, 23232832375, 22948134463, 22662692123, 22376498039, 22089562765,
  21801860622, 21513383820, 21224143067, 20934111425, 20643338086, 20351776192, 20059397488, 19766192968, 19472153354, 19177269150,
  18881551466, 18584969391, 18287512643, 17989170682, 17689932627, 17389809790, 17088768156, 16786795870, 16483880743, 16180044517,
  15875258042, 15569455935, 15262678744, 14954899997, 14646082579, 14336252349, 14025349147, 13713408397, 13400355704, 13086212268,
  12770949298, 12454545972, 12136986379, 11818246246, 11498300096, 11177129031, 10854709417, 10531016755, 10206027320, 9879708801,
  9552057162, 9223017072, 8892556702, 8560642493, 8227238712, 7892307164, 7555808070, 7217697874, 6877931151, 6536458562,
  6193238661, 5848199584, 5501279532, 5152411478, 4801521899, 4448530106, 4093347673, 3735876040, 3376009645, 3013617395,
  2648558324, 2280670329, 1909763826, 1535616293, 1157956070, 776451378, 390681752, 0]

private def eVec130 : List Nat :=
[0, 4116796, 8229594, 12338351, 16443024, 20543572, 24639953, 28732125, 32820046, 36903674,
  40982967, 45057885, 49128384, 53194425, 57255966, 61312964, 65365381, 69413173, 73456301, 77494724,
  81528400, 85557289, 89581351, 93600544, 97614829, 101624166, 105628513, 109627832, 113622081, 117611221,
  121595213, 125574016, 129547590, 133515897, 137478897, 141436550, 145388818, 149335660, 153277039, 157212915,
  161143248, 165068002, 168987136, 172900612, 176808392, 180710438, 184606711, 188497173, 192381785, 196260511,
  200133312, 204000151, 207860989, 211715790, 215564516, 219407129, 223243592, 227073869, 230897921, 234715714,
  238527208, 242332368, 246131158, 249923540, 253709479, 257488937, 261261880, 265028270, 268788072, 272541251,
  276287770, 280027593, 283760686, 287487012, 291206537, 294919225, 298625042, 302323952, 306015920, 309700912,
  313378893, 317049829, 320713685, 324370427, 328020020, 331662431, 335297626, 338925571, 342546232, 346159575,
  349765568, 353364176, 356955367, 360539107, 364115363, 367684102, 371245292, 374798899, 378344892, 381883238,
  385413904, 388936858, 392452069, 395959503, 399459130, 402950917, 406434833, 409910847, 413378927, 416839041,
  420291159, 423735249, 427171281, 430599224, 434019047, 437430719, 440834211, 444229491, 447616530, 450995298,
  454365764, 457727899, 461081673, 464427057, 467764021, 471092535, 474412571, 477724099, 481027091, 484321517,
  487607350, 490884559, 494153118, 497412996, 500664167, 503906602, 507140274, 510365153, 513581213, 516788427,
  519986765, 523176202, 526356710, 529528262, 532690830, 535844389, 538988911, 542124370, 545250739, 548367992,
  551476103, 554575045, 557664793, 560745321, 563816604, 566878615, 569931329, 572974721, 576008766, 579033439,
  582048714, 585054567, 588050974, 591037910, 594015349, 596983269, 599941645, 602890453, 605829669, 608759270,
  611679231, 614589529, 617490142, 620381044, 623262215, 626133630, 628995267, 631847103, 634689115, 637521281,
  640343580, 643155987, 645958483, 648751043, 651533648, 654306275, 657068903, 659821510, 662564075, 665296577,
  668018995, 670731308, 673433495, 676125536, 678807411, 681479099, 684140580, 686791833, 689432839, 692063579,
  694684032, 697294179, 699894001, 702483478, 705062591, 707631322, 710189651, 712737560, 715275030, 717802043,
  720318580, 722824623, 725320155, 727805157, 730279612, 732743501, 735196809, 737639516, 740071606, 742493062,
  744903867, 747304004, 749693456, 752072207, 754440241, 756797541, 759144091, 761479874, 763804877, 766119081,
  768422473, 770715035, 772996754, 775267614, 777527600, 779776697, 782014890, 784242164, 786458506, 788663900,
  790858333, 793041791, 795214258, 797375723, 799526170, 801665587, 803793960, 805911276, 808017521, 810112683,
  812196749, 814269706, 816331541, 818382243, 820421798, 822450195, 824467421, 826473465, 828468315, 830451960,
  832424387, 834385585, 836335544, 838274252, 840201699, 842117872, 844022763, 845916360, 847798652, 849669631,
  851529285, 853377604, 855214579, 857040200, 858854458, 860657342, 862448845, 864228956, 865997666, 867754967,
  869500850, 871235307, 872958328, 874669906, 876370032, 878058698, 879735897, 881401620, 883055860, 884698609,
  886329861, 887949607, 889557841, 891154555, 892739743, 894313398, 895875514, 897426084, 898965102, 900492561,
  902008456, 903512781, 905005529, 906486696, 907956276, 909414263, 910860653, 912295439, 913718618, 915130185,
  916530134, 917918461, 919295161, 920660232, 922013667, 923355464, 924685618, 926004126, 927310984, 928606189,
  929889736, 931161624, 932421848, 933670407, 934907296, 936132514, 937346058, 938547926, 939738114, 940916622,
  942083446, 943238586, 944382039, 945513804, 946633879, 947742263, 948838955, 949923953, 950997257, 952058866,
  953108779, 954146996, 955173515, 956188338, 957191463, 958182891, 959162621, 960130655, 961086992, 962031633,
  962964578, 963885829, 964795386, 965693250, 966579422, 967453904, 968316697, 969167802, 970007222, 970834958,
  971651012, 972455386, 973248082, 974029103, 974798451, 975556129, 976302139, 977036484, 977759168, 978470193,
  979169562, 979857280, 980533349, 981197773, 981850556, 982491701, 983121214, 983739097, 984345355, 984939993,
  985523015, 986094426, 986654230, 987202432, 987739038, 988264053, 988777481, 989279328, 989769601, 990248303,
  990715442, 991171023, 991615052, 992047536, 992468479, 992877890, 993275775, 993662139, 994036990, 994400335,
  994752181, 995092534, 995421403, 995738794, 996044715, 996339173, 996622177, 996893734, 997153853, 997402540,
  997639805, 997865655, 998080099, 998283147, 998474805, 998655084, 998823992, 998981537, 999127730, 999262579,
  999386095, 999498285, 999599160, 999688729, 999767003, 999833991, 999889704, 999934150, 999967342, 999989288,
  1000000000, 999999488, 999987762, 999964834, 999930715, 999885415, 999828945, 999761318, 999682543, 999592633,
  999491600, 999379454, 999256208, 999121874, 998976463, 998819989, 998652462, 998473896, 998284303, 998083696,
  997872087, 997649489, 997415916, 997171380, 996915894, 996649472, 996372128, 996083875, 995784726, 995474695,
  995153797, 994822045, 994479453, 994126036, 993761808, 993386784, 993000977, 992604404, 992197078, 991779015,
  991350229, 990910737, 990460552, 989999691, 989528169, 989046002, 988553205, 988049795, 987535786, 987011196,
  986476040, 985930335, 985374097, 984807342, 984230088, 983642351, 983044147, 982435494, 981816408, 981186908,
  980547009, 979896729, 979236087, 978565098, 977883782, 977192155, 976490236, 975778042, 975055591, 974322902,
  973579993, 972826882, 972063588, 971290128, 970506522, 969712789, 968908946, 968095014, 967271010, 966436954,
  965592865, 964738763, 963874666, 963000595, 962116567, 961222604, 960318725, 959404949, 958481296, 957547786,
  956604440, 955651276, 954688316, 953715580, 952733087, 951740858, 950738914, 949727274, 948705961, 947674993,
  946634393, 945584180, 944524376, 943455002, 942376078, 941287625, 940189665, 939082219, 937965309, 936838954,
  935703178, 934558001, 933403444, 932239530, 931066279, 929883715, 928691857, 927490729, 926280351, 925060746,
  923831936, 922593943, 921346789, 920090495, 918825084, 917550579, 916267001, 914974373, 913672717, 912362055,
  911042410, 909713804, 908376261, 907029803, 905674453, 904310235, 902937172, 901555288, 900164607, 898765152,
  897356948, 895940018, 894514388, 893080082, 891637125, 890185541, 888725355, 887256593, 885779280, 884293440,
  882799100, 881296285, 879785020, 878265332, 876737246, 875200788, 873655984, 872102861, 870541445, 868971761,
  867393837, 865807699, 864213374, 862610888, 861000267, 859381540, 857754732, 856119871, 854476983, 852826096,
  851167237, 849500433, 847825711, 846143098, 844452622, 842754311, 841048191, 839334291, 837612637, 835883257,
  834146179, 832401430, 830649039, 828889032, 827121438, 825346283, 823563597, 821773406, 819975739, 818170623,
  816358086, 814538156, 812710860, 810876227, 809034285, 807185061, 805328583, 803464879, 801593977, 799715905,
  797830690, 795938361, 794038946, 792132471, 790218966, 788298457, 786370974, 784436542, 782495191, 780546948,
  778591841, 776629897, 774661145, 772685611, 770703324, 768714312, 766718601, 764716220, 762707196, 760691556,
  758669328, 756640540, 754605219, 752563393, 750515088, 748460332, 746399152, 744331577, 742257632, 740177345,
  738090743, 735997854, 733898703, 731793320, 729681729, 727563959, 725440036, 723309986, 721173838, 719031617,
  716883349, 714729063, 712568784, 710402539, 708230354, 706052255, 703868270, 701678424, 699482743, 697281255,
  695073984, 692860957, 690642200, 688417739, 686187600, 683951809, 681710391, 679463372, 677210777, 674952634,
  672688983, 670419868, 668145330, 665865411, 663580153, 661289596, 658993782, 656692751, 654386543, 652075197,
  649758754, 647437252, 645110730, 642779228, 640442783, 638101434, 635755217, 633404171, 631048333, 628687739,
  626322426, 623952431, 621577789, 619198537, 616814709, 614426341, 612033467, 609636124, 607234344, 604828161,
  602417611, 600002726, 597583540, 595160086, 592732396, 590300504, 587864441, 585424240, 582979932, 580531550,
  578079124, 575622685, 573162265, 570697894, 568229602, 565757420, 563281377, 560801503, 558317829, 555830382,
  553339192, 550844287, 548345697, 545843450, 543337573, 540828096, 538315044, 535798446, 533278330, 530754722,
  528227648, 525697137, 523163214, 520625905, 518085237, 515541235, 512993924, 510443332, 507889482, 505332399,
  502772110, 500208637, 497642007, 495072242, 492499367, 489923407, 487344384, 484762323, 482177246, 479589177,
  476998140, 474404156, 471807248, 469207439, 466604752, 463999208, 461390829, 458779638, 456165655, 453548903,
  450929402, 448307174, 445682239, 443054619, 440424335, 437791406, 435155852, 432517696, 429876955, 427233651,
  424587802, 421939429, 419288550, 416635186, 413979354, 411321076, 408660368, 405997249, 403331739, 400663856,
  397993617, 395321042, 392646147, 389968952, 387289472, 384607727, 381923734, 379237509, 376549070, 373858435,
  371165619, 368470640, 365773514, 363074258, 360372888, 357669421, 354963872, 352256258, 349546595, 346836932,
  344127269, 341417606, 338707943, 335998280, 333288617, 330578954, 327869291, 325159628, 322449965, 319740302,
  317030639, 314320976, 311611313, 308901650, 306191987, 303482324, 300772661, 298062998, 295353335, 292643672,
  289934009, 287224346, 284514683, 281805020, 279095357, 276385694, 273676031, 270966368, 268256705, 265547042,
  262837379, 260127716, 257418053, 254708390, 251998727, 249289064, 246579401, 243869738, 241160075, 238450412,
  235740749, 233031086, 230321423, 227611760, 224902097, 222192434, 219482771, 216773108, 214063445, 211353782,
  208644119, 205934456, 203224793, 200515130, 197805467, 195095804, 192386141, 189676478, 186966815, 184257152,
  181547488, 178837824, 176128160, 173418496, 170708832, 167999168, 165289504, 162579840, 159870176, 157160512,
  154450848, 151741184, 149031520, 146321856, 143612192, 140902528, 138192864, 135483200, 132773536, 130063872,
  127354208, 124644544, 121934880, 119225216, 116515552, 113805888, 111096224, 108386560, 105676896, 102967232,
  100257568, 97547904, 94838240, 92128576, 89418912, 86709248, 83999584, 81289920, 78580256, 75870592,
  73160928, 70451264, 67741600, 65031936, 62322272, 59612608, 56902944, 54193280, 51483616, 48773952,
  46064288, 43354624, 40644960, 37935296, 35225632, 32515968, 29806304, 27096640, 24386976, 21677312,
  18967648, 16257984, 13548320, 10838656, 8128992, 5419328, 2709664, 0]

private def u130 : List Nat :=
[0, 340928399, 681137292, 1020626680, 1359396563, 1697446941, 2034777814, 2371389182, 2707281045, 3042453403,
  3376906255, 3710639602, 4043653444, 4375947781, 4707522613, 5038377939, 5368513760, 5697930076, 6026626886, 6354604191,
  6681861991, 7008400285, 7334219074, 7659318358, 7983698136, 8307358409, 8630299176, 8952520438, 9274022195, 9594804446,
  9914867192, 10234210432, 10552834167, 10870738396, 11187923120, 11504388338, 11820134051, 12135160258, 12449466960, 12763054156,
  13075921847, 13388070032, 13699498712, 14010207886, 14320197555, 14629467718, 14938018376, 15245849528, 15552961175, 15859353317,
  16165025953, 16469979084, 16774212710, 17077726830, 17380521445, 17682596555, 17983952160, 18284588260, 18584504854, 18883701943,
  19182179527, 19479937606, 19776976180, 20073295249, 20368894814, 20663774874, 20957935429, 21251376479, 21544098025, 21836100066,
  22127382602, 22417945634, 22707789161, 22996913184, 23285317702, 23573002716, 23859968225, 24146214230, 24431740731, 24716547727,
  25000635219, 25284003207, 25566651691, 25848580671, 26129790147, 26410280118, 26690050585, 26969101548, 27247433007, 27525044962,
  27801937413, 28078110360, 28353563803, 28628297742, 28902312177, 29175607108, 29448182534, 29720038456, 29991174874, 30261591788,
  30531289198, 30800267103, 31068525504, 31336064401, 31602883793, 31868983681, 32134364064, 32399024943, 32662966317, 32926188186,
  33188690551, 33450473411, 33711536766, 33971880616, 34231504961, 34490409800, 34748595134, 35006060963, 35262807286, 35518834104,
  35774141416, 36028729222, 36282597522, 36535746316, 36788175604, 37039885386, 37290875662, 37541146432, 37790697695, 38039529452,
  38287641702, 38535034445, 38781707681, 39027661411, 39272895634, 39517410349, 39761205557, 40004281258, 40246637452, 40488274139,
  40729191318, 40969388990, 41208867154, 41447625811, 41685664960, 41922984602, 42159584736, 42395465363, 42630626482, 42865068094,
  43098790198, 43331792795, 43564075885, 43795639467, 44026483542, 44256608110, 44486013171, 44714698725, 44942664772, 45169911312,
  45396438345, 45622245872, 45847333893, 46071702407, 46295351415, 46518280918, 46740490915, 46961981406, 47182752392, 47402803873,
  47622135850, 47840748322, 48058641290, 48275814754, 48492268714, 48708003170, 48923018123, 49137313573, 49350889520, 49563745965,
  49775882908, 49987300349, 50197998288, 50407976726, 50617235663, 50825775099, 51033595034, 51240695469, 51447076403, 51652737837,
  51857679771, 52061902206, 52265405141, 52468188576, 52670252512, 52871596949, 53072221887, 53272127326, 53471313265, 53669779705,
  53867526646, 54064554088, 54260862031, 54456450475, 54651319419, 54845468864, 55038898809, 55231609255, 55423600201, 55614871646,
  55805423591, 55995256035, 56184368978, 56372762420, 56560436360, 56747390798, 56933625734, 57119141167, 57303937097, 57488013523,
  57671370445, 57854007863, 58035925776, 58217124183, 58397603084, 58577362478, 58756402365, 58934722745, 59112323617, 59289204980,
  59465366834, 59640809178, 59815532011, 59989535333, 60162819144, 60335383443, 60507228229, 60678353502, 60848759262, 61018445507,
  61187412238, 61355659454, 61523187154, 61689995338, 61856084006, 62021453157, 62186102791, 62350032907, 62513243506, 62675734587,
  62837506149, 62998558193, 63158890718, 63318503725, 63477397213, 63635571182, 63793025632, 63949760564, 64105775977, 64261071871,
  64415648247, 64569505105, 64722642445, 64875060268, 65026758574, 65177737364, 65327996638, 65477536396, 65626356640, 65774457370,
  65921838586, 66068500290, 66214442482, 66359665164, 66504168336, 66647952000, 66791016156, 66933360806, 67074985950, 67215891590,
  67356077728, 67495544364, 67634291500, 67772319138, 67909627278, 68046215923, 68182085073, 68317234731, 68451664897, 68585375574,
  68718366763, 68850638465, 68982190682, 69113023416, 69243136668, 69372530439, 69501204731, 69629159545, 69756394883, 69882910746,
  70008707135, 70133784052, 70258141497, 70381779471, 70504697975, 70626897010, 70748376576, 70869136674, 70989177303, 71108498464,
  71227100157, 71344982381, 71462145136, 71578588422, 71694312237, 71809316581, 71923601452, 72037166850, 72150012773, 72262139219,
  72373546186, 72484233673, 72594201678, 72703450198, 72811979231, 72919788775, 73026878827, 73133249384, 73238900444, 73343832004,
  73448044061, 73551536612, 73654309654, 73756363183, 73857697197, 73958311692, 74058206665, 74157382113, 74255838032, 74353574419,
  74450591271, 74546888584, 74642466356, 74737324583, 74831463262, 74924882390, 75017581964, 75109561981, 75200822439, 75291363334,
  75381184664, 75470286427, 75558668620, 75646331242, 75733274290, 75819497763, 75905001659, 75989785976, 76073850713, 76157195870,
  76239821445, 76321727438, 76402913849, 76483380677, 76563127923, 76642155587, 76720463670, 76798052172, 76874921095, 76951070440,
  77026500209, 77101210404, 77175201028, 77248472082, 77321023570, 77392855495, 77463967860, 77534360668, 77604033924, 77672987632,
  77741221797, 77808736423, 77875531515, 77941607079, 78006963120, 78071599644, 78135516656, 78198714164, 78261192173, 78322950691,
  78383989724, 78444309279, 78503909364, 78562789986, 78620951153, 78678392872, 78735115152, 78791118000, 78846401424, 78900965432,
  78954810033, 79007935234, 79060341043, 79112027469, 79162994519, 79213242202, 79262770525, 79311579495, 79359669120, 79407039408,
  79453690365, 79499621997, 79544834311, 79589327313, 79633101008, 79676155401, 79718490496, 79760106297, 79801002807, 79841180029,
  79880637964, 79919376614, 79957395978, 79994696055, 80031276843, 80067138339, 80102280538, 80136703435, 80170407022, 80203391291,
  80235656232, 80267201832, 80298028078, 80328134955, 80357522446, 80386190534, 80414139200, 80441368425, 80467878189, 80493668470,
  80518739247, 80543090499, 80566722203, 80589634336, 80611826877, 80633299802, 80654053090, 80674086718, 80693400664, 80711994907,
  80729869426, 80747024200, 80763459209, 80779174434, 80794169856, 80808445457, 80822001220, 80834837130, 80846953171, 80858349329,
  80869025592, 80878981947, 80888218384, 80896734893, 80904531466, 80911608096, 80917964777, 80923601505, 80928518277, 80932715091,
  80936191947, 80938948846, 80940985790, 80942302783, 80942899832, 80942776943, 80941934125, 80940371388, 80938088743, 80935086204,
  80931363786, 80926921504, 80921759377, 80915877423, 80909275663, 80901954119, 80893912814, 80885151773, 80875671021, 80865470586,
  80854550495, 80842910779, 80830551467, 80817472592, 80803674186, 80789156282, 80773918915, 80757962121, 80741285935, 80723890394,
  80705775536, 80686941399, 80667388021, 80647115442, 80626123701, 80604412837, 80581982890, 80558833901, 80534965909, 80510378954,
  80485073075, 80459048312, 80432304704, 80404842289, 80376661105, 80347761189, 80318142578, 80287805306, 80256749408, 80224974917,
  80192481864, 80159270279, 80125340190, 80090691624, 80055324606, 80019239158, 79982435300, 79944913050, 79906672422, 79867713429,
  79828036081, 79787640383, 79746526338, 79704693944, 79662143197, 79618874088, 79574886604, 79530180726, 79484756433, 79438613696,
  79391752482, 79344172753, 79295874463, 79246857562, 79197121992, 79146667688, 79095494578, 79043602581, 78990991610, 78937661568,
  78883612348, 78828843834, 78773355900, 78717148409, 78660221212, 78602574147, 78544207040, 78485119703, 78425311931, 78364783504,
  78303534183, 78241563748, 78178871998, 78115458748, 78051323829, 77986467089, 77920888391, 77854587619, 77787564668, 77719819447,
  77651351880, 77582161905, 77512249473, 77441614549, 77370257111, 77298177149, 77225374665, 77151849672, 77077602196, 77002632272,
  76926939948, 76850525280, 76773388334, 76695529186, 76616947922, 76537644635, 76457619427, 76376872408, 76295403695, 76213213413,
  76130301694, 76046668677, 75962314505, 75877239330, 75791443307, 75704926597, 75617689366, 75529731784, 75441054026, 75351656269,
  75261538695, 75170701493, 75079144866, 74986869016, 74893874149, 74800160470, 74705728185, 74610577500, 74514708622, 74418121755,
  74320817109, 74222794892, 74124055310, 74024598566, 73924424861, 73823534393, 73721927357, 73619603944, 73516564341, 73412808731,
  73308337292, 73203150198, 73097247617, 72990629711, 72883296636, 72775248542, 72666485575, 72557007875, 72446815572, 72335908789,
  72224287639, 72111952226, 71998902646, 71885138983, 71770661312, 71655469696, 71539564186, 71422944822, 71305611632, 71187564631,
  71068803818, 70949329182, 70829140698, 70708238322, 70586621997, 70464291649, 70341247185, 70217488498, 70093015459, 69967827924,
  69841925726, 69715308679, 69587976576, 69459929188, 69331166264, 69201687528, 69071492680, 68940581394, 68808953318, 68676608073,
  68543545250, 68409764411, 68275265089, 68140046783, 68004108960, 67867451050, 67730072446, 67591972505, 67453150541, 67313605828,
  67173337595, 67032345024, 66890627250, 66748183356, 66605012371, 66461113267, 66316484955, 66171126280, 66025036021, 65878212881,
  65730655486, 65582362377, 65433332002, 65283562710, 65133052741, 64981800212, 64829803107, 64677059256, 64523566315, 64369321730,
  64214327623, 64058586162, 63902099395, 63744869209, 63586897536, 63428186272, 63268737996, 63108553926, 62947635889, 62785985674,
  62623605033, 62460495681, 62296659296, 62132097517, 61966811947, 61800804106, 61634075521, 61466627683, 61298462045, 61129580021,
  60959982987, 60789672235, 60618649066, 60446914742, 60274470488, 60101317489, 59927456841, 59752889654, 59577616996, 59401639897,
  59224959347, 59047576297, 58869491657, 58690706298, 58511220996, 58331036541, 58150153682, 57968573126, 57786295539, 57603321545,
  57419652401, 57235289880, 57050234346, 56864486235, 56678045824, 56490913344, 56303089101, 56114573236, 55925365845, 55735467707,
  55544878818, 55353599126, 55161628531, 54968966885, 54775613990, 54581569598, 54386833543, 54191405474, 53995284987, 53798471626,
  53600965020, 53402764602, 53203869750, 53004279930, 52803994404, 52603012818, 52401334460, 52198958407, 51995883673, 51792109210,
  51587633902, 51382456730, 51176576443, 50969991722, 50762701176, 50554703342, 50345996854, 50136580095, 49926451371, 49715608905,
  49504051103, 49291776157, 49078781771, 48865065979, 48650626626, 48435461288, 48219567758, 48002943385, 47785585809, 47567492116,
  47348659579, 47129085270, 46908766122, 46687698971, 46465880489, 46243307179, 46019975425, 45795881456, 45571021343, 45345391005,
  45118986142, 44891802458, 44663835263, 44435079659, 44205530528, 43975182515, 43744030013, 43512067152, 43279287774, 43045685416,
  42811253287, 42575984329, 42339870985, 42102905282, 41865078792, 41626382586, 41386807183, 41146342495, 40904977754, 40662701461,
  40419501200, 40175363563, 39930274000, 39684216615, 39437173921, 39189126477, 38940052438, 38689926895, 38438720150, 38187037757,
  37934887638, 37682256414, 37429125100, 37175501639, 36921383149, 36666860326, 36411758869, 36156159064, 35900057900, 35643452324,
  35386339240, 35128715511, 34870577954, 34611923344, 34352742505, 34093038025, 33832806535, 33572044619, 33310748809, 33048915585,
  32786535186, 32523610184, 32260136897, 31996111600, 31731530485, 31466383230, 31200672394, 30934394013, 30667544031, 30400118340,
  30132112765, 29863523063, 29594344917, 29324567013, 29054191825, 28783214814, 28511631361, 28239436766, 27966626248, 27693282713,
  27419474539, 27145020387, 26869929871, 26594182710, 26317773405, 26040711743, 25762976636, 25484562291, 25205557824, 24925862043,
  24645468767, 24364371720, 24082564464, 23800040444, 23516792982, 23232832376, 22948134464, 22662692124, 22376498040, 22089562766,
  21801860623, 21513383821, 21224143068, 20934111426, 20643338087, 20351776193, 20059397489, 19766192969, 19472153355, 19177269151,
  18881551467, 18584969392, 18287512644, 17989170683, 17689932628, 17389809791, 17088768157, 16786795871, 16483880744, 16180044518,
  15875258043, 15569455936, 15262678745, 14954899998, 14646082580, 14336252350, 14025349148, 13713408398, 13400355705, 13086212269,
  12770949299, 12454545973, 12136986380, 11818246247, 11498300097, 11177129032, 10854709418, 10531016756, 10206027321, 9879708802,
  9552057163, 9223017073, 8892556703, 8560642494, 8227238713, 7892307165, 7555808071, 7217697875, 6877931152, 6536458563,
  6193238662, 5848199585, 5501279533, 5152411479, 4801521900, 4448530107, 4093347674, 3735876041, 3376009646, 3013617396,
  2648558325, 2280670330, 1909763827, 1535616294, 1157956071, 776451379, 390681753, 0]

private def c169_out : List Nat :=
[0, 330816552, 660973432, 990470286, 1319306762, 1647482510, 1974997183, 2301850434, 2628041920, 2953571299,
  3278438232, 3602642381, 3926183410, 4249060986, 4571274777, 4892824454, 5213709689, 5533930156, 5853485531, 6172375492,
  6490599719, 6808157894, 7125049701, 7441274825, 7756832954, 8071723777, 8385946985, 8699502272, 9012389332, 9324607861,
  9636157558, 9947038124, 10257249260, 10566790670, 10875662059, 11183863135, 11491393607, 11798253185, 12104441582, 12409958512,
  12714803690, 13018976834, 13322477664, 13625305900, 13927461264, 14228943481, 14529752276, 14829887376, 15129348511, 15428135411,
  15726247808, 16023685436, 16320448030, 16616535328, 16911947067, 17206682988, 17500742832, 17794126341, 18086833261, 18378863338,
  18670216319, 18960891953, 19250889990, 19540210183, 19828852285, 20116816051, 20404101238, 20690707603, 20976634905, 21261882905,
  21546451365, 21830340049, 22113548721, 22396077148, 22677925097, 22959092338, 23239578641, 23519383777, 23798507519, 24076949642,
  24354709922, 24631788136, 24908184062, 25183897480, 25458928170, 25733275916, 26006940500, 26279921708, 26552219326, 26823833141,
  27094762942, 27365008518, 27634569661, 27903446163, 28171637818, 28439144421, 28705965768, 28972101656, 29237551883, 29502316250,
  29766394557, 30029786606, 30292492200, 30554511144, 30815843243, 31076488304, 31336446135, 31595716545, 31854299344, 32112194344,
  32369401356, 32625920194, 32881750673, 33136892609, 33391345818, 33645110118, 33898185329, 34150571270, 34402267763, 34653274629,
  34903591692, 35153218777, 35402155709, 35650402314, 35897958419, 36144823854, 36390998447, 36636482030, 36881274433, 37125375490,
  37368785033, 37611502898, 37853528920, 38094862935, 38335504781, 38575454297, 38814711321, 39053275695, 39291147259, 39528325856,
  39764811329, 40000603522, 40235702280, 40470107449, 40703818876, 40936836409, 41169159896, 41400789187, 41631724132, 41861964583,
  42091510392, 42320361411, 42548517495, 42775978499, 43002744278, 43228814689, 43454189588, 43678868834, 43902852286, 44126139804,
  44348731248, 44570626480, 44791825362, 45012327757, 45232133528, 45451242540, 45669654659, 45887369751, 46104387682, 46320708320,
  46536331534, 46751257193, 46965485167, 47179015326, 47391847542, 47603981687, 47815417634, 48026155257, 48236194430, 48445535028,
  48654176927, 48862120003, 49069364134, 49275909198, 49481755073, 49686901639, 49891348776, 50095096364, 50298144286, 50500492423,
  50702140658, 50903088875, 51103336958, 51302884792, 51501732262, 51699879255, 51897325658, 52094071359, 52290116245, 52485460206,
  52680103131, 52874044911, 53067285436, 53259824598, 53451662290, 53642798404, 53833232834, 54022965474, 54211996219, 54400324964,
  54587951606, 54774876041, 54961098167, 55146617881, 55331435083, 55515549671, 55698961546, 55881670608, 56063676759, 56244979900,
  56425579934, 56605476764, 56784670293, 56963160426, 57140947067, 57318030122, 57494409498, 57670085101, 57845056838, 58019324617,
  58192888346, 58365747935, 58537903293, 58709354331, 58880100959, 59050143089, 59219480633, 59388113503, 59556041612, 59723264874,
  59889783204, 60055596516, 60220704725, 60385107747, 60548805499, 60711797897, 60874084859, 61035666303, 61196542147, 61356712310,
  61516176712, 61674935273, 61832987913, 61990334553, 62146975114, 62302909519, 62458137689, 62612659548, 62766475018, 62919584023,
  63071986487, 63223682335, 63374671491, 63524953880, 63674529428, 63823398061, 63971559705, 64119014287, 64265761733, 64411801971,
  64557134928, 64701760532, 64845678711, 64988889393, 65131392507, 65273187982, 65414275747, 65554655732, 65694327867, 65833292082,
  65971548307, 66109096473, 66245936511, 66382068352, 66517491928, 66652207170, 66786214011, 66919512383, 67052102219, 67183983452,
  67315156015, 67445619842, 67575374867, 67704421024, 67832758248, 67960386473, 68087305635, 68213515670, 68339016514, 68463808102,
  68587890372, 68711263261, 68833926706, 68955880644, 69077125014, 69197659755, 69317484805, 69436600104, 69555005592, 69672701209,
  69789686895, 69905962592, 70021528241, 70136383784, 70250529163, 70363964321, 70476689201, 70588703748, 70700007905, 70810601617,
  70920484829, 71029657487, 71138119537, 71245870926, 71352911601, 71459241509, 71564860599, 71669768819, 71773966118, 71877452446,
  71980227753, 72082291990, 72183645108, 72284287059, 72384217795, 72483437269, 72581945434, 72679742244, 72776827653, 72873201616,
  72968864088, 73063815025, 73158054383, 73251582119, 73344398190, 73436502554, 73527895169, 73618575994, 73708544988, 73797802111,
  73886347323, 73974180584, 74061301855, 74147711097, 74233408272, 74318393342, 74402666269, 74486227017, 74569075548, 74651211826,
  74732635814, 74813347477, 74893346779, 74972633685, 75051208159, 75129070166, 75206219672, 75282656642, 75358381041, 75433392835,
  75507691989, 75581278469, 75654152241, 75726313270, 75797761522, 75868496963, 75938519558, 76007829272, 76076426069, 76144309915,
  76211480774, 76277938610, 76343683386, 76408715066, 76473033612, 76536638986, 76599531150, 76661710064, 76723175688, 76783927981,
  76843966901, 76903292404, 76961904447, 77019802984, 77076987969, 77133459355, 77189217094, 77244261138, 77298591438, 77352207945,
  77405110609, 77457299380, 77508774208, 77559535043, 77609581835, 77658914534, 77707533090, 77755437454, 77802627576, 77849103408,
  77894864901, 77939912006, 77984244677, 78027862867, 78070766529, 78112955618, 78154430090, 78195189901, 78235235007, 78274565367,
  78313180940, 78351081685, 78388267563, 78424738537, 78460494569, 78495535624, 78529861666, 78563472662, 78596368580, 78628549389,
  78660015058, 78690765559, 78720800864, 78750120947, 78778725784, 78806615350, 78833789624, 78860248584, 78885992212, 78911020489,
  78935333398, 78958930924, 78981813052, 79003979770, 79025431066, 79046166930, 79066187352, 79085492325, 79104081843, 79121955900,
  79139114491, 79155557613, 79171285265, 79186297445, 79200594153, 79214175390, 79227041157, 79239191458, 79250626296, 79261345675,
  79271349600, 79280638077, 79289211113, 79297068714, 79304210888, 79310637643, 79316348987, 79321344929, 79325625478, 79329190642,
  79332040432, 79334174856, 79335593924, 79336297644, 79336286026, 79335559078, 79334116808, 79331959224, 79329086333, 79325498141,
  79321194654, 79316175877, 79310441814, 79303992467, 79296827837, 79288947925, 79280352729, 79271042245, 79261016469, 79250275394,
  79238819012, 79226647311, 79213760278, 79200157897, 79185840149, 79170807013, 79155058465, 79138594477, 79121415018, 79103520053,
  79084909544, 79065583448, 79045541718, 79024784302, 79003311145, 78981122184, 78958217353, 78934596580, 78910259786, 78885206886,
  78859437789, 78832952396, 78805750600, 78777832288, 78749197336, 78719845613, 78689776977, 78658991277, 78627488350, 78595268021,
  78562330102, 78528674392, 78494300704, 78459208863, 78423398709, 78386870093, 78349622879, 78311656943, 78272972177, 78233568480,
  78193445763, 78152603949, 78111042970, 78068762770, 78025763302, 77982044531, 77937606430, 77892448981, 77846572176, 77799976016,
  77752660510, 77704625675, 77655871538, 77606398131, 77556205494, 77505293676, 77453662731, 77401312720, 77348243712, 77294455779,
  77239949002, 77184723466, 77128779261, 77072116483, 77014735232, 76956635614, 76897817737, 76838281715, 76778027664, 76717055705,
  76655365961, 76592958559, 76529833632, 76465991323, 76401431776, 76336155136, 76270161551, 76203451168, 76136024135, 76067880600,
  75999020711, 75929444619, 75859152475, 75788144428, 75716420627, 75643981217, 75570826343, 75496956146, 75422370766, 75347070341,
  75271055004, 75194324886, 75116880114, 75038720812, 74959847098, 74880259088, 74799956891, 74718940615, 74637210362, 74554766229,
  74471608305, 74387736674, 74303151412, 74217852588, 74131840264, 74045114494, 73957675323, 73869522787, 73780656914, 73691077723,
  73600785221, 73509779405, 73418060264, 73325627775, 73232481902, 73138622597, 73044049801, 72948763440, 72852763427, 72756049660,
  72658622025, 72560480389, 72461624606, 72362054512, 72261769927, 72160770652, 72059056470, 71956627146, 71853482423, 71749622024,
  71645045650, 71539752980, 71433743670, 71327017352, 71219573632, 71111412090, 71002532279, 70892933721, 70782615909, 70671578304,
  70559820333, 70447341389, 70334140829, 70220217971, 70105572092, 69990202427, 69874108166, 69757288449, 69639742367, 69521468956,
  69402467194, 69282735997, 69162274214, 69041080621, 68919153916, 68796492710, 68673095519, 68548960752, 68424086700, 68298471515,
  68172113184, 68045013291, 67917173456, 67788595210, 67659279964, 67529229166, 67398444240, 67266927137, 67134678765, 67001700503,
  66867993703, 66733559692, 66598399769, 66462515208, 66325907257, 66188577136, 66050526005, 65911755031, 65772265356, 65632058094,
  65491134332, 65349495129, 65207141481, 65064074393, 64920294842, 64775803778, 64630602122, 64484690729, 64338070463, 64190742161,
  64042706630, 63893964649, 63744516966, 63594364301, 63443507343, 63291946711, 63139683034, 62986716911, 62833048910, 62678679569,
  62523609392, 62367839373, 62211370903, 62054204293, 61896339909, 61737777993, 61578518756, 61418562463, 61257909254, 61096559233,
  60934513032, 60771770680, 60608332168, 60444197452, 60279366449, 60113839037, 59947615057, 59780694411, 59613076858, 59444762117,
  59275749865, 59106039843, 58935631643, 58764524812, 58592718964, 58420213555, 58247008336, 58073102782, 57898496203, 57723187861,
  57547176967, 57370462681, 57193044233, 57014920675, 56836091003, 56656554158, 56476309021, 56295354549, 56113689502, 55931312578,
  55748222410, 55564417768, 55379897258, 55194659105, 55008701786, 54822023630, 54634622757, 54446497450, 54257645646, 54068065505,
  53877754757, 53686711272, 53494932760, 53302416823, 53109160983, 52915162632, 52720419028, 52524927332, 52328684584, 52131687694,
  51933933452, 51735418475, 51536139375, 51336092459, 51135273866, 50933679559, 50731305314, 50528146706, 50324199101, 50119457635,
  49913917203, 49707572439, 49500417763, 49292447203, 49083654456, 48874032861, 48663575361, 48452274463, 48240122195, 48027110049,
  47813228943, 47598469073, 47382819858, 47166269822, 46948806434, 46730415921, 46511082984, 46290790451, 46069518763, 45847244649,
  45624580994, 45401587637, 45178291824, 44954599133, 44730507762, 44506011622, 44281113139, 44055810453, 43830101683, 43603984930,
  43377453885, 43150511000, 42923154315, 42695381847, 42467191595, 42238577014, 42009531473, 41780062016, 41550175769, 41319852120,
  41089084211, 40857888590, 40626258365, 40394196074, 40161723408, 39928804591, 39695432479, 39461609564, 39227343273, 38992621401,
  38757441518, 38521801156, 38285697837, 38049129041, 37812097322, 37574600132, 37336629717, 37098183421, 36859263832, 36619868261,
  36380004629, 36139659553, 35898814047, 35657476049, 35415642676, 35173404620, 34930587578, 34687271834, 34443454372, 34199132136,
  33954302029, 33708960909, 33463105591, 33216732846, 32969833495, 32722410122, 32474459356, 32225977777, 31976961913, 31727408241,
  31477306996, 31226660746, 30975465806, 30723718447, 30471414857, 30218544709, 29965110559, 29711108439, 29456534288, 29201383994,
  28945653377, 28689338190, 28432434112, 28174929823, 27916827793, 27658123477, 27398812253, 27138889415, 26878350176, 26617277437,
  26355739571, 26093555233, 25830734031, 25567255679, 25303114671, 25038320788, 24772852936, 24506705315, 24239967035, 23972536897,
  23704408713, 23435576200, 23166032913, 22895772289, 22624787642, 22353089263, 22080652980, 21807471664, 21533537990, 21258862504,
  20983419517, 20707201229, 20430218338, 20152443897, 19873927089, 19594621043, 19314497494, 19033547424, 18751761544, 18469130346,
  18185664927, 17901334362, 17616128357, 17330036358, 17043047469, 16755172987, 16466378882, 16176653282, 15885983982, 15594392706,
  15301850285, 15008291318, 14713756333, 14418218837, 14121641693, 13824050738, 13525385787, 13225682240, 12924865675, 12622957266,
  12319928193, 12015757601, 11710429549, 11403919729, 11096202628, 10787259310, 10477066100, 10165598455, 9852832605, 9538736189,
  9223305118, 8906484004, 8588240957, 8268542353, 7947352386, 7624632784, 7300343682, 6974441432, 6646880506, 6317611452,
  5986592698, 5653752241, 5319028123, 4982353138, 4643653558, 4302848459, 3959849139, 3614556711, 3266865224, 2916643107,
  2563748797, 2208019424, 1849264380, 1487259711, 1121731609, 752344713, 378671395, 0]

private def c170_m0 : List Nat :=
[0, 289015278, 577426384, 865233260, 1152435848, 1439034091, 1725027932, 2010417313, 2295202177, 2579382467,
  2862958127, 3145929100, 3428295330, 3710056761, 3991213336, 4271765000, 4551711697, 4831053371, 5109789967, 5387921430,
  5665447705, 5942368737, 6218684471, 6494394853, 6769499828, 7043999343, 7317893343, 7591181774, 7863864583, 8135941717,
  8407413122, 8678278745, 8948538533, 9218192434, 9487240395, 9755682364, 10023518288, 10290748116, 10557371796, 10823389276,
  11088800505, 11353605432, 11617804006, 11881396176, 12144381891, 12406761102, 12668533758, 12929699809, 13190259205, 13450211897,
  13709557835, 13968296970, 14226429253, 14483954636, 14740873069, 14997184505, 15252888895, 15507986192, 15762476348, 16016359315,
  16269635046, 16522303494, 16774364612, 17025818353, 17276664671, 17526903519, 17776534852, 18025558624, 18273974789, 18521783301,
  18768984116, 19015577188, 19261562473, 19506939926, 19751709502, 19995871158, 20239424849, 20482370532, 20724708163, 20966437699,
  21207559096, 21448072312, 21687977304, 21927274029, 22165962445, 22404042510, 22641514182, 22878377419, 23114632179, 23350278421,
  23585316104, 23819745187, 24053565629, 24286777389, 24519380426, 24751374701, 24982760173, 25213536802, 25443704548, 25673263371,
  25902213232, 26130554091, 26358285910, 26585408649, 26811922268, 27037826730, 27263121995, 27487808025, 27711884781, 27935352224,
  28158210317, 28380459021, 28602098298, 28823128111, 29043548421, 29263359191, 29482560383, 29701151960, 29919133884, 30136506118,
  30353268624, 30569421366, 30784964307, 30999897410, 31214220638, 31427933954, 31641037322, 31853530706, 32065414069, 32276687376,
  32487350590, 32697403676, 32906846597, 33115679319, 33323901805, 33531514021, 33738515931, 33944907500, 34150688694, 34355859478,
  34560419817, 34764369677, 34967709023, 35170437822, 35372556040, 35574063643, 35774960597, 35975246869, 36174922427, 36373987237,
  36572441266, 36770284482, 36967516853, 37164138346, 37360148930, 37555548573, 37750337243, 37944514909, 38138081541, 38331037107,
  38523381577, 38715114921, 38906237109, 39096748111, 39286647897, 39475936438, 39664613705, 39852679670, 40040134304, 40226977578,
  40413209465, 40598829938, 40783838969, 40968236531, 41152022597, 41335197140, 41517760135, 41699711556, 41881051377, 42061779573,
  42241896119, 42421400990, 42600294162, 42778575612, 42956245315, 43133303248, 43309749388, 43485583713, 43660806200, 43835416827,
  44009415572, 44182802414, 44355577333, 44527740307, 44699291316, 44870230340, 45040557359, 45210272354, 45379375307, 45547866198,
  45715745009, 45883011723, 46049666321, 46215708787, 46381139103, 46545957253, 46710163221, 46873756990, 47036738545, 47199107871,
  47360864953, 47522009777, 47682542328, 47842462592, 48001770555, 48160466205, 48318549528, 48476020511, 48632879142, 48789125409,
  48944759300, 49099780804, 49254189909, 49407986605, 49561170880, 49713742724, 49865702127, 50017049079, 50167783571, 50317905593,
  50467415135, 50616312189, 50764596746, 50912268797, 51059328333, 51205775347, 51351609830, 51496831774, 51641441172, 51785438015,
  51928822296, 52071594008, 52213753143, 52355299694, 52496233654, 52636555016, 52776263772, 52915359915, 53053843438, 53191714334,
  53328972595, 53465618214, 53601651184, 53737071497, 53871879146, 54006074122, 54139656418, 54272626026, 54404982937, 54536727143,
  54667858634, 54798377402, 54928283437, 55057576729, 55186257267, 55314325041, 55441780040, 55568622251, 55694851663, 55820468262,
  55945472035, 56069862967, 56193641044, 56316806250, 56439358568, 56561297983, 56682624477, 56803338033, 56923438633, 57042926260,
  57161800896, 57280062522, 57397711120, 57514746672, 57631169160, 57746978565, 57862174869, 57976758054, 58090728102, 58204084996,
  58316828717, 58428959249, 58540476574, 58651380676, 58761671539, 58871349146, 58980413483, 59088864534, 59196702284, 59303926720,
  59410537828, 59516535595, 59621920009, 59726691058, 59830848731, 59934393018, 60037323909, 60139641395, 60241345467, 60342436118,
  60442913341, 60542777130, 60642027479, 60740664384, 60838687841, 60936097847, 61032894400, 61129077499, 61224647143, 61319603333,
  61413946070, 61507675357, 61600791196, 61693293591, 61785182547, 61876458070, 61967120166, 62057168843, 62146604110, 62235425975,
  62323634449, 62411229543, 62498211269, 62584579640, 62670334669, 62755476371, 62840004762, 62923919858, 63007221677, 63089910237,
  63171985556, 63253447655, 63334296554, 63414532275, 63494154840, 63573164272, 63651560595, 63729343834, 63806514015, 63883071163,
  63959015306, 64034346471, 64109064686, 64183169981, 64256662385, 64329541929, 64401808645, 64473462564, 64544503718, 64614932140,
  64684747864, 64753950925, 64822541356, 64890519193, 64957884472, 65024637228, 65090777498, 65156305319, 65221220728, 65285523763,
  65349214461, 65412292860, 65474758998, 65536612913, 65597854644, 65658484230, 65718501708, 65777907118, 65836700497, 65894881884,
  65952451318, 66009408836, 66065754477, 66121488277, 66176610275, 66231120507, 66285019009, 66338305818, 66390980969, 66443044496,
  66494496434, 66545336817, 66595565677, 66645183047, 66694188957, 66742583437, 66790366517, 66837538224, 66884098585, 66930047626,
  66975385371, 67020111843, 67064227064, 67107731053, 67150623829, 67192905409, 67234575807, 67275635036, 67316083107, 67355920028,
  67395145807, 67433760448, 67471763953, 67509156321, 67545937549, 67582107632, 67617666561, 67652614324, 67686950906, 67720676290,
  67753790454, 67786293373, 67818185019, 67849465359, 67880134356, 67910191970, 67939638155, 67968472862, 67996696036, 68024307618,
  68051307542, 68077695737, 68103472128, 68128636631, 68153189157, 68177129610, 68200457887, 68223173877, 68245277460, 68266768508,
  68287646883, 68307912457, 68327565111, 68346604736, 68365031237, 68382844526, 68400044525, 68416631163, 68432604377, 68447964112,
  68462710322, 68476842967, 68490362015, 68503267442, 68515559231, 68527237372, 68538301861, 68548752702, 68558589904, 68567813483,
  68576423461, 68584419868, 68591802737, 68598572108, 68604728027, 68610270545, 68615199720, 68619515615, 68623218299, 68626307843,
  68628784325, 68630647828, 68631898438, 68632536246, 68632561347, 68631973840, 68630773827, 68628961416, 68626536717, 68623499844,
  68619850914, 68615590048, 68610717370, 68605233007, 68599137089, 68592429748, 68585111118, 68577181340, 68568640554, 68559488901,
  68549726526, 68539353575, 68528370195, 68516776536, 68504572749, 68491758987, 68478335404, 68464302154, 68449659394, 68434407280,
  68418545969, 68402075620, 68384996391, 68367308441, 68349011929, 68330107014, 68310593855, 68290472611, 68269743440, 68248406499,
  68226461946, 68203909937, 68180750628, 68156984173, 68132610726, 68107630438, 68082043460, 68055849940, 68029050025, 68001643860,
  67973631588, 67945013353, 67915789302, 67885959578, 67855524323, 67824483674, 67792837766, 67760586729, 67727730690, 67694269772,
  67660204097, 67625533782, 67590258940, 67554379679, 67517896102, 67480808307, 67443116387, 67404820430, 67365920518, 67326416727,
  67286309127, 67245597783, 67204282753, 67162364089, 67119841837, 67076716034, 67032986714, 66988653903, 66943717620, 66898177876,
  66852034673, 66805288005, 66757937858, 66709984210, 66661427029, 66612266273, 66562501892, 66512133825, 66461162003, 66409586344,
  66357406757, 66304623141, 66251235383, 66197243357, 66142646928, 66087445946, 66031640249, 65975229662, 65918213997, 65860593052,
  65802366611, 65743534443, 65684096302, 65624051926, 65563401038, 65502143343, 65440278530, 65377806269, 65314726213, 65251037994,
  65186741227, 65121835504, 65056320399, 64990195462, 64923460221, 64856114181, 64788156822, 64719587597, 64650405934, 64580611232,
  64510202861, 64439180161, 64367542440, 64295288973, 64222418999, 64148931719, 64074826297, 64000101853, 63924757465, 63848792162,
  63772204923, 63694994674, 63617160282, 63538700552, 63459614218, 63379899939, 63299556290, 63218581750, 63136974690, 63054733349,
  62971859177, 62888353605, 62804218408, 62719455510, 62634066269, 62548052025, 62461414073, 62374153715, 62286272234, 62197770895,
  62108650945, 62018913586, 61928560027, 61837591458, 61746009052, 61653813961, 61561007294, 61467590113, 61373563515, 61278928634,
  61183686475, 61087837997, 60991384251, 60894326240, 60796664977, 60698401597, 60599537018, 60500072109, 60400007750, 60299344859,
  60198084277, 60096226826, 59993773308, 59890724505, 59787081182, 59682844113, 59578014052, 59472591703, 59366577752, 59259972894,
  59152777805, 59044993204, 58936619727, 58827657894, 58718108269, 58607971395, 58497248347, 58385939166, 58274044367, 58161564444,
  58048499869, 57934851094, 57820618549, 57705802644, 57590403766, 57474422247, 57357858432, 57240712644, 57122985184, 57004676330,
  56885786339, 56766315408, 56646263749, 56525631550, 56404418976, 56282626170, 56160253212, 56037300197, 55913767196, 55789654256,
  55664961399, 55539688623, 55413835901, 55287403179, 55160390339, 55032797278, 54904623865, 54775869945, 54646535334, 54516619822,
  54386123688, 54255047612, 54123391202, 53991154125, 53858335932, 53724936143, 53590954339, 53456389979, 53321242491, 53185511830,
  53049197358, 52912298402, 52774814258, 52636744186, 52498087414, 52358843134, 52219010603, 52078588942, 51937577233, 51795974521,
  51653779919, 51510992394, 51367610874, 51223634354, 51079061679, 50933891988, 50788124151, 50641756878, 50494788832, 50347218631,
  50199044845, 50050266117, 49900880917, 49750887662, 49600284717, 49449070393, 49297243077, 49144800965, 48991742195, 48838064842,
  48683767122, 48528847089, 48373302424, 48217131060, 48060330786, 47902899187, 47744834012, 47586132671, 47426792796, 47266811597,
  47106186423, 46944914470, 46782992828, 46620418510, 46457188404, 46293299266, 46128747759, 45963530427, 45797643690, 45631083850,
  45463847039, 45295929388, 45127326726, 44958034717, 44788048855, 44617364448, 44445976607, 44273880238, 44101070020, 43927540395,
  43753285547, 43578299450, 43402575689, 43226107523, 43048887855, 42870909196, 42692163626, 42512642748, 42332337635, 42151238787,
  41969335988, 41786618247, 41603073682, 41418689358, 41233451100, 41047343205, 40860348089, 40672445757, 40483612146, 40294390734,
  40104779781, 39914839126, 39724596014, 39533956025, 39342917356, 39151473918, 38959628137, 38767378153, 38574722085, 38381658033,
  38188179690, 37994289507, 37799985524, 37605265758, 37410128208, 37214566329, 37018573490, 36822156735, 36625323190, 36428052243,
  36230337036, 36032194117, 35833616593, 35634607004, 35435187040, 35235320925, 35035001515, 34834231301, 34633017712, 34431348542,
  34229221361, 34026633700, 33823583082, 33620066988, 33416087971, 33211643483, 33006725770, 32801332176, 32595465289, 32389122420,
  32182311490, 31975019116, 31767226312, 31558941016, 31350160345, 31140974991, 30931210651, 30720947608, 30510182848, 30298913314,
  30087135909, 29874847491, 29662044875, 29448724831, 29234878182, 29020507511, 28805609447, 28590180569, 28374217407, 28157716437,
  27940667894, 27723074346, 27504932108, 27286237451, 27066986563, 26847169117, 26626787669, 26405838250, 26184316801, 25962219209,
  25739541294, 25516278809, 25292427433, 25067975846, 24842926517, 24617274903, 24391016380, 24164146243, 23936659706, 23708639669,
  23480154505, 23251022869, 23021254368, 22790828718, 22559740412, 22327999231, 22095584081, 21862489162, 21628803584, 21394426148,
  21159350666, 20923570855, 20687080270, 20449872348, 20211940403, 19973294726, 19733911145, 19493782531, 19252901559, 19011278775,
  18768888489, 18525722902, 18281792713, 18037070974, 17791606868, 17545353524, 17298282677, 17050385309, 16801652131, 16552073635,
  16301660918, 16050383055, 15798229752, 15545190455, 15291254268, 15036432488, 14780691085, 14524018187, 14266401589, 14007863015,
  13748373296, 13487867031, 13226384748, 12963899953, 12700375511, 12435837257, 12170225008, 11903574163, 11635810300, 11366954593,
  11096978221, 10825860331, 10553584981, 10280127863, 10005463464, 9729572848, 9452432340, 9174017397, 8894304249, 8613260535,
  8330882166, 8047113754, 7761923409, 7475277507, 7187140242, 6897473342, 6606236942, 6313387394, 6018879170, 5722662818,
  5424696766, 5124909011, 4823237595, 4519615311, 4213968433, 3906216036, 3596269417, 3284029691, 2969390906, 2652221491,
  2332379883, 2009703212, 1684000870, 1355048903, 1022573503, 686239309, 345618693, 0]

private def c170_out : List Nat :=
[0, 285365835, 570132147, 854298914, 1137866114, 1420833724, 1703201722, 1984970086, 2266138794, 2546707824,
  2826677154, 3106046763, 3384816628, 3662986728, 3940557041, 4217527546, 4493898221, 4769669045, 5044839996, 5319411053,
  5593382195, 5866753400, 6139524648, 6411695917, 6683267187, 6954238437, 7224609646, 7494380793, 7763551857, 8032122818,
  8300093656, 8567464350, 8834234879, 9100405224, 9365975364, 9630945279, 9895314950, 10159084356, 10422253477, 10684822294,
  10946790787, 11208158937, 11468926724, 11729094128, 11988661131, 12247627713, 12505993855, 12763759538, 13020924743, 13277489451,
  13533453644, 13788817303, 14043580409, 14297742944, 14551304889, 14804266227, 15056626939, 15308387007, 15559546413, 15810105139,
  16060063167, 16309420480, 16558177060, 16806332889, 17053887951, 17300842228, 17547195702, 17792948357, 18038100176, 18282651141,
  18526601236, 18769950444, 19012698749, 19254846134, 19496392582, 19737338078, 19977682605, 20217426147, 20456568687, 20695110210,
  20933050700, 21170390141, 21407128517, 21643265813, 21878802013, 22113737102, 22348071064, 22581803884, 22814935547, 23047466037,
  23279395339, 23510723439, 23741450321, 23971575970, 24201100372, 24430023511, 24658345373, 24886065943, 25113185207, 25339703149,
  25565619756, 25790935012, 26015648903, 26239761414, 26463272531, 26686182240, 26908490525, 27130197373, 27351302769, 27571806698,
  27791709146, 28011010098, 28229709539, 28447807456, 28665303833, 28882198656, 29098491911, 29314183583, 29529273657, 29743762119,
  29957648954, 30170934148, 30383617686, 30595699553, 30807179735, 31018058217, 31228334984, 31438010022, 31647083316, 31855554852,
  32063424615, 32270692590, 32477358763, 32683423119, 32888885644, 33093746323, 33298005142, 33501662086, 33704717141, 33907170293,
  34109021527, 34310270828, 34510918183, 34710963577, 34910406996, 35109248426, 35307487852, 35505125261, 35702160639, 35898593972,
  36094425246, 36289654447, 36484281562, 36678306578, 36871729480, 37064550256, 37256768892, 37448385375, 37639399692, 37829811830,
  38019621777, 38208829519, 38397435044, 38585438340, 38772839394, 38959638194, 39145834729, 39331428986, 39516420953, 39700810619,
  39884597973, 40067783003, 40250365698, 40432346047, 40613724039, 40794499664, 40974672911, 41154243770, 41333212231, 41511578284,
  41689341919, 41866503127, 42043061899, 42219018225, 42394372096, 42569123504, 42743272440, 42916818895, 43089762862, 43262104333,
  43433843300, 43604979755, 43775513691, 43945445101, 44114773978, 44283500316, 44451624108, 44619145348, 44786064029, 44952380146,
  45118093694, 45283204667, 45447713060, 45611618868, 45774922086, 45937622710, 46099720735, 46261216158, 46422108974, 46582399180,
  46742086773, 46901171749, 47059654105, 47217533838, 47374810946, 47531485426, 47687557276, 47843026493, 47997893076, 48152157023,
  48305818332, 48458877002, 48611333032, 48763186421, 48914437167, 49065085270, 49215130729, 49364573543, 49513413712, 49661651236,
  49809286114, 49956318346, 50102747932, 50248574873, 50393799168, 50538420817, 50682439820, 50825856178, 50968669890, 51110880957,
  51252489380, 51393495158, 51533898291, 51673698780, 51812896624, 51951491824, 52089484379, 52226874289, 52363661554, 52499846174,
  52635428147, 52770407473, 52904784151, 53038558179, 53171729556, 53304298280, 53436264349, 53567627760, 53698388511, 53828546599,
  53958102020, 54087054770, 54215404845, 54343152239, 54470296948, 54596838965, 54722778284, 54848114898, 54972848799, 55096979978,
  55220508426, 55343434132, 55465757086, 55587477276, 55708594689, 55829109313, 55949021134, 56068330139, 56187036313, 56305139642,
  56422640110, 56539537703, 56655832405, 56771524201, 56886613074, 57001099009, 57114981990, 57228262002, 57340939028, 57453013053,
  57564484061, 57675352036, 57785616963, 57895278828, 58004337615, 58112793309, 58220645896, 58327895363, 58434541695, 58540584880,
  58646024904, 58750861755, 58855095422, 58958725893, 59061753156, 59164177202, 59265998021, 59367215603, 59467829940, 59567841024,
  59667248848, 59766053404, 59864254687, 59961852691, 60058847411, 60155238843, 60251026984, 60346211831, 60440793382, 60534771636,
  60628146593, 60720918253, 60813086617, 60904651686, 60995613464, 61085971953, 61175727158, 61264879084, 61353427737, 61441373123,
  61528715249, 61615454124, 61701589756, 61787122155, 61872051331, 61956377296, 62040100061, 62123219639, 62205736044, 62287649289,
  62368959390, 62449666362, 62529770222, 62609270987, 62688168675, 62766463304, 62844154893, 62921243462, 62997729032, 63073611624,
  63148891259, 63223567960, 63297641750, 63371112653, 63443980693, 63516245894, 63587908282, 63658967883, 63729424723, 63799278829,
  63868530228, 63937178948, 64005225017, 64072668464, 64139509318, 64205747608, 64271383363, 64336416613, 64400847389, 64464675721,
  64527901639, 64590525173, 64652546354, 64713965213, 64774781781, 64834996088, 64894608165, 64953618043, 65012025751, 65069831320,
  65127034780, 65183636161, 65239635492, 65295032802, 65349828120, 65404021474, 65457612892, 65510602400, 65562990025, 65614775793,
  65665959729, 65716541857, 65766522200, 65815900781, 65864677622, 65912852743, 65960426163, 66007397900, 66053767972, 66099536394,
  66144703180, 66189268343, 66233231894, 66276593843, 66319354197, 66361512963, 66403070145, 66444025745, 66484379764, 66524132199,
  66563283047, 66601832301, 66639779951, 66677125986, 66713870392, 66750013152, 66785554246, 66820493651, 66854831340, 66888567284,
  66921701450, 66954233801, 66986164297, 67017492894, 67048219543, 67078344191, 67107866781, 67136787251, 67165105535, 67192821560,
  67219935249, 67246446518, 67272355279, 67297661437, 67322364890, 67346465529, 67369963237, 67392857891, 67415149359, 67436837500,
  67457922162, 67478403205, 67498280495, 67517553912, 67536223345, 67554288694, 67571749865, 67588606774, 67604859344, 67620507506,
  67635551199, 67649990368, 67663824967, 67677054957, 67689680305, 67701700986, 67713116981, 67723928278, 67734134870, 67743736758,
  67752733949, 67761126455, 67768914294, 67776097490, 67782676073, 67788650077, 67794019543, 67798784518, 67802945053, 67806501204,
  67809453031, 67811800600, 67813543979, 67814683243, 67815218468, 67815149737, 67814477134, 67813200749, 67811320674, 67808837006,
  67805749844, 67802059290, 67797765450, 67792868434, 67787368352, 67781265319, 67774559451, 67767250869, 67759339695, 67750826052,
  67741710065, 67731991861, 67721671570, 67710749322, 67699225249, 67687099485, 67674372164, 67661043422, 67647113396, 67632582223,
  67617450041, 67601716989, 67585383206, 67568448831, 67550914003, 67532778862, 67514043547, 67494708198, 67474772952, 67454237948,
  67433103322, 67411369212, 67389035753, 67366103079, 67342571323, 67318440618, 67293711093, 67268382877, 67242456097, 67215930877,
  67188807340, 67161085610, 67132765813, 67103848072, 67074332509, 67044219240, 67013508380, 66982200038, 66950294321, 66917791331,
  66884691170, 66850993935, 66816699717, 66781808605, 66746320680, 66710236020, 66673554697, 66636276779, 66598402326, 66559931395,
  66520864034, 66481200288, 66440940194, 66400083784, 66358631081, 66316582104, 66273936865, 66230695369, 66186857615, 66142423592,
  66097393282, 66051766658, 66005543686, 65958724322, 65911308513, 65863296198, 65814687305, 65765481753, 65715679450, 65665280296,
  65614284178, 65562690973, 65510500548, 65457712758, 65404327444, 65350344437, 65295763555, 65240584601, 65184807367, 65128431630,
  65071457153, 65013883685, 64955710958, 64896938691, 64837566584, 64777594323, 64717021576, 64655847992, 64594073203, 64531696822,
  64468718442, 64405137635, 64340953954, 64276166929, 64210776067, 64144780852, 64078180744, 64010975176, 63943163554, 63874745258,
  63805719637, 63736086011, 63665843667, 63594991860, 63523529808, 63451456693, 63378771658, 63305473803, 63231562184, 63157035811,
  63081893644, 63006134587, 62929757488, 62852761130, 62775144229, 62696905423, 62618043267, 62538556220, 62458442633, 62377700725,
  62296331911, 62214337588, 62131719495, 62048479522, 61964618993, 61880139213, 61795041444, 61709326954, 61622996993, 61536052793,
  61448495568, 61360326486, 61271546724, 61182157440, 61092159773, 61001554845, 60910343732, 60818527465, 60726107109, 60633083767,
  60539458412, 60445231973, 60350405469, 60254979874, 60158956170, 60062335461, 59965118635, 59867306532, 59768900001, 59669899932,
  59570307136, 59470122405, 59369346512, 59267980212, 59166024240, 59063479341, 58960346241, 58856625617, 58752318125, 58647424434,
  58541945191, 58435881088, 58329232734, 58222000621, 58114185286, 58005787246, 57896807548, 57787246208, 57677103714, 57566380533,
  57455077111, 57343193875, 57230731229, 57117689556, 57004069219, 56889870524, 56775093791, 56659739318, 56543807380, 56427298232,
  56310212106, 56192549174, 56074309624, 55955493619, 55836101302, 55716132790, 55595588140, 55474467423, 55352770687, 55230497956,
  55107649229, 54984224480, 54860223659, 54735646690, 54610493432, 54484763759, 54358457518, 54231574531, 54104114593, 53976077472,
  53847463425, 53718273110, 53588506113, 53458162081, 53327240542, 53195740996, 53063663002, 52931005998, 52797769391, 52663953116,
  52529556514, 52394578892, 52259019525, 52122877653, 51986152484, 51848843189, 51710949007, 51572469037, 51433402342, 51293747949,
  51153504950, 51012672294, 50871248888, 50729233709, 50586625583, 50443423630, 50299626701, 50155233487, 50010242634, 49864652741,
  49718462359, 49571670113, 49424274454, 49276273783, 49127666446, 48978450736, 48828625023, 48678187485, 48527136242, 48375469353,
  48223185015, 48070281266, 47916755770, 47762606443, 47607831057, 47452427179, 47296392543, 47139724541, 46982420790, 46824478482,
  46665894951, 46506667377, 46346792833, 46186268317, 46025090700, 45863256723, 45700763033, 45537606159, 45373782505, 45209288356,
  45044119830, 44878273043, 44711743808, 44544527776, 44376620424, 44208017046, 44038712738, 43868702391, 43697980669, 43526542000,
  43354380553, 43181490288, 43007864776, 42833497261, 42658380633, 42482507388, 42305869592, 42128458835, 41950266176, 41771282101,
  41591496380, 41410898009, 41229475092, 41047214681, 40864102588, 40680123096, 40495258608, 40309489116, 40122790544, 39935704171,
  39748228257, 39560422641, 39372314568, 39183809618, 38994905988, 38805597589, 38615886847, 38425771902, 38235250873, 38044321861,
  37852978557, 37661223413, 37469054469, 37276469742, 37083467231, 36890040391, 36696182591, 36501900875, 36307202369, 36112066461,
  35916486293, 35720478413, 35524035928, 35327161378, 35129876453, 34932145377, 34733961006, 34535325832, 34336247282, 34136713151,
  33936721009, 33736268387, 33535352809, 33333971754, 33132127776, 32929818327, 32727035653, 32523777098, 32320045250, 32115837420,
  31911161529, 31706004194, 31500346429, 31294196172, 31087550540, 30880500225, 30672870924, 30464742920, 30256113199, 30046978704,
  29837336338, 29627182959, 29416515382, 29205330378, 28993618768, 28781383136, 28568620111, 28355326273, 28141498150, 27927132219,
  27712218715, 27496760206, 27280753007, 27064193389, 26847077540, 26629395133, 26411148724, 26192334344, 25972947934, 25752985381,
  25532442505, 25311315059, 25089598722, 24867282174, 24644367884, 24420851309, 24196727826, 23971992729, 23746641231, 23520756233,
  23294406108, 23067409511, 22839776050, 22611485439, 22382532172, 22152926030, 21922645919, 21691686039, 21460135500, 21227893103,
  20994952660, 20761307888, 20526952342, 20291879459, 20056082553, 19819571915, 19582323373, 19344329798, 19105583865, 18866096120,
  18625840873, 18384810326, 18143015176, 17900428476, 17657099409, 17412981104, 17168045296, 16922282967, 16675684828, 16428241371,
  16179963693, 15930820869, 15680802605, 15429898347, 15178097199, 14925410458, 14671804094, 14417266235, 14161784676, 13905381141,
  13648026461, 13389655235, 13130307991, 12869958235, 12608568832, 12346165618, 12082688408, 11818172602, 11552543778, 11285823110,
  11017981777, 10748998926, 10478858615, 10207536536, 9935007176, 9661251599, 9386246130, 9109966226, 8832388117, 8553479442,
  8273236112, 7991602739, 7708547433, 7424036570, 7138034344, 6850502483, 6561401122, 6270686613, 5978313428, 5684232115,
  5388401102, 5090748386, 4791212009, 4489724765, 4186212926, 3880595568, 3572783988, 3262679301, 2950175555, 2635141179,
  2317434610, 1996892978, 1673325675, 1346508747, 1016168386, 681969231, 343483654, 0]

private def c171_out : List Nat :=
[0, 283499867, 566403678, 848711418, 1130423073, 1411538627, 1692058066, 1971981375, 2251308540, 2530039545,
  2808174377, 3085713021, 3362655462, 3639001686, 3914751678, 4189905424, 4464462910, 4738424122, 5011789045, 5284557665,
  5556729968, 5828305940, 6099285566, 6369668833, 6639455727, 6908646234, 7177240340, 7445238031, 7712639294, 7979444115,
  8245652480, 8511264375, 8776279787, 9040698703, 9304521109, 9567746992, 9830376338, 10092409134, 10353845367, 10614685024,
  10874928092, 11134574557, 11393624407, 11652077629, 11909934210, 12167194137, 12423857398, 12679923980, 12935393870, 13190267056,
  13444543525, 13698223265, 13951306264, 14203792510, 14455681990, 14706974692, 14957670604, 15207769714, 15457272010, 15706177481,
  15954486114, 16202197898, 16449312821, 16695830872, 16941752039, 17187076310, 17431803674, 17675934120, 17919467636, 18162404212,
  18404743836, 18646486497, 18887632183, 19128180884, 19368132589, 19607487288, 19846244969, 20084405621, 20321969234, 20558935797,
  20795305300, 21031077732, 21266253082, 21500831340, 21734812495, 21968196537, 22200983455, 22433173240, 22664765880, 22895761366,
  23126159687, 23355960833, 23585164794, 23813771559, 24041781118, 24269193461, 24496008578, 24722226458, 24947847091, 25172870467,
  25397296576, 25621125407, 25844356950, 26066991194, 26289028129, 26510467744, 26731310029, 26951554974, 27171202568, 27390252800,
  27608705660, 27826561137, 28043819220, 28260479899, 28476543162, 28692008999, 28906877399, 29121148351, 29334821844, 29547897868,
  29760376411, 29972257462, 30183541010, 30394227044, 30604315552, 30813806524, 31022699948, 31230995813, 31438694108, 31645794822,
  31852297944, 32058203462, 32263511365, 32468221642, 32672334281, 32875849271, 33078766601, 33281086260, 33482808237, 33683932520,
  33884459098, 34084387960, 34283719095, 34482452492, 34680588140, 34878126028, 35075066145, 35271408481, 35467153024, 35662299763,
  35856848688, 36050799788, 36244153053, 36436908472, 36629066035, 36820625731, 37011587551, 37201951484, 37391717520, 37580885649,
  37769455861, 37957428147, 38144802496, 38331578900, 38517757349, 38703337833, 38888320344, 39072704872, 39256491409, 39439679946,
  39622270474, 39804262985, 39985657470, 40166453922, 40346652332, 40526252692, 40705254995, 40883659233, 41061465399, 41238673485,
  41415283485, 41591295391, 41766709197, 41941524896, 42115742482, 42289361949, 42462383290, 42634806500, 42806631573, 42977858504,
  43148487287, 43318517917, 43487950390, 43656784700, 43825020843, 43992658815, 44159698612, 44326140229, 44491983663, 44657228910,
  44821875967, 44985924830, 45149375496, 45312227963, 45474482228, 45636138288, 45797196141, 45957655784, 46117517216, 46276780435,
  46435445439, 46593512227, 46750980797, 46907851148, 47064123279, 47219797189, 47374872877, 47529350343, 47683229586, 47836510605,
  47989193401, 48141277973, 48292764321, 48443652445, 48593942345, 48743634022, 48892727476, 49041222707, 49189119715, 49336418501,
  49483119065, 49629221408, 49774725530, 49919631432, 50063939114, 50207648577, 50350759822, 50493272848, 50635187656, 50776504247,
  50917222620, 51057342776, 51196864715, 51335788436, 51474113939, 51611841224, 51748970290, 51885501136, 52021433761, 52156768164,
  52291504343, 52425642296, 52559182022, 52692123517, 52824466779, 52956211804, 53087358589, 53217907129, 53347857420, 53477209457,
  53605963234, 53734118745, 53861675984, 53988634942, 54114995612, 54240757984, 54365922049, 54490487797, 54614455216, 54737824294,
  54860595018, 54982767375, 55104341352, 55225316934, 55345694106, 55465472853, 55584653160, 55703235011, 55821218391, 55938603283,
  56055389671, 56171577539, 56287166870, 56402157647, 56516549855, 56630343477, 56743538496, 56856134896, 56968132662, 57079531777,
  57190332226, 57300533993, 57410137063, 57519141421, 57627547053, 57735353944, 57842562081, 57949171450, 58055182039, 58160593835,
  58265406826, 58369621000, 58473236347, 58576252856, 58678670517, 58780489321, 58881709259, 58982330324, 59082352507, 59181775802,
  59280600203, 59378825704, 59476452301, 59573479989, 59669908765, 59765738626, 59860969570, 59955601596, 60049634703, 60143068891,
  60235904161, 60328140515, 60419777955, 60510816485, 60601256108, 60691096829, 60780338653, 60868981587, 60957025637, 61044470811,
  61131317118, 61217564566, 61303213166, 61388262928, 61472713863, 61556565984, 61639819303, 61722473834, 61804529591, 61885986589,
  61966844843, 62047104370, 62126765187, 62205827311, 62284290760, 62362155553, 62439421710, 62516089251, 62592158196, 62667628566,
  62742500383, 62816773669, 62890448447, 62963524741, 63036002574, 63107881971, 63179162956, 63249845555, 63319929793, 63389415697,
  63458303292, 63526592606, 63594283665, 63661376497, 63727871129, 63793767589, 63859065905, 63923766105, 63987868216, 64051372268,
  64114278288, 64176586304, 64238296345, 64299408438, 64359922612, 64419838894, 64479157312, 64537877893, 64596000665, 64653525653,
  64710452885, 64766782386, 64822514181, 64877648295, 64932184753, 64986123578, 65039464793, 65092208420, 65144354481, 65195902996,
  65246853984, 65297207465, 65346963455, 65396121971, 65444683029, 65492646642, 65540012823, 65586781583, 65632952932, 65678526879,
  65723503429, 65767882588, 65811664359, 65854848743, 65897435740, 65939425346, 65980817557, 66021612365, 66061809761, 66101409733,
  66140412267, 66178817345, 66216624948, 66253835052, 66290447631, 66326462657, 66361880097, 66396699915, 66430922072, 66464546525,
  66497573226, 66530002125, 66561833166, 66593066289, 66623701430, 66653738519, 66683177482, 66712018240, 66740260706, 66767904790,
  66794950394, 66821397414, 66847245740, 66872495253, 66897145828, 66921197330, 66944649617, 66967502537, 66989755946, 67011409710,
  67032463703, 67052917811, 67072771930, 67092025965, 67110679829, 67128733442, 67146186732, 67163039636, 67179292096, 67194944063,
  67209995494, 67224446353, 67238296611, 67251546246, 67264195243, 67276243591, 67287691288, 67298538335, 67308784742, 67318430522,
  67327475695, 67335920286, 67343764326, 67351007850, 67357650900, 67363693523, 67369135770, 67373977697, 67378219365, 67381860838,
  67384902185, 67387343478, 67389184795, 67390426215, 67391067823, 67391109706, 67390551956, 67389394666, 67387637934, 67385281860,
  67382326549, 67378772106, 67374618641, 67369866264, 67364515089, 67358565235, 67352016820, 67344869963, 67337124787, 67328781415,
  67319839972, 67310300586, 67300163384, 67289428496, 67278096053, 67266166186, 67253639027, 67240514709, 67226793366, 67212475132,
  67197560141, 67182048527, 67165940425, 67149235969, 67131935293, 67114038532, 67095545818, 67076457284, 67056773062, 67036493282,
  67015618075, 66994147570, 66972081894, 66949421173, 66926165531, 66902315091, 66877869974, 66852830299, 66827196182, 66800967741,
  66774145096, 66746728364, 66718717660, 66690113095, 66660914776, 66631122807, 66600737288, 66569758315, 66538185983, 66506020382,
  66473261598, 66439909713, 66405964802, 66371426936, 66336296181, 66300572597, 66264256239, 66227347157, 66189845394, 66151750987,
  66113063967, 66073784359, 66033912181, 65993447444, 65952390155, 65910740313, 65868497909, 65825662927, 65782235343, 65738215124,
  65693602229, 65648396608, 65602598203, 65556206946, 65509222759, 65461645556, 65413475240, 65364711704, 65315354829, 65265404488,
  65214860542, 65163722840, 65111991219, 65059665504, 65006745507, 64953231027, 64899121851, 64844417752, 64789118487, 64733223800,
  64676733421, 64619647062, 64561964421, 64503685179, 64444809000, 64385335530, 64325264397, 64264595211, 64203327561, 64141461017,
  64078995128, 64015929422, 63952263404, 63887996555, 63823128333, 63757658169, 63691585469, 63624909610, 63557629941, 63489745781,
  63421256418, 63352161105, 63282459061, 63212149469, 63141231472, 63069704173, 62997566629, 62924817853, 62851456807, 62777482399,
  62702893481, 62627688841, 62551867199, 62475427200, 62398367406, 62320686285, 62242382196, 62163453369, 62083901200, 62003727066,
  61922932327, 61841518683, 61759487986, 61676841522, 61593580562, 61509706332, 61425220065, 61340122977, 61254416265, 61168101108,
  61081178641, 60993650008, 60905516334, 60816778725, 60727438270, 60637496013, 60546952953, 60455810124, 60364068597, 60271729315,
  60178793175, 60085261167, 59991134233, 59896413326, 59801099520, 59705193673, 59608696596, 59511609110, 59413932076, 59315666277,
  59216812477, 59117371422, 59017343839, 58916730436, 58815531931, 58713749025, 58611382367, 58508432588, 58404900331, 58300786218,
  58196090915, 58090815005, 57984958956, 57878523282, 57771508475, 57663915555, 57555744517, 57446995826, 57337669926, 57227767240,
  57117288171, 57006233102, 56894602394, 56782396387, 56669615366, 56556259630, 56442329455, 56327825096, 56212746787, 56097094738,
  55980869103, 55864070049, 55746697721, 55628752241, 55510233707, 55391142158, 55271477646, 55151240201, 55030429827, 54909046506,
  54787090195, 54664560826, 54541458307, 54417782479, 54293533199, 54168710299, 54043313584, 53917342833, 53790797799, 53663678719,
  53535986231, 53407719908, 53278879381, 53149464164, 53019473744, 52888907666, 52757765355, 52626046206, 52493750138, 52360876479,
  52227424524, 52093393537, 51958782746, 51823591348, 51687818504, 51551463440, 51414525246, 51277002975, 51138895643, 51000202334,
  50860921986, 50721053497, 50580595836, 50439547820, 50297908559, 50155676896, 50012851514, 49869431052, 49725414102, 49580799209,
  49435584991, 49289769894, 49143352312, 48996330587, 48848703007, 48700467936, 48551623549, 48402167962, 48252099230, 48101415547,
  47950114948, 47798195095, 47645653902, 47492489140, 47338698375, 47184279340, 47029229428, 46873546255, 46717227015, 46560269043,
  46402669521, 46244425524, 46085534053, 45925991984, 45765796060, 45604942935, 45443429143, 45281251094, 45118405081, 44954887230,
  44790693664, 44625820206, 44460262516, 44294016084, 44127076216, 43959438021, 43791096406, 43622046050, 43452281398, 43281796638,
  43110585750, 42938642326, 42765959635, 42592530591, 42418347719, 42243403115, 42067688401, 41891194671, 41713912451, 41535831553,
  41356941021, 41177229010, 40996682631, 40815287759, 40633028751, 40449888094, 40265845877, 40080878145, 39895524343, 39709782740,
  39523651596, 39337190750, 39150427448, 38963267269, 38775708410, 38587744782, 38399378810, 38210608635, 38021432377, 37831848135,
  37641849602, 37451439229, 37260615055, 37069375099, 36877717359, 36685635289, 36493122260, 36300185314, 36106831578, 35913040441,
  35718805044, 35524141934, 35329044220, 35133514441, 34937574286, 34741187980, 34544348379, 34347057975, 34149324195, 33951134834,
  33752487462, 33553379611, 33353808803, 33153772518, 32953273311, 32752308632, 32550870728, 32348956943, 32146569865, 31943706805,
  31740375684, 31536563120, 31332250125, 31127444638, 30922143776, 30716438232, 30510153702, 30303370469, 30096085518, 29888295794,
  29679998198, 29471189589, 29261866782, 29052026548, 28841659708, 28630768847, 28419350593, 28207401525, 27994918173, 27781897013,
  27568328279, 27354214541, 27139552113, 26924337266, 26708566187, 26492228551, 26275326913, 26057857304, 25839815664, 25621197881,
  25401999776, 25182217100, 24961845533, 24740873756, 24519304237, 24297132433, 24074353720, 23850963393, 23626956665, 23402416437,
  23177411082, 22951759256, 22725470565, 22498524724, 22270916227, 22042654856, 21813719515, 21584104405, 21353898636, 21123001009,
  20891405336, 20659105334, 20426094558, 20192366445, 19957914310, 19722748442, 19486844671, 19250195866, 19012794703, 18774651728,
  18535741252, 18296055475, 18055605096, 17814363167, 17572378870, 17329605336, 17086014298, 16841596739, 16596343371, 16350244684,
  16103311776, 15855513723, 15606840230, 15357280742, 15106824365, 14855482395, 14603220802, 14350027714, 14095890925, 13840832160,
  13584822250, 13327795794, 13069793320, 12810788335, 12550743702, 12289685258, 12027552819, 11764381784, 11500097731, 11234721834,
  10968225272, 10700587192, 10431791651, 10161814342, 9890629752, 9618218945, 9344558246, 9069623113, 8793389774, 8515825869,
  8236927309, 7956638707, 7674928172, 7391762080, 7107104625, 6820917535, 6533160944, 6243791205, 5952762790, 5660026248,
  5365540006, 5069232060, 4771040454, 4470897980, 4168730912, 3864458324, 3557991515, 3249231598, 2938072623, 2624383017,
  2308021218, 1988824357, 1666601824, 1341129667, 1012134076, 679279691, 342138884, 0]

private def c172_out : List Nat :=
[0, 283068299, 565541994, 847421066, 1128705494, 1409395259, 1689490340, 1968990718, 2247896374, 2526207287,
  2803923439, 3081044810, 3357571380, 3633503131, 3908840043, 4183582097, 4457729274, 4731281555, 5004238921, 5276601353,
  5548368833, 5819541342, 6090118862, 6360101374, 6629488859, 6898281299, 7166478676, 7434080972, 7701088169, 7967500249,
  8233317194, 8498538986, 8763165608, 9027197042, 9290633270, 9553474275, 9815720040, 10077370547, 10338425779, 10598885719,
  10858750350, 11118019655, 11376693617, 11634772220, 11892255447, 12149143281, 12405435706, 12661132705, 12916234263, 13170740363,
  13424650989, 13677966125, 13930685755, 14182809863, 14434338434, 14685271452, 14935608901, 15185350766, 15434497032, 15683047683,
  15931002705, 16178362082, 16425125799, 16671293842, 16916866195, 17161842844, 17406223774, 17650008971, 17893198420, 18135792107,
  18377790018, 18619192138, 18859998454, 19100208951, 19339823615, 19578842433, 19817265391, 20055092475, 20292323671, 20528958966,
  20764998346, 21000441798, 21235289308, 21469540863, 21703196450, 21936256055, 22168719666, 22400587269, 22631858851, 22862534400,
  23092613902, 23322097344, 23550984714, 23779275998, 24006971184, 24234070259, 24460573210, 24686480024, 24911790688, 25136505190,
  25360623517, 25584145656, 25807071594, 26029401318, 26251134815, 26472272073, 26692813078, 26912757818, 27132106280, 27350858451,
  27569014318, 27786573868, 28003537088, 28219903965, 28435674485, 28650848636, 28865426405, 29079407779, 29292792744, 29505581287,
  29717773396, 29929369057, 30140368257, 30350770983, 30560577221, 30769786959, 30978400183, 31186416880, 31393837037, 31600660640,
  31806887677, 32012518134, 32217551999, 32421989258, 32625829898, 32829073906, 33031721269, 33233771974, 33435226008, 33636083358,
  33836344011, 34036007955, 34235075176, 34433545662, 34631419400, 34828696378, 35025376583, 35221460002, 35416946623, 35611836434,
  35806129423, 35999825577, 36192924885, 36385427334, 36577332912, 36768641608, 36959353410, 37149468307, 37338986287, 37527907338,
  37716231450, 37903958611, 38091088811, 38277622038, 38463558282, 38648897532, 38833639778, 39017785009, 39201333216, 39384284388,
  39566638516, 39748395590, 39929555600, 40110118537, 40290084392, 40469453155, 40648224818, 40826399373, 41003976810, 41180957121,
  41357340299, 41533126335, 41708315221, 41882906950, 42056901514, 42230298906, 42403099119, 42575302146, 42746907981, 42917916617,
  43088328047, 43258142266, 43427359267, 43595979045, 43764001595, 43931426911, 44098254988, 44264485821, 44430119405, 44595155736,
  44759594809, 44923436620, 45086681165, 45249328441, 45411378444, 45572831170, 45733686616, 45893944779, 46053605656, 46212669245,
  46371135542, 46529004546, 46686276254, 46842950664, 46999027774, 47154507582, 47309390087, 47463675287, 47617363181, 47770453767,
  47922947044, 48074843011, 48226141668, 48376843013, 48526947046, 48676453766, 48825363172, 48973675264, 49121390041, 49268507503,
  49415027649, 49560950479, 49706275992, 49851004188, 49995135067, 50138668628, 50281604871, 50423943795, 50565685399, 50706829683,
  50847376646, 50987326287, 51126678605, 51265433599, 51403591268, 51541151610, 51678114623, 51814480306, 51950248656, 52085419671,
  52219993348, 52353969684, 52487348676, 52620130320, 52752314612, 52883901547, 53014891121, 53145283328, 53275078162, 53404275617,
  53532875686, 53660878361, 53788283634, 53915091496, 54041301937, 54166914947, 54291930514, 54416348627, 54540169273, 54663392438,
  54786018109, 54908046271, 55029476909, 55150310007, 55270545550, 55390183522, 55509223906, 55627666686, 55745511845, 55862759366,
  55979409232, 56095461426, 56210915931, 56325772729, 56440031804, 56553693138, 56666756715, 56779222517, 56891090529, 57002360733,
  57113033114, 57223107656, 57332584343, 57441463160, 57549744092, 57657427125, 57764512245, 57870999438, 57976888690, 58082179989,
  58186873323, 58290968680, 58394466049, 58497365420, 58599666782, 58701370126, 58802475443, 58902982725, 59002891964, 59102203153,
  59200916286, 59299031358, 59396548363, 59493467297, 59589788157, 59685510940, 59780635644, 59875162267, 59969090809, 60062421269,
  60155153649, 60247287950, 60338824174, 60429762324, 60520102405, 60609844420, 60698988375, 60787534276, 60875482130, 60962831944,
  61049583726, 61135737486, 61221293233, 61306250978, 61390610731, 61474372505, 61557536312, 61640102165, 61722070078, 61803440066,
  61884212144, 61964386329, 62043962636, 62122941083, 62201321688, 62279104469, 62356289445, 62432876635, 62508866060, 62584257740,
  62659051697, 62733247953, 62806846529, 62879847449, 62952250736, 63024056414, 63095264506, 63165875038, 63235888034, 63305303520,
  63374121521, 63442342063, 63509965173, 63576990877, 63643419201, 63709250172, 63774483817, 63839120163, 63903159238, 63966601068,
  64029445680, 64091693102, 64153343360, 64214396481, 64274852492, 64334711419, 64393973288, 64452638126, 64510705957, 64568176807,
  64625050701, 64681327663, 64737007717, 64792090886, 64846577192, 64900466657, 64953759303, 65006455149, 65058554215, 65110056519,
  65160962079, 65211270911, 65260983031, 65310098452, 65358617188, 65406539250, 65453864648, 65500593391, 65546725486, 65592260939,
  65637199754, 65681541932, 65725287474, 65768436378, 65810988640, 65852944255, 65894303214, 65935065507, 65975231120, 66014800039,
  66053772245, 66092147717, 66129926431, 66167108361, 66203693476, 66239681743, 66275073126, 66309867584, 66344065074, 66377665547,
  66410668951, 66443075231, 66474884325, 66506096169, 66536710692, 66566727820, 66596147471, 66624969560, 66653193995, 66680820678,
  66707849505, 66734280364, 66760113136, 66785347696, 66809983909, 66834021632, 66857460712, 66880301006, 66902542378, 66924184703,
  66945227866, 66965671762, 66985516295, 67004761378, 67023406930, 67041452878, 67058899158, 67075745711, 67091992487, 67107639441,
  67122686537, 67137133745, 67150981041, 67164228409, 67176875837, 67188923320, 67200370860, 67211218463, 67221466142, 67231113915,
  67240161806, 67248609843, 67256458061, 67263706500, 67270355204, 67276404224, 67281853613, 67286703430, 67290953737, 67294604602,
  67297656095, 67300108291, 67301961269, 67303215110, 67303869900, 67303925728, 67303382686, 67302240870, 67300500378, 67298161311,
  67295223774, 67291687874, 67287553719, 67282821421, 67277491096, 67271562860, 67265036831, 67257913128, 67250191873, 67241873189,
  67232957200, 67223444033, 67213333814, 67202626672, 67191322736, 67179422136, 67166925002, 67153831466, 67140141659, 67125855714,
  67110973762, 67095495936, 67079422368, 67062753190, 67045488533, 67027628528, 67009173305, 66990122994, 66970477724, 66950237622,
  66929402815, 66907973428, 66885949585, 66863331408, 66840119018, 66816312533, 66791912070, 66766917743, 66741329667, 66715147961,
  66688372740, 66661004116, 66633042198, 66604487091, 66575338897, 66545597714, 66515263635, 66484336754, 66452817159, 66420704934,
  66388000158, 66354702906, 66320813246, 66286331242, 66251256952, 66215590430, 66179331724, 66142480875, 66105037918, 66067002883,
  66028375794, 65989156666, 65949345510, 65908942330, 65867947124, 65826359882, 65784180586, 65741409211, 65698045723, 65654090079,
  65609542229, 65564402113, 65518669662, 65472344798, 65425427433, 65377917469, 65329814797, 65281119300, 65231830848, 65181949302,
  65131474510, 65080406309, 65028744523, 64976488964, 64923639431, 64870195710, 64816157574, 64761524780, 64706297072, 64650474179,
  64594055815, 64537041677, 64479431446, 64421224787, 64362421346, 64303020752, 64243022614, 64182426524, 64121232051, 64059438746,
  63997046138, 63934053733, 63870461014, 63806267440, 63741472443, 63676075431, 63610075783, 63543472851, 63476265954, 63408454383,
  63340037394, 63271014209, 63201384014, 63131145954, 63060299135, 62988842619, 62916775422, 62844096509, 62770804794, 62696899133,
  62622378318, 62547241076, 62471486057, 62395111828, 62318116864, 62240499533, 62162258071, 62083393863, 62003908275, 61923802655,
  61843078690, 61761738218, 61679782515, 61597212840, 61514030409, 61430236446, 61345832156, 61260818727, 61175197328, 61088969085,
  61002135132, 60914696585, 60826654541, 60738010081, 60648764239, 60558918007, 60468472410, 60377428510, 60285787242, 60193549497,
  60100716255, 60007288452, 59913267033, 59818653064, 59723447395, 59627650831, 59531264186, 59434288314, 59336723991, 59238571976,
  59139833009, 59040507810, 58940597082, 58840101537, 58739021869, 58637358723, 58535112724, 58432284510, 58328874698, 58224883948,
  58120312839, 58015161835, 57909431444, 57803122155, 57696234981, 57588769915, 57480727418, 57372107930, 57262911871, 57153139640,
  57042791616, 56931868158, 56820369602, 56708296231, 56595648339, 56482426201, 56368630069, 56254260174, 56139316725, 56023799874,
  55907709785, 55791046601, 55673810442, 55556001406, 55437619529, 55318664863, 55199137435, 55079037250, 54958364289, 54837118507,
  54715299836, 54592908183, 54469943390, 54346405314, 54222293786, 54097608611, 53972349569, 53846516413, 53720109378, 53593129097,
  53465575144, 53337447152, 53208744638, 53079467089, 52949614053, 52819184957, 52688179198, 52556596695, 52424436778, 52291698746,
  52158381866, 52024485370, 51890008458, 51754950294, 51619310109, 51483086996, 51346280013, 51208888180, 51070910584, 50932346169,
  50793193839, 50653452567, 50513121175, 50372198778, 50230684223, 50088576200, 49945873354, 49802574284, 49658677542, 49514181753,
  49369085369, 49223386793, 49077084374, 48930176409, 48782661269, 48634537138, 48485802141, 48336454343, 48186491947, 48035912995,
  47884715162, 47732896372, 47580454407, 47427386845, 47273691429, 47119365565, 46964406880, 46808812583, 46652580020, 46495706388,
  46338188776, 46180024200, 46021209550, 45861741586, 45701616978, 45540832276, 45379383909, 45217268187, 45054481255, 44891019255,
  44726878031, 44562053264, 44396540466, 44230334967, 44063431901, 43895826198, 43727512564, 43558485472, 43388739139, 43218267574,
  43047064402, 42875122926, 42702436095, 42528996472, 42354796192, 42179826921, 42004079797, 41827545395, 41650213579, 41472073449,
  41293113222, 41113320074, 40932679955, 40751177305, 40568794703, 40385512344, 40201306400, 40016716091, 39831739713, 39646375534,
  39460621814, 39274538392, 39088152514, 38901369758, 38714188322, 38526602118, 38338613570, 38150220819, 37961421984, 37772215166,
  37582594057, 37392561108, 37202114358, 37011251825, 36819971508, 36628266862, 36436131257, 36243571735, 36050595423, 35857181710,
  35663323737, 35469038051, 35274317761, 35079165406, 34883602675, 34687593793, 34491131616, 34294218636, 34096862280, 33899050343,
  33700780395, 33502049968, 33302856584, 33103197723, 32903075940, 32702488685, 32501428205, 32299891844, 32097882190, 31895396554,
  31692442857, 31489007716, 31285072145, 31080644082, 30875720644, 30670392523, 30464485416, 30258079607, 30051172080, 29843759780,
  29635839608, 29427408423, 29218463040, 29009000230, 28799010814, 28588497377, 28377456547, 28165884903, 27953778974, 27741135238,
  27527943928, 27314207613, 27099922609, 26885085185, 26669691530, 26453731318, 26237207103, 26020114918, 25802450702, 25584210343,
  25365389662, 25145984410, 24925990267, 24705395914, 24484203819, 24262409439, 24040008150, 23816995247, 23593365943, 23369203139,
  23144575208, 22919300805, 22693389538, 22466821121, 22239590048, 22011706100, 21783148183, 21553910497, 21324082152, 21093561949,
  20862343700, 20630421122, 20397787770, 20164437081, 19930362370, 19695573926, 19460047579, 19223776198, 18986752459, 18748986908,
  18510453856, 18271145503, 18031072548, 17790208042, 17548601169, 17306205059, 17062991445, 16818951310, 16574075365, 16328354102,
  16081798618, 15834377989, 15586081920, 15336899856, 15086820902, 14835856355, 14583972186, 14331156522, 14077397157, 13822715816,
  13567083330, 13310434298, 13052809248, 12794181687, 12534514478, 12273833458, 12012078443, 11749284831, 11485378202, 11220379729,
  10954260591, 10686999934, 10418581817, 10148981932, 9878174766, 9606141383, 9332858108, 9058300399, 8782444484, 8505258003,
  8226736867, 7946825688, 7665492577, 7382703908, 7098423877, 6812614210, 6525235043, 6236242728, 5945591737, 5653232619,
  5359123801, 5063193279, 4765379097, 4465614047, 4163824403, 3859929239, 3553839854, 3245457361, 2934675809, 2621363627,
  2305379252, 1986559814, 1664714705, 1339619971, 1011001804, 678524843, 341761460, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 947 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 817 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117535641 118446770 1000000 tailC_130_1024 817 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 737659095741 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    737659095741 * 911129 ^ 300 ≤ 1 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 947, (runPrimalTours 947 130 1024 300 (gsInitList180 947)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 947) (b := 130) (epsP := 1024) (s_sub_b := 817) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117535641) (bp := 118446770) (p := 911129) (q := 1000000)
    (D := 1000000000) (A := 737659095741) (B := 1) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 947 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 778) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 947 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 777) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 947 170 44000 6 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 777) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 947 170 44000 20 c169_out = c170_out := by
  have ha0 : runPrimalTours 947 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 947 170 44000 20 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 947 170 44000 t c169_out) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 947 170 44000 14 6 c169_out).trans
        ((congrArg (runPrimalTours 947 170 44000 6) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 947 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 776) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 947 172 44000 1 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 775) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 947 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 947 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 281861107 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 947 W14_D_FIN W14_EPS_172 (runCone 947 w14OuterCone c172_out) = 281861107 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 281861107 D24 (44476179 * 44476179) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 947 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 947 947 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 947 947 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 947, (gsSchedUQ24_180 947 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 947 w14OuterStages = (runPrimalTours 947 172 W14_EPS_172 1 (runPrimalTours 947 171 W14_EPS_172 5 (runPrimalTours 947 170 W14_EPS_172 20 (runPrimalTours 947 169 W14_EPS_172 1 (runPrimalTours 947 130 W14_EPS_PRE 300 (gsInitList180 947)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 947 w14OuterStages = (runPrimalTours 947 172 44000 1 (runPrimalTours 947 171 44000 5 (runPrimalTours 947 170 44000 20 (runPrimalTours 947 169 44000 1 (runPrimalTours 947 130 1024 300 (gsInitList180 947)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 947, (runPrimalTours 947 169 44000 1 (runPrimalTours 947 130 1024 300 (gsInitList180 947))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 947, (runPrimalTours 947 170 44000 20 (runPrimalTours 947 169 44000 1 (runPrimalTours 947 130 1024 300 (gsInitList180 947)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h1 r hr
  have h3 : ∀ r ≤ 947, (runPrimalTours 947 171 44000 5 (runPrimalTours 947 170 44000 20 (runPrimalTours 947 169 44000 1 (runPrimalTours 947 130 1024 300 (gsInitList180 947))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 947 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 947) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 947) (le_refl 947)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 947) (le_refl 947)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 281861107 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 947 W14_D_FIN W14_EPS_172
            (runCone 947 w14OuterCone (gsSchedUQ24_180 947 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 947 W14_D_FIN W14_EPS_172 (runCone 947 w14OuterCone c172_out) := hmono_n
      _ = 281861107 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((281861107 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((44476179 * 44476179 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
