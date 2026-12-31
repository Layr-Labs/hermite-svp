import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 574` Hermite Multiplier (`gamma = 1635663 / 10000 = 163.566300`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x5 -> 170x3 -> 171x2 -> 172x21` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `171034260` (`gamma_exact = 163.566258 <= 163.566300`).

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
def W14_GAMMA_NUM : Nat := 1635663
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 5 W14_EPS_172
  , .primal 170 3 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 21 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨343, 172, W14_EPS_172⟩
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
[0, 1447333824, 2889615872, 4326846144, 5759024640, 7186151360, 8608226304, 10025249472, 11437220864, 12844140480,
  14246008320, 15642824384, 17034588672, 18421301184, 19802961920, 21179570880, 22551128064, 23917633472, 25279087104, 26635488960,
  27986839040, 29333137344, 30674383872, 32010578624, 33341721600, 34667812800, 35988852224, 37304839872, 38615775744, 39921659840,
  41222492160, 42518272704, 43809001472, 45094678464, 46375303680, 47650877120, 48921398784, 50186868672, 51447286784, 52702653120,
  53952967680, 55198230464, 56438441472, 57673600704, 58903708160, 60128763840, 61348767744, 62563719872, 63773620224, 64978468800,
  66178265600, 67373010624, 68562703872, 69747345344, 70926935040, 72101472960, 73270959104, 74435393472, 75594776064, 76749106880,
  77898385920, 79042613184, 80181788672, 81315912384, 82444984320, 83569004480, 84687972864, 85801889472, 86910754304, 88014567360,
  89113328640, 90207038144, 91295695872, 92379301824, 93457856000, 94531358400, 95599809024, 96663207872, 97721554944, 98774850240,
  99823093760, 100866285504, 101904425472, 102937513664, 103965550080, 104988534720, 106006467584, 107019348672, 108027177984, 109029955520,
  110027681280, 111020355264, 112007977472, 112990547904, 113968066560, 114940533440, 115907948544, 116870311872, 117827623424, 118779883200,
  119727091200, 120669247424, 121606351872, 122538404544, 123465405440, 124387354560, 125304251904, 126216097472, 127122891264, 128024633280,
  128921323520, 129812961984, 130699548672, 131581083584, 132457566720, 133328998080, 134195377664, 135056705472, 135912981504, 136764205760,
  137610378240, 138451498944, 139287567872, 140118585024, 140944550400, 141765464000, 142581325824, 143392135872, 144197894144, 144998600640,
  145794255360, 146584858304, 147370409472, 148150908864, 148926356480, 149696752320, 150462096384, 151222388672, 151977629184, 152727817920,
  153472954880, 154213040064, 154948073472, 155678055104, 156402984960, 157122863040, 157837689344, 158547463872, 159252186624, 159951857600,
  160646476800, 161336044224, 162020559872, 162700023744, 163374435840, 164043796160, 164708104704, 165367361472, 166021566464, 166670719680,
  167314821120, 167953870784, 168587868672, 169216814784, 169840709120, 170459551680, 171073342464, 171682081472, 172285768704, 172884404160,
  173477987840, 174066519744, 174649999872, 175228428224, 175801804800, 176370129600, 176933402624, 177491623872, 178044793344, 178592911040,
  179135976960, 179673991104, 180206953472, 180734864064, 181257722880, 181775529920, 182288285184, 182795988672, 183298640384, 183796240320,
  184288788480, 184776284864, 185258729472, 185736122304, 186208463360, 186675752640, 187137990144, 187595175872, 188047309824, 188494392000,
  188936422400, 189373401024, 189805327872, 190232202944, 190654026240, 191070797760, 191482517504, 191889185472, 192290801664, 192687366080,
  193078878720, 193465339584, 193846748672, 194223105984, 194594411520, 194960665280, 195321867264, 195678017472, 196029115904, 196375162560,
  196716157440, 197052100544, 197382991872, 197708831424, 198029619200, 198345355200, 198656039424, 198961671872, 199262252544, 199557781440,
  199848258560, 200133683904, 200414057472, 200689379264, 200959649280, 201224867520, 201485033984, 201740148672, 201990211584, 202235222720,
  202475182080, 202710089664, 202939945472, 203164749504, 203384501760, 203599202240, 203808850944, 204013447872, 204212993024, 204407486400,
  204596928000, 204781317824, 204960655872, 205134942144, 205304176640, 205468359360, 205627490304, 205781569472, 205930596864, 206074572480,
  206213496320, 206347368384, 206476188672, 206599957184, 206718673920, 206832338880, 206940952064, 207044513472, 207143023104, 207236480960,
  207324887040, 207408241344, 207486543872, 207559794624, 207627993600, 207691140800, 207749236224, 207802279872, 207850271744, 207893211840,
  207931100160, 207963936704, 207991721472, 208014454464, 208032135680, 208044765120, 208052342784, 208054868672, 208052342784, 208044765120,
  208032135680, 208014454464, 207991721472, 207963936704, 207931100160, 207893211840, 207850271744, 207802279872, 207749236224, 207691140800,
  207627993600, 207559794624, 207486543872, 207408241344, 207324887040, 207236480960, 207143023104, 207044513472, 206940952064, 206832338880,
  206718673920, 206599957184, 206476188672, 206347368384, 206213496320, 206074572480, 205930596864, 205781569472, 205627490304, 205468359360,
  205304176640, 205134942144, 204960655872, 204781317824, 204596928000, 204407486400, 204212993024, 204013447872, 203808850944, 203599202240,
  203384501760, 203164749504, 202939945472, 202710089664, 202475182080, 202235222720, 201990211584, 201740148672, 201485033984, 201224867520,
  200959649280, 200689379264, 200414057472, 200133683904, 199848258560, 199557781440, 199262252544, 198961671872, 198656039424, 198345355200,
  198029619200, 197708831424, 197382991872, 197052100544, 196716157440, 196375162560, 196029115904, 195678017472, 195321867264, 194960665280,
  194594411520, 194223105984, 193846748672, 193465339584, 193078878720, 192687366080, 192290801664, 191889185472, 191482517504, 191070797760,
  190654026240, 190232202944, 189805327872, 189373401024, 188936422400, 188494392000, 188047309824, 187595175872, 187137990144, 186675752640,
  186208463360, 185736122304, 185258729472, 184776284864, 184288788480, 183796240320, 183298640384, 182795988672, 182288285184, 181775529920,
  181257722880, 180734864064, 180206953472, 179673991104, 179135976960, 178592911040, 178044793344, 177491623872, 176933402624, 176370129600,
  175801804800, 175228428224, 174649999872, 174066519744, 173477987840, 172884404160, 172285768704, 171682081472, 171073342464, 170459551680,
  169840709120, 169216814784, 168587868672, 167953870784, 167314821120, 166670719680, 166021566464, 165367361472, 164708104704, 164043796160,
  163374435840, 162700023744, 162020559872, 161336044224, 160646476800, 159951857600, 159252186624, 158547463872, 157837689344, 157122863040,
  156402984960, 155678055104, 154948073472, 154213040064, 153472954880, 152727817920, 151977629184, 151222388672, 150462096384, 149696752320,
  148926356480, 148150908864, 147370409472, 146584858304, 145794255360, 144998600640, 144197894144, 143392135872, 142581325824, 141765464000,
  140944550400, 140118585024, 139287567872, 138451498944, 137610378240, 136764205760, 135912981504, 135056705472, 134195377664, 133328998080,
  132457566720, 131581083584, 130699548672, 129812961984, 128921323520, 128024633280, 127122891264, 126216097472, 125304251904, 124387354560,
  123465405440, 122538404544, 121606351872, 120669247424, 119727091200, 118779883200, 117827623424, 116870311872, 115907948544, 114940533440,
  113968066560, 112990547904, 112007977472, 111020355264, 110027681280, 109029955520, 108027177984, 107019348672, 106006467584, 104988534720,
  103965550080, 102937513664, 101904425472, 100866285504, 99823093760, 98774850240, 97721554944, 96663207872, 95599809024, 94531358400,
  93457856000, 92379301824, 91295695872, 90207038144, 89113328640, 88014567360, 86910754304, 85801889472, 84687972864, 83569004480,
  82444984320, 81315912384, 80181788672, 79042613184, 77898385920, 76749106880, 75594776064, 74435393472, 73270959104, 72101472960,
  70926935040, 69747345344, 68562703872, 67373010624, 66178265600, 64978468800, 63773620224, 62563719872, 61348767744, 60128763840,
  58903708160, 57673600704, 56438441472, 55198230464, 53952967680, 52702653120, 51447286784, 50186868672, 48921398784, 47650877120,
  46375303680, 45094678464, 43809001472, 42518272704, 41222492160, 39921659840, 38615775744, 37304839872, 35988852224, 34667812800,
  33341721600, 32010578624, 30674383872, 29333137344, 27986839040, 26635488960, 25279087104, 23917633472, 22551128064, 21179570880,
  19802961920, 18421301184, 17034588672, 15642824384, 14246008320, 12844140480, 11437220864, 10025249472, 8608226304, 7186151360,
  5759024640, 4326846144, 2889615872, 1447333824, 0]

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
[0, 207130708, 413541852, 619233436, 824205464, 1028457940, 1231990868, 1434804252, 1636898097, 1838272409,
  2038927192, 2238862452, 2438078195, 2636574427, 2834351154, 3031408383, 3227746120, 3423364373, 3618263148, 3812442453,
  4005902295, 4198642682, 4390663621, 4581965120, 4772547188, 4962409832, 5151553060, 5339976880, 5527681301, 5714666330,
  5900931976, 6086478246, 6271305148, 6455412690, 6638800880, 6821469725, 7003419232, 7184649408, 7365160260, 7544951794,
  7724024015, 7902376929, 8080010541, 8256924856, 8433119877, 8608595607, 8783352049, 8957389204, 9130707073, 9303305656,
  9475184953, 9646344961, 9816785676, 9986507095, 10155509211, 10323792018, 10491355507, 10658199667, 10824324487, 10989729953,
  11154416050, 11318382761, 11481630069, 11644157955, 11805966400, 11967055383, 12127424884, 12287074881, 12446005352, 12604216275,
  12761707628, 12918479388, 13074531533, 13229864041, 13384476889, 13538370055, 13691543518, 13843997256, 13995731249, 14146745478,
  14297039922, 14446614563, 14595469384, 14743604367, 14891019497, 15037714758, 15183690136, 15328945618, 15473481193, 15617296850,
  15760392579, 15902768372, 16044424222, 16185360123, 16325576071, 16465072063, 16603848097, 16741904172, 16879240290, 17015856454,
  17151752667, 17286928935, 17421385265, 17555121666, 17688138148, 17820434723, 17952011404, 18082868205, 18213005143, 18342422235,
  18471119501, 18599096961, 18726354637, 18852892552, 18978710730, 19103809198, 19228187982, 19351847111, 19474786614, 19597006522,
  19718506866, 19839287679, 19959348995, 20078690848, 20197313273, 20315216307, 20432399986, 20548864348, 20664609431, 20779635273,
  20893941913, 21007529391, 21120397747, 21232547020, 21343977250, 21454688477, 21564680741, 21673954082, 21782508539, 21890344151,
  21997460956, 22103858992, 22209538296, 22314498904, 22418740852, 22522264174, 22625068902, 22727155068, 22828522703, 22929171834,
  23029102488, 23128314690, 23226808461, 23324583823, 23421640792, 23517979384, 23613599611, 23708501482, 23802685004, 23896150178,
  23988897004, 24080925477, 24172235588, 24262827323, 24352700665, 24441855591, 24530292074, 24618010080, 24705009570, 24791290500,
  24876852819, 24961696468, 25045821384, 25129227493, 25211914716, 25293882965, 25375132142, 25455662142, 25535472848, 25614564134,
  25692935863, 25770587886, 25847520041, 25923732154, 25999224036, 26073995484, 26148046276, 26221376175, 26293984960, 26365872430,
  26437038399, 26507482700, 26577205180, 26646205702, 26714484150, 26782040419, 26848874418, 26914986071, 26980375316, 27045042104,
  27108986400, 27172208182, 27234707439, 27296484174, 27357538401, 27417870144, 27477479440, 27536366335, 27594530886, 27651973160,
  27708693232, 27764691187, 27819967119, 27874521130, 27928353330, 27981463837, 28033852775, 28085520276, 28136466478, 28186691526,
  28236195571, 28284978768, 28333041278, 28380383267, 28427004905, 28472906366, 28518087829, 28562549474, 28606291492, 28649314084,
  28691617454, 28733201807, 28774067348, 28814214283, 28853642818, 28892353159, 28930345512, 28967620086, 29004177089, 29040016726,
  29075139202, 29109544717, 29143233469, 29176205652, 29208461458, 29240001075, 29270824685, 29300932466, 29330324592, 29359001231,
  29386962545, 29414208690, 29440739816, 29466556069, 29491657588, 29516044505, 29539716941, 29562675011, 29584918818, 29606448458,
  29627264015, 29647365564, 29666753168, 29685426878, 29703386734, 29720632764, 29737164982, 29752983389, 29768087973, 29782478708,
  29796155552, 29809118447, 29821367318, 29832902074, 29843722606, 29853828787, 29863220471, 29871897493, 29879859666, 29887106783,
  29893638615, 29899454910, 29904555393, 29908939764, 29912607698, 29915558842, 29917792816, 29919309213, 29920107594, 29920187492,
  29919548406, 29918189802, 29916111111, 29913311727, 29909791005, 29905548261, 29900582768, 29894893754, 29888480403, 29881341849,
  29873477175, 29864885410, 29855565526, 29845516433, 29834736978, 29823225938, 29810982018, 29798003843, 29784289953, 29769838798,
  29754648726, 29738717976, 29722044667, 29704626782, 29686462151, 29667548430, 29647883064, 29627468177, 29606305936, 29584398389,
  29561747422, 29538354969, 29514222925, 29489353869, 29463749019, 29437410202, 29410339207, 29382537786, 29354007654, 29324750488,
  29294767929, 29264061579, 29232632957, 29200483592, 29167614974, 29134028555, 29099725750, 29064707936, 29028976404, 28992532455,
  28955377351, 28917512316, 28878938536, 28839657108, 28799669140, 28758975701, 28717577821, 28675476491, 28632672661, 28589167241,
  28544961102, 28500055020, 28454449785, 28408146146, 28361144810, 28313446443, 28265051669, 28215961744, 28166178442, 28115702128,
  28064533237, 28012672045, 27960118785, 27906873762, 27852937117, 27798308945, 27742990027, 27686980357, 27630279884, 27572888509,
  27514806082, 27456032406, 27396567234, 27336410399, 27275561549, 27214020282, 27151786141, 27088858755, 27025237557, 26960921925,
  26895911325, 26830205018, 26763802651, 26696703513, 26628906680, 26560411166, 26491215922, 26421319834, 26350721882, 26279420815,
  26207415314, 26134703988, 26061285373, 25987158104, 25912320565, 25836771060, 25760507814, 25683529231, 25605833505, 25527418339,
  25448281767, 25368421633, 25287835514, 25206521204, 25124476050, 25041697693, 24958183220, 24873929903, 24788934813, 24703194885,
  24616706953, 24529467691, 24441473600, 24352721065, 24263206316, 24172925423, 24081874305, 23990048662, 23897444198, 23804056223,
  23709879839, 23614909927, 23519141133, 23422567850, 23325184209, 23226984050, 23127960912, 23028108003, 22927418264, 22825884140,
  22723497657, 22620250386, 22516133399, 22411137215, 22305251747, 22198466225, 22090769152, 21982148110, 21872589693, 21762079350,
  21650601184, 21538137709, 21424669484, 21310174665, 21194628341, 21078000816, 20960897642, 20843326743, 20725274738, 20606722644,
  20487678402, 20368139132, 20248195528, 20127673291, 20006652706, 19885130762, 19763104405, 19640570541, 19517526031, 19393967694,
  19269892303, 19145290683, 19020165422, 18894513152, 18768330455, 18641613865, 18514359861, 18386558682, 18258212899, 18129318832,
  17999872755, 17869870860, 17739302825, 17608171209, 17476472048, 17344201286, 17211354815, 17077928460, 16943917977, 16809319051,
  16674120367, 16538324398, 16401926606, 16264922373, 16127306998, 15989075700, 15850311385, 15711082431, 15571207499, 15430696202,
  15289528261, 15147698176, 15005215734, 14862059847, 14718224721, 14573799473, 14428682911, 14282868854, 14136351026, 13989122990,
  13841178190, 13692509948, 13543128562, 13393009870, 13242146750, 13090531885, 12938175831, 12785052908, 12631155325, 12476493791,
  12321041368, 12164847249, 12007864575, 11850065090, 11691439789, 11531979395, 11371674411, 11210535947, 11048533091, 10885655563,
  10721892821, 10557233986, 10391690368, 10225227954, 10057834888, 9889498981, 9720241975, 9550034719, 9378811831, 9206613860,
  9033414332, 8859176133, 8683925123, 8507601140, 8330239610, 8151766136, 7972201920, 7791518170, 7609694063, 7426713690,
  7242552777, 7057185846, 6870594001, 6682753607, 6493640164, 6303229948, 6111490649, 5918418229, 5723957358, 5528076207,
  5330741218, 5131916657, 4931564329, 4729644454, 4526113478, 4320925975, 4114032606, 3905391924, 3694932067, 3482591235,
  3268302400, 3051992041, 2833579468, 2612976255, 2390083841, 2164796666, 1936983635, 1706503784, 1473195009, 1236867726,
  997299413, 754218410, 507292938, 256102532, 0]

private def eVec130 : List Nat :=
[0, 7756296, 15491756, 23206190, 30899414, 38571240, 46221485, 53849965, 61456499, 69040904,
  76603002, 84142614, 91659563, 99153672, 106624767, 114072674, 121497219, 128898233, 136275544, 143628984,
  150958384, 158263579, 165544402, 172800690, 180032280, 187239010, 194420719, 201577248, 208708439, 215814135,
  222894179, 229948419, 236976700, 243978870, 250954778, 257904275, 264827212, 271723441, 278592818, 285435197,
  292250434, 299038387, 305798914, 312531877, 319237135, 325914552, 332563990, 339185316, 345778394, 352343093,
  358879280, 365386825, 371865600, 378315475, 384736326, 391128025, 397490448, 403823474, 410126979, 416400842,
  422644945, 428859169, 435043397, 441197514, 447321403, 453414953, 459478052, 465510587, 471512450, 477483533,
  483423727, 489332929, 495211032, 501057934, 506873533, 512657729, 518410421, 524131511, 529820904, 535478503,
  541104215, 546697945, 552259604, 557789100, 563286344, 568751249, 574183728, 579583696, 584951070, 590285767,
  595587705, 600856806, 606092989, 611296178, 616466297, 621603271, 626707027, 631777493, 636814598, 641818271,
  646788446, 651725055, 656628032, 661497314, 666332836, 671134537, 675902356, 680636235, 685336115, 690001939,
  694633652, 699231199, 703794529, 708323587, 712818326, 717278694, 721704644, 726096130, 730453105, 734775525,
  739063347, 743316530, 747535032, 751718814, 755867838, 759982067, 764061464, 768105996, 772115628, 776090328,
  780030064, 783934808, 787804530, 791639202, 795438797, 799203291, 802932659, 806626878, 810285925, 813909781,
  817498424, 821051837, 824570002, 828052902, 831500522, 834912847, 838289865, 841631563, 844937930, 848208955,
  851444631, 854644949, 857809902, 860939484, 864033691, 867092518, 870115963, 873104023, 876056699, 878973990,
  881855897, 884702423, 887513570, 890289343, 893029747, 895734787, 898404472, 901038807, 903637803, 906201470,
  908729816, 911222856, 913680599, 916103061, 918490256, 920842198, 923158903, 925440389, 927686673, 929897774,
  932073711, 934214505, 936320176, 938390747, 940426240, 942426680, 944392089, 946322495, 948217923, 950078403,
  951903963, 953694637, 955450457, 957171459, 958857678, 960509154, 962125924, 963708031, 965255516, 966768423,
  968246797, 969690685, 971100134, 972475194, 973815914, 975122346, 976394544, 977632561, 978836452, 980006275,
  981142085, 982243943, 983311908, 984346041, 985346404, 986313059, 987246071, 988145506, 989011428, 989843906,
  990643006, 991408798, 992141353, 992840739, 993507030, 994140297, 994740614, 995308054, 995842694, 996344608,
  996813873, 997250567, 997654767, 998026552, 998366001, 998673195, 998948215, 999191142, 999402057, 999581045,
  999728188, 999843570, 999927275, 999979390, 1000000000, 999989191, 999947049, 999873663, 999769120, 999633508,
  999466916, 999269434, 999041151, 998782158, 998492545, 998172403, 997821823, 997440899, 997029721, 996588382,
  996116976, 995615596, 995084336, 994523289, 993932550, 993312214, 992662375, 991983129, 991274572, 990536799,
  989769906, 988973989, 988149146, 987295473, 986413066, 985502024, 984562444, 983594422, 982598058, 981573449,
  980520693, 979439888, 978331134, 977194528, 976030170, 974838158, 973618591, 972371569, 971097190, 969795554,
  968466761, 967110910, 965728100, 964318431, 962882003, 961418915, 959929268, 958413161, 956870695, 955301968,
  953707081, 952086134, 950439228, 948766461, 947067933, 945343746, 943593998, 941818790, 940018222, 938192393,
  936341403, 934465353, 932564341, 930638468, 928687833, 926712535, 924712675, 922688441, 920640021, 918567601,
  916471365, 914351496, 912208177, 910041587, 907851906, 905639312, 903403980, 901146086, 898865802, 896563302,
  894238756, 891892334, 889524204, 887134534, 884723487, 882291230, 879837926, 877363735, 874868820, 872353338,
  869817449, 867261310, 864685076, 862088902, 859472941, 856837345, 854182266, 851507854, 848814256, 846101621,
  843370095, 840619823, 837850950, 835063619, 832257971, 829434148, 826592290, 823732534, 820855019, 817959882,
  815047257, 812117280, 809170084, 806205801, 803224563, 800226500, 797211742, 794180418, 791132653, 788068576,
  784988311, 781891983, 778779716, 775651632, 772507852, 769348499, 766173690, 762983546, 759778184, 756557721,
  753322274, 750071958, 746806886, 743527174, 740232932, 736924273, 733601309, 730264148, 726912900, 723547674,
  720168577, 716775715, 713369195, 709949122, 706515600, 703068732, 699608621, 696135369, 692649077, 689149845,
  685637773, 682112959, 678575502, 675025500, 671463047, 667888240, 664301175, 660701945, 657090645, 653467366,
  649832201, 646185241, 642526578, 638856301, 635174500, 631481262, 627776677, 624060832, 620333812, 616595705,
  612846594, 609086566, 605315704, 601534091, 597741810, 593938943, 590125571, 586301776, 582467638, 578623235,
  574768647, 570903953, 567029229, 563144554, 559250004, 555345654, 551431581, 547507858, 543574561, 539631762,
  535679535, 531717953, 527747087, 523767008, 519777789, 515779499, 511781209, 507782919, 503784629, 499786339,
  495788049, 491789759, 487791469, 483793179, 479794889, 475796599, 471798309, 467800019, 463801729, 459803439,
  455805149, 451806859, 447808569, 443810279, 439811989, 435813699, 431815409, 427817119, 423818829, 419820539,
  415822249, 411823959, 407825669, 403827379, 399829089, 395830799, 391832509, 387834219, 383835929, 379837639,
  375839349, 371841059, 367842769, 363844479, 359846189, 355847899, 351849608, 347851317, 343853026, 339854735,
  335856444, 331858153, 327859862, 323861571, 319863280, 315864989, 311866698, 307868407, 303870116, 299871825,
  295873534, 291875243, 287876952, 283878661, 279880370, 275882079, 271883788, 267885497, 263887206, 259888915,
  255890624, 251892333, 247894042, 243895751, 239897460, 235899169, 231900878, 227902587, 223904296, 219906005,
  215907714, 211909423, 207911132, 203912841, 199914550, 195916259, 191917968, 187919677, 183921386, 179923095,
  175924804, 171926513, 167928222, 163929931, 159931640, 155933349, 151935058, 147936767, 143938476, 139940185,
  135941894, 131943603, 127945312, 123947021, 119948730, 115950439, 111952148, 107953857, 103955566, 99957275,
  95958984, 91960693, 87962402, 83964111, 79965820, 75967529, 71969238, 67970947, 63972656, 59974365,
  55976074, 51977783, 47979492, 43981201, 39982910, 35984619, 31986328, 27988037, 23989746, 19991455,
  15993164, 11994873, 7996582, 3998291, 0]

private def u130 : List Nat :=
[0, 207130709, 413541853, 619233437, 824205465, 1028457941, 1231990869, 1434804253, 1636898098, 1838272410,
  2038927193, 2238862453, 2438078196, 2636574428, 2834351155, 3031408384, 3227746121, 3423364374, 3618263149, 3812442454,
  4005902296, 4198642683, 4390663622, 4581965121, 4772547189, 4962409833, 5151553061, 5339976881, 5527681302, 5714666331,
  5900931977, 6086478247, 6271305149, 6455412691, 6638800881, 6821469726, 7003419233, 7184649409, 7365160261, 7544951795,
  7724024016, 7902376930, 8080010542, 8256924857, 8433119878, 8608595608, 8783352050, 8957389206, 9130707075, 9303305658,
  9475184955, 9646344963, 9816785678, 9986507097, 10155509213, 10323792020, 10491355509, 10658199669, 10824324489, 10989729955,
  11154416052, 11318382763, 11481630071, 11644157957, 11805966402, 11967055385, 12127424886, 12287074883, 12446005354, 12604216277,
  12761707630, 12918479390, 13074531535, 13229864043, 13384476891, 13538370057, 13691543520, 13843997258, 13995731251, 14146745480,
  14297039924, 14446614565, 14595469386, 14743604369, 14891019499, 15037714760, 15183690138, 15328945620, 15473481195, 15617296852,
  15760392581, 15902768374, 16044424224, 16185360125, 16325576073, 16465072065, 16603848099, 16741904174, 16879240292, 17015856456,
  17151752669, 17286928937, 17421385267, 17555121668, 17688138150, 17820434726, 17952011407, 18082868208, 18213005146, 18342422238,
  18471119504, 18599096964, 18726354640, 18852892555, 18978710733, 19103809201, 19228187985, 19351847114, 19474786617, 19597006525,
  19718506869, 19839287682, 19959348998, 20078690851, 20197313276, 20315216310, 20432399989, 20548864351, 20664609434, 20779635276,
  20893941916, 21007529394, 21120397750, 21232547023, 21343977253, 21454688480, 21564680744, 21673954085, 21782508542, 21890344154,
  21997460959, 22103858995, 22209538299, 22314498907, 22418740855, 22522264177, 22625068905, 22727155071, 22828522706, 22929171837,
  23029102491, 23128314693, 23226808464, 23324583826, 23421640795, 23517979387, 23613599614, 23708501485, 23802685007, 23896150181,
  23988897007, 24080925480, 24172235591, 24262827326, 24352700668, 24441855594, 24530292077, 24618010083, 24705009573, 24791290503,
  24876852822, 24961696471, 25045821387, 25129227496, 25211914719, 25293882968, 25375132145, 25455662145, 25535472851, 25614564137,
  25692935866, 25770587889, 25847520044, 25923732157, 25999224039, 26073995487, 26148046279, 26221376178, 26293984963, 26365872433,
  26437038402, 26507482703, 26577205183, 26646205705, 26714484153, 26782040422, 26848874421, 26914986074, 26980375319, 27045042107,
  27108986403, 27172208185, 27234707442, 27296484177, 27357538404, 27417870147, 27477479443, 27536366338, 27594530889, 27651973163,
  27708693235, 27764691190, 27819967122, 27874521133, 27928353333, 27981463840, 28033852778, 28085520279, 28136466481, 28186691529,
  28236195574, 28284978771, 28333041281, 28380383270, 28427004908, 28472906369, 28518087832, 28562549477, 28606291495, 28649314087,
  28691617457, 28733201810, 28774067351, 28814214286, 28853642821, 28892353162, 28930345515, 28967620089, 29004177092, 29040016729,
  29075139205, 29109544720, 29143233472, 29176205655, 29208461461, 29240001078, 29270824688, 29300932469, 29330324595, 29359001234,
  29386962548, 29414208693, 29440739819, 29466556072, 29491657591, 29516044508, 29539716944, 29562675014, 29584918821, 29606448461,
  29627264018, 29647365567, 29666753171, 29685426881, 29703386737, 29720632767, 29737164985, 29752983392, 29768087976, 29782478711,
  29796155555, 29809118450, 29821367321, 29832902077, 29843722609, 29853828790, 29863220474, 29871897496, 29879859669, 29887106786,
  29893638618, 29899454913, 29904555396, 29908939767, 29912607701, 29915558845, 29917792819, 29919309216, 29920107597, 29920187495,
  29919548409, 29918189805, 29916111114, 29913311730, 29909791008, 29905548264, 29900582771, 29894893757, 29888480406, 29881341852,
  29873477178, 29864885413, 29855565529, 29845516436, 29834736981, 29823225941, 29810982021, 29798003846, 29784289956, 29769838801,
  29754648729, 29738717979, 29722044670, 29704626785, 29686462154, 29667548433, 29647883067, 29627468180, 29606305939, 29584398392,
  29561747425, 29538354972, 29514222928, 29489353872, 29463749022, 29437410205, 29410339210, 29382537789, 29354007657, 29324750491,
  29294767932, 29264061582, 29232632960, 29200483595, 29167614977, 29134028558, 29099725753, 29064707939, 29028976407, 28992532458,
  28955377354, 28917512319, 28878938539, 28839657111, 28799669143, 28758975704, 28717577824, 28675476494, 28632672664, 28589167244,
  28544961105, 28500055023, 28454449788, 28408146149, 28361144813, 28313446446, 28265051672, 28215961747, 28166178445, 28115702131,
  28064533240, 28012672048, 27960118788, 27906873765, 27852937120, 27798308948, 27742990030, 27686980360, 27630279887, 27572888512,
  27514806085, 27456032409, 27396567237, 27336410402, 27275561552, 27214020285, 27151786144, 27088858758, 27025237560, 26960921928,
  26895911328, 26830205021, 26763802654, 26696703516, 26628906683, 26560411169, 26491215925, 26421319837, 26350721885, 26279420818,
  26207415317, 26134703991, 26061285376, 25987158107, 25912320568, 25836771063, 25760507817, 25683529234, 25605833508, 25527418342,
  25448281770, 25368421636, 25287835517, 25206521207, 25124476053, 25041697696, 24958183222, 24873929905, 24788934815, 24703194887,
  24616706955, 24529467693, 24441473602, 24352721067, 24263206318, 24172925425, 24081874307, 23990048664, 23897444200, 23804056225,
  23709879841, 23614909929, 23519141135, 23422567852, 23325184211, 23226984052, 23127960914, 23028108005, 22927418266, 22825884142,
  22723497659, 22620250388, 22516133401, 22411137217, 22305251749, 22198466227, 22090769154, 21982148112, 21872589695, 21762079352,
  21650601186, 21538137711, 21424669486, 21310174667, 21194628343, 21078000818, 20960897644, 20843326745, 20725274740, 20606722646,
  20487678404, 20368139134, 20248195530, 20127673293, 20006652708, 19885130764, 19763104407, 19640570543, 19517526033, 19393967696,
  19269892305, 19145290685, 19020165424, 18894513154, 18768330457, 18641613867, 18514359863, 18386558684, 18258212901, 18129318834,
  17999872757, 17869870862, 17739302827, 17608171211, 17476472050, 17344201288, 17211354817, 17077928462, 16943917979, 16809319053,
  16674120369, 16538324400, 16401926608, 16264922375, 16127307000, 15989075702, 15850311387, 15711082433, 15571207501, 15430696204,
  15289528263, 15147698177, 15005215735, 14862059848, 14718224722, 14573799474, 14428682912, 14282868855, 14136351027, 13989122991,
  13841178191, 13692509949, 13543128563, 13393009871, 13242146751, 13090531886, 12938175832, 12785052909, 12631155326, 12476493792,
  12321041369, 12164847250, 12007864576, 11850065091, 11691439790, 11531979396, 11371674412, 11210535948, 11048533092, 10885655564,
  10721892822, 10557233987, 10391690369, 10225227955, 10057834889, 9889498982, 9720241976, 9550034720, 9378811832, 9206613861,
  9033414333, 8859176134, 8683925124, 8507601141, 8330239611, 8151766137, 7972201921, 7791518171, 7609694064, 7426713691,
  7242552778, 7057185847, 6870594002, 6682753608, 6493640165, 6303229949, 6111490650, 5918418230, 5723957359, 5528076208,
  5330741219, 5131916658, 4931564330, 4729644455, 4526113479, 4320925976, 4114032607, 3905391925, 3694932068, 3482591236,
  3268302401, 3051992042, 2833579469, 2612976256, 2390083842, 2164796667, 1936983636, 1706503785, 1473195010, 1236867727,
  997299414, 754218411, 507292939, 256102533, 0]

private def c169_out : List Nat :=
[0, 178496691, 356375734, 533637048, 710280553, 886306169, 1061713817, 1236503419, 1410674897, 1584228175,
  1757163177, 1929479828, 2101178053, 2272257778, 2442718930, 2612561435, 2781785220, 2950390212, 3118376340, 3285743531,
  3452491713, 3618620814, 3784130762, 3949021486, 4113292913, 4276944971, 4439977588, 4602390691, 4764184206, 4925358060,
  5085912179, 5245846488, 5405160911, 5563855372, 5721929794, 5879384099, 6036218207, 6192432039, 6348025512, 6502998543,
  6657351049, 6811082943, 6964194137, 7116684542, 7268554067, 7419802618, 7570430100, 7720436415, 7869821463, 8018585141,
  8166727344, 8314247964, 8461146889, 8607424005, 8753079194, 8898112334, 9042523300, 9186311963, 9329478190, 9472021842,
  9613942777, 9755240848, 9895915902, 10035967781, 10175396320, 10314201349, 10452382691, 10589940161, 10726873567, 10863182709,
  10998867377, 11133927373, 11268362511, 11402172618, 11535357531, 11667917098, 11799851176, 11931159631, 12061842339, 12191899184,
  12321330061, 12450134872, 12578313528, 12705865948, 12832792061, 12959091803, 13084765117, 13209811955, 13334232276, 13458026047,
  13581193242, 13703733842, 13825647834, 13946935213, 14067595981, 14187630146, 14307037724, 14425818737, 14543973211, 14661501179,
  14778402681, 14894677760, 15010326466, 15125348854, 15239744983, 15353514918, 15466658729, 15579176489, 15691068277, 15802334176,
  15912974273, 16022988660, 16132377432, 16241140688, 16349278530, 16456791065, 16563678404, 16669940659, 16775577947, 16880590386,
  16984978097, 17088741204, 17191879833, 17294394114, 17396284177, 17497550156, 17598192185, 17698210401, 17797604942, 17896375948,
  17994523561, 18092047922, 18188949175, 18285227464, 18380882933, 18475915729, 18570325997, 18664113883, 18757279533, 18849823094,
  18941744712, 19033044533, 19123722702, 19213779364, 19303214664, 19392028744, 19480221746, 19567793812, 19654745081, 19741075691,
  19826785781, 19911875495, 19996344974, 20080194356, 20163423776, 20246033367, 20328023258, 20409393576, 20490144444, 20570275983,
  20649788312, 20728681545, 20806955792, 20884611158, 20961647744, 21038065645, 21113864953, 21189045753, 21263608126, 21337552147,
  21410877886, 21483585406, 21555674765, 21627146014, 21697999199, 21768234359, 21837851528, 21906850732, 21975231989, 22042995310,
  22110140698, 22176668148, 22242577647, 22307869172, 22372542691, 22436598163, 22500035539, 22562854759, 22625055753, 22686638440,
  22747602730, 22807948522, 22867675702, 22926784145, 22985273715, 23043144262, 23100395624, 23157027625, 23213040076, 23268432774,
  23323205501, 23377358024, 23430890096, 23483801452, 23536091811, 23587760876, 23638808331, 23689233842, 23739037057, 23788217603,
  23836775088, 23884709099, 23932019201, 23978704937, 24024765825, 24070201359, 24115011008, 24159194213, 24202750388, 24245678917,
  24287979154, 24329650421, 24370692006, 24411103163, 24450883106, 24490031012, 24528546015, 24566427205, 24603673624, 24640284263,
  24676258060, 24711593894, 24746290580, 24780346863, 24813761412, 24846532810, 24878659545, 24910139996, 24940972407, 24971158308,
  25000699573, 25029598227, 25057855724, 25085473499, 25112452942, 25138795450, 25164502400, 25189575149, 25214015036, 25237823355,
  25261001405, 25283550468, 25305471805, 25326766658, 25347436223, 25367481651, 25386904126, 25405704868, 25423884967, 25441445468,
  25458387506, 25474712168, 25490420551, 25505513874, 25519993136, 25533859288, 25547113291, 25559756143, 25571788765, 25583212058,
  25594026902, 25604234159, 25613834669, 25622829283, 25631218832, 25639004096, 25646185835, 25652764820, 25658741801, 25664117570,
  25668892836, 25673068191, 25676644271, 25679621690, 25682001597, 25683784101, 25684969786, 25685559214, 25685552928, 25684951446,
  25683755267, 25681964868, 25679580702, 25676603167, 25673032674, 25668869610, 25664114341, 25658767209, 25652828535, 25646298578,
  25639177613, 25631465890, 25623163635, 25614271052, 25604788281, 25594715477, 25584052771, 25572800269, 25560958051, 25548526173,
  25535504665, 25521893531, 25507692709, 25492902151, 25477521783, 25461551503, 25444991184, 25427840669, 25410100294, 25391770796,
  25372851837, 25353343136, 25333244294, 25312554882, 25291274531, 25269402750, 25246939017, 25223883338, 25200235123, 25175993748,
  25151158554, 25125728850, 25099703909, 25073082969, 25045865333, 25018050165, 24989636593, 24960623706, 24931010661, 24900796467,
  24869980094, 24838560581, 24806536813, 24773907973, 24740672971, 24706830556, 24672379432, 24637318255, 24601645634, 24565360250,
  24528460609, 24490945166, 24452812322, 24414060424, 24374687894, 24334692963, 24294073803, 24252828523, 24210955372, 24168452437,
  24125317430, 24081548316, 24037142914, 23992098838, 23946413869, 23900085443, 23853111223, 23805488443, 23757214481, 23708286559,
  23658701792, 23608457218, 23557549748, 23505976160, 23453733141, 23400817256, 23347224946, 23292952531, 23237996162, 23182351989,
  23126015857, 23068983447, 23011250265, 22952811634, 22893662677, 22833798309, 22773213219, 22711901857, 22649858413, 22587076866,
  22523550803, 22459273485, 22394237813, 22328436294, 22261861002, 22194503531, 22126354941, 22057405717, 21987645623, 21917063645,
  21845647871, 21773385331, 21700261807, 21626261545, 21551366900, 21475557800, 21398810082, 21321672823, 21244205862, 21166436445,
  21088270150, 21009705175, 20930735432, 20851363345, 20771587055, 20691404681, 20610814324, 20529809676, 20448393188, 20366562899,
  20284316828, 20201652972, 20118564787, 20035045643, 19951102582, 19866742731, 19781945479, 19696703967, 19611034742, 19524930913,
  19438395019, 19351448749, 19264056328, 19176210612, 19087914093, 18999174198, 18909978722, 18820325235, 18730211269, 18639634346,
  18548591946, 18457086624, 18365115830, 18272671811, 18179751911, 18086358718, 17992489543, 17898152307, 17803333627, 17708014517,
  17612202915, 17515895938, 17419184278, 17321893632, 17224104284, 17125813218, 17027017379, 16927713668, 16827898944, 16727570022,
  16626723673, 16525350718, 16423453742, 16321029373, 16218074190, 16114584722, 16010557447, 15905982598, 15800862745, 15695194202,
  15588973239, 15482196045, 15374852294, 15266944540, 15158468816, 15049421061, 14939797163, 14829592943, 14718804152, 14607426470,
  14495448578, 14382872944, 14269695025, 14155910197, 14041513755, 13926500912, 13810954569, 13694943099, 13578285157, 13460990351,
  13343038395, 13224423783, 13105156296, 12985214840, 12864593615, 12743381731, 12621477989, 12498876201, 12375570084, 12251553193,
  12126818965, 12001360715, 11875188732, 11748278846, 11620623926, 11492216648, 11363067558, 11233150967, 11102459075, 10971002581,
  10838754536, 10705764124, 10571984475, 10437387322, 10301963648, 10165704164, 10028599362, 9890660339, 9751856171, 9612176563,
  9471610960, 9330148468, 9187800382, 9044532674, 8900333471, 8755190567, 8609125687, 8462109662, 8314077091, 8165068502,
  8015057402, 7864006654, 7711942095, 7558803541, 7404626391, 7249336223, 7092954211, 6935451534, 6776807338, 6617005682,
  6456022258, 6293831553, 6130414631, 5965747817, 5799806569, 5632567115, 5463997095, 5294092420, 5122797702, 4950081052,
  4775908844, 4600245274, 4423052068, 4244289362, 4063913508, 3881878978, 3698136321, 3512643964, 3325329903, 3136132182,
  2944983593, 2751810410, 2556531707, 2359058783, 2159292751, 1957127660, 1752431939, 1545064025, 1334861048, 1121632400,
  905154127, 685152421, 461291921, 233144999, 0]

private def c170_out : List Nat :=
[0, 174086621, 347571251, 520453881, 692734503, 864413109, 1035489691, 1205964241, 1375836751, 1545107213,
  1713775619, 1881841960, 2049306228, 2216168414, 2382428508, 2548086501, 2713142382, 2877596141, 3041447766, 3204697246,
  3367344568, 3529389719, 3690832685, 3851673451, 4011912000, 4171548316, 4330582381, 4489014176, 4646843680, 4804070871,
  4960695726, 5116718221, 5272138329, 5426956022, 5581171271, 5734784044, 5887794308, 6040202027, 6192007164, 6343209679,
  6493809530, 6643806672, 6793201058, 6941992638, 7090181359, 7237767166, 7384750000, 7531129798, 7676906495, 7822080022,
  7966650307, 8110617272, 8253980837, 8396740917, 8538897422, 8680450258, 8821399326, 8961744521, 9101485734, 9240622849,
  9379155745, 9517084294, 9654408361, 9791127804, 9927242474, 10062752213, 10197656855, 10331956224, 10465650154, 10598738489,
  10731221083, 10863097803, 10994368525, 11125033133, 11255091520, 11384543587, 11513389243, 11641628405, 11769260998, 11896286955,
  12022706215, 12148518726, 12273724443, 12398323327, 12522315347, 12645700478, 12768478701, 12890650005, 13012214384, 13133171838,
  13253522373, 13373266001, 13492402741, 13610932617, 13728855659, 13846171902, 13962881385, 14078984154, 14194480258, 14309369752,
  14423652695, 14537329149, 14650399182, 14762862865, 14874720273, 14985971485, 15096616584, 15206655657, 15316088793, 15424916085,
  15533137631, 15640753529, 15747763882, 15854168794, 15959968375, 16065162735, 16169751987, 16273736245, 16377115626, 16479890248,
  16582060232, 16683625700, 16784586777, 16884943587, 16984696256, 17083844912, 17182389684, 17280330701, 17377668094, 17474401993,
  17570532529, 17666059833, 17760984038, 17855305275, 17949023676, 18042139372, 18134652494, 18226563173, 18317871538, 18408577718,
  18498681842, 18588184037, 18677084429, 18765383142, 18853080299, 18940176021, 19026670427, 19112563636, 19197855766, 19282546938,
  19366637272, 19450126884, 19533015886, 19615304388, 19696992497, 19778080315, 19858567940, 19938455471, 20017743001, 20096430618,
  20174518407, 20252006448, 20328894815, 20405183577, 20480872799, 20555962539, 20630452851, 20704343783, 20777635376, 20850327666,
  20922420682, 20993914446, 21064808975, 21135104280, 21204800365, 21273897226, 21342394853, 21410293226, 21477592317, 21544292091,
  21610392504, 21675893503, 21740795026, 21805097000, 21868799344, 21931901967, 21994404767, 22056307632, 22117610440, 22178313058,
  22238415341, 22297917131, 22356818259, 22415118543, 22472817789, 22529915788, 22586412318, 22642307144, 22697600015, 22752290665,
  22806378814, 22859864164, 22912746402, 22965025197, 23016700201, 23067771047, 23118237350, 23168098704, 23217354685, 23266004846,
  23314048720, 23361485816, 23408315621, 23454537596, 23500151177, 23545155774, 23589550768, 23633335511, 23676509326, 23719071503,
  23761021299, 23802357935, 23843080597, 23883188430, 23922680537, 23961555979, 23999813768, 24037452866, 24074472183, 24110870569,
  24146646811, 24181799627, 24216327661, 24250229470, 24283503517, 24316148158, 24348161615, 24379545319, 24410300684, 24440429466,
  24469933572, 24498814342, 24527073098, 24554711117, 24581729684, 24608130065, 24633913508, 24659081242, 24683634452, 24707574330,
  24730902050, 24753618767, 24775725618, 24797223694, 24818114041, 24838397740, 24858075908, 24877149534, 24895619561, 24913487023,
  24930752908, 24947418214, 24963484059, 24978951346, 24993820928, 25008093670, 25021770475, 25034852168, 25047339556, 25059233426,
  25070534546, 25081243664, 25091361540, 25100888914, 25109826475, 25118174894, 25125934852, 25133107011, 25139692075, 25145690666,
  25151103290, 25155930496, 25160172815, 25163831306, 25166905998, 25169397391, 25171305965, 25172632180, 25173376473, 25173539262,
  25173120943, 25172121890, 25170542421, 25168382869, 25165643543, 25162324731, 25158426699, 25153949691, 25148893891, 25143259499,
  25137046690, 25130255617, 25122886409, 25114939135, 25106413878, 25097310696, 25087629624, 25077370672, 25066533826, 25055119047,
  25043126270, 25030555365, 25017406216, 25003678681, 24989372593, 24974487758, 24959023954, 24942981448, 24926360909, 24909161934,
  24891384179, 24873027183, 24854090456, 24834573567, 24814475965, 24793797067, 24772536817, 24750694566, 24728269631, 24705261297,
  24681668814, 24657491399, 24632728234, 24607378566, 24581441504, 24554916121, 24527801452, 24500096599, 24471800520, 24442912132,
  24413430422, 24383354223, 24352682666, 24321414610, 24289548755, 24257083755, 24224018219, 24190350707, 24156079852, 24121204114,
  24085721902, 24049631572, 24012931425, 23975619839, 23937695001, 23899155039, 23859998020, 23820222150, 23779825475, 23738805667,
  23697160650, 23654888205, 23611985907, 23568451497, 23524282376, 23479476169, 23434030075, 23387941436, 23341207440, 23293825168,
  23245791625, 23197103690, 23147758111, 23097751543, 23047080522, 22995741461, 22943730652, 22891044220, 22837678288, 22783628676,
  22728891042, 22673460871, 22617333464, 22560503925, 22502967151, 22444717814, 22385750348, 22326058929, 22265637524, 22204479711,
  22142578741, 22079927510, 22016518522, 21952343849, 21887395088, 21821663304, 21755138990, 21687811923, 21619671105, 21550704647,
  21480899607, 21410241802, 21338715523, 21266303180, 21192984770, 21118736223, 21044099875, 20969073986, 20893718395, 20818060348,
  20742005424, 20665551820, 20588693447, 20511432730, 20433767810, 20355696807, 20277217820, 20198324542, 20119019424, 20039300505,
  19959165804, 19878613319, 19797636504, 19716228730, 19634397039, 19552148558, 19469462676, 19386332534, 19302774679, 19218782220,
  19134357696, 19049522796, 18964241745, 18878507399, 18792322250, 18705693725, 18618609619, 18531067502, 18443064906, 18354599353,
  18265668323, 18176274371, 18086414947, 17996082298, 17905273768, 17813991945, 17722234141, 17630008275, 17537300966, 17444093226,
  17350392995, 17256197388, 17161597099, 17066417824, 16970739846, 16874560150, 16777875681, 16680683340, 16582979986, 16484762434,
  16386027455, 16286765871, 16186980265, 16086667266, 15985823453, 15884445356, 15782529451, 15680065973, 15577057490, 15473500317,
  15369390725, 15264724901, 15159492520, 15053696137, 14947331783, 14840395399, 14732882872, 14624790022, 14516112601, 14406846289,
  14296979767, 14186515503, 14075448954, 13963775496, 13851490424, 13738588951, 13625153979, 13511253879, 13396707308, 13281523872,
  13165683286, 13049180045, 12932023929, 12814193844, 12695683989, 12576583476, 12456791104, 12336300686, 12215105939, 12093200418,
  11970577560, 11847230680, 11723170067, 11598371551, 11472828002, 11346532095, 11219494375, 11091689154, 10963108632, 10833763508,
  10703626834, 10572747792, 10441079513, 10308593730, 10175281427, 10041133314, 9906139882, 9770312229, 9633619431, 9496051193,
  9357596960, 9218245838, 9078009123, 8936852785, 8794764952, 8651733418, 8507779908, 8362875254, 8216954053, 8070056835,
  7922157105, 7773217727, 7623264538, 7472237354, 7320171574, 7166992776, 7012722134, 6857330827, 6700798002, 6543107717,
  6384235664, 6224156329, 6062850778, 5900295335, 5736465457, 5571337373, 5404878724, 5237085419, 5067902072, 4897296792,
  4725235955, 4551683755, 4376601920, 4199950585, 4021686102, 3841762942, 3660131655, 3476750668, 3291547977, 3104461626,
  2915424407, 2724362594, 2531195261, 2335833707, 2138179046, 1938125326, 1735540975, 1530284432, 1322192826, 1111075548,
  896708646, 678818310, 457069180, 231033628, 0]

private def c171_out : List Nat :=
[0, 172755788, 344914570, 516476350, 687441134, 857808927, 1027579733, 1196753558, 1365330405, 1533310278,
  1700693182, 1867479119, 2033668092, 2199260103, 2364255154, 2528653245, 2692454378, 2855658551, 3018265763, 3180276012,
  3341689295, 3502505608, 3662724946, 3822347302, 3981372669, 4139801038, 4297632399, 4454866740, 4611504048, 4767544308,
  4922987504, 5077833618, 5232082629, 5385734516, 5538789254, 5691246817, 5843107177, 5994370303, 6145036162, 6295104718,
  6444575933, 6593449765, 6741726170, 6889405100, 7036486505, 7182970332, 7328856522, 7474145015, 7618835746, 7762928647,
  7906423644, 8049320660, 8191619613, 8333320416, 8474422978, 8614927202, 8754832985, 8894140220, 9032848792, 9170958580,
  9308469456, 9445381286, 9581693927, 9717407229, 9852521033, 9987035170, 10120949480, 10254263813, 10386978030, 10519092003,
  10650605612, 10781518747, 10911831305, 11041543191, 11170654318, 11299164606, 11427073983, 11554382385, 11681089754, 11807196040,
  11932701199, 12057605195, 12181907997, 12305609581, 12428709930, 12551209032, 12673106882, 12794403480, 12915098832, 13035192949,
  13154685849, 13273577555, 13391868095, 13509557503, 13626645817, 13743133079, 13859019338, 13974304644, 14088989054, 14203072628,
  14316555430, 14429437528, 14541718994, 14653399903, 14764480333, 14874960367, 14984840090, 15094119591, 15202798962, 15310878298,
  15418357695, 15525237252, 15631517075, 15737197267, 15842277935, 15946759188, 16050641137, 16153923894, 16256607573, 16358692290,
  16460178162, 16561065307, 16661353845, 16761043896, 16860135582, 16958629024, 17056524346, 17153821671, 17250521122, 17346622823,
  17442126898, 17537033471, 17631342665, 17725054603, 17818169408, 17910687202, 18002608107, 18093932243, 18184659730, 18274790686,
  18364325228, 18453263472, 18541605531, 18629351518, 18716501543, 18803055715, 18889014143, 18974376940, 19059144215, 19143316075,
  19226892623, 19309873959, 19392260180, 19474051379, 19555247645, 19635849066, 19715855726, 19795267704, 19874085074, 19952307906,
  20029936265, 20106970211, 20183409798, 20259255075, 20334506086, 20409162868, 20483225453, 20556693867, 20629568130, 20701848254,
  20773534246, 20844626107, 20915123832, 20985027407, 21054336812, 21123052018, 21191172987, 21258699675, 21325632028, 21391969983,
  21457713468, 21522862402, 21587416694, 21651376244, 21714740942, 21777510665, 21839685283, 21901264654, 21962248623, 22022637024,
  22082429679, 22141626398, 22200226977, 22258231200, 22315638837, 22372449643, 22428663360, 22484279714, 22539298417, 22593719163,
  22647541632, 22700765485, 22753390367, 22805415904, 22856841703, 22907667352, 22957892420, 23007516454, 23056538980, 23104959502,
  23152777501, 23199992432, 23246603726, 23292610787, 23338012991, 23382809687, 23427000192, 23470583793, 23513559743, 23555927261,
  23597685528, 23638833687, 23679370840, 23719296045, 23758608313, 23797306606, 23835389833, 23872856844, 23909706428, 23945937305,
  23981548120, 24016537435, 24050903717, 24084645327, 24117760494, 24150250624, 24182117105, 24213361305, 24243984936, 24273989858,
  24303377368, 24332148745, 24360305225, 24387848052, 24414778450, 24441097626, 24466806768, 24491907021, 24516399537, 24540285451,
  24563565878, 24586241916, 24608314618, 24629784992, 24650654082, 24670922966, 24690592597, 24709663881, 24728137815, 24746015352,
  24763297452, 24779985198, 24796079456, 24811581046, 24826490798, 24840809580, 24854538184, 24867677383, 24880227930, 24892190561,
  24903565992, 24914354949, 24924558140, 24934176223, 24943209837, 24951659633, 24959526240, 24966810332, 24973512500, 24979633221,
  24985173015, 24990132382, 24994512350, 24998312921, 25001534567, 25004177740, 25006242871, 25007730370, 25008640626, 25008974009,
  25008730866, 25007911489, 25006516183, 25004545232, 25001998898, 24998877422, 24995181022, 24990909857, 24986064102, 24980643909,
  24974649406, 24968080699, 24960937832, 24953220865, 24944929834, 24936064751, 24926625603, 24916612354, 24906024943, 24894863283,
  24883127223, 24870816626, 24857931330, 24844471146, 24830435860, 24815825231, 24800639502, 24784879318, 24768544257, 24751633956,
  24734147936, 24716085689, 24697446767, 24678230601, 24658436591, 24638064663, 24617114150, 24595584353, 24573474541, 24550783950,
  24527511780, 24503657199, 24479219439, 24454197595, 24428590726, 24402397854, 24375618067, 24348250309, 24320293484, 24291746566,
  24262608377, 24232878034, 24202554384, 24171636115, 24140121872, 24108010252, 24075299805, 24041989155, 24008076752, 23973560995,
  23938440232, 23902712756, 23866376936, 23829430951, 23791872923, 23753700912, 23714913117, 23675507576, 23635481958, 23594834181,
  23553562021, 23511663049, 23469135002, 23425975278, 23382181498, 23337750860, 23292680704, 23246968217, 23200610478, 23153604493,
  23105947142, 23057635173, 23008665244, 22959033893, 22908737536, 22857772469, 22806134823, 22753820725, 22700826002, 22647146319,
  22592777170, 22537713865, 22481951518, 22425485039, 22368309112, 22310418186, 22251806454, 22192467898, 22132396115, 22071584378,
  22010025606, 21947712327, 21884636641, 21820790174, 21756164024, 21690748721, 21624534081, 21557509152, 21489662093, 21420980017,
  21351448804, 21281052815, 21209774541, 21137594075, 21064487464, 20990994784, 20917114303, 20842844281, 20768244557, 20693342377,
  20618043319, 20542345581, 20466243074, 20389738224, 20312829171, 20235514034, 20157790914, 20079653502, 20001104250, 19922141198,
  19842762363, 19762965744, 19682744796, 19602092888, 19521017064, 19439524450, 19357594434, 19275220159, 19192418171, 19109181579,
  19025512921, 18941433888, 18856908704, 18771930225, 18686500943, 18600628285, 18514300046, 18427513796, 18340267067, 18252557381,
  18164382218, 18075744132, 17986640575, 17897063793, 17807011130, 17716485174, 17625483236, 17534013237, 17442061794, 17349609921,
  17256665556, 17163225816, 17069381393, 16974957984, 16880035873, 16784612044, 16688683441, 16592246967, 16495299480, 16397837795,
  16299858683, 16201352965, 16102323225, 16002766092, 15902678146, 15802055915, 15700895876, 15599188264, 15496935647, 15394134340,
  15290780614, 15186870657, 15082394142, 14977353625, 14871745138, 14765564620, 14658807959, 14551470975, 14443549421, 14335038976,
  14225928320, 14116219923, 14005909240, 13894991649, 13783462444, 13671316838, 13558637732, 13445493499, 13331702794, 13217275225,
  13102190506, 12986443131, 12870042881, 12752968662, 12635214674, 12516870027, 12397833522, 12278098971, 12157660091, 12036510437,
  11914643446, 11792052432, 11668747686, 11544705036, 11419917353, 11294377312, 11168095459, 11041046105, 10913221450, 10784632192,
  10655251384, 10525128209, 10394215796, 10262485880, 10129929443, 9996537196, 9862299631, 9727227845, 9591290913, 9454478541,
  9316780175, 9178184919, 9038704070, 8898303598, 8756971631, 8614695964, 8471498321, 8327349533, 8182184199, 8036042847,
  7888898984, 7740715473, 7591518151, 7441246833, 7289936919, 7137513988, 6983999212, 6829363772, 6673586813, 6516652394,
  6358536207, 6199212739, 6038663054, 5876863477, 5713789465, 5549417248, 5383714465, 5216677027, 5048249546, 4878400132,
  4707095161, 4534298827, 4359972858, 4184077389, 4006568772, 3827401479, 3646526058, 3463900937, 3279454113, 3093123628,
  2904842276, 2714536329, 2522124863, 2327519176, 2130620381, 1931322527, 1729494043, 1524993366, 1317657626, 1107296215,
  893685179, 676550710, 455557447, 230277762, 0]

private def c172_m0 : List Nat :=
[0, 171037718, 341484337, 511339881, 680604373, 849277836, 1017360291, 1184851760, 1351752264, 1518061822,
  1683780454, 1848908178, 2013445012, 2177390972, 2340746074, 2503510333, 2665683763, 2827266376, 2988258183, 3148659194,
  3308469418, 3467688862, 3626317532, 3784355431, 3941802563, 4098658927, 4254924523, 4410599348, 4565683396, 4720176661,
  4874079133, 5027390801, 5180111650, 5332241665, 5483780826, 5634729112, 5785086499, 5934852959, 6084028462, 6232612974,
  6380606458, 6528008874, 6674820178, 6821040323, 6966669257, 7111706924, 7256153265, 7400008215, 7543271706, 7685943664,
  7828024010, 7969512660, 8110409524, 8250714507, 8390427507, 8529548416, 8668077119, 8806013495, 8943357413, 9080108735,
  9216267315, 9351832997, 9486805634, 9621185088, 9754971228, 9888163933, 10020763092, 10152768605, 10284180380, 10414998332,
  10545222384, 10674852466, 10803888515, 10932330476, 11060178301, 11187431947, 11314091379, 11440156568, 11565627492, 11690504135,
  11814786487, 11938474542, 12061568303, 12184067776, 12305972973, 12427283912, 12548000616, 12668123113, 12787651435, 12906585622,
  13024925717, 13142671768, 13259823826, 13376381948, 13492346195, 13607716631, 13722493324, 13836676345, 13950265771, 14063261679,
  14175664153, 14287473277, 14398689140, 14509311833, 14619341450, 14728778089, 14837621850, 14945872834, 15053531146, 15160596893,
  15267070185, 15372951133, 15478239850, 15582936450, 15687041049, 15790553763, 15893474712, 15995804016, 16097541795, 16198688172,
  16299243269, 16399207210, 16498580119, 16597362120, 16695553338, 16793153898, 16890163925, 16986583545, 17082412881, 17177652059,
  17272301202, 17366360434, 17459829877, 17552709653, 17644999883, 17736700686, 17827812181, 17918334486, 18008267715, 18097611983,
  18186367401, 18274534080, 18362112128, 18449101650, 18535502753, 18621315547, 18706540138, 18791176629, 18875225120, 18958685707,
  19041558483, 19123843537, 19205540953, 19286650815, 19367173202, 19447108189, 19526455845, 19605216235, 19683389418, 19760975449,
  19837974377, 19914386245, 19990211091, 20065448947, 20140099839, 20214163787, 20287640804, 20360530897, 20432834066, 20504550306,
  20575679605, 20646221942, 20716177291, 20785545616, 20854326872, 20922521008, 20990127964, 21057147669, 21123580045, 21189425003,
  21254682446, 21319352266, 21383434345, 21446928554, 21509834755, 21572152799, 21633882524, 21695023756, 21755576311, 21815539990,
  21874914583, 21933699866, 21991895602, 22049501539, 22106517412, 22162942939, 22218777825, 22274021758, 22328674410, 22382735435,
  22436204471, 22489081137, 22541365034, 22593055744, 22644152828, 22694655827, 22744564262, 22793877630, 22842595405, 22890717037,
  22938241951, 22985169545, 23031499191, 23077230232, 23122361980, 23166893717, 23210824693, 23254154121, 23296881180, 23339005008,
  23380524704, 23421439323, 23461747875, 23501449319, 23540542562, 23579026454, 23616899783, 23654161269, 23690809558, 23726843214,
  23762260707, 23797060402, 23831240533, 23864802467, 23897747555, 23930077128, 23961792499, 23992895323, 24023387403, 24053269982,
  24082544285, 24111211496, 24139272805, 24166729385, 24193582391, 24219832960, 24245482186, 24270531171, 24294980998, 24318832734,
  24342087427, 24364746081, 24386809656, 24408279147, 24429155585, 24449439875, 24469132877, 24488235541, 24506748773, 24524673488,
  24542010722, 24558761297, 24574925987, 24590505578, 24605500895, 24619912685, 24633741678, 24646988585, 24659654099, 24671738894,
  24683243654, 24694169046, 24704515687, 24714284175, 24723475119, 24732089110, 24740126781, 24747588684, 24754475257, 24760786981,
  24766524318, 24771688255, 24776278760, 24780296267, 24783741190, 24786613924, 24788914843, 24790644300, 24791802628, 24792390139,
  24792407091, 24791853754, 24790730377, 24789037188, 24786774394, 24783942180, 24780540673, 24776570014, 24772030322, 24766921693,
  24761244202, 24754997861, 24748182699, 24740798721, 24732845909, 24724324219, 24715233586, 24705573918, 24695345100, 24684546951,
  24673179306, 24661241975, 24648734741, 24635657362, 24622009568, 24607791575, 24593003993, 24577646375, 24561718333, 24545219362,
  24528148929, 24510506561, 24492291665, 24473503617, 24454142315, 24434207070, 24413697160, 24392611832, 24370950298, 24348711738,
  24325895297, 24302500186, 24278525478, 24253970212, 24228833389, 24203114077, 24176811201, 24149923646, 24122450366, 24094390164,
  24065742136, 24036505111, 24006677761, 23976258713, 23945246547, 23913639797, 23881437070, 23848636801, 23815237374, 23781237122,
  23746634323, 23711427332, 23675614315, 23639193379, 23602162572, 23564520080, 23526263929, 23487391777, 23447901531, 23407790955,
  23367057612, 23325699228, 23283713193, 23241097118, 23197848195, 23153963755, 23109440978, 23064276938, 23018468634, 22972012941,
  22924906603, 22877146275, 22828728492, 22779649666, 22729906094, 22679493904, 22628409224, 22576647882, 22524205545, 22471077710,
  22417259692, 22362746610, 22307533380, 22251614694, 22194985010, 22137638531, 22079569252, 22020770783, 21961236413, 21900959078,
  21839931326, 21778145279, 21715592589, 21652264380, 21588151214, 21523242941, 21457528648, 21390996539, 21323633776, 21255426297,
  21186358527, 21116413033, 21045569997, 20973805578, 20901656795, 20829121942, 20756199288, 20682887093, 20609245196, 20535300843,
  20460959613, 20386219703, 20311075024, 20235528001, 20159576775, 20083219466, 20006454173, 19929274589, 19851683165, 19773677940,
  19695256933, 19616418142, 19537155021, 19457460941, 19377342944, 19296808157, 19215835969, 19134419521, 19052575360, 18970296595,
  18887585765, 18804464559, 18720897202, 18636876550, 18552405095, 18467490264, 18382119852, 18296291429, 18210002527, 18123250668,
  18036033332, 17948353074, 17860207344, 17771588389, 17682493553, 17592925424, 17502881314, 17412369142, 17321375527, 17229881481,
  17137894944, 17045413031, 16952526436, 16859060855, 16765096571, 16670630569, 16575659794, 16480181147, 16384191487, 16287687629,
  16190666344, 16093118454, 15995046542, 15896447237, 15797317118, 15697652715, 15597450504, 15496700719, 15395405930, 15293562451,
  15191166553, 15088214423, 14984695736, 14880613047, 14775962387, 14670739697, 14564940864, 14458561708, 14351597981, 14244045363,
  14135892535, 14027141965, 13917789110, 13807829346, 13697257968, 13586070189, 13474348910, 13362162504, 13249329627, 13135859885,
  13021732993, 12906943446, 12791501024, 12675384633, 12558588472, 12441201653, 12323122975, 12204346251, 12084865198, 11964673371,
  11843764207, 11722131021, 11599784102, 11476699280, 11352869425, 11228287212, 11102963186, 10976871659, 10850004831, 10722373401,
  10593950421, 10464785073, 10334830488, 10204058399, 10072459790, 9940025371, 9806745633, 9672631674, 9537652570, 9401798026,
  9265057487, 9127420059, 8988897038, 8849454394, 8709080255, 8567762415, 8425522599, 8282331639, 8138124132, 7992940607,
  7846754571, 7699528887, 7551289392, 7401975902, 7251623816, 7100158712, 6947601764, 6793924151, 6639105020, 6483128429,
  6325970070, 6167604429, 6008012572, 5847170823, 5685054639, 5521640249, 5356895294, 5190815683, 5023346030, 4854454444,
  4684107301, 4512268795, 4338900654, 4163963012, 3987412223, 3809202757, 3629285164, 3447617871, 3264128874, 3078756217,
  2891432692, 2702084573, 2510630934, 2316983074, 2121042107, 1922702081, 1721831424, 1518288574, 1311910662, 1102507078,
  889853870, 673677228, 453641792, 229319934, 0]

private def c172_out : List Nat :=
[0, 171034367, 341477648, 511329866, 680591044, 849261205, 1017340371, 1184828563, 1351725802, 1518032108,
  1683747500, 1848871997, 2013405616, 2177348375, 2340700289, 2503461372, 2665631639, 2827211102, 2988199772, 3148597659,
  3308404772, 3467621119, 3626246704, 3784281532, 3941725606, 4098578926, 4254841491, 4410513298, 4565594343, 4720084618,
  4873984114, 5027292819, 5180010720, 5332137800, 5483674040, 5634619419, 5784973912, 5934737493, 6083910130, 6232491791,
  6380482438, 6527882031, 6674690527, 6820907878, 6966534032, 7111568934, 7256012524, 7399864738, 7543125507, 7685794757,
  7827872410, 7969358381, 8110252581, 8250554915, 8390265280, 8529383569, 8667909667, 8805843452, 8943184794, 9079933556,
  9216089591, 9351652743, 9486622865, 9620999818, 9754783473, 9887973708, 10020570412, 10152573485, 10283982834, 10414798376,
  10545020033, 10674647735, 10803681420, 10932121032, 11059966523, 11187217851, 11313874980, 11439937882, 11565406534, 11690280920,
  11814561030, 11938246859, 12061338409, 12183835687, 12305738705, 12427047480, 12547762036, 12667882400, 12787408605, 12906340690,
  13024678698, 13142422678, 13259572681, 13376128764, 13492090987, 13607459414, 13722234114, 13836415158, 13950002622, 14062996585,
  14175397128, 14287204337, 14398418301, 14509039111, 14619066861, 14728501648, 14837343572, 14945592736, 15053249243, 15160313200,
  15266784718, 15372663908, 15477950883, 15582645756, 15686748643, 15790259662, 15893178931, 15995506571, 16097242702, 16198387446,
  16298940926, 16398903265, 16498274588, 16597055018, 16695244681, 16792843702, 16889852206, 16986270317, 17082098161, 17177335862,
  17271983544, 17366041330, 17459509342, 17552387703, 17644676533, 17736375952, 17827486079, 17918007030, 18007938922, 18097281868,
  18186035980, 18274201368, 18361778140, 18448766402, 18535166260, 18620977824, 18706201200, 18790836492, 18874883799, 18958343217,
  19041214840, 19123498755, 19205195048, 19286303802, 19366825097, 19446759006, 19526105600, 19604864943, 19683037094, 19760622108,
  19837620034, 19914030915, 19989854789, 20065091688, 20139741639, 20213804660, 20287280765, 20360169961, 20432472248, 20504187621,
  20575316067, 20645857567, 20715812093, 20785179610, 20853960073, 20922153431, 20989759623, 21056778579, 21123210221, 21189054460,
  21254311198, 21318980328, 21383061731, 21446555279, 21509460833, 21571778245, 21633507352, 21694647981, 21755199947, 21815163051,
  21874537084, 21933321821, 21991517025, 22049122445, 22106137814, 22162562852, 22218397263, 22273640735, 22328292940, 22382353533,
  22435822151, 22488698413, 22540981920, 22592672254, 22643768976, 22694271627, 22744179727, 22793492774, 22842210242, 22890331581,
  22937856215, 22984783544, 23031112938, 23076843741, 23121975265, 23166506792, 23210437570, 23253766815, 23296493703, 23338617375,
  23380136928, 23421051418, 23461359853, 23501061194, 23540154347, 23578638163, 23616511429, 23653772865, 23690421118, 23726454751,
  23761872234, 23796671932, 23830852079, 23864414043, 23897359173, 23929688800, 23961404239, 23992507143, 24022999316, 24052882000,
  24082156421, 24110823763, 24138885215, 24166341951, 24193195125, 24219445874, 24245095292, 24270144480, 24294594523, 24318446487,
  24341701419, 24364360324, 24386424162, 24407893928, 24428770652, 24449055239, 24468748549, 24487851533, 24506365097, 24524290155,
  24541627743, 24558378682, 24574543748, 24590123726, 24605119440, 24619531638, 24633361050, 24646608387, 24659274341, 24671359586,
  24682864807, 24693790671, 24704137794, 24713906774, 24723098221, 24731712725, 24739750919, 24747213355, 24754100471, 24760412748,
  24766150648, 24771315158, 24775906245, 24779924344, 24783369869, 24786243215, 24788544755, 24790274842, 24791433810, 24792021971,
  24792039581, 24791486911, 24790364211, 24788671708, 24786409610, 24783578100, 24780177306, 24776207369, 24771668408, 24766560519,
  24760883777, 24754638194, 24747823799, 24740440597, 24732488568, 24723967671, 24714877839, 24705218980, 24694990980, 24684193657,
  24672826847, 24660890359, 24648383976, 24635307456, 24621660530, 24607443412, 24592656713, 24577299986, 24561372843, 24544874779,
  24527805261, 24510163816, 24491949850, 24473162740, 24453802384, 24433868092, 24413359143, 24392274783, 24370614225, 24348376648,
  24325561198, 24302167085, 24278193383, 24253639130, 24228503327, 24202785043, 24176483201, 24149596687, 24122124455, 24094065308,
  24065418343, 24036182388, 24006356115, 23975938150, 23944927074, 23913321421, 23881119798, 23848320639, 23814922329, 23780923200,
  23746321531, 23711115676, 23675303802, 23638884016, 23601854365, 23564213035, 23525958053, 23487087076, 23447598011, 23407488623,
  23366756474, 23325399290, 23283414461, 23240799598, 23197551893, 23153668677, 23109147130, 23063984326, 23018177264, 22971722819,
  22924617735, 22876858667, 22828442149, 22779364595, 22729622300, 22679211393, 22628128001, 22576367953, 22523926916, 22470800387,
  22416983680, 22362471914, 22307260006, 22251342647, 22194714296, 22137369155, 22079301219, 22020504099, 21960971083, 21900695107,
  21839668719, 21777884042, 21715332726, 21652005897, 21587894116, 21522987233, 21457274335, 21390743625, 21323382267, 21255176197,
  21186109841, 21116165766, 21045324154, 20973561165, 20901413811, 20828880387, 20755959163, 20682648398, 20609007930, 20535065006,
  20460725205, 20385986724, 20310843474, 20235297880, 20159348083, 20082992203, 20006228339, 19929050184, 19851460189, 19773456394,
  19695036816, 19616199454, 19536937763, 19457245112, 19377128545, 19296595188, 19215624429, 19134209410, 19052366679, 18970089343,
  18887379942, 18804260166, 18720694239, 18636675017, 18552204991, 18467291590, 18381922608, 18296095615, 18209808142, 18123057712,
  18035841806, 17948162977, 17860018677, 17771401152, 17682307746, 17592741047, 17502698366, 17412187624, 17321195438, 17229702821,
  17137717713, 17045237230, 16952352064, 16858887912, 16764925057, 16670460485, 16575491139, 16480013922, 16384025692, 16287523264,
  16190503408, 16092956947, 15994886464, 15896288588, 15797159898, 15697496924, 15597296142, 15496547787, 15395254427, 15293412377,
  15191017908, 15088067208, 14984549950, 14880468690, 14775819459, 14670598198, 14564800794, 14458423067, 14351460770, 14243909581,
  14135758182, 14027009041, 13917657615, 13807699280, 13697129331, 13585942982, 13474223133, 13362038157, 13249206709, 13135738396,
  13021612934, 12906824816, 12791383823, 12675268861, 12558474130, 12441088740, 12323011492, 12204236198, 12084756574, 11964566177,
  11843658442, 11722026685, 11599681195, 11476597802, 11352769376, 11228188592, 11102865996, 10976775898, 10849910499, 10722280498,
  10593858947, 10464695028, 10334741872, 10203971212, 10072374032, 9939941042, 9806662734, 9672550205, 9537572530, 9401719415,
  9264980305, 9127344306, 8988822714, 8849381499, 8709008789, 8567692379, 8425453993, 8282264462, 8138058385, 7992876290,
  7846691683, 7699467429, 7551229363, 7401917302, 7251566645, 7100102970, 6947547451, 6793871267, 6639053565, 6483078403,
  6325921473, 6167557262, 6007966834, 5847126514, 5685011759, 5521598799, 5356855273, 5190777092, 5023308868, 4854418711,
  4684072997, 4512235920, 4338869208, 4163932996, 3987383636, 3809175600, 3629259436, 3447593572, 3264106005, 3078734777,
  2891412681, 2702065991, 2510613781, 2316967350, 2121027812, 1922689215, 1721819987, 1518278567, 1311902084, 1102499930,
  889848151, 673672939, 453638933, 229318505, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 574 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 444 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 99796980 100570600 1000000 tailC_130_1024 444 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 297935115779 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    297935115779 * 773620 ^ 100 ≤ 3 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 574, (runPrimalTours 574 130 1024 100 (gsInitList180 574)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 574) (b := 130) (epsP := 1024) (s_sub_b := 444) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 99796980) (bp := 100570600) (p := 773620) (q := 1000000)
    (D := 1000000000) (A := 297935115779) (B := 3) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 574 169 44000 5 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 405) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 574 170 44000 3 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 404) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 574 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 403) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 574 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 402) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 574 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 402) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 574 172 44000 21 c171_out = c172_out := by
  have ha0 : runPrimalTours 574 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 574 172 44000 21 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 574 172 44000 t c171_out) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 574 172 44000 14 7 c171_out).trans
        ((congrArg (runPrimalTours 574 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 574 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 574 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 171034260 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 574 W14_D_FIN W14_EPS_172 (runCone 574 w14OuterCone c172_out) = 171034260 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 171034260 D24 (1635663 * 1635663) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 574 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 574 574 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 574 574 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 574, (gsSchedUQ24_180 574 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 574 w14OuterStages = (runPrimalTours 574 172 W14_EPS_172 21 (runPrimalTours 574 171 W14_EPS_172 2 (runPrimalTours 574 170 W14_EPS_172 3 (runPrimalTours 574 169 W14_EPS_172 5 (runPrimalTours 574 130 W14_EPS_PRE 100 (gsInitList180 574)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 574 w14OuterStages = (runPrimalTours 574 172 44000 21 (runPrimalTours 574 171 44000 2 (runPrimalTours 574 170 44000 3 (runPrimalTours 574 169 44000 5 (runPrimalTours 574 130 1024 100 (gsInitList180 574)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 574, (runPrimalTours 574 169 44000 5 (runPrimalTours 574 130 1024 100 (gsInitList180 574))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  have h2 : ∀ r ≤ 574, (runPrimalTours 574 170 44000 3 (runPrimalTours 574 169 44000 5 (runPrimalTours 574 130 1024 100 (gsInitList180 574)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  have h3 : ∀ r ≤ 574, (runPrimalTours 574 171 44000 2 (runPrimalTours 574 170 44000 3 (runPrimalTours 574 169 44000 5 (runPrimalTours 574 130 1024 100 (gsInitList180 574))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 574 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 574) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 574) (le_refl 574)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 574) (le_refl 574)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 171034260 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 574 W14_D_FIN W14_EPS_172
            (runCone 574 w14OuterCone (gsSchedUQ24_180 574 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 574 W14_D_FIN W14_EPS_172 (runCone 574 w14OuterCone c172_out) := hmono_n
      _ = 171034260 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((171034260 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1635663 * 1635663 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
