import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 967` Hermite Multiplier (`gamma = 53304880 / 10000 = 5330.488000`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x1 -> 170x19 -> 171x7` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `287937227` (`gamma_exact = 5330.487980 <= 5330.488000`).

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
def W14_GAMMA_NUM : Nat := 53304880
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 19 W14_EPS_172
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
[0, 2440007808, 4874963840, 7304868096, 9729720576, 12149521280, 14564270208, 16973967360, 19378612736, 21778206336,
  24172748160, 26562238208, 28946676480, 31326062976, 33700397696, 36069680640, 38433911808, 40793091200, 43147218816, 45496294656,
  47840318720, 50179291008, 52513211520, 54842080256, 57165897216, 59484662400, 61798375808, 64107037440, 66410647296, 68709205376,
  71002711680, 73291166208, 75574568960, 77852919936, 80126219136, 82394466560, 84657662208, 86915806080, 89168898176, 91416938496,
  93659927040, 95897863808, 98130748800, 100358582016, 102581363456, 104799093120, 107011771008, 109219397120, 111421971456, 113619494016,
  115811964800, 117999383808, 120181751040, 122359066496, 124531330176, 126698542080, 128860702208, 131017810560, 133169867136, 135316871936,
  137458824960, 139595726208, 141727575680, 143854373376, 145976119296, 148092813440, 150204455808, 152311046400, 154412585216, 156509072256,
  158600507520, 160686891008, 162768222720, 164844502656, 166915730816, 168981907200, 171043031808, 173099104640, 175150125696, 177196094976,
  179237012480, 181272878208, 183303692160, 185329454336, 187350164736, 189365823360, 191376430208, 193381985280, 195382488576, 197377940096,
  199368339840, 201353687808, 203333984000, 205309228416, 207279421056, 209244561920, 211204651008, 213159688320, 215109673856, 217054607616,
  218994489600, 220929319808, 222859098240, 224783824896, 226703499776, 228618122880, 230527694208, 232432213760, 234331681536, 236226097536,
  238115461760, 239999774208, 241879034880, 243753243776, 245622400896, 247486506240, 249345559808, 251199561600, 253048511616, 254892409856,
  256731256320, 258565051008, 260393793920, 262217485056, 264036124416, 265849712000, 267658247808, 269461731840, 271260164096, 273053544576,
  274841873280, 276625150208, 278403375360, 280176548736, 281944670336, 283707740160, 285465758208, 287218724480, 288966638976, 290709501696,
  292447312640, 294180071808, 295907779200, 297630434816, 299348038656, 301060590720, 302768091008, 304470539520, 306167936256, 307860281216,
  309547574400, 311229815808, 312907005440, 314579143296, 316246229376, 317908263680, 319565246208, 321217176960, 322864055936, 324505883136,
  326142658560, 327774382208, 329401054080, 331022674176, 332639242496, 334250759040, 335857223808, 337458636800, 339054998016, 340646307456,
  342232565120, 343813771008, 345389925120, 346961027456, 348527078016, 350088076800, 351644023808, 353194919040, 354740762496, 356281554176,
  357817294080, 359347982208, 360873618560, 362394203136, 363909735936, 365420216960, 366925646208, 368426023680, 369921349376, 371411623296,
  372896845440, 374377015808, 375852134400, 377322201216, 378787216256, 380247179520, 381702091008, 383151950720, 384596758656, 386036514816,
  387471219200, 388900871808, 390325472640, 391745021696, 393159518976, 394568964480, 395973358208, 397372700160, 398766990336, 400156228736,
  401540415360, 402919550208, 404293633280, 405662664576, 407026644096, 408385571840, 409739447808, 411088272000, 412432044416, 413770765056,
  415104433920, 416433051008, 417756616320, 419075129856, 420388591616, 421697001600, 423000359808, 424298666240, 425591920896, 426880123776,
  428163274880, 429441374208, 430714421760, 431982417536, 433245361536, 434503253760, 435756094208, 437003882880, 438246619776, 439484304896,
  440716938240, 441944519808, 443167049600, 444384527616, 445596953856, 446804328320, 448006651008, 449203921920, 450396141056, 451583308416,
  452765424000, 453942487808, 455114499840, 456281460096, 457443368576, 458600225280, 459752030208, 460898783360, 462040484736, 463177134336,
  464308732160, 465435278208, 466556772480, 467673214976, 468784605696, 469890944640, 470992231808, 472088467200, 473179650816, 474265782656,
  475346862720, 476422891008, 477493867520, 478559792256, 479620665216, 480676486400, 481727255808, 482772973440, 483813639296, 484849253376,
  485879815680, 486905326208, 487925784960, 488941191936, 489951547136, 490956850560, 491957102208, 492952302080, 493942450176, 494927546496,
  495907591040, 496882583808, 497852524800, 498817414016, 499777251456, 500732037120, 501681771008, 502626453120, 503566083456, 504500662016,
  505430188800, 506354663808, 507274087040, 508188458496, 509097778176, 510002046080, 510901262208, 511795426560, 512684539136, 513568599936,
  514447608960, 515321566208, 516190471680, 517054325376, 517913127296, 518766877440, 519615575808, 520459222400, 521297817216, 522131360256,
  522959851520, 523783291008, 524601678720, 525415014656, 526223298816, 527026531200, 527824711808, 528617840640, 529405917696, 530188942976,
  530966916480, 531739838208, 532507708160, 533270526336, 534028292736, 534781007360, 535528670208, 536271281280, 537008840576, 537741348096,
  538468803840, 539191207808, 539908560000, 540620860416, 541328109056, 542030305920, 542727451008, 543419544320, 544106585856, 544788575616,
  545465513600, 546137399808, 546804234240, 547466016896, 548122747776, 548774426880, 549421054208, 550062629760, 550699153536, 551330625536,
  551957045760, 552578414208, 553194730880, 553805995776, 554412208896, 555013370240, 555609479808, 556200537600, 556786543616, 557367497856,
  557943400320, 558514251008, 559080049920, 559640797056, 560196492416, 560747136000, 561292727808, 561833267840, 562368756096, 562899192576,
  563424577280, 563944910208, 564460191360, 564970420736, 565475598336, 565975724160, 566470798208, 566960820480, 567445790976, 567925709696,
  568400576640, 568870391808, 569335155200, 569794866816, 570249526656, 570699134720, 571143691008, 571583195520, 572017648256, 572447049216,
  572871398400, 573290695808, 573704941440, 574114135296, 574518277376, 574917367680, 575311406208, 575700392960, 576084327936, 576463211136,
  576837042560, 577205822208, 577569550080, 577928226176, 578281850496, 578630423040, 578973943808, 579312412800, 579645830016, 579974195456,
  580297509120, 580615771008, 580928981120, 581237139456, 581540246016, 581838300800, 582131303808, 582419255040, 582702154496, 582980002176,
  583252798080, 583520542208, 583783234560, 584040875136, 584293463936, 584541000960, 584783486208, 585020919680, 585253301376, 585480631296,
  585702909440, 585920135808, 586132310400, 586339433216, 586541504256, 586738523520, 586930491008, 587117406720, 587299270656, 587476082816,
  587647843200, 587814551808, 587976208640, 588132813696, 588284366976, 588430868480, 588572318208, 588708716160, 588840062336, 588966356736,
  589087599360, 589203790208, 589314929280, 589421016576, 589522052096, 589618035840, 589708967808, 589794848000, 589875676416, 589951453056,
  590022177920, 590087851008, 590148472320, 590204041856, 590254559616, 590300025600, 590340439808, 590375802240, 590406112896, 590431371776,
  590451578880, 590466734208, 590476837760, 590481889536, 590481889536, 590476837760, 590466734208, 590451578880, 590431371776, 590406112896,
  590375802240, 590340439808, 590300025600, 590254559616, 590204041856, 590148472320, 590087851008, 590022177920, 589951453056, 589875676416,
  589794848000, 589708967808, 589618035840, 589522052096, 589421016576, 589314929280, 589203790208, 589087599360, 588966356736, 588840062336,
  588708716160, 588572318208, 588430868480, 588284366976, 588132813696, 587976208640, 587814551808, 587647843200, 587476082816, 587299270656,
  587117406720, 586930491008, 586738523520, 586541504256, 586339433216, 586132310400, 585920135808, 585702909440, 585480631296, 585253301376,
  585020919680, 584783486208, 584541000960, 584293463936, 584040875136, 583783234560, 583520542208, 583252798080, 582980002176, 582702154496,
  582419255040, 582131303808, 581838300800, 581540246016, 581237139456, 580928981120, 580615771008, 580297509120, 579974195456, 579645830016,
  579312412800, 578973943808, 578630423040, 578281850496, 577928226176, 577569550080, 577205822208, 576837042560, 576463211136, 576084327936,
  575700392960, 575311406208, 574917367680, 574518277376, 574114135296, 573704941440, 573290695808, 572871398400, 572447049216, 572017648256,
  571583195520, 571143691008, 570699134720, 570249526656, 569794866816, 569335155200, 568870391808, 568400576640, 567925709696, 567445790976,
  566960820480, 566470798208, 565975724160, 565475598336, 564970420736, 564460191360, 563944910208, 563424577280, 562899192576, 562368756096,
  561833267840, 561292727808, 560747136000, 560196492416, 559640797056, 559080049920, 558514251008, 557943400320, 557367497856, 556786543616,
  556200537600, 555609479808, 555013370240, 554412208896, 553805995776, 553194730880, 552578414208, 551957045760, 551330625536, 550699153536,
  550062629760, 549421054208, 548774426880, 548122747776, 547466016896, 546804234240, 546137399808, 545465513600, 544788575616, 544106585856,
  543419544320, 542727451008, 542030305920, 541328109056, 540620860416, 539908560000, 539191207808, 538468803840, 537741348096, 537008840576,
  536271281280, 535528670208, 534781007360, 534028292736, 533270526336, 532507708160, 531739838208, 530966916480, 530188942976, 529405917696,
  528617840640, 527824711808, 527026531200, 526223298816, 525415014656, 524601678720, 523783291008, 522959851520, 522131360256, 521297817216,
  520459222400, 519615575808, 518766877440, 517913127296, 517054325376, 516190471680, 515321566208, 514447608960, 513568599936, 512684539136,
  511795426560, 510901262208, 510002046080, 509097778176, 508188458496, 507274087040, 506354663808, 505430188800, 504500662016, 503566083456,
  502626453120, 501681771008, 500732037120, 499777251456, 498817414016, 497852524800, 496882583808, 495907591040, 494927546496, 493942450176,
  492952302080, 491957102208, 490956850560, 489951547136, 488941191936, 487925784960, 486905326208, 485879815680, 484849253376, 483813639296,
  482772973440, 481727255808, 480676486400, 479620665216, 478559792256, 477493867520, 476422891008, 475346862720, 474265782656, 473179650816,
  472088467200, 470992231808, 469890944640, 468784605696, 467673214976, 466556772480, 465435278208, 464308732160, 463177134336, 462040484736,
  460898783360, 459752030208, 458600225280, 457443368576, 456281460096, 455114499840, 453942487808, 452765424000, 451583308416, 450396141056,
  449203921920, 448006651008, 446804328320, 445596953856, 444384527616, 443167049600, 441944519808, 440716938240, 439484304896, 438246619776,
  437003882880, 435756094208, 434503253760, 433245361536, 431982417536, 430714421760, 429441374208, 428163274880, 426880123776, 425591920896,
  424298666240, 423000359808, 421697001600, 420388591616, 419075129856, 417756616320, 416433051008, 415104433920, 413770765056, 412432044416,
  411088272000, 409739447808, 408385571840, 407026644096, 405662664576, 404293633280, 402919550208, 401540415360, 400156228736, 398766990336,
  397372700160, 395973358208, 394568964480, 393159518976, 391745021696, 390325472640, 388900871808, 387471219200, 386036514816, 384596758656,
  383151950720, 381702091008, 380247179520, 378787216256, 377322201216, 375852134400, 374377015808, 372896845440, 371411623296, 369921349376,
  368426023680, 366925646208, 365420216960, 363909735936, 362394203136, 360873618560, 359347982208, 357817294080, 356281554176, 354740762496,
  353194919040, 351644023808, 350088076800, 348527078016, 346961027456, 345389925120, 343813771008, 342232565120, 340646307456, 339054998016,
  337458636800, 335857223808, 334250759040, 332639242496, 331022674176, 329401054080, 327774382208, 326142658560, 324505883136, 322864055936,
  321217176960, 319565246208, 317908263680, 316246229376, 314579143296, 312907005440, 311229815808, 309547574400, 307860281216, 306167936256,
  304470539520, 302768091008, 301060590720, 299348038656, 297630434816, 295907779200, 294180071808, 292447312640, 290709501696, 288966638976,
  287218724480, 285465758208, 283707740160, 281944670336, 280176548736, 278403375360, 276625150208, 274841873280, 273053544576, 271260164096,
  269461731840, 267658247808, 265849712000, 264036124416, 262217485056, 260393793920, 258565051008, 256731256320, 254892409856, 253048511616,
  251199561600, 249345559808, 247486506240, 245622400896, 243753243776, 241879034880, 239999774208, 238115461760, 236226097536, 234331681536,
  232432213760, 230527694208, 228618122880, 226703499776, 224783824896, 222859098240, 220929319808, 218994489600, 217054607616, 215109673856,
  213159688320, 211204651008, 209244561920, 207279421056, 205309228416, 203333984000, 201353687808, 199368339840, 197377940096, 195382488576,
  193381985280, 191376430208, 189365823360, 187350164736, 185329454336, 183303692160, 181272878208, 179237012480, 177196094976, 175150125696,
  173099104640, 171043031808, 168981907200, 166915730816, 164844502656, 162768222720, 160686891008, 158600507520, 156509072256, 154412585216,
  152311046400, 150204455808, 148092813440, 145976119296, 143854373376, 141727575680, 139595726208, 137458824960, 135316871936, 133169867136,
  131017810560, 128860702208, 126698542080, 124531330176, 122359066496, 120181751040, 117999383808, 115811964800, 113619494016, 111421971456,
  109219397120, 107011771008, 104799093120, 102581363456, 100358582016, 98130748800, 95897863808, 93659927040, 91416938496, 89168898176,
  86915806080, 84657662208, 82394466560, 80126219136, 77852919936, 75574568960, 73291166208, 71002711680, 68709205376, 66410647296,
  64107037440, 61798375808, 59484662400, 57165897216, 54842080256, 52513211520, 50179291008, 47840318720, 45496294656, 43147218816,
  40793091200, 38433911808, 36069680640, 33700397696, 31326062976, 28946676480, 26562238208, 24172748160, 21778206336, 19378612736,
  16973967360, 14564270208, 12149521280, 9729720576, 7304868096, 4874963840, 2440007808, 0]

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
[0, 348110985, 695502465, 1042174441, 1388126912, 1733359878, 2077873339, 2421667295, 2764741746, 3107096692,
  3448732133, 3789648069, 4129844500, 4469321426, 4808078847, 5146116763, 5483435174, 5820034080, 6155913481, 6491073377,
  6825513768, 7159234654, 7492236035, 7824517911, 8156080282, 8486923148, 8817046509, 9146450365, 9475134716, 9803099562,
  10130344903, 10456870738, 10782677068, 11107763893, 11432131213, 11755779028, 12078707337, 12400916141, 12722405440, 13043175233,
  13363225521, 13682556304, 14001167581, 14319059353, 14636231620, 14952684381, 15268417637, 15583431387, 15897725632, 16211300371,
  16524155605, 16836291333, 17147707556, 17458404273, 17768381485, 18077639191, 18386177392, 18693996087, 19001095277, 19307474961,
  19613135140, 19918075813, 20222296981, 20525798643, 20828580800, 21130643451, 21431986597, 21732610238, 22032514373, 22331699003,
  22630164127, 22927909746, 23224935860, 23521242469, 23816829572, 24111697170, 24405845263, 24699273851, 24991982934, 25283972512,
  25575242585, 25865793153, 26155624216, 26444735774, 26733127827, 27020800375, 27307753418, 27593986956, 27879500990, 28164295519,
  28448370543, 28731726063, 29014362078, 29296278589, 29577475595, 29857953097, 30137711095, 30416749588, 30695068577, 30972668062,
  31249548042, 31525708518, 31801149490, 32075870958, 32349872922, 32623155382, 32895718337, 33167561788, 33438685735, 33709090178,
  33978775117, 34247740552, 34515986483, 34783512910, 35050319833, 35316407252, 35581775167, 35846423577, 36110352483, 36373561885,
  36636051783, 36897822177, 37158873066, 37419204451, 37678816331, 37937708707, 38195881578, 38453334945, 38710068807, 38966083165,
  39221378018, 39475953366, 39729809209, 39982945547, 40235362380, 40487059708, 40738037530, 40988295847, 41237834658, 41486653964,
  41734753764, 41982134058, 42228794846, 42474736129, 42719957905, 42964460175, 43208242939, 43451306197, 43693649948, 43935274193,
  44176178931, 44416364162, 44655829887, 44894576105, 45132602816, 45369910020, 45606497716, 45842365905, 46077514587, 46311943762,
  46545653429, 46778643589, 47010914242, 47242465387, 47473297025, 47703409155, 47932801778, 48161474893, 48389428500, 48616662600,
  48843177192, 49068972277, 49294047855, 49518403925, 49742040488, 49964957544, 50187155093, 50408633135, 50629391670, 50849430698,
  51068750219, 51287350234, 51505230743, 51722391745, 51938833241, 52154555232, 52369557717, 52583840697, 52797404171, 53010248140,
  53222372605, 53433777565, 53644463021, 53854428973, 54063675421, 54272202366, 54480009807, 54687097745, 54893466181, 55099115114,
  55304044545, 55508254474, 55711744901, 55914515827, 56116567252, 56317899176, 56518511599, 56718404522, 56917577944, 57116031866,
  57313766288, 57510781211, 57707076634, 57902652558, 58097508982, 58291645907, 58485063333, 58677761260, 58869739688, 59060998617,
  59251538046, 59441357976, 59630458407, 59818839339, 60006500772, 60193442705, 60379665138, 60565168072, 60749951506, 60934015440,
  61117359873, 61299984805, 61481890236, 61663076166, 61843542594, 62023289520, 62202316944, 62380624865, 62558213283, 62735082197,
  62911231607, 63086661513, 63261371914, 63435362809, 63608634198, 63781186081, 63953018456, 64124131324, 64294524684, 64464198535,
  64633152877, 64801387709, 64968903030, 65135698840, 65301775139, 65467131926, 65631769200, 65795686961, 65958885209, 66121363943,
  66283123162, 66444162866, 66604483054, 66764083726, 66922964882, 67081126521, 67238568643, 67395291248, 67551294335, 67706577904,
  67861141955, 68014986487, 68168111501, 68320516996, 68472202972, 68623169429, 68773416367, 68922943787, 69071751688, 69219840070,
  69367208934, 69513858280, 69659788108, 69804998419, 69949489213, 70093260491, 70236312253, 70378644499, 70520257231, 70661150449,
  70801324154, 70940778346, 71079513027, 71217528197, 71354823857, 71491400009, 71627256653, 71762393791, 71896811423, 72030509551,
  72163488177, 72295747301, 72427286925, 72558107051, 72688207679, 72817588812, 72946250450, 73074192596, 73201415251, 73327918416,
  73453702093, 73578766283, 73703110988, 73826736210, 73949641950, 74071828209, 74193294989, 74314042292, 74434070118, 74553378469,
  74671967346, 74789836751, 74906986684, 75023417146, 75139128138, 75254119661, 75368391715, 75481944301, 75594777418, 75706891067,
  75818285248, 75928959960, 76038915203, 76148150977, 76256667280, 76364464112, 76471541472, 76577899358, 76683537769, 76788456703,
  76892656158, 76996136133, 77098896626, 77200937634, 77302259155, 77402861187, 77502743727, 77601906773, 77700350321, 77798074369,
  77895078914, 77991363953, 78086929483, 78181775500, 78275902002, 78369308985, 78461996446, 78553964382, 78645212789, 78735741664,
  78825551004, 78914640806, 79003011066, 79090661781, 79177592948, 79263804564, 79349296626, 79434069131, 79518122077, 79601455460,
  79684069278, 79765963529, 79847138211, 79927593321, 80007328857, 80086344818, 80164641202, 80242218007, 80319075233, 80395212878,
  80470630941, 80545329422, 80619308321, 80692567637, 80765107371, 80836927523, 80908028094, 80978409085, 81048070496, 81117012330,
  81185234587, 81252737270, 81319520382, 81385583924, 81450927900, 81515552313, 81579457166, 81642642463, 81705108207, 81766854403,
  81827881056, 81888188170, 81947775750, 82006643802, 82064792331, 82122221343, 82178930843, 82234920839, 82290191336, 82344742342,
  82398573863, 82451685907, 82504078480, 82555751590, 82606705245, 82656939452, 82706454220, 82755249556, 82803325468, 82850681964,
  82897319053, 82943236742, 82988435039, 83032913953, 83076673491, 83119713662, 83162034473, 83203635931, 83244518044, 83284680820,
  83324124265, 83362848385, 83400853187, 83438138677, 83474704860, 83510551741, 83545679324, 83580087613, 83613776611, 83646746321,
  83678996745, 83710527883, 83741339735, 83771432300, 83800805576, 83829459560, 83857394247, 83884609632, 83911105707, 83936882464,
  83961939893, 83986277981, 84009896715, 84032796080, 84054976059, 84076436635, 84097177789, 84117199502, 84136501754, 84155084523,
  84172947788, 84190091528, 84206515720, 84222220341, 84237205370, 84251470783, 84265016559, 84277842675, 84289949109, 84301335840,
  84312002847, 84321950109, 84331177606, 84339685319, 84347473229, 84354541318, 84360889570, 84366517968, 84371426497, 84375615143,
  84379083894, 84381832737, 84383861662, 84385170659, 84385759720, 84385628838, 84384778007, 84383207223, 84380916483, 84377905785,
  84374175129, 84369724516, 84364553948, 84358663430, 84352052967, 84344722566, 84336672236, 84327901987, 84318411830, 84308201779,
  84297271849, 84285622055, 84273252416, 84260162950, 84246353678, 84231824622, 84216575805, 84200607252, 84183918988, 84166511041,
  84148383438, 84129536210, 84109969386, 84089682999, 84068677081, 84046951665, 84024506786, 84001342480, 83977458782, 83952855729,
  83927533359, 83901491710, 83874730820, 83847250729, 83819051476, 83790133100, 83760495641, 83730139140, 83699063636, 83667269169,
  83634755778, 83601523503, 83567572383, 83532902456, 83497513760, 83461406332, 83424580209, 83387035425, 83348772015, 83309790012,
  83270089447, 83229670350, 83188532749, 83146676671, 83104102141, 83060809181, 83016797811, 82972068049, 82926619910, 82880453406,
  82833568546, 82785965336, 82737643779, 82688603873, 82638845614, 82588368993, 82537173997, 82485260608, 82432628803, 82379278554,
  82325209828, 82270422587, 82214916785, 82158692372, 82101749290, 82044087474, 81985706852, 81926607344, 81866788861, 81806251307,
  81744994575, 81683018549, 81620323103, 81556908100, 81492773391, 81427918814, 81362344195, 81296049346, 81229034062, 81161298123,
  81092841290, 81023663344, 80953764082, 80883143320, 80811800889, 80739736637, 80666950427, 80593442143, 80519211680, 80444258947,
  80368583868, 80292186381, 80215066437, 80137224001, 80058659051, 79979371577, 79899361581, 79818629076, 79737174088, 79654996652,
  79572096816, 79488474636, 79404130178, 79319063518, 79233274742, 79146763943, 79059531223, 78971576692, 78882900467, 78793502673,
  78703383442, 78612542913, 78520981230, 78428698543, 78335695008, 78241970787, 78147526044, 78052360950, 77956475680, 77859870411,
  77762545325, 77664500611, 77565736472, 77466253111, 77366050732, 77265129541, 77163489744, 77061131547, 76958055157, 76854260778,
  76749748620, 76644518891, 76538571797, 76431907541, 76324526324, 76216428344, 76107613796, 75998082871, 75887835756, 75776872634,
  75665193683, 75552799077, 75439688984, 75325863566, 75211322979, 75096067374, 74980096896, 74863411684, 74746011869, 74627897574,
  74509068912, 74389525987, 74269268895, 74148297721, 74026612538, 73904213410, 73781100388, 73657273513, 73532732811, 73407478298,
  73281509973, 73154827825, 73027431829, 72899321941, 72770498104, 72640960244, 72510708268, 72379742069, 72248061518, 72115666471,
  71982556761, 71848732202, 71714192588, 71578937689, 71442967253, 71306281005, 71168878645, 71030759847, 70891924259, 70752371502,
  70612101167, 70471112816, 70329405982, 70186980164, 70043834829, 69899969407, 69755383292, 69610075839, 69464046363, 69317294138,
  69169818393, 69021618310, 68872693024, 68723041618, 68572663121, 68421556505, 68269720681, 68117154495, 67963856724, 67809826072,
  67655061165, 67499560544, 67343322657, 67186345853, 67028628372, 66870168331, 66710963714, 66551012351, 66390311898, 66228859801,
  66066658182, 65903709209, 65740014930, 65575577232, 65410398047, 65244479271, 65077823483, 64910431901, 64742306352, 64573448625,
  64403860473, 64233543609, 64062499712, 63890730421, 63718237339, 63545021986, 63371085889, 63196430539, 63021057389, 62844967853,
  62668163308, 62490645044, 62312414363, 62133472527, 61953820761, 61773460250, 61592392091, 61410617392, 61228137222, 61044952611,
  60861064549, 60676473987, 60491181835, 60305188964, 60118496150, 59931104184, 59743013813, 59554225745, 59364740646, 59174559140,
  58983682484, 58792112451, 58599849405, 58406893782, 58213245859, 58018905868, 57823874114, 57628150738, 57431735835, 57234630185,
  57036833784, 56838346580, 56639168473, 56439299315, 56238738908, 56037487004, 55835543437, 55632907856, 55429579857, 55225558985,
  55020844867, 54815436937, 54609334573, 54402537241, 54195044203, 53986855105, 53777969235, 53568385670, 53358103425, 53147121450,
  52935438631, 52723053947, 52509966148, 52296173915, 52081675857, 51866470511, 51650556511, 51433932240, 51216596004, 50998546026,
  50779780712, 50560298254, 50340096356, 50119173052, 49897526187, 49675153337, 49452052295, 49228220410, 49003655322, 48778354118,
  48552314069, 48325532248, 48098005588, 47869730925, 47640704931, 47410924109, 47180384843, 46949083362, 46717015738, 46484177888,
  46250565514, 46016174318, 45780999611, 45545036495, 45308279852, 45070724327, 44832364313, 44593193941, 44353207051, 44112397181,
  43870757540, 43628281070, 43384960214, 43140786999, 42895752997, 42649849279, 42403066364, 42155394164, 41906821911, 41657338106,
  41406930333, 41155585184, 40903288109, 40650023212, 40395773006, 40140518050, 39884236499, 39626903444, 39368489187, 39109599282,
  38850241651, 38590402915, 38330064089, 38069233116, 37807907114, 37546176779, 37283867810, 37021060494, 36757751818, 36493938730,
  36229618134, 35964786893, 35699441824, 35433579702, 35167191351, 34900279359, 34632840357, 34364870929, 34096367607, 33827326871,
  33557738960, 33287606446, 33016925647, 32745692839, 32473904212, 32201549445, 31928631097, 31655145204, 31381087710, 31106454508,
  30831241421, 30555444207, 30279058549, 30002073133, 29724490433, 29446305910, 29167514945, 28888112838, 28608094808, 28327543761,
  28046528075, 27764866412, 27482568384, 27199613712, 26915996895, 26631727721, 26346785102, 26061163245, 25774951266, 25488047973,
  25200447185, 24912142626, 24623127858, 24333396326, 24042941352, 23751773234, 23459867810, 23167217958, 22873816362, 22579673577,
  22284763922, 21989079608, 21692631343, 21395392189, 21097411339, 20798641933, 20499055717, 20198643685, 19897396559, 19595304843,
  19292379647, 18988590060, 18683925800, 18378376327, 18071930760, 17764600411, 17456351265, 17147171467, 16837048828, 16526005090,
  16214011103, 15901001484, 15587016781, 15272030522, 14956005592, 14638967850, 14320857136, 14001708874, 13681448669, 13360097721,
  13037627239, 12714016401, 12389249296, 12063301651, 11736147989, 11407769412, 11078142286, 10747242112, 10415045165, 10081519134,
  9746659983, 9410412381, 9072744499, 8733622778, 8393011485, 8050872426, 7707165820, 7361848112, 7014873877, 6666193776,
  6315766363, 5963519774, 5609392211, 5253316645, 4895219554, 4535020249, 4172630304, 3807951159, 3440877252, 3071277490,
  2699010907, 2323915401, 1945801386, 1564446341, 1179578606, 790866402, 397889264, 0]

private def eVec130 : List Nat :=
[0, 4014315, 8024893, 12031693, 16034675, 20033801, 24029031, 28020325, 32007644, 35990949,
  39970202, 43945362, 47916391, 51883250, 55845900, 59804303, 63758420, 67708212, 71653641, 75594668,
  79531256, 83463366, 87390959, 91313999, 95232446, 99146263, 103055412, 106959855, 110859556, 114754476,
  118644577, 122529823, 126410176, 130285599, 134156055, 138021506, 141881917, 145737249, 149587467, 153432533,
  157272411, 161107065, 164936458, 168760554, 172579316, 176392709, 180200696, 184003242, 187800310, 191591865,
  195377872, 199158293, 202933095, 206702242, 210465698, 214223429, 217975398, 221721571, 225461914, 229196391,
  232924967, 236647609, 240364281, 244074948, 247779578, 251478134, 255170584, 258856893, 262537027, 266210953,
  269878636, 273540043, 277195140, 280843894, 284486271, 288122238, 291751763, 295374811, 298991351, 302601348,
  306204771, 309801586, 313391761, 316975264, 320552062, 324122123, 327685415, 331241905, 334791562, 338334354,
  341870250, 345399216, 348921223, 352436238, 355944230, 359445168, 362939021, 366425758, 369905347, 373377759,
  376842962, 380300925, 383751619, 387195012, 390631075, 394059778, 397481089, 400894980, 404301420, 407700380,
  411091830, 414475741, 417852083, 421220826, 424581942, 427935402, 431281176, 434619235, 437949551, 441272096,
  444586840, 447893755, 451192813, 454483986, 457767245, 461042562, 464309910, 467569261, 470820587, 474063861,
  477299055, 480526141, 483745093, 486955884, 490158486, 493352873, 496539017, 499716893, 502886474, 506047732,
  509200643, 512345179, 515481315, 518609024, 521728281, 524839061, 527941336, 531035083, 534120275, 537196887,
  540264895, 543324272, 546374994, 549417037, 552450375, 555474984, 558490840, 561497917, 564496193, 567485642,
  570466241, 573437966, 576400794, 579354699, 582299660, 585235652, 588162652, 591080637, 593989584, 596889471,
  599780273, 602661969, 605534536, 608397951, 611252193, 614097238, 616933065, 619759652, 622576976, 625385017,
  628183752, 630973161, 633753221, 636523911, 639285210, 642037098, 644779553, 647512554, 650236081, 652950114,
  655654631, 658349613, 661035039, 663710889, 666377143, 669033782, 671680786, 674318135, 676945810, 679563792,
  682172060, 684770597, 687359383, 689938399, 692507626, 695067047, 697616642, 700156394, 702686283, 705206292,
  707716403, 710216598, 712706859, 715187169, 717657510, 720117865, 722568216, 725008546, 727438839, 729859077,
  732269244, 734669323, 737059298, 739439152, 741808868, 744168432, 746517826, 748857036, 751186044, 753504836,
  755813395, 758111708, 760399757, 762677529, 764945008, 767202179, 769449028, 771685539, 773911699, 776127492,
  778332905, 780527924, 782712534, 784886721, 787050473, 789203774, 791346612, 793478973, 795600844, 797712212,
  799813064, 801903386, 803983167, 806052393, 808111051, 810159131, 812196618, 814223502, 816239769, 818245409,
  820240409, 822224757, 824198443, 826161455, 828113781, 830055411, 831986333, 833906536, 835816010, 837714744,
  839602728, 841479950, 843346402, 845202072, 847046951, 848881029, 850704296, 852516742, 854318358, 856109135,
  857889062, 859658132, 861416335, 863163662, 864900105, 866625654, 868340301, 870044039, 871736858, 873418750,
  875089708, 876749724, 878398789, 880036897, 881664039, 883280208, 884885398, 886479600, 888062808, 889635016,
  891196215, 892746400, 894285564, 895813701, 897330804, 898836867, 900331884, 901815850, 903288759, 904750604,
  906201381, 907641084, 909069708, 910487247, 911893697, 913289052, 914673308, 916046461, 917408505, 918759436,
  920099251, 921427944, 922745512, 924051951, 925347257, 926631427, 927904456, 929166342, 930417080, 931656669,
  932885105, 934102384, 935308505, 936503463, 937687258, 938859886, 940021345, 941171633, 942310748, 943438687,
  944555449, 945661033, 946755436, 947838657, 948910694, 949971548, 951021215, 952059696, 953086989, 954103094,
  955108010, 956101737, 957084274, 958055621, 959015777, 959964743, 960902519, 961829105, 962744501, 963648708,
  964541726, 965423556, 966294199, 967153656, 968001927, 968839015, 969664919, 970479643, 971283186, 972075552,
  972856741, 973626755, 974385597, 975133269, 975869772, 976595110, 977309284, 978012298, 978704153, 979384854,
  980054402, 980712802, 981360055, 981996166, 982621138, 983234974, 983837678, 984429254, 985009706, 985579037,
  986137253, 986684356, 987220352, 987745245, 988259040, 988761741, 989253353, 989733882, 990203331, 990661707,
  991109015, 991545259, 991970446, 992384582, 992787671, 993179720, 993560735, 993930722, 994289688, 994637637,
  994974578, 995300516, 995615458, 995919411, 996212381, 996494377, 996765404, 997025470, 997274583, 997512749,
  997739977, 997956274, 998161648, 998356106, 998539657, 998712309, 998874070, 999024947, 999164951, 999294089,
  999412369, 999519801, 999616393, 999702155, 999777095, 999841223, 999894547, 999937077, 999968823, 999989794,
  1000000000, 999999450, 999988155, 999966125, 999933369, 999889897, 999835721, 999770850, 999695294, 999609065,
  999512174, 999404630, 999286444, 999157629, 999018194, 998868151, 998707511, 998536286, 998354487, 998162125,
  997959213, 997745762, 997521784, 997287290, 997042294, 996786807, 996520842, 996244411, 995957526, 995660200,
  995352447, 995034278, 994705706, 994366745, 994017408, 993657709, 993287659, 992907274, 992516566, 992115549,
  991704237, 991282644, 990850784, 990408670, 989956318, 989493741, 989020955, 988537972, 988044809, 987541479,
  987027998, 986504380, 985970640, 985426795, 984872858, 984308845, 983734772, 983150654, 982556507, 981952346,
  981338188, 980714047, 980079942, 979435886, 978781897, 978117991, 977444185, 976760494, 976066936, 975363527,
  974650284, 973927223, 973194362, 972451719, 971699309, 970937150, 970165260, 969383656, 968592355, 967791376,
  966980735, 966160450, 965330540, 964491022, 963641915, 962783236, 961915003, 961037236, 960149951, 959253168,
  958346906, 957431182, 956506015, 955571424, 954627429, 953674047, 952711298, 951739200, 950757774, 949767037,
  948767010, 947757712, 946739161, 945711378, 944674382, 943628193, 942572830, 941508313, 940434661, 939351896,
  938260035, 937159101, 936049112, 934930089, 933802051, 932665020, 931519015, 930364056, 929200165, 928027361,
  926845666, 925655099, 924455681, 923247433, 922030375, 920804529, 919569915, 918326554, 917074467, 915813675,
  914544199, 913266060, 911979278, 910683876, 909379875, 908067295, 906746158, 905416485, 904078297, 902731617,
  901376465, 900012863, 898640832, 897260395, 895871574, 894474391, 893068869, 891655029, 890232895, 888802489,
  887363835, 885916956, 884461875, 882998614, 881527199, 880047652, 878559997, 877064258, 875560459, 874048624,
  872528778, 871000944, 869465147, 867921411, 866369761, 864810223, 863242819, 861667576, 860084519, 858493671,
  856895059, 855288708, 853674642, 852052888, 850423470, 848786414, 847141745, 845489490, 843829673, 842162320,
  840487458, 838805111, 837115306, 835418069, 833713425, 832001400, 830282021, 828555313, 826821302, 825080016,
  823331479, 821575718, 819812758, 818042628, 816265351, 814480956, 812689467, 810890912, 809085317, 807272707,
  805453110, 803626551, 801793058, 799952655, 798105371, 796251230, 794390260, 792522487, 790647937, 788766636,
  786878611, 784983888, 783082494, 781174455, 779259797, 777338546, 775410730, 773476373, 771535503, 769588145,
  767634327, 765674073, 763707410, 761734365, 759754964, 757769232, 755777196, 753778882, 751774316, 749763524,
  747746531, 745723365, 743694050, 741658613, 739617079, 737569475, 735515825, 733456157, 731390495, 729318865,
  727241293, 725157805, 723068425, 720973180, 718872095, 716765195, 714652505, 712534052, 710409860, 708279954,
  706144360, 704003103, 701856207, 699703699, 697545602, 695381942, 693212744, 691038032, 688857831, 686672166,
  684481062, 682284543, 680082633, 677875358, 675662741, 673444808, 671221581, 668993086, 666759347, 664520388,
  662276249, 660026969, 657772589, 655513147, 653248683, 650979235, 648704842, 646425541, 644141371, 641852368,
  639558570, 637260014, 634956737, 632648774, 630336162, 628018936, 625697133, 623370786, 621039932, 618704605,
  616364839, 614020669, 611672128, 609319249, 606962067, 604600615, 602234925, 599865029, 597490961, 595112752,
  592730434, 590344039, 587953597, 585559142, 583160702, 580758309, 578351993, 575941785, 573527714, 571109809,
  568688102, 566262620, 563833393, 561400449, 558963818, 556523527, 554079604, 551632079, 549180978, 546726328,
  544268158, 541806494, 539341363, 536872792, 534400807, 531925434, 529446700, 526964631, 524479251, 521990588,
  519498664, 517003507, 514505141, 512003589, 509498878, 506991031, 504480073, 501966026, 499448916, 496928765,
  494405598, 491879436, 489350304, 486818224, 484283218, 481745310, 479204522, 476660875, 474114392, 471565094,
  469013004, 466458142, 463900531, 461340190, 458777142, 456211406, 453643005, 451071957, 448498284, 445922006,
  443343142, 440761713, 438177738, 435591238, 433002230, 430410736, 427816773, 425220361, 422621518, 420020264,
  417416617, 414810595, 412202217, 409591500, 406978463, 404363123, 401745499, 399125607, 396503466, 393879092,
  391252503, 388623715, 385992747, 383359614, 380724332, 378086920, 375447392, 372805766, 370162057, 367516282,
  364868456, 362218595, 359566714, 356912831, 354256958, 351599113, 348939310, 346277564, 343613891, 340950218,
  338286545, 335622872, 332959199, 330295526, 327631853, 324968180, 322304507, 319640834, 316977161, 314313488,
  311649815, 308986142, 306322469, 303658796, 300995123, 298331450, 295667777, 293004104, 290340431, 287676758,
  285013085, 282349412, 279685739, 277022066, 274358393, 271694720, 269031047, 266367374, 263703701, 261040028,
  258376355, 255712682, 253049009, 250385336, 247721663, 245057990, 242394317, 239730644, 237066971, 234403298,
  231739625, 229075952, 226412279, 223748606, 221084933, 218421260, 215757587, 213093914, 210430241, 207766568,
  205102895, 202439222, 199775549, 197111876, 194448202, 191784528, 189120854, 186457180, 183793506, 181129832,
  178466158, 175802484, 173138810, 170475136, 167811462, 165147788, 162484114, 159820440, 157156766, 154493092,
  151829418, 149165744, 146502070, 143838396, 141174722, 138511048, 135847374, 133183700, 130520026, 127856352,
  125192678, 122529004, 119865330, 117201656, 114537982, 111874308, 109210634, 106546960, 103883286, 101219612,
  98555938, 95892264, 93228590, 90564916, 87901242, 85237568, 82573894, 79910220, 77246546, 74582872,
  71919198, 69255524, 66591850, 63928176, 61264502, 58600828, 55937154, 53273480, 50609806, 47946132,
  45282458, 42618784, 39955110, 37291436, 34627762, 31964088, 29300414, 26636740, 23973066, 21309392,
  18645718, 15982044, 13318370, 10654696, 7991022, 5327348, 2663674, 0]

private def u130 : List Nat :=
[0, 348110986, 695502466, 1042174442, 1388126913, 1733359879, 2077873340, 2421667296, 2764741747, 3107096693,
  3448732134, 3789648070, 4129844501, 4469321427, 4808078848, 5146116764, 5483435175, 5820034081, 6155913482, 6491073378,
  6825513769, 7159234655, 7492236036, 7824517912, 8156080283, 8486923149, 8817046510, 9146450366, 9475134717, 9803099563,
  10130344904, 10456870739, 10782677069, 11107763894, 11432131214, 11755779029, 12078707338, 12400916142, 12722405441, 13043175234,
  13363225522, 13682556305, 14001167582, 14319059354, 14636231621, 14952684382, 15268417638, 15583431388, 15897725633, 16211300372,
  16524155606, 16836291334, 17147707557, 17458404274, 17768381486, 18077639192, 18386177393, 18693996088, 19001095278, 19307474962,
  19613135141, 19918075814, 20222296982, 20525798644, 20828580801, 21130643452, 21431986598, 21732610239, 22032514374, 22331699004,
  22630164128, 22927909747, 23224935861, 23521242470, 23816829573, 24111697171, 24405845264, 24699273852, 24991982935, 25283972513,
  25575242586, 25865793154, 26155624217, 26444735775, 26733127828, 27020800376, 27307753419, 27593986957, 27879500991, 28164295520,
  28448370544, 28731726064, 29014362079, 29296278590, 29577475596, 29857953098, 30137711096, 30416749589, 30695068578, 30972668063,
  31249548043, 31525708519, 31801149491, 32075870959, 32349872923, 32623155383, 32895718338, 33167561789, 33438685736, 33709090179,
  33978775118, 34247740553, 34515986484, 34783512911, 35050319834, 35316407253, 35581775168, 35846423578, 36110352484, 36373561886,
  36636051784, 36897822178, 37158873067, 37419204452, 37678816332, 37937708708, 38195881579, 38453334946, 38710068808, 38966083166,
  39221378019, 39475953367, 39729809210, 39982945548, 40235362381, 40487059709, 40738037531, 40988295848, 41237834660, 41486653966,
  41734753766, 41982134060, 42228794848, 42474736131, 42719957907, 42964460177, 43208242941, 43451306199, 43693649950, 43935274195,
  44176178933, 44416364164, 44655829889, 44894576107, 45132602818, 45369910022, 45606497718, 45842365907, 46077514589, 46311943764,
  46545653431, 46778643591, 47010914244, 47242465389, 47473297027, 47703409157, 47932801780, 48161474895, 48389428502, 48616662602,
  48843177194, 49068972279, 49294047857, 49518403927, 49742040490, 49964957546, 50187155095, 50408633137, 50629391672, 50849430700,
  51068750221, 51287350236, 51505230745, 51722391747, 51938833243, 52154555234, 52369557719, 52583840699, 52797404173, 53010248142,
  53222372607, 53433777567, 53644463023, 53854428975, 54063675423, 54272202368, 54480009809, 54687097747, 54893466183, 55099115116,
  55304044547, 55508254476, 55711744903, 55914515829, 56116567254, 56317899178, 56518511601, 56718404524, 56917577946, 57116031868,
  57313766290, 57510781213, 57707076636, 57902652560, 58097508984, 58291645909, 58485063335, 58677761262, 58869739690, 59060998619,
  59251538048, 59441357978, 59630458409, 59818839341, 60006500774, 60193442707, 60379665140, 60565168074, 60749951508, 60934015442,
  61117359875, 61299984807, 61481890238, 61663076168, 61843542596, 62023289522, 62202316946, 62380624867, 62558213285, 62735082199,
  62911231609, 63086661515, 63261371916, 63435362811, 63608634200, 63781186083, 63953018458, 64124131326, 64294524686, 64464198537,
  64633152879, 64801387711, 64968903032, 65135698842, 65301775141, 65467131928, 65631769202, 65795686963, 65958885211, 66121363945,
  66283123164, 66444162868, 66604483056, 66764083728, 66922964884, 67081126523, 67238568645, 67395291250, 67551294337, 67706577906,
  67861141957, 68014986489, 68168111503, 68320516998, 68472202974, 68623169431, 68773416369, 68922943789, 69071751690, 69219840072,
  69367208936, 69513858282, 69659788110, 69804998421, 69949489215, 70093260493, 70236312255, 70378644501, 70520257233, 70661150451,
  70801324156, 70940778348, 71079513029, 71217528199, 71354823859, 71491400011, 71627256655, 71762393793, 71896811425, 72030509553,
  72163488179, 72295747303, 72427286927, 72558107053, 72688207681, 72817588814, 72946250452, 73074192598, 73201415253, 73327918418,
  73453702095, 73578766285, 73703110990, 73826736212, 73949641952, 74071828211, 74193294991, 74314042294, 74434070120, 74553378471,
  74671967348, 74789836753, 74906986686, 75023417148, 75139128140, 75254119663, 75368391717, 75481944303, 75594777420, 75706891069,
  75818285250, 75928959962, 76038915205, 76148150979, 76256667282, 76364464114, 76471541474, 76577899360, 76683537771, 76788456705,
  76892656160, 76996136135, 77098896628, 77200937636, 77302259157, 77402861189, 77502743729, 77601906775, 77700350323, 77798074371,
  77895078916, 77991363955, 78086929485, 78181775502, 78275902004, 78369308987, 78461996448, 78553964384, 78645212791, 78735741666,
  78825551006, 78914640808, 79003011068, 79090661783, 79177592950, 79263804566, 79349296628, 79434069133, 79518122079, 79601455462,
  79684069280, 79765963531, 79847138213, 79927593323, 80007328859, 80086344820, 80164641204, 80242218009, 80319075235, 80395212880,
  80470630943, 80545329424, 80619308323, 80692567639, 80765107373, 80836927525, 80908028096, 80978409087, 81048070498, 81117012332,
  81185234589, 81252737272, 81319520384, 81385583926, 81450927902, 81515552315, 81579457168, 81642642465, 81705108209, 81766854405,
  81827881058, 81888188172, 81947775752, 82006643804, 82064792333, 82122221345, 82178930845, 82234920841, 82290191338, 82344742344,
  82398573865, 82451685909, 82504078482, 82555751592, 82606705247, 82656939454, 82706454222, 82755249558, 82803325470, 82850681966,
  82897319055, 82943236744, 82988435041, 83032913955, 83076673493, 83119713664, 83162034475, 83203635933, 83244518046, 83284680822,
  83324124267, 83362848387, 83400853189, 83438138679, 83474704862, 83510551743, 83545679326, 83580087615, 83613776613, 83646746323,
  83678996747, 83710527885, 83741339737, 83771432302, 83800805578, 83829459562, 83857394249, 83884609634, 83911105709, 83936882466,
  83961939895, 83986277983, 84009896717, 84032796082, 84054976061, 84076436637, 84097177791, 84117199504, 84136501756, 84155084525,
  84172947790, 84190091530, 84206515722, 84222220343, 84237205372, 84251470785, 84265016561, 84277842677, 84289949111, 84301335842,
  84312002849, 84321950111, 84331177608, 84339685321, 84347473231, 84354541320, 84360889572, 84366517970, 84371426499, 84375615145,
  84379083896, 84381832739, 84383861664, 84385170661, 84385759722, 84385628840, 84384778009, 84383207225, 84380916485, 84377905787,
  84374175131, 84369724518, 84364553950, 84358663432, 84352052969, 84344722568, 84336672238, 84327901989, 84318411832, 84308201781,
  84297271851, 84285622057, 84273252418, 84260162952, 84246353680, 84231824624, 84216575807, 84200607254, 84183918990, 84166511043,
  84148383440, 84129536212, 84109969388, 84089683001, 84068677083, 84046951667, 84024506788, 84001342482, 83977458784, 83952855731,
  83927533361, 83901491712, 83874730822, 83847250731, 83819051478, 83790133102, 83760495643, 83730139142, 83699063638, 83667269171,
  83634755780, 83601523505, 83567572385, 83532902458, 83497513762, 83461406334, 83424580211, 83387035427, 83348772017, 83309790014,
  83270089449, 83229670352, 83188532751, 83146676673, 83104102143, 83060809183, 83016797813, 82972068051, 82926619912, 82880453408,
  82833568548, 82785965338, 82737643781, 82688603875, 82638845616, 82588368995, 82537173999, 82485260610, 82432628805, 82379278556,
  82325209830, 82270422589, 82214916787, 82158692374, 82101749292, 82044087476, 81985706854, 81926607346, 81866788863, 81806251309,
  81744994577, 81683018551, 81620323105, 81556908102, 81492773393, 81427918816, 81362344197, 81296049348, 81229034064, 81161298125,
  81092841292, 81023663346, 80953764084, 80883143322, 80811800891, 80739736639, 80666950429, 80593442145, 80519211682, 80444258949,
  80368583870, 80292186383, 80215066439, 80137224003, 80058659053, 79979371579, 79899361583, 79818629078, 79737174090, 79654996654,
  79572096818, 79488474638, 79404130180, 79319063520, 79233274744, 79146763945, 79059531225, 78971576694, 78882900469, 78793502675,
  78703383444, 78612542915, 78520981232, 78428698545, 78335695010, 78241970789, 78147526046, 78052360952, 77956475682, 77859870413,
  77762545327, 77664500613, 77565736474, 77466253113, 77366050734, 77265129543, 77163489746, 77061131549, 76958055159, 76854260780,
  76749748622, 76644518893, 76538571799, 76431907543, 76324526326, 76216428346, 76107613798, 75998082873, 75887835758, 75776872636,
  75665193685, 75552799079, 75439688986, 75325863568, 75211322981, 75096067376, 74980096898, 74863411686, 74746011871, 74627897576,
  74509068914, 74389525989, 74269268897, 74148297723, 74026612540, 73904213412, 73781100390, 73657273515, 73532732813, 73407478300,
  73281509975, 73154827827, 73027431831, 72899321943, 72770498106, 72640960246, 72510708270, 72379742071, 72248061520, 72115666473,
  71982556763, 71848732204, 71714192590, 71578937691, 71442967255, 71306281007, 71168878647, 71030759849, 70891924261, 70752371504,
  70612101169, 70471112818, 70329405984, 70186980166, 70043834831, 69899969409, 69755383294, 69610075841, 69464046365, 69317294140,
  69169818395, 69021618312, 68872693026, 68723041620, 68572663123, 68421556507, 68269720683, 68117154497, 67963856726, 67809826074,
  67655061167, 67499560546, 67343322659, 67186345855, 67028628374, 66870168333, 66710963716, 66551012353, 66390311900, 66228859803,
  66066658184, 65903709211, 65740014932, 65575577234, 65410398049, 65244479273, 65077823485, 64910431903, 64742306354, 64573448627,
  64403860475, 64233543611, 64062499714, 63890730423, 63718237341, 63545021988, 63371085891, 63196430541, 63021057391, 62844967855,
  62668163310, 62490645046, 62312414365, 62133472529, 61953820763, 61773460252, 61592392093, 61410617394, 61228137224, 61044952613,
  60861064551, 60676473989, 60491181837, 60305188966, 60118496152, 59931104186, 59743013815, 59554225747, 59364740648, 59174559142,
  58983682486, 58792112453, 58599849407, 58406893784, 58213245861, 58018905870, 57823874116, 57628150740, 57431735837, 57234630187,
  57036833786, 56838346582, 56639168475, 56439299317, 56238738910, 56037487006, 55835543439, 55632907858, 55429579859, 55225558987,
  55020844869, 54815436939, 54609334575, 54402537243, 54195044205, 53986855107, 53777969237, 53568385672, 53358103426, 53147121451,
  52935438632, 52723053948, 52509966149, 52296173916, 52081675858, 51866470512, 51650556512, 51433932241, 51216596005, 50998546027,
  50779780713, 50560298255, 50340096357, 50119173053, 49897526188, 49675153338, 49452052296, 49228220411, 49003655323, 48778354119,
  48552314070, 48325532249, 48098005589, 47869730926, 47640704932, 47410924110, 47180384844, 46949083363, 46717015739, 46484177889,
  46250565515, 46016174319, 45780999612, 45545036496, 45308279853, 45070724328, 44832364314, 44593193942, 44353207052, 44112397182,
  43870757541, 43628281071, 43384960215, 43140787000, 42895752998, 42649849280, 42403066365, 42155394165, 41906821912, 41657338107,
  41406930334, 41155585185, 40903288110, 40650023213, 40395773007, 40140518051, 39884236500, 39626903445, 39368489188, 39109599283,
  38850241652, 38590402916, 38330064090, 38069233117, 37807907115, 37546176780, 37283867811, 37021060495, 36757751819, 36493938731,
  36229618135, 35964786894, 35699441825, 35433579703, 35167191352, 34900279360, 34632840358, 34364870930, 34096367608, 33827326872,
  33557738961, 33287606447, 33016925648, 32745692840, 32473904213, 32201549446, 31928631098, 31655145205, 31381087711, 31106454509,
  30831241422, 30555444208, 30279058550, 30002073134, 29724490434, 29446305911, 29167514946, 28888112839, 28608094809, 28327543762,
  28046528076, 27764866413, 27482568385, 27199613713, 26915996896, 26631727722, 26346785103, 26061163246, 25774951267, 25488047974,
  25200447186, 24912142627, 24623127859, 24333396327, 24042941353, 23751773235, 23459867811, 23167217959, 22873816363, 22579673578,
  22284763923, 21989079609, 21692631344, 21395392190, 21097411340, 20798641934, 20499055718, 20198643686, 19897396560, 19595304844,
  19292379648, 18988590061, 18683925801, 18378376328, 18071930761, 17764600412, 17456351266, 17147171468, 16837048829, 16526005091,
  16214011104, 15901001485, 15587016782, 15272030523, 14956005593, 14638967851, 14320857137, 14001708875, 13681448670, 13360097722,
  13037627240, 12714016402, 12389249297, 12063301652, 11736147990, 11407769413, 11078142287, 10747242113, 10415045166, 10081519135,
  9746659984, 9410412382, 9072744500, 8733622779, 8393011486, 8050872427, 7707165821, 7361848113, 7014873878, 6666193777,
  6315766364, 5963519775, 5609392212, 5253316646, 4895219555, 4535020250, 4172630305, 3807951160, 3440877253, 3071277491,
  2699010908, 2323915402, 1945801387, 1564446342, 1179578607, 790866403, 397889265, 0]

private def c169_out : List Nat :=
[0, 337999148, 675338624, 1012018074, 1348037146, 1683395491, 2018092760, 2352128608, 2685502691, 3018214667,
  3350264196, 3681650941, 4012374567, 4342434739, 4671831126, 5000563399, 5328631229, 5656034291, 5982772261, 6308844817,
  6634251638, 6958992407, 7283066807, 7606474524, 7929215246, 8251288661, 8572694461, 8893432339, 9213501989, 9532903109,
  9851635396, 10169698551, 10487092276, 10803816274, 11119870251, 11435253914, 11749966972, 12064009136, 12377380118, 12690079632,
  13002107394, 13313463121, 13624146533, 13934157350, 14243495295, 14552160092, 14860151467, 15167469147, 15474112861, 15780082339,
  16085377314, 16389997520, 16693942692, 16997212566, 17299806881, 17601725378, 17902967797, 18203533882, 18503423377, 18802636029,
  19101171585, 19399029794, 19696210407, 19992713175, 20288537853, 20583684195, 20878151957, 21171940898, 21465050777, 21757481354,
  22049232392, 22340303654, 22630694905, 22920405911, 23209436440, 23497786261, 23785455145, 24072442863, 24358749189, 24644373897,
  24929316762, 25213577562, 25497156075, 25780052081, 26062265362, 26343795699, 26624642876, 26904806678, 27184286891, 27463083302,
  27741195701, 28018623877, 28295367621, 28571426726, 28846800985, 29121490193, 29395494147, 29668812643, 29941445480, 30213392458,
  30484653377, 30755228040, 31025116249, 31294317809, 31562832526, 31830660206, 32097800657, 32364253688, 32630019109, 32895096731,
  33159486367, 33423187829, 33686200933, 33948525494, 34210161329, 34471108255, 34731366092, 34990934659, 35249813778, 35508003270,
  35765502959, 36022312669, 36278432225, 36533861453, 36788600181, 37042648237, 37296005450, 37548671651, 37800646671, 38051930343,
  38302522500, 38552422976, 38801631607, 39050148229, 39297972680, 39545104797, 39791544420, 40037291390, 40282345547, 40526706733,
  40770374792, 41013349568, 41255630905, 41497218650, 41738112649, 41978312750, 42217818801, 42456630652, 42694748154, 42932171158,
  43168899516, 43404933081, 43640271707, 43874915248, 44108863561, 44342116502, 44574673929, 44806535699, 45037701672, 45268171708,
  45497945668, 45727023413, 45955404805, 46183089708, 46410077986, 46636369503, 46861964126, 47086861720, 47311062153, 47534565293,
  47757371009, 47979479170, 48200889646, 48421602308, 48641617029, 48860933680, 49079552135, 49297472268, 49514693954, 49731217068,
  49947041486, 50162167086, 50376593744, 50590321340, 50803349752, 51015678860, 51227308544, 51438238685, 51648469166, 51857999868,
  52066830675, 52274961471, 52482392140, 52689122567, 52895152638, 53100482239, 53305111258, 53509039582, 53712267100, 53914793701,
  54116619274, 54317743710, 54518166900, 54717888735, 54916909107, 55115227910, 55312845037, 55509760382, 55705973839, 55901485304,
  56096294673, 56290401843, 56483806710, 56676509173, 56868509129, 57059806478, 57250401119, 57440292953, 57629481880, 57817967801,
  58005750618, 58192830234, 58379206552, 58564879476, 58749848910, 58934114759, 59117676928, 59300535324, 59482689852, 59664140420,
  59844886936, 60024929308, 60204267445, 60382901257, 60560830653, 60738055544, 60914575841, 61090391456, 61265502301, 61439908289,
  61613609333, 61786605348, 61958896247, 62130481946, 62301362360, 62471537405, 62641006998, 62809771057, 62977829499, 63145182242,
  63311829205, 63477770307, 63643005468, 63807534608, 63971357649, 64134474511, 64296885117, 64458589389, 64619587250, 64779878624,
  64939463434, 65098341605, 65256513061, 65413977728, 65570735532, 65726786399, 65882130257, 66036767032, 66190696652, 66343919045,
  66496434140, 66648241866, 66799342152, 66949734928, 67099420125, 67248397673, 67396667504, 67544229548, 67691083738, 67837230006,
  67982668285, 68127398508, 68271420608, 68414734518, 68557340173, 68699237507, 68840426454, 68980906949, 69120678927, 69259742324,
  69398097075, 69535743116, 69672680383, 69808908813, 69944428342, 70079238907, 70213340445, 70346732893, 70479416190, 70611390273,
  70742655079, 70873210548, 71003056618, 71132193227, 71260620315, 71388337821, 71515345684, 71641643844, 71767232242, 71892110817,
  72016279510, 72139738262, 72262487014, 72384525707, 72505854283, 72626472684, 72746380853, 72865578731, 72984066262, 73101843389,
  73218910055, 73335266204, 73450911780, 73565846728, 73680070992, 73793584518, 73906387251, 74018479137, 74129860123, 74240530154,
  74350489178, 74459737143, 74568273996, 74676099685, 74783214159, 74889617368, 74995309260, 75100289786, 75204558895, 75308116539,
  75410962669, 75513097236, 75614520193, 75715231492, 75815231086, 75914518928, 76013094973, 76110959175, 76208111489, 76304551870,
  76400280275, 76495296659, 76589600979, 76683193193, 76776073259, 76868241134, 76959696778, 77050440149, 77140471208, 77229789914,
  77318396229, 77406290113, 77493471528, 77579940436, 77665696799, 77750740581, 77835071745, 77918690254, 78001596073, 78083789167,
  78165269500, 78246037038, 78326091747, 78405433594, 78484062544, 78561978565, 78639181624, 78715671689, 78791448728, 78866512709,
  78940863600, 79014501371, 79087425990, 79159637427, 79231135651, 79301920631, 79371992338, 79441350741, 79509995810, 79577927516,
  79645145828, 79711650717, 79777442152, 79842520104, 79906884543, 79970535438, 80033472759, 80095696476, 80157206558, 80218002974,
  80278085692, 80337454681, 80396109908, 80454051341, 80511278946, 80567792689, 80623592536, 80678678452, 80733050400, 80786708343,
  80839652243, 80891882062, 80943397758, 80994199291, 81044286618, 81093659696, 81142318481, 81190262928, 81237492993, 81284008630,
  81329809793, 81374896436, 81419268512, 81462925975, 81505868779, 81548096878, 81589610225, 81630408774, 81670492480, 81709861297,
  81748515180, 81786454085, 81823677968, 81860186785, 81895980494, 81931059053, 81965422421, 81999070557, 82032003422, 82064220977,
  82095723184, 82126510006, 82156581408, 82185937355, 82214577813, 82242502749, 82269712132, 82296205931, 82321984118, 82347046664,
  82371393543, 82395024728, 82417940196, 82440139923, 82461623888, 82482392070, 82502444449, 82521781008, 82540401731, 82558306602,
  82575495608, 82591968736, 82607725975, 82622767314, 82637092746, 82650702262, 82663595857, 82675773525, 82687235263, 82697981068,
  82708010939, 82717324875, 82725922877, 82733804946, 82740971085, 82747421298, 82753155589, 82758173963, 82762476427, 82766062987,
  82768933652, 82771088429, 82772527328, 82773250358, 82773257530, 82772548853, 82771124339, 82768983999, 82766127844, 82762555886,
  82758268137, 82753264608, 82747545311, 82741110258, 82733959459, 82726092926, 82717510669, 82708212699, 82698199025, 82687469655,
  82676024598, 82663863860, 82650987448, 82637395366, 82623087619, 82608064208, 82592325134, 82575870396, 82558699992, 82540813917,
  82522212164, 82502894725, 82482861588, 82462112740, 82440648164, 82418467841, 82395571749, 82371959862, 82347632151, 82322588584,
  82296829124, 82270353730, 82243162358, 82215254958, 82186631476, 82157291852, 82127236022, 82096463915, 82064975455, 82032770559,
  81999849137, 81966211092, 81931856320, 81896784709, 81860996137, 81824490475, 81787267584, 81749327313, 81710669502, 81671293977,
  81631200553, 81590389031, 81548859224, 81506610960, 81463644081, 81419958440, 81375553902, 81330430345, 81284587662, 81238025755,
  81190744536, 81142743930, 81094023871, 81044584304, 80994425185, 80943546479, 80891948161, 80839630216, 80786592637, 80732835426,
  80678358594, 80623162160, 80567246152, 80510610604, 80453255558, 80395181063, 80336387176, 80276873960, 80216641484, 80155689823,
  80094019059, 80031629278, 79968520572, 79904693039, 79840146780, 79774881902, 79708898516, 79642196736, 79574776680, 79506638470,
  79437782231, 79368208091, 79297916185, 79226906657, 79155179652, 79082735318, 79009573803, 78935695256, 78861099826, 78785787663,
  78709758915, 78633013736, 78555552277, 78477374690, 78398481123, 78318871724, 78238546639, 78157506011, 78075749981, 77993278687,
  77910092265, 77826190846, 77741574559, 77656243528, 77570197874, 77483437713, 77395963156, 77307774312, 77218871285, 77129254172,
  77038923064, 76947878045, 76856119193, 76763646579, 76670460266, 76576560308, 76481946752, 76386619635, 76290578986, 76193824825,
  76096357160, 75998175990, 75899281305, 75799673083, 75699351289, 75598315876, 75496566786, 75394103946, 75290927270, 75187036658,
  75082431996, 74977113153, 74871079984, 74764332326, 74656869999, 74548692806, 74439800531, 74330192939, 74219869775, 74108830763,
  73997075606, 73884603983, 73771415551, 73657509943, 73542886766, 73427545601, 73311486002, 73194707492, 73077209565, 72958991682,
  72840053273, 72720393731, 72600012413, 72478908639, 72357081687, 72234530792, 72111255145, 71987253888, 71862526112, 71737070855,
  71610887095, 71483973749, 71356329666, 71227953624, 71098844322, 70969000371, 70838420289, 70707102486, 70575045252, 70442246741,
  70308704942, 70174421438, 70039397850, 69903635711, 69767136432, 69629901462, 69491932226, 69353230676, 69213797721, 69073634740,
  68932743086, 68791124087, 68648779043, 68505709228, 68361915891, 68217400254, 68072163476, 67926206727, 67779531148, 67632137854,
  67484027932, 67335202443, 67185662384, 67035408760, 66884442549, 66732764701, 66580376139, 66427277717, 66273470302, 66118954730,
  65963731810, 65807802320, 65651167010, 65493826600, 65335781780, 65177033169, 65017581398, 64857427066, 64696570743, 64535012965,
  64372754239, 64209795558, 64046138315, 63881782821, 63716729442, 63550978423, 63384529973, 63217384359, 63049541721, 62881002165,
  62711766322, 62541834222, 62371205858, 62199881185, 62027860121, 61855142545, 61681728298, 61507617283, 61332809259, 61157303946,
  60981101022, 60804200229, 60626601159, 60448303360, 60269306445, 60089609872, 59909213392, 59728116481, 59546318450, 59363818561,
  59180616025, 58996710003, 58812099725, 58626784244, 58440762558, 58254033607, 58066596273, 57878449513, 57689592088, 57500022696,
  57309739972, 57118742685, 56927029442, 56734598469, 56541448243, 56347577094, 56152983141, 55957664669, 55761619615, 55564846140,
  55367341974, 55169104987, 54970132891, 54770423287, 54569973698, 54368781517, 54166844002, 53964158315, 53760721495, 53556530454,
  53351581982, 53145872696, 52939399209, 52732157828, 52524144693, 52315355767, 52105786827, 51895433449, 51684290998, 51472354611,
  51259619183, 51046079349, 50831729529, 50616563752, 50400575716, 50183758760, 49966105827, 49747609424, 49528261580, 49308053787,
  49086976964, 48865021307, 48642176236, 48418430275, 48193770894, 47968184319, 47741655252, 47514166522, 47285698571, 47056228127,
  46826368142, 46596178454, 46365686310, 46134797289, 45903509588, 45671817118, 45439722304, 45207223287, 44974318187, 44741005103,
  44507277728, 44273138513, 44038585498, 43803616700, 43568230118, 43332419207, 43096177336, 42859511549, 42622428972, 42384908993,
  42146944754, 41908552803, 41669726247, 41430467626, 41190798630, 40950683483, 40710115041, 40469095795, 40227633174, 39985714972,
  39743338759, 39500502066, 39257202416, 39013437290, 38769209241, 38524515721, 38279348976, 38033706350, 37787590431, 37540998530,
  37293938567, 37046397161, 36798355324, 36549820996, 36300791293, 36051356907, 35801343535, 35550831460, 35299817668, 35048299102,
  34796272665, 34543735215, 34290683567, 34037114491, 33783018810, 33528399107, 33273252011, 33017574101, 32761361907, 32504611905,
  32247314330, 31989471750, 31731080480, 31472136791, 31212636871, 30952570393, 30691939913, 30430741462, 30168970981, 29906624357,
  29643697410, 29380185893, 29116085484, 28851384865, 28586086504, 28320185858, 28053678303, 27786559134, 27518823565, 27250554496,
  26981820299, 26712439631, 26442422098, 26171747416, 25900410078, 25628419865, 25355755683, 25082411732, 24808477122, 24533850654,
  24258526140, 23982497296, 23705757679, 23428300724, 23150119747, 22871225037, 22591592424, 22311214778, 22030084774, 21748212958,
  21465573640, 21182159021, 20897979800, 20613009029, 20327295890, 20040793514, 19753473634, 19465327234, 19176345024, 18886517495,
  18595855746, 18304328851, 18011926516, 17718638186, 17424452967, 17129382155, 16833391720, 16536469790, 16238604160, 15939816554,
  15640077803, 15339322506, 15037591191, 14734857364, 14431083890, 14126296604, 13820435323, 13513535446, 13205522551, 12896417812,
  12586192408, 12274825486, 11962301104, 11648594954, 11333681523, 11017541875, 10700152335, 10381488360, 10061526179, 9740233433,
  9417606032, 9093588588, 8768149211, 8441254277, 8112867980, 7782952048, 7451466616, 7118368036, 6783610780, 6447145396,
  6108930312, 5768893525, 5426973077, 5083101761, 4737205851, 4389204421, 4039008770, 3686520012, 3331632195, 2974213747,
  2614123107, 2251197404, 1885246030, 1516045031, 1143320599, 766737373, 385867725, 0]

private def c170_m0 : List Nat :=
[0, 295669853, 590734992, 885195355, 1179050880, 1472301505, 1764947168, 2056987808, 2348423363, 2639253772,
  2929478974, 3219098907, 3508113511, 3796522726, 4084326491, 4371524745, 4658117429, 4944104482, 5229485844, 5514261456,
  5798431259, 6081995192, 6364953197, 6647305215, 6929051187, 7210191054, 7490724758, 7770652240, 8049973442, 8328688306,
  8606796774, 8884298789, 9161194293, 9437483229, 9713165540, 9988241168, 10262710057, 10536572151, 10809827393, 11082475727,
  11354517097, 11625951447, 11896778721, 12166998864, 12436611820, 12705617535, 12974015953, 13241807020, 13508990681, 13775566882,
  14041535569, 14306896688, 14571650186, 14835796008, 15099334102, 15362264414, 15624586891, 15886301481, 16147408131, 16407906789,
  16667797403, 16927079921, 17185754291, 17443820462, 17701278382, 17958128001, 18214369267, 18470002130, 18725026540, 18979442446,
  19233249799, 19486448549, 19739038646, 19991020041, 20242392684, 20493156527, 20743311521, 20992857618, 21241794769, 21490122927,
  21737842044, 21984952072, 22231452964, 22477344672, 22722627150, 22967300351, 23211364229, 23454818737, 23697663830, 23939899461,
  24181525585, 24422542157, 24662949132, 24902746464, 25141934109, 25380512023, 25618480161, 25855838479, 26092586933, 26328725480,
  26564254077, 26799172680, 27033481246, 27267179732, 27500268096, 27732746296, 27964614289, 28195872034, 28426519488, 28656556610,
  28885983359, 29114799694, 29343005574, 29570600957, 29797585804, 30023960074, 30249723726, 30474876721, 30699419018, 30923350578,
  31146671362, 31369381330, 31591480442, 31812968660, 32033845945, 32254112257, 32473767558, 32692811810, 32911244974, 33129067012,
  33346277885, 33562877556, 33778865987, 33994243139, 34209008976, 34423163459, 34636706551, 34849638215, 35061958414, 35273667111,
  35484764268, 35695249849, 35905123817, 36114386136, 36323036769, 36531075680, 36738502832, 36945318190, 37151521717, 37357113378,
  37562093137, 37766460959, 37970216808, 38173360649, 38375892447, 38577812167, 38779119775, 38979815236, 39179898515, 39379369578,
  39578228391, 39776474920, 39974109131, 40171130991, 40367540467, 40563337525, 40758522132, 40953094255, 41147053862, 41340400921,
  41533135399, 41725257264, 41916766485, 42107663030, 42297946868, 42487617967, 42676676297, 42865121827, 43052954527, 43240174367,
  43426781317, 43612775347, 43798156428, 43982924531, 44167079627, 44350621687, 44533550684, 44715866589, 44897569374, 45078659012,
  45259135476, 45438998739, 45618248775, 45796885557, 45974909060, 46152319257, 46329116124, 46505299635, 46680869766, 46855826492,
  47030169789, 47203899634, 47377016003, 47549518873, 47721408221, 47892684025, 48063346262, 48233394911, 48402829951, 48571651360,
  48739859118, 48907453204, 49074433599, 49240800282, 49406553235, 49571692438, 49736217872, 49900129520, 50063427363, 50226111384,
  50388181566, 50549637892, 50710480345, 50870708909, 51030323568, 51189324307, 51347711110, 51505483963, 51662642851, 51819187761,
  51975118678, 52130435589, 52285138481, 52439227341, 52592702157, 52745562916, 52897809607, 53049442218, 53200460738, 53350865156,
  53500655462, 53649831645, 53798393696, 53946341604, 54093675360, 54240394955, 54386500380, 54531991627, 54676868687, 54821131552,
  54964780214, 55107814665, 55250234898, 55392040905, 55533232680, 55673810215, 55813773504, 55953122540, 56091857317, 56229977828,
  56367484067, 56504376029, 56640653707, 56776317095, 56911366188, 57045800979, 57179621463, 57312827635, 57445419488, 57577397017,
  57708760216, 57839509080, 57969643602, 58099163777, 58228069598, 58356361059, 58484038154, 58611100876, 58737549218, 58863383173,
  58988602734, 59113207893, 59237198642, 59360574973, 59483336877, 59605484345, 59727017367, 59847935933, 59968240032, 60087929653,
  60207004784, 60325465413, 60443311526, 60560543109, 60677160148, 60793162627, 60908550532, 61023323847, 61137482556, 61251026643,
  61363956092, 61476270887, 61587971011, 61699056447, 61809527179, 61919383190, 62028624464, 62137250984, 62245262735, 62352659700,
  62459441864, 62565609211, 62671161726, 62776099394, 62880422201, 62984130133, 63087223176, 63189701316, 63291564542, 63392812841,
  63493446201, 63593464612, 63692868063, 63791656544, 63889830046, 63987388561, 64084332080, 64180660597, 64276374105, 64371472599,
  64465956073, 64559824524, 64653077948, 64745716342, 64837739705, 64929148036, 65019941334, 65110119601, 65199682838, 65288631047,
  65376964232, 65464682397, 65551785547, 65638273688, 65724146827, 65809404972, 65894048132, 65978076316, 66061489534, 66144287798,
  66226471121, 66308039515, 66388992995, 66469331575, 66549055272, 66628164103, 66706658085, 66784537236, 66861801577, 66938451127,
  67014485908, 67089905942, 67164711251, 67238901860, 67312477793, 67385439075, 67457785733, 67529517793, 67600635283, 67671138232,
  67741026668, 67810300622, 67878960124, 67947005206, 68014435900, 68081252239, 68147454256, 68213041985, 68278015461, 68342374719,
  68406119795, 68469250726, 68531767548, 68593670299, 68654959017, 68715633741, 68775694509, 68835141360, 68893974334, 68952193471,
  69009798811, 69066790394, 69123168260, 69178932450, 69234083005, 69288619966, 69342543374, 69395853270, 69448549694, 69500632688,
  69552102292, 69602958546, 69653201491, 69702831167, 69751847614, 69800250871, 69848040977, 69895217970, 69941781888, 69987732769,
  70033070649, 70077795564, 70121907550, 70165406641, 70208292870, 70250566270, 70292226873, 70333274709, 70373709808, 70413532197,
  70452741904, 70491338954, 70529323370, 70566695176, 70603454392, 70639601037, 70675135129, 70710056683, 70744365712, 70778062228,
  70811146240, 70843617756, 70875476779, 70906723312, 70937357354, 70967378902, 70996787950, 71025584489, 71053768507, 71081339989,
  71108298915, 71134645263, 71160379008, 71185500119, 71210008562, 71233904300, 71257187289, 71279857483, 71301914829, 71323359271,
  71344190746, 71364409186, 71384014517, 71403006658, 71421385524, 71439151021, 71456303048, 71472841497, 71488766251, 71504077184,
  71518774161, 71532857057, 71546325754, 71559180148, 71571420146, 71583045662, 71594056621, 71604452954, 71614234602, 71623401513,
  71631953642, 71639890954, 71647213419, 71653921016, 71660013730, 71665491553, 71670354486, 71674602534, 71678235710, 71681254032,
  71683657526, 71685446224, 71686620162, 71687179383, 71687123936, 71686453875, 71685169261, 71683270160, 71680756643, 71677628785,
  71673886667, 71669530374, 71664559996, 71658975626, 71652777362, 71645965306, 71638539565, 71630500248, 71621847468, 71612581342,
  71602701991, 71592209538, 71581104110, 71569385838, 71557054854, 71544111293, 71530555294, 71516386999, 71501606551, 71486214095,
  71470209779, 71453593751, 71436366163, 71418527167, 71400076917, 71381015569, 71361343279, 71341060206, 71320166509, 71298662347,
  71276547881, 71253823272, 71230488682, 71206544273, 71181990206, 71156826644, 71131053749, 71104671683, 71077680607, 71050080682,
  71021872068, 70993054925, 70963629411, 70933595684, 70902953900, 70871704215, 70839846781, 70807381750, 70774309273, 70740629497,
  70706342568, 70671448634, 70635947844, 70599840345, 70563126282, 70525805795, 70487879021, 70449346095, 70410207146, 70370462300,
  70330111682, 70289155413, 70247593609, 70205426380, 70162653833, 70119276069, 70075293184, 70030705269, 69985512408, 69939714682,
  69893312163, 69846304920, 69798693013, 69750476497, 69701655421, 69652229827, 69602199750, 69551565220, 69500326259, 69448482880,
  69396035089, 69342982883, 69289326251, 69235065174, 69180199623, 69124729560, 69068654937, 69011975697, 68954691772, 68896803085,
  68838309547, 68779211060, 68719507514, 68659198787, 68598284746, 68536765244, 68474640123, 68411909210, 68348572321, 68284629257,
  68220079804, 68154923734, 68089160804, 68022790756, 67955813315, 67888228189, 67820035070, 67751233631, 67681823528, 67611804396,
  67541175853, 67469937494, 67398088895, 67325629610, 67252559170, 67178877083, 67104582831, 67029675870, 66954155631, 66878021517,
  66801272900, 66723909123, 66645929497, 66567333299, 66488119772, 66408288120, 66327837509, 66246767063, 66165075861, 66082762936,
  65999827270, 65916267792, 65832083371, 65747272815, 65661834861, 65575768171, 65489071323, 65401742798, 65313780971, 65225184083,
  65135953589, 65046090924, 64955597867, 64864476348, 64772727729, 64680353353, 64587354521, 64493732539, 64399488695, 64304624258,
  64209140479, 64113038564, 64016319726, 63918985160, 63821036043, 63722473532, 63623298739, 63523512731, 63423116609, 63322111511,
  63220498446, 63118278377, 63015452358, 62912021398, 62807986513, 62703348842, 62598109306, 62492268779, 62385828145, 62278788326,
  62171150166, 62062914491, 61954082107, 61844653801, 61734630340, 61624012501, 61512801044, 61400996676, 61288600086, 61175611973,
  61062033017, 60947863940, 60833105382, 60717757866, 60601821960, 60485298211, 60368187696, 60250490461, 60132207024, 60013337882,
  59893883511, 59773844366, 59653220881, 59532013468, 59410222519, 59287848368, 59164891364, 59041351833, 58917230079, 58792526384,
  58667241007, 58541374150, 58414926026, 58287896828, 58160286724, 58032095859, 57903324317, 57773972196, 57644039570, 57513526488,
  57382432977, 57250759036, 57118504642, 56985669745, 56852254229, 56718257993, 56583680910, 56448522827, 56312783564, 56176462914,
  56039561158, 55902078979, 55764015988, 55625371856, 55486146135, 55346338348, 55205948079, 55064974790, 54923417912, 54781277403,
  54638552626, 54495242912, 54351347559, 54206865831, 54061796957, 53916140133, 53769894618, 53623059535, 53475633969, 53327616968,
  53179007647, 53029804976, 52880007885, 52729615372, 52578626284, 52427039763, 52274854681, 52122069750, 51968683637, 51814694961,
  51660102295, 51504904284, 51349099400, 51192686063, 51035662641, 50878027446, 50719778868, 50560915106, 50401434298, 50241334524,
  50080614001, 49919270785, 49757302559, 49594707259, 49431482677, 49267626398, 49103136175, 48938009419, 48772243765, 48605836424,
  48438784748, 48271085935, 48102737078, 47933735191, 47764077164, 47593759755, 47422779630, 47251133335, 47078817291, 46905827802,
  46732161003, 46557813027, 46382779704, 46207056701, 46030639513, 45853523450, 45675703626, 45497174948, 45317932097, 45137969517,
  44957281394, 44775861704, 44593704034, 44410801644, 44227147440, 44042733934, 43857553208, 43671596868, 43484855987, 43297321068,
  43108981896, 42919827482, 42729845946, 42539024355, 42347348535, 42154802785, 41961369523, 41767028756, 41571756421, 41376096285,
  41180046608, 40983667229, 40786985394, 40589906682, 40392429290, 40194547129, 39996262624, 39797573916, 39598479125, 39398976350,
  39199059284, 38998730378, 38797987671, 38596829182, 38395252909, 38193252306, 37990820744, 37787965265, 37584692996, 37380983326,
  37176829396, 36972247753, 36767231506, 36561783194, 36355924506, 36149619667, 35942861533, 35735652596, 35528000283, 35319892389,
  35111326484, 34902300100, 34692810759, 34482855941, 34272438201, 34061554989, 33850198552, 33638366234, 33426060623, 33213279030,
  33000029376, 32786298279, 32572066751, 32357342731, 32142123336, 31926499259, 31710296196, 31493594430, 31276390946, 31058682689,
  30840466560, 30621739418, 30402498078, 30182739311, 29962453938, 29741644544, 29520307757, 29298440156, 29076038271, 28853098578,
  28629611311, 28405579040, 28180998079, 27955864699, 27730175087, 27503918918, 27277098747, 27049710605, 26821750432, 26593214116,
  26364097478, 26134396269, 25904106169, 25673215859, 25441727807, 25209637470, 24976940224, 24743631364, 24509706103, 24275247342,
  24040323454, 23804753095, 23568545871, 23331681497, 23094154467, 22855974563, 22617120689, 22377587046, 22137462744, 21896646584,
  21655132378, 21412913843, 21169984534, 20926337888, 20681967220, 20436882819, 20191060515, 19944493177, 19697173481, 19449111973,
  19200282964, 18950678654, 18700309742, 18449149280, 18197246450, 17944554383, 17691044812, 17436708720, 17181536818, 16925519598,
  16668668157, 16410951571, 16152359545, 15892881524, 15632506614, 15371246111, 15109065985, 14845954364, 14581899042, 14316921744,
  14050993301, 13784048312, 13516127305, 13247203787, 12977240621, 12706263644, 12434212672, 12161123104, 11886920518, 11611626088,
  11335210993, 11057654380, 10778940306, 10499044464, 10217941341, 9935612001, 9652032769, 9367179103, 9081027231, 8793544793,
  8504727700, 8214520565, 7922891497, 7629806872, 7335230884, 7039125261, 6741450137, 6442161865, 6141214917, 5838559842,
  5534155067, 5227928588, 4919818449, 4609757442, 4297671841, 3983480720, 3667095378, 3348416928, 3027339420, 2703731281,
  2377450949, 2048335555, 1716194489, 1380803799, 1041889675, 699116757, 352057417, 0]

private def c170_out : List Nat :=
[0, 292124030, 583647671, 874570894, 1164893670, 1454615970, 1743737765, 2032259027, 2320179727, 2607499836,
  2894219326, 3180338169, 3465856336, 3750773799, 4035090529, 4318806499, 4601921680, 4884436045, 5166349565, 5447662213,
  5728373961, 6008484781, 6287994645, 6566903526, 6845211396, 7122918228, 7400023995, 7676528669, 7952432224, 8227734632,
  8502435866, 8776535899, 9050034704, 9322932255, 9595228524, 9866923486, 10138017113, 10408509380, 10678400259, 10947689725,
  11216377752, 11484464313, 11751949382, 12018832934, 12285114943, 12550795383, 12815874228, 13080351453, 13344227033, 13607500942,
  13870173155, 14132243647, 14393712392, 14654579366, 14914844545, 15174507903, 15433569416, 15692029059, 15949886808, 16207142639,
  16463796527, 16719848448, 16975298379, 17230146295, 17484392173, 17738035989, 17991077720, 18243517342, 18495354832, 18746590167,
  18997223324, 19247254280, 19496683012, 19745509497, 19993733712, 20241355636, 20488375245, 20734792518, 20980607432, 21225819966,
  21470430097, 21714437804, 21957843065, 22200645858, 22442846163, 22684443957, 22925439220, 23165831930, 23405622067, 23644809610,
  23883394538, 24121376830, 24358756466, 24595533426, 24831707689, 25067279235, 25302248044, 25536614096, 25770377372, 26003537851,
  26236095514, 26468050342, 26699402315, 26930151414, 27160297620, 27389840913, 27618781275, 27847118687, 28074853130, 28301984585,
  28528513034, 28754438458, 28979760838, 29204480157, 29428596396, 29652109536, 29875019560, 30097326450, 30319030187, 30540130754,
  30760628132, 30980522304, 31199813252, 31418500959, 31636585406, 31854066576, 32070944451, 32287219013, 32502890245, 32717958129,
  32932422648, 33146283784, 33359541520, 33572195838, 33784246720, 33995694149, 34206538107, 34416778577, 34626415542, 34835448984,
  35043878885, 35251705228, 35458927996, 35665547171, 35871562736, 36076974673, 36281782965, 36485987595, 36689588545, 36892585798,
  37094979337, 37296769145, 37497955204, 37698537498, 37898516009, 38097890720, 38296661614, 38494828674, 38692391883, 38889351225,
  39085706682, 39281458238, 39476605876, 39671149579, 39865089331, 40058425116, 40251156917, 40443284718, 40634808502, 40825728254,
  41016043957, 41205755595, 41394863153, 41583366615, 41771265966, 41958561189, 42145252270, 42331339193, 42516821944, 42701700507,
  42885974867, 43069645010, 43252710921, 43435172586, 43617029991, 43798283121, 43978931963, 44158976503, 44338416727, 44517252622,
  44695484174, 44873111371, 45050134199, 45226552646, 45402366700, 45577576348, 45752181578, 45926182378, 46099578737, 46272370642,
  46444558083, 46616141048, 46787119527, 46957493509, 47127262983, 47296427940, 47464988369, 47632944260, 47800295604, 47967042392,
  48133184614, 48298722262, 48463655327, 48627983800, 48791707673, 48954826939, 49117341590, 49279251618, 49440557016, 49601257777,
  49761353894, 49920845361, 50079732172, 50238014320, 50395691800, 50552764606, 50709232733, 50865096175, 51020354928, 51175008987,
  51329058348, 51482503006, 51635342958, 51787578200, 51939208728, 52090234539, 52240655630, 52390471997, 52539683639, 52688290552,
  52836292734, 52983690183, 53130482897, 53276670875, 53422254114, 53567232613, 53711606371, 53855375386, 53998539658, 54141099185,
  54283053967, 54424404003, 54565149293, 54705289835, 54844825630, 54983756677, 55122082976, 55259804527, 55396921329, 55533433382,
  55669340686, 55804643241, 55939341047, 56073434103, 56206922410, 56339805967, 56472084773, 56603758829, 56734828133, 56865292685,
  56995152484, 57124407529, 57253057819, 57381103353, 57508544129, 57635380145, 57761611399, 57887237888, 58012259610, 58136676561,
  58260488739, 58383696139, 58506298757, 58628296588, 58749689627, 58870477868, 58990661304, 59110239928, 59229213733, 59347582711,
  59465346852, 59582506146, 59699060583, 59815010151, 59930354838, 60045094631, 60159229518, 60272759485, 60385684518, 60498004603,
  60609719725, 60720829870, 60831335022, 60941235167, 61050530289, 61159220373, 61267305404, 61374785366, 61481660244, 61587930023,
  61693594688, 61798654224, 61903108617, 62006957851, 62110201913, 62212840789, 62314874465, 62416302928, 62517126165, 62617344163,
  62716956911, 62815964397, 62914366610, 63012163539, 63109355175, 63205941508, 63301922529, 63397298229, 63492068601, 63586233638,
  63679793334, 63772747682, 63865096678, 63956840317, 64047978596, 64138511511, 64228439061, 64317761243, 64406478057, 64494589503,
  64582095582, 64668996295, 64755291645, 64840981634, 64926066267, 65010545548, 65094419483, 65177688078, 65260351340, 65342409276,
  65423861896, 65504709209, 65584951225, 65664587955, 65743619411, 65822045606, 65899866553, 65977082267, 66053692762, 66129698054,
  66205098160, 66279893096, 66354082881, 66427667534, 66500647074, 66573021521, 66644790896, 66715955221, 66786514518, 66856468809,
  66925818118, 66994562470, 67062701889, 67130236400, 67197166030, 67263490805, 67329210752, 67394325899, 67458836274, 67522741906,
  67586042824, 67648739058, 67710830638, 67772317595, 67833199959, 67893477762, 67953151035, 68012219810, 68070684119, 68128543995,
  68185799470, 68242450577, 68298497348, 68353939816, 68408778014, 68463011975, 68516641732, 68569667317, 68622088763, 68673906103,
  68725119368, 68775728591, 68825733803, 68875135035, 68923932319, 68972125685, 69019715163, 69066700782, 69113082571, 69158860558,
  69204034770, 69248605234, 69292571976, 69335935021, 69378694393, 69420850115, 69462402208, 69503350693, 69543695590, 69583436916,
  69622574689, 69661108923, 69699039633, 69736366830, 69773090525, 69809210727, 69844727442, 69879640676, 69913950431, 69947656708,
  69980759505, 70013258818, 70045154641, 70076446965, 70107135779, 70137221068, 70166702815, 70195580999, 70223855597, 70251526582,
  70278593924, 70305057589, 70330917539, 70356173733, 70380826125, 70404874665, 70428319299, 70451159967, 70473396606, 70495029146,
  70516057513, 70536481627, 70556301401, 70575516743, 70594127555, 70612133730, 70629535155, 70646331709, 70662523263, 70678109679,
  70693090809, 70707466514, 70721236665, 70734401143, 70746959842, 70758912664, 70770259519, 70781000325, 70791135008, 70800663503,
  70809585751, 70817901702, 70825611313, 70832714547, 70839211375, 70845101776, 70850385733, 70855063238, 70859134289, 70862598888,
  70865457047, 70867708781, 70869354111, 70870393065, 70870825675, 70870651980, 70869872025, 70868485860, 70866493539, 70863895122,
  70860690673, 70856880261, 70852463958, 70847441842, 70841813995, 70835580501, 70828741449, 70821296932, 70813247047, 70804591893,
  70795331574, 70785466196, 70774995868, 70763920704, 70752240818, 70739956329, 70727067356, 70713574025, 70699476461, 70684774791,
  70669469145, 70653559653, 70637046448, 70619929665, 70602209440, 70583885911, 70564959216, 70545429494, 70525296887, 70504561535,
  70483223581, 70461283168, 70438740438, 70415595535, 70391848602, 70367499783, 70342549221, 70316997058, 70290843438, 70264088502,
  70236732392, 70208775248, 70180217210, 70151058416, 70121299004, 70090939110, 70059978868, 70028418410, 69996257867, 69963497368,
  69930137040, 69896177011, 69861617411, 69826458368, 69790700007, 69754342449, 69717385811, 69679830209, 69641675753, 69602922549,
  69563570703, 69523620316, 69483071484, 69441924299, 69400178847, 69357835210, 69314893464, 69271353681, 69227215926, 69182480259,
  69137146733, 69091215397, 69044686292, 68997559454, 68949834911, 68901512685, 68852592793, 68803075244, 68752960040, 68702247176,
  68650936637, 68599028401, 68546522437, 68493418706, 68439717160, 68385417740, 68330520379, 68275025001, 68218931518, 68162239833,
  68104949838, 68047061414, 67988574433, 67929488753, 67869804220, 67809520668, 67748637919, 67687155782, 67625074052, 67562392510,
  67499110923, 67435229044, 67370746610, 67305663343, 67239978949, 67173693116, 67106805517, 67039315805, 66971223616, 66902528567,
  66833230255, 66763328257, 66692822129, 66621711405, 66549995597, 66477674193, 66404746656, 66331212424, 66257070907, 66182321489,
  66106963523, 66030996332, 65954419209, 65877231411, 65799432162, 65721020647, 65641996012, 65562357362, 65482103758, 65401234213,
  65319747690, 65237643099, 65154919290, 65071575052, 64987609103, 64903020086, 64817806560, 64731966988, 64645499725, 64558402993,
  64470678215, 64382326793, 64293350474, 64203751154, 64113530164, 64022688816, 63931228377, 63839150123, 63746455310, 63653145177,
  63559220943, 63464683783, 63369534880, 63273775399, 63177406485, 63080429266, 62982844824, 62884654195, 62785858452, 62686458703,
  62586455928, 62485851060, 62384645126, 62282839105, 62180433985, 62077430876, 61973830671, 61869634216, 61764842367, 61659456018,
  61553475986, 61446903069, 61339738046, 61231981677, 61123634702, 61014697873, 60905171921, 60795057527, 60684355354, 60573066075,
  60461190344, 60348728858, 60235682229, 60122050957, 60007835583, 59893036629, 59777655148, 59661691160, 59545145159, 59428017616,
  59310308984, 59192019693, 59073150152, 58953700750, 58833671855, 58713063777, 58591876841, 58470111350, 58347767585, 58224845804,
  58101346244, 57977269083, 57852614512, 57727382700, 57601573793, 57475187914, 57348225125, 57220685501, 57092569094, 56963875932,
  56834606019, 56704759334, 56574335831, 56443335439, 56311758021, 56179603455, 56046871593, 55913562261, 55779675258, 55645210356,
  55510167816, 55374548300, 55238351400, 55101576765, 54964223929, 54826292394, 54687781724, 54548691362, 54409020719, 54268769733,
  54127937749, 53986524078, 53844527999, 53701948757, 53558785562, 53415037590, 53270704083, 53125784145, 52980276843, 52834181206,
  52687496331, 52540221170, 52392354634, 52243895704, 52094843209, 51945196274, 51794953752, 51644114339, 51492676683, 51340639387,
  51188001006, 51034760169, 50880915330, 50726464893, 50571407208, 50415740571, 50259463356, 50102573744, 49945069858, 49786949760,
  49628211652, 49468853574, 49308873194, 49148268430, 48987037059, 48825176650, 48662684941, 48499559327, 48335797428, 48171396439,
  48006353698, 47840666387, 47674331582, 47507346284, 47339707368, 47171411577, 47002455562, 46832835855, 46662548862, 46491590873,
  46319958007, 46147646384, 45974651819, 45800969966, 45626596305, 45451526133, 45275754549, 45099276447, 44922086494, 44744179120,
  44565548498, 44386188589, 44206092968, 44025254882, 43843667223, 43661322490, 43478212752, 43294329601, 43109664098, 42924206733,
  42737947278, 42550874732, 42362977202, 42174241742, 41984654166, 41794198760, 41602857930, 41410611670, 41217435906, 41023872341,
  40829919235, 40635636427, 40441051163, 40246069022, 40050688201, 39854902611, 39658714677, 39462122540, 39265124320, 39067718116,
  38869897621, 38671665286, 38473019150, 38273957232, 38074477530, 37874573498, 37674238507, 37473479599, 37272303901, 37070690802,
  36868633443, 36666148371, 36463228695, 36259876954, 36056114837, 35851906569, 35647245006, 35442132640, 35236576898, 35030565575,
  34824096241, 34617166428, 34409773658, 34201915411, 33993594242, 33784807601, 33575547735, 33365811988, 33155602948, 32944917927,
  32733764844, 32522130318, 32309995361, 32097367913, 31884245089, 31670717583, 31456611091, 31242005896, 31026898983, 30811287297,
  30595167739, 30378537168, 30161392399, 29943730203, 29725541401, 29506828578, 29287588362, 29067817332, 28847512018, 28626668896,
  28405278200, 28183342500, 27960858110, 27737821301, 27514228260, 27290068662, 27065345062, 26840053491, 26614189890, 26387750146,
  26160730079, 25933125441, 25704931912, 25476138173, 25246746692, 25016752926, 24786152251, 24554939962, 24323111272, 24090749082,
  23857921765, 23624447977, 23390337324, 23155569521, 22920139063, 22684055730, 22447298428, 22209861356, 21971833626, 21733114037,
  21493696402, 21253574438, 21012741700, 20771191625, 20528917528, 20285929698, 20042203965, 19797733199, 19552510075, 19306545138,
  19059812700, 18812304961, 18564032620, 18314968729, 18065162470, 17814566974, 17563153974, 17310914454, 17057839124, 16803918475,
  16549163605, 16293543590, 16037048135, 15779666685, 15521388346, 15262224414, 15002140859, 14741125809, 14479167058, 14216286331,
  13952454460, 13687606042, 13421781606, 13154954659, 12887088064, 12618207658, 12348253257, 12077260260, 11805154245, 11531956386,
  11257637862, 10982177820, 10705560317, 10427761047, 10148754495, 9868521726, 9587039066, 9304281971, 9020226670, 8734840804,
  8448120282, 8160009718, 7870477221, 7579489167, 7287009750, 6993000698, 6697422145, 6400230444, 6101380067, 5800821563,
  5498513359, 5194383451, 4888369883, 4580405447, 4270416417, 3958321867, 3644033096, 3327451217, 3008470280, 2686958712,
  2362774951, 2035756128, 1705711633, 1372417514, 1035599961, 694923614, 349960845, 0]

private def c171_out : List Nat :=
[0, 289341688, 578087440, 866237241, 1153791079, 1440748939, 1727110807, 2012876670, 2298046514, 2582620325,
  2866598090, 3149979795, 3432765426, 3714954970, 3996548413, 4277545742, 4557946944, 4837752004, 5116960910, 5395573648,
  5673590204, 5951010565, 6227834718, 6504062650, 6779694347, 7054729797, 7329168986, 7603011900, 7876258527, 8148908854,
  8420962868, 8692420555, 8963281903, 9233546899, 9503215530, 9772287783, 10040763646, 10308643105, 10575926148, 10842612763,
  11108702937, 11374196657, 11639093911, 11903394686, 12167098970, 12430206750, 12692718015, 12954632752, 13215950948, 13476672592,
  13736797672, 13996326175, 14255258090, 14513593405, 14771332108, 15028474187, 15285019630, 15540968426, 15796320563, 16051076030,
  16305234815, 16558796906, 16811762293, 17064130964, 17315902908, 17567078113, 17817656569, 18067638264, 18317023188, 18565811329,
  18814002677, 19061597221, 19308594950, 19554995854, 19800799922, 20046007144, 20290617509, 20534631007, 20778047627, 21020867359,
  21263090193, 21504716119, 21745745127, 21986177208, 22226012351, 22465250546, 22703891784, 22941936054, 23179383348, 23416233655,
  23652486966, 23888143272, 24123202563, 24357664830, 24591530064, 24824798255, 25057469395, 25289543474, 25521020483, 25751900413,
  25982183256, 26211869002, 26440957642, 26669449168, 26897343571, 27124640842, 27351340972, 27577443953, 27802949776, 28027858432,
  28252169913, 28475884210, 28699001315, 28921521219, 29143443914, 29364769391, 29585497641, 29805628656, 30025162427, 30244098946,
  30462438204, 30680180193, 30897324904, 31113872328, 31329822457, 31545175281, 31759930792, 31974088982, 32187649841, 32400613361,
  32612979532, 32824748346, 33035919794, 33246493866, 33456470554, 33665849849, 33874631741, 34082816221, 34290403280, 34497392909,
  34703785098, 34909579838, 35114777120, 35319376935, 35523379273, 35726784125, 35929591481, 36131801332, 36333413668, 36534428480,
  36734845758, 36934665493, 37133887676, 37332512296, 37530539345, 37727968813, 37924800690, 38121034967, 38316671635, 38511710684,
  38706152105, 38899995888, 39093242024, 39285890504, 39477941319, 39669394459, 39860249915, 40050507678, 40240167739, 40429230089,
  40617694719, 40805561620, 40992830784, 41179502201, 41365575863, 41551051762, 41735929889, 41920210235, 42103892792, 42286977552,
  42469464507, 42651353649, 42832644971, 43013338464, 43193434121, 43372931934, 43551831896, 43730133999, 43907838237, 44084944602,
  44261453088, 44437363688, 44612676395, 44787391203, 44961508105, 45135027096, 45307948169, 45480271319, 45651996540, 45823123826,
  45993653172, 46163584573, 46332918024, 46501653520, 46669791057, 46837330630, 47004272235, 47170615867, 47336361523, 47501509199,
  47666058891, 47830010596, 47993364311, 48156120032, 48318277757, 48479837483, 48640799208, 48801162929, 48960928644, 49120096352,
  49278666050, 49436637737, 49594011412, 49750787073, 49906964719, 50062544350, 50217525965, 50371909563, 50525695144, 50678882707,
  50831472253, 50983463782, 51134857294, 51285652789, 51435850268, 51585449732, 51734451182, 51882854618, 52030660042, 52177867455,
  52324476858, 52470488253, 52615901641, 52760717024, 52904934403, 53048553781, 53191575159, 53333998539, 53475823923, 53617051313,
  53757680711, 53897712119, 54037145539, 54175980974, 54314218425, 54451857894, 54588899384, 54725342896, 54861188432, 54996435994,
  55131085584, 55265137204, 55398590854, 55531446537, 55663704253, 55795364004, 55926425790, 56056889612, 56186755470, 56316023365,
  56444693296, 56572765263, 56700239265, 56827115302, 56953393371, 57079073471, 57204155600, 57328639755, 57452525933, 57575814130,
  57698504342, 57820596564, 57942090791, 58062987016, 58183285233, 58302985434, 58422087611, 58540591755, 58658497856, 58775805903,
  58892515885, 59008627790, 59124141606, 59239057320, 59353374918, 59467094387, 59580215713, 59692738881, 59804663876, 59915990684,
  60026719290, 60136849679, 60246381836, 60355315745, 60463651392, 60571388761, 60678527837, 60785068605, 60891011050, 60996355158,
  61101100914, 61205248304, 61308797314, 61411747931, 61514100141, 61615853931, 61717009288, 61817566200, 61917524656, 62016884644,
  62115646154, 62213809175, 62311373697, 62408339711, 62504707208, 62600476180, 62695646620, 62790218520, 62884191874, 62977566677,
  63070342923, 63162520608, 63254099728, 63345080280, 63435462261, 63525245670, 63614430506, 63703016768, 63791004457, 63878393574,
  63965184121, 64051376101, 64136969517, 64221964373, 64306360674, 64390158425, 64473357633, 64555958305, 64637960449, 64719364073,
  64800169187, 64880375800, 64959983923, 65038993568, 65117404747, 65195217473, 65272431760, 65349047622, 65425065074, 65500484132,
  65575304812, 65649527131, 65723151107, 65796176758, 65868604103, 65940433161, 66011663953, 66082296500, 66152330823, 66221766943,
  66290604883, 66358844667, 66426486317, 66493529858, 66559975314, 66625822711, 66691072074, 66755723428, 66819776800, 66883232217,
  66946089706, 67008349294, 67070011008, 67131074877, 67191540928, 67251409190, 67310679691, 67369352460, 67427427526, 67484904917,
  67541784662, 67598066790, 67653751329, 67708838308, 67763327756, 67817219700, 67870514169, 67923211191, 67975310793, 68026813002,
  68077717845, 68128025348, 68177735537, 68226848438, 68275364075, 68323282472, 68370603652, 68417327638, 68463454452, 68508984114,
  68553916645, 68598252063, 68641990387, 68685131633, 68727675817, 68769622953, 68810973054, 68851726131, 68891882195, 68931441254,
  68970403315, 69008768383, 69046536462, 69083707553, 69120281656, 69156258768, 69191638885, 69226422000, 69260608103, 69294197182,
  69327189224, 69359584211, 69391382124, 69422582940, 69453186633, 69483193174, 69512602531, 69541414668, 69569629547, 69597247124,
  69624267352, 69650690180, 69676515553, 69701743411, 69726373690, 69750406321, 69773841229, 69796678335, 69818917553, 69840558792,
  69861601955, 69882046938, 69901893630, 69921141913, 69939791662, 69957842742, 69975295011, 69992148317, 70008402516, 70024057474,
  70039113065, 70053569175, 70067425700, 70080682545, 70093339622, 70105396852, 70116854163, 70127711491, 70137968779, 70147625977,
  70156683042, 70165139938, 70172996636, 70180253114, 70186909356, 70192965352, 70198421098, 70203276596, 70207531855, 70211186889,
  70214241717, 70216696364, 70218550860, 70219805240, 70220459546, 70220513825, 70219968127, 70218822508, 70217077028, 70214731751,
  70211786746, 70208242085, 70204097845, 70199354105, 70194010949, 70188068465, 70181526742, 70174385875, 70166645961, 70158307099,
  70149369393, 70139832949, 70129697875, 70118964282, 70107632283, 70095701996, 70083173539, 70070047031, 70056322593, 70042000349,
  70027080423, 70011562942, 69995448033, 69978735825, 69961426449, 69943520035, 69925016714, 69905916619, 69886219884, 69865926641,
  69845037024, 69823551167, 69801469204, 69778791269, 69755517495, 69731648015, 69707182962, 69682122468, 69656466664, 69630215680,
  69603369646, 69575928690, 69547892939, 69519262518, 69490037550, 69460218158, 69429804462, 69398796580, 69367194627, 69334998721,
  69302208981, 69268825524, 69234848464, 69200277910, 69165113970, 69129356746, 69093006338, 69056062842, 69018526351, 68980396955,
  68941674739, 68902359783, 68862452163, 68821951949, 68780859205, 68739173992, 68696896364, 68654026369, 68610564049, 68566509441,
  68521862576, 68476623477, 68430792162, 68384368642, 68337352921, 68289744999, 68241544865, 68192752503, 68143367888, 68093390986,
  68042821755, 67991660145, 67939906097, 67887559542, 67834620402, 67781088589, 67726964005, 67672246542, 67616936082, 67561032495,
  67504535643, 67447445373, 67389761521, 67331483912, 67272612357, 67213146655, 67153086590, 67092431935, 67031182447, 66969337869,
  66906897929, 66843862340, 66780230798, 66716002984, 66651178560, 66585757172, 66519738446, 66453121992, 66385907398, 66318094233,
  66249682045, 66180670362, 66111058687, 66040846501, 65970033261, 65898618397, 65826601314, 65753981389, 65680757969, 65606930373,
  65532497887, 65457459764, 65381815222, 65305563443, 65228703569, 65151234702, 65073155899, 64994466171, 64915164480, 64835249733,
  64754720781, 64673576411, 64591815342, 64509436219, 64426437603, 64342817960, 64258575649, 64173708899, 64088219104, 64002107640,
  63915375864, 63828025475, 63740058323, 63651475693, 63562278854, 63472469030, 63382047452, 63291015335, 63199373874, 63107124247,
  63014267587, 62920805036, 62826737718, 62732066737, 62636793181, 62540918092, 62444442467, 62347367340, 62249693778, 62151422724,
  62052555073, 61953091814, 61853033887, 61752382244, 61651137957, 61549301882, 61446874830, 61343857620, 61240251110, 61136056083,
  61031273301, 60925903509, 60819947433, 60713405779, 60606279264, 60498568586, 60390274394, 60281397318, 60171937998, 60061897056,
  59951275156, 59840072880, 59728290696, 59615929114, 59502988626, 59389470251, 59275373983, 59160700284, 59045449597, 58929622345,
  58813218929, 58696239731, 58578685110, 58460555406, 58341850902, 58222571895, 58102718661, 57982291453, 57861290503, 57739716022,
  57617568162, 57494847088, 57371552944, 57247685851, 57123245906, 56998233146, 56872647623, 56746489364, 56619758374, 56492454633,
  56364578097, 56236128697, 56107106339, 55977510863, 55847342126, 55716599958, 55585284163, 55453394519, 55320930777, 55187893175,
  55054282348, 54920097868, 54785339366, 54650006355, 54514098320, 54377614806, 54240555236, 54102919004, 53964706029, 53825915637,
  53686547122, 53546599747, 53406072740, 53264965296, 53123276575, 52981005803, 52838152068, 52694714422, 52550691881, 52406083526,
  52260888295, 52115105087, 51968732868, 51821770454, 51674216955, 51526071212, 51377331908, 51227997681, 51078067122, 50927538775,
  50776411257, 50624683013, 50472352436, 50319417867, 50165877594, 50011729980, 49856973198, 49701605364, 49545624532, 49389028896,
  49231816488, 49073984971, 48915532258, 48756456118, 48596754118, 48436423988, 48275463122, 48113869134, 47951639218, 47788770708,
  47625260784, 47461106522, 47296304922, 47130852858, 46964747073, 46797984220, 46630560832, 46462473319, 46293717973, 46124290918,
  45954188277, 45783405872, 45611939364, 45439784240, 45266935806, 45093389172, 44919139242, 44744180695, 44568507976, 44392115271,
  44214996559, 44037145433, 43858555160, 43679218654, 43499128439, 43318276610, 43136654789, 42954254069, 42771064975, 42587077319,
  42402280144, 42216661604, 42030208809, 41842907634, 41654742435, 41465695699, 41275747515, 41084873925, 40893614266, 40701966806,
  40509929805, 40317563102, 40124893942, 39931827905, 39738363188, 39544493702, 39350221873, 39155545841, 38960463725, 38764973625,
  38569069234, 38372753003, 38176022972, 37978877158, 37781313560, 37583325633, 37384906746, 37186063943, 36986804350, 36787107355,
  36586966100, 36386397133, 36185393561, 35983957924, 35782111912, 35579819749, 35377074291, 35173878029, 34970238392, 34766143174,
  34561589945, 34356576236, 34151099570, 33945157428, 33738752363, 33531881827, 33324538066, 33116718424, 32908425489, 32699656572,
  32490419594, 32280701172, 32070482319, 31859770975, 31648564256, 31436952854, 31224762466, 31012073375, 30798882567, 30585186985,
  30370983532, 30156269066, 29941040402, 29725294310, 29509021613, 29292224894, 29074900782, 28857045856, 28638656646, 28419729628,
  28200255037, 27980235441, 27759667155, 27538546450, 27316869514, 27094626020, 26871818524, 26648443057, 26424495560, 26199971920,
  25974867957, 25749179424, 25522901999, 25296024364, 25068548987, 24840471325, 24611786754, 24382490569, 24152577984, 23922131899,
  23691220687, 23459663003, 23227468454, 22994616756, 22761102402, 22526935173, 22292093975, 22056573008, 21820461382, 21583657898,
  21346156368, 21107950509, 20869033876, 20629399905, 20389041912, 20147970186, 19906160557, 19663605895, 19420298875, 19176250043,
  18931433709, 18685842074, 18439485837, 18192338050, 17944447895, 17695768503, 17446271607, 17195948191, 16944788965, 16692784421,
  16439945656, 16186241745, 15931662394, 15676197049, 15419834814, 15162586986, 14904419535, 14645320589, 14385277943, 14124313321,
  13862397554, 13599465241, 13335556910, 13070646067, 12804695577, 12537731275, 12269692978, 12000616085, 11730426174, 11459144419,
  11186741999, 10913198061, 10638496663, 10362613497, 10085523050, 9807206386, 9527639830, 9246798839, 8964659643, 8681189881,
  8396385464, 8110191004, 7822574611, 7533502661, 7242939348, 6950846400, 6657183952, 6361908356, 6064974084, 5766331684,
  5465939584, 5163725781, 4859628317, 4553579985, 4245507059, 3935328613, 3622955946, 3308290172, 2991225339, 2671629875,
  2349362219, 2024259500, 1696131110, 1364753095, 1029851647, 691091405, 348044741, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 967 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 837 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117987915 118902550 1000000 tailC_130_1024 837 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 766654832386 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    766654832386 * 914635 ^ 300 ≤ 2 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 967, (runPrimalTours 967 130 1024 300 (gsInitList180 967)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 967) (b := 130) (epsP := 1024) (s_sub_b := 837) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117987915) (bp := 118902550) (p := 914635) (q := 1000000)
    (D := 1000000000) (A := 766654832386) (B := 2) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 967 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 798) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 967 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 797) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 967 170 44000 5 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 797) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 967 170 44000 19 c169_out = c170_out := by
  have ha0 : runPrimalTours 967 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 967 170 44000 19 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 967 170 44000 t c169_out) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 967 170 44000 14 5 c169_out).trans
        ((congrArg (runPrimalTours 967 170 44000 5) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 967 171 44000 7 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 796) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 967 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 967 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 287937227 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 967 W14_D_FIN W14_EPS_172 (runCone 967 w14OuterCone c171_out) = 287937227 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 287937227 D24 (53304880 * 53304880) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 967 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 967 967 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 967 967 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 967, (gsSchedUQ24_180 967 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 967 w14OuterStages = (runPrimalTours 967 171 W14_EPS_172 7 (runPrimalTours 967 170 W14_EPS_172 19 (runPrimalTours 967 169 W14_EPS_172 1 (runPrimalTours 967 130 W14_EPS_PRE 300 (gsInitList180 967))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 967 w14OuterStages = (runPrimalTours 967 171 44000 7 (runPrimalTours 967 170 44000 19 (runPrimalTours 967 169 44000 1 (runPrimalTours 967 130 1024 300 (gsInitList180 967))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 967, (runPrimalTours 967 169 44000 1 (runPrimalTours 967 130 1024 300 (gsInitList180 967))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 967, (runPrimalTours 967 170 44000 19 (runPrimalTours 967 169 44000 1 (runPrimalTours 967 130 1024 300 (gsInitList180 967)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 967 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 967) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 967) (le_refl 967)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 967) (le_refl 967)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 287937227 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 967 W14_D_FIN W14_EPS_172
            (runCone 967 w14OuterCone (gsSchedUQ24_180 967 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 967 W14_D_FIN W14_EPS_172 (runCone 967 w14OuterCone c171_out) := hmono_n
      _ = 287937227 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((287937227 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((53304880 * 53304880 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
