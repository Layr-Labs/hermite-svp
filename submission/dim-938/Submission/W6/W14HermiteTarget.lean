import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 938` Hermite Multiplier (`gamma = 40988760 / 10000 = 4098.876000`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 169x3 -> 170x17 -> 171x6 -> 172x1` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `279121402` (`gamma_exact = 4098.867552 <= 4098.876000`).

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
def W14_GAMMA_NUM : Nat := 40988760
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 250 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 17 W14_EPS_172
  , .primal 171 6 W14_EPS_172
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
[0, 2366757056, 4728462336, 7085115840, 9436717568, 11783267520, 14124765696, 16461212096, 18792606720, 21118949568,
  23440240640, 25756479936, 28067667456, 30373803200, 32674887168, 34970919360, 37261899776, 39547828416, 41828705280, 44104530368,
  46375303680, 48641025216, 50901694976, 53157312960, 55407879168, 57653393600, 59893856256, 62129267136, 64359626240, 66584933568,
  68805189120, 71020392896, 73230544896, 75435645120, 77635693568, 79830690240, 82020635136, 84205528256, 86385369600, 88560159168,
  90729896960, 92894582976, 95054217216, 97208799680, 99358330368, 101502809280, 103642236416, 105776611776, 107905935360, 110030207168,
  112149427200, 114263595456, 116372711936, 118476776640, 120575789568, 122669750720, 124758660096, 126842517696, 128921323520, 130995077568,
  133063779840, 135127430336, 137186029056, 139239576000, 141288071168, 143331514560, 145369906176, 147403246016, 149431534080, 151454770368,
  153472954880, 155486087616, 157494168576, 159497197760, 161495175168, 163488100800, 165475974656, 167458796736, 169436567040, 171409285568,
  173376952320, 175339567296, 177297130496, 179249641920, 181197101568, 183139509440, 185076865536, 187009169856, 188936422400, 190858623168,
  192775772160, 194687869376, 196594914816, 198496908480, 200393850368, 202285740480, 204172578816, 206054365376, 207931100160, 209802783168,
  211669414400, 213530993856, 215387521536, 217238997440, 219085421568, 220926793920, 222763114496, 224594383296, 226420600320, 228241765568,
  230057879040, 231868940736, 233674950656, 235475908800, 237271815168, 239062669760, 240848472576, 242629223616, 244404922880, 246175570368,
  247941166080, 249701710016, 251457202176, 253207642560, 254953031168, 256693368000, 258428653056, 260158886336, 261884067840, 263604197568,
  265319275520, 267029301696, 268734276096, 270434198720, 272129069568, 273818888640, 275503655936, 277183371456, 278858035200, 280527647168,
  282192207360, 283851715776, 285506172416, 287155577280, 288799930368, 290439231680, 292073481216, 293702678976, 295326824960, 296945919168,
  298559961600, 300168952256, 301772891136, 303371778240, 304965613568, 306554397120, 308138128896, 309716808896, 311290437120, 312859013568,
  314422538240, 315981011136, 317534432256, 319082801600, 320626119168, 322164384960, 323697598976, 325225761216, 326748871680, 328266930368,
  329779937280, 331287892416, 332790795776, 334288647360, 335781447168, 337269195200, 338751891456, 340229535936, 341702128640, 343169669568,
  344632158720, 346089596096, 347541981696, 348989315520, 350431597568, 351868827840, 353301006336, 354728133056, 356150208000, 357567231168,
  358979202560, 360386122176, 361787990016, 363184806080, 364576570368, 365963282880, 367344943616, 368721552576, 370093109760, 371459615168,
  372821068800, 374177470656, 375528820736, 376875119040, 378216365568, 379552560320, 380883703296, 382209794496, 383530833920, 384846821568,
  386157757440, 387463641536, 388764473856, 390060254400, 391350983168, 392636660160, 393917285376, 395192858816, 396463380480, 397728850368,
  398989268480, 400244634816, 401494949376, 402740212160, 403980423168, 405215582400, 406445689856, 407670745536, 408890749440, 410105701568,
  411315601920, 412520450496, 413720247296, 414914992320, 416104685568, 417289327040, 418468916736, 419643454656, 420812940800, 421977375168,
  423136757760, 424291088576, 425440367616, 426584594880, 427723770368, 428857894080, 429986966016, 431110986176, 432229954560, 433343871168,
  434452736000, 435556549056, 436655310336, 437749019840, 438837677568, 439921283520, 440999837696, 442073340096, 443141790720, 444205189568,
  445263536640, 446316831936, 447365075456, 448408267200, 449446407168, 450479495360, 451507531776, 452530516416, 453548449280, 454561330368,
  455569159680, 456571937216, 457569662976, 458562336960, 459549959168, 460532529600, 461510048256, 462482515136, 463449930240, 464412293568,
  465369605120, 466321864896, 467269072896, 468211229120, 469148333568, 470080386240, 471007387136, 471929336256, 472846233600, 473758079168,
  474664872960, 475566614976, 476463305216, 477354943680, 478241530368, 479123065280, 479999548416, 480870979776, 481737359360, 482598687168,
  483454963200, 484306187456, 485152359936, 485993480640, 486829549568, 487660566720, 488486532096, 489307445696, 490123307520, 490934117568,
  491739875840, 492540582336, 493336237056, 494126840000, 494912391168, 495692890560, 496468338176, 497238734016, 498004078080, 498764370368,
  499519610880, 500269799616, 501014936576, 501755021760, 502490055168, 503220036800, 503944966656, 504664844736, 505379671040, 506089445568,
  506794168320, 507493839296, 508188458496, 508878025920, 509562541568, 510242005440, 510916417536, 511585777856, 512250086400, 512909343168,
  513563548160, 514212701376, 514856802816, 515495852480, 516129850368, 516758796480, 517382690816, 518001533376, 518615324160, 519224063168,
  519827750400, 520426385856, 521019969536, 521608501440, 522191981568, 522770409920, 523343786496, 523912111296, 524475384320, 525033605568,
  525586775040, 526134892736, 526677958656, 527215972800, 527748935168, 528276845760, 528799704576, 529317511616, 529830266880, 530337970368,
  530840622080, 531338222016, 531830770176, 532318266560, 532800711168, 533278104000, 533750445056, 534217734336, 534679971840, 535137157568,
  535589291520, 536036373696, 536478404096, 536915382720, 537347309568, 537774184640, 538196007936, 538612779456, 539024499200, 539431167168,
  539832783360, 540229347776, 540620860416, 541007321280, 541388730368, 541765087680, 542136393216, 542502646976, 542863848960, 543219999168,
  543571097600, 543917144256, 544258139136, 544594082240, 544924973568, 545250813120, 545571600896, 545887336896, 546198021120, 546503653568,
  546804234240, 547099763136, 547390240256, 547675665600, 547956039168, 548231360960, 548501630976, 548766849216, 549027015680, 549282130368,
  549532193280, 549777204416, 550017163776, 550252071360, 550481927168, 550706731200, 550926483456, 551141183936, 551350832640, 551555429568,
  551754974720, 551949468096, 552138909696, 552323299520, 552502637568, 552676923840, 552846158336, 553010341056, 553169472000, 553323551168,
  553472578560, 553616554176, 553755478016, 553889350080, 554018170368, 554141938880, 554260655616, 554374320576, 554482933760, 554586495168,
  554685004800, 554778462656, 554866868736, 554950223040, 555028525568, 555101776320, 555169975296, 555233122496, 555291217920, 555344261568,
  555392253440, 555435193536, 555473081856, 555505918400, 555533703168, 555556436160, 555574117376, 555586746816, 555594324480, 555596850368,
  555594324480, 555586746816, 555574117376, 555556436160, 555533703168, 555505918400, 555473081856, 555435193536, 555392253440, 555344261568,
  555291217920, 555233122496, 555169975296, 555101776320, 555028525568, 554950223040, 554866868736, 554778462656, 554685004800, 554586495168,
  554482933760, 554374320576, 554260655616, 554141938880, 554018170368, 553889350080, 553755478016, 553616554176, 553472578560, 553323551168,
  553169472000, 553010341056, 552846158336, 552676923840, 552502637568, 552323299520, 552138909696, 551949468096, 551754974720, 551555429568,
  551350832640, 551141183936, 550926483456, 550706731200, 550481927168, 550252071360, 550017163776, 549777204416, 549532193280, 549282130368,
  549027015680, 548766849216, 548501630976, 548231360960, 547956039168, 547675665600, 547390240256, 547099763136, 546804234240, 546503653568,
  546198021120, 545887336896, 545571600896, 545250813120, 544924973568, 544594082240, 544258139136, 543917144256, 543571097600, 543219999168,
  542863848960, 542502646976, 542136393216, 541765087680, 541388730368, 541007321280, 540620860416, 540229347776, 539832783360, 539431167168,
  539024499200, 538612779456, 538196007936, 537774184640, 537347309568, 536915382720, 536478404096, 536036373696, 535589291520, 535137157568,
  534679971840, 534217734336, 533750445056, 533278104000, 532800711168, 532318266560, 531830770176, 531338222016, 530840622080, 530337970368,
  529830266880, 529317511616, 528799704576, 528276845760, 527748935168, 527215972800, 526677958656, 526134892736, 525586775040, 525033605568,
  524475384320, 523912111296, 523343786496, 522770409920, 522191981568, 521608501440, 521019969536, 520426385856, 519827750400, 519224063168,
  518615324160, 518001533376, 517382690816, 516758796480, 516129850368, 515495852480, 514856802816, 514212701376, 513563548160, 512909343168,
  512250086400, 511585777856, 510916417536, 510242005440, 509562541568, 508878025920, 508188458496, 507493839296, 506794168320, 506089445568,
  505379671040, 504664844736, 503944966656, 503220036800, 502490055168, 501755021760, 501014936576, 500269799616, 499519610880, 498764370368,
  498004078080, 497238734016, 496468338176, 495692890560, 494912391168, 494126840000, 493336237056, 492540582336, 491739875840, 490934117568,
  490123307520, 489307445696, 488486532096, 487660566720, 486829549568, 485993480640, 485152359936, 484306187456, 483454963200, 482598687168,
  481737359360, 480870979776, 479999548416, 479123065280, 478241530368, 477354943680, 476463305216, 475566614976, 474664872960, 473758079168,
  472846233600, 471929336256, 471007387136, 470080386240, 469148333568, 468211229120, 467269072896, 466321864896, 465369605120, 464412293568,
  463449930240, 462482515136, 461510048256, 460532529600, 459549959168, 458562336960, 457569662976, 456571937216, 455569159680, 454561330368,
  453548449280, 452530516416, 451507531776, 450479495360, 449446407168, 448408267200, 447365075456, 446316831936, 445263536640, 444205189568,
  443141790720, 442073340096, 440999837696, 439921283520, 438837677568, 437749019840, 436655310336, 435556549056, 434452736000, 433343871168,
  432229954560, 431110986176, 429986966016, 428857894080, 427723770368, 426584594880, 425440367616, 424291088576, 423136757760, 421977375168,
  420812940800, 419643454656, 418468916736, 417289327040, 416104685568, 414914992320, 413720247296, 412520450496, 411315601920, 410105701568,
  408890749440, 407670745536, 406445689856, 405215582400, 403980423168, 402740212160, 401494949376, 400244634816, 398989268480, 397728850368,
  396463380480, 395192858816, 393917285376, 392636660160, 391350983168, 390060254400, 388764473856, 387463641536, 386157757440, 384846821568,
  383530833920, 382209794496, 380883703296, 379552560320, 378216365568, 376875119040, 375528820736, 374177470656, 372821068800, 371459615168,
  370093109760, 368721552576, 367344943616, 365963282880, 364576570368, 363184806080, 361787990016, 360386122176, 358979202560, 357567231168,
  356150208000, 354728133056, 353301006336, 351868827840, 350431597568, 348989315520, 347541981696, 346089596096, 344632158720, 343169669568,
  341702128640, 340229535936, 338751891456, 337269195200, 335781447168, 334288647360, 332790795776, 331287892416, 329779937280, 328266930368,
  326748871680, 325225761216, 323697598976, 322164384960, 320626119168, 319082801600, 317534432256, 315981011136, 314422538240, 312859013568,
  311290437120, 309716808896, 308138128896, 306554397120, 304965613568, 303371778240, 301772891136, 300168952256, 298559961600, 296945919168,
  295326824960, 293702678976, 292073481216, 290439231680, 288799930368, 287155577280, 285506172416, 283851715776, 282192207360, 280527647168,
  278858035200, 277183371456, 275503655936, 273818888640, 272129069568, 270434198720, 268734276096, 267029301696, 265319275520, 263604197568,
  261884067840, 260158886336, 258428653056, 256693368000, 254953031168, 253207642560, 251457202176, 249701710016, 247941166080, 246175570368,
  244404922880, 242629223616, 240848472576, 239062669760, 237271815168, 235475908800, 233674950656, 231868940736, 230057879040, 228241765568,
  226420600320, 224594383296, 222763114496, 220926793920, 219085421568, 217238997440, 215387521536, 213530993856, 211669414400, 209802783168,
  207931100160, 206054365376, 204172578816, 202285740480, 200393850368, 198496908480, 196594914816, 194687869376, 192775772160, 190858623168,
  188936422400, 187009169856, 185076865536, 183139509440, 181197101568, 179249641920, 177297130496, 175339567296, 173376952320, 171409285568,
  169436567040, 167458796736, 165475974656, 163488100800, 161495175168, 159497197760, 157494168576, 155486087616, 153472954880, 151454770368,
  149431534080, 147403246016, 145369906176, 143331514560, 141288071168, 139239576000, 137186029056, 135127430336, 133063779840, 130995077568,
  128921323520, 126842517696, 124758660096, 122669750720, 120575789568, 118476776640, 116372711936, 114263595456, 112149427200, 110030207168,
  107905935360, 105776611776, 103642236416, 101502809280, 99358330368, 97208799680, 95054217216, 92894582976, 90729896960, 88560159168,
  86385369600, 84205528256, 82020635136, 79830690240, 77635693568, 75435645120, 73230544896, 71020392896, 68805189120, 66584933568,
  64359626240, 62129267136, 59893856256, 57653393600, 55407879168, 53157312960, 50901694976, 48641025216, 46375303680, 44104530368,
  41828705280, 39547828416, 37261899776, 34970919360, 32674887168, 30373803200, 28067667456, 25756479936, 23440240640, 21118949568,
  18792606720, 16461212096, 14124765696, 11783267520, 9436717568, 7085115840, 4728462336, 2366757056, 0]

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
[0, 337696406, 674673307, 1010930703, 1346468594, 1681286979, 2015385859, 2348765234, 2681425103, 3013365467,
  3344586326, 3675087680, 4004869528, 4333931871, 4662274708, 4989898040, 5316801867, 5642986188, 5968451004, 6293196314,
  6617222119, 6940528418, 7263115212, 7584982500, 7906130283, 8226558560, 8546267332, 8865256598, 9183526359, 9501076614,
  9817907364, 10134018608, 10449410347, 10764082580, 11078035308, 11391268531, 11703782248, 12015576460, 12326651166, 12637006367,
  12946642062, 13255558252, 13563754937, 13871232116, 14177989790, 14484027959, 14789346623, 15093945781, 15397825434, 15700985582,
  16003426225, 16305147363, 16606148996, 16906431124, 17205993747, 17504836865, 17802960479, 18100364588, 18397049192, 18693014291,
  18988259886, 19282785976, 19576592561, 19869679642, 20162047218, 20453695290, 20744623858, 21034832921, 21324322480, 21613092535,
  21901143085, 22188474131, 22475085673, 22760977711, 23046150244, 23330603273, 23614336798, 23897350819, 24179645336, 24461220349,
  24742075858, 25022211863, 25301628364, 25580325361, 25858302854, 26135560842, 26412099326, 26687918306, 26963017782, 27237397754,
  27511058222, 27783999185, 28056220644, 28327722599, 28598505050, 28868567996, 29137911438, 29406535375, 29674439807, 29941624735,
  30208090158, 30473836076, 30738862489, 31003169397, 31266756800, 31529624698, 31791773091, 32053201979, 32313911361, 32573901238,
  32833171609, 33091722475, 33349553835, 33606665689, 33863058037, 34118730879, 34373684215, 34627918045, 34881432368, 35134227185,
  35386302495, 35637658299, 35888294596, 36138211386, 36387408669, 36635886445, 36883644714, 37130683476, 37377002731, 37622602479,
  37867482719, 38111643452, 38355084678, 38597806396, 38839808607, 39081091310, 39321654506, 39561498194, 39800622375, 40039027048,
  40276712214, 40513677872, 40749924023, 40985450666, 41220257802, 41454345431, 41687713553, 41920362167, 42152291274, 42383500875,
  42613990969, 42843761556, 43072812637, 43301144211, 43528756279, 43755648841, 43981821897, 44207275448, 44432009493, 44656024033,
  44879319068, 45101894598, 45323750624, 45544887145, 45765304162, 45985001676, 46203979686, 46422238193, 46639777197, 46856596698,
  47072696697, 47288077194, 47502738189, 47716679682, 47929901674, 48142404164, 48354187153, 48565250642, 48775594630, 48985219118,
  49194124106, 49402309594, 49609775582, 49816522071, 50022549060, 50227856550, 50432444541, 50636313032, 50839462024, 51041891517,
  51243601511, 51444592006, 51644863002, 51844414499, 52043246497, 52241358995, 52438751994, 52635425493, 52831379492, 53026613991,
  53221128990, 53414924489, 53608000487, 53800356984, 53991993980, 54182911474, 54373109466, 54562587956, 54751346943, 54939386427,
  55126706407, 55313306883, 55499187854, 55684349320, 55868791281, 56052513736, 56235516684, 56417800125, 56599364059, 56780208484,
  56960333401, 57139738808, 57318424705, 57496391092, 57673637968, 57850165333, 58025973186, 58201061526, 58375430353, 58549079666,
  58722009465, 58894219750, 59065710520, 59236481774, 59406533512, 59575865734, 59744478439, 59912371627, 60079545297, 60245999449,
  60411734083, 60576749199, 60741044797, 60904620876, 61067477436, 61229614478, 61391032001, 61551730005, 61711708490, 61870967457,
  62029506905, 62187326835, 62344427247, 62500808141, 62656469518, 62811411378, 62965633721, 63119136548, 63271919860, 63423983657,
  63575327940, 63725952710, 63875857968, 64025043714, 64173509950, 64321256676, 64468283893, 64614591603, 64760179806, 64905048504,
  65049197698, 65192627389, 65335337579, 65477328269, 65618599460, 65759151154, 65898983352, 66038096056, 66176489267, 66314162987,
  66451117218, 66587351960, 66722867216, 66857662987, 66991739274, 67125096079, 67257733404, 67389651250, 67520849618, 67651328510,
  67781087927, 67910127870, 68038448340, 68166049339, 68292930867, 68419092925, 68544535514, 68669258634, 68793262285, 68916546468,
  69039111183, 69160956430, 69282082208, 69402488517, 69522175356, 69641142725, 69759390623, 69876919048, 69993728000, 70109817476,
  70225187476, 70339837997, 70453769038, 70566980596, 70679472670, 70791245257, 70902298355, 71012631961, 71122246072, 71231140686,
  71339315800, 71446771411, 71553507516, 71659524111, 71764821194, 71869398761, 71973256810, 72076395337, 72178814338, 72280513811,
  72381493752, 72481754158, 72581295025, 72680116351, 72778218132, 72875600365, 72972263047, 73068206175, 73163429746, 73257933757,
  73351718206, 73444783090, 73537128407, 73628754154, 73719660330, 73809846932, 73899313958, 73988061407, 74076089278, 74163397569,
  74249986280, 74335855409, 74421004956, 74505434921, 74589145303, 74672136103, 74754407321, 74835958958, 74916791014, 74996903491,
  75076296390, 75154969713, 75232923462, 75310157639, 75386672247, 75462467289, 75537542767, 75611898685, 75685535047, 75758451857,
  75830649119, 75902126837, 75972885017, 76042923663, 76112242780, 76180842374, 76248722451, 76315883017, 76382324078, 76448045641,
  76513047713, 76577330300, 76640893409, 76703737048, 76765861224, 76827265945, 76887951218, 76947917051, 77007163453, 77065690431,
  77123497993, 77180586147, 77236954902, 77292604265, 77347534245, 77401744849, 77455236085, 77508007962, 77560060486, 77611393665,
  77662007506, 77711902016, 77761077202, 77809533070, 77857269625, 77904286874, 77950584821, 77996163470, 78041022825, 78085162889,
  78128583665, 78171285154, 78213267357, 78254530275, 78295073906, 78334898248, 78374003297, 78412389050, 78450055500, 78487002641,
  78523230464, 78558738958, 78593528112, 78627597912, 78660948343, 78693579388, 78725491030, 78756683250, 78787156029, 78816909346,
  78845943181, 78874257512, 78901852317, 78928727574, 78954883261, 78980319355, 79005035834, 79029032676, 79052309858, 79074867358,
  79096705155, 79117823228, 79138221556, 79157900119, 79176858897, 79195097873, 79212617028, 79229416345, 79245495809, 79260855404,
  79275495116, 79289414932, 79302614841, 79315094832, 79326854895, 79337895022, 79348215206, 79357815441, 79366695723, 79374856049,
  79382296417, 79389016827, 79395017279, 79400297777, 79404858324, 79408698926, 79411819590, 79414220325, 79415901141, 79416862050,
  79417103065, 79416624200, 79415425472, 79413506899, 79410868499, 79407510293, 79403432303, 79398634552, 79393117064, 79386879866,
  79379922984, 79372246447, 79363850284, 79354734526, 79344899205, 79334344353, 79323070003, 79311076190, 79298362949, 79284930317,
  79270778330, 79255907026, 79240316443, 79224006619, 79206977594, 79189229406, 79170762096, 79151575703, 79131670267, 79111045828,
  79089702426, 79067640101, 79044858892, 79021358838, 78997139977, 78972202347, 78946545985, 78920170927, 78893077209, 78865264865,
  78836733927, 78807484428, 78777516397, 78746829862, 78715424850, 78683301386, 78650459492, 78616899188, 78582620491, 78547623417,
  78511907978, 78475474183, 78438322039, 78400451547, 78361862707, 78322555514, 78282529959, 78241786028, 78200323704, 78158142964,
  78115243781, 78071626121, 78027289945, 77982235209, 77936461862, 77889969846, 77842759096, 77794829539, 77746181096, 77696813679,
  77646727190, 77595921524, 77544396564, 77492152184, 77439188247, 77385504604, 77331101093, 77275977540, 77220133756, 77163569538,
  77106284665, 77048278898, 76989552017, 76930103821, 76869934125, 76809042760, 76747429574, 76685094430, 76622037212, 76558257815,
  76493756148, 76428532135, 76362585714, 76295916836, 76228525466, 76160411582, 76091575174, 76022016243, 75951734804, 75880730881,
  75809004511, 75736555740, 75663384625, 75589491233, 75514875639, 75439537928, 75363478194, 75286696540, 75209193074, 75130967915,
  75052021187, 74972353022, 74891963558, 74810852940, 74729021319, 74646468850, 74563195694, 74479202017, 74394487989, 74309053784,
  74222899581, 74136025561, 74048431913, 73960118840, 73871086544, 73781335231, 73690865106, 73599676375, 73507769244, 73415143919,
  73321800606, 73227739514, 73132960851, 73037464822, 72941251632, 72844321481, 72746674567, 72648311084, 72549231224, 72449435175,
  72348923119, 72247695234, 72145751694, 72043092667, 71939718315, 71835628794, 71730824254, 71625304841, 71519070694, 71412121945,
  71304458715, 71196081119, 71086989260, 70977183234, 70866663125, 70755429008, 70643480946, 70530818990, 70417443180, 70303353544,
  70188550096, 70073032837, 69956801755, 69839856824, 69722198002, 69603825231, 69484738436, 69364937526, 69244422392, 69123192907,
  69001248926, 68878590282, 68755216789, 68631128240, 68506324406, 68380805036, 68254569854, 68127618559, 67999950827, 67871566305,
  67742464613, 67612645344, 67482108059, 67350852291, 67218877539, 67086183269, 66952768912, 66818633862, 66683777474, 66548199064,
  66411897905, 66274873225, 66137124208, 65998649988, 65859449648, 65719522217, 65578866667, 65437481908, 65295366787, 65152520081,
  65008940495, 64864626654, 64719577098, 64573790277, 64427264539, 64279998123, 64131989148, 63983235597, 63833735300, 63683485913,
  63532484881, 63380734328, 63228236421, 63074993208, 62921006575, 62766278456, 62610810746, 62454606024, 62297665508, 62139991025,
  61981584364, 61822447277, 61662581479, 61501988647, 61340670422, 61178628406, 61015864118, 60852379087, 60688174803, 60523252718,
  60357614247, 60191260767, 60024193569, 59856413954, 59687923184, 59518722483, 59348813037, 59178195943, 59006872309, 58834843204,
  58662109659, 58488672663, 58314533167, 58139692081, 57964150276, 57787908528, 57610967627, 57433328322, 57254991320, 57075957287,
  56896226847, 56715801256, 56534682288, 56352870308, 56170365751, 55987168894, 55803279968, 55618699279, 55433426968, 55247463130,
  55060808546, 54873463210, 54685427072, 54496700031, 54307281939, 54117172598, 53926371760, 53734879259, 53542694743, 53349817810,
  53156248003, 52961984951, 52767028087, 52571376789, 52375030523, 52177988550, 51980250517, 51781815713, 51582683214, 51382852034,
  51182321124, 50981089370, 50779155752, 50576519019, 50373177852, 50169130860, 49964376579, 49758913644, 49552740439, 49345855268,
  49138256356, 48929942107, 48720910715, 48511159883, 48300687645, 48089491845, 47877570060, 47664920084, 47451539264, 47237425241,
  47022575102, 46806986119, 46590655363, 46373579769, 46155756171, 45937181243, 45717851486, 45497763285, 45276912870, 45055296311,
  44832909527, 44609748218, 44385808088, 44161084447, 43935572397, 43709266819, 43482162359, 43254253411, 43025534104, 42795998279,
  42565639475, 42334450900, 42102425496, 41869555706, 41635833557, 41401250620, 41165797967, 40929466118, 40692244984, 40454123796,
  40215091057, 39975134349, 39734240266, 39492394257, 39249580425, 39005781284, 38760977393, 38515146908, 38268264918, 38020301727,
  37771862887, 37522956322, 37273568651, 37023680891, 36773300983, 36522426047, 36271146777, 36019288874, 35766932623, 35514075013,
  35260712990, 35006843460, 34752463284, 34497569281, 34242158224, 33986220939, 33729760012, 33472772076, 33215253713, 32957201457,
  32698611787, 32439474942, 32179793493, 31919563760, 31658782017, 31397444456, 31135540755, 30873073473, 30610038646, 30346432218,
  30082250081, 29817488060, 29552141911, 29286207319, 29019672969, 28752541334, 28484807876, 28216467977, 27947516936, 27677949972,
  27407849991, 27137285371, 26866074773, 26594227810, 26321724203, 26048558452, 25774740344, 25500248791, 25225077999, 24949317085,
  24672864857, 24395715134, 24117861640, 23839297938, 23560017472, 23280013564, 22999296512, 22717842154, 22435643368, 22152692838,
  21869001118, 21584542529, 21299309280, 21013312080, 20726523991, 20438994206, 20150675866, 19861540715, 19571579748, 19280783688,
  18989143038, 18696668908, 18403330386, 18109117192, 17814018784, 17518024283, 17221144999, 16923346919, 16624618187, 16324946614,
  16024353942, 15722811020, 15420252466, 15116718829, 14812183635, 14506609770, 14200023094, 13892363446, 13583666250, 13273857110,
  12962957228, 12650937812, 12337778039, 12023462000, 11707965421, 11391262824, 11073335313, 10754159253, 10433710144, 10111964262,
  9788889297, 9464481211, 9138684674, 8811467857, 8482797202, 8152636975, 7820948981, 7487693440, 7152826798, 6816303629,
  6478074594, 6138098246, 5796302723, 5452626225, 5107001724, 4759355699, 4409607460, 4057668581, 3703440501, 3346817660,
  2987668963, 2625853446, 2261209005, 1893546056, 1522642077, 1148225408, 769964270, 387438198, 0]

private def eVec130 : List Nat :=
[0, 4164600, 8325077, 12481386, 16633484, 20781328, 24924874, 29064080, 33198902, 37329297,
  41455223, 45576636, 49693495, 53805755, 57913375, 62016313, 66114525, 70207970, 74296606, 78380390,
  82459281, 86533237, 90602216, 94666176, 98725076, 102778874, 106827529, 110871000, 114909245, 118942224,
  122969896, 126992219, 131009153, 135020658, 139026692, 143027216, 147022188, 151011569, 154995319, 158973397,
  162945763, 166912379, 170873203, 174828197, 178777321, 182720535, 186657800, 190589077, 194514327, 198433512,
  202346591, 206253526, 210154279, 214048811, 217937083, 221819058, 225694697, 229563961, 233426814, 237283217,
  241133132, 244976521, 248813348, 252643574, 256467162, 260284076, 264094277, 267897729, 271694395, 275484239,
  279267223, 283043311, 286812467, 290574654, 294329836, 298077978, 301819042, 305552994, 309279797, 312999416,
  316711815, 320416959, 324114813, 327805342, 331488510, 335164283, 338832626, 342493504, 346146883, 349792727,
  353431004, 357061678, 360684716, 364300084, 367907747, 371507673, 375099827, 378684176, 382260687, 385829327,
  389390061, 392942859, 396487685, 400024509, 403553297, 407074016, 410586635, 414091122, 417587443, 421075567,
  424555462, 428027097, 431490440, 434945459, 438392123, 441830401, 445260261, 448681673, 452094606, 455499029,
  458894912, 462282224, 465660934, 469031013, 472392430, 475745155, 479089160, 482424413, 485750885, 489068547,
  492377370, 495677325, 498968381, 502250511, 505523686, 508787877, 512043055, 515289192, 518526260, 521754230,
  524973076, 528182768, 531383279, 534574581, 537756647, 540929450, 544092963, 547247157, 550392007, 553527486,
  556653566, 559770222, 562877427, 565975154, 569063378, 572142072, 575211211, 578270769, 581320720, 584361039,
  587391701, 590412679, 593423950, 596425488, 599417269, 602399267, 605371459, 608333820, 611286325, 614228951,
  617161674, 620084469, 622997313, 625900183, 628793055, 631675906, 634548712, 637411451, 640264100, 643106635,
  645939035, 648761277, 651573338, 654375197, 657166831, 659948219, 662719338, 665480168, 668230685, 670970870,
  673700701, 676420157, 679129217, 681827860, 684516065, 687193812, 689861081, 692517851, 695164102, 697799815,
  700424969, 703039545, 705643523, 708236883, 710819608, 713391676, 715953070, 718503771, 721043759, 723573017,
  726091526, 728599267, 731096223, 733582375, 736057706, 738522198, 740975833, 743418594, 745850463, 748271424,
  750681460, 753080553, 755468687, 757845845, 760212011, 762567169, 764911302, 767244394, 769566430, 771877394,
  774177270, 776466042, 778743696, 781010216, 783265588, 785509796, 787742825, 789964662, 792175291, 794374698,
  796562870, 798739791, 800905449, 803059830, 805202919, 807334703, 809455170, 811564306, 813662098, 815748532,
  817823597, 819887280, 821939568, 823980449, 826009911, 828027942, 830034529, 832029662, 834013328, 835985516,
  837946215, 839895414, 841833101, 843759267, 845673899, 847576987, 849468521, 851348491, 853216887, 855073698,
  856918914, 858752527, 860574525, 862384900, 864183643, 865970744, 867746194, 869509984, 871262106, 873002551,
  874731311, 876448376, 878153740, 879847394, 881529330, 883199540, 884858017, 886504753, 888139741, 889762973,
  891374443, 892974144, 894562069, 896138212, 897702565, 899255123, 900795879, 902324827, 903841962, 905347277,
  906840767, 908322426, 909792249, 911250231, 912696367, 914130651, 915553079, 916963647, 918362349, 919749182,
  921124140, 922487221, 923838419, 925177732, 926505155, 927820685, 929124318, 930416052, 931695882, 932963807,
  934219823, 935463927, 936696117, 937916391, 939124745, 940321179, 941505689, 942678275, 943838933, 944987664,
  946124464, 947249334, 948362271, 949463274, 950552344, 951629478, 952694676, 953747938, 954789264, 955818652,
  956836104, 957841619, 958835197, 959816838, 960786544, 961744314, 962690149, 963624051, 964546020, 965456057,
  966354164, 967240342, 968114593, 968976918, 969827319, 970665798, 971492357, 972306999, 973109725, 973900539,
  974679443, 975446439, 976201531, 976944722, 977676014, 978395412, 979102918, 979798536, 980482270, 981154124,
  981814101, 982462206, 983098444, 983722817, 984335332, 984935992, 985524802, 986101768, 986666894, 987220186,
  987761648, 988291286, 988809106, 989315113, 989809314, 990291714, 990762319, 991221135, 991668169, 992103427,
  992526916, 992938643, 993338614, 993726836, 994103317, 994468063, 994821082, 995162382, 995491970, 995809853,
  996116040, 996410538, 996693356, 996964502, 997223984, 997471810, 997707990, 997932531, 998145444, 998346735,
  998536416, 998714494, 998880979, 999035881, 999179209, 999310972, 999431181, 999539846, 999636975, 999722580,
  999796671, 999859257, 999910350, 999949961, 999978098, 999994774, 1000000000, 999993786, 999976144, 999947084,
  999906619, 999854759, 999791517, 999716904, 999630931, 999533612, 999424958, 999304981, 999173694, 999031109,
  998877239, 998712096, 998535693, 998348044, 998149161, 997939058, 997717747, 997485243, 997241559, 996986708,
  996720705, 996443563, 996155297, 995855920, 995545447, 995223893, 994891271, 994547597, 994192886, 993827151,
  993450409, 993062674, 992663962, 992254288, 991833668, 991402117, 990959651, 990506285, 990042036, 989566920,
  989080954, 988584152, 988076532, 987558111, 987028904, 986488929, 985938203, 985376742, 984804564, 984221685,
  983628124, 983023898, 982409023, 981783518, 981147401, 980500689, 979843400, 979175553, 978497165, 977808255,
  977108841, 976398941, 975678575, 974947760, 974206516, 973454861, 972692814, 971920395, 971137622, 970344515,
  969541093, 968727376, 967903382, 967069132, 966224646, 965369942, 964505041, 963629964, 962744729, 961849357,
  960943868, 960028283, 959102622, 958166906, 957221154, 956265387, 955299627, 954323894, 953338209, 952342593,
  951337066, 950321651, 949296367, 948261237, 947216281, 946161521, 945096979, 944022675, 942938632, 941844871,
  940741414, 939628282, 938505498, 937373083, 936231059, 935079449, 933918274, 932747556, 931567318, 930377582,
  929178371, 927969706, 926751610, 925524106, 924287216, 923040963, 921785369, 920520457, 919246249, 917962770,
  916670040, 915368084, 914056925, 912736585, 911407088, 910068457, 908720717, 907363892, 905998005, 904623081,
  903239145, 901846221, 900444334, 899033508, 897613770, 896185143, 894747654, 893301329, 891846192, 890382269,
  888909587, 887428171, 885938048, 884439243, 882931784, 881415696, 879891007, 878357742, 876815929, 875265595,
  873706765, 872139469, 870563732, 868979582, 867387046, 865786152, 864176927, 862559398, 860933594, 859299541,
  857657268, 856006803, 854348172, 852681405, 851006528, 849323571, 847632561, 845933526, 844226494, 842511494,
  840788554, 839057702, 837318966, 835572375, 833817958, 832055741, 830285755, 828508026, 826722585, 824929459,
  823128676, 821320266, 819504257, 817680678, 815849556, 814010921, 812164801, 810311224, 808450220, 806581817,
  804706043, 802822927, 800932498, 799034784, 797129813, 795217615, 793298218, 791371650, 789437941, 787497117,
  785549209, 783594243, 781632250, 779663257, 777687293, 775704385, 773714563, 771717855, 769714289, 767703894,
  765686697, 763662727, 761632012, 759594580, 757550460, 755499679, 753442265, 751378248, 749307653, 747230510,
  745146847, 743056690, 740960069, 738857010, 736747542, 734631692, 732509488, 730380958, 728246128, 726105027,
  723957682, 721804120, 719644368, 717478455, 715306406, 713128250, 710944013, 708753723, 706557407, 704355090,
  702146801, 699932567, 697712413, 695486367, 693254455, 691016704, 688773140, 686523791, 684268681, 682007839,
  679741289, 677469076, 675191244, 672907835, 670618892, 668324459, 666024577, 663719288, 661408634, 659092656,
  656771396, 654444892, 652113187, 649776320, 647434331, 645087258, 642735142, 640378021, 638015934, 635648918,
  633277012, 630900253, 628518679, 626132326, 623741232, 621345433, 618944964, 616539863, 614130164, 611715903,
  609297115, 606873836, 604446098, 602013938, 599577388, 597136482, 594691255, 592241739, 589787967, 587329972,
  584867787, 582401443, 579930973, 577456408, 574977781, 572495121, 570008461, 567517831, 565023261, 562524782,
  560022424, 557516217, 555006190, 552492373, 549974795, 547453484, 544928470, 542399781, 539867446, 537331491,
  534791946, 532248838, 529702194, 527152041, 524598406, 522041317, 519480800, 516916880, 514349585, 511778940,
  509204971, 506627704, 504047164, 501463376, 498876365, 496286156, 493692773, 491096241, 488496585, 485893828,
  483287993, 480679106, 478067188, 475452264, 472834357, 470213489, 467589684, 464962963, 462333350, 459700867,
  457065535, 454427377, 451786414, 449142668, 446496161, 443846913, 441194946, 438540280, 435882937, 433222936,
  430560299, 427895046, 425227196, 422556770, 419883788, 417208269, 414530232, 411849698, 409166685, 406481212,
  403793299, 401102964, 398410226, 395715102, 393017613, 390317775, 387615606, 384911126, 382204351, 379495299,
  376783988, 374070435, 371354658, 368636672, 365916497, 363194147, 360469640, 357742993, 355014222, 352283344,
  349552466, 346821588, 344090710, 341359832, 338628954, 335898076, 333167198, 330436320, 327705442, 324974564,
  322243686, 319512808, 316781930, 314051052, 311320174, 308589296, 305858418, 303127540, 300396662, 297665784,
  294934906, 292204028, 289473150, 286742272, 284011394, 281280516, 278549638, 275818760, 273087882, 270357004,
  267626126, 264895248, 262164370, 259433492, 256702614, 253971736, 251240858, 248509980, 245779102, 243048224,
  240317346, 237586468, 234855590, 232124712, 229393834, 226662956, 223932078, 221201199, 218470320, 215739441,
  213008562, 210277683, 207546804, 204815925, 202085046, 199354167, 196623288, 193892409, 191161530, 188430651,
  185699772, 182968893, 180238014, 177507135, 174776256, 172045377, 169314498, 166583619, 163852740, 161121861,
  158390982, 155660103, 152929224, 150198345, 147467466, 144736587, 142005708, 139274829, 136543950, 133813071,
  131082192, 128351313, 125620434, 122889555, 120158676, 117427797, 114696918, 111966039, 109235160, 106504281,
  103773402, 101042523, 98311644, 95580765, 92849886, 90119007, 87388128, 84657249, 81926370, 79195491,
  76464612, 73733733, 71002854, 68271975, 65541096, 62810217, 60079338, 57348459, 54617580, 51886701,
  49155822, 46424943, 43694064, 40963185, 38232306, 35501427, 32770548, 30039669, 27308790, 24577911,
  21847032, 19116153, 16385274, 13654395, 10923516, 8192637, 5461758, 2730879, 0]

private def u130 : List Nat :=
[0, 337696407, 674673308, 1010930704, 1346468595, 1681286980, 2015385860, 2348765236, 2681425105, 3013365469,
  3344586328, 3675087682, 4004869530, 4333931873, 4662274711, 4989898043, 5316801870, 5642986191, 5968451007, 6293196317,
  6617222123, 6940528422, 7263115216, 7584982504, 7906130287, 8226558564, 8546267336, 8865256603, 9183526364, 9501076619,
  9817907369, 10134018613, 10449410352, 10764082585, 11078035314, 11391268537, 11703782254, 12015576466, 12326651172, 12637006373,
  12946642069, 13255558259, 13563754944, 13871232123, 14177989797, 14484027966, 14789346630, 15093945789, 15397825442, 15700985590,
  16003426233, 16305147371, 16606149004, 16906431132, 17205993756, 17504836874, 17802960488, 18100364597, 18397049201, 18693014300,
  18988259895, 19282785986, 19576592571, 19869679652, 20162047228, 20453695300, 20744623868, 21034832931, 21324322491, 21613092546,
  21901143096, 22188474142, 22475085684, 22760977722, 23046150255, 23330603285, 23614336810, 23897350831, 24179645348, 24461220361,
  24742075870, 25022211875, 25301628376, 25580325374, 25858302867, 26135560855, 26412099339, 26687918319, 26963017795, 27237397767,
  27511058236, 27783999199, 28056220658, 28327722613, 28598505064, 28868568010, 29137911452, 29406535390, 29674439822, 29941624750,
  30208090173, 30473836091, 30738862504, 31003169412, 31266756815, 31529624714, 31791773107, 32053201995, 32313911377, 32573901254,
  32833171625, 33091722491, 33349553851, 33606665706, 33863058054, 34118730896, 34373684232, 34627918062, 34881432385, 35134227202,
  35386302512, 35637658317, 35888294614, 36138211404, 36387408687, 36635886463, 36883644732, 37130683494, 37377002749, 37622602498,
  37867482738, 38111643471, 38355084697, 38597806415, 38839808626, 39081091329, 39321654525, 39561498214, 39800622395, 40039027068,
  40276712234, 40513677892, 40749924043, 40985450686, 41220257822, 41454345452, 41687713574, 41920362188, 42152291295, 42383500896,
  42613990990, 42843761577, 43072812658, 43301144232, 43528756301, 43755648863, 43981821919, 44207275470, 44432009515, 44656024055,
  44879319090, 45101894620, 45323750646, 45544887168, 45765304185, 45985001699, 46203979709, 46422238216, 46639777220, 46856596721,
  47072696720, 47288077217, 47502738213, 47716679706, 47929901698, 48142404188, 48354187177, 48565250666, 48775594654, 48985219142,
  49194124130, 49402309619, 49609775607, 49816522096, 50022549085, 50227856575, 50432444566, 50636313057, 50839462049, 51041891542,
  51243601536, 51444592032, 51644863028, 51844414525, 52043246523, 52241359021, 52438752020, 52635425519, 52831379518, 53026614017,
  53221129016, 53414924516, 53608000514, 53800357011, 53991994007, 54182911501, 54373109493, 54562587983, 54751346970, 54939386454,
  55126706434, 55313306910, 55499187882, 55684349348, 55868791309, 56052513764, 56235516712, 56417800153, 56599364087, 56780208512,
  56960333429, 57139738836, 57318424733, 57496391121, 57673637997, 57850165362, 58025973215, 58201061555, 58375430382, 58549079695,
  58722009494, 58894219779, 59065710549, 59236481803, 59406533541, 59575865764, 59744478469, 59912371657, 60079545327, 60245999479,
  60411734113, 60576749229, 60741044827, 60904620906, 61067477466, 61229614508, 61391032031, 61551730036, 61711708521, 61870967488,
  62029506936, 62187326866, 62344427278, 62500808172, 62656469549, 62811411409, 62965633752, 63119136579, 63271919891, 63423983688,
  63575327972, 63725952742, 63875858000, 64025043746, 64173509982, 64321256708, 64468283925, 64614591635, 64760179838, 64905048536,
  65049197730, 65192627421, 65335337611, 65477328301, 65618599492, 65759151187, 65898983385, 66038096089, 66176489300, 66314163020,
  66451117251, 66587351993, 66722867249, 66857663020, 66991739307, 67125096112, 67257733437, 67389651283, 67520849651, 67651328543,
  67781087960, 67910127904, 68038448374, 68166049373, 68292930901, 68419092959, 68544535548, 68669258668, 68793262319, 68916546502,
  69039111217, 69160956464, 69282082242, 69402488551, 69522175390, 69641142759, 69759390657, 69876919082, 69993728034, 70109817511,
  70225187511, 70339838032, 70453769073, 70566980631, 70679472705, 70791245292, 70902298390, 71012631996, 71122246107, 71231140721,
  71339315835, 71446771446, 71553507551, 71659524146, 71764821229, 71869398796, 71973256845, 72076395372, 72178814373, 72280513846,
  72381493788, 72481754194, 72581295061, 72680116387, 72778218168, 72875600401, 72972263083, 73068206211, 73163429782, 73257933793,
  73351718242, 73444783126, 73537128443, 73628754190, 73719660366, 73809846968, 73899313994, 73988061443, 74076089314, 74163397605,
  74249986316, 74335855445, 74421004992, 74505434957, 74589145339, 74672136139, 74754407357, 74835958994, 74916791051, 74996903528,
  75076296427, 75154969750, 75232923499, 75310157676, 75386672284, 75462467326, 75537542804, 75611898722, 75685535084, 75758451894,
  75830649156, 75902126874, 75972885054, 76042923700, 76112242817, 76180842411, 76248722488, 76315883054, 76382324115, 76448045678,
  76513047750, 76577330337, 76640893446, 76703737085, 76765861261, 76827265982, 76887951255, 76947917088, 77007163490, 77065690468,
  77123498030, 77180586184, 77236954939, 77292604302, 77347534282, 77401744886, 77455236122, 77508007999, 77560060523, 77611393702,
  77662007543, 77711902053, 77761077239, 77809533107, 77857269662, 77904286911, 77950584858, 77996163507, 78041022862, 78085162926,
  78128583702, 78171285191, 78213267394, 78254530312, 78295073943, 78334898285, 78374003334, 78412389087, 78450055537, 78487002678,
  78523230501, 78558738995, 78593528149, 78627597949, 78660948380, 78693579425, 78725491067, 78756683287, 78787156066, 78816909383,
  78845943218, 78874257549, 78901852354, 78928727611, 78954883298, 78980319392, 79005035871, 79029032713, 79052309895, 79074867395,
  79096705192, 79117823265, 79138221593, 79157900156, 79176858934, 79195097910, 79212617065, 79229416382, 79245495846, 79260855441,
  79275495153, 79289414969, 79302614878, 79315094869, 79326854932, 79337895059, 79348215243, 79357815478, 79366695760, 79374856086,
  79382296454, 79389016864, 79395017316, 79400297814, 79404858361, 79408698963, 79411819627, 79414220362, 79415901178, 79416862087,
  79417103102, 79416624237, 79415425509, 79413506936, 79410868536, 79407510330, 79403432340, 79398634589, 79393117101, 79386879903,
  79379923021, 79372246484, 79363850321, 79354734563, 79344899242, 79334344390, 79323070040, 79311076227, 79298362986, 79284930354,
  79270778367, 79255907063, 79240316480, 79224006656, 79206977631, 79189229443, 79170762132, 79151575739, 79131670303, 79111045864,
  79089702462, 79067640137, 79044858928, 79021358874, 78997140013, 78972202383, 78946546021, 78920170963, 78893077245, 78865264901,
  78836733963, 78807484464, 78777516433, 78746829898, 78715424886, 78683301422, 78650459528, 78616899224, 78582620527, 78547623453,
  78511908014, 78475474219, 78438322075, 78400451583, 78361862743, 78322555550, 78282529994, 78241786063, 78200323739, 78158142999,
  78115243816, 78071626156, 78027289980, 77982235244, 77936461897, 77889969881, 77842759131, 77794829574, 77746181131, 77696813714,
  77646727225, 77595921559, 77544396599, 77492152219, 77439188282, 77385504639, 77331101128, 77275977575, 77220133791, 77163569572,
  77106284699, 77048278932, 76989552051, 76930103855, 76869934159, 76809042794, 76747429608, 76685094464, 76622037246, 76558257849,
  76493756182, 76428532169, 76362585748, 76295916870, 76228525500, 76160411616, 76091575208, 76022016277, 75951734837, 75880730914,
  75809004544, 75736555773, 75663384658, 75589491266, 75514875672, 75439537961, 75363478227, 75286696573, 75209193107, 75130967948,
  75052021220, 74972353055, 74891963591, 74810852973, 74729021352, 74646468883, 74563195726, 74479202049, 74394488021, 74309053816,
  74222899613, 74136025593, 74048431945, 73960118872, 73871086576, 73781335263, 73690865138, 73599676407, 73507769276, 73415143951,
  73321800638, 73227739546, 73132960882, 73037464853, 72941251663, 72844321512, 72746674598, 72648311115, 72549231255, 72449435206,
  72348923150, 72247695265, 72145751725, 72043092698, 71939718346, 71835628825, 71730824285, 71625304871, 71519070724, 71412121975,
  71304458745, 71196081149, 71086989290, 70977183264, 70866663155, 70755429038, 70643480976, 70530819020, 70417443210, 70303353574,
  70188550126, 70073032866, 69956801784, 69839856853, 69722198031, 69603825260, 69484738465, 69364937555, 69244422421, 69123192936,
  69001248955, 68878590311, 68755216818, 68631128269, 68506324435, 68380805064, 68254569882, 68127618587, 67999950855, 67871566333,
  67742464641, 67612645372, 67482108087, 67350852319, 67218877567, 67086183297, 66952768940, 66818633890, 66683777501, 66548199091,
  66411897932, 66274873252, 66137124235, 65998650015, 65859449675, 65719522244, 65578866694, 65437481935, 65295366814, 65152520108,
  65008940521, 64864626680, 64719577124, 64573790303, 64427264565, 64279998149, 64131989174, 63983235623, 63833735326, 63683485939,
  63532484907, 63380734354, 63228236446, 63074993233, 62921006600, 62766278481, 62610810771, 62454606049, 62297665533, 62139991050,
  61981584389, 61822447302, 61662581504, 61501988672, 61340670446, 61178628430, 61015864142, 60852379111, 60688174827, 60523252742,
  60357614271, 60191260791, 60024193593, 59856413978, 59687923208, 59518722506, 59348813060, 59178195966, 59006872332, 58834843227,
  58662109682, 58488672686, 58314533190, 58139692104, 57964150299, 57787908551, 57610967650, 57433328344, 57254991342, 57075957309,
  56896226869, 56715801278, 56534682310, 56352870330, 56170365773, 55987168916, 55803279990, 55618699300, 55433426989, 55247463151,
  55060808567, 54873463231, 54685427093, 54496700052, 54307281960, 54117172619, 53926371781, 53734879280, 53542694763, 53349817830,
  53156248023, 52961984971, 52767028107, 52571376809, 52375030543, 52177988570, 51980250537, 51781815733, 51582683234, 51382852053,
  51182321143, 50981089389, 50779155771, 50576519038, 50373177871, 50169130879, 49964376598, 49758913663, 49552740458, 49345855286,
  49138256374, 48929942125, 48720910733, 48511159901, 48300687663, 48089491863, 47877570078, 47664920102, 47451539282, 47237425259,
  47022575119, 46806986136, 46590655380, 46373579786, 46155756188, 45937181260, 45717851503, 45497763302, 45276912887, 45055296328,
  44832909543, 44609748234, 44385808104, 44161084463, 43935572413, 43709266835, 43482162375, 43254253427, 43025534120, 42795998295,
  42565639490, 42334450915, 42102425511, 41869555721, 41635833572, 41401250635, 41165797982, 40929466133, 40692244999, 40454123811,
  40215091071, 39975134363, 39734240280, 39492394271, 39249580439, 39005781298, 38760977407, 38515146922, 38268264932, 38020301741,
  37771862900, 37522956335, 37273568664, 37023680904, 36773300996, 36522426060, 36271146790, 36019288887, 35766932636, 35514075026,
  35260713002, 35006843472, 34752463296, 34497569293, 34242158236, 33986220951, 33729760024, 33472772088, 33215253725, 32957201469,
  32698611798, 32439474953, 32179793504, 31919563771, 31658782028, 31397444467, 31135540766, 30873073484, 30610038657, 30346432229,
  30082250091, 29817488070, 29552141921, 29286207329, 29019672979, 28752541344, 28484807886, 28216467987, 27947516946, 27677949981,
  27407850000, 27137285380, 26866074782, 26594227819, 26321724212, 26048558461, 25774740353, 25500248800, 25225078008, 24949317093,
  24672864865, 24395715142, 24117861648, 23839297946, 23560017480, 23280013572, 22999296520, 22717842162, 22435643376, 22152692845,
  21869001125, 21584542536, 21299309287, 21013312087, 20726523998, 20438994213, 20150675873, 19861540722, 19571579755, 19280783694,
  18989143044, 18696668914, 18403330392, 18109117198, 17814018790, 17518024289, 17221145005, 16923346925, 16624618193, 16324946619,
  16024353947, 15722811025, 15420252471, 15116718834, 14812183640, 14506609775, 14200023099, 13892363451, 13583666255, 13273857114,
  12962957232, 12650937816, 12337778043, 12023462004, 11707965425, 11391262828, 11073335317, 10754159257, 10433710148, 10111964265,
  9788889300, 9464481214, 9138684677, 8811467860, 8482797205, 8152636978, 7820948984, 7487693443, 7152826801, 6816303631,
  6478074596, 6138098248, 5796302725, 5452626227, 5107001726, 4759355701, 4409607462, 4057668583, 3703440503, 3346817661,
  2987668964, 2625853447, 2261209006, 1893546057, 1522642078, 1148225409, 769964271, 387438199, 0]

private def c169_out : List Nat :=
[0, 316147187, 631658438, 946533471, 1260772005, 1574373759, 1887338453, 2199665807, 2511355543, 2822407382,
  3132821048, 3442596263, 3751732752, 4060230240, 4368088452, 4675307114, 4981885953, 5287824697, 5593123074, 5897780813,
  6201797644, 6505173297, 6807907503, 7109999993, 7411450501, 7712258759, 8012424501, 8311947462, 8610827377, 8909063982,
  9206657014, 9503606209, 9799911306, 10095572044, 10390588162, 10684959400, 10978685499, 11271766200, 11564201245, 11855990378,
  12147133342, 12437629881, 12727479740, 13016682665, 13305238402, 13593146698, 13880407300, 14167019957, 14452984418, 14738300433,
  15022967752, 15306986127, 15590355309, 15873075050, 16155145104, 16436565225, 16717335167, 16997454685, 17276923535, 17555741474,
  17833908258, 18111423646, 18388287396, 18664499268, 18940059021, 19214966415, 19489221212, 19762823174, 20035772063, 20308067643,
  20579709677, 20850697930, 21121032167, 21390712154, 21659737657, 21928108443, 22195824280, 22462884937, 22729290182, 22995039785,
  23260133517, 23524571149, 23788352452, 24051477199, 24313945162, 24575756115, 24836909833, 25097406090, 25357244662, 25616425325,
  25874947856, 26132812032, 26390017632, 26646564434, 26902452217, 27157680762, 27412249849, 27666159259, 27919408775, 28171998179,
  28423927254, 28675195784, 28925803553, 29175750347, 29425035951, 29673660152, 29921622736, 30168923492, 30415562207, 30661538671,
  30906852673, 31151504003, 31395492452, 31638817812, 31881479875, 32123478433, 32364813280, 32605484210, 32845491017, 33084833497,
  33323511445, 33561524659, 33798872935, 34035556071, 34271573866, 34506926118, 34741612627, 34975633194, 35208987620, 35441675706,
  35673697255, 35905052069, 36135739952, 36365760708, 36595114141, 36823800058, 37051818264, 37279168566, 37505850771, 37731864687,
  37957210122, 38181886886, 38405894789, 38629233641, 38851903253, 39073903436, 39295234003, 39515894767, 39735885541, 39955206140,
  40173856378, 40391836071, 40609145035, 40825783086, 41041750041, 41257045719, 41471669937, 41685622515, 41898903272, 42111512029,
  42323448606, 42534712825, 42745304508, 42955223477, 43164469555, 43373042567, 43580942336, 43788168687, 43994721446, 44200600439,
  44405805492, 44610336433, 44814193089, 45017375288, 45219882859, 45421715631, 45622873434, 45823356098, 46023163454, 46222295333,
  46420751566, 46618531986, 46815636426, 47012064719, 47207816698, 47402892198, 47597291053, 47791013099, 47984058171, 48176426104,
  48368116736, 48559129903, 48749465442, 48939123192, 49128102991, 49316404677, 49504028090, 49690973069, 49877239455, 50062827088,
  50247735810, 50431965462, 50615515886, 50798386924, 50980578420, 51162090217, 51342922159, 51523074090, 51702545855, 51881337300,
  52059448271, 52236878614, 52413628176, 52589696805, 52765084348, 52939790654, 53113815572, 53287158952, 53459820643, 53631800496,
  53803098362, 53973714093, 54143647541, 54312898559, 54481467000, 54649352717, 54816555565, 54983075399, 55148912075, 55314065448,
  55478535376, 55642321715, 55805424323, 55967843059, 56129577781, 56290628349, 56450994623, 56610676464, 56769673733, 56927986292,
  57085614004, 57242556732, 57398814339, 57554386690, 57709273649, 57863475082, 58016990856, 58169820837, 58321964892, 58473422889,
  58624194697, 58774280185, 58923679222, 59072391679, 59220417427, 59367756337, 59514408281, 59660373133, 59805650765, 59950241051,
  60094143866, 60237359085, 60379886583, 60521726237, 60662877923, 60803341518, 60943116900, 61082203948, 61220602541, 61358312557,
  61495333877, 61631666381, 61767309950, 61902264466, 62036529810, 62170105865, 62302992513, 62435189638, 62566697123, 62697514852,
  62827642710, 62957080581, 63085828350, 63213885903, 63341253126, 63467929905, 63593916126, 63719211676, 63843816441, 63967730309,
  64090953167, 64213484902, 64335325402, 64456474555, 64576932248, 64696698369, 64815772805, 64934155445, 65051846176, 65168844885,
  65285151460, 65400765788, 65515687756, 65629917250, 65743454157, 65856298363, 65968449753, 66079908212, 66190673625, 66300745876,
  66410124851, 66518810434, 66626802509, 66734100961, 66840705675, 66946616536, 67051833428, 67156356237, 67260184848, 67363319148,
  67465759022, 67567504358, 67668555042, 67768910962, 67868572006, 67967538063, 68065809022, 68163384773, 68260265207, 68356450215,
  68451939689, 68546733522, 68640831607, 68734233838, 68826940111, 68918950322, 69010264368, 69100882146, 69190803555, 69280028495,
  69368556866, 69456388570, 69543523509, 69629961586, 69715702706, 69800746774, 69885093697, 69968743382, 70051695738, 70133950674,
  70215508101, 70296367930, 70376530075, 70455994449, 70534760967, 70612829545, 70690200100, 70766872550, 70842846814, 70918122813,
  70992700467, 71066579699, 71139760431, 71212242588, 71284026095, 71355110877, 71425496862, 71495183977, 71564172151, 71632461313,
  71700051394, 71766942324, 71833134035, 71898626460, 71963419533, 72027513187, 72090907357, 72153601978, 72215596985, 72276892315,
  72337487905, 72397383692, 72456579614, 72515075609, 72572871615, 72629967571, 72686363415, 72742059087, 72797054526, 72851349670,
  72904944459, 72957838832, 73010032728, 73061526086, 73112318845, 73162410942, 73211802315, 73260492902, 73308482640, 73355771464,
  73402359311, 73448246115, 73493431809, 73537916327, 73581699600, 73624781559, 73667162134, 73708841252, 73749818840, 73790094823,
  73829669124, 73868541665, 73906712365, 73944181141, 73980947909, 74017012581, 74052375067, 74087035275, 74120993109, 74154248471,
  74186801259, 74218651368, 74249798689, 74280243110, 74309984513, 74339022777, 74367357775, 74394989377, 74421917446, 74448141839,
  74473662409, 74498479000, 74522591450, 74545999590, 74568703241, 74590702238, 74611996431, 74632585685, 74652469879, 74671648903,
  74690122660, 74707891063, 74724954038, 74741311521, 74756963461, 74771909816, 74786150556, 74799685661, 74812515122, 74824638939,
  74836057123, 74846769694, 74856776681, 74866078124, 74874674072, 74882564581, 74889749717, 74896229555, 74902004179, 74907073681,
  74911438162, 74915097730, 74918052501, 74920302599, 74921848154, 74922689305, 74922826197, 74922258981, 74920987816, 74919012867,
  74916334305, 74912952307, 74908867056, 74904078742, 74898587559, 74892393708, 74885497395, 74877898831, 74869598231, 74860595816,
  74850891813, 74840486453, 74829379969, 74817572600, 74805064588, 74791856179, 74777947624, 74763339175, 74748031090, 74732023629,
  74715317054, 74697911632, 74679807631, 74661005323, 74641504981, 74621306881, 74600411300, 74578818519, 74556528819, 74533542483,
  74509859795, 74485481041, 74460406508, 74434636483, 74408171255, 74381011113, 74353156346, 74324607245, 74295364098, 74265427196,
  74234796828, 74203473283, 74171456849, 74138747815, 74105346470, 74071253109, 74036468024, 74000991506, 73964823844, 73927965325,
  73890416233, 73852176849, 73813247452, 73773628321, 73733319732, 73692321956, 73650635261, 73608259912, 73565196169, 73521444288,
  73477004520, 73431877113, 73386062309, 73339560345, 73292371453, 73244495861, 73195933789, 73146685453, 73096751062, 73046130822,
  72994824931, 72942833582, 72890156959, 72836795240, 72782748595, 72728017186, 72672601167, 72616500684, 72559715873, 72502246863,
  72444093773, 72385256713, 72325735782, 72265531070, 72204642656, 72143070611, 72080814992, 72017875845, 71954253204, 71889947092,
  71824957518, 71759284479, 71692927958, 71625887924, 71558164332, 71489757122, 71420666219, 71350891532, 71280432954, 71209290361,
  71137463611, 71064952544, 70991756982, 70917876726, 70843311558, 70768061239, 70692125509, 70615504085, 70538196660, 70460202903,
  70381522457, 70302154939, 70222099937, 70141357010, 70059925687, 69977805465, 69894995808, 69811496143, 69727305862, 69642424315,
  69556850812, 69470584617, 69383624948, 69295970972, 69207621801, 69118576489, 69028834027, 68938393334, 68847253254, 68755412546,
  68662869872, 68569623786, 68475672707, 68381018501, 68285663378, 68189609696, 68092859240, 67995413774, 67897275016, 67798444686,
  67698924486, 67598716094, 67497821169, 67396241321, 67293978167, 67191033301, 67087408296, 66983104705, 66878124033, 66772467735,
  66666137302, 66559134255, 66451459987, 66343115841, 66234103249, 66124423596, 66014078272, 65903068787, 65791396431, 65679062445,
  65566068076, 65452414608, 65338103245, 65223135171, 65107511546, 64991233510, 64874302180, 64756718684, 64638484126, 64519599558,
  64400066010, 64279884523, 64159056113, 64037581839, 63915462674, 63792699473, 63669293132, 63545244526, 63420555061, 63295225102,
  63169255489, 63042647038, 62915400542, 62787516771, 62658996473, 62529840371, 62400049166, 62269623500, 62138564026, 62006871374,
  61874546150, 61741588935, 61608000287, 61473780701, 61338930687, 61203450728, 61067341282, 60930602783, 60793235601, 60655240119,
  60516616694, 60377365656, 60237487310, 60096981934, 59955849779, 59814091070, 59671705962, 59528694625, 59385057201, 59240793803,
  59095904516, 58950389396, 58804248990, 58657484245, 58510095030, 58362081272, 58213442778, 58064179324, 57914290744, 57763776749,
  57612637018, 57460871758, 57308480577, 57155463048, 57001818710, 56847547066, 56692647583, 56537119692, 56380962888, 56224176526,
  56066759923, 55908712356, 55750033170, 55590721560, 55430776681, 55270197756, 55108983853, 54947134336, 54784648297, 54621524664,
  54457762320, 54293360098, 54128316783, 53962631232, 53796302126, 53629328092, 53461707705, 53293439482, 53124522016, 52954953707,
  52784732895, 52613857856, 52442327006, 52270138598, 52097290507, 51923780862, 51749607645, 51574768631, 51399261760, 51223084630,
  51046235061, 50868710446, 50690508318, 50511626056, 50332060929, 50151810129, 49970870721, 49789239635, 49606913709, 49423889658,
  49240164072, 49055733421, 48870594003, 48684742115, 48498173748, 48310884727, 48122870704, 47934127144, 47744649313, 47554432269,
  47363470840, 47171759616, 46979292927, 46786064890, 46592069230, 46397299344, 46201748269, 46005408648, 45808272688, 45610332118,
  45411578130, 45212001341, 45011591646, 44810338162, 44608229106, 44405251637, 44201391665, 43996633563, 43790959813, 43584350469,
  43376781493, 43168822976, 42960534757, 42751944081, 42542956528, 42333570295, 42123779293, 41913585948, 41702988400, 41491984768,
  41280573152, 41068747245, 40856509498, 40643857951, 40430790621, 40217305507, 40003396064, 39789055661, 39574291342, 39359110233,
  39143491722, 38927428951, 38710938468, 38494013380, 38276656227, 38058888699, 37840675020, 37622008046, 37402890268, 37183329115,
  36963312381, 36742837636, 36521902411, 36300504229, 36078640571, 35856313990, 35633521938, 35410256661, 35186515503, 34962301052,
  34737610619, 34512452125, 34286812187, 34060671818, 33834038958, 33606910723, 33379377805, 33151265901, 32922655294, 32693542970,
  32463925872, 32233800903, 32003164921, 31772014741, 31540347133, 31308152920, 31075434685, 30842189057, 30608412615, 30374101889,
  30139253355, 29903857248, 29667916136, 29431426334, 29194384113, 28956785661, 28718620651, 28479891639, 28240594656, 28000725643,
  27760280487, 27519255008, 27277644959, 27035446019, 26792646868, 26549249975, 26305250797, 26060644710, 25815427009, 25569592908,
  25323225307, 25076392579, 24828913379, 24580797314, 24332024100, 24082588230, 23832499485, 23581736771, 23330294288, 23078261146,
  22825536146, 22572113100, 22317985725, 22063147576, 21807592089, 21551312580, 21294319338, 21036588193, 20778112015, 20518883479,
  20258913131, 19998175281, 19736662130, 19474384377, 19211315074, 18947503403, 18682902495, 18417484083, 18151239151, 17884158409,
  17616232349, 17347472068, 17077846641, 16807345774, 16535958913, 16263675162, 15990505818, 15716416851, 15441396389, 15165432227,
  14888546089, 14610708806, 14331854977, 14052025130, 13771192771, 13489320765, 13206434947, 12922475134, 12637476725, 12351365298,
  12064162027, 11775838091, 11486372637, 11195749723, 10903945041, 10610933078, 10316694898, 10021206826, 9724444319, 9426383607,
  9126992329, 8826266396, 8524150420, 8220612511, 7915619045, 7609134216, 7301119752, 6991535788, 6680338676, 6367482888,
  6052918972, 5736605356, 5418470037, 5098451057, 4776481209, 4452486767, 4126386805, 3798092622, 3467505332, 3134518983,
  2799002003, 2460812831, 2119788596, 1775738690, 1428439159, 1077616195, 722934437, 363966257, 0]

private def c170_m0 : List Nat :=
[0, 284524095, 568446222, 851766339, 1134484406, 1416600382, 1698114227, 1979025901, 2259335363, 2539042573,
  2818147491, 3096650077, 3374550292, 3651848096, 3928543449, 4204636312, 4480126646, 4755014411, 5029299569, 5302982081,
  5576061908, 5848539011, 6120413352, 6391684893, 6662353595, 6932419420, 7201882331, 7470742290, 7738999259, 8006653200,
  8273704077, 8540151852, 8805996488, 9071237948, 9335876195, 9599911193, 9863342905, 10126171295, 10388396327, 10650017964,
  10911036171, 11171450912, 11431262152, 11690469855, 11949073986, 12207074510, 12464471391, 12721264595, 12977454088, 13233039835,
  13488021801, 13742399952, 13996174255, 14249344675, 14501911179, 14753873733, 15005232304, 15255986858, 15506137363, 15755683785,
  16004626092, 16252964251, 16500698229, 16747827995, 16994353516, 17240274760, 17485591695, 17730304290, 17974412513, 18217916332,
  18460815717, 18703110636, 18944801058, 19185886953, 19426368289, 19666245037, 19905517166, 20144184645, 20382247445, 20619705535,
  20856558886, 21092807468, 21328451251, 21563490206, 21797924303, 22031753514, 22264977809, 22497597159, 22729611535, 22961020909,
  23191825251, 23422024534, 23651618728, 23880607805, 24108991737, 24336770496, 24563944053, 24790512380, 25016475450, 25241833234,
  25466585704, 25690732832, 25914274591, 26137210953, 26359541890, 26581267374, 26802387378, 27022901874, 27242810835, 27462114234,
  27680812043, 27898904234, 28116390781, 28333271656, 28549546832, 28765216282, 28980279979, 29194737896, 29408590006, 29621836283,
  29834476699, 30046511228, 30257939843, 30468762518, 30678979226, 30888589941, 31097594637, 31305993287, 31513785865, 31720972346,
  31927552703, 32133526911, 32338894943, 32543656775, 32747812380, 32951361734, 33154304811, 33356641586, 33558372034, 33759496130,
  33960013850, 34159925169, 34359230062, 34557928506, 34756020476, 34953505948, 35150384898, 35346657303, 35542323139, 35737382383,
  35931835012, 36125681003, 36318920333, 36511552980, 36703578921, 36894998135, 37085810599, 37276016291, 37465615190, 37654607275,
  37842992524, 38030770916, 38217942431, 38404507049, 38590464749, 38775815511, 38960559316, 39144696144, 39328225976, 39511148792,
  39693464575, 39875173305, 40056274964, 40236769535, 40416656999, 40595937339, 40774610538, 40952676579, 41130135446, 41306987122,
  41483231591, 41658868837, 41833898844, 42008321597, 42182137082, 42355345283, 42527946186, 42699939777, 42871326042, 43042104968,
  43212276541, 43381840748, 43550797576, 43719147013, 43886889047, 44054023666, 44220550858, 44386470612, 44551782917, 44716487762,
  44880585137, 45044075031, 45206957435, 45369232339, 45530899733, 45691959608, 45852411955, 46012256766, 46171494032, 46330123745,
  46488145897, 46645560481, 46802367488, 46958566912, 47114158746, 47269142983, 47423519616, 47577288639, 47730450045, 47883003829,
  48034949984, 48186288505, 48337019387, 48487142624, 48636658210, 48785566141, 48933866412, 49081559018, 49228643953, 49375121214,
  49520990795, 49666252692, 49810906901, 49954953417, 50098392235, 50241223351, 50383446760, 50525062458, 50666070441, 50806470703,
  50946263240, 51085448047, 51224025120, 51361994453, 51499356041, 51636109878, 51772255959, 51907794278, 52042724829, 52177047606,
  52310762601, 52443869808, 52576369220, 52708260828, 52839544625, 52970220602, 53100288749, 53229749057, 53358601516, 53486846115,
  53614482842, 53741511685, 53867932631, 53993745666, 54118950776, 54243547946, 54367537160, 54490918403, 54613691658, 54735856909,
  54857414139, 54978363330, 55098704465, 55218437527, 55337562498, 55456079360, 55573988096, 55691288688, 55807981118, 55924065369,
  56039541423, 56154409263, 56268668872, 56382320233, 56495363330, 56607798146, 56719624666, 56830842874, 56941452755, 57051454294,
  57160847477, 57269632290, 57377808720, 57485376754, 57592336380, 57698687587, 57804430363, 57909564698, 58014090582, 58118008007,
  58221316964, 58324017445, 58426109443, 58527592952, 58628467966, 58728734481, 58828392492, 58927441996, 59025882991, 59123715475,
  59220939447, 59317554907, 59413561856, 59508960295, 59603750227, 59697931655, 59791504583, 59884469016, 59976824960, 60068572421,
  60159711406, 60250241924, 60340163985, 60429477598, 60518182773, 60606279523, 60693767860, 60780647797, 60866919349, 60952582530,
  61037637356, 61122083844, 61205922011, 61289151875, 61371773455, 61453786771, 61535191843, 61615988693, 61696177342, 61775757813,
  61854730129, 61933094315, 62010850394, 62087998393, 62164538337, 62240470253, 62315794168, 62390510110, 62464618107, 62538118189,
  62611010385, 62683294726, 62754971242, 62826039964, 62896500923, 62966354152, 63035599683, 63104237549, 63172267782, 63239690416,
  63306505485, 63372713022, 63438313062, 63503305638, 63567690785, 63631468537, 63694638928, 63757201993, 63819157765, 63880506279,
  63941247569, 64001381669, 64060908613, 64119828434, 64178141165, 64235846839, 64292945488, 64349437144, 64405321838, 64460599601,
  64515270463, 64569334454, 64622791602, 64675641935, 64727885480, 64779522264, 64830552311, 64880975645, 64930792290, 64980002267,
  65028605596, 65076602297, 65123992387, 65170775883, 65216952799, 65262523148, 65307486941, 65351844188, 65395594896, 65438739070,
  65481276714, 65523207829, 65564532414, 65605250465, 65645361976, 65684866938, 65723765340, 65762057167, 65799742402, 65836821024,
  65873293010, 65909158332, 65944416959, 65979068857, 66013113987, 66046552306, 66079383768, 66111608322, 66143225911, 66174236475,
  66204639948, 66234436258, 66263625329, 66292207078, 66320181416, 66347548247, 66374307469, 66400458972, 66426002638, 66450938342,
  66475265949, 66498985315, 66522096304, 66544598791, 66566492661, 66587777812, 66608454149, 66628521586, 66647980045, 66666829457,
  66685069760, 66702700900, 66719722830, 66736135511, 66751938912, 66767133007, 66781717779, 66795693217, 66809059316, 66821816078,
  66833963512, 66845501632, 66856430459, 66866750019, 66876460343, 66885561470, 66894053443, 66901936311, 66909210129, 66915874957,
  66921930859, 66927377905, 66932216168, 66936445726, 66940066662, 66943079062, 66945483017, 66947278620, 66948465970, 66949045169,
  66949016321, 66948379535, 66947134923, 66945282600, 66942822685, 66939755298, 66936080562, 66931798604, 66926909554, 66921413542,
  66915310702, 66908601169, 66901285079, 66893362571, 66884833785, 66875698864, 66865957950, 66855611188, 66844658723, 66833100702,
  66820937272, 66808168581, 66794794778, 66780816012, 66766232432, 66751044188, 66735251429, 66718854304, 66701852963, 66684247554,
  66666038225, 66647225123, 66627808396, 66607788189, 66587164647, 66565937913, 66544108130, 66521675438, 66498639975, 66475001879,
  66450761285, 66425918326, 66400473136, 66374425852, 66347776609, 66320525537, 66292672764, 66264218414, 66235162608, 66205505463,
  66175247091, 66144387605, 66112927112, 66080865715, 66048203512, 66014940596, 65981077056, 65946612973, 65911548426, 65875883487,
  65839618222, 65802752691, 65765286949, 65727221044, 65688555017, 65649288904, 65609422733, 65568956528, 65527890304, 65486224071,
  65443957828, 65401091569, 65357625277, 65313558928, 65268892490, 65223625921, 65177759170, 65131292175, 65084224867, 65036557165,
  64988288978, 64939420204, 64889950732, 64839880440, 64789209192, 64737936841, 64686063229, 64633588183, 64580511519, 64526833038,
  64472552529, 64417669765, 64362184505, 64306096493, 64249405457, 64192111110, 64134213147, 64075711247, 64016605071, 63956894260,
  63896578438, 63835657209, 63774130156, 63711996842, 63649256807, 63585909570, 63521954626, 63457391444, 63392219468, 63326438115,
  63260046775, 63193044809, 63125431546, 63057206285, 62988368290, 62918916791, 62848850980, 62778170010, 62706872991, 62634958991,
  62562427030, 62489276078, 62415505050, 62341112804, 62266098134, 62190459766, 62114196349, 62037306447, 61959788531, 61881640962,
  61802861969, 61723452985, 61643415424, 61562751045, 61481461756, 61399548898, 61317013794, 61233857723, 61150081971, 61065687806,
  60980676476, 60895049213, 60808807202, 60721951637, 60634483693, 60546404526, 60457715274, 60368417030, 60278510842, 60187997791,
  60096878996, 60005155447, 59912828088, 59819897955, 59726366037, 59632233333, 59537500962, 59442169828, 59346240786, 59249714702,
  59152592480, 59054874946, 58956562908, 58857657155, 58758158455, 58658067559, 58557385226, 58456112198, 58354249166, 58251796801,
  58148755786, 58045126783, 57940910498, 57836107554, 57730718458, 57624743760, 57518183992, 57411040214, 57303312456, 57195001220,
  57086106987, 56976630217, 56866571349, 56755930801, 56644708970, 56532906231, 56420522905, 56307559324, 56194015798, 56079892617,
  55965190048, 55849908335, 55734047664, 55617608235, 55500590225, 55382993787, 55264819052, 55146066089, 55026734982, 54906825791,
  54786338551, 54665273274, 54543629946, 54421408528, 54298608958, 54175231105, 54051274855, 53926740067, 53801626575, 53675934185,
  53549662676, 53422812317, 53295383777, 53167376653, 53038790604, 52909625169, 52779879858, 52649554241, 52518647768, 52387159857,
  52255090454, 52122438909, 51989204541, 51855386635, 51720984443, 51585997181, 51450424033, 51314264246, 51177516931, 51040181161,
  50902255972, 50763740468, 50624633606, 50484934304, 50344641550, 50203754178, 50062271319, 49920191834, 49777514423, 49634237742,
  49490360399, 49345880955, 49200798044, 49055110127, 48908815614, 48761912861, 48614400170, 48466275919, 48317538297, 48168185432,
  48018215392, 47867626384, 47716416454, 47564583275, 47412124771, 47259038724, 47105322710, 46950974471, 46795991408, 46640371146,
  46484110887, 46327207972, 46169659589, 46011462821, 45852614673, 45693112025, 45532951625, 45372130130, 45210644076, 45048489875,
  44885663821, 44722162040, 44557980655, 44393115488, 44227562196, 44061316265, 43894372996, 43726727494, 43558374657, 43389309157,
  43219525429, 43049017650, 42877779787, 42705805419, 42533087798, 42359619820, 42185393989, 42010402378, 41834636585, 41658087674,
  41480746140, 41302601760, 41123643537, 40943859582, 40763236954, 40581761471, 40399417423, 40216187222, 40032050865, 39846984282,
  39661529898, 39475685973, 39289512346, 39103036263, 38916163303, 38728891663, 38541215254, 38353136501, 38164653545, 37975764506,
  37786467483, 37596756169, 37406633015, 37216096060, 37025143323, 36833772802, 36641977951, 36449752141, 36257102414, 36064035897,
  35870531979, 35676583801, 35482207911, 35287397416, 35092154856, 34896501921, 34700402835, 34503850453, 34306847268, 34109400707,
  33911498566, 33713138414, 33514317782, 33315034193, 33115285127, 32915073139, 32714395680, 32513244996, 32311618431, 32109518572,
  31906942732, 31703898830, 31500373485, 31296347709, 31091829442, 30886815799, 30681397474, 30475400163, 30268904149, 30061906418,
  29854403913, 29646393537, 29437872148, 29228836561, 29019283546, 28809203926, 28598600284, 28387469249, 28175807400, 27963611267,
  27750877326, 27537595812, 27323769293, 27109394084, 26894466456, 26678982596, 26462932179, 26246317760, 26029135370, 25811380950,
  25593050387, 25374139501, 25154644044, 24934559696, 24713875138, 24492592838, 24270708253, 24048216759, 23825113651, 23601394142,
  23377141134, 23152422998, 22927058391, 22701056919, 22474398298, 22247077021, 22019102869, 21790454748, 21561126858, 21331208309,
  21100597901, 20869289448, 20637276665, 20404553108, 20171112214, 19936947298, 19702068649, 19466452097, 19230090512, 18992976569,
  18755120814, 18516497557, 18277098999, 18036935839, 17795981129, 17554284051, 17311797736, 17068493917, 16824363578, 16579397429,
  16333585961, 16086940272, 15839429438, 15591043164, 15341770895, 15091601737, 14840546986, 14588572612, 14335666743, 14081817174,
  13827045629, 13571322939, 13314583703, 13056868449, 12798150683, 12538393270, 12277622045, 12015776825, 11752893009, 11488896175,
  11223807497, 10957598154, 10690247293, 10421738972, 10152048883, 9881151512, 9609027925, 9335654446, 9061006532, 8785060412,
  8507783727, 8229172387, 7949171004, 7667747688, 7384868815, 7100498579, 6814598708, 6527129337, 6238046818, 5947305623,
  5654856300, 5360657277, 5064636550, 4766732163, 4466876908, 4164997059, 3861011690, 3554832100, 3246359403, 2935487647,
  2622085260, 2306010681, 1987101039, 1665165726, 1339980788, 1011272416, 678705251, 341851664, 0]

private def c170_out : List Nat :=
[0, 282937895, 565275885, 847013944, 1128152047, 1408690169, 1688628285, 1967966370, 2246704399, 2524842348,
  2802380192, 3079317906, 3355655466, 3631392848, 3906530028, 4181066981, 4455003683, 4728340110, 5001076238, 5273212043,
  5544747501, 5815682588, 6086017281, 6355751557, 6624885392, 6893418762, 7161351644, 7428684015, 7695415852, 7961547132,
  8227077833, 8492007931, 8756337404, 9020066229, 9283194383, 9545721844, 9807648590, 10068974599, 10329699848, 10589824316,
  10849347980, 11108270819, 11366592811, 11624313935, 11881434169, 12137953491, 12393871881, 12649189317, 12903905778, 13158021243,
  13411535691, 13664449102, 13916761455, 14168472729, 14419582904, 14670091960, 14919999876, 15169306632, 15418012209, 15666116586,
  15913619744, 16160521663, 16406822323, 16652521705, 16897619789, 17142116556, 17386011987, 17629306063, 17871998765, 18114090075,
  18355579973, 18596468441, 18836755460, 19076441011, 19315525076, 19554007637, 19791888676, 20029168175, 20265846115, 20501922479,
  20737397248, 20972270405, 21206541932, 21440211812, 21673280026, 21905746558, 22137611390, 22368874504, 22599535883, 22829595510,
  23059053368, 23287909439, 23516163706, 23743816152, 23970866760, 24197315513, 24423162394, 24648407385, 24873050470, 25097091632,
  25320530853, 25543368117, 25765603407, 25987236705, 26208267995, 26428697260, 26648524482, 26867749645, 27086372732, 27304393726,
  27521812609, 27738629365, 27954843977, 28170456428, 28385466701, 28599874779, 28813680645, 29026884282, 29239485673, 29451484801,
  29662881649, 29873676200, 30083868438, 30293458346, 30502445907, 30710831104, 30918613920, 31125794339, 31332372343, 31538347917,
  31743721043, 31948491706, 32152659888, 32356225574, 32559188746, 32761549389, 32963307486, 33164463021, 33365015978, 33564966341,
  33764314094, 33963059221, 34161201707, 34358741535, 34555678691, 34752013158, 34947744922, 35142873967, 35337400278, 35531323839,
  35724644636, 35917362655, 36109477880, 36300990297, 36491899892, 36682206651, 36871910559, 37061011603, 37249509768, 37437405041,
  37624697409, 37811386858, 37997473376, 38182956949, 38367837565, 38552115210, 38735789873, 38918861541, 39101330203, 39283195846,
  39464458459, 39645118030, 39825174548, 40004628002, 40183478381, 40361725675, 40539369873, 40716410965, 40892848941, 41068683791,
  41243915506, 41418544076, 41592569492, 41765991745, 41938810826, 42111026728, 42282639441, 42453648958, 42624055271, 42793858373,
  42963058256, 43131654913, 43299648337, 43467038521, 43633825460, 43800009147, 43965589575, 44130566740, 44294940635, 44458711256,
  44621878597, 44784442654, 44946403422, 45107760896, 45268515072, 45428665946, 45588213514, 45747157773, 45905498719, 46063236349,
  46220370660, 46376901649, 46532829314, 46688153651, 46842874659, 46996992335, 47150506677, 47303417683, 47455725351, 47607429680,
  47758530668, 47909028314, 48058922616, 48208213573, 48356901184, 48504985448, 48652466363, 48799343929, 48945618145, 49091289010,
  49236356523, 49380820684, 49524681491, 49667938943, 49810593040, 49952643780, 50094091163, 50234935187, 50375175851, 50514813154,
  50653847094, 50792277669, 50930104878, 51067328719, 51203949189, 51339966287, 51475380009, 51610190352, 51744397313, 51878000889,
  52011001075, 52143397867, 52275191260, 52406381249, 52536967829, 52666950993, 52796330734, 52925107045, 53053279918, 53180849344,
  53307815314, 53434177818, 53559936844, 53685092382, 53809644418, 53933592940, 54056937934, 54179679386, 54301817281, 54423351605,
  54544282342, 54664609477, 54784332994, 54903452877, 55021969109, 55139881675, 55257190558, 55373895741, 55489997208, 55605494943,
  55720388930, 55834679152, 55948365593, 56061448237, 56173927069, 56285802073, 56397073234, 56507740538, 56617803970, 56727263516,
  56836119162, 56944370895, 57052018702, 57159062571, 57265502490, 57371338448, 57476570434, 57581198438, 57685222451, 57788642463,
  57891458466, 57993670452, 58095278414, 58196282346, 58296682242, 58396478097, 58495669907, 58594257667, 58692241376, 58789621030,
  58886396629, 58982568172, 59078135659, 59173099091, 59267458469, 59361213796, 59454365076, 59546912312, 59638855509, 59730194673,
  59820929810, 59911060927, 60000588032, 60089511134, 60177830243, 60265545368, 60352656522, 60439163715, 60525066961, 60610366273,
  60695061665, 60779153153, 60862640751, 60945524477, 61027804347, 61109480380, 61190552594, 61271021008, 61350885642, 61430146516,
  61508803652, 61586857072, 61664306798, 61741152854, 61817395263, 61893034050, 61968069239, 62042500856, 62116328927, 62189553479,
  62262174538, 62334192132, 62405606289, 62476417038, 62546624407, 62616228426, 62685229124, 62753626531, 62821420677, 62888611592,
  62955199307, 63021183853, 63086565261, 63151343561, 63215518785, 63279090963, 63342060127, 63404426307, 63466189535, 63527349841,
  63587907256, 63647861810, 63707213533, 63765962455, 63824108606, 63881652015, 63938592710, 63994930719, 64050666070, 64105798790,
  64160328905, 64214256440, 64267581421, 64320303871, 64372423813, 64423941269, 64474856260, 64525168806, 64574878926, 64623986637,
  64672491956, 64720394897, 64767695474, 64814393698, 64860489580, 64905983128, 64950874348, 64995163246, 65038849825, 65081934085,
  65124416025, 65166295641, 65207572928, 65248247877, 65288320477, 65327790715, 65366658575, 65404924037, 65442587078, 65479647673,
  65516105794, 65551961408, 65587214479, 65621864967, 65655912829, 65689358017, 65722200479, 65754440159, 65786076995, 65817110921,
  65847541866, 65877369754, 65906594502, 65935216022, 65963234220, 65990648994, 66017460237, 66043667833, 66069271659, 66094271584,
  66118667468, 66142459160, 66165646520, 66188229417, 66210207729, 66231581349, 66252350175, 66272514116, 66292073088, 66311027015,
  66329375829, 66347119470, 66364257885, 66380791028, 66396718861, 66412041352, 66426758477, 66440870218, 66454376565, 66467277512,
  66479573060, 66491263218, 66502347999, 66512827422, 66522701512, 66531970299, 66540633820, 66548692117, 66556145238, 66562993235,
  66569236164, 66574874088, 66579907073, 66584335190, 66588158513, 66591377121, 66593991097, 66596000527, 66597405502, 66598206116,
  66598402466, 66597994652, 66596982779, 66595366954, 66593147287, 66590323891, 66586896881, 66582866375, 66578232495, 66572995365,
  66567155109, 66560711853, 66553665726, 66546016859, 66537765383, 66528911432, 66519455141, 66509396646, 66498736084, 66487473594,
  66475609314, 66463143383, 66450075942, 66436407131, 66422137091, 66407265962, 66391793886, 66375721003, 66359047454, 66341773379,
  66323898917, 66305424206, 66286349385, 66266674591, 66246399960, 66225525626, 66204051723, 66181978382, 66159305734, 66136033906,
  66112163025, 66087693215, 66062624601, 66036957311, 66010691471, 65983827202, 65956364623, 65928303850, 65899644994, 65870388163,
  65840533461, 65810080991, 65779030852, 65747383137, 65715137935, 65682295330, 65648855402, 65614818223, 65580183863, 65544952384,
  65509123844, 65472698294, 65435675779, 65398056339, 65359840006, 65321026806, 65281616758, 65241609876, 65201006168, 65159805633,
  65118008262, 65075614039, 65032622938, 64989034927, 64944849964, 64900067997, 64854688966, 64808712802, 64762139424, 64714968744,
  64667200661, 64618835064, 64569871833, 64520310836, 64470151929, 64419394956, 64368039748, 64316086125, 64263533892, 64210382842,
  64156632755, 64102283394, 64047334510, 63991785837, 63935637095, 63878887986, 63821538198, 63763587399, 63705035242, 63645881359,
  63586125364, 63525766853, 63464805399, 63403240556, 63341071856, 63278298809, 63214920899, 63150937587, 63086348309, 63021152473,
  62955349459, 62888938618, 62821919272, 62754290710, 62686052187, 62617202924, 62547742105, 62477668873, 62406982330, 62335681534,
  62263765497, 62191233179, 62118083487, 62044315270, 61969927313, 61894918333, 61819286970, 61743031780, 61666151224, 61588643655,
  61510507293, 61431743556, 61352353843, 61272339896, 61191703608, 61110446306, 61028569298, 60946073847, 60862961225, 60779232685,
  60694889461, 60609932769, 60524363780, 60438183674, 60351393612, 60263994735, 60175988167, 60087374987, 59998156228, 59908332959,
  59817906284, 59726877180, 59635246577, 59543015497, 59450184916, 59356755818, 59262729311, 59168106284, 59072887580, 58977074051,
  58880666588, 58783666004, 58686073095, 58587888636, 58489113383, 58389748074, 58289793456, 58189250258, 58088119159, 57986400817,
  57884095903, 57781205067, 57677729003, 57573668321, 57469023516, 57363795127, 57257983673, 57151590204, 57044614737, 56937057762,
  56828919749, 56720201146, 56610902381, 56501023861, 56390565971, 56279529076, 56167913484, 56055719516, 55942947473, 55829597632,
  55715670249, 55601165559, 55486083736, 55370424969, 55254189424, 55137377245, 55019988551, 54902023401, 54783481869, 54664364003,
  54544669830, 54424399350, 54303552539, 54182129349, 54060129707, 53937553472, 53814400521, 53690670703, 53566363841, 53441479732,
  53316018145, 53189979339, 53063363974, 52936171638, 52808401979, 52680054528, 52551128785, 52421624311, 52291540547, 52160876901,
  52029633310, 51897809115, 51765403626, 51632416119, 51498845836, 51364691986, 51229953743, 51094630346, 50958720897, 50822224460,
  50685140063, 50547466800, 50409203621, 50270349435, 50130903221, 49990863805, 49850230310, 49709001588, 49567176332, 49424753188,
  49281730757, 49138107592, 48993882320, 48849053393, 48703619212, 48557578126, 48410928429, 48263668492, 48115796495, 47967310559,
  47818208744, 47668489249, 47518150113, 47367189002, 47215603832, 47063392378, 46910552208, 46757081056, 46602976317, 46448235608,
  46292856123, 46136835197, 45980170011, 45822857640, 45664895083, 45506279212, 45347006769, 45187074403, 45026478644, 44865215897,
  44703282449, 44540674418, 44377387922, 44213418775, 44048762629, 43883414962, 43717371069, 43550626048, 43383174791, 43215011964,
  43046131995, 42876529054, 42706197102, 42535129712, 42363320129, 42190761243, 42017445553, 41843365125, 41668511550, 41492875888,
  41316448627, 41139219537, 40961177616, 40782310968, 40602606647, 40422050465, 40240626707, 40058317777, 39875103668, 39690960304,
  39506429139, 39321508433, 39136258025, 38950705161, 38764755420, 38578406999, 38391653809, 38204498275, 38016938538, 37828972718,
  37640598914, 37451810819, 37262610884, 37072997148, 36882967630, 36692520328, 36501648696, 36310346105, 36118619597, 35926476299,
  35733895600, 35540870641, 35347417969, 35153530693, 34959211352, 34764481635, 34569305767, 34373676604, 34177596638, 33981073296,
  33784094373, 33586657439, 33388760026, 33190399656, 32991573809, 32792285040, 32592530799, 32392303333, 32191599986, 31990423346,
  31788770725, 31586650042, 31384047916, 31180945359, 30977350311, 30773259887, 30568764781, 30363690689, 30158117894, 29952043381,
  29745464095, 29538376937, 29330778766, 29122666397, 28914036601, 28704880199, 28495199776, 28284991960, 28074253330, 27862980416,
  27651169694, 27438811398, 27225908098, 27012456108, 26798451699, 26583891058, 26368763860, 26153072660, 25936813489, 25719982288,
  25502574944, 25284587277, 25066015039, 24846853910, 24627092571, 24406733490, 24185772124, 23964203849, 23742023960, 23519227670,
  23295897880, 23072102963, 22847661575, 22622583322, 22396847919, 22170449861, 21943398928, 21715674026, 21487269354, 21258274024,
  21028586835, 20798201600, 20567112036, 20335311698, 20102794023, 19869552326, 19635596896, 19400903563, 19165465197, 18929274473,
  18692341936, 18454641898, 18216166559, 17976926618, 17736895127, 17496121268, 17254558172, 17012177572, 16768970452, 16524927522,
  16280039273, 16034316803, 15787729188, 15540266133, 15291917083, 15042671144, 14792539612, 14541488457, 14289505807, 14036579456,
  13782731129, 13527931658, 13272115640, 13015323604, 12757529057, 12498694862, 12238846856, 11977924855, 11715964258, 11452890643,
  11188725184, 10923439060, 10657011418, 10389426316, 10120659446, 9850685294, 9579484926, 9307034666, 9033309971, 8758287070,
  8481933604, 8204245482, 7925167318, 7644667221, 7362711567, 7079264550, 6794287898, 6507741745, 6219582444, 5929764467,
  5638238363, 5344962559, 5049865051, 4752883883, 4453951847, 4152995217, 3849933067, 3544676696, 3237127217, 2927178680,
  2614699512, 2299548151, 1981561728, 1660549633, 1336287914, 1008502761, 676858814, 340928445, 0]

private def c171_out : List Nat :=
[0, 280678336, 560760735, 840247183, 1119137666, 1397432171, 1675130683, 1952233189, 2228739676, 2504650130,
  2779964537, 3054682884, 3328805157, 3602331343, 3875261428, 4147595399, 4419333243, 4690474947, 4961020497, 5230969881,
  5500323085, 5769080096, 6037240901, 6304805488, 6571773843, 6838145954, 7103921808, 7369101392, 7633684693, 7897671699,
  8161062398, 8423856776, 8686054822, 8947656523, 9208661867, 9469070842, 9728883435, 9988099635, 10246719429, 10504742806,
  10762169753, 11019000259, 11275234312, 11530871900, 11785913012, 12040357636, 12294205760, 12547457373, 12800112464, 13052171021,
  13303633033, 13554498489, 13804767378, 14054439689, 14303515411, 14551994533, 14799877043, 15047162932, 15293852188, 15539944801,
  15785440760, 16030340055, 16274642675, 16518348609, 16761457848, 17003970381, 17245886197, 17487205287, 17727927640, 17968053246,
  18207582096, 18446514179, 18684849485, 18922588004, 19159729727, 19396274643, 19632222743, 19867574017, 20102328455, 20336486047,
  20570046784, 20803010656, 21035377654, 21267147767, 21498320987, 21728897303, 21958876706, 22188259186, 22417044734, 22645233340,
  22872824994, 23099819687, 23326217409, 23552018150, 23777221900, 24001828650, 24225838390, 24449251110, 24672066800, 24894285450,
  25115907050, 25336931590, 25557359061, 25777189452, 25996422752, 26215058952, 26433098042, 26650540011, 26867384849, 27083632546,
  27299283091, 27514336474, 27728792685, 27942651713, 28155913548, 28368578179, 28580645595, 28792115786, 29002988742, 29213264452,
  29422942905, 29632024091, 29840507999, 30048394619, 30255683940, 30462375952, 30668470643, 30873968004, 31078868023, 31283170690,
  31486875995, 31689983927, 31892494476, 32094407631, 32295723382, 32496441718, 32696562629, 32896086105, 33095012135, 33293340710,
  33491071819, 33688205452, 33884741599, 34080680251, 34276021397, 34470765028, 34664911134, 34858459705, 35051410732, 35243764206,
  35435520117, 35626678456, 35817239214, 36007202382, 36196567951, 36385335912, 36573506257, 36761078977, 36948054064, 37134431510,
  37320211306, 37505393445, 37689977919, 37873964720, 38057353840, 38240145272, 38422339009, 38603935044, 38784933370, 38965333980,
  39145136868, 39324342027, 39502949450, 39680959132, 39858371067, 40035185249, 40211401673, 40387020333, 40562041224, 40736464340,
  40910289677, 41083517231, 41256146997, 41428178970, 41599613147, 41770449523, 41940688095, 42110328859, 42279371812, 42447816950,
  42615664271, 42782913772, 42949565450, 43115619303, 43281075328, 43445933523, 43610193887, 43773856417, 43936921112, 44099387971,
  44261256992, 44422528174, 44583201517, 44743277019, 44902754680, 45061634499, 45219916477, 45377600612, 45534686905, 45691175356,
  45847065965, 46002358732, 46157053658, 46311150743, 46464649988, 46617551393, 46769854959, 46921560687, 47072668578, 47223178633,
  47373090853, 47522405239, 47671121792, 47819240512, 47966761401, 48113684460, 48260009690, 48405737092, 48550866667, 48695398416,
  48839332340, 48982668439, 49125406714, 49267547166, 49409089794, 49550034600, 49690381583, 49830130743, 49969282079, 50107835591,
  50245791278, 50383149139, 50519909173, 50656071378, 50791635752, 50926602292, 51060970996, 51194741861, 51327914882, 51460490056,
  51592467378, 51723846843, 51854628445, 51984812178, 52114398034, 52243386006, 52371776086, 52499568264, 52626762530, 52753358874,
  52879357283, 53004757746, 53129560249, 53253764780, 53377371324, 53500379867, 53622790395, 53744602892, 53865817344, 53986433734,
  54106452047, 54225872268, 54344694380, 54462918367, 54580544213, 54697571902, 54814001418, 54929832745, 55045065867, 55159700769,
  55273737434, 55387175848, 55500015995, 55612257861, 55723901431, 55834946691, 55945393627, 56055242226, 56164492474, 56273144359,
  56381197869, 56488652992, 56595509717, 56701768034, 56807427932, 56912489401, 57016952433, 57120817019, 57224083152, 57326750824,
  57428820028, 57530290759, 57631163011, 57731436780, 57831112062, 57930188854, 58028667153, 58126546957, 58223828266, 58320511078,
  58416595395, 58512081217, 58606968546, 58701257385, 58794947737, 58888039606, 58980532997, 59072427916, 59163724369, 59254422363,
  59344521906, 59434023006, 59522925673, 59611229916, 59698935747, 59786043176, 59872552217, 59958462881, 60043775183, 60128489137,
  60212604758, 60296122061, 60379041063, 60461361781, 60543084232, 60624208435, 60704734409, 60784662173, 60863991747, 60942723152,
  61020856408, 61098391538, 61175328564, 61251667509, 61327408396, 61402551249, 61477096093, 61551042952, 61624391852, 61697142818,
  61769295876, 61840851052, 61911808374, 61982167868, 62051929561, 62121093481, 62189659656, 62257628113, 62324998880, 62391771986,
  62457947458, 62523525325, 62588505615, 62652888355, 62716673574, 62779861300, 62842451560, 62904444382, 62965839793, 63026637819,
  63086838488, 63146441825, 63205447857, 63263856608, 63321668104, 63378882368, 63435499424, 63491519295, 63546942002, 63601767567,
  63655996010, 63709627351, 63762661608, 63815098798, 63866938937, 63918182041, 63968828123, 64018877196, 64068329271, 64117184357,
  64165442463, 64213103595, 64260167757, 64306634953, 64352505183, 64397778446, 64442454740, 64486534059, 64530016396, 64572901741,
  64615190082, 64656881404, 64697975690, 64738472919, 64778373068, 64817676111, 64856382019, 64894490759, 64932002295, 64968916587,
  65005233592, 65040953262, 65076075546, 65110600388, 65144527728, 65177857501, 65210589638, 65242724064, 65274260698, 65305199455,
  65335540243, 65365282965, 65394427516, 65422973785, 65450921654, 65478270997, 65505021679, 65531173557, 65556726478, 65581680299,
  65606034885, 65629790110, 65652945859, 65675502028, 65697458521, 65718815251, 65739572138, 65759729109, 65779286100, 65798243053,
  65816599919, 65834356654, 65851513222, 65868069593, 65884025745, 65899381661, 65914137332, 65928292753, 65941847926, 65954802859,
  65967157566, 65978912066, 65990066383, 66000620547, 66010574594, 66019928564, 66028682504, 66036836465, 66044390501, 66051344673,
  66057699044, 66063453683, 66068608662, 66073164056, 66077119946, 66080476415, 66083233549, 66085391440, 66086950180, 66087909867,
  66088270600, 66088032482, 66087195619, 66085760119, 66083726093, 66081093653, 66077862917, 66074034003, 66069607029, 66064582117,
  66058959390, 66052738972, 66045920990, 66038505571, 66030492844, 66021882938, 66012675984, 66002872114, 65992471459, 65981474153,
  65969880329, 65957690120, 65944903660, 65931521082, 65917542521, 65902968109, 65887797980, 65872032265, 65855671097, 65838714607,
  65821162925, 65803016180, 65784274500, 65764938012, 65745006840, 65724481109, 65703360940, 65681646453, 65659337766, 65636434995,
  65612938257, 65588847671, 65564163354, 65538885419, 65513013976, 65486549132, 65459490989, 65431839648, 65403595203, 65374757748,
  65345327372, 65315304161, 65284688195, 65253479549, 65221678293, 65189284492, 65156298205, 65122719487, 65088548386, 65053784944,
  65018429198, 64982481178, 64945940908, 64908808405, 64871083679, 64832766736, 64793857574, 64754356184, 64714262549, 64673576643,
  64632298433, 64590427877, 64547964924, 64504909516, 64461261583, 64417021047, 64372187820, 64326761804, 64280742892, 64234130964,
  64186925892, 64139127536, 64090735744, 64041750352, 63992171184, 63941998051, 63891230753, 63839869074, 63787912786, 63735361647,
  63682215399, 63628473770, 63574136473, 63519203204, 63463673643, 63407547454, 63350824281, 63293503752, 63235585475, 63177069039,
  63117954013, 63058239945, 62997926362, 62937012768, 62875498644, 62813383446, 62750666605, 62687347525, 62623425584, 62558900129,
  62493770477, 62428035916, 62361695698, 62294749042, 62227195129, 62159033102, 62090262061, 62020881065, 61950889124, 61880285200,
  61809068200, 61737236975, 61664790312, 61591726931, 61518045475, 61443744506, 61368822490, 61293277786, 61217108623, 61140316395,
  61062902478, 60984868229, 60906215348, 60826945684, 60747060524, 60666561134, 60585448740, 60503724574, 60421389850, 60338445763,
  60254893491, 60170734168, 60085968936, 60000598918, 59914625219, 59828048927, 59740871083, 59653092686, 59564714768, 59475738398,
  59386164518, 59295994024, 59205227904, 59113867100, 59021912562, 58929365363, 58836226359, 58742496361, 58648176188, 58553266699,
  58457768676, 58361682882, 58265010061, 58167750939, 58069906223, 57971476630, 57872462859, 57772865558, 57672685356, 57571922895,
  57470578796, 57368653724, 57266148260, 57163062872, 57059398072, 56955154350, 56850332726, 56744933193, 56638956215, 56532402234,
  56425271673, 56317564934, 56209282398, 56100424425, 55990991354, 55880983469, 55770401066, 55659244422, 55547513790, 55435209403,
  55322331470, 55208880144, 55094855591, 54980257954, 54865087354, 54749343889, 54633027595, 54516138525, 54398676706, 54280642143,
  54162034815, 54042854679, 53923101666, 53802775682, 53681876568, 53560404180, 53438358348, 53315738876, 53192545543, 53068778100,
  52944436784, 52819522231, 52694034013, 52567971760, 52441334986, 52314123176, 52186335875, 52057972506, 51929032464, 51799515666,
  51669421440, 51538749080, 51407497848, 51275666972, 51143255648, 51010263036, 50876688361, 50742530712, 50607789141, 50472462663,
  50336550361, 50200051172, 50062963995, 49925287796, 49787021391, 49648163891, 49508714136, 49368670810, 49228032550, 49086797947,
  48944965546, 48802533964, 48659501645, 48515866983, 48371628319, 48226783941, 48081332212, 47935271305, 47788599336, 47641314360,
  47493414569, 47344897997, 47195762306, 47046005409, 46895625076, 46744618873, 46592984531, 46440719443, 46287821224, 46134287068,
  45980114308, 45825300126, 45669841596, 45513735719, 45356979369, 45199569289, 45041502132, 44882774431, 44723382596, 44563322919,
  44402591525, 44241184537, 44079097776, 43916326903, 43752867406, 43588714591, 43423863567, 43258309238, 43092046284, 42925069149,
  42757372021, 42588948878, 42419793312, 42249898591, 42079257629, 41907862950, 41735706649, 41562780349, 41389075142, 41214581553,
  41039289394, 40863187708, 40686264650, 40508507329, 40329901620, 40150431880, 39970080596, 39788827856, 39606649703, 39424085480,
  39241133456, 39057791891, 38874120624, 38690146901, 38505776301, 38321007021, 38135832972, 37950256579, 37764275983, 37577889304,
  37391094641, 37203885687, 37016264893, 36828230298, 36639779921, 36450911760, 36261619269, 36071895819, 35881748452, 35691184295,
  35500182737, 35308736919, 35116863388, 34924555253, 34731815053, 34538664477, 34345067750, 34151017728, 33956516903, 33761572702,
  33566172920, 33370315127, 33173996855, 32977215626, 32779968920, 32582259292, 32384084192, 32185435867, 31986311661, 31786714162,
  31586640682, 31386099140, 31185076155, 30983552739, 30781536832, 30579025549, 30376109584, 30172614633, 29968620979, 29764125607,
  29559125462, 29353617445, 29147598415, 28941065187, 28734014532, 28526437271, 28318335989, 28109707314, 27900547825, 27690854052,
  27480622471, 27269843316, 27058519157, 26846646308, 26634221040, 26421239540, 26207691483, 25993579424, 25778899394, 25563647334,
  25347819131, 25131410605, 24914417508, 24696835520, 24478653322, 24259873382, 24040491157, 23820502023, 23599901275, 23378684126,
  23156933477, 22934717701, 22711855454, 22488356342, 22264200080, 22039381163, 21813909371, 21587763609, 21360938078, 21133521889,
  20905413841, 20676607747, 20447097324, 20216876127, 19985937593, 19754275037, 19521898748, 19288784556, 19054925331, 18820313747,
  18584960351, 18348839454, 18111943256, 17874282456, 17635830106, 17396635388, 17156651433, 16915849974, 16674221995, 16431758206,
  16188449098, 15944305769, 15699297295, 15453413381, 15206643472, 14958976674, 14710424283, 14460952269, 14210548760, 13959201550,
  13706932364, 13453712034, 13199475157, 12944262262, 12688046856, 12430791802, 12172522937, 11913180077, 11652798621, 11391304147,
  11128717829, 10865010846, 10600162345, 10334156383, 10066968654, 9798573643, 9528952415, 9258081296, 8985935742, 8712491982,
  8437717656, 8161608675, 7884109652, 7605188696, 7324812183, 7042944307, 6759546796, 6474579784, 6187999624, 5899760788,
  5609813825, 5318117162, 5024598795, 4729196768, 4431843873, 4132466384, 3830983375, 3527306145, 3221335807, 2912966411,
  2602066384, 2288494164, 1972086882, 1652653928, 1329971350, 1003765338, 673700532, 339349304, 0]

private def c172_out : List Nat :=
[0, 280261857, 559929225, 839002085, 1117480417, 1395364203, 1672653425, 1949348063, 2225448099, 2500953515,
  2775864292, 3050180412, 3323901857, 3597028609, 3869560649, 4141497960, 4412840523, 4683588321, 4953741336, 5223299551,
  5492262948, 5760631509, 6028405217, 6295584055, 6562168005, 6828157051, 7093551175, 7358350361, 7622554591, 7886163849,
  8149178118, 8411597382, 8673421624, 8934650828, 9195284977, 9455324055, 9714768047, 9973616936, 10231870706, 10489529341,
  10746592826, 11003061145, 11258934282, 11514212222, 11768894950, 12022982450, 12276474707, 12529371706, 12781673432, 13033379870,
  13284491006, 13535006825, 13784927312, 14034252452, 14282982231, 14531116635, 14778655649, 15025599260, 15271947453, 15517700214,
  15762857529, 16007419385, 16251385767, 16494756662, 16737532057, 16979711938, 17221296292, 17462285105, 17702678364, 17942476055,
  18181678166, 18420284683, 18658295594, 18895710886, 19132530545, 19368754559, 19604382915, 19839415601, 20073852604, 20307693911,
  20540939509, 20773589387, 21005643531, 21237101929, 21467964569, 21698231438, 21927902524, 22156977815, 22385457298, 22613340961,
  22840628791, 23067320776, 23293416904, 23518917162, 23743821538, 23968130020, 24191842595, 24414959251, 24637479975, 24859404754,
  25080733577, 25301466430, 25521603302, 25741144179, 25960089049, 26178437900, 26396190719, 26613347493, 26829908210, 27045872857,
  27261241421, 27476013889, 27690190249, 27903770488, 28116754594, 28329142553, 28540934353, 28752129982, 28962729426, 29172732673,
  29382139710, 29590950524, 29799165103, 30006783433, 30213805503, 30420231299, 30626060809, 30831294020, 31035930920, 31239971496,
  31443415736, 31646263627, 31848515157, 32050170313, 32251229084, 32451691456, 32651557418, 32850826958, 33049500063, 33247576722,
  33445056923, 33641940653, 33838227901, 34033918656, 34229012906, 34423510639, 34617411844, 34810716510, 35003424625, 35195536179,
  35387051161, 35577969559, 35768291363, 35958016563, 36147145148, 36335677108, 36523612432, 36710951111, 36897693134, 37083838492,
  37269387176, 37454339175, 37638694481, 37822453084, 38005614976, 38188180147, 38370148589, 38551520293, 38732295251, 38912473455,
  39092054897, 39271039569, 39449427464, 39627218574, 39804412892, 39981010411, 40157011123, 40332415023, 40507222103, 40681432357,
  40855045780, 41028062365, 41200482106, 41372304998, 41543531036, 41714160214, 41884192527, 42053627971, 42222466541, 42390708232,
  42558353041, 42725400963, 42891851994, 43057706131, 43222963370, 43387623708, 43551687142, 43715153669, 43878023286, 44040295991,
  44201971781, 44363050654, 44523532607, 44683417639, 44842705748, 45001396932, 45159491190, 45316988520, 45473888921, 45630192392,
  45785898932, 45941008541, 46095521217, 46249436960, 46402755769, 46555477643, 46707602582, 46859130586, 47010061654, 47160395787,
  47310132984, 47459273244, 47607816568, 47755762955, 47903112406, 48049864920, 48196020496, 48341579135, 48486540836, 48630905599,
  48774673423, 48917844308, 49060418253, 49202395258, 49343775321, 49484558441, 49624744617, 49764333848, 49903326131, 50041721465,
  50179519848, 50316721276, 50453325748, 50589333259, 50724743807, 50859557387, 50993773996, 51127393628, 51260416278, 51392841941,
  51524670610, 51655902278, 51786536938, 51916574582, 52046015201, 52174858785, 52303105324, 52430754807, 52557807223, 52684262558,
  52810120800, 52935381934, 53060045946, 53184112821, 53307582544, 53430455100, 53552730472, 53674408644, 53795489600, 53915973323,
  54035859796, 54155149002, 54273840924, 54391935545, 54509432848, 54626332816, 54742635432, 54858340679, 54973448540, 55087958999,
  55201872040, 55315187647, 55427905803, 55540026494, 55651549704, 55762475418, 55872803622, 55982534302, 56091667444, 56200203035,
  56308141062, 56415481513, 56522224377, 56628369642, 56733917298, 56838867334, 56943219742, 57046974512, 57150131636, 57252691107,
  57354652917, 57456017061, 57556783532, 57656952326, 57756523438, 57855496865, 57953872604, 58051650653, 58148831010, 58245413675,
  58341398648, 58436785929, 58531575520, 58625767423, 58719361641, 58812358178, 58904757038, 58996558226, 59087761749, 59178367613,
  59268375825, 59357786394, 59446599328, 59534814637, 59622432332, 59709452423, 59795874922, 59881699842, 59966927195, 60051556996,
  60135589259, 60219023999, 60301861232, 60384100974, 60465743242, 60546788054, 60627235428, 60707085383, 60786337939, 60864993115,
  60943050932, 61020511411, 61097374574, 61173640443, 61249309040, 61324380389, 61398854513, 61472731436, 61546011182, 61618693776,
  61690779243, 61762267609, 61833158899, 61903453140, 61973150357, 62042250577, 62110753826, 62178660132, 62245969520, 62312682018,
  62378797653, 62444316451, 62509238439, 62573563644, 62637292092, 62700423810, 62762958824, 62824897160, 62886238843, 62946983899,
  63007132352, 63066684227, 63125639548, 63183998339, 63241760622, 63298926420, 63355495754, 63411468644, 63466845111, 63521625174,
  63575808851, 63629396159, 63682387114, 63734781731, 63786580024, 63837782005, 63888387686, 63938397076, 63987810184, 64036627017,
  64084847580, 64132471876, 64179499907, 64225931673, 64271767172, 64317006399, 64361649349, 64405696013, 64449146379, 64492000435,
  64534258165, 64575919550, 64616984569, 64657453197, 64697325408, 64736601171, 64775280452, 64813363214, 64850849417, 64887739016,
  64924031963, 64959728206, 64994827688, 65029330348, 65063236120, 65096544934, 65129256714, 65161371379, 65192888843, 65223809014,
  65254131793, 65283857075, 65312984749, 65341514695, 65369446787, 65396780890, 65423516860, 65449654545, 65475193800, 65500134490,
  65524476488, 65548219679, 65571363958, 65593909229, 65615855403, 65637202399, 65657950144, 65678098573, 65697647626, 65716597253,
  65734947409, 65752698057, 65769849167, 65786400714, 65802352680, 65817705054, 65832457831, 65846611011, 65860164600, 65873118611,
  65885473061, 65897227973, 65908383375, 65918939300, 65928895789, 65938252885, 65947010638, 65955169100, 65962728330, 65969688390,
  65976049346, 65981811269, 65986974232, 65991538313, 65995503594, 65998870159, 66001638097, 66003807500, 66005378462, 66006351080,
  66006725456, 66006501693, 66005679898, 66004260178, 66002242644, 65999627412, 65996414597, 65992604316, 65988196688, 65983191833,
  65977589874, 65971390935, 65964595141, 65957202619, 65949213496, 65940627900, 65931445961, 65921667809, 65911293574, 65900323387,
  65888757380, 65876595684, 65863838430, 65850485749, 65836537773, 65821994632, 65806856457, 65791123377, 65774795521, 65757873017,
  65740355992, 65722244571, 65703538880, 65684239041, 65664345176, 65643857404, 65622775843, 65601100609, 65578831815, 65555969576,
  65532514010, 65508465231, 65483823350, 65458588476, 65432760713, 65406340162, 65379326920, 65351721080, 65323522735, 65294731972,
  65265348874, 65235373519, 65204805981, 65173646328, 65141894623, 65109550924, 65076615283, 65043087747, 65008968357, 64974257148,
  64938954148, 64903059380, 64866572859, 64829494595, 64791824591, 64753562844, 64714709344, 64675264072, 64635227001, 64594598097,
  64553377317, 64511564610, 64469159914, 64426163161, 64382574270, 64338393153, 64293619712, 64248253838, 64202295411, 64155744301,
  64108600369, 64060863462, 64012533415, 63963610053, 63914093186, 63863982612, 63813278117, 63761979472, 63710086435, 63657598748,
  63604516140, 63550838323, 63496564994, 63441695833, 63386230504, 63330168653, 63273509908, 63216253877, 63158400150, 63099948298,
  63040897869, 62981248392, 62920999372, 62860150291, 62798700607, 62736649752, 62673997133, 62610742128, 62546884087, 62482422331,
  62417356148, 62351684794, 62285407490, 62218523421, 62151031732, 62082931528, 62014221870, 61944901773, 61874970202, 61804426069,
  61733268230, 61661495477, 61589106534, 61516100052, 61442474597, 61368228643, 61293360557, 61217868575, 61141754080, 61065018437,
  60987662992, 60909689432, 60831099592, 60751894747, 60672076156, 60591645033, 60510602600, 60428950062, 60346688604, 60263819395,
  60180343559, 60096262230, 60011576521, 59926287529, 59840396333, 59753903966, 59666811419, 59579119716, 59490829917, 59401942957,
  59312459724, 59222381199, 59131708316, 59040442018, 58948583369, 58856133220, 58763092374, 58669461645, 58575241884, 58480433867,
  58385038351, 58289056075, 58192487758, 58095334102, 57997595818, 57899273599, 57800368089, 57700879912, 57600809704, 57500158082,
  57398925704, 57297113148, 57194720878, 57091749401, 56988199204, 56884071299, 56779365679, 56674082803, 56568223110, 56461787019,
  56354774928, 56247187216, 56139024239, 56030286334, 55920973781, 55811086875, 55700625889, 55589591075, 55477982662, 55365800859,
  55253045815, 55139717695, 55025816640, 54911342770, 54796296181, 54680676909, 54564485005, 54447720496, 54330383385, 54212473651,
  54093991250, 53974936112, 53855308143, 53735107185, 53614333093, 53492985698, 53371064805, 53248570191, 53125501609, 53001859294,
  52877643878, 52752854934, 52627492093, 52501554872, 52375042757, 52247955295, 52120291913, 51992052007, 51863235495, 51733841706,
  51603869939, 51473319459, 51342189498, 51210479254, 51078187892, 50945314641, 50811858594, 50677818808, 50543194302, 50407984163,
  50272187333, 50135802716, 49998829284, 49861265859, 49723111554, 49584365216, 49445025534, 49305091153, 49164560671, 49023432639,
  48881705680, 48739378248, 48596448743, 48452915515, 48308776859, 48164031146, 48018676559, 47872711223, 47726133202, 47578940697,
  47431131751, 47282704038, 47133655481, 46983983861, 46833686756, 46682761908, 46531206723, 46379018827, 46226195428, 46072733872,
  45918631354, 45763884964, 45608491716, 45452448501, 45295752077, 45138399114, 44980386162, 44821709648, 44662365882, 44502351009,
  44341661170, 44180292208, 44018239804, 43855499469, 43692066532, 43527936127, 43363103183, 43197562406, 43031308269, 42864334987,
  42696636569, 42528206640, 42359038501, 42189125102, 42018459005, 41847032344, 41674836785, 41501863465, 41328102959, 41153545130,
  40978179078, 40801993019, 40624974129, 40447108357, 40268380142, 40088772063, 39908264314, 39726833068, 39545017457, 39362815777,
  39180226296, 38997247274, 38813938550, 38630327370, 38446319312, 38261912574, 38077101068, 37891887218, 37706269165, 37520245028,
  37333812908, 37146966496, 36959708244, 36772036192, 36583948357, 36395442738, 36206512790, 36017151882, 35827367058, 35637165444,
  35446526428, 35255443153, 35063932165, 34871986573, 34679608915, 34486820882, 34293586698, 34099899219, 33905760937, 33711179279,
  33516142040, 33320646790, 33124691061, 32928272375, 32731388212, 32534041126, 32336228569, 32137942787, 31939181124, 31739946168,
  31540235230, 31340056231, 31139395788, 30938234915, 30736581550, 30534432810, 30331879387, 30128746978, 29925115867, 29720983038,
  29516345436, 29311199962, 29105543475, 28899372790, 28692684678, 28485469960, 28277731221, 28069465088, 27860668142, 27651336911,
  27441467872, 27231051260, 27020089643, 26808579336, 26596516610, 26383897653, 26170712138, 25956962621, 25742645134, 25527755616,
  25312289955, 25096243971, 24879613417, 24662393972, 24444574316, 24226156919, 24007137237, 23787510646, 23567272441, 23346417835,
  23125029729, 22903176496, 22680676791, 22457540222, 22233746503, 22009290128, 21784180878, 21558397659, 21331934671, 21104881024,
  20877135519, 20648691968, 20419544088, 20189685434, 19959109443, 19727809429, 19495795683, 19263044033, 19029547350, 18795298309,
  18560307456, 18324549102, 18088015447, 17850717189, 17612627381, 17373795206, 17134173793, 16893734877, 16652469440, 16410368193,
  16167421628, 15923640842, 15678994910, 15433473539, 15187066173, 14939761917, 14691572068, 14442462596, 14192421629, 13941436962,
  13689530319, 13436672531, 13182798197, 12927947845, 12672094982, 12415202471, 12157296149, 11898315831, 11638296917, 11377164986,
  11114941210, 10851596770, 10587110811, 10321467392, 10054642205, 9786609737, 9517351052, 9246842475, 8975059463, 8701978246,
  8427566463, 8151820025, 7874683544, 7596125130, 7316111159, 7034605826, 6751570857, 6466966388, 6180748771, 5892872478,
  5603288057, 5311953937, 5018798113, 4723758628, 4426768276, 4127753329, 3826632863, 3523318176, 3217710381, 2909703527,
  2599166043, 2285956366, 1969911626, 1650841215, 1328521179, 1002677710, 672975447, 338986762, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 938 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 808 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117323049 118232530 1000000 tailC_130_1024 808 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 724791855663 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    724791855663 * 909481 ^ 250 ≤ 37 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 37 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 938, (runPrimalTours 938 130 1024 250 (gsInitList180 938)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 938) (b := 130) (epsP := 1024) (s_sub_b := 808) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117323049) (bp := 118232530) (p := 909481) (q := 1000000)
    (D := 1000000000) (A := 724791855663) (B := 37) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 938 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 769) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 938 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 768) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 938 170 44000 3 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 768) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 938 170 44000 17 c169_out = c170_out := by
  have ha0 : runPrimalTours 938 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 938 170 44000 17 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 938 170 44000 t c169_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 938 170 44000 14 3 c169_out).trans
        ((congrArg (runPrimalTours 938 170 44000 3) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 938 171 44000 6 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 767) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 938 172 44000 1 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 766) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 938 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 938 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 279121402 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 938 W14_D_FIN W14_EPS_172 (runCone 938 w14OuterCone c172_out) = 279121402 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 279121402 D24 (40988760 * 40988760) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 938 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 938 938 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 938 938 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 938, (gsSchedUQ24_180 938 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 938 w14OuterStages = (runPrimalTours 938 172 W14_EPS_172 1 (runPrimalTours 938 171 W14_EPS_172 6 (runPrimalTours 938 170 W14_EPS_172 17 (runPrimalTours 938 169 W14_EPS_172 3 (runPrimalTours 938 130 W14_EPS_PRE 250 (gsInitList180 938)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 938 w14OuterStages = (runPrimalTours 938 172 44000 1 (runPrimalTours 938 171 44000 6 (runPrimalTours 938 170 44000 17 (runPrimalTours 938 169 44000 3 (runPrimalTours 938 130 1024 250 (gsInitList180 938)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 938, (runPrimalTours 938 169 44000 3 (runPrimalTours 938 130 1024 250 (gsInitList180 938))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 938, (runPrimalTours 938 170 44000 17 (runPrimalTours 938 169 44000 3 (runPrimalTours 938 130 1024 250 (gsInitList180 938)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h1 r hr
  have h3 : ∀ r ≤ 938, (runPrimalTours 938 171 44000 6 (runPrimalTours 938 170 44000 17 (runPrimalTours 938 169 44000 3 (runPrimalTours 938 130 1024 250 (gsInitList180 938))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 938 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 938) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 938) (le_refl 938)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 938) (le_refl 938)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 279121402 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 938 W14_D_FIN W14_EPS_172
            (runCone 938 w14OuterCone (gsSchedUQ24_180 938 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 938 W14_D_FIN W14_EPS_172 (runCone 938 w14OuterCone c172_out) := hmono_n
      _ = 279121402 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((279121402 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((40988760 * 40988760 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
