import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 940` Hermite Multiplier (`gamma = 41744197 / 10000 = 4174.419700`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 169x3 -> 170x14 -> 171x8 -> 172x1` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `279734164` (`gamma_exact = 4174.407614 <= 4174.419700`).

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
def W14_GAMMA_NUM : Nat := 41744197
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 250 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 14 W14_EPS_172
  , .primal 171 8 W14_EPS_172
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
[0, 2371808832, 4738565888, 7100271168, 9456924672, 11808526400, 14155076352, 16496574528, 18833020928, 21164415552,
  23490758400, 25812049472, 28128288768, 30439476288, 32745612032, 35046696000, 37342728192, 39633708608, 41919637248, 44200514112,
  46476339200, 48747112512, 51012834048, 53273503808, 55529121792, 57779688000, 60025202432, 62265665088, 64501075968, 66731435072,
  68956742400, 71176997952, 73392201728, 75602353728, 77807453952, 80007502400, 82202499072, 84392443968, 86577337088, 88757178432,
  90931968000, 93101705792, 95266391808, 97426026048, 99580608512, 101730139200, 103874618112, 106014045248, 108148420608, 110277744192,
  112402016000, 114521236032, 116635404288, 118744520768, 120848585472, 122947598400, 125041559552, 127130468928, 129214326528, 131293132352,
  133366886400, 135435588672, 137499239168, 139557837888, 141611384832, 143659880000, 145703323392, 147741715008, 149775054848, 151803342912,
  153826579200, 155844763712, 157857896448, 159865977408, 161869006592, 163866984000, 165859909632, 167847783488, 169830605568, 171808375872,
  173781094400, 175748761152, 177711376128, 179668939328, 181621450752, 183568910400, 185511318272, 187448674368, 189380978688, 191308231232,
  193230432000, 195147580992, 197059678208, 198966723648, 200868717312, 202765659200, 204657549312, 206544387648, 208426174208, 210302908992,
  212174592000, 214041223232, 215902802688, 217759330368, 219610806272, 221457230400, 223298602752, 225134923328, 226966192128, 228792409152,
  230613574400, 232429687872, 234240749568, 236046759488, 237847717632, 239643624000, 241434478592, 243220281408, 245001032448, 246776731712,
  248547379200, 250312974912, 252073518848, 253829011008, 255579451392, 257324840000, 259065176832, 260800461888, 262530695168, 264255876672,
  265976006400, 267691084352, 269401110528, 271106084928, 272806007552, 274500878400, 276190697472, 277875464768, 279555180288, 281229844032,
  282899456000, 284564016192, 286223524608, 287877981248, 289527386112, 291171739200, 292811040512, 294445290048, 296074487808, 297698633792,
  299317728000, 300931770432, 302540761088, 304144699968, 305743587072, 307337422400, 308926205952, 310509937728, 312088617728, 313662245952,
  315230822400, 316794347072, 318352819968, 319906241088, 321454610432, 322997928000, 324536193792, 326069407808, 327597570048, 329120680512,
  330638739200, 332151746112, 333659701248, 335162604608, 336660456192, 338153256000, 339641004032, 341123700288, 342601344768, 344073937472,
  345541478400, 347003967552, 348461404928, 349913790528, 351361124352, 352803406400, 354240636672, 355672815168, 357099941888, 358522016832,
  359939040000, 361351011392, 362757931008, 364159798848, 365556614912, 366948379200, 368335091712, 369716752448, 371093361408, 372464918592,
  373831424000, 375192877632, 376549279488, 377900629568, 379246927872, 380588174400, 381924369152, 383255512128, 384581603328, 385902642752,
  387218630400, 388529566272, 389835450368, 391136282688, 392432063232, 393722792000, 395008468992, 396289094208, 397564667648, 398835189312,
  400100659200, 401361077312, 402616443648, 403866758208, 405112020992, 406352232000, 407587391232, 408817498688, 410042554368, 411262558272,
  412477510400, 413687410752, 414892259328, 416092056128, 417286801152, 418476494400, 419661135872, 420840725568, 422015263488, 423184749632,
  424349184000, 425508566592, 426662897408, 427812176448, 428956403712, 430095579200, 431229702912, 432358774848, 433482795008, 434601763392,
  435715680000, 436824544832, 437928357888, 439027119168, 440120828672, 441209486400, 442293092352, 443371646528, 444445148928, 445513599552,
  446576998400, 447635345472, 448688640768, 449736884288, 450780076032, 451818216000, 452851304192, 453879340608, 454902325248, 455920258112,
  456933139200, 457940968512, 458943746048, 459941471808, 460934145792, 461921768000, 462904338432, 463881857088, 464854323968, 465821739072,
  466784102400, 467741413952, 468693673728, 469640881728, 470583037952, 471520142400, 472452195072, 473379195968, 474301145088, 475218042432,
  476129888000, 477036681792, 477938423808, 478835114048, 479726752512, 480613339200, 481494874112, 482371357248, 483242788608, 484109168192,
  484970496000, 485826772032, 486677996288, 487524168768, 488365289472, 489201358400, 490032375552, 490858340928, 491679254528, 492495116352,
  493305926400, 494111684672, 494912391168, 495708045888, 496498648832, 497284200000, 498064699392, 498840147008, 499610542848, 500375886912,
  501136179200, 501891419712, 502641608448, 503386745408, 504126830592, 504861864000, 505591845632, 506316775488, 507036653568, 507751479872,
  508461254400, 509165977152, 509865648128, 510560267328, 511249834752, 511934350400, 512613814272, 513288226368, 513957586688, 514621895232,
  515281152000, 515935356992, 516584510208, 517228611648, 517867661312, 518501659200, 519130605312, 519754499648, 520373342208, 520987132992,
  521595872000, 522199559232, 522798194688, 523391778368, 523980310272, 524563790400, 525142218752, 525715595328, 526283920128, 526847193152,
  527405414400, 527958583872, 528506701568, 529049767488, 529587781632, 530120744000, 530648654592, 531171513408, 531689320448, 532202075712,
  532709779200, 533212430912, 533710030848, 534202579008, 534690075392, 535172520000, 535649912832, 536122253888, 536589543168, 537051780672,
  537508966400, 537961100352, 538408182528, 538850212928, 539287191552, 539719118400, 540145993472, 540567816768, 540984588288, 541396308032,
  541802976000, 542204592192, 542601156608, 542992669248, 543379130112, 543760539200, 544136896512, 544508202048, 544874455808, 545235657792,
  545591808000, 545942906432, 546288953088, 546629947968, 546965891072, 547296782400, 547622621952, 547943409728, 548259145728, 548569829952,
  548875462400, 549176043072, 549471571968, 549762049088, 550047474432, 550327848000, 550603169792, 550873439808, 551138658048, 551398824512,
  551653939200, 551904002112, 552149013248, 552388972608, 552623880192, 552853736000, 553078540032, 553298292288, 553512992768, 553722641472,
  553927238400, 554126783552, 554321276928, 554510718528, 554695108352, 554874446400, 555048732672, 555217967168, 555382149888, 555541280832,
  555695360000, 555844387392, 555988363008, 556127286848, 556261158912, 556389979200, 556513747712, 556632464448, 556746129408, 556854742592,
  556958304000, 557056813632, 557150271488, 557238677568, 557322031872, 557400334400, 557473585152, 557541784128, 557604931328, 557663026752,
  557716070400, 557764062272, 557807002368, 557844890688, 557877727232, 557905512000, 557928244992, 557945926208, 557958555648, 557966133312,
  557968659200, 557966133312, 557958555648, 557945926208, 557928244992, 557905512000, 557877727232, 557844890688, 557807002368, 557764062272,
  557716070400, 557663026752, 557604931328, 557541784128, 557473585152, 557400334400, 557322031872, 557238677568, 557150271488, 557056813632,
  556958304000, 556854742592, 556746129408, 556632464448, 556513747712, 556389979200, 556261158912, 556127286848, 555988363008, 555844387392,
  555695360000, 555541280832, 555382149888, 555217967168, 555048732672, 554874446400, 554695108352, 554510718528, 554321276928, 554126783552,
  553927238400, 553722641472, 553512992768, 553298292288, 553078540032, 552853736000, 552623880192, 552388972608, 552149013248, 551904002112,
  551653939200, 551398824512, 551138658048, 550873439808, 550603169792, 550327848000, 550047474432, 549762049088, 549471571968, 549176043072,
  548875462400, 548569829952, 548259145728, 547943409728, 547622621952, 547296782400, 546965891072, 546629947968, 546288953088, 545942906432,
  545591808000, 545235657792, 544874455808, 544508202048, 544136896512, 543760539200, 543379130112, 542992669248, 542601156608, 542204592192,
  541802976000, 541396308032, 540984588288, 540567816768, 540145993472, 539719118400, 539287191552, 538850212928, 538408182528, 537961100352,
  537508966400, 537051780672, 536589543168, 536122253888, 535649912832, 535172520000, 534690075392, 534202579008, 533710030848, 533212430912,
  532709779200, 532202075712, 531689320448, 531171513408, 530648654592, 530120744000, 529587781632, 529049767488, 528506701568, 527958583872,
  527405414400, 526847193152, 526283920128, 525715595328, 525142218752, 524563790400, 523980310272, 523391778368, 522798194688, 522199559232,
  521595872000, 520987132992, 520373342208, 519754499648, 519130605312, 518501659200, 517867661312, 517228611648, 516584510208, 515935356992,
  515281152000, 514621895232, 513957586688, 513288226368, 512613814272, 511934350400, 511249834752, 510560267328, 509865648128, 509165977152,
  508461254400, 507751479872, 507036653568, 506316775488, 505591845632, 504861864000, 504126830592, 503386745408, 502641608448, 501891419712,
  501136179200, 500375886912, 499610542848, 498840147008, 498064699392, 497284200000, 496498648832, 495708045888, 494912391168, 494111684672,
  493305926400, 492495116352, 491679254528, 490858340928, 490032375552, 489201358400, 488365289472, 487524168768, 486677996288, 485826772032,
  484970496000, 484109168192, 483242788608, 482371357248, 481494874112, 480613339200, 479726752512, 478835114048, 477938423808, 477036681792,
  476129888000, 475218042432, 474301145088, 473379195968, 472452195072, 471520142400, 470583037952, 469640881728, 468693673728, 467741413952,
  466784102400, 465821739072, 464854323968, 463881857088, 462904338432, 461921768000, 460934145792, 459941471808, 458943746048, 457940968512,
  456933139200, 455920258112, 454902325248, 453879340608, 452851304192, 451818216000, 450780076032, 449736884288, 448688640768, 447635345472,
  446576998400, 445513599552, 444445148928, 443371646528, 442293092352, 441209486400, 440120828672, 439027119168, 437928357888, 436824544832,
  435715680000, 434601763392, 433482795008, 432358774848, 431229702912, 430095579200, 428956403712, 427812176448, 426662897408, 425508566592,
  424349184000, 423184749632, 422015263488, 420840725568, 419661135872, 418476494400, 417286801152, 416092056128, 414892259328, 413687410752,
  412477510400, 411262558272, 410042554368, 408817498688, 407587391232, 406352232000, 405112020992, 403866758208, 402616443648, 401361077312,
  400100659200, 398835189312, 397564667648, 396289094208, 395008468992, 393722792000, 392432063232, 391136282688, 389835450368, 388529566272,
  387218630400, 385902642752, 384581603328, 383255512128, 381924369152, 380588174400, 379246927872, 377900629568, 376549279488, 375192877632,
  373831424000, 372464918592, 371093361408, 369716752448, 368335091712, 366948379200, 365556614912, 364159798848, 362757931008, 361351011392,
  359939040000, 358522016832, 357099941888, 355672815168, 354240636672, 352803406400, 351361124352, 349913790528, 348461404928, 347003967552,
  345541478400, 344073937472, 342601344768, 341123700288, 339641004032, 338153256000, 336660456192, 335162604608, 333659701248, 332151746112,
  330638739200, 329120680512, 327597570048, 326069407808, 324536193792, 322997928000, 321454610432, 319906241088, 318352819968, 316794347072,
  315230822400, 313662245952, 312088617728, 310509937728, 308926205952, 307337422400, 305743587072, 304144699968, 302540761088, 300931770432,
  299317728000, 297698633792, 296074487808, 294445290048, 292811040512, 291171739200, 289527386112, 287877981248, 286223524608, 284564016192,
  282899456000, 281229844032, 279555180288, 277875464768, 276190697472, 274500878400, 272806007552, 271106084928, 269401110528, 267691084352,
  265976006400, 264255876672, 262530695168, 260800461888, 259065176832, 257324840000, 255579451392, 253829011008, 252073518848, 250312974912,
  248547379200, 246776731712, 245001032448, 243220281408, 241434478592, 239643624000, 237847717632, 236046759488, 234240749568, 232429687872,
  230613574400, 228792409152, 226966192128, 225134923328, 223298602752, 221457230400, 219610806272, 217759330368, 215902802688, 214041223232,
  212174592000, 210302908992, 208426174208, 206544387648, 204657549312, 202765659200, 200868717312, 198966723648, 197059678208, 195147580992,
  193230432000, 191308231232, 189380978688, 187448674368, 185511318272, 183568910400, 181621450752, 179668939328, 177711376128, 175748761152,
  173781094400, 171808375872, 169830605568, 167847783488, 165859909632, 163866984000, 161869006592, 159865977408, 157857896448, 155844763712,
  153826579200, 151803342912, 149775054848, 147741715008, 145703323392, 143659880000, 141611384832, 139557837888, 137499239168, 135435588672,
  133366886400, 131293132352, 129214326528, 127130468928, 125041559552, 122947598400, 120848585472, 118744520768, 116635404288, 114521236032,
  112402016000, 110277744192, 108148420608, 106014045248, 103874618112, 101730139200, 99580608512, 97426026048, 95266391808, 93101705792,
  90931968000, 88757178432, 86577337088, 84392443968, 82202499072, 80007502400, 77807453952, 75602353728, 73392201728, 71176997952,
  68956742400, 66731435072, 64501075968, 62265665088, 60025202432, 57779688000, 55529121792, 53273503808, 51012834048, 48747112512,
  46476339200, 44200514112, 41919637248, 39633708608, 37342728192, 35046696000, 32745612032, 30439476288, 28128288768, 25812049472,
  23490758400, 21164415552, 18833020928, 16496574528, 14155076352, 11808526400, 9456924672, 7100271168, 4738565888, 2371808832,
  0]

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
[0, 338414617, 676109729, 1013085336, 1349341438, 1684878035, 2019695126, 2353792712, 2687170793, 3019829369,
  3351768439, 3682988004, 4013488064, 4343268618, 4672329667, 5000671211, 5328293249, 5655195782, 5981378809, 6306842331,
  6631586348, 6955610859, 7278915865, 7601501365, 7923367360, 8244513849, 8564940833, 8884648311, 9203636284, 9521904751,
  9839453713, 10156283169, 10472393120, 10787783565, 11102454505, 11416405939, 11729637868, 12042150291, 12353943209, 12665016621,
  12975370528, 13285004930, 13593919826, 13902115217, 14209591102, 14516347482, 14822384357, 15127701727, 15432299591, 15736177950,
  16039336804, 16341776153, 16643495997, 16944496336, 17244777170, 17544338499, 17843180323, 18141302642, 18438705456, 18735388765,
  19031352570, 19326596870, 19621121665, 19914926956, 20208012742, 20500379024, 20792025801, 21082953074, 21373160842, 21662649106,
  21951417866, 22239467121, 22526796872, 22813407119, 23099297862, 23384469100, 23668920834, 23952653064, 24235665790, 24517959012,
  24799532730, 25080386944, 25360521654, 25639936860, 25918632561, 26196608758, 26473865451, 26750402640, 27026220325, 27301318506,
  27575697183, 27849356356, 28122296024, 28394516188, 28666016848, 28936798004, 29206859655, 29476201802, 29744824444, 30012727582,
  30279911215, 30546375344, 30812119968, 31077145087, 31341450701, 31605036810, 31867903414, 32130050513, 32391478107, 32652186196,
  32912174779, 33171443857, 33429993429, 33687823495, 33944934056, 34201325111, 34456996660, 34711948703, 34966181240, 35219694270,
  35472487794, 35724561812, 35975916323, 36226551327, 36476466825, 36725662816, 36974139300, 37221896277, 37468933747, 37715251710,
  37960850166, 38205729114, 38449888555, 38693328489, 38936048915, 39178049834, 39419331245, 39659893149, 39899735545, 40138858434,
  40377261815, 40614945689, 40851910055, 41088154914, 41323680265, 41558486109, 41792572446, 42025939275, 42258586597, 42490514412,
  42721722720, 42952211521, 43181980815, 43411030603, 43639360884, 43866971659, 44093862928, 44320034691, 44545486948, 44770219699,
  44994232945, 45217526686, 45440100922, 45661955653, 45883090880, 46103506602, 46323202820, 46542179534, 46760436745, 46977974453,
  47194792658, 47410891360, 47626270560, 47840930257, 48054870452, 48268091146, 48480592338, 48692374029, 48903436219, 49113778909,
  49323402098, 49532305787, 49740489976, 49947954665, 50154699854, 50360725543, 50566031733, 50770618424, 50974485615, 51177633307,
  51380061500, 51581770194, 51782759389, 51983029085, 52182579282, 52381409980, 52579521178, 52776912877, 52973585076, 53169537776,
  53364770976, 53559284676, 53753078876, 53946153575, 54138508774, 54330144472, 54521060668, 54711257363, 54900734556, 55089492246,
  55277530434, 55464849118, 55651448299, 55837327976, 56022488148, 56206928815, 56390649977, 56573651632, 56755933781, 56937496423,
  57118339557, 57298463183, 57477867300, 57656551908, 57834517006, 58011762594, 58188288671, 58364095236, 58539182289, 58713549830,
  58887197858, 59060126372, 59232335372, 59403824857, 59574594827, 59744645282, 59913976221, 60082587643, 60250479549, 60417651937,
  60584104808, 60749838161, 60914851996, 61079146313, 61242721111, 61405576391, 61567712152, 61729128394, 61889825118, 62049802323,
  62209060009, 62367598176, 62525416825, 62682515956, 62838895569, 62994555664, 63149496241, 63303717302, 63457218846, 63610000874,
  63762063387, 63913406385, 64064029869, 64213933840, 64363118298, 64511583245, 64659328681, 64806354608, 64952661026, 65098247936,
  65243115340, 65387263239, 65530691634, 65673400526, 65815389917, 65956659808, 66097210200, 66237041095, 66376152494, 66514544399,
  66652216811, 66789169732, 66925403163, 67060917106, 67195711563, 67329786535, 67463142023, 67595778029, 67727694555, 67858891602,
  67989369171, 68119127264, 68248165882, 68376485026, 68504084697, 68630964896, 68757125625, 68882566884, 69007288673, 69131290994,
  69254573846, 69377137230, 69498981146, 69620105593, 69740510572, 69860196082, 69979162122, 70097408692, 70214935790, 70331743416,
  70447831568, 70563200245, 70677849445, 70791779167, 70904989408, 71017480167, 71129251441, 71240303229, 71350635527, 71460248333,
  71569141645, 71677315460, 71784769774, 71891504585, 71997519890, 72102815686, 72207391970, 72311248738, 72414385987, 72516803714,
  72618501916, 72719480589, 72819739731, 72919279337, 73018099405, 73116199931, 73213580912, 73310242345, 73406184227, 73501406555,
  73595909327, 73689692539, 73782756189, 73875100274, 73966724791, 74057629739, 74147815115, 74237280918, 74326027145, 74414053795,
  74501360867, 74587948359, 74673816270, 74758964600, 74843393348, 74927102513, 75010092096, 75092362096, 75173912515, 75254743352,
  75334854609, 75414246287, 75492918387, 75570870911, 75648103861, 75724617239, 75800411048, 75875485290, 75949839969, 76023475088,
  76096390651, 76168586662, 76240063125, 76310820044, 76380857424, 76450175270, 76518773588, 76586652383, 76653811661, 76720251428,
  76785971690, 76850972454, 76915253726, 76978815513, 77041657823, 77103780663, 77165184040, 77225867961, 77285832435, 77345077469,
  77403603071, 77461409249, 77518496012, 77574863367, 77630511322, 77685439886, 77739649066, 77793138871, 77845909308, 77897960385,
  77949292110, 77999904490, 78049797532, 78098971243, 78147425630, 78195160698, 78242176454, 78288472903, 78334050050, 78378907899,
  78423046455, 78466465720, 78509165697, 78551146387, 78592407791, 78632949909, 78672772740, 78711876282, 78750260532, 78787925485,
  78824871136, 78861097478, 78896604502, 78931392197, 78965460552, 78998809552, 79031439183, 79063349429, 79094540272, 79125011693,
  79154763672, 79183796190, 79212109226, 79239702758, 79266576764, 79292731222, 79318166110, 79342881405, 79366877085, 79390153127,
  79412709509, 79434546210, 79455663208, 79476060481, 79495738009, 79514695772, 79532933751, 79550451927, 79567250282, 79583328800,
  79598687464, 79613326260, 79627245173, 79640444190, 79652923300, 79664682491, 79675721755, 79686041083, 79695640468, 79704519904,
  79712679387, 79720118913, 79726838481, 79732838091, 79738117744, 79742677442, 79746517190, 79749636993, 79752036858, 79753716794,
  79754676811, 79754916921, 79754437137, 79753237473, 79751317946, 79748678573, 79745319374, 79741240369, 79736441579, 79730923028,
  79724684741, 79717726743, 79710049062, 79701651726, 79692534764, 79682698207, 79672142086, 79660866434, 79648871285, 79636156673,
  79622722633, 79608569201, 79593696415, 79578104311, 79561792928, 79544762305, 79527012480, 79508543493, 79489355383, 79469448191,
  79448821956, 79427476718, 79405412517, 79382629393, 79359127385, 79334906531, 79309966871, 79284308442, 79257931281, 79230835424,
  79203020907, 79174487763, 79145236026, 79115265727, 79084576896, 79053169562, 79021043751, 78988199487, 78954636793, 78920355689,
  78885356193, 78849638320, 78813202082, 78776047488, 78738174544, 78699583253, 78660273614, 78620245622, 78579499267, 78538034537,
  78495851414, 78452949875, 78409329892, 78364991433, 78319934458, 78274158923, 78227664776, 78180451960, 78132520410, 78083870054,
  78034500812, 77984412595, 77933605307, 77882078841, 77829833082, 77776867903, 77723183166, 77668778723, 77613654413, 77557810061,
  77501245478, 77443960460, 77385954787, 77327228221, 77267780541, 77207611545, 77146721049, 77085108884, 77022774898, 76959718954,
  76895940937, 76831440741, 76766218275, 76700273463, 76633606242, 76566216565, 76498104396, 76429269712, 76359712504, 76289432774,
  76218430536, 76146705814, 76074258645, 76001089075, 75927197161, 75852582970, 75777246577, 75701188067, 75624407534, 75546905080,
  75468680815, 75389734857, 75310067330, 75229678366, 75148568103, 75066736686, 74984184265, 74900910997, 74816917042, 74732202566,
  74646767739, 74560612735, 74473737732, 74386142912, 74297828465, 74208794592, 74119041497, 74028569384, 73937378460, 73845468929,
  73752840999, 73659494875, 73565430762, 73470648870, 73375149407, 73278932579, 73181998590, 73084347640, 72985979927, 72886895645,
  72787094986, 72686578137, 72585345282, 72483396598, 72380732259, 72277352432, 72173257280, 72068446960, 71962921621, 71856681409,
  71749726463, 71642056914, 71533672885, 71424574489, 71314761831, 71204235005, 71092994097, 70981039181, 70868370320, 70754987565,
  70640890956, 70526080521, 70410556274, 70294318216, 70177366335, 70059700605, 69941320984, 69822227413, 69702419819, 69581898110,
  69460662177, 69338711893, 69216047112, 69092667668, 68968573376, 68843764028, 68718239395, 68591999225, 68465043243, 68337371149,
  68208982617, 68079877295, 67950054804, 67819514735, 67688256651, 67556280083, 67423584532, 67290169463, 67156034307, 67021178458,
  66885601271, 66749302062, 66612280103, 66474534624, 66336064807, 66196869787, 66056948648, 65916300418, 65774924068, 65632818510,
  65489982590, 65346415085, 65202114699, 65057080058, 64911309703, 64764802082, 64617555545, 64469568330, 64320838556, 64171364205,
  64021143109, 63870172923, 63718451092, 63565979739, 63412761033, 63258797021, 63104089589, 62948640670, 62792452160, 62635526638,
  62477865323, 62319470041, 62160342581, 62000484695, 61839898098, 61678584467, 61516545442, 61353782626, 61190297539, 61026091709,
  60861166626, 60695523742, 60529164472, 60362090193, 60194302196, 60025801781, 59856590212, 59686668712, 59516038467, 59344700574,
  59172656141, 58999906237, 58826451892, 58652294096, 58477433800, 58301871915, 58125609310, 57948646763, 57770985063, 57592624958,
  57413567157, 57233812325, 57053361085, 56872214695, 56690374928, 56507842148, 56324616792, 56140699135, 55956089410, 55770787922,
  55584794812, 55398110175, 55210734791, 55022668656, 54833911718, 54644463878, 54454324986, 54263494845, 54071973208, 53879759907,
  53686854592, 53493256860, 53298966254, 53103982402, 52908304739, 52711932642, 52514865576, 52317102804, 52118643972, 51919488368,
  51719635069, 51519083090, 51317831381, 51115878828, 50913224410, 50709866878, 50505804911, 50301037119, 50095562039, 49889378305,
  49682484301, 49474878331, 49266558620, 49057523572, 48847771380, 48637299749, 48426106711, 48214190112, 48001547528, 47788176753,
  47574075134, 47359240312, 47143669374, 46927359592, 46710308037, 46492511643, 46273967246, 46054671518, 45834620962, 45613811962,
  45392240748, 45169903390, 44946795806, 44722913698, 44498252768, 44272808328, 44046575479, 43819549102, 43591723843, 43363094095,
  43133653989, 42903397365, 42672317761, 42440408386, 42207662182, 41974071593, 41739628644, 41504324908, 41268151456, 41031098807,
  40793156873, 40554314886, 40314561348, 40073883841, 39832268958, 39589702150, 39346167519, 39101647579, 38856122889, 38609571605,
  38361968816, 38113284826, 37864125187, 37614497822, 37364389352, 37113780793, 36862680086, 36611084350, 36359084281, 36106505578,
  35853428528, 35599850118, 35345767296, 35091176967, 34836075992, 34580461190, 34324329334, 34067671249, 33810489523, 33552780788,
  33294541626, 33035768570, 32776458101, 32516600456, 32256198208, 31995247676, 31733745134, 31471686774, 31209062273, 30945874192,
  30682118566, 30417791339, 30152888403, 29887405583, 29621338635, 29354683244, 29087428095, 28819575661, 28551121404, 28282060705,
  28012388865, 27742101101, 27471280320, 27199994900, 26928063503, 26655495741, 26382271335, 26108384785, 25833845878, 25558633526,
  25282741935, 25006260222, 24729087195, 24451216673, 24172642380, 23893357879, 23613356613, 23332631906, 23051194055, 22769018897,
  22486099311, 22202427981, 21918015462, 21632836074, 21346882026, 21060164027, 20772655139, 20484404555, 20195365416, 19905509466,
  19614827700, 19323310840, 19030949390, 18737754460, 18443695139, 18148761146, 17852941939, 17556226639, 17258626556, 16960107677,
  16660658146, 16360265774, 16058952302, 15756688581, 15453409228, 15149154792, 14843898799, 14537604135, 14230296659, 13921916211,
  13612498215, 13301968276, 12990347595, 12677607380, 12363726808, 12048689970, 11732472592, 11415049196, 11096400886, 10776504027,
  10455334119, 10132867438, 9809071673, 9483942788, 9157425452, 8829487836, 8500096382, 8169215356, 7836806563, 7502830223,
  7167242782, 6829998813, 6491048979, 6150351832, 5807835510, 5463438213, 5117092913, 4768726089, 4418257051, 4065597373,
  3710648494, 3353304854, 2993435358, 2630899042, 2265533802, 1897150053, 1525525275, 1150387806, 771405869, 388158997,
  0]

private def eVec130 : List Nat :=
[0, 4153882, 8303669, 12449317, 16590783, 20728023, 24860996, 28989658, 33113966, 37233877,
  41349349, 45460340, 49566806, 53668706, 57765998, 61858639, 65946586, 70029799, 74108235, 78181853,
  82250611, 86314466, 90373379, 94427307, 98476209, 102520043, 106558770, 110592347, 114620734, 118643891,
  122661775, 126674348, 130681567, 134683394, 138679787, 142670706, 146656111, 150635963, 154610221, 158578846,
  162541797, 166499036, 170450523, 174396218, 178336082, 182270076, 186198161, 190120297, 194036447, 197946572,
  201850632, 205748589, 209640404, 213526040, 217405459, 221278621, 225145490, 229006026, 232860193, 236707953,
  240549268, 244384101, 248212414, 252034170, 255849333, 259657864, 263459727, 267254886, 271043304, 274824943,
  278599768, 282367743, 286128831, 289882995, 293630201, 297370412, 301103592, 304829706, 308548718, 312260593,
  315965295, 319662790, 323353042, 327036016, 330711677, 334379992, 338040924, 341694440, 345340505, 348979085,
  352610146, 356233654, 359849575, 363457875, 367058520, 370651478, 374236714, 377814196, 381383889, 384945762,
  388499781, 392045913, 395584126, 399114386, 402636663, 406150923, 409657134, 413155264, 416645281, 420127154,
  423600850, 427066338, 430523586, 433972564, 437413240, 440845583, 444269561, 447685145, 451092304, 454491006,
  457881221, 461262920, 464636072, 468000646, 471356613, 474703943, 478042607, 481372574, 484693816, 488006303,
  491310006, 494604895, 497890943, 501168119, 504436396, 507695745, 510946137, 514187545, 517419940, 520643293,
  523857578, 527062767, 530258831, 533445743, 536623477, 539792004, 542951297, 546101331, 549242077, 552373509,
  555495601, 558608326, 561711657, 564805570, 567890036, 570965032, 574030530, 577086506, 580132933, 583169787,
  586197042, 589214673, 592222654, 595220962, 598209572, 601188458, 604157597, 607116964, 610066535, 613006286,
  615936194, 618856233, 621766381, 624666615, 627556910, 630437244, 633307593, 636167935, 639018247, 641858506,
  644688689, 647508775, 650318741, 653118564, 655908223, 658687697, 661456962, 664215998, 666964783, 669703296,
  672431516, 675149422, 677856992, 680554207, 683241045, 685917486, 688583509, 691239095, 693884224, 696518875,
  699143028, 701756665, 704359764, 706952309, 709534278, 712105653, 714666414, 717216544, 719756023, 722284833,
  724802956, 727310372, 729807065, 732293016, 734768207, 737232620, 739686239, 742129045, 744561022, 746982152,
  749392417, 751791803, 754180291, 756557865, 758924508, 761280205, 763624939, 765958694, 768281455, 770593205,
  772893929, 775183611, 777462237, 779729790, 781986257, 784231622, 786465870, 788688987, 790900958, 793101769,
  795291407, 797469855, 799637102, 801793133, 803937934, 806071493, 808193795, 810304827, 812404577, 814493032,
  816570178, 818636004, 820690496, 822733643, 824765432, 826785851, 828794888, 830792531, 832778769, 834753591,
  836716984, 838668938, 840609442, 842538484, 844456055, 846362142, 848256737, 850139827, 852011405, 853871458,
  855719977, 857556953, 859382375, 861196235, 862998523, 864789229, 866568345, 868335861, 870091769, 871836060,
  873568726, 875289758, 876999147, 878696887, 880382969, 882057384, 883720126, 885371187, 887010559, 888638235,
  890254208, 891858471, 893451017, 895031840, 896600933, 898158289, 899703902, 901237766, 902759875, 904270223,
  905768805, 907255615, 908730646, 910193895, 911645356, 913085023, 914512892, 915928958, 917333217, 918725664,
  920106294, 921475104, 922832089, 924177246, 925510570, 926832058, 928141706, 929439511, 930725470, 931999580,
  933261838, 934512240, 935750784, 936977468, 938192289, 939395245, 940586334, 941765554, 942932902, 944088377,
  945231978, 946363703, 947483550, 948591519, 949687609, 950771818, 951844145, 952904591, 953953155, 954989836,
  956014633, 957027548, 958028580, 959017728, 959994995, 960960379, 961913882, 962855503, 963785245, 964703108,
  965609094, 966503202, 967385436, 968255796, 969114284, 969960902, 970795652, 971618535, 972429555, 973228713,
  974016012, 974791455, 975555044, 976306782, 977046672, 977774718, 978490922, 979195289, 979887820, 980568521,
  981237396, 981894447, 982539679, 983173096, 983794704, 984404505, 985002505, 985588708, 986163119, 986725744,
  987276587, 987815654, 988342950, 988858480, 989362251, 989854267, 990334535, 990803061, 991259851, 991704912,
  992138248, 992559868, 992969778, 993367985, 993754495, 994129315, 994492453, 994843917, 995183712, 995511847,
  995828330, 996133169, 996426370, 996707943, 996977895, 997236235, 997482970, 997718111, 997941664, 998153639,
  998354045, 998542891, 998720185, 998885938, 999040157, 999182854, 999314037, 999433716, 999541901, 999638601,
  999723828, 999797590, 999859898, 999910763, 999950195, 999978205, 999994803, 1000000000, 999993807, 999976236,
  999947296, 999907001, 999855360, 999792386, 999718090, 999632484, 999535580, 999427389, 999307925, 999177199,
  999035223, 998882011, 998717574, 998541925, 998355078, 998157045, 997947839, 997727474, 997495963, 997253318,
  996999555, 996734686, 996458726, 996171688, 995873586, 995564435, 995244249, 994913042, 994570828, 994217624,
  993853442, 993478298, 993092208, 992695186, 992287247, 991868407, 991438681, 990998085, 990546635, 990084347,
  989611235, 989127318, 988632609, 988127127, 987610887, 987083906, 986546200, 985997786, 985438681, 984868902,
  984288466, 983697390, 983095692, 982483388, 981860496, 981227035, 980583020, 979928472, 979263406, 978587842,
  977901797, 977205289, 976498338, 975780960, 975053175, 974315002, 973566459, 972807565, 972038338, 971258798,
  970468964, 969668855, 968858490, 968037889, 967207070, 966366055, 965514861, 964653510, 963782020, 962900412,
  962008705, 961106920, 960195077, 959273196, 958341297, 957399401, 956447528, 955485698, 954513933, 953532253,
  952540679, 951539232, 950527932, 949506800, 948475858, 947435127, 946384628, 945324382, 944254411, 943174736,
  942085378, 940986360, 939877702, 938759427, 937631555, 936494110, 935347113, 934190585, 933024549, 931849027,
  930664040, 929469612, 928265764, 927052518, 925829898, 924597925, 923356621, 922106010, 920846113, 919576954,
  918298554, 917010937, 915714126, 914408143, 913093011, 911768753, 910435393, 909092953, 907741459, 906380934,
  905011401, 903632885, 902245411, 900849002, 899443684, 898029481, 896606419, 895174522, 893733816, 892284326,
  890826077, 889359096, 887883408, 886399038, 884906014, 883404360, 881894104, 880375272, 878847889, 877311983,
  875767580, 874214708, 872653392, 871083659, 869505537, 867919053, 866324234, 864721108, 863109700, 861490039,
  859862153, 858226069, 856581814, 854929416, 853268902, 851600301, 849923641, 848238948, 846546252, 844845580,
  843136960, 841420419, 839695987, 837963691, 836223560, 834475621, 832719903, 830956434, 829185242, 827406356,
  825619804, 823825613, 822023814, 820214433, 818397500, 816573042, 814741089, 812901668, 811054808, 809200537,
  807338884, 805469877, 803593545, 801709916, 799819018, 797920880, 796015531, 794102998, 792183310, 790256495,
  788322583, 786381600, 784433576, 782478539, 780516516, 778547537, 776571630, 774588822, 772599143, 770602619,
  768599280, 766589154, 764572268, 762548650, 760518330, 758481334, 756437690, 754387427, 752330573, 750267155,
  748197201, 746120739, 744037797, 741948401, 739852581, 737750364, 735641777, 733526847, 731405602, 729278070,
  727144279, 725004254, 722858024, 720705615, 718547056, 716382373, 714211593, 712034743, 709851850, 707662941,
  705468043, 703267183, 701060387, 698847683, 696629096, 694404653, 692174381, 689938306, 687696455, 685448854,
  683195529, 680936506, 678671811, 676401489, 674125582, 671844133, 669557185, 667264781, 664966961, 662663769,
  660355244, 658041429, 655722364, 653398089, 651068644, 648734070, 646394405, 644049689, 641699961, 639345258,
  636985620, 634621085, 632251690, 629877472, 627498468, 625114716, 622726252, 620333112, 617935332, 615532948,
  613125995, 610714508, 608298523, 605878073, 603453194, 601023918, 598590281, 596152316, 593710055, 591263533,
  588812781, 586357832, 583898719, 581435474, 578968127, 576496712, 574021259, 571541799, 569058364, 566570983,
  564079687, 561584506, 559085470, 556582609, 554075952, 551565529, 549051367, 546533497, 544011946, 541486743,
  538957916, 536425493, 533889502, 531349969, 528806923, 526260389, 523710396, 521156970, 518600136, 516039922,
  513476353, 510909455, 508339254, 505765775, 503189044, 500609084, 498025922, 495439582, 492850088, 490257464,
  487661735, 485062924, 482461056, 479856153, 477248240, 474637338, 472023472, 469406664, 466786936, 464164312,
  461538813, 458910461, 456279279, 453645288, 451008509, 448368965, 445726677, 443081665, 440433951, 437783555,
  435130498, 432474800, 429816482, 427155565, 424492067, 421826008, 419157410, 416486290, 413812669, 411136565,
  408457998, 405776987, 403093551, 400407707, 397719475, 395028873, 392335920, 389640633, 386943030, 384243129,
  381540948, 378836504, 376129815, 373420899, 370709771, 367996449, 365280951, 362563292, 359843489, 357121560,
  354397520, 351671386, 348945252, 346219118, 343492984, 340766850, 338040716, 335314582, 332588448, 329862314,
  327136180, 324410046, 321683912, 318957778, 316231644, 313505510, 310779376, 308053242, 305327108, 302600974,
  299874840, 297148706, 294422572, 291696438, 288970304, 286244170, 283518036, 280791902, 278065768, 275339634,
  272613500, 269887365, 267161230, 264435095, 261708960, 258982825, 256256690, 253530555, 250804420, 248078285,
  245352150, 242626015, 239899880, 237173745, 234447610, 231721475, 228995340, 226269205, 223543070, 220816935,
  218090800, 215364665, 212638530, 209912395, 207186260, 204460125, 201733990, 199007855, 196281720, 193555585,
  190829450, 188103315, 185377180, 182651045, 179924910, 177198775, 174472640, 171746505, 169020370, 166294235,
  163568100, 160841965, 158115830, 155389695, 152663560, 149937425, 147211290, 144485155, 141759020, 139032885,
  136306750, 133580615, 130854480, 128128345, 125402210, 122676075, 119949940, 117223805, 114497670, 111771535,
  109045400, 106319265, 103593130, 100866995, 98140860, 95414725, 92688590, 89962455, 87236320, 84510185,
  81784050, 79057915, 76331780, 73605645, 70879510, 68153375, 65427240, 62701105, 59974970, 57248835,
  54522700, 51796565, 49070430, 46344295, 43618160, 40892025, 38165890, 35439755, 32713620, 29987485,
  27261350, 24535215, 21809080, 19082945, 16356810, 13630675, 10904540, 8178405, 5452270, 2726135,
  0]

private def u130 : List Nat :=
[0, 338414618, 676109730, 1013085337, 1349341439, 1684878036, 2019695128, 2353792714, 2687170795, 3019829371,
  3351768441, 3682988006, 4013488067, 4343268621, 4672329670, 5000671214, 5328293252, 5655195785, 5981378813, 6306842335,
  6631586352, 6955610863, 7278915869, 7601501369, 7923367365, 8244513854, 8564940838, 8884648316, 9203636289, 9521904756,
  9839453719, 10156283175, 10472393126, 10787783571, 11102454511, 11416405945, 11729637875, 12042150298, 12353943216, 12665016628,
  12975370535, 13285004937, 13593919833, 13902115225, 14209591110, 14516347490, 14822384365, 15127701735, 15432299599, 15736177959,
  16039336813, 16341776162, 16643496006, 16944496345, 17244777179, 17544338509, 17843180333, 18141302652, 18438705466, 18735388775,
  19031352580, 19326596881, 19621121676, 19914926967, 20208012753, 20500379035, 20792025812, 21082953085, 21373160854, 21662649118,
  21951417878, 22239467133, 22526796884, 22813407131, 23099297875, 23384469113, 23668920847, 23952653077, 24235665803, 24517959025,
  24799532743, 25080386958, 25360521668, 25639936874, 25918632575, 26196608772, 26473865465, 26750402655, 27026220340, 27301318521,
  27575697198, 27849356371, 28122296039, 28394516203, 28666016864, 28936798020, 29206859671, 29476201818, 29744824460, 30012727598,
  30279911231, 30546375361, 30812119985, 31077145104, 31341450718, 31605036827, 31867903431, 32130050530, 32391478125, 32652186214,
  32912174797, 33171443875, 33429993447, 33687823513, 33944934074, 34201325130, 34456996679, 34711948722, 34966181259, 35219694289,
  35472487813, 35724561831, 35975916343, 36226551347, 36476466845, 36725662836, 36974139320, 37221896297, 37468933767, 37715251731,
  37960850187, 38205729135, 38449888576, 38693328510, 38936048936, 39178049855, 39419331266, 39659893171, 39899735567, 40138858456,
  40377261837, 40614945711, 40851910077, 41088154936, 41323680288, 41558486132, 41792572469, 42025939298, 42258586620, 42490514435,
  42721722743, 42952211544, 43181980839, 43411030627, 43639360908, 43866971683, 44093862952, 44320034715, 44545486972, 44770219723,
  44994232970, 45217526711, 45440100947, 45661955678, 45883090905, 46103506627, 46323202845, 46542179559, 46760436771, 46977974479,
  47194792684, 47410891386, 47626270586, 47840930283, 48054870478, 48268091172, 48480592364, 48692374056, 48903436246, 49113778936,
  49323402125, 49532305814, 49740490003, 49947954692, 50154699881, 50360725571, 50566031761, 50770618452, 50974485643, 51177633335,
  51380061528, 51581770222, 51782759417, 51983029113, 52182579311, 52381410009, 52579521207, 52776912906, 52973585105, 53169537805,
  53364771005, 53559284705, 53753078905, 53946153604, 54138508804, 54330144502, 54521060698, 54711257393, 54900734586, 55089492276,
  55277530464, 55464849148, 55651448329, 55837328007, 56022488179, 56206928846, 56390650008, 56573651663, 56755933812, 56937496454,
  57118339588, 57298463214, 57477867331, 57656551940, 57834517038, 58011762626, 58188288703, 58364095268, 58539182321, 58713549862,
  58887197890, 59060126404, 59232335404, 59403824889, 59574594860, 59744645315, 59913976254, 60082587676, 60250479582, 60417651970,
  60584104841, 60749838194, 60914852029, 61079146346, 61242721144, 61405576425, 61567712186, 61729128428, 61889825152, 62049802357,
  62209060043, 62367598210, 62525416859, 62682515990, 62838895603, 62994555698, 63149496275, 63303717337, 63457218881, 63610000909,
  63762063422, 63913406420, 64064029904, 64213933875, 64363118333, 64511583280, 64659328716, 64806354643, 64952661061, 65098247972,
  65243115376, 65387263275, 65530691670, 65673400562, 65815389953, 65956659844, 66097210236, 66237041131, 66376152530, 66514544435,
  66652216847, 66789169768, 66925403199, 67060917143, 67195711600, 67329786572, 67463142060, 67595778066, 67727694592, 67858891639,
  67989369208, 68119127301, 68248165919, 68376485063, 68504084734, 68630964933, 68757125662, 68882566921, 69007288711, 69131291032,
  69254573884, 69377137268, 69498981184, 69620105631, 69740510610, 69860196120, 69979162160, 70097408730, 70214935828, 70331743454,
  70447831606, 70563200283, 70677849483, 70791779205, 70904989446, 71017480206, 71129251480, 71240303268, 71350635566, 71460248372,
  71569141684, 71677315499, 71784769813, 71891504624, 71997519929, 72102815725, 72207392009, 72311248777, 72414386026, 72516803753,
  72618501955, 72719480628, 72819739770, 72919279376, 73018099444, 73116199970, 73213580952, 73310242385, 73406184267, 73501406595,
  73595909367, 73689692579, 73782756229, 73875100314, 73966724831, 74057629779, 74147815155, 74237280958, 74326027185, 74414053835,
  74501360907, 74587948399, 74673816310, 74758964640, 74843393388, 74927102553, 75010092136, 75092362136, 75173912555, 75254743392,
  75334854649, 75414246327, 75492918427, 75570870952, 75648103902, 75724617280, 75800411089, 75875485331, 75949840010, 76023475129,
  76096390692, 76168586703, 76240063166, 76310820085, 76380857465, 76450175311, 76518773629, 76586652424, 76653811702, 76720251469,
  76785971731, 76850972495, 76915253767, 76978815554, 77041657864, 77103780704, 77165184081, 77225868002, 77285832476, 77345077510,
  77403603112, 77461409290, 77518496053, 77574863408, 77630511363, 77685439927, 77739649107, 77793138912, 77845909349, 77897960426,
  77949292151, 77999904531, 78049797573, 78098971284, 78147425671, 78195160739, 78242176495, 78288472944, 78334050091, 78378907940,
  78423046496, 78466465761, 78509165738, 78551146428, 78592407832, 78632949950, 78672772781, 78711876323, 78750260573, 78787925526,
  78824871177, 78861097519, 78896604543, 78931392238, 78965460593, 78998809593, 79031439224, 79063349470, 79094540313, 79125011734,
  79154763713, 79183796231, 79212109267, 79239702799, 79266576805, 79292731263, 79318166151, 79342881446, 79366877126, 79390153168,
  79412709550, 79434546251, 79455663249, 79476060522, 79495738050, 79514695813, 79532933792, 79550451968, 79567250323, 79583328841,
  79598687505, 79613326301, 79627245214, 79640444231, 79652923341, 79664682532, 79675721796, 79686041124, 79695640509, 79704519945,
  79712679428, 79720118954, 79726838522, 79732838132, 79738117785, 79742677483, 79746517231, 79749637034, 79752036899, 79753716835,
  79754676852, 79754916962, 79754437178, 79753237514, 79751317987, 79748678614, 79745319415, 79741240410, 79736441620, 79730923069,
  79724684782, 79717726784, 79710049103, 79701651767, 79692534805, 79682698248, 79672142127, 79660866475, 79648871326, 79636156714,
  79622722674, 79608569242, 79593696456, 79578104352, 79561792968, 79544762345, 79527012520, 79508543533, 79489355423, 79469448231,
  79448821996, 79427476758, 79405412557, 79382629433, 79359127425, 79334906571, 79309966911, 79284308482, 79257931321, 79230835464,
  79203020947, 79174487803, 79145236066, 79115265767, 79084576936, 79053169602, 79021043791, 78988199527, 78954636833, 78920355729,
  78885356233, 78849638360, 78813202121, 78776047527, 78738174583, 78699583292, 78660273653, 78620245661, 78579499306, 78538034576,
  78495851453, 78452949914, 78409329931, 78364991472, 78319934497, 78274158962, 78227664815, 78180451999, 78132520449, 78083870093,
  78034500851, 77984412634, 77933605346, 77882078880, 77829833120, 77776867941, 77723183204, 77668778761, 77613654451, 77557810099,
  77501245516, 77443960498, 77385954825, 77327228259, 77267780579, 77207611583, 77146721087, 77085108922, 77022774936, 76959718992,
  76895940975, 76831440779, 76766218312, 76700273500, 76633606279, 76566216602, 76498104433, 76429269749, 76359712541, 76289432811,
  76218430573, 76146705851, 76074258682, 76001089112, 75927197198, 75852583007, 75777246614, 75701188104, 75624407571, 75546905116,
  75468680851, 75389734893, 75310067366, 75229678402, 75148568139, 75066736722, 74984184301, 74900911033, 74816917078, 74732202602,
  74646767775, 74560612771, 74473737768, 74386142948, 74297828500, 74208794627, 74119041532, 74028569419, 73937378495, 73845468964,
  73752841034, 73659494910, 73565430797, 73470648905, 73375149442, 73278932614, 73181998625, 73084347675, 72985979961, 72886895679,
  72787095020, 72686578171, 72585345316, 72483396632, 72380732293, 72277352466, 72173257314, 72068446994, 71962921655, 71856681443,
  71749726497, 71642056948, 71533672918, 71424574522, 71314761864, 71204235038, 71092994130, 70981039214, 70868370353, 70754987598,
  70640890989, 70526080554, 70410556307, 70294318249, 70177366368, 70059700637, 69941321016, 69822227445, 69702419851, 69581898142,
  69460662209, 69338711925, 69216047144, 69092667700, 68968573408, 68843764060, 68718239427, 68591999256, 68465043274, 68337371180,
  68208982648, 68079877326, 67950054835, 67819514766, 67688256682, 67556280114, 67423584563, 67290169494, 67156034337, 67021178488,
  66885601301, 66749302092, 66612280133, 66474534654, 66336064837, 66196869817, 66056948678, 65916300448, 65774924098, 65632818540,
  65489982619, 65346415114, 65202114728, 65057080087, 64911309732, 64764802111, 64617555574, 64469568359, 64320838585, 64171364234,
  64021143138, 63870172951, 63718451120, 63565979767, 63412761061, 63258797049, 63104089617, 62948640698, 62792452188, 62635526666,
  62477865351, 62319470068, 62160342608, 62000484722, 61839898125, 61678584494, 61516545469, 61353782653, 61190297566, 61026091736,
  60861166653, 60695523769, 60529164498, 60362090219, 60194302222, 60025801807, 59856590238, 59686668738, 59516038493, 59344700600,
  59172656167, 58999906263, 58826451917, 58652294121, 58477433825, 58301871940, 58125609335, 57948646788, 57770985088, 57592624983,
  57413567182, 57233812350, 57053361109, 56872214719, 56690374952, 56507842172, 56324616816, 56140699159, 55956089434, 55770787946,
  55584794836, 55398110199, 55210734814, 55022668679, 54833911741, 54644463901, 54454325009, 54263494868, 54071973231, 53879759930,
  53686854615, 53493256882, 53298966276, 53103982424, 52908304761, 52711932664, 52514865598, 52317102826, 52118643994, 51919488390,
  51719635091, 51519083111, 51317831402, 51115878849, 50913224431, 50709866899, 50505804932, 50301037140, 50095562060, 49889378326,
  49682484321, 49474878351, 49266558640, 49057523592, 48847771400, 48637299769, 48426106731, 48214190132, 48001547548, 47788176773,
  47574075153, 47359240331, 47143669393, 46927359611, 46710308056, 46492511662, 46273967265, 46054671537, 45834620981, 45613811980,
  45392240766, 45169903408, 44946795824, 44722913716, 44498252786, 44272808346, 44046575497, 43819549120, 43591723860, 43363094112,
  43133654006, 42903397382, 42672317778, 42440408403, 42207662199, 41974071610, 41739628661, 41504324924, 41268151472, 41031098823,
  40793156889, 40554314902, 40314561364, 40073883857, 39832268974, 39589702166, 39346167534, 39101647594, 38856122904, 38609571620,
  38361968831, 38113284841, 37864125202, 37614497837, 37364389367, 37113780807, 36862680100, 36611084364, 36359084295, 36106505592,
  35853428542, 35599850132, 35345767310, 35091176981, 34836076005, 34580461203, 34324329347, 34067671262, 33810489536, 33552780801,
  33294541639, 33035768583, 32776458114, 32516600468, 32256198220, 31995247688, 31733745146, 31471686786, 31209062285, 30945874204,
  30682118578, 30417791351, 30152888414, 29887405594, 29621338646, 29354683255, 29087428106, 28819575672, 28551121415, 28282060716,
  28012388876, 27742101111, 27471280330, 27199994910, 26928063513, 26655495751, 26382271345, 26108384795, 25833845888, 25558633536,
  25282741944, 25006260231, 24729087204, 24451216682, 24172642389, 23893357888, 23613356622, 23332631915, 23051194064, 22769018905,
  22486099319, 22202427989, 21918015470, 21632836082, 21346882034, 21060164035, 20772655147, 20484404563, 20195365423, 19905509473,
  19614827707, 19323310847, 19030949397, 18737754467, 18443695146, 18148761153, 17852941946, 17556226645, 17258626562, 16960107683,
  16660658152, 16360265780, 16058952308, 15756688587, 15453409234, 15149154798, 14843898804, 14537604140, 14230296664, 13921916216,
  13612498220, 13301968281, 12990347600, 12677607385, 12363726813, 12048689974, 11732472596, 11415049200, 11096400890, 10776504031,
  10455334123, 10132867442, 9809071677, 9483942792, 9157425455, 8829487839, 8500096385, 8169215359, 7836806566, 7502830226,
  7167242785, 6829998816, 6491048982, 6150351834, 5807835512, 5463438215, 5117092915, 4768726091, 4418257053, 4065597375,
  3710648496, 3353304856, 2993435359, 2630899043, 2265533803, 1897150054, 1525525276, 1150387807, 771405870, 388158998,
  0]

private def c169_out : List Nat :=
[0, 316865399, 633094862, 948688108, 1263644854, 1577964820, 1891647726, 2204693292, 2517101240, 2828871292,
  3140003170, 3450496598, 3760351300, 4069567001, 4378143426, 4686080301, 4993377353, 5300034310, 5606050900, 5911426852,
  6216161896, 6520255762, 6823708181, 7126518885, 7428687606, 7730214077, 8031098033, 8331339207, 8630937335, 8929892153,
  9228203398, 9525870806, 9822894116, 10119273067, 10415007397, 10710096847, 11004541158, 11298340071, 11591493329, 11884000674,
  12175861849, 12467076599, 12757644669, 13047565805, 13336839753, 13625466259, 13913445072, 14200775940, 14487458611, 14773492836,
  15058878365, 15343614949, 15627702340, 15911140290, 16193928553, 16476066882, 16757555032, 17038392758, 17318579816, 17598115962,
  17877000954, 18155234549, 18432816506, 18709746584, 18986024543, 19261650144, 19536623147, 19810943315, 20084610410, 20357624195,
  20629984435, 20901690893, 21172743335, 21443141527, 21712885235, 21981974226, 22250408268, 22518187130, 22785310580, 23051778389,
  23317590327, 23582746164, 23847245673, 24111088626, 24374274795, 24636803955, 24898675879, 25159890343, 25420447122, 25680345992,
  25939586731, 26198169115, 26456092923, 26713357933, 26969963925, 27225910679, 27481197976, 27735825597, 27989793323, 28243100938,
  28495748224, 28747734966, 28999060948, 29249725955, 29499729773, 29749072188, 29997752987, 30245771958, 30493128889, 30739823569,
  30985855788, 31231225336, 31475932003, 31719975582, 31963355864, 32206072642, 32448125709, 32689514859, 32930239887, 33170300588,
  33409696758, 33648428194, 33886494692, 34123896051, 34360632069, 34596702544, 34832107277, 35066846068, 35300918718, 35534325028,
  35767064801, 35999137839, 36230543946, 36461282926, 36691354583, 36920758723, 37149495152, 37377563677, 37604964105, 37831696243,
  38057759901, 38283154887, 38507881011, 38731938083, 38955325915, 39178044318, 39400093104, 39621472086, 39842181078, 40062219893,
  40281588346, 40500286253, 40718313430, 40935669693, 41152354859, 41368368746, 41583711173, 41798381958, 42012380921, 42225707882,
  42438362662, 42650345083, 42861654966, 43072292134, 43282256410, 43491547617, 43700165580, 43908110124, 44115381075, 44321978258,
  44527901500, 44733150628, 44937725469, 45141625852, 45344851606, 45547402560, 45749278543, 45950479386, 46151004920, 46350854976,
  46550029387, 46748527984, 46946350600, 47143497069, 47339967224, 47535760900, 47730877931, 47925318153, 48119081401, 48312167512,
  48504576322, 48696307668, 48887361388, 49077737319, 49267435300, 49456455170, 49644796769, 49832459936, 50019444512, 50205750337,
  50391377253, 50576325101, 50760593723, 50944182962, 51127092661, 51309322664, 51490872815, 51671742958, 51851932939, 52031442602,
  52210271794, 52388420361, 52565888151, 52742675010, 52918780787, 53094205330, 53268948488, 53443010111, 53616390048, 53789088150,
  53961104268, 54132438254, 54303089960, 54473059238, 54642345942, 54810949925, 54978871041, 55146109146, 55312664094, 55478535742,
  55643723946, 55808228563, 55972049451, 56135186468, 56297639472, 56459408323, 56620492881, 56780893007, 56940608561, 57099639406,
  57257985403, 57415646415, 57572622306, 57728912940, 57884518181, 58039437895, 58193671948, 58347220206, 58500082536, 58652258806,
  58803748884, 58954552638, 59104669939, 59254100656, 59402844660, 59550901822, 59698272014, 59844955109, 59990950980, 60136259500,
  60280880543, 60424813984, 60568059699, 60710617563, 60852487453, 60993669246, 61134162820, 61273968052, 61413084822, 61551513008,
  61689252491, 61826303150, 61962664867, 62098337523, 62233320999, 62367615178, 62501219942, 62634135175, 62766360760, 62897896582,
  63028742524, 63158898472, 63288364311, 63417139927, 63545225205, 63672620032, 63799324294, 63925337879, 64050660674, 64175292566,
  64299233442, 64422483191, 64545041701, 64666908860, 64788084556, 64908568678, 65028361114, 65147461753, 65265870483, 65383587193,
  65500611771, 65616944106, 65732584086, 65847531599, 65961786532, 66075348773, 66188218209, 66300394726, 66411878211, 66522668550,
  66632765628, 66742169331, 66850879544, 66958896153, 67066219043, 67172848099, 67278783207, 67384024253, 67488571122, 67592423700,
  67695581874, 67798045530, 67899814555, 68000888837, 68101268263, 68200952722, 68299942103, 68398236295, 68495835188, 68592738673,
  68688946642, 68784458986, 68879275598, 68973396372, 69066821202, 69159549983, 69251582611, 69342918982, 69433558995, 69523502547,
  69612749538, 69701299869, 69789153440, 69876310154, 69962769914, 70048532624, 70133598189, 70217966515, 70301637509, 70384611080,
  70466887137, 70548465590, 70629346350, 70709529330, 70789014443, 70867801603, 70945890727, 71023281731, 71099974532, 71175969050,
  71251265204, 71325862915, 71399762104, 71472962695, 71545464611, 71617267777, 71688372118, 71758777562, 71828484035, 71897491467,
  71965799786, 72033408922, 72100318807, 72166529372, 72232040549, 72296852272, 72360964475, 72424377092, 72487090059, 72549103311,
  72610416785, 72671030418, 72730944147, 72790157910, 72848671645, 72906485291, 72963598787, 73020012072, 73075725086, 73130737768,
  73185050058, 73238661895, 73291573220, 73343783972, 73395294090, 73446103515, 73496212185, 73545620039, 73594327015, 73642333052,
  73689638086, 73736242055, 73782144895, 73827346541, 73871846927, 73915645987, 73958743653, 74001139856, 74042834527, 74083827594,
  74124118984, 74163708622, 74202596433, 74240782338, 74278266257, 74315048109, 74351127809, 74386505270, 74421180403, 74455153116,
  74488423314, 74520990899, 74552855770, 74584017823, 74614476948, 74644233034, 74673285964, 74701635618, 74729281870, 74756224589,
  74782463639, 74807998878, 74832830159, 74856957327, 74880380220, 74903098670, 74925112498, 74946421540, 74967025646, 74986924683,
  75006118529, 75024607076, 75042390225, 75059467892, 75075840002, 75091506492, 75106467311, 75120722419, 75134271785, 75147115390,
  75159253226, 75170685293, 75181411602, 75191432174, 75200747039, 75209356237, 75217259817, 75224457837, 75230950363, 75236737470,
  75241819242, 75246195772, 75249867161, 75252833518, 75255094960, 75256651610, 75257503600, 75257651069, 75257094162, 75255833032,
  75253867837, 75251198742, 75247825919, 75243749546, 75238969807, 75233486891, 75227300993, 75220412315, 75212821063, 75204527448,
  75195531686, 75185833998, 75175434613, 75164333761, 75152531676, 75140028597, 75126824766, 75112920431, 75098315842, 75083011253,
  75067006921, 75050303106, 75032900072, 75014798086, 74995997416, 74976498334, 74956301114, 74935406033, 74913813368, 74891523400,
  74868536411, 74844852684, 74820472504, 74795396157, 74769623930, 74743156112, 74715992991, 74688134856, 74659581998, 74630334707,
  74600393273, 74569757986, 74538429135, 74506407011, 74473691902, 74440284096, 74406183884, 74371391560, 74335907418, 74299731749,
  74262864842, 74225306984, 74187058459, 74148119550, 74108490536, 74068171696, 74027163306, 73985465638, 73943078960, 73900003538,
  73856239631, 73811787496, 73766647386, 73720819548, 73674304224, 73627101652, 73579212065, 73530635689, 73481372747, 73431423454,
  73380788020, 73329466651, 73277459546, 73224766897, 73171388890, 73117325702, 73062577504, 73007144458, 72951026719, 72894224433,
  72836737737, 72778566759, 72719711619, 72660172427, 72599949283, 72539042277, 72477451489, 72415176990, 72352218837, 72288577076,
  72224251743, 72159242859, 72093550435, 72027174468, 71960114941, 71892371824, 71823945072, 71754834625, 71685040409, 71614562333,
  71543400290, 71471554157, 71399023791, 71325809034, 71251909707, 71177325612, 71102056531, 71026102226, 70949462437, 70872136881,
  70794125252, 70715427218, 70636042423, 70555970484, 70475210990, 70393763500, 70311627544, 70228802618, 70145288187, 70061083679,
  69976188485, 69890601957, 69804323404, 69717352091, 69629687235, 69541328004, 69452273511, 69362522810, 69272074891, 69180928675,
  69089083005, 68996536641, 68903288246, 68809336373, 68714679441, 68619319318, 68523258214, 68426498487, 68329041922, 68230890284,
  68132045290, 68032508662, 67932282101, 67831367287, 67729765878, 67627479486, 67524509726, 67420858194, 67316526463, 67211516087,
  67105828570, 66999465369, 66892427973, 66784717906, 66676336560, 66567285278, 66457565493, 66347178590, 66236125959, 66124409111,
  66012029337, 65898987877, 65785285979, 65670924927, 65555905926, 65440230158, 65323898786, 65206912949, 65089273765, 64970982362,
  64852039844, 64732447264, 64612205652, 64491316049, 64369779472, 64247596980, 64124769546, 64001298025, 63877183314, 63752426288,
  63627028353, 63500989876, 63374311695, 63246994627, 63119039466, 62990446982, 62861217923, 62731353013, 62600852952, 62469718383,
  62337949959, 62205548311, 62072514044, 61938847741, 61804549959, 61669621194, 61534061955, 61397872726, 61261053966, 61123606109,
  60985529525, 60846824597, 60707491682, 60567531111, 60426943189, 60285728194, 60143886378, 60001417965, 59858323111, 59714601986,
  59570254733, 59425281464, 59279682265, 59133457193, 58986606794, 58839132016, 58691032728, 58542308857, 58392960210, 58242986563,
  58092387752, 57941163487, 57789313447, 57636837840, 57483736274, 57330008322, 57175653523, 57020671380, 56865061361, 56708822897,
  56551955483, 56394458475, 56236331189, 56077572903, 55918182961, 55758160560, 55597504854, 55436215067, 55274290266, 55111729817,
  54948532810, 54784698175, 54620224795, 54455111503, 54289357084, 54122960395, 53955920117, 53788234879, 53619903254, 53450923760,
  53281294990, 53111015345, 52940083164, 52768496724, 52596254441, 52423354568, 52249794981, 52075573808, 51900689032, 51725138428,
  51548919937, 51372031155, 51194469904, 51016233576, 50837319706, 50657725671, 50477448742, 50296486110, 50114834841, 49932491865,
  49749454019, 49565718020, 49381280457, 49196137800, 49010286348, 48823722398, 48636441940, 48448440801, 48259714632, 48070258898,
  47880068866, 47689139593, 47497465908, 47305042402, 47111863404, 46917923031, 46723215009, 46527732734, 46331469244, 46134417182,
  45936568756, 45737915694, 45538449188, 45338159856, 45137037593, 44935071515, 44732249840, 44528559728, 44323987088, 44118516294,
  43912129827, 43704807742, 43496526001, 43287854719, 43078853735, 42869550294, 42659849976, 42449750978, 42239247211, 42028341101,
  41817030788, 41605314391, 41393190011, 41180651339, 40967700827, 40754336515, 40540556420, 40326358541, 40111736333, 39896683165,
  39681206081, 39465312207, 39248980931, 39032205395, 38815002147, 38597364294, 38379294376, 38160814083, 37941887639, 37722507900,
  37502677357, 37282403439, 37061673940, 36840486430, 36618838440, 36396727493, 36174151070, 35951111724, 35727606907, 35503628865,
  35279174942, 35054247726, 34828844528, 34602973269, 34376620566, 34149767433, 33922421808, 33694580808, 33466335125, 33237510456,
  33008187084, 32778361995, 32548032132, 32317194398, 32085845651, 31853982706, 31621602334, 31388695356, 31155264356, 30921305963,
  30686816757, 30451793266, 30216231967, 29980123095, 29743469218, 29506266651, 29268511665, 29030200448, 28791322673, 28551880896,
  28311871148, 28071289370, 27830131449, 27588393205, 27346070391, 27103158686, 26859646770, 26615537112, 26370825169, 26125506317,
  25879575851, 25633028985, 25385948619, 25138403126, 24890211161, 24641382331, 24391896352, 24141747717, 23890946207, 23639470728,
  23387315480, 23134569573, 22881131808, 22626995997, 22372155857, 22116604943, 21860336692, 21603344418, 21345638412, 21087194502,
  20828005559, 20568064258, 20307381145, 20045930530, 19783704615, 19520714097, 19256932029, 18992407594, 18727093921, 18460962745,
  18194005048, 17926211541, 17657572716, 17388099670, 17117761478, 16846547846, 16574448220, 16301451704, 16027569595, 15752767863,
  15477034636, 15200357709, 14922758806, 14644208758, 14364642164, 14084099552, 13802554428, 13519969657, 13236371074, 12951698496,
  12665987322, 12379163130, 12091247094, 11802210393, 11512032174, 11220696495, 10928179048, 10634454320, 10339503375, 10043302538,
  9745827266, 9447053789, 9146949746, 8845511048, 8542682307, 8238431633, 7932725402, 7625527808, 7316800579, 7006503850,
  6694593973, 6381025420, 6065748739, 5748722358, 5429874274, 5109142529, 4786459917, 4461752710, 4134939984, 3805933036,
  3474632981, 3140933867, 2804704123, 2465802186, 2124065186, 1779302515, 1431290219, 1079754490, 724359967, 364679022,
  0]

private def c170_out : List Nat :=
[0, 285173405, 569744794, 853714127, 1137081362, 1419846458, 1702009375, 1983570071, 2264528506, 2544884639,
  2824638431, 3103789840, 3382338827, 3660285351, 3937629373, 4214370853, 4490509751, 4766046028, 5040979644, 5315310560,
  5589038737, 5862164136, 6134686718, 6406606445, 6677923277, 6948637177, 7218748106, 7488256025, 7757160897, 8025462684,
  8293161348, 8560256852, 8826749158, 9092638228, 9357924026, 9622606514, 9886685656, 10150161415, 10413033754, 10675302637,
  10936968027, 11198029888, 11458488185, 11718342881, 11977593941, 12236241329, 12494285010, 12751724949, 13008561110, 13264793459,
  13520421961, 13775446581, 14029867285, 14283684039, 14536896808, 14789505559, 15041510258, 15292910871, 15543707364, 15793899704,
  16043487858, 16292471793, 16540851477, 16788626876, 17035797958, 17282364690, 17528327040, 17773684976, 18018438467, 18262587480,
  18506131984, 18749071947, 18991407338, 19233138126, 19474264279, 19714785767, 19954702559, 20194014624, 20432721932, 20670824453,
  20908322156, 21145215012, 21381502990, 21617186061, 21852264195, 22086737362, 22320605533, 22553868679, 22786526771, 23018579779,
  23250027675, 23480870429, 23711108013, 23940740398, 24169767556, 24398189458, 24626006076, 24853217381, 25079823345, 25305823940,
  25531219138, 25756008911, 25980193231, 26203772070, 26426745400, 26649113193, 26870875422, 27092032058, 27312583074, 27532528443,
  27751868137, 27970602129, 28188730391, 28406252896, 28623169616, 28839480525, 29055185595, 29270284799, 29484778109, 29698665499,
  29911946942, 30124622412, 30336691881, 30548155323, 30759012711, 30969264018, 31178909218, 31387948284, 31596381191, 31804207912,
  32011428421, 32218042691, 32424050697, 32629452413, 32834247814, 33038436874, 33242019567, 33444995868, 33647365752, 33849129193,
  34050286167, 34250836648, 34450780612, 34650118035, 34848848892, 35046973158, 35244490810, 35441401824, 35637706175, 35833403841,
  36028494797, 36222979021, 36416856489, 36610127178, 36802791066, 36994848130, 37186298348, 37377141697, 37567378156, 37757007703,
  37946030316, 38134445974, 38322254656, 38509456341, 38696051009, 38882038639, 39067419210, 39252192703, 39436359098, 39619918376,
  39802870518, 39985215504, 40166953316, 40348083935, 40528607343, 40708523522, 40887832454, 41066534122, 41244628509, 41422115598,
  41598995372, 41775267815, 41950932911, 42125990644, 42300440998, 42474283959, 42647519511, 42820147640, 42992168331, 43163581570,
  43334387343, 43504585637, 43674176438, 43843159734, 44011535512, 44179303759, 44346464463, 44513017613, 44678963197, 44844301203,
  45009031621, 45173154440, 45336669649, 45499577238, 45661877198, 45823569518, 45984654190, 46145131204, 46305000551, 46464262223,
  46622916211, 46780962507, 46938401104, 47095231994, 47251455169, 47407070622, 47562078346, 47716478335, 47870270582, 48023455080,
  48176031824, 48328000807, 48479362024, 48630115469, 48780261136, 48929799020, 49078729116, 49227051419, 49374765924, 49521872626,
  49668371521, 49814262604, 49959545870, 50104221315, 50248288934, 50391748723, 50534600677, 50676844792, 50818481064, 50959509488,
  51099930060, 51239742775, 51378947628, 51517544615, 51655533731, 51792914971, 51929688330, 52065853802, 52201411382, 52336361064,
  52470702842, 52604436710, 52737562661, 52870080689, 53001990786, 53133292944, 53263987155, 53394073411, 53523551702, 53652422020,
  53780684353, 53908338691, 54035385023, 54161823336, 54287653618, 54412875855, 54537490032, 54661496135, 54784894149, 54907684057,
  55029865844, 55151439493, 55272404987, 55392762309, 55512511442, 55631652368, 55750185070, 55868109531, 55985425732, 56102133656,
  56218233286, 56333724604, 56448607593, 56562882236, 56676548515, 56789606415, 56902055918, 57013897009, 57125129671, 57235753890,
  57345769650, 57455176937, 57563975737, 57672166036, 57779747821, 57886721079, 57993085798, 58098841967, 58203989575, 58308528612,
  58412459068, 58515780934, 58618494202, 58720598865, 58822094915, 58922982347, 59023261154, 59122931333, 59221992879, 59320445789,
  59418290061, 59515525693, 59612152685, 59708171036, 59803580748, 59898381822, 59992574261, 60086158068, 60179133247, 60271499804,
  60363257744, 60454407074, 60544947801, 60634879934, 60724203483, 60812918457, 60901024867, 60988522725, 61075412044, 61161692838,
  61247365120, 61332428906, 61416884211, 61500731053, 61583969448, 61666599415, 61748620974, 61830034144, 61910838945, 61991035399,
  62070623528, 62149603355, 62227974903, 62305738196, 62382893260, 62459440119, 62535378800, 62610709330, 62685431736, 62759546046,
  62833052289, 62905950494, 62978240691, 63049922910, 63120997182, 63191463538, 63261322010, 63330572631, 63399215432, 63467250447,
  63534677709, 63601497251, 63667709107, 63733313311, 63798309897, 63862698899, 63926480352, 63989654290, 64052220748, 64114179760,
  64175531361, 64236275585, 64296412466, 64355942038, 64414864336, 64473179392, 64530887240, 64587987913, 64644481444, 64700367864,
  64755647205, 64810319498, 64864384773, 64917843060, 64970694387, 65022938783, 65074576275, 65125606889, 65176030651, 65225847585,
  65275057714, 65323661059, 65371657642, 65419047481, 65465830595, 65512007000, 65557576711, 65602539741, 65646896101, 65690645801,
  65733788849, 65776325250, 65818255008, 65859578124, 65900294597, 65940404423, 65979907597, 66018804110, 66057093951, 66094777105,
  66131853556, 66168323283, 66204186262, 66239442466, 66274091865, 66308134424, 66341570105, 66374398865, 66406620658, 66438235433,
  66469243134, 66499643700, 66529437066, 66558623160, 66587201906, 66615173222, 66642537018, 66669293200, 66695441664, 66720982302,
  66745914996, 66770239620, 66793956040, 66817064112, 66839563701, 66861454682, 66882736939, 66903410371, 66923474883, 66942930390,
  66961776814, 66980014085, 66997642142, 67014660932, 67031070407, 67046870529, 67062061267, 67076642595, 67090614496, 67103976960,
  67116729982, 67128873564, 67140407715, 67151332450, 67161647790, 67171353760, 67180450393, 67188937727, 67196815806, 67204084679,
  67210744402, 67216795034, 67222236640, 67227069289, 67231293055, 67234908017, 67237914257, 67240311862, 67242100923, 67243281534,
  67243853793, 67243817803, 67243173668, 67241921498, 67240061404, 67237593502, 67234517910, 67230834750, 67226544145, 67221646221,
  67216141109, 67210028940, 67203309847, 67195983965, 67188051431, 67179512385, 67170366967, 67160615318, 67150257583, 67139293906,
  67127724433, 67115549310, 67102768685, 67089382707, 67075391524, 67060795286, 67045594142, 67029788242, 67013377735, 66996362771,
  66978743500, 66960520070, 66941692630, 66922261327, 66902226308, 66881587720, 66860345707, 66838500413, 66816051981, 66793000551,
  66769346262, 66745089252, 66720229656, 66694767607, 66668703240, 66642036692, 66614768097, 66586897587, 66558425289, 66529351328,
  66499675825, 66469398897, 66438520658, 66407041219, 66374960688, 66342279169, 66308996759, 66275113552, 66240629637, 66205545096,
  66169860007, 66133574442, 66096688468, 66059202146, 66021115530, 65982428669, 65943141605, 65903254373, 65862767002, 65821679515,
  65779991929, 65737704253, 65694816487, 65651328625, 65607240650, 65562552539, 65517264259, 65471375769, 65424887018, 65377797945,
  65330108480, 65281818543, 65232928043, 65183436879, 65133344940, 65082652103, 65031358233, 64979463184, 64926966797, 64873868900,
  64820169309, 64765867826, 64710964239, 64655458322, 64599349834, 64542638520, 64485324108, 64427406310, 64368884823, 64309759325,
  64250029477, 64189694922, 64128755283, 64067210164, 64005059148, 63942301799, 63878937658, 63814966243, 63750387049, 63685199546,
  63619403178, 63552997363, 63485981490, 63418354920, 63350116984, 63281266980, 63211804172, 63141727791, 63071037029, 62999731039,
  62927808932, 62855269776, 62782112590, 62708336345, 62633939957, 62558922284, 62483282120, 62407018190, 62330129144, 62252613547,
  62174469870, 62095696473, 62016291587, 61936256645, 61855593061, 61774302594, 61692387153, 61609848079, 61526686695, 61442904281,
  61358502124, 61273481491, 61187843632, 61101589778, 61014721115, 60927238837, 60839144119, 60750438118, 60661121973, 60571196776,
  60480663575, 60389523453, 60297777528, 60205426791, 60112472187, 60018914751, 59924755473, 59829995352, 59734635509, 59638676846,
  59542120220, 59444966496, 59347216578, 59248871294, 59149931452, 59050397840, 58950271228, 58849552366, 58748242014, 58646340914,
  58543849758, 58440769217, 58337099973, 58232842690, 58127998074, 58022566747, 57916549217, 57809946036, 57702757734, 57594985373,
  57486628982, 57377689064, 57268166099, 57158060548, 57047372851, 56936103426, 56824252670, 56711820960, 56598808615, 56485215967,
  56371043329, 56256290989, 56140959215, 56025048251, 55908558284, 55791489513, 55673842115, 55555616245, 55436812034, 55317429551,
  55197468879, 55076930079, 54955813187, 54834118214, 54711845147, 54588993948, 54465564554, 54341556835, 54216970677, 54091805940,
  53966062457, 53839740035, 53712838453, 53585357980, 53457299285, 53328661967, 53199445683, 53069649973, 52939274347, 52808318377,
  52676781511, 52544663168, 52411963294, 52278681241, 52144816326, 52010367835, 51875335020, 51739717098, 51603513252, 51466722731,
  51329344644, 51191378066, 51052822032, 50913675647, 50773937868, 50633607614, 50492683872, 50351165476, 50209051558, 50066340979,
  49923032439, 49779124594, 49634616053, 49489505377, 49343791200, 49197471984, 49050546138, 48903012018, 48754867927, 48606112244,
  48456743156, 48306758793, 48156157223, 48004936652, 47853095127, 47700630321, 47547540159, 47393822423, 47239474689, 47084494698,
  46928879853, 46772627778, 46615735675, 46458200886, 46300020599, 46141191897, 45981711785, 45821577143, 45660784720, 45499331172,
  45337213036, 45174426724, 45010968531, 44846834582, 44682021001, 44516523609, 44350338064, 44183459852, 44015884275, 43847606437,
  43678621237, 43508923346, 43338507200, 43167366976, 42995496641, 42822889774, 42649539627, 42475439097, 42300580688, 42124956473,
  41948558050, 41771376484, 41593402269, 41414625182, 41235034227, 41054617515, 40873362105, 40691253815, 40508276936, 40324413879,
  40139644642, 39953945155, 39767857867, 39581381038, 39394574507, 39207465520, 39019959655, 38832055110, 38643745797, 38455034140,
  38265918280, 38076396336, 37886466409, 37696122190, 37505366131, 37314196272, 37122610630, 36930607204, 36738179449, 36545320734,
  36352038103, 36158338682, 35964201860, 35769620778, 35574611983, 35379168584, 35183293119, 34987007279, 34790275288, 34593090002,
  34395453913, 34197374448, 33998839402, 33799846345, 33600392809, 33400476316, 33200094346, 32999249453, 32797939089, 32596155500,
  32393896030, 32191163267, 31987954522, 31784277716, 31580119466, 31375460786, 31170309614, 30964663067, 30758611837, 30551981621,
  30344852703, 30137222067, 29929086658, 29720443377, 29511289083, 29301620591, 29091434672, 28880722147, 28669485601, 28457721661,
  28245426908, 28032597870, 27819231025, 27605316606, 27390857182, 27175849068, 26960288535, 26744171771, 26527488449, 26310241125,
  26092425831, 25874038506, 25655075038, 25435531248, 25215402887, 24994685635, 24773368172, 24551452968, 24328935479, 24105811081,
  23882075069, 23657722656, 23432836743, 23207485703, 22981488191, 22754853815, 22527562289, 22299608107, 22071001050, 21841720024,
  21611759229, 21381207775, 21149964463, 20918023105, 20685377418, 20452020957, 20217947159, 19983149338, 19747637785, 19511388328,
  19274393838, 19036646990, 18798158330, 18558902169, 18318870707, 18078074642, 17836487027, 17594157045, 17351037825, 17107101102,
  16862337858, 16616738804, 16370294432, 16123015839, 15874872100, 15625852922, 15375947749, 15125145686, 14873458030, 14620850751,
  14367311977, 14112829503, 13857425053, 13601069458, 13343697317, 13085349158, 12825998488, 12565608170, 12304204041, 12041725916,
  11778209195, 11513579457, 11247857874, 10981015627, 10713031861, 10443890635, 10173567641, 9902037366, 9629280874, 9355274490,
  9079993671, 8803414647, 8525505057, 8246260812, 7965626524, 7683570304, 7400058526, 7115055386, 6828522610, 6540420334,
  6250704910, 5959330810, 5666248582, 5371416655, 5074763024, 4776225732, 4475737573, 4173224820, 3868606547, 3561794053,
  3252688451, 2941183790, 2627148499, 2310441015, 1990898468, 1668330250, 1342512407, 1013171131, 679971061, 342484569,
  0]

private def c171_out : List Nat :=
[0, 281332736, 562069412, 842210014, 1121754527, 1400702937, 1679055229, 1956811388, 2233971401, 2510535253,
  2786502929, 3061874416, 3336649699, 3610828764, 3884411597, 4157398184, 4429788511, 4701582564, 4972780329, 5243381792,
  5513386940, 5782795759, 6051608235, 6319824354, 6587444103, 6854467469, 7120894438, 7386724997, 7651959133, 7916596832,
  8180638081, 8444082867, 8706931177, 8969182998, 9230838317, 9491897121, 9752359398, 10012225135, 10271494319, 10530166938,
  10788242979, 11045722429, 11302605277, 11558891510, 11814581116, 12069674082, 12324170397, 12578070049, 12831373025, 13084079314,
  13336188904, 13587701783, 13838617940, 14088937363, 14338660041, 14587785962, 14836315115, 15084247488, 15331583071, 15578321852,
  15824463820, 16070008964, 16314957273, 16559308736, 16803063343, 17046221082, 17288781943, 17530745915, 17772112988, 18012883151,
  18253056394, 18492632707, 18731612079, 18969994499, 19207779958, 19444968445, 19681559950, 19917554463, 20152951974, 20387752473,
  20621955950, 20855562395, 21088571798, 21320984150, 21552799440, 21784017658, 22014638795, 22244662841, 22474089786, 22702919620,
  22931152333, 23158787916, 23385826358, 23612267650, 23838111782, 24063358744, 24288008526, 24512061119, 24735516512, 24958374695,
  25180635658, 25402299391, 25623365884, 25843835127, 26063707110, 26282981823, 26501659255, 26719739396, 26937222236, 27154107764,
  27370395970, 27586086844, 27801180375, 28015676553, 28229575367, 28442876807, 28655580862, 28867687522, 29079196776, 29290108614,
  29500423025, 29710139998, 29919259523, 30127781589, 30335706186, 30543033303, 30749762929, 30955895054, 31161429667, 31366366757,
  31570706314, 31774448328, 31977592788, 32180139683, 32382089003, 32583440738, 32784194877, 32984351410, 33183910326, 33382871616,
  33581235269, 33779001275, 33976169624, 34172740306, 34368713311, 34564088629, 34758866250, 34953046165, 35146628364, 35339612838,
  35531999577, 35723788572, 35914979814, 36105573293, 36295569001, 36484966929, 36673767068, 36861969409, 37049573944, 37236580665,
  37422989563, 37608800630, 37794013858, 37978629239, 38162646766, 38346066431, 38528888227, 38711112146, 38892738182, 39073766327,
  39254196575, 39434028919, 39613263353, 39791899870, 39969938464, 40147379130, 40324221861, 40500466652, 40676113498, 40851162394,
  41025613334, 41199466314, 41372721329, 41545378374, 41717437445, 41888898539, 42059761651, 42230026777, 42399693914, 42568763059,
  42737234208, 42905107359, 43072382509, 43239059655, 43405138794, 43570619925, 43735503045, 43899788153, 44063475247, 44226564325,
  44389055386, 44550948429, 44712243453, 44872940457, 45033039440, 45192540402, 45351443342, 45509748260, 45667455157, 45824564032,
  45981074885, 46136987717, 46292302528, 46447019319, 46601138090, 46754658842, 46907581576, 47059906293, 47211632994, 47362761680,
  47513292353, 47663225013, 47812559662, 47961296301, 48109434932, 48256975556, 48403918174, 48550262787, 48696009397, 48841158005,
  48985708613, 49129661221, 49273015831, 49415772444, 49557931061, 49699491682, 49840454308, 49980818940, 50120585578, 50259754223,
  50398324874, 50536297531, 50673672193, 50810448860, 50946627531, 51082208204, 51217190878, 51351575550, 51485362218, 51618550880,
  51751141532, 51883134170, 52014528789, 52145325385, 52275523953, 52405124486, 52534126978, 52662531422, 52790337809, 52917546131,
  53044156377, 53170168538, 53295582602, 53420398557, 53544616391, 53668236090, 53791257642, 53913681032, 54035506246, 54156733269,
  54277362087, 54397392684, 54516825045, 54635659155, 54753894998, 54871532558, 54988571820, 55105012768, 55220855386, 55336099658,
  55450745569, 55564793104, 55678242248, 55791092986, 55903345302, 56014999183, 56126054614, 56236511582, 56346370073, 56455630074,
  56564291573, 56672354557, 56779819014, 56886684933, 56992952304, 57098621116, 57203691359, 57308163024, 57412036103, 57515310587,
  57617986469, 57720063742, 57821542400, 57922422438, 58022703851, 58122386634, 58221470784, 58319956298, 58417843174, 58515131411,
  58611821007, 58707911963, 58803404280, 58898297959, 58992593003, 59086289414, 59179387196, 59271886354, 59363786892, 59455088817,
  59545792135, 59635896854, 59725402982, 59814310528, 59902619502, 59990329914, 60077441776, 60163955099, 60249869895, 60335186178,
  60419903963, 60504023263, 60587544094, 60670466473, 60752790415, 60834515939, 60915643062, 60996171803, 61076102181, 61155434216,
  61234167929, 61312303340, 61389840471, 61466779344, 61543119982, 61618862409, 61694006648, 61768552723, 61842500659, 61915850481,
  61988602215, 62060755887, 62132311523, 62203269150, 62273628795, 62343390486, 62412554250, 62481120115, 62549088109, 62616458260,
  62683230596, 62749405146, 62814981939, 62879961003, 62944342366, 63008126057, 63071312104, 63133900536, 63195891380, 63257284665,
  63318080418, 63378278666, 63437879436, 63496882755, 63555288649, 63613097144, 63670308264, 63726922034, 63782938478, 63838357619,
  63893179480, 63947404082, 64001031446, 64054061591, 64106494537, 64158330301, 64209568899, 64260210347, 64310254660, 64359701850,
  64408551928, 64456804905, 64504460788, 64551519585, 64597981301, 64643845938, 64689113499, 64733783982, 64777857385, 64821333704,
  64864212931, 64906495057, 64948180070, 64989267955, 65029758696, 65069652272, 65108948661, 65147647837, 65185749771, 65223254430,
  65260161779, 65296471778, 65332184385, 65367299552, 65401817228, 65435737358, 65469059883, 65501784737, 65533911852, 65565441153,
  65596372560, 65626705987, 65656441344, 65685578533, 65714117450, 65742057985, 65769400019, 65796143427, 65822288074, 65847833818,
  65872780506, 65897127996, 65920876152, 65944024849, 65966573973, 65988523419, 66009873093, 66030622907, 66050772782, 66070322645,
  66089272433, 66107622088, 66125371560, 66142520807, 66159069793, 66175018488, 66190366871, 66205114925, 66219262640, 66232810013,
  66245757046, 66258103747, 66269850131, 66280996216, 66291542028, 66301487596, 66310832956, 66319578150, 66327723225, 66335268231,
  66342213224, 66348558263, 66354303414, 66359448744, 66363994327, 66367940238, 66371286558, 66374033370, 66376180761, 66377728823,
  66378677649, 66379027336, 66378777984, 66377929696, 66376482579, 66374436741, 66371792293, 66368549348, 66364708024, 66360268438,
  66355230710, 66349594962, 66343361317, 66336529900, 66329100837, 66321074256, 66312450286, 66303229057, 66293410700, 66282995347,
  66271983130, 66260374182, 66248168637, 66235366629, 66221968292, 66207973759, 66193383165, 66178196643, 66162414326, 66146036347,
  66129062838, 66111493931, 66093329756, 66074570442, 66055216118, 66035266911, 66014722946, 65993584347, 65971851236, 65949523733,
  65926601957, 65903086023, 65878976049, 65854272154, 65828974455, 65803083066, 65776598098, 65749519657, 65721847846, 65693582765,
  65664724510, 65635273174, 65605228848, 65574591616, 65543361560, 65511538754, 65479123269, 65446115170, 65412514517, 65378321364,
  65343535760, 65308157747, 65272187363, 65235624638, 65198469595, 65160722253, 65122382622, 65083450708, 65043926509, 65003810016,
  64963101212, 64921800072, 64879906563, 64837420644, 64794342264, 64750671364, 64706407875, 64661551719, 64616102809, 64570061048,
  64523426327, 64476198528, 64428377522, 64379963170, 64330955320, 64281353809, 64231158461, 64180369087, 64128985486, 64077007444,
  64024434733, 63971267110, 63917504319, 63863146087, 63808192128, 63752642138, 63696495797, 63639752769, 63582412699, 63524475215,
  63465939925, 63406806418, 63347074264, 63286743011, 63225812186, 63164281293, 63102149813, 63039417203, 62976082894, 62912146290,
  62847606769, 62782463678, 62716716336, 62650364029, 62583406011, 62515841500, 62447669678, 62378889688, 62309500631, 62239501565,
  62168891501, 62097669400, 62025834171, 61953384664, 61880319666, 61806637898, 61732338003, 61657418543, 61581877984, 61505714686,
  61428926878, 61351515954, 61273483291, 61194830246, 61115558519, 61035669959, 60955165853, 60874047469, 60792316032, 60709972774,
  60627018909, 60543455634, 60459284126, 60374505520, 60289120957, 60203131561, 60116538438, 60029342675, 59941545315, 59853147356,
  59764149831, 59674553808, 59584360230, 59493569994, 59402184087, 59310203451, 59217629038, 59124461920, 59030702954, 58936352950,
  58841412728, 58745883148, 58649764991, 58553059021, 58455765983, 58357886602, 58259421585, 58160371650, 58060737496, 57960519771,
  57859719105, 57758336140, 57656371497, 57553825840, 57450699752, 57346993701, 57242708198, 57137843735, 57032401331, 56926380980,
  56819783146, 56712608271, 56604856778, 56496529070, 56387625527, 56278146510, 56168092358, 56057463355, 55946259799, 55834481965,
  55722130107, 55609204458, 55495705228, 55381632569, 55266986648, 55151767608, 55035975570, 54919610633, 54802672833, 54685162222,
  54567078829, 54448422658, 54329193689, 54209391878, 54089017157, 53968069432, 53846548544, 53724454349, 53601786678, 53478545335,
  53354730099, 53230340721, 53105377438, 52979840887, 52853730640, 52727046327, 52599787462, 52471953530, 52343544076, 52214558525,
  52084996270, 51954857229, 51824140730, 51692846067, 51560972503, 51428519266, 51295485551, 51161870519, 51027673396, 50892893270,
  50757529194, 50621580183, 50485045319, 50347923540, 50210213745, 50071914901, 49933025824, 49793545624, 49653473142, 49512807061,
  49371546020, 49229688609, 49087233373, 48944178930, 48800523724, 48656266149, 48511404547, 48365937204, 48219862484, 48073178562,
  47925883552, 47777975509, 47629452627, 47480312939, 47330554107, 47180174045, 47029170522, 46877541105, 46725283525, 46572395175,
  46418873670, 46264716204, 46109920111, 45954482572, 45798400662, 45641671381, 45484291604, 45326258075, 45167567446, 45008216250,
  44848200898, 44687517682, 44526162726, 44364132153, 44201421786, 44038027285, 43873944138, 43709167651, 43543692934, 43377514891,
  43210628202, 43043027311, 42874706405, 42705659464, 42535880079, 42365361519, 42194096697, 42022078138, 41849297937, 41675747716,
  41501418568, 41326301018, 41150384878, 40973659192, 40796112114, 40617730754, 40438500987, 40258407169, 40077431788, 39895554932,
  39712752644, 39529564286, 39345988127, 39162022427, 38977727025, 38793129167, 38608134432, 38422741017, 38236942833, 38050742305,
  37864137574, 37677126760, 37489707962, 37301874873, 37113629944, 36924971214, 36735896702, 36546404406, 36356487780, 36166140195,
  35975368693, 35784180401, 35592554708, 35400484755, 35207987089, 35015054819, 34821690484, 34627915773, 34433694911, 34239020754,
  34043895794, 33848327458, 33652303541, 33455821613, 33258879206, 33061473842, 32863603001, 32665269238, 32466470003, 32267197543,
  32067449202, 31867227568, 31666529953, 31465364276, 31263717156, 31061569605, 30858929563, 30655794145, 30452254045, 30248134959,
  30043517170, 29838397663, 29632773383, 29426641231, 29219998066, 29012840703, 28805165913, 28596964518, 28388239101, 28178986291,
  27969202667, 27758884759, 27548029043, 27336625754, 27124677460, 26912180476, 26699131073, 26485525438, 26271353246, 26056617052,
  25841312887, 25625436692, 25408984354, 25191951693, 24974334461, 24756128338, 24537322005, 24317917930, 24097911570, 23877298301,
  23656073418, 23434232134, 23211857350, 22989017439, 22765531057, 22541407810, 22316627413, 22091184361, 21865088434, 21638318538,
  21410868872, 21182828548, 20954096365, 20724666136, 20494531578, 20263686246, 20032123577, 19799836886, 19566836462, 19333098135,
  19098614775, 18863379057, 18627401526, 18390656494, 18153136161, 17914851226, 17675774741, 17435955888, 17195347798, 16953922204,
  16711670090, 16468582166, 16224648923, 15979881459, 15734248850, 15487740801, 15240346757, 14992055824, 14742879298, 14492783149,
  14241755505, 13989784160, 13736890839, 13483046374, 13228185362, 12972348332, 12715508791, 12457629602, 12198736602, 11938769607,
  11677764016, 11415645407, 11152434954, 10888103836, 10622631200, 10356001104, 10088189240, 9819170094, 9548924732, 9277429478,
  9004659789, 8730591894, 8455193434, 8178460318, 7900337160, 7620792069, 7339791421, 7057299410, 6773277764, 6487686617,
  6200482323, 5911619352, 5621048254, 5328727456, 5034584954, 4738558792, 4440581762, 4140580138, 3838472994, 3534171629,
  3227577157, 2918583626, 2607059464, 2292863109, 1975831692, 1655774603, 1332467890, 1005637743, 674948802, 339973439,
  0]

private def c172_out : List Nat :=
[0, 280903217, 561211860, 840925910, 1120045347, 1398570152, 1676500306, 1953835790, 2230576584, 2506722670,
  2782274028, 3057230640, 3331592487, 3605359551, 3878531813, 4151109254, 4423091856, 4694479601, 4965272470, 5235470445,
  5505073508, 5774081642, 6042494828, 6310313049, 6577536287, 6844164524, 7110197743, 7375635926, 7640479056, 7904727116,
  8168380089, 8431437957, 8693900704, 8955768313, 9217040767, 9477718049, 9737800143, 9997287033, 10256178702, 10514475133,
  10772176311, 11029282219, 11285792842, 11541708163, 11797028167, 12051752838, 12305882160, 12559416118, 12812354697, 13064697881,
  13316445655, 13567598004, 13818154913, 14068116367, 14317482351, 14566252850, 14814427850, 15062007336, 15308991293, 15555379708,
  15801172566, 16046369852, 16290971553, 16534977655, 16778388144, 17021203005, 17263422226, 17505045792, 17746073690, 17986505906,
  18226342427, 18465583240, 18704228331, 18942277687, 19179731295, 19416589141, 19652851213, 19888517498, 20123587983, 20358062655,
  20591941501, 20825224508, 21057911664, 21290002956, 21521498372, 21752397899, 21982701524, 22212409235, 22441521019, 22670036864,
  22897956757, 23125280686, 23352008639, 23578140603, 23803676565, 24028616513, 24252960435, 24476708318, 24699860149, 24922415916,
  25144375606, 25365739207, 25586506707, 25806678092, 26026253351, 26245232470, 26463615437, 26681402239, 26898592864, 27115187298,
  27331185529, 27546587545, 27761393332, 27975602878, 28189216170, 28402233196, 28614653942, 28826478396, 29037706545, 29248338377,
  29458373878, 29667813036, 29876655838, 30084902271, 30292552322, 30499605979, 30706063229, 30911924060, 31117188458, 31321856412,
  31525927908, 31729402934, 31932281478, 32134563527, 32336249068, 32537338090, 32737830580, 32937726525, 33137025914, 33335728734,
  33533834974, 33731344621, 33928257664, 34124574090, 34320293888, 34515417047, 34709943555, 34903873400, 35097206571, 35289943057,
  35482082847, 35673625929, 35864572293, 36054921928, 36244674823, 36433830968, 36622390352, 36810352966, 36997718799, 37184487841,
  37370660082, 37556235512, 37741214122, 37925595903, 38109380845, 38292568939, 38475160177, 38657154549, 38838552047, 39019352663,
  39199556388, 39379163214, 39558173133, 39736586138, 39914402221, 40091621375, 40268243592, 40444268866, 40619697189, 40794528555,
  40968762958, 41142400392, 41315440850, 41487884326, 41659730815, 41830980312, 42001632811, 42171688307, 42341146795, 42510008271,
  42678272730, 42845940167, 43013010579, 43179483961, 43345360310, 43510639623, 43675321896, 43839407126, 44002895309, 44165786443,
  44328080526, 44489777555, 44650877527, 44811380440, 44971286293, 45130595084, 45289306810, 45447421471, 45604939065, 45761859591,
  45918183047, 46073909433, 46229038748, 46383570991, 46537506161, 46690844258, 46843585282, 46995729232, 47147276108, 47298225909,
  47448578636, 47598334288, 47747492865, 47896054368, 48044018796, 48191386149, 48338156427, 48484329630, 48629905758, 48774884811,
  48919266789, 49063051692, 49206239519, 49348830270, 49490823944, 49632220541, 49773020060, 49913222500, 50052827860, 50191836139,
  50330247335, 50468061446, 50605278470, 50741898405, 50877921248, 51013346996, 51148175646, 51282407194, 51416041636, 51549078967,
  51681519182, 51813362276, 51944608243, 52075257076, 52205308767, 52334763309, 52463620693, 52591880910, 52719543950, 52846609802,
  52973078454, 53098949894, 53224224109, 53348901085, 53472980808, 53596463263, 53719348435, 53841636309, 53963326869, 54084420099,
  54204915983, 54324814504, 54444115645, 54562819390, 54680925722, 54798434624, 54915346079, 55031660071, 55147376582, 55262495596,
  55377017097, 55490941068, 55604267493, 55716996357, 55829127643, 55940661337, 56051597423, 56161935887, 56271676715, 56380819892,
  56489365406, 56597313243, 56704663391, 56811415838, 56917570573, 57023127585, 57128086863, 57232448397, 57336212179, 57439378199,
  57541946450, 57643916924, 57745289615, 57846064516, 57946241622, 58045820928, 58144802430, 58243186125, 58340972011, 58438160085,
  58534750346, 58630742793, 58726137427, 58820934249, 58915133261, 59008734465, 59101737864, 59194143462, 59285951264, 59377161275,
  59467773501, 59557787949, 59647204627, 59736023544, 59824244708, 59911868129, 59998893818, 60085321786, 60171152045, 60256384608,
  60341019488, 60425056699, 60508496256, 60591338174, 60673582469, 60755229158, 60836278258, 60916729787, 60996583763, 61075840206,
  61154499135, 61232560571, 61310024534, 61386891045, 61463160127, 61538831801, 61613906091, 61688383020, 61762262612, 61835544890,
  61908229880, 61980317607, 62051808095, 62122701371, 62192997460, 62262696389, 62331798184, 62400302872, 62468210479, 62535521033,
  62602234560, 62668351088, 62733870644, 62798793254, 62863118946, 62926847746, 62989979682, 63052514780, 63114453066, 63175794567,
  63236539308, 63296687315, 63356238613, 63415193227, 63473551181, 63531312499, 63588477204, 63645045318, 63701016863, 63756391860,
  63811170329, 63865352289, 63918937759, 63971926756, 64024319297, 64076115397, 64127315070, 64177918328, 64227925183, 64277335645,
  64326149723, 64374367424, 64421988753, 64469013714, 64515442309, 64561274539, 64606510401, 64651149891, 64695193003, 64738639729,
  64781490059, 64823743979, 64865401473, 64906462524, 64946927110, 64986795207, 65026066788, 65064741823, 65102820279, 65140302119,
  65177187302, 65213475785, 65249167519, 65284262452, 65318760528, 65352661686, 65385965860, 65418672981, 65450782973, 65482295755,
  65513211241, 65543529339, 65573249951, 65602372973, 65630898292, 65658825790, 65686155341, 65712886810, 65739020053, 65764554918,
  65789491261, 65813828947, 65837567850, 65860707854, 65883248855, 65905190756, 65926533469, 65947276914, 65967421018, 65986965715,
  66005910947, 66024256663, 66042002819, 66059149378, 66075696309, 66091643589, 66106991200, 66121739131, 66135887376, 66149435937,
  66162384820, 66174734037, 66186483607, 66197633552, 66208183900, 66218134686, 66227485949, 66236237734, 66244390090, 66251943070,
  66258896733, 66265251141, 66271006361, 66276162463, 66280719522, 66284677615, 66288036824, 66290797235, 66292958936, 66294522018,
  66295486577, 66295852710, 66295620519, 66294790108, 66293361582, 66291335051, 66288710625, 66285488420, 66281668551, 66277251136,
  66272236294, 66266624146, 66260414814, 66253608423, 66246205098, 66238204966, 66229608154, 66220414791, 66210625007, 66200238932,
  66189256697, 66177678433, 66165504271, 66152734343, 66139368781, 66125407716, 66110851279, 66095699602, 66079952815, 66063611048,
  66046674429, 66029143087, 66011017150, 65992296743, 65972981991, 65953073017, 65932569943, 65911472889, 65889781973, 65867497311,
  65844619017, 65821147205, 65797081994, 65772423498, 65747171828, 65721327093, 65694889398, 65667858844, 65640235528, 65612019544,
  65583210984, 65553809936, 65523816483, 65493230704, 65462052672, 65430282456, 65397920119, 65364965719, 65331419309, 65297280936,
  65262550641, 65227228459, 65191314419, 65154808543, 65117710847, 65080021341, 65041740029, 65002866908, 64963401967, 64923345188,
  64882696545, 64841456003, 64799623520, 64757199044, 64714182516, 64670573865, 64626373012, 64581579869, 64536194338, 64490216310,
  64443645666, 64396482276, 64348726001, 64300376688, 64251434173, 64201898280, 64151768820, 64101045592, 64049728380, 63997816957,
  63945311081, 63892210494, 63838514925, 63784224086, 63729337675, 63673855372, 63617776841, 63561101728, 63503829661, 63445960250,
  63387493084, 63328427733, 63268763747, 63208500654, 63147637960, 63086175147, 63024111673, 62961446971, 62898180447, 62834311480,
  62769839421, 62704763589, 62639083274, 62572797732, 62505906184, 62438407815, 62370301770, 62301587155, 62232263030, 62162328411,
  62091782263, 62020623499, 61948850974, 61876463481, 61803459744, 61729838414, 61655598058, 61580737149, 61505254055, 61429147012,
  61352417403, 61275066593, 61197095929, 61118507098, 61039301936, 60959481718, 60879047702, 60798001104, 60716343146, 60634075032,
  60551197949, 60467713065, 60383621506, 60298924404, 60213622874, 60127718013, 60041210899, 59954102567, 59866394007, 59778086244,
  59689180338, 59599677224, 59509577791, 59418883019, 59327593843, 59235711207, 59143236175, 59050169598, 58956512279, 58862265032,
  58767428709, 58672004086, 58575991920, 58479392951, 58382207898, 58284437463, 58186082357, 58087143274, 57987620857, 57887515731,
  57786828532, 57685559877, 57583710426, 57481280756, 57378271331, 57274682658, 57170515225, 57065770044, 56960447107, 56854546875,
  56748069787, 56641016261, 56533386697, 56425181472, 56316400944, 56207045450, 56097115270, 55986610699, 55875532011, 55763879457,
  55651653267, 55538853649, 55425480754, 55311534746, 55197015768, 55081923938, 54966259354, 54850022051, 54733212080, 54615829468,
  54497874219, 54379346313, 54260245705, 54140572326, 54020326082, 53899506814, 53778114379, 53656148607, 53533609303, 53410496246,
  53286809187, 53162548362, 53037714403, 52912306884, 52786325436, 52659769575, 52532638789, 52404932624, 52276650507, 52147791835,
  52018356525, 51888343908, 51757753281, 51626583911, 51494835029, 51362505834, 51229595491, 51096103229, 50962028141, 50827369284,
  50692125678, 50556296410, 50419880422, 50282876618, 50145283970, 50007101300, 49868327722, 49728962083, 49589003072, 49448449334,
  49307299467, 49165552022, 49023205623, 48880258723, 48736709723, 48592556973, 48447798769, 48302433481, 48156459293, 48009874329,
  47862676654, 47714864469, 47566435817, 47417388372, 47267720058, 47117428655, 46966511742, 46814967061, 46662792018, 46509984239,
  46356540932, 46202459444, 46047736970, 45892370599, 45736357346, 45579694101, 45422377624, 45264404584, 45105771531, 44946474893,
  44786510980, 44625875936, 44464565903, 44302576724, 44139904081, 43976543484, 43812490263, 43647739551, 43482286278, 43316125150,
  43149250640, 42981656963, 42813338129, 42644287762, 42474499163, 42303965283, 42132678683, 41960631499, 41787815395, 41614221510,
  41439840418, 41264661982, 41088675302, 40911868595, 40734229037, 40555742577, 40376393654, 40196164847, 40015036350, 39832984336,
  39650547958, 39467725510, 39284515261, 39100915471, 38916985979, 38732754031, 38548125206, 38363097701, 38177665427, 37991830809,
  37805591988, 37618947084, 37431894196, 37244427017, 37056547998, 36868255178, 36679546576, 36490420190, 36300869474, 36110887799,
  35920482207, 35729659825, 35538400042, 35346695999, 35154564243, 34961997883, 34768999458, 34575590657, 34381735705, 34187427458,
  33992668408, 33797465982, 33601807975, 33405691957, 33209115460, 33012076006, 32814571075, 32616603222, 32418169897, 32219263347,
  32019880916, 31820025192, 31619693487, 31418893720, 31217612510, 31015830869, 30813556737, 30610787229, 30407613039, 30203859863,
  29999607984, 29794854387, 29589596017, 29383829775, 29177552520, 28970761067, 28763452187, 28555616701, 28347257194, 28138370294,
  27928952580, 27719000582, 27508510776, 27297473396, 27085891012, 26873759938, 26661076445, 26447836720, 26234030438, 26019660154,
  25804721899, 25589211614, 25373125186, 25156458435, 24939207113, 24721366900, 24502926477, 24283888312, 24064247862, 23844000503,
  23623141530, 23401666156, 23179657282, 22957183281, 22734062809, 22510305472, 22285890985, 22060813842, 21835083825, 21608679838,
  21381596082, 21153921667, 20925555394, 20696491075, 20466722427, 20236243005, 20005046246, 19773125465, 19540490951, 19307118534,
  19073001084, 18838131275, 18602519654, 18366140532, 18128986109, 17891067084, 17652356509, 17412903566, 17172661386, 16931601702,
  16689715497, 16446993483, 16203426150, 15959024596, 15713757897, 15467615758, 15220587624, 14972662601, 14723851985, 14474121746,
  14223460012, 13971854577, 13719327166, 13465848611, 13211353509, 12955882389, 12699408758, 12441895479, 12183368389, 11923767304,
  11663127623, 11401374924, 11138530381, 10874565173, 10609458447, 10343194260, 10075748305, 9807095069, 9537215616, 9266086271,
  8993682492, 8719980507, 8444947956, 8168580750, 7890823502, 7611644321, 7331009583, 7048883482, 6765227746, 6480002509,
  6193164124, 5904667063, 5614461875, 5322506987, 5028730395, 4733070143, 4435459023, 4135823309, 3834082075, 3530146620,
  3223918057, 2915290436, 2604132184, 2290301739, 1973636232, 1653945053, 1331004250, 1004540013, 674216982, 339607529,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 940 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 810 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117370779 118280630 1000000 tailC_130_1024 810 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 727641820747 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    727641820747 * 909851 ^ 250 ≤ 41 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 41 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 940, (runPrimalTours 940 130 1024 250 (gsInitList180 940)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 940) (b := 130) (epsP := 1024) (s_sub_b := 810) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117370779) (bp := 118280630) (p := 909851) (q := 1000000)
    (D := 1000000000) (A := 727641820747) (B := 41) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 940 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 771) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 940 170 44000 14 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 770) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 940 171 44000 8 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 769) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 940 172 44000 1 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 768) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 940 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 940 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 279734164 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 940 W14_D_FIN W14_EPS_172 (runCone 940 w14OuterCone c172_out) = 279734164 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 279734164 D24 (41744197 * 41744197) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 940 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 940 940 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 940 940 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 940, (gsSchedUQ24_180 940 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 940 w14OuterStages = (runPrimalTours 940 172 W14_EPS_172 1 (runPrimalTours 940 171 W14_EPS_172 8 (runPrimalTours 940 170 W14_EPS_172 14 (runPrimalTours 940 169 W14_EPS_172 3 (runPrimalTours 940 130 W14_EPS_PRE 250 (gsInitList180 940)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 940 w14OuterStages = (runPrimalTours 940 172 44000 1 (runPrimalTours 940 171 44000 8 (runPrimalTours 940 170 44000 14 (runPrimalTours 940 169 44000 3 (runPrimalTours 940 130 1024 250 (gsInitList180 940)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 940, (runPrimalTours 940 169 44000 3 (runPrimalTours 940 130 1024 250 (gsInitList180 940))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 940, (runPrimalTours 940 170 44000 14 (runPrimalTours 940 169 44000 3 (runPrimalTours 940 130 1024 250 (gsInitList180 940)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 14 h1 r hr
  have h3 : ∀ r ≤ 940, (runPrimalTours 940 171 44000 8 (runPrimalTours 940 170 44000 14 (runPrimalTours 940 169 44000 3 (runPrimalTours 940 130 1024 250 (gsInitList180 940))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 940 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 940) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 940) (le_refl 940)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 940) (le_refl 940)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 279734164 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 940 W14_D_FIN W14_EPS_172
            (runCone 940 w14OuterCone (gsSchedUQ24_180 940 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 940 W14_D_FIN W14_EPS_172 (runCone 940 w14OuterCone c172_out) := hmono_n
      _ = 279734164 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((279734164 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((41744197 * 41744197 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
