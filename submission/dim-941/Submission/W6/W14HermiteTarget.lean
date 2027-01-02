import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 941` Hermite Multiplier (`gamma = 42121157 / 10000 = 4212.115700`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 169x3 -> 170x14 -> 171x8 -> 172x1` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `280035791` (`gamma_exact = 4212.101301 <= 4212.115700`).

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
def W14_GAMMA_NUM : Nat := 42121157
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
[0, 2374334720, 4743617664, 7107848832, 9467028224, 11821155840, 14170231680, 16514255744, 18853228032, 21187148544,
  23516017280, 25839834240, 28158599424, 30472312832, 32780974464, 35084584320, 37383142400, 39676648704, 41965103232, 44248505984,
  46526856960, 48800156160, 51068403584, 53331599232, 55589743104, 57842835200, 60090875520, 62333864064, 64571800832, 66804685824,
  69032519040, 71255300480, 73473030144, 75685708032, 77893334144, 80095908480, 82293431040, 84485901824, 86673320832, 88855688064,
  91033003520, 93205267200, 95372479104, 97534639232, 99691747584, 101843804160, 103990808960, 106132761984, 108269663232, 110401512704,
  112528310400, 114650056320, 116766750464, 118878392832, 120984983424, 123086522240, 125183009280, 127274444544, 129360828032, 131442159744,
  133518439680, 135589667840, 137655844224, 139716968832, 141773041664, 143824062720, 145870032000, 147910949504, 149946815232, 151977629184,
  154003391360, 156024101760, 158039760384, 160050367232, 162055922304, 164056425600, 166051877120, 168042276864, 170027624832, 172007921024,
  173983165440, 175953358080, 177918498944, 179878588032, 181833625344, 183783610880, 185728544640, 187668426624, 189603256832, 191533035264,
  193457761920, 195377436800, 197292059904, 199201631232, 201106150784, 203005618560, 204900034560, 206789398784, 208673711232, 210552971904,
  212427180800, 214296337920, 216160443264, 218019496832, 219873498624, 221722448640, 223566346880, 225405193344, 227238988032, 229067730944,
  230891422080, 232710061440, 234523649024, 236332184832, 238135668864, 239934101120, 241727481600, 243515810304, 245299087232, 247077312384,
  248850485760, 250618607360, 252381677184, 254139695232, 255892661504, 257640576000, 259383438720, 261121249664, 262854008832, 264581716224,
  266304371840, 268021975680, 269734527744, 271442028032, 273144476544, 274841873280, 276534218240, 278221511424, 279903752832, 281580942464,
  283253080320, 284920166400, 286582200704, 288239183232, 289891113984, 291537992960, 293179820160, 294816595584, 296448319232, 298074991104,
  299696611200, 301313179520, 302924696064, 304531160832, 306132573824, 307728935040, 309320244480, 310906502144, 312487708032, 314063862144,
  315634964480, 317201015040, 318762013824, 320317960832, 321868856064, 323414699520, 324955491200, 326491231104, 328021919232, 329547555584,
  331068140160, 332583672960, 334094153984, 335599583232, 337099960704, 338595286400, 340085560320, 341570782464, 343050952832, 344526071424,
  345996138240, 347461153280, 348921116544, 350376028032, 351825887744, 353270695680, 354710451840, 356145156224, 357574808832, 358999409664,
  360418958720, 361833456000, 363242901504, 364647295232, 366046637184, 367440927360, 368830165760, 370214352384, 371593487232, 372967570304,
  374336601600, 375700581120, 377059508864, 378413384832, 379762209024, 381105981440, 382444702080, 383778370944, 385106988032, 386430553344,
  387749066880, 389062528640, 390370938624, 391674296832, 392972603264, 394265857920, 395554060800, 396837211904, 398115311232, 399388358784,
  400656354560, 401919298560, 403177190784, 404430031232, 405677819904, 406920556800, 408158241920, 409390875264, 410618456832, 411840986624,
  413058464640, 414270890880, 415478265344, 416680588032, 417877858944, 419070078080, 420257245440, 421439361024, 422616424832, 423788436864,
  424955397120, 426117305600, 427274162304, 428425967232, 429572720384, 430714421760, 431851071360, 432982669184, 434109215232, 435230709504,
  436347152000, 437458542720, 438564881664, 439666168832, 440762404224, 441853587840, 442939719680, 444020799744, 445096828032, 446167804544,
  447233729280, 448294602240, 449350423424, 450401192832, 451446910464, 452487576320, 453523190400, 454553752704, 455579263232, 456599721984,
  457615128960, 458625484160, 459630787584, 460631039232, 461626239104, 462616387200, 463601483520, 464581528064, 465556520832, 466526461824,
  467491351040, 468451188480, 469405974144, 470355708032, 471300390144, 472240020480, 473174599040, 474104125824, 475028600832, 475948024064,
  476862395520, 477771715200, 478675983104, 479575199232, 480469363584, 481358476160, 482242536960, 483121545984, 483995503232, 484864408704,
  485728262400, 486587064320, 487440814464, 488289512832, 489133159424, 489971754240, 490805297280, 491633788544, 492457228032, 493275615744,
  494088951680, 494897235840, 495700468224, 496498648832, 497291777664, 498079854720, 498862880000, 499640853504, 500413775232, 501181645184,
  501944463360, 502702229760, 503454944384, 504202607232, 504945218304, 505682777600, 506415285120, 507142740864, 507865144832, 508582497024,
  509294797440, 510002046080, 510704242944, 511401388032, 512093481344, 512780522880, 513462512640, 514139450624, 514811336832, 515478171264,
  516139953920, 516796684800, 517448363904, 518094991232, 518736566784, 519373090560, 520004562560, 520630982784, 521252351232, 521868667904,
  522479932800, 523086145920, 523687307264, 524283416832, 524874474624, 525460480640, 526041434880, 526617337344, 527188188032, 527753986944,
  528314734080, 528870429440, 529421073024, 529966664832, 530507204864, 531042693120, 531573129600, 532098514304, 532618847232, 533134128384,
  533644357760, 534149535360, 534649661184, 535144735232, 535634757504, 536119728000, 536599646720, 537074513664, 537544328832, 538009092224,
  538468803840, 538923463680, 539373071744, 539817628032, 540257132544, 540691585280, 541120986240, 541545335424, 541964632832, 542378878464,
  542788072320, 543192214400, 543591304704, 543985343232, 544374329984, 544758264960, 545137148160, 545510979584, 545879759232, 546243487104,
  546602163200, 546955787520, 547304360064, 547647880832, 547986349824, 548319767040, 548648132480, 548971446144, 549289708032, 549602918144,
  549911076480, 550214183040, 550512237824, 550805240832, 551093192064, 551376091520, 551653939200, 551926735104, 552194479232, 552457171584,
  552714812160, 552967400960, 553214937984, 553457423232, 553694856704, 553927238400, 554154568320, 554376846464, 554594072832, 554806247424,
  555013370240, 555215441280, 555412460544, 555604428032, 555791343744, 555973207680, 556150019840, 556321780224, 556488488832, 556650145664,
  556806750720, 556958304000, 557104805504, 557246255232, 557382653184, 557513999360, 557640293760, 557761536384, 557877727232, 557988866304,
  558094953600, 558195989120, 558291972864, 558382904832, 558468785024, 558549613440, 558625390080, 558696114944, 558761788032, 558822409344,
  558877978880, 558928496640, 558973962624, 559014376832, 559049739264, 559080049920, 559105308800, 559125515904, 559140671232, 559150774784,
  559155826560, 559155826560, 559150774784, 559140671232, 559125515904, 559105308800, 559080049920, 559049739264, 559014376832, 558973962624,
  558928496640, 558877978880, 558822409344, 558761788032, 558696114944, 558625390080, 558549613440, 558468785024, 558382904832, 558291972864,
  558195989120, 558094953600, 557988866304, 557877727232, 557761536384, 557640293760, 557513999360, 557382653184, 557246255232, 557104805504,
  556958304000, 556806750720, 556650145664, 556488488832, 556321780224, 556150019840, 555973207680, 555791343744, 555604428032, 555412460544,
  555215441280, 555013370240, 554806247424, 554594072832, 554376846464, 554154568320, 553927238400, 553694856704, 553457423232, 553214937984,
  552967400960, 552714812160, 552457171584, 552194479232, 551926735104, 551653939200, 551376091520, 551093192064, 550805240832, 550512237824,
  550214183040, 549911076480, 549602918144, 549289708032, 548971446144, 548648132480, 548319767040, 547986349824, 547647880832, 547304360064,
  546955787520, 546602163200, 546243487104, 545879759232, 545510979584, 545137148160, 544758264960, 544374329984, 543985343232, 543591304704,
  543192214400, 542788072320, 542378878464, 541964632832, 541545335424, 541120986240, 540691585280, 540257132544, 539817628032, 539373071744,
  538923463680, 538468803840, 538009092224, 537544328832, 537074513664, 536599646720, 536119728000, 535634757504, 535144735232, 534649661184,
  534149535360, 533644357760, 533134128384, 532618847232, 532098514304, 531573129600, 531042693120, 530507204864, 529966664832, 529421073024,
  528870429440, 528314734080, 527753986944, 527188188032, 526617337344, 526041434880, 525460480640, 524874474624, 524283416832, 523687307264,
  523086145920, 522479932800, 521868667904, 521252351232, 520630982784, 520004562560, 519373090560, 518736566784, 518094991232, 517448363904,
  516796684800, 516139953920, 515478171264, 514811336832, 514139450624, 513462512640, 512780522880, 512093481344, 511401388032, 510704242944,
  510002046080, 509294797440, 508582497024, 507865144832, 507142740864, 506415285120, 505682777600, 504945218304, 504202607232, 503454944384,
  502702229760, 501944463360, 501181645184, 500413775232, 499640853504, 498862880000, 498079854720, 497291777664, 496498648832, 495700468224,
  494897235840, 494088951680, 493275615744, 492457228032, 491633788544, 490805297280, 489971754240, 489133159424, 488289512832, 487440814464,
  486587064320, 485728262400, 484864408704, 483995503232, 483121545984, 482242536960, 481358476160, 480469363584, 479575199232, 478675983104,
  477771715200, 476862395520, 475948024064, 475028600832, 474104125824, 473174599040, 472240020480, 471300390144, 470355708032, 469405974144,
  468451188480, 467491351040, 466526461824, 465556520832, 464581528064, 463601483520, 462616387200, 461626239104, 460631039232, 459630787584,
  458625484160, 457615128960, 456599721984, 455579263232, 454553752704, 453523190400, 452487576320, 451446910464, 450401192832, 449350423424,
  448294602240, 447233729280, 446167804544, 445096828032, 444020799744, 442939719680, 441853587840, 440762404224, 439666168832, 438564881664,
  437458542720, 436347152000, 435230709504, 434109215232, 432982669184, 431851071360, 430714421760, 429572720384, 428425967232, 427274162304,
  426117305600, 424955397120, 423788436864, 422616424832, 421439361024, 420257245440, 419070078080, 417877858944, 416680588032, 415478265344,
  414270890880, 413058464640, 411840986624, 410618456832, 409390875264, 408158241920, 406920556800, 405677819904, 404430031232, 403177190784,
  401919298560, 400656354560, 399388358784, 398115311232, 396837211904, 395554060800, 394265857920, 392972603264, 391674296832, 390370938624,
  389062528640, 387749066880, 386430553344, 385106988032, 383778370944, 382444702080, 381105981440, 379762209024, 378413384832, 377059508864,
  375700581120, 374336601600, 372967570304, 371593487232, 370214352384, 368830165760, 367440927360, 366046637184, 364647295232, 363242901504,
  361833456000, 360418958720, 358999409664, 357574808832, 356145156224, 354710451840, 353270695680, 351825887744, 350376028032, 348921116544,
  347461153280, 345996138240, 344526071424, 343050952832, 341570782464, 340085560320, 338595286400, 337099960704, 335599583232, 334094153984,
  332583672960, 331068140160, 329547555584, 328021919232, 326491231104, 324955491200, 323414699520, 321868856064, 320317960832, 318762013824,
  317201015040, 315634964480, 314063862144, 312487708032, 310906502144, 309320244480, 307728935040, 306132573824, 304531160832, 302924696064,
  301313179520, 299696611200, 298074991104, 296448319232, 294816595584, 293179820160, 291537992960, 289891113984, 288239183232, 286582200704,
  284920166400, 283253080320, 281580942464, 279903752832, 278221511424, 276534218240, 274841873280, 273144476544, 271442028032, 269734527744,
  268021975680, 266304371840, 264581716224, 262854008832, 261121249664, 259383438720, 257640576000, 255892661504, 254139695232, 252381677184,
  250618607360, 248850485760, 247077312384, 245299087232, 243515810304, 241727481600, 239934101120, 238135668864, 236332184832, 234523649024,
  232710061440, 230891422080, 229067730944, 227238988032, 225405193344, 223566346880, 221722448640, 219873498624, 218019496832, 216160443264,
  214296337920, 212427180800, 210552971904, 208673711232, 206789398784, 204900034560, 203005618560, 201106150784, 199201631232, 197292059904,
  195377436800, 193457761920, 191533035264, 189603256832, 187668426624, 185728544640, 183783610880, 181833625344, 179878588032, 177918498944,
  175953358080, 173983165440, 172007921024, 170027624832, 168042276864, 166051877120, 164056425600, 162055922304, 160050367232, 158039760384,
  156024101760, 154003391360, 151977629184, 149946815232, 147910949504, 145870032000, 143824062720, 141773041664, 139716968832, 137655844224,
  135589667840, 133518439680, 131442159744, 129360828032, 127274444544, 125183009280, 123086522240, 120984983424, 118878392832, 116766750464,
  114650056320, 112528310400, 110401512704, 108269663232, 106132761984, 103990808960, 101843804160, 99691747584, 97534639232, 95372479104,
  93205267200, 91033003520, 88855688064, 86673320832, 84485901824, 82293431040, 80095908480, 77893334144, 75685708032, 73473030144,
  71255300480, 69032519040, 66804685824, 64571800832, 62333864064, 60090875520, 57842835200, 55589743104, 53331599232, 51068403584,
  48800156160, 46526856960, 44248505984, 41965103232, 39676648704, 37383142400, 35084584320, 32780974464, 30472312832, 28158599424,
  25839834240, 23516017280, 21187148544, 18853228032, 16514255744, 14170231680, 11821155840, 9467028224, 7107848832, 4743617664,
  2374334720, 0]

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
[0, 338773725, 676827945, 1014162659, 1350777868, 1686673572, 2021849771, 2356306465, 2690043653, 3023061336,
  3355359514, 3686938187, 4017797354, 4347937016, 4677357173, 5006057824, 5334038970, 5661300611, 5987842746, 6313665376,
  6638768500, 6963152119, 7286816233, 7609760841, 7931985944, 8253491541, 8574277633, 8894344219, 9213691300, 9532318875,
  9850226945, 10167415509, 10483884568, 10799634121, 11114664169, 11428974711, 11742565748, 12055437279, 12367589305, 12679021825,
  12989734840, 13299728349, 13609002353, 13917556852, 14225391845, 14532507333, 14838903316, 15144579793, 15449536765, 15753774232,
  16057292194, 16360090650, 16662169601, 16963529047, 17264168988, 17564089424, 17863290355, 18161771781, 18459533703, 18756576120,
  19052899032, 19348502439, 19643386341, 19937550739, 20230995632, 20523721021, 20815726905, 21107013285, 21397580160, 21687427531,
  21976555397, 22264963759, 22552652617, 22839621970, 23125871819, 23411402164, 23696213005, 23980304342, 24263676174, 24546328502,
  24828261326, 25109474646, 25389968462, 25669742774, 25948797582, 26227132886, 26504748686, 26781644982, 27057821774, 27333279062,
  27608016845, 27882035124, 28155333899, 28427913170, 28699772937, 28970913199, 29241333957, 29511035211, 29780016960, 30048279205,
  30315821945, 30582645181, 30848748912, 31114133138, 31378797859, 31642743076, 31905968788, 32168474995, 32430261696, 32691328892,
  32951676583, 33211304769, 33470213449, 33728402624, 33985872293, 34242622456, 34498653113, 34753964264, 35008555909, 35262428048,
  35515580681, 35768013807, 36019727427, 36270721540, 36520996147, 36770551247, 37019386840, 37267502926, 37514899505, 37761576577,
  38007534142, 38252772200, 38497290751, 38741089795, 38984169331, 39226529360, 39468169881, 39709090895, 39949292401, 40188774400,
  40427536891, 40665579875, 40902903351, 41139507320, 41375391781, 41610556735, 41845002181, 42078728120, 42311734552, 42544021477,
  42775588895, 43006436806, 43236565210, 43465974107, 43694663497, 43922633381, 44149883758, 44376414629, 44602225994, 44827317853,
  45051690207, 45275343055, 45498276398, 45720490236, 45941984569, 46162759398, 46382814723, 46602150544, 46820766861, 47038663674,
  47255840984, 47472298791, 47688037095, 47903055897, 48117355197, 48330934995, 48543795291, 48755936086, 48967357380, 49178059173,
  49388041465, 49597304256, 49805847547, 50013671338, 50220775629, 50427160420, 50632825712, 50837771504, 51041997797, 51245504591,
  51448291886, 51650359682, 51851707978, 52052336775, 52252246073, 52451435872, 52649906172, 52847656973, 53044688274, 53241000076,
  53436592378, 53631465181, 53825618484, 54019052286, 54211766588, 54403761389, 54595036689, 54785592488, 54975428785, 55164545580,
  55352942873, 55540620663, 55727578950, 55913817733, 56099337012, 56284136787, 56468217057, 56651577821, 56834219079, 57016140830,
  57197343074, 57377825811, 57557589039, 57736632759, 57914956969, 58092561670, 58269446860, 58445612539, 58621058707, 58795785363,
  58969792506, 59143080136, 59315648252, 59487496854, 59658625942, 59829035515, 59998725572, 60167696113, 60335947138, 60503478646,
  60670290637, 60836383110, 61001756066, 61166409504, 61330343423, 61493557824, 61656052706, 61817828070, 61978883915, 62139220241,
  62298837048, 62457734336, 62615912106, 62773370357, 62930109090, 63086128305, 63241428002, 63396008182, 63549868845, 63703009992,
  63855431623, 64007133738, 64158116339, 64308379426, 64457922999, 64606747060, 64754851609, 64902236648, 65048902177, 65194848197,
  65340074710, 65484581716, 65628369217, 65771437214, 65913785709, 66055414702, 66196324195, 66336514189, 66475984686, 66614735688,
  66752767195, 66890079210, 67026671733, 67162544767, 67297698313, 67432132372, 67565846946, 67698842037, 67831117646, 67962673774,
  68093510423, 68223627594, 68353025289, 68481703509, 68609662255, 68736901529, 68863421331, 68989221662, 69114302523, 69238663915,
  69362305838, 69485228293, 69607431279, 69728914797, 69849678847, 69969723428, 70089048540, 70207654183, 70325540355, 70442707056,
  70559154284, 70674882039, 70789890319, 70904179122, 71017748446, 71130598290, 71242728652, 71354139529, 71464830919, 71574802820,
  71684055229, 71792588143, 71900401560, 72007495477, 72113869891, 72219524799, 72324460197, 72428676083, 72532172454, 72634949306,
  72737006636, 72838344440, 72938962716, 73038861460, 73138040669, 73236500339, 73334240468, 73431261052, 73527562088, 73623143573,
  73718005504, 73812147878, 73905570692, 73998273944, 74090257631, 74181521751, 74272066301, 74361891280, 74450996685, 74539382515,
  74627048767, 74713995441, 74800222535, 74885730049, 74970517981, 75054586331, 75137935099, 75220564284, 75302473887, 75383663908,
  75464134348, 75543885207, 75622916487, 75701228189, 75778820315, 75855692867, 75931845847, 76007279258, 76081993103, 76155987384,
  76229262106, 76301817271, 76373652884, 76444768949, 76515165470, 76584842453, 76653799902, 76722037822, 76789556219, 76856355099,
  76922434468, 76987794333, 77052434699, 77116355574, 77179556964, 77242038876, 77303801318, 77364844297, 77425167821, 77484771897,
  77543656534, 77601821739, 77659267520, 77715993885, 77772000842, 77827288400, 77881856566, 77935705349, 77988834756, 78041244796,
  78092935476, 78143906803, 78194158785, 78243691429, 78292504742, 78340598731, 78387973402, 78434628761, 78480564813, 78525781563,
  78570279015, 78614057173, 78657116040, 78699455619, 78741075911, 78781976918, 78822158639, 78861621073, 78900364218, 78938388071,
  78975692627, 79012277881, 79048143825, 79083290451, 79117717749, 79151425706, 79184414309, 79216683543, 79248233391, 79279063836,
  79309174859, 79338566441, 79367238561, 79395191199, 79422424333, 79448937941, 79474732002, 79499806492, 79524161390, 79547796672,
  79570712317, 79592908302, 79614384605, 79635141205, 79655178081, 79674495212, 79693092578, 79710970159, 79728127938, 79744565896,
  79760284016, 79775282283, 79789560681, 79803119196, 79815957816, 79828076528, 79839475322, 79850154188, 79860113118, 79869352105,
  79877871143, 79885670228, 79892749357, 79899108528, 79904747741, 79909666996, 79913866297, 79917345647, 79920105052, 79922144520,
  79923464058, 79924063677, 79923943389, 79923103207, 79921543146, 79919263221, 79916263451, 79912543854, 79908104451, 79902945264,
  79897066316, 79890467631, 79883149236, 79875111157, 79866353423, 79856876063, 79846679108, 79835762590, 79824126541, 79811770994,
  79798695984, 79784901546, 79770387717, 79755154533, 79739202032, 79722530252, 79705139231, 79687029009, 79668199624, 79648651117,
  79628383527, 79607396894, 79585691259, 79563266660, 79540123138, 79516260732, 79491679481, 79466379423, 79440360596, 79413623037,
  79386166783, 79357991868, 79329098327, 79299486193, 79269155497, 79238106269, 79206338537, 79173852328, 79140647667, 79106724576,
  79072083075, 79036723182, 79000644911, 78963848275, 78926333284, 78888099943, 78849148254, 78809478217, 78769089827, 78727983075,
  78686157948, 78643614427, 78600352490, 78556372110, 78511673253, 78466255881, 78420119948, 78373265404, 78325692191, 78277400244,
  78228389490, 78178659850, 78128211236, 78077043550, 78025156687, 77972550530, 77919224953, 77865179819, 77810414979, 77754930271,
  77698725521, 77641800540, 77584155125, 77525789055, 77466702091, 77406894013, 77346364620, 77285113727, 77223141165, 77160446782,
  77097030441, 77032892026, 76968031432, 76902448568, 76836143358, 76769115740, 76701365665, 76632893098, 76563698017, 76493780412,
  76423140284, 76351777648, 76279692529, 76206884962, 76133354994, 76059102682, 75984128093, 75908431302, 75832012394, 75754871463,
  75677008612, 75598423949, 75519117593, 75439089668, 75358340306, 75276869645, 75194677830, 75111765012, 75028131346, 74943776993,
  74858702119, 74772906894, 74686391492, 74599156092, 74511200875, 74422526030, 74333131760, 74243018267, 74152185757, 74060634435,
  73968364507, 73875376179, 73781669657, 73687245147, 73592102858, 73496242998, 73399665773, 73302371386, 73204360038, 73105631927,
  73006187248, 72906026191, 72805148945, 72703555692, 72601246610, 72498221873, 72394481649, 72290026100, 72184855382, 72078969645,
  71972369035, 71865053692, 71757023746, 71648279320, 71538820527, 71428647471, 71317760248, 71206158942, 71093843628, 70980814369,
  70867071216, 70752614209, 70637443376, 70521558731, 70404960275, 70287647996, 70169621869, 70050881850, 69931427882, 69811259890,
  69690377783, 69568781452, 69446470770, 69323445592, 69199705751, 69075251061, 68950081315, 68824196284, 68697595717, 68570279338,
  68442246847, 68313497918, 68184032199, 68053849310, 67922948844, 67791330362, 67658993397, 67525937448, 67392161981, 67257666427,
  67122450180, 66986512596, 66849852989, 66712470633, 66574364756, 66435534542, 66295979125, 66155697588, 66014688960, 65872952213,
  65730486257, 65587289939, 65443362036, 65298701253, 65153306215, 65007175462, 64860307444, 64712700509, 64564352896, 64415262724,
  64265427976, 64114846482, 63963515898, 63811433669, 63658601919, 63505022815, 63350698405, 63195630575, 63039821259, 62883272352,
  62725986433, 62567964720, 62409209040, 62249721182, 62089502898, 61928555903, 61766881874, 61604482452, 61441359239, 61277513755,
  61112947527, 60947662046, 60781658764, 60614939096, 60447504419, 60279356024, 60110495212, 59940923245, 59770641347, 59599650704,
  59427952413, 59255547582, 59082437281, 58908622539, 58734104346, 58558883653, 58382961370, 58206338368, 58029015423, 57850993325,
  57672272823, 57492854624, 57312739394, 57131927757, 56950420970, 56768220805, 56585327628, 56401741874, 56217463820, 56032493697,
  55846831811, 55660478303, 55473433268, 55285697487, 55097270955, 54908153620, 54718345382, 54527846093, 54336655555, 54144773520,
  53952199822, 53758934110, 53564975980, 53370324976, 53174980727, 52978942666, 52782210171, 52584782708, 52386659538, 52187840308,
  51988324307, 51788110611, 51587198234, 51385586127, 51183273176, 50980258361, 50776540431, 50572118067, 50366989878, 50161154400,
  49954610269, 49747355867, 49539389500, 49330709391, 49121313945, 48911201356, 48700369327, 48488815892, 48276538896, 48063535915,
  47849804742, 47635342725, 47420147506, 47204216170, 46987545990, 46770134038, 46551977247, 46333072452, 46113416327, 45893005374,
  45671835976, 45449904364, 45227206608, 45003738627, 44779496121, 44554474794, 44328669956, 44102076709, 43874689934, 43646504277,
  43417514132, 43187713628, 42957096606, 42725656605, 42493386833, 42260280232, 42026329245, 41791525899, 41555861766, 41319327917,
  41081914871, 40843612540, 40604410155, 40364296219, 40123258314, 39881283034, 39638355828, 39394460799, 39149580462, 38903695374,
  38656783692, 38408820506, 38159776118, 37910256082, 37660268320, 37409799453, 37158830496, 36907369392, 36655413259, 36403052793,
  36150113693, 35896676245, 35642737438, 35388294218, 35133343491, 34877882118, 34621906918, 34365414664, 34108396182, 33850854058,
  33592784925, 33334185365, 33075051912, 32815381045, 32555163003, 32294400358, 32033089428, 31771226488, 31508807730, 31245822832,
  30982274353, 30718158329, 30453470704, 30188207370, 29922364152, 29655936807, 29388921018, 29121305471, 28853092639, 28584277985,
  28314856889, 28044824651, 27774176490, 27502995312, 27231349495, 26959057700, 26686129540, 26412544736, 26138297788, 25863398483,
  25587825733, 25311573744, 25034731634, 24757198209, 24478967289, 24200032598, 23920387699, 23640026036, 23358940931, 23077142682,
  22794607127, 22511327144, 22227295417, 21942522500, 21656982714, 21370668269, 21083589872, 20795720586, 20507109604, 20217710067,
  19927493720, 19636451557, 19344574300, 19051852453, 18758297126, 18463877407, 18168583016, 17872403411, 17575327713, 17277367233,
  16978487956, 16678678027, 16377925257, 16076251388, 15773627270, 15469987520, 15165372686, 14859756296, 14553101234, 14245433361,
  13936692516, 13626914123, 13316023786, 13004042707, 12690942094, 12376701124, 12061303888, 11744726112, 11426942319, 11107933611,
  10787676354, 10466146049, 10143318970, 9819162808, 9493673525, 9166795791, 8838497778, 8508745926, 8177504502, 7844735311,
  7510398574, 7174450735, 6836846369, 6497536137, 6156478593, 5813601873, 5468844178, 5122138481, 4773411259, 4422581823,
  4069561747, 3714252471, 3356548433, 2996318539, 2633421825, 2267696187, 1898952041, 1526966865, 1151468999, 772126664,
  388519395, 0]

private def eVec130 : List Nat :=
[0, 4148548, 8293015, 12433357, 16569532, 20701496, 24829206, 28952620, 33071695, 37186389,
  41296659, 45402462, 49503757, 53600500, 57692651, 61780167, 65863006, 69941126, 74014486, 78083043,
  82146757, 86205586, 90259488, 94308422, 98352348, 102391223, 106425008, 110453661, 114477141, 118495407,
  122508420, 126516139, 130518523, 134515532, 138507125, 142493264, 146473907, 150449015, 154418548, 158382466,
  162340731, 166293301, 170240139, 174181205, 178116459, 182045863, 185969377, 189886963, 193798583, 197704196,
  201603766, 205497253, 209384619, 213265826, 217140835, 221009610, 224872112, 228728302, 232578145, 236421601,
  240258633, 244089205, 247913279, 251730818, 255541784, 259346141, 263143852, 266934881, 270719190, 274496744,
  278267506, 282031440, 285788510, 289538679, 293281912, 297018173, 300747426, 304469636, 308184768, 311892785,
  315593654, 319287338, 322973803, 326653014, 330324936, 333989534, 337646775, 341296623, 344939045, 348574006,
  352201472, 355821409, 359433784, 363038563, 366635712, 370225197, 373806987, 377381046, 380947342, 384505843,
  388056515, 391599326, 395134243, 398661233, 402180264, 405691305, 409194322, 412689284, 416176159, 419654916,
  423125522, 426587946, 430042156, 433488123, 436925813, 440355197, 443776243, 447188922, 450593201, 453989050,
  457376440, 460755340, 464125720, 467487549, 470840799, 474185438, 477521438, 480848769, 484167402, 487477308,
  490778456, 494070819, 497354368, 500629073, 503894906, 507151839, 510399844, 513638891, 516868954, 520090004,
  523302013, 526504953, 529698798, 532883519, 536059089, 539225482, 542382669, 545530625, 548669322, 551798734,
  554918834, 558029595, 561130992, 564222999, 567305589, 570378737, 573442416, 576496602, 579541268, 582576390,
  585601942, 588617899, 591624237, 594620930, 597607954, 600585284, 603552896, 606510765, 609458868, 612397181,
  615325679, 618244339, 621153138, 624052051, 626941056, 629820130, 632689248, 635548389, 638397530, 641236648,
  644065720, 646884724, 649693639, 652492441, 655281109, 658059621, 660827955, 663586090, 666334005, 669071677,
  671799087, 674516212, 677223033, 679919528, 682605676, 685281458, 687946853, 690601841, 693246402, 695880515,
  698504162, 701117322, 703719976, 706312104, 708893688, 711464709, 714025147, 716574983, 719114199, 721642777,
  724160698, 726667944, 729164496, 731650337, 734125449, 736589814, 739043415, 741486234, 743918254, 746339458,
  748749829, 751149350, 753538005, 755915776, 758282647, 760638602, 762983626, 765317701, 767640812, 769952943,
  772254079, 774544205, 776823304, 779091362, 781348363, 783594294, 785829138, 788052882, 790265512, 792467011,
  794657367, 796836566, 799004593, 801161435, 803307078, 805441509, 807564714, 809676680, 811777395, 813866844,
  815945016, 818011898, 820067476, 822111740, 824144676, 826166273, 828176519, 830175401, 832162909, 834139030,
  836103753, 838057068, 839998963, 841929427, 843848449, 845756018, 847652125, 849536758, 851409908, 853271564,
  855121716, 856960355, 858787471, 860603054, 862407095, 864199585, 865980514, 867749874, 869507655, 871253850,
  872988448, 874711443, 876422826, 878122588, 879810722, 881487219, 883152073, 884805275, 886446818, 888076695,
  889694898, 891301420, 892896256, 894479397, 896050837, 897610570, 899158590, 900694890, 902219464, 903732306,
  905233411, 906722772, 908200385, 909666244, 911120344, 912562679, 913993245, 915412037, 916819051, 918214281,
  919597723, 920969373, 922329227, 923677281, 925013531, 926337973, 927650604, 928951420, 930240419, 931517596,
  932782949, 934036475, 935278171, 936508034, 937726063, 938932254, 940126606, 941309116, 942479783, 943638605,
  944785579, 945920705, 947043981, 948155406, 949254979, 950342698, 951418563, 952482574, 953534729, 954575029,
  955603472, 956620059, 957624790, 958617665, 959598683, 960567846, 961525155, 962470608, 963404209, 964325956,
  965235852, 966133897, 967020094, 967894443, 968756945, 969607604, 970446420, 971273395, 972088532, 972891834,
  973683301, 974462938, 975230746, 975986728, 976730887, 977463227, 978183751, 978892461, 979589362, 980274457,
  980947749, 981609243, 982258943, 982896852, 983522975, 984137316, 984739880, 985330671, 985909695, 986476956,
  987032459, 987576209, 988108212, 988628472, 989136997, 989633790, 990118859, 990592208, 991053845, 991503775,
  991942004, 992368539, 992783387, 993186554, 993578047, 993957873, 994326039, 994682552, 995027420, 995360649,
  995682248, 995992224, 996290586, 996577340, 996852495, 997116059, 997368040, 997608447, 997837289, 998054574,
  998260310, 998454507, 998637173, 998808318, 998967952, 999116082, 999252719, 999377873, 999491553, 999593768,
  999684530, 999763847, 999831730, 999888190, 999933236, 999966879, 999989130, 1000000000, 999999499, 999987638,
  999964429, 999929882, 999884009, 999826821, 999758330, 999678548, 999587485, 999485155, 999371569, 999246739,
  999110678, 998963397, 998804910, 998635229, 998454366, 998262335, 998059148, 997844820, 997619361, 997382787,
  997135111, 996876346, 996606505, 996325604, 996033655, 995730672, 995416670, 995091664, 994755667, 994408694,
  994050760, 993681879, 993302066, 992911337, 992509706, 992097189, 991673801, 991239558, 990794475, 990338567,
  989871851, 989394343, 988906058, 988407013, 987897223, 987376706, 986845479, 986303556, 985750956, 985187694,
  984613789, 984029256, 983434114, 982828378, 982212068, 981585199, 980947791, 980299860, 979641423, 978972500,
  978293108, 977603265, 976902989, 976192299, 975471213, 974739749, 973997926, 973245763, 972483278, 971710491,
  970927419, 970134083, 969330502, 968516694, 967692679, 966858477, 966014106, 965159587, 964294939, 963420182,
  962535336, 961640420, 960735456, 959820462, 958895459, 957960468, 957015508, 956060600, 955095765, 954121023,
  953136395, 952141901, 951137563, 950123401, 949099436, 948065690, 947022183, 945968936, 944905972, 943833310,
  942750973, 941658981, 940557357, 939446122, 938325298, 937194906, 936054968, 934905506, 933746542, 932578097,
  931400195, 930212856, 929016103, 927809958, 926594443, 925369581, 924135394, 922891905, 921639135, 920377107,
  919105844, 917825369, 916535703, 915236870, 913928893, 912611794, 911285596, 909950323, 908605998, 907252645,
  905890288, 904518951, 903138657, 901749431, 900351298, 898944282, 897528408, 896103701, 894670186, 893227888,
  891776832, 890317045, 888848550, 887371375, 885885545, 884391086, 882888024, 881376385, 879856195, 878327481,
  876790270, 875244587, 873690460, 872127915, 870556979, 868977679, 867390042, 865794095, 864189865, 862577380,
  860956667, 859327753, 857690666, 856045432, 854392081, 852730639, 851061133, 849383593, 847698045, 846004518,
  844303039, 842593636, 840876337, 839151170, 837418163, 835677345, 833928743, 832172385, 830408301, 828636517,
  826857062, 825069964, 823275252, 821472953, 819663097, 817845711, 816020824, 814188464, 812348659, 810501438,
  808646828, 806784859, 804915559, 803038956, 801155078, 799263954, 797365612, 795460081, 793547388, 791627562,
  789700631, 787766624, 785825569, 783877494, 781922427, 779960397, 777991431, 776015559, 774032807, 772043204,
  770046779, 768043559, 766033573, 764016848, 761993412, 759963294, 757926520, 755883120, 753833121, 751776551,
  749713437, 747643808, 745567690, 743485112, 741396102, 739300686, 737198893, 735090749, 732976283, 730855522,
  728728492, 726595222, 724455739, 722310069, 720158240, 718000279, 715836213, 713666070, 711489875, 709307656,
  707119440, 704925253, 702725123, 700519075, 698307137, 696089334, 693865694, 691636243, 689401007, 687160013,
  684913287, 682660854, 680402741, 678138975, 675869598, 673594653, 671314185, 669028234, 666736843, 664440055,
  662137910, 659830450, 657517715, 655199747, 652876585, 650548270, 648214841, 645876337, 643532797, 641184261,
  638830767, 636472352, 634109055, 631740913, 629367963, 626990243, 624607789, 622220637, 619828824, 617432386,
  615031358, 612625775, 610215673, 607801086, 605382048, 602958595, 600530759, 598098575, 595662076, 593221296,
  590776266, 588327021, 585873592, 583416011, 580954311, 578488523, 576018678, 573544808, 571066944, 568585116,
  566099356, 563609692, 561116156, 558618777, 556117584, 553612607, 551103875, 548591418, 546075262, 543555438,
  541031973, 538504895, 535974232, 533440012, 530902262, 528361009, 525816280, 523268101, 520716500, 518161503,
  515603136, 513041424, 510476394, 507908070, 505336479, 502761646, 500183594, 497602350, 495017938, 492430381,
  489839705, 487245933, 484649090, 482049197, 479446280, 476840362, 474231465, 471619612, 469004826, 466387130,
  463766547, 461143097, 458516804, 455887689, 453255774, 450621081, 447983630, 445343443, 442700542, 440054946,
  437406677, 434755756, 432102202, 429446036, 426787278, 424125947, 421462065, 418795650, 416126722, 413455300,
  410781403, 408105051, 405426262, 402745055, 400061449, 397375462, 394687112, 391996418, 389303398, 386608069,
  383910449, 381210556, 378508407, 375804021, 373097413, 370388601, 367677602, 364964433, 362249110, 359531651,
  356812071, 354090387, 351366615, 348642843, 345919071, 343195299, 340471527, 337747755, 335023983, 332300211,
  329576439, 326852667, 324128895, 321405123, 318681351, 315957579, 313233807, 310510035, 307786263, 305062491,
  302338719, 299614947, 296891175, 294167403, 291443631, 288719859, 285996087, 283272315, 280548543, 277824771,
  275100999, 272377227, 269653455, 266929683, 264205911, 261482139, 258758367, 256034595, 253310823, 250587051,
  247863279, 245139507, 242415735, 239691963, 236968191, 234244419, 231520647, 228796875, 226073103, 223349331,
  220625559, 217901787, 215178015, 212454243, 209730471, 207006699, 204282927, 201559155, 198835383, 196111611,
  193387839, 190664067, 187940295, 185216523, 182492751, 179768979, 177045207, 174321435, 171597663, 168873891,
  166150119, 163426347, 160702575, 157978803, 155255031, 152531259, 149807487, 147083715, 144359943, 141636171,
  138912399, 136188627, 133464855, 130741083, 128017311, 125293539, 122569767, 119845995, 117122223, 114398451,
  111674679, 108950907, 106227135, 103503363, 100779591, 98055819, 95332047, 92608275, 89884503, 87160731,
  84436959, 81713187, 78989415, 76265643, 73541871, 70818098, 68094325, 65370552, 62646779, 59923006,
  57199233, 54475460, 51751687, 49027914, 46304141, 43580368, 40856595, 38132822, 35409049, 32685276,
  29961503, 27237730, 24513957, 21790184, 19066411, 16342638, 13618865, 10895092, 8171319, 5447546,
  2723773, 0]

private def u130 : List Nat :=
[0, 338773726, 676827946, 1014162660, 1350777869, 1686673573, 2021849773, 2356306467, 2690043655, 3023061338,
  3355359516, 3686938189, 4017797357, 4347937019, 4677357176, 5006057827, 5334038973, 5661300615, 5987842750, 6313665380,
  6638768504, 6963152123, 7286816237, 7609760846, 7931985949, 8253491546, 8574277638, 8894344224, 9213691305, 9532318881,
  9850226951, 10167415515, 10483884574, 10799634127, 11114664175, 11428974718, 11742565755, 12055437286, 12367589312, 12679021832,
  12989734847, 13299728357, 13609002361, 13917556860, 14225391853, 14532507341, 14838903324, 15144579802, 15449536774, 15753774241,
  16057292203, 16360090659, 16662169611, 16963529057, 17264168998, 17564089434, 17863290365, 18161771791, 18459533714, 18756576131,
  19052899043, 19348502450, 19643386352, 19937550750, 20230995643, 20523721033, 20815726917, 21107013297, 21397580172, 21687427543,
  21976555409, 22264963772, 22552652630, 22839621983, 23125871832, 23411402177, 23696213018, 23980304356, 24263676188, 24546328516,
  24828261340, 25109474660, 25389968476, 25669742789, 25948797597, 26227132901, 26504748701, 26781644997, 27057821789, 27333279077,
  27608016861, 27882035140, 28155333915, 28427913186, 28699772953, 28970913215, 29241333974, 29511035228, 29780016977, 30048279222,
  30315821962, 30582645198, 30848748929, 31114133156, 31378797877, 31642743094, 31905968806, 32168475013, 32430261714, 32691328911,
  32951676602, 33211304788, 33470213468, 33728402643, 33985872312, 34242622475, 34498653133, 34753964284, 35008555929, 35262428068,
  35515580701, 35768013827, 36019727447, 36270721561, 36520996168, 36770551268, 37019386861, 37267502947, 37514899526, 37761576598,
  38007534164, 38252772222, 38497290773, 38741089817, 38984169353, 39226529382, 39468169903, 39709090918, 39949292424, 40188774423,
  40427536914, 40665579898, 40902903374, 41139507343, 41375391805, 41610556759, 41845002205, 42078728144, 42311734576, 42544021501,
  42775588919, 43006436830, 43236565235, 43465974132, 43694663522, 43922633406, 44149883783, 44376414654, 44602226019, 44827317879,
  45051690233, 45275343081, 45498276424, 45720490262, 45941984595, 46162759424, 46382814749, 46602150571, 46820766888, 47038663701,
  47255841011, 47472298818, 47688037122, 47903055924, 48117355224, 48330935023, 48543795319, 48755936114, 48967357408, 49178059201,
  49388041493, 49597304284, 49805847575, 50013671367, 50220775658, 50427160449, 50632825741, 50837771533, 51041997826, 51245504620,
  51448291915, 51650359712, 51851708008, 52052336805, 52252246103, 52451435902, 52649906202, 52847657003, 53044688304, 53241000106,
  53436592409, 53631465212, 53825618515, 54019052317, 54211766619, 54403761420, 54595036720, 54785592519, 54975428816, 55164545612,
  55352942905, 55540620695, 55727578982, 55913817765, 56099337044, 56284136819, 56468217089, 56651577853, 56834219111, 57016140863,
  57197343107, 57377825844, 57557589072, 57736632792, 57914957002, 58092561703, 58269446893, 58445612572, 58621058741, 58795785397,
  58969792540, 59143080170, 59315648286, 59487496888, 59658625976, 59829035549, 59998725606, 60167696147, 60335947172, 60503478681,
  60670290672, 60836383145, 61001756101, 61166409539, 61330343458, 61493557859, 61656052741, 61817828105, 61978883950, 62139220276,
  62298837084, 62457734372, 62615912142, 62773370393, 62930109126, 63086128341, 63241428038, 63396008218, 63549868881, 63703010028,
  63855431659, 64007133775, 64158116376, 64308379463, 64457923036, 64606747097, 64754851646, 64902236685, 65048902214, 65194848234,
  65340074747, 65484581753, 65628369254, 65771437252, 65913785747, 66055414740, 66196324233, 66336514227, 66475984724, 66614735726,
  66752767233, 66890079248, 67026671771, 67162544805, 67297698351, 67432132410, 67565846984, 67698842076, 67831117685, 67962673813,
  68093510462, 68223627633, 68353025328, 68481703548, 68609662294, 68736901568, 68863421370, 68989221701, 69114302562, 69238663954,
  69362305877, 69485228332, 69607431319, 69728914837, 69849678887, 69969723468, 70089048580, 70207654223, 70325540395, 70442707096,
  70559154324, 70674882079, 70789890359, 70904179162, 71017748486, 71130598330, 71242728692, 71354139569, 71464830960, 71574802861,
  71684055270, 71792588184, 71900401601, 72007495518, 72113869932, 72219524840, 72324460238, 72428676124, 72532172495, 72634949347,
  72737006677, 72838344481, 72938962757, 73038861501, 73138040710, 73236500380, 73334240509, 73431261093, 73527562130, 73623143615,
  73718005546, 73812147920, 73905570734, 73998273986, 74090257673, 74181521793, 74272066343, 74361891322, 74450996727, 74539382557,
  74627048809, 74713995483, 74800222577, 74885730091, 74970518023, 75054586373, 75137935141, 75220564326, 75302473929, 75383663950,
  75464134390, 75543885249, 75622916529, 75701228231, 75778820357, 75855692910, 75931845890, 76007279301, 76081993146, 76155987427,
  76229262149, 76301817314, 76373652927, 76444768992, 76515165513, 76584842496, 76653799945, 76722037865, 76789556262, 76856355142,
  76922434511, 76987794376, 77052434742, 77116355617, 77179557007, 77242038919, 77303801361, 77364844340, 77425167864, 77484771940,
  77543656577, 77601821782, 77659267563, 77715993928, 77772000885, 77827288443, 77881856609, 77935705392, 77988834799, 78041244839,
  78092935519, 78143906846, 78194158828, 78243691472, 78292504785, 78340598774, 78387973445, 78434628804, 78480564856, 78525781606,
  78570279058, 78614057216, 78657116083, 78699455662, 78741075954, 78781976961, 78822158682, 78861621116, 78900364261, 78938388114,
  78975692670, 79012277924, 79048143868, 79083290494, 79117717792, 79151425749, 79184414352, 79216683586, 79248233434, 79279063879,
  79309174902, 79338566484, 79367238604, 79395191242, 79422424376, 79448937984, 79474732045, 79499806535, 79524161433, 79547796715,
  79570712360, 79592908345, 79614384648, 79635141248, 79655178124, 79674495255, 79693092621, 79710970202, 79728127981, 79744565939,
  79760284059, 79775282326, 79789560724, 79803119239, 79815957859, 79828076571, 79839475365, 79850154231, 79860113161, 79869352148,
  79877871186, 79885670271, 79892749400, 79899108571, 79904747784, 79909667039, 79913866340, 79917345690, 79920105095, 79922144563,
  79923464101, 79924063720, 79923943432, 79923103250, 79921543189, 79919263264, 79916263494, 79912543897, 79908104494, 79902945307,
  79897066359, 79890467674, 79883149279, 79875111200, 79866353466, 79856876106, 79846679151, 79835762633, 79824126584, 79811771037,
  79798696027, 79784901589, 79770387760, 79755154575, 79739202074, 79722530294, 79705139273, 79687029051, 79668199666, 79648651159,
  79628383569, 79607396936, 79585691301, 79563266702, 79540123180, 79516260774, 79491679523, 79466379465, 79440360638, 79413623079,
  79386166825, 79357991910, 79329098369, 79299486235, 79269155539, 79238106311, 79206338579, 79173852370, 79140647709, 79106724618,
  79072083116, 79036723223, 79000644952, 78963848316, 78926333325, 78888099984, 78849148295, 78809478258, 78769089868, 78727983116,
  78686157989, 78643614468, 78600352531, 78556372151, 78511673294, 78466255922, 78420119989, 78373265445, 78325692232, 78277400285,
  78228389531, 78178659890, 78128211276, 78077043590, 78025156727, 77972550570, 77919224993, 77865179859, 77810415019, 77754930311,
  77698725561, 77641800580, 77584155165, 77525789095, 77466702131, 77406894053, 77346364660, 77285113767, 77223141205, 77160446822,
  77097030480, 77032892065, 76968031471, 76902448607, 76836143397, 76769115779, 76701365704, 76632893137, 76563698056, 76493780451,
  76423140323, 76351777687, 76279692568, 76206885001, 76133355033, 76059102721, 75984128131, 75908431340, 75832012432, 75754871501,
  75677008650, 75598423987, 75519117631, 75439089706, 75358340344, 75276869683, 75194677868, 75111765050, 75028131384, 74943777031,
  74858702157, 74772906931, 74686391529, 74599156129, 74511200912, 74422526067, 74333131797, 74243018304, 74152185794, 74060634472,
  73968364544, 73875376216, 73781669694, 73687245184, 73592102895, 73496243034, 73399665809, 73302371422, 73204360074, 73105631963,
  73006187284, 72906026227, 72805148981, 72703555728, 72601246646, 72498221909, 72394481685, 72290026136, 72184855417, 72078969680,
  71972369070, 71865053727, 71757023781, 71648279355, 71538820562, 71428647506, 71317760283, 71206158977, 71093843663, 70980814404,
  70867071250, 70752614243, 70637443410, 70521558765, 70404960309, 70287648030, 70169621903, 70050881884, 69931427916, 69811259924,
  69690377817, 69568781486, 69446470803, 69323445625, 69199705784, 69075251094, 68950081348, 68824196317, 68697595750, 68570279371,
  68442246880, 68313497951, 68184032232, 68053849342, 67922948876, 67791330394, 67658993429, 67525937480, 67392162013, 67257666459,
  67122450212, 66986512628, 66849853021, 66712470665, 66574364787, 66435534573, 66295979156, 66155697619, 66014688991, 65872952244,
  65730486288, 65587289970, 65443362067, 65298701284, 65153306246, 65007175492, 64860307474, 64712700539, 64564352926, 64415262754,
  64265428006, 64114846512, 63963515928, 63811433699, 63658601949, 63505022844, 63350698434, 63195630604, 63039821288, 62883272381,
  62725986462, 62567964749, 62409209069, 62249721211, 62089502927, 61928555931, 61766881902, 61604482480, 61441359267, 61277513783,
  61112947555, 60947662074, 60781658792, 60614939124, 60447504447, 60279356051, 60110495239, 59940923272, 59770641374, 59599650731,
  59427952440, 59255547609, 59082437308, 58908622566, 58734104373, 58558883679, 58382961396, 58206338394, 58029015449, 57850993351,
  57672272849, 57492854650, 57312739420, 57131927783, 56950420995, 56768220830, 56585327653, 56401741899, 56217463845, 56032493722,
  55846831836, 55660478328, 55473433293, 55285697512, 55097270979, 54908153644, 54718345406, 54527846117, 54336655579, 54144773544,
  53952199846, 53758934134, 53564976004, 53370324999, 53174980750, 52978942689, 52782210194, 52584782731, 52386659561, 52187840331,
  51988324330, 51788110634, 51587198256, 51385586149, 51183273198, 50980258383, 50776540453, 50572118089, 50366989900, 50161154422,
  49954610291, 49747355888, 49539389521, 49330709412, 49121313966, 48911201377, 48700369348, 48488815913, 48276538917, 48063535936,
  47849804762, 47635342745, 47420147526, 47204216190, 46987546010, 46770134058, 46551977267, 46333072472, 46113416347, 45893005393,
  45671835995, 45449904383, 45227206627, 45003738646, 44779496140, 44554474813, 44328669975, 44102076728, 43874689952, 43646504295,
  43417514150, 43187713646, 42957096624, 42725656623, 42493386851, 42260280250, 42026329262, 41791525916, 41555861783, 41319327934,
  41081914888, 40843612557, 40604410172, 40364296236, 40123258331, 39881283050, 39638355844, 39394460815, 39149580478, 38903695390,
  38656783708, 38408820522, 38159776134, 37910256097, 37660268335, 37409799468, 37158830511, 36907369407, 36655413274, 36403052808,
  36150113708, 35896676260, 35642737452, 35388294232, 35133343505, 34877882132, 34621906932, 34365414678, 34108396196, 33850854072,
  33592784939, 33334185378, 33075051925, 32815381058, 32555163016, 32294400371, 32033089441, 31771226501, 31508807743, 31245822844,
  30982274365, 30718158341, 30453470716, 30188207382, 29922364164, 29655936819, 29388921030, 29121305483, 28853092650, 28584277996,
  28314856900, 28044824662, 27774176501, 27502995323, 27231349506, 26959057711, 26686129550, 26412544746, 26138297798, 25863398493,
  25587825743, 25311573754, 25034731644, 24757198219, 24478967299, 24200032607, 23920387708, 23640026045, 23358940940, 23077142691,
  22794607136, 22511327153, 22227295426, 21942522508, 21656982722, 21370668277, 21083589880, 20795720594, 20507109612, 20217710075,
  19927493728, 19636451565, 19344574307, 19051852460, 18758297133, 18463877414, 18168583023, 17872403418, 17575327720, 17277367240,
  16978487962, 16678678033, 16377925263, 16076251394, 15773627276, 15469987526, 15165372692, 14859756302, 14553101240, 14245433366,
  13936692521, 13626914128, 13316023791, 13004042712, 12690942099, 12376701129, 12061303893, 11744726116, 11426942323, 11107933615,
  10787676358, 10466146053, 10143318974, 9819162812, 9493673529, 9166795795, 8838497781, 8508745929, 8177504505, 7844735314,
  7510398577, 7174450738, 6836846372, 6497536140, 6156478595, 5813601875, 5468844180, 5122138483, 4773411261, 4422581825,
  4069561749, 3714252473, 3356548435, 2996318540, 2633421826, 2267696188, 1898952042, 1526966866, 1151469000, 772126665,
  388519396, 0]

private def c169_out : List Nat :=
[0, 317224507, 633813078, 949765432, 1265081286, 1579760360, 1893802374, 2207207049, 2519974105, 2832103265,
  3143594252, 3454446788, 3764660598, 4074235407, 4383170940, 4691466924, 4999123085, 5306139151, 5612514850, 5918249911,
  6223344063, 6527797038, 6831608566, 7134778378, 7437306208, 7739191788, 8040434852, 8341035135, 8640992372, 8940306299,
  9238976652, 9537003169, 9834385588, 10131123647, 10427217086, 10722665645, 11017469064, 11311627085, 11605139451, 11898005904,
  12190226187, 12481800045, 12772727223, 13063007466, 13352640521, 13641626135, 13929964055, 14217654030, 14504695809, 14791089141,
  15076833777, 15361929468, 15646375966, 15930173023, 16213320392, 16495817827, 16777665083, 17058861915, 17339408079, 17619303331,
  17898547428, 18177140129, 18455081191, 18732370374, 19009007438, 19284992144, 19560324252, 19835003525, 20109029725, 20382402615,
  20655121959, 20927187522, 21198599069, 21469356365, 21739459178, 22008907274, 22277700421, 22545838387, 22813320942, 23080147855,
  23346318897, 23611833839, 23876692453, 24140894510, 24404439784, 24667328049, 24929559078, 25191132647, 25452048531, 25712306507,
  25971906351, 26230847841, 26489130755, 26746754872, 27003719971, 27260025832, 27515672235, 27770658963, 28024985797, 28278652519,
  28531658913, 28784004763, 29035689853, 29286713968, 29537076894, 29786778418, 30035818326, 30284196406, 30531912447, 30778966237,
  31025357566, 31271086224, 31516152002, 31760554692, 32004294085, 32247369974, 32489782153, 32731530415, 32972614555, 33213034369,
  33452789652, 33691880200, 33930305811, 34168066283, 34405161414, 34641591003, 34877354850, 35112452755, 35346884519, 35580649943,
  35813748830, 36046180982, 36277946203, 36509044297, 36739475068, 36969238322, 37198333865, 37426761504, 37654521046, 37881612298,
  38108035069, 38333789168, 38558874405, 38783290590, 39007037534, 39230115049, 39452522947, 39674261041, 39895329144, 40115727070,
  40335454634, 40554511651, 40772897937, 40990613309, 41207657584, 41424030579, 41639732113, 41854762005, 42069120074, 42282806141,
  42495820026, 42708161551, 42919830537, 43130826807, 43341150185, 43550800494, 43759777558, 43968081202, 44175711251, 44382667532,
  44588949871, 44794558095, 44999492032, 45203751510, 45407336358, 45610246405, 45812481482, 46014041418, 46214926044, 46415135192,
  46614668694, 46813526382, 47011708089, 47209213648, 47406042893, 47602195659, 47797671780, 47992471092, 48186593430, 48380038631,
  48572806531, 48764896968, 48956309779, 49147044802, 49337101876, 49526480839, 49715181532, 49903203794, 50090547465, 50277212386,
  50463198399, 50648505345, 50833133067, 51017081407, 51200350208, 51382939315, 51564848571, 51746077820, 51926626908, 52106495680,
  52285683983, 52464191662, 52642018565, 52819164539, 52995629432, 53171413093, 53346515371, 53520936115, 53694675175, 53867732401,
  54040107645, 54211800758, 54382811592, 54553140000, 54722785835, 54891748951, 55060029202, 55227626442, 55394540527, 55560771313,
  55726318656, 55891182413, 56055362442, 56218858600, 56381670747, 56543798741, 56705242443, 56866001713, 57026076412, 57185466401,
  57344171543, 57502191700, 57659526736, 57816176514, 57972140899, 58127419757, 58282012952, 58435920352, 58589141823, 58741677233,
  58893526450, 59044689342, 59195165779, 59344955631, 59494058768, 59642475061, 59790204383, 59937246605, 60083601600, 60229269242,
  60374249405, 60518541964, 60662146793, 60805063769, 60947292768, 61088833667, 61229686343, 61369850675, 61509326541, 61648113820,
  61786212392, 61923622137, 62060342935, 62196374668, 62331717218, 62466370467, 62600334297, 62733608592, 62866193236, 62998088112,
  63129293105, 63259808100, 63389632982, 63518767636, 63647211949, 63774965807, 63902029097, 64028401706, 64154083522, 64279074432,
  64403374323, 64526983084, 64649900604, 64772126770, 64893661472, 65014504598, 65134656037, 65254115678, 65372883410, 65490959122,
  65608342702, 65725034040, 65841033024, 65956339543, 66070953486, 66184874740, 66298103193, 66410638733, 66522481246, 66633630620,
  66744086740, 66853849493, 66962918764, 67071294440, 67178976406, 67285964548, 67392258751, 67497858901, 67602764885, 67706976588,
  67810493897, 67913316699, 68015444881, 68116878330, 68217616934, 68317660581, 68417009160, 68515662560, 68613620671, 68710883384,
  68807450589, 68903322178, 68998498044, 69092978080, 69186762180, 69279850238, 69372242149, 69463937810, 69554937119, 69645239973,
  69734846270, 69823755911, 69911968796, 69999484827, 70086303906, 70172425937, 70257850825, 70342578474, 70426608791, 70509941684,
  70592577061, 70674514832, 70755754907, 70836297198, 70916141618, 70995288081, 71073736501, 71151486795, 71228538879, 71304892671,
  71380548091, 71455505058, 71529763494, 71603323321, 71676184462, 71748346841, 71819810383, 71890575014, 71960640661, 72030007252,
  72098674716, 72166642982, 72233911980, 72300481642, 72366351900, 72431522687, 72495993936, 72559765581, 72622837557, 72685209800,
  72746882246, 72807854832, 72868127495, 72927700173, 72986572804, 73044745326, 73102217679, 73158989801, 73215061633, 73270433114,
  73325104184, 73379074783, 73432344851, 73484914328, 73536783154, 73587951269, 73638418613, 73688185125, 73737250744, 73785615409,
  73833279058, 73880241629, 73926503059, 73972063284, 74016922240, 74061079862, 74104536083, 74147290836, 74189344052, 74230695662,
  74271345595, 74311293778, 74350540137, 74389084596, 74426927077, 74464067500, 74500505784, 74536241845, 74571275596, 74605606948,
  74639235810, 74672162087, 74704385681, 74735906491, 74766724413, 74796839339, 74826251157, 74854959750, 74882964998, 74910266776,
  74936864953, 74962759394, 74987949957, 75012436495, 75036218853, 75059296870, 75081670377, 75103339197, 75124303165, 75144562132,
  75164115965, 75182964542, 75201107755, 75218545506, 75235277710, 75251304294, 75266625195, 75281240361, 75295149753, 75308353340,
  75320851104, 75332643035, 75343729136, 75354109417, 75363783900, 75372752614, 75381015600, 75388572907, 75395424593, 75401570725,
  75407011378, 75411746636, 75415776592, 75419101348, 75421721013, 75423635703, 75424845543, 75425350665, 75425151208, 75424247317,
  75422639144, 75420326849, 75417310597, 75413590560, 75409166917, 75404039851, 75398209551, 75391676214, 75384440040, 75376501237,
  75367860015, 75358516591, 75348471187, 75337724030, 75326275352, 75314125386, 75301274372, 75287722553, 75273470176, 75258517491,
  75242864753, 75226512219, 75209460150, 75191708810, 75173258465, 75154109384, 75134261839, 75113716105, 75092472458, 75070531176,
  75047892540, 75024556832, 75000524336, 74975795336, 74950370119, 74924248972, 74897432184, 74869920044, 74841712841, 74812810865,
  74783214407, 74752923757, 74721939206, 74690261043, 74657889558, 74624825041, 74591067779, 74556618063, 74521476189, 74485642449,
  74449117135, 74411900536, 74373992940, 74335394631, 74296105892, 74256127002, 74215458240, 74174099882, 74132052201, 74089315466,
  74045889941, 74001775887, 73956973561, 73911483214, 73865305095, 73818439446, 73770886506, 73722646507, 73673719676, 73624106235,
  73573806401, 73522820383, 73471148387, 73418790612, 73365747251, 73312018490, 73257604506, 73202505470, 73146721545, 73090252885,
  73033099636, 72975261937, 72916739915, 72857533690, 72797643373, 72737069064, 72675810852, 72613868819, 72551243034, 72487933555,
  72423940429, 72359263692, 72293903365, 72227859459, 72161131971, 72093720884, 72025626168, 71956847779, 71887385657, 71817239728,
  71746409902, 71674896071, 71602698112, 71529815884, 71456249227, 71381997963, 71307061894, 71231440802, 71155134450, 71078142577,
  71000464901, 70922101116, 70843050891, 70763313869, 70682889668, 70601777876, 70519978053, 70437489728, 70354312399, 70270445530,
  70185888550, 70100640849, 70014701779, 69928070650, 69840746727, 69752729228, 69664017320, 69574610116, 69484506670, 69393705973,
  69302206946, 69210008433, 69117109193, 69023507889, 68929203074, 68834193168, 68738480039, 68642065896, 68544953098, 68447143431,
  68348638659, 68249440500, 68149550677, 68048970890, 67947702819, 67845748122, 67743108411, 67639785303, 67535780393, 67431095254,
  67325731440, 67219690456, 67112973758, 67005582837, 66897519215, 66788784285, 66679379391, 66569305966, 66458565394, 66347159066,
  66235088494, 66122354967, 66008959727, 65894904021, 65780189134, 65664816271, 65548786615, 65432101327, 65314761548, 65196768396,
  65078122998, 64958826459, 64838879832, 64718284147, 64597040445, 64475149744, 64352613102, 64229431493, 64105605772, 63981136836,
  63856025560, 63730273351, 63603880574, 63476848070, 63349176655, 63220867122, 63091920243, 62962336764, 62832117411, 62701262883,
  62569773824, 62437650887, 62304894703, 62171505877, 62037484992, 61902832605, 61767549213, 61631635324, 61495091423, 61357917969,
  61220115396, 61081684074, 60942624386, 60802936689, 60662621315, 60521678568, 60380108727, 60237912044, 60095088743, 59951638981,
  59807562927, 59662860723, 59517532484, 59371578294, 59224998210, 59077792779, 58929962949, 58781508589, 58632429627, 58482725869,
  58332397092, 58181443131, 58029863697, 57877658469, 57724827655, 57571370862, 57417287665, 57262577602, 57107240176, 56951274856,
  56794681072, 56637458320, 56479605955, 56321123294, 56162009616, 56002264264, 55841886435, 55680875283, 55519230032, 55356949750,
  55194033803, 55030481281, 54866291114, 54701462184, 54535993325, 54369883322, 54203131032, 54035735137, 53867694265, 53699006990,
  53529671829, 53359687376, 53189052032, 53017764136, 52845821965, 52673223936, 52499968301, 52326052936, 52151475969, 51976235384,
  51800328955, 51623754623, 51446509986, 51268592864, 51090000651, 50910730880, 50730780930, 50550148070, 50368829493, 50186822264,
  50004123314, 49820729480, 49636637478, 49451843898, 49266345210, 49080137712, 48893217702, 48705581171, 48517223944, 48328141673,
  48138329824, 47947783663, 47756498248, 47564468408, 47371688733, 47178153552, 46983856983, 46788792752, 46592954255, 46396334531,
  46198926222, 46000721535, 45801712199, 45601889407, 45401243776, 45199765202, 44997442801, 44794264790, 44590218329, 44385289328,
  44179462161, 43972719309, 43765040827, 43556402677, 43347374986, 43138017593, 42928357744, 42718301017, 42507845610, 42296985435,
  42085722916, 41874056194, 41661983388, 41449502599, 41236607518, 41023300597, 40809579876, 40595443372, 40380889084, 40165910467,
  39950500891, 39734667398, 39518417115, 39301729431, 39084597487, 38867037830, 38649043569, 38430617242, 38211780540, 37992497687,
  37772761539, 37552574588, 37331944261, 37110858353, 36889314434, 36667310036, 36444842681, 36221909849, 35998514094, 35774652868,
  35550318417, 35325508085, 35100224460, 34874464853, 34648237185, 34421528073, 34194318531, 33966616497, 33738419088, 33509816996,
  33280635918, 33050956138, 32820774640, 32590088369, 32358894226, 32127189070, 31894969716, 31662232935, 31428969548, 31195182140,
  30960867339, 30726021724, 30490641824, 30254724117, 30018258836, 29781248550, 29543689574, 29305578179, 29066910553, 28827676369,
  28587878183, 28347512027, 28106573840, 27865059510, 27622964858, 27380285635, 27137017521, 26893149196, 26648683130, 26403614779,
  26157939519, 25911652645, 25664749370, 25417312595, 25169410693, 24920862319, 24671677081, 24421834693, 24171329649, 23920171730,
  23668339842, 23415828185, 23162725869, 22908931695, 22654439475, 22399242926, 22143335603, 21886710943, 21629362260, 21371299845,
  21112499527, 20852954175, 20592656465, 20331616943, 20069809920, 19807227596, 19543880669, 19279742192, 19014861348, 18749191266,
  18482703681, 18215389575, 17947239659, 17678244425, 17408414970, 17137720370, 16866150330, 16593694295, 16320341370, 16046102852,
  15770944711, 15494855075, 15217821739, 14939866427, 14660959970, 14381036967, 14100137946, 13818236414, 13535295234, 13251340243,
  12966311256, 12680243673, 12393063073, 12104790628, 11815397519, 11524862891, 11233170803, 10940296947, 10646215810, 10350908456,
  10054351210, 9756519529, 9457389643, 9156929191, 8855134084, 8551948934, 8247341852, 7941279212, 7633725210, 7324641572,
  7013988434, 6701722148, 6387797186, 6072164097, 5754781308, 5435576815, 5114488662, 4791449641, 4466386026, 4139216891,
  3809853535, 3478197071, 3144141548, 2807555395, 2468297049, 2126203640, 1781084560, 1432715855, 1080823717, 725072785,
  365035431, 0]

private def c170_out : List Nat :=
[0, 285498213, 570394387, 854688480, 1138380452, 1421470261, 1703957866, 1985843226, 2267126300, 2547807048,
  2827885429, 3107361402, 3386234928, 3664505965, 3942174474, 4219240415, 4495703748, 4771564433, 5046822431, 5321477702,
  5595530207, 5868979907, 6141826763, 6414070735, 6685711785, 6956749874, 7227184964, 7497017016, 7766245992, 8034871854,
  8302894564, 8570314085, 8837130378, 9103343406, 9368953132, 9633959518, 9898362527, 10162162122, 10425358267, 10687950925,
  10949940059, 11211325633, 11472107611, 11732285956, 11991860633, 12250831606, 12509198840, 12766962299, 13024121948, 13280677751,
  13536629674, 13791977682, 14046721740, 14300861814, 14554397869, 14807329871, 15059657786, 15311381581, 15562501221, 15813016673,
  16062927904, 16312234881, 16560937570, 16809035938, 17056529953, 17303419582, 17549704793, 17795385553, 18040461830, 18284933593,
  18528800809, 18772063447, 19014721475, 19256774862, 19498223576, 19739067587, 19979306863, 20218941374, 20457971089, 20696395978,
  20934216010, 21171431155, 21408041383, 21644046664, 21879446968, 22114242266, 22348432527, 22582017723, 22814997824, 23047372801,
  23279142625, 23510307266, 23740866696, 23970820886, 24200169808, 24428913433, 24657051732, 24884584677, 25111512239, 25337834390,
  25563551102, 25788662347, 26013168097, 26237068324, 26460363000, 26683052097, 26905135587, 27126613442, 27347485635, 27567752138,
  27787412923, 28006467963, 28224917230, 28442760697, 28659998337, 28876630122, 29092656025, 29308076019, 29522890077, 29737098171,
  29950700275, 30163696361, 30376086403, 30587870374, 30799048247, 31009619996, 31219585594, 31428945014, 31637698230, 31845845216,
  32053385945, 32260320392, 32466648530, 32672370334, 32877485777, 33081994834, 33285897479, 33489193687, 33691883433, 33893966691,
  34095443436, 34296313643, 34496577287, 34696234343, 34895284787, 35093728594, 35291565741, 35488796203, 35685419956, 35881436976,
  36076847239, 36271650722, 36465847402, 36659437256, 36852420261, 37044796394, 37236565632, 37427727954, 37618283337, 37808231759,
  37997573198, 38186307633, 38374435042, 38561955405, 38748868700, 38935174907, 39120874006, 39305965976, 39490450797, 39674328450,
  39857598915, 40040262173, 40222318205, 40403766992, 40584608516, 40764842759, 40944469702, 41123489328, 41301901620, 41479706560,
  41656904132, 41833494319, 42009477104, 42184852472, 42359620407, 42533780893, 42707333915, 42880279458, 43052617507, 43224348048,
  43395471067, 43565986550, 43735894484, 43905194855, 44073887651, 44241972858, 44409450465, 44576320459, 44742582828, 44908237561,
  45073284647, 45237724075, 45401555834, 45564779913, 45727396303, 45889404993, 46050805974, 46211599237, 46371784772, 46531362571,
  46690332625, 46848694925, 47006449464, 47163596234, 47320135227, 47476066436, 47631389854, 47786105473, 47940213287, 48093713290,
  48246605475, 48398889836, 48550566367, 48701635063, 48852095917, 49001948925, 49151194081, 49299831380, 49447860816, 49595282385,
  49742096083, 49888301904, 50033899844, 50178889898, 50323272062, 50467046332, 50610212703, 50752771171, 50894721731, 51036064379,
  51176799110, 51316925920, 51456444805, 51595355760, 51733658780, 51871353861, 52008440997, 52144920184, 52280791416, 52416054688,
  52550709994, 52684757328, 52818196684, 52951028055, 53083251434, 53214866814, 53345874188, 53476273547, 53606064883, 53735248187,
  53863823449, 53991790659, 54119149807, 54245900881, 54372043869, 54497578758, 54622505535, 54746824185, 54870534693, 54993637045,
  55116131224, 55238017215, 55359295001, 55479964565, 55600025890, 55719478959, 55838323755, 55956560260, 56074188456, 56191208326,
  56307619853, 56423423019, 56538617807, 56653204199, 56767182178, 56880551728, 56993312832, 57105465473, 57217009635, 57327945303,
  57438272462, 57547991096, 57657101191, 57765602733, 57873495708, 57980780103, 58087455906, 58193523105, 58298981688, 58403831645,
  58508072965, 58611705639, 58714729658, 58817145014, 58918951699, 59020149707, 59120739031, 59220719666, 59320091608, 59418854852,
  59517009396, 59614555237, 59711492374, 59807820806, 59903540533, 59998651556, 60093153877, 60187047499, 60280332425, 60373008659,
  60465076206, 60556535073, 60647385266, 60737626793, 60827259662, 60916283883, 61004699465, 61092506420, 61179704760, 61266294498,
  61352275647, 61437648221, 61522412236, 61606567707, 61690114652, 61773053088, 61855383033, 61937104507, 62018217529, 62098722120,
  62178618302, 62257906096, 62336585526, 62414656615, 62492119387, 62568973867, 62645220081, 62720858055, 62795887816, 62870309391,
  62944122809, 63017328099, 63089925289, 63161914410, 63233295492, 63304068566, 63374233663, 63443790815, 63512740054, 63581081413,
  63648814925, 63715940623, 63782458541, 63848368712, 63913671171, 63978365952, 64042453089, 64105932617, 64168804570, 64231068983,
  64292725890, 64353775326, 64414217325, 64474051922, 64533279151, 64591899046, 64649911640, 64707316967, 64764115060, 64820305951,
  64875889673, 64930866257, 64985235734, 65038998134, 65092153488, 65144701824, 65196643170, 65247977554, 65298705002, 65348825540,
  65398339191, 65447245980, 65495545928, 65543239055, 65590325381, 65636804925, 65682677702, 65727943728, 65772603015, 65816655576,
  65860101420, 65902940554, 65945172985, 65986798716, 66027817748, 66068230081, 66108035711, 66147234632, 66185826836, 66223812312,
  66261191046, 66297963020, 66334128214, 66369686605, 66404638165, 66438982864, 66472720668, 66505851539, 66538375434, 66570292307,
  66601602106, 66632304777, 66662400258, 66691888484, 66720769384, 66749042882, 66776708895, 66803767334, 66830218104, 66856061103,
  66881296222, 66905923343, 66929942341, 66953353081, 66976155419, 66998349221, 67019934361, 67040910724, 67061278209, 67081036721,
  67100186175, 67118726493, 67136657606, 67153979452, 67170691978, 67186795138, 67202288892, 67217173209, 67231448065, 67245113442,
  67258169330, 67270615725, 67282452628, 67293680049, 67304298002, 67314306508, 67323705594, 67332495292, 67340675640, 67348246682,
  67355208468, 67361561053, 67367304497, 67372438864, 67376964224, 67380880652, 67384188225, 67386887027, 67388977144, 67390458667,
  67391331691, 67391596314, 67391252638, 67390300768, 67388740814, 67386572887, 67383797104, 67380413583, 67376422444, 67371823812,
  67366617813, 67360804578, 67354384238, 67347356926, 67339722777, 67331481929, 67322634521, 67313180693, 67303120588, 67292454350,
  67281182123, 67269304053, 67256820286, 67243730971, 67230036256, 67215736290, 67200831222, 67185321202, 67169206380, 67152486906,
  67135162929, 67117234599, 67098702065, 67079565475, 67059824977, 67039480718, 67018532845, 66996981503, 66974826835, 66952068984,
  66928708091, 66904744295, 66880177733, 66855008541, 66829236852, 66802862801, 66775886525, 66748308159, 66720127834, 66691345678,
  66661961816, 66631976369, 66601389454, 66570201185, 66538411674, 66506021028, 66473029351, 66439436742, 66405243294, 66370449095,
  66335054228, 66299058771, 66262462797, 66225266373, 66187469559, 66149072410, 66110074975, 66070477296, 66030279408, 65989481340,
  65948083116, 65906084752, 65863486257, 65820287633, 65776488872, 65732089958, 65687090868, 65641491570, 65595292022, 65548492173,
  65501091963, 65453091321, 65404490168, 65355288414, 65305485957, 65255082686, 65204078478, 65152473199, 65100266703, 65047458831,
  64994049411, 64940038258, 64885425175, 64830209951, 64774392359, 64717972159, 64660949095, 64603322896, 64545093274, 64486259926,
  64426822530, 64366780747, 64306134220, 64244882572, 64183025408, 64120562311, 64057492845, 63993816551, 63929532947, 63864641528,
  63799141764, 63733033100, 63666314953, 63598986714, 63531047743, 63462497370, 63393334894, 63323559580, 63253170658, 63182167320,
  63110548719, 63038313967, 62965462132, 62891992233, 62817903241, 62743194072, 62667863584, 62591910571, 62515333759, 62438131798,
  62360303253, 62281846594, 62202760183, 62123042249, 62042694226, 61961717529, 61880113917, 61797885298, 61715033014, 61631558389,
  61547462703, 61462747242, 61377413274, 61291462049, 61204894797, 61117712706, 61029916969, 60941508762, 60852489242, 60762859548,
  60672620772, 60581773963, 60490320203, 60398260611, 60305596178, 60212327849, 60118456659, 60023983599, 59928909667, 59833235984,
  59736963454, 59640092933, 59542625286, 59444561418, 59345902156, 59246648309, 59146800665, 59046359994, 58945327046, 58843702582,
  58741487343, 58638682021, 58535287288, 58431303827, 58326732301, 58221573416, 58115827795, 58009495945, 57902578418, 57795075746,
  57686988989, 57578318178, 57469063815, 57359226381, 57248806337, 57137804122, 57026220155, 56914054833, 56801308533, 56687981574,
  56574074289, 56459586990, 56344519966, 56228873485, 56112647791, 55995843071, 55878459525, 55760497330, 55641956640, 55522837586,
  55403140238, 55282864680, 55162010972, 55040579150, 54918569225, 54795981185, 54672814991, 54549070581, 54424747825, 54299846609,
  54174366792, 54048308209, 53921670666, 53794453942, 53666658307, 53538284430, 53409331909, 53279800402, 53149689449, 53018998561,
  52887727309, 52755875142, 52623441478, 52490426264, 52356828851, 52222648557, 52087884668, 51952536436, 51816603078, 51680083778,
  51542977784, 51405284206, 51267002118, 51128130556, 50988668625, 50848615282, 50707969446, 50566730104, 50424896091, 50282466538,
  50139440306, 49995816096, 49851592564, 49706768318, 49561341920, 49415312005, 49268677033, 49121435414, 48973585505, 48825125608,
  48676054103, 48526369177, 48376068959, 48225151517, 48073615059, 47921457631, 47768676906, 47615270809, 47461237122, 47306573421,
  47151277448, 46995346605, 46838778517, 46681570385, 46523719552, 46365223206, 46206078430, 46046282229, 45885831484, 45724722943,
  45562953262, 45400518978, 45237416504, 45073642134, 44909191994, 44744062208, 44578248597, 44411746819, 44244552360, 44076660522,
  43908066409, 43738764920, 43568750727, 43398018265, 43226561712, 43054375034, 42881451811, 42707785295, 42533368382, 42358193577,
  42182252953, 42005538108, 41828040107, 41649749445, 41470655898, 41290748470, 41110015272, 40928443364, 40746018564, 40562725162,
  40378545569, 40193459784, 40007443737, 39821039889, 39634246500, 39447123409, 39259697862, 39071875438, 38883654334, 38695028461,
  38506000244, 38316567824, 38126729321, 37936482834, 37745822056, 37554749438, 37363263019, 37171360818, 36979040833, 36786296518,
  36593121244, 36399522053, 36205506072, 36011052690, 35816155048, 35620829693, 35425069734, 35228877710, 35032275310, 34835226759,
  34637724913, 34439772264, 34241376239, 34042524633, 33843215016, 33643444920, 33443211867, 33242513337, 33041351885, 32839724961,
  32637624812, 32435048782, 32231999459, 32028474155, 31824480789, 31620005980, 31415030740, 31209563009, 31003599902, 30797232113,
  30590285338, 30382839860, 30174892664, 29966440695, 29757480854, 29548010000, 29338024948, 29127522469, 28916493384, 28704940278,
  28492859779, 28280248466, 28067102869, 27853419464, 27639188485, 27424412502, 27209087829, 26993210737, 26776777413, 26559777532,
  26342213649, 26124081795, 25905377911, 25686097884, 25466237534, 25245792613, 25024758801, 24803124779, 24580893015, 24358058966,
  24134618008, 23910565436, 23685896463, 23460693990, 23235026390, 23008712319, 22781761383, 22554153297, 22325882556, 22096958940,
  21867361354, 21637083999, 21406215986, 21174656114, 20942398196, 20709435949, 20475762928, 20241372570, 20006258190, 19770430077,
  19533864061, 19296553012, 19058489604, 18819684384, 18580111663, 18339763641, 18098651017, 17856746843, 17614100301, 17370664522,
  17126411239, 16881331436, 16635415823, 16388654891, 16141059738, 15892599440, 15643263702, 15393041969, 15141923347, 14889919132,
  14636995294, 14383139961, 14128340927, 13872619917, 13615947763, 13358259062, 13099594343, 12839927113, 12579220235, 12317499546,
  12054704862, 11790871582, 11525925284, 11259887142, 10992728335, 10724428010, 10454970224, 10184330671, 9912483836, 9639410784,
  9365087840, 9089490462, 8812594878, 8534368728, 8254807923, 7973857076, 7691484296, 7407655959, 7122336259, 6835486924,
  6547068088, 6257036104, 5965345444, 5671946657, 5376798170, 5079827979, 4780974128, 4480169409, 4177340096, 3872405263,
  3565276209, 3255854047, 2944032827, 2629680976, 2312656932, 1992797826, 1669913048, 1343778646, 1014120810, 680604180,
  342801128, 0]

private def c171_out : List Nat :=
[0, 281640581, 562685092, 843133518, 1122985844, 1402242055, 1680902138, 1958966077, 2236433858, 2513305467,
  2789580889, 3065260110, 3340343116, 3614829892, 3888720424, 4162014698, 4434712700, 4706814416, 4978319832, 5249228934,
  5519541708, 5789258141, 6058378218, 6326901926, 6594829252, 6862160181, 7128894700, 7395032796, 7660574456, 7925519665,
  8189868411, 8453620681, 8716776461, 8979335738, 9241298500, 9502664733, 9763434424, 10023607561, 10283184131, 10542164121,
  10800547519, 11058334312, 11315524488, 11572118034, 11828114938, 12083515187, 12338318770, 12592525674, 12846135887, 13099149398,
  13351566194, 13603386264, 13854609596, 14105236178, 14355265999, 14604699047, 14853535310, 15101774777, 15349417437, 15596463279,
  15842912291, 16088764463, 16334019783, 16578678240, 16822739823, 17066204522, 17309072326, 17551343224, 17793017205, 18034094259,
  18274574375, 18514457542, 18753743751, 18992432990, 19230525250, 19468020520, 19704918790, 19941220050, 20176924290, 20412031500,
  20646541669, 20880454788, 21113770846, 21346489834, 21578611742, 21810136559, 22041064276, 22271394883, 22501128371, 22730264729,
  22958803948, 23186746017, 23414090927, 23640838668, 23866989230, 24092542603, 24317498777, 24541857743, 24765619490, 24988784008,
  25211351288, 25433321319, 25654694091, 25875469594, 26095647818, 26315228753, 26534212388, 26752598714, 26970387720, 27187579395,
  27404173730, 27620170713, 27835570335, 28050372585, 28264577453, 28478184928, 28691194999, 28903607656, 29115422889, 29326640687,
  29537261039, 29747283934, 29956709363, 30165537314, 30373767777, 30581400741, 30788436195, 30994874129, 31200714532, 31405957394,
  31610602704, 31814650451, 32018100625, 32220953216, 32423208213, 32624865605, 32825925382, 33026387533, 33226252049, 33425518919,
  33624188132, 33822259679, 34019733549, 34216609732, 34412888218, 34608568998, 34803652061, 34998137398, 35192024999, 35385314854,
  35578006954, 35770101289, 35961597851, 36152496630, 36342797616, 36532500801, 36721606176, 36910113732, 37098023461, 37285335354,
  37472049402, 37658165598, 37843683933, 38028604399, 38212926988, 38396651693, 38579778506, 38762307420, 38944238428, 39125571522,
  39306306695, 39486443941, 39665983253, 39844924625, 40023268050, 40201013523, 40378161037, 40554710587, 40730662167, 40906015771,
  41080771395, 41254929033, 41428488681, 41601450334, 41773813987, 41945579636, 42116747278, 42287316908, 42457288522, 42626662117,
  42795437690, 42963615237, 43131194755, 43298176242, 43464559695, 43630345112, 43795532490, 43960121828, 44124113123, 44287506374,
  44450301579, 44612498737, 44774097847, 44935098908, 45095501919, 45255306879, 45414513788, 45573122645, 45731133450, 45888546203,
  46045360904, 46201577554, 46357196152, 46512216699, 46666639196, 46820463644, 46973690043, 47126318394, 47278348698, 47429780956,
  47580615169, 47730851338, 47880489465, 48029529551, 48177971597, 48325815604, 48473061574, 48619709508, 48765759408, 48911211275,
  49056065110, 49200320915, 49343978690, 49487038437, 49629500157, 49771363851, 49912629519, 50053297163, 50193366783, 50332838379,
  50471711951, 50609987500, 50747665025, 50884744526, 51021226002, 51157109452, 51292394874, 51427082267, 51561171629, 51694662957,
  51827556249, 51959851501, 52091548709, 52222647869, 52353148977, 52483052027, 52612357012, 52741063927, 52869172763, 52996683513,
  53123596168, 53249910718, 53375627153, 53500745461, 53625265631, 53749187650, 53872511505, 53995237183, 54117364670, 54238893952,
  54359825014, 54480157841, 54599892418, 54719028729, 54837566759, 54955506493, 55072847915, 55189591009, 55305735760, 55421282152,
  55536230169, 55650579796, 55764331017, 55877483818, 55990038183, 56101994098, 56213351548, 56324110519, 56434270998, 56543832971,
  56652796425, 56761161347, 56868927725, 56976095548, 57082664804, 57188635482, 57294007572, 57398781065, 57502955951, 57606532221,
  57709509868, 57811888884, 57913669263, 58014850998, 58115434084, 58215418516, 58314804289, 58413591400, 58511779847, 58609369627,
  58706360739, 58802753182, 58898546957, 58993742064, 59088338504, 59182336280, 59275735395, 59368535853, 59460737658, 59552340815,
  59643345331, 59733751212, 59823558465, 59912767099, 60001377123, 60089388546, 60176801379, 60263615633, 60349831320, 60435448453,
  60520467045, 60604887110, 60688708663, 60771931719, 60854556294, 60936582405, 61018010069, 61098839304, 61179070130, 61258702565,
  61337736629, 61416172343, 61494009728, 61571248805, 61647889597, 61723932126, 61799376415, 61874222489, 61948470372, 62022120088,
  62095171663, 62167625122, 62239480492, 62310737799, 62381397069, 62451458330, 62520921609, 62589786934, 62658054333, 62725723833,
  62792795463, 62859269252, 62925145228, 62990423419, 63055103854, 63119186562, 63182671571, 63245558909, 63307848605, 63369540686,
  63430635181, 63491132117, 63551031522, 63610333422, 63669037844, 63727144815, 63784654360, 63841566504, 63897881271, 63953598686,
  64008718772, 64063241551, 64117167044, 64170495273, 64223226257, 64275360015, 64326896565, 64377835924, 64428178107, 64477923128,
  64527071000, 64575621734, 64623575341, 64670931829, 64717691204, 64763853472, 64809418636, 64854386698, 64898757657, 64942531510,
  64985708253, 65028287878, 65070270376, 65111655736, 65152443943, 65192634980, 65232228827, 65271225461, 65309624857, 65347426985,
  65384631814, 65421239307, 65457249426, 65492662127, 65527477363, 65561695084, 65595315233, 65628337752, 65660762575, 65692589634,
  65723818854, 65754450155, 65784483453, 65813918655, 65842755665, 65870994379, 65898634685, 65925676466, 65952119596, 65977963941,
  66003209359, 66027855697, 66051902812, 66075350569, 66098198843, 66120447519, 66142096494, 66163145672, 66183594966, 66203444297,
  66222693593, 66241342789, 66259391828, 66276840661, 66293689245, 66309937544, 66325585529, 66340633178, 66355080474, 66368927408,
  66382173977, 66394820182, 66406866032, 66418311541, 66429156729, 66439401620, 66449046244, 66458090637, 66466534841, 66474378902,
  66481622872, 66488266805, 66494310762, 66499754808, 66504599011, 66508843443, 66512488181, 66515533305, 66517978899, 66519825050,
  66521071849, 66521719389, 66521767768, 66521217086, 66520067446, 66518318955, 66515971721, 66513025854, 66509481468, 66505338681,
  66500597611, 66495258377, 66489321101, 66482785906, 66475652917, 66467922261, 66459594065, 66450668459, 66441145572, 66431025536,
  66420308482, 66408994543, 66397083852, 66384576543, 66371472750, 66357772606, 66343476246, 66328583803, 66313095412, 66297011205,
  66280331315, 66263055875, 66245185016, 66226718868, 66207657561, 66188001223, 66167749981, 66146903961, 66125463287, 66103428080,
  66080798461, 66057574549, 66033756459, 66009344309, 65984338218, 65958738303, 65932544678, 65905757454, 65878376737, 65850402631,
  65821835235, 65792674645, 65762920955, 65732574255, 65701634630, 65670102161, 65637976923, 65605258987, 65571948417, 65538045274,
  65503549612, 65468461480, 65432780921, 65396507971, 65359642661, 65322185015, 65284135051, 65245492779, 65206258205, 65166431328,
  65126012138, 65085000619, 65043396746, 65001200485, 64958411795, 64915030626, 64871056919, 64826490605, 64781331606, 64735579835,
  64689235195, 64642297577, 64594766863, 64546642925, 64497925623, 64448614805, 64398710308, 64348211956, 64297119561, 64245432922,
  64193151824, 64140276040, 64086805327, 64032739428, 63978078072, 63922820971, 63866967822, 63810518305, 63753472084, 63695828804,
  63637588093, 63578749559, 63519312792, 63459277361, 63398642814, 63337408678, 63275574458, 63213139635, 63150103665, 63086465980,
  63022225984, 62957383054, 62891936539, 62825885756, 62759229992, 62691968501, 62624100501, 62555625174, 62486541663, 62416849069,
  62346546450, 62275632817, 62204107132, 62131968303, 62059215181, 61985846553, 61911861139, 61837257583, 61762034446, 61686190195,
  61609723190, 61532631659, 61454916998, 61376580582, 61297623769, 61218048259, 61137855902, 61057047984, 60975625773, 60893590495,
  60810943382, 60727685648, 60643818489, 60559343083, 60474260565, 60388572076, 60302278740, 60215381663, 60127881932, 60039780590,
  59951078636, 59861777102, 59771877057, 59681379444, 59590285159, 59498595190, 59406310479, 59313431978, 59219960759, 59125897679,
  59031243548, 58935999187, 58840165454, 58743743132, 58646732985, 58549135757, 58450952174, 58352182943, 58252828782, 58152890389,
  58052368413, 57951263484, 57849576244, 57747307314, 57644457359, 57541026961, 57437016588, 57332426752, 57227257944, 57121511184,
  57015186466, 56908284253, 56800804988, 56692749094, 56584116973, 56474909006, 56365125554, 56254766957, 56143833498, 56032325474,
  55920243162, 55807586815, 55694356667, 55580552927, 55466175748, 55351225296, 55235701715, 55119605126, 55002935627, 54885693255,
  54767878062, 54649490076, 54530529302, 54410995720, 54290889287, 54170209934, 54048957567, 53927132027, 53804733171, 53681760829,
  53558214806, 53434094880, 53309400802, 53184132811, 53058291542, 52931876567, 52804887517, 52677323906, 52549185219, 52420471001,
  52291180677, 52161313640, 52030869808, 51899848509, 51768249038, 51636070656, 51503312593, 51369974044, 51236054169, 51101552194,
  50966467208, 50830798263, 50694544374, 50557704625, 50420277953, 50282263256, 50143659502, 50004465506, 49864680379, 49724302962,
  49583331939, 49441765947, 49299603578, 49156843376, 49013483959, 48869523771, 48724961206, 48579794606, 48434022258, 48287642526,
  48140653583, 47993053545, 47844840467, 47696012542, 47546567804, 47396503915, 47245818788, 47094510193, 46942575697, 46790013031,
  46636819588, 46482992983, 46328530409, 46173429201, 46017686540, 45861299502, 45704265086, 45546580167, 45388241489, 45229245704,
  45069589346, 44909268825, 44748280433, 44586620294, 44424284532, 44261268970, 44097569267, 43933180912, 43768099210, 43602319271,
  43435836000, 43268644077, 43100737946, 42932111794, 42762759600, 42592674956, 42421851131, 42250281038, 42077957202, 41904871717,
  41731016207, 41556381764, 41380958913, 41204737467, 41027706468, 40849854072, 40671167388, 40491632291, 40311233138, 40129952415,
  39947770212, 39764662571, 39581168861, 39397287350, 39213016298, 39028415544, 38843512333, 38658212245, 38472513477, 38286409940,
  38099904060, 37912993977, 37725677810, 37537953660, 37349815218, 37161264936, 36972300854, 36782920989, 36593123340, 36402901362,
  36212248424, 36021171570, 35829677926, 35637746880, 35445371574, 35252568556, 35059330933, 34865661245, 34671581182, 34477054968,
  34282075459, 34086645147, 33890771459, 33694442190, 33497654910, 33300407150, 33102696434, 32904520241, 32705881125, 32506776538,
  32307198726, 32107145033, 31906618047, 31705615079, 31504144050, 31302191577, 31099738674, 30896793279, 30693352509, 30489507056,
  30285082617, 30080159476, 29874734617, 29668804984, 29462367480, 29255418963, 29047956248, 28839976106, 28631469358, 28422438588,
  28212880425, 28002791449, 27792168188, 27581007119, 27369298477, 27157044830, 26944242493, 26730887737, 26516976750, 26302499205,
  26087457658, 25871848141, 25655666593, 25438908902, 25221570888, 25003648304, 24785136829, 24566025143, 24346315715, 24126004002,
  23905085381, 23683555146, 23461408510, 23238728374, 23015583111, 22791791376, 22567362777, 22342277028, 22116528623, 21890127343,
  21663052094, 21435297076, 21206951399, 20977913864, 20748178283, 20517738373, 20286587689, 20054719668, 19822127624, 19588821848,
  19354778168, 19119989455, 18884448384, 18648165501, 18411115117, 18173289432, 17934699144, 17695317306, 17455193101, 17214279658,
  16972548712, 16729991245, 16486597968, 16242359373, 15997286557, 15751348595, 15504535193, 15256835797, 15008239511, 14758757632,
  14508356130, 14257023133, 14004746436, 13751547763, 13497397945, 13242231581, 12986089199, 12728944306, 12470759765, 12211561413,
  11951289065, 11689978121, 11427554159, 11164038353, 10899401883, 10633623894, 10366688445, 10098571228, 9829246730, 9558696015,
  9286895408, 9013820366, 8739447119, 8463743306, 8186704838, 7908276327, 7628425883, 7347119882, 7064322518, 6779995519,
  6494099020, 6206589373, 5917421050, 5626544599, 5333918448, 5039470594, 4743139079, 4444856697, 4144549720, 3842137224,
  3537530506, 3230630681, 2921331797, 2609502283, 2295000576, 1977663806, 1657301365, 1333689299, 1006553800, 675559507,
  340278792, 0]

private def c172_out : List Nat :=
[0, 281209728, 561824873, 841845415, 1121271334, 1400102611, 1678339227, 1955981163, 2233028399, 2509480916,
  2785338696, 3060601719, 3335269967, 3609343421, 3882822062, 4155705871, 4427994831, 4699688922, 4970788127, 5241292427,
  5511201804, 5780516240, 6049235717, 6317360217, 6584889722, 6851824215, 7118163678, 7383908093, 7649057443, 7913611711,
  8177570880, 8440934932, 8703703850, 8965877618, 9227456218, 9488439634, 9748827849, 10008620847, 10267818611, 10526421124,
  10784428371, 11041840335, 11298657000, 11554878350, 11810504369, 12065535042, 12319970352, 12573810284, 12827054823, 13079703953,
  13331757659, 13583215925, 13834078737, 14084346079, 14334017937, 14583094295, 14831575139, 15079460455, 15326750227, 15573444441,
  15819543083, 16065046139, 16309953594, 16554265434, 16797981646, 17041102215, 17283627127, 17525556369, 17766889927, 18007627788,
  18247769937, 18487316362, 18726267049, 18964621985, 19202381156, 19439544550, 19676112153, 19912083952, 20147459935, 20382240088,
  20616424399, 20850012854, 21083005441, 21315402148, 21547202961, 21778407868, 22009016857, 22239029915, 22468447029, 22697268187,
  22925493376, 23153122584, 23380155798, 23606593006, 23832434196, 24057679355, 24282328470, 24506381529, 24729838520, 24952699430,
  25174964246, 25396632956, 25617705548, 25838182009, 26058062326, 26277346486, 26496034477, 26714126287, 26931621902, 27148521311,
  27364824500, 27580531456, 27795642167, 28010156621, 28224074804, 28437396704, 28650122308, 28862251603, 29073784576, 29284721215,
  29495061506, 29704805437, 29913952996, 30122504169, 30330458944, 30537817308, 30744579248, 30950744752, 31156313807, 31361286400,
  31565662519, 31769442151, 31972625284, 32175211905, 32377202002, 32578595562, 32779392573, 32979593022, 33179196898, 33378204188,
  33576614880, 33774428962, 33971646422, 34168267248, 34364291428, 34559718951, 34754549805, 34948783979, 35142421461, 35335462239,
  35527906303, 35719753641, 35911004242, 36101658096, 36291715192, 36481175519, 36670039066, 36858305823, 37045975780, 37233048927,
  37419525254, 37605404751, 37790687408, 37975373215, 38159462164, 38342954245, 38525849449, 38708147767, 38889849190, 39070953710,
  39251461318, 39431372006, 39610685766, 39789402591, 39967522472, 40145045402, 40321971373, 40498300379, 40674032412, 40849167466,
  41023705534, 41197646609, 41370990686, 41543737758, 41715887819, 41887440864, 42058396888, 42228755885, 42398517850, 42567682778,
  42736250664, 42904221504, 43071595294, 43238372030, 43404551707, 43570134322, 43735119872, 43899508353, 44063299762, 44226494096,
  44389091352, 44551091527, 44712494619, 44873300626, 45033509546, 45193121376, 45352136115, 45510553761, 45668374313, 45825597769,
  45982224128, 46138253389, 46293685551, 46448520613, 46602758575, 46756399435, 46909443194, 47061889850, 47213739404, 47364991855,
  47515647203, 47665705448, 47815166590, 47964030628, 48112297563, 48259967395, 48407040123, 48553515748, 48699394270, 48844675688,
  48989360003, 49133447214, 49276937322, 49419830326, 49562126225, 49703825019, 49844926708, 49985431290, 50125338765, 50264649132,
  50403362389, 50541478535, 50678997567, 50815919484, 50952244284, 51087971964, 51223102521, 51357635952, 51491572252, 51624911418,
  51757653446, 51889798330, 52021346064, 52152296643, 52282650060, 52412406308, 52541565379, 52670127264, 52798091954, 52925459439,
  53052229708, 53178402749, 53303978550, 53428957098, 53553338380, 53677122381, 53800309086, 53922898481, 54044890550, 54166285277,
  54287082646, 54407282641, 54526885246, 54645890444, 54764298218, 54882108551, 54999321427, 55115936828, 55231954738, 55347375141,
  55462198019, 55576423356, 55690051136, 55803081343, 55915513961, 56027348974, 56138586367, 56249226126, 56359268235, 56468712681,
  56577559449, 56685808526, 56793459900, 56900513558, 57006969488, 57112827678, 57218088118, 57322750797, 57426815705, 57530282834,
  57633152174, 57735423718, 57837097458, 57938173388, 58038651502, 58138531794, 58237814259, 58336498894, 58434585695, 58532074660,
  58628965786, 58725259073, 58820954520, 58916052127, 59010551895, 59104453826, 59197757923, 59290464188, 59382572626, 59474083241,
  59564996039, 59655311026, 59745028209, 59834147596, 59922669195, 60010593015, 60097919066, 60184647359, 60270777905, 60356310716,
  60441245804, 60525583183, 60609322867, 60692464871, 60775009210, 60856955901, 60938304959, 61019056403, 61099210250, 61178766519,
  61257725228, 61336086398, 61413850049, 61491016201, 61567584876, 61643556096, 61718929883, 61793706260, 61867885251, 61941466879,
  62014451168, 62086838143, 62158627830, 62229820253, 62300415438, 62370413412, 62439814200, 62508617829, 62576824326, 62644433717,
  62711446030, 62777861291, 62843679527, 62908900766, 62973525035, 63037552361, 63100982770, 63163816290, 63226052947, 63287692768,
  63348735779, 63409182006, 63469031474, 63528284208, 63586940234, 63644999575, 63702462255, 63759328298, 63815597726, 63871270560,
  63926346822, 63980826532, 64034709709, 64087996371, 64140686536, 64192780221, 64244277440, 64295178208, 64345482538, 64395190441,
  64444301927, 64492817005, 64540735682, 64588057963, 64634783853, 64680913353, 64726446463, 64771383182, 64815723505, 64859467427,
  64902614939, 64945166031, 64987120690, 65028478900, 65069240643, 65109405898, 65148974641, 65187946845, 65226322479, 65264101511,
  65301283904, 65337869617, 65373858606, 65409250823, 65444046216, 65478244729, 65511846301, 65544850867, 65577258357, 65609068695,
  65640281800, 65670897587, 65700915963, 65730336831, 65759160085, 65787385614, 65815013300, 65842043016, 65868474627, 65894307991,
  65919542954, 65944179373, 65968217113, 65991656047, 66014496060, 66036737047, 66058378913, 66079421569, 66099864935, 66119708938,
  66138953512, 66157598599, 66175644148, 66193090116, 66209936465, 66226183164, 66241830190, 66256877526, 66271325160, 66285173087,
  66298421308, 66311069830, 66323118665, 66334567831, 66345417351, 66355667253, 66365317571, 66374368345, 66382819620, 66390671445,
  66397923874, 66404576965, 66410630780, 66416085386, 66420940853, 66425197256, 66428854673, 66431913185, 66434372878, 66436233840,
  66437496163, 66438159943, 66438225277, 66437692266, 66436561014, 66434831628, 66432504216, 66429578889, 66426055763, 66421934953,
  66417216577, 66411900754, 66405987605, 66399477252, 66392369820, 66384665435, 66376364223, 66367466312, 66357971830, 66347880907,
  66337193674, 66325910261, 66314030800, 66301555422, 66288484258, 66274817441, 66260555102, 66245697372, 66230244383, 66214196265,
  66197553148, 66180315161, 66162482432, 66144055088, 66125033256, 66105417060, 66085206624, 66064402069, 66043003515, 66021011081,
  65998424882, 65975245033, 65951471648, 65927104845, 65902144739, 65876591441, 65850445060, 65823705700, 65796373463, 65768448447,
  65739930745, 65710820449, 65681117647, 65650822423, 65619934855, 65588455016, 65556382975, 65523718796, 65490462537, 65456614250,
  65422173983, 65387141776, 65351517665, 65315301678, 65278493838, 65241094162, 65203102658, 65164519331, 65125344178, 65085577188,
  65045218344, 65004267619, 64962724978, 64920590379, 64877863771, 64834545093, 64790634276, 64746131241, 64701035900, 64655348154,
  64609067895, 64562195003, 64514729349, 64466670793, 64418019183, 64368774355, 64318936133, 64268504328, 64217478739, 64165859151,
  64113645336, 64060837052, 64007434041, 63953436032, 63898842738, 63843653856, 63787869067, 63731488035, 63674510405, 63616935806,
  63558763847, 63499994118, 63440626189, 63380659610, 63320093909, 63258928591, 63197163139, 63134797011, 63071829640, 63008260433,
  62944088768, 62879313996, 62813935437, 62747952380, 62681364081, 62614169762, 62546368607, 62477959762, 62408942331, 62339315377,
  62269077914, 62198228908, 62126767272, 62054691860, 61982001466, 61908694814, 61834770555, 61760227256, 61685063391, 61609277326,
  61532867298, 61455834691, 61378180869, 61299907180, 61221015310, 61141507095, 61061383811, 60980646716, 60899297025, 60817335961,
  60734764729, 60651584514, 60567796486, 60483401769, 60398401497, 60312796784, 60226588727, 60139778405, 60052366852, 59964355059,
  59875744050, 59786534886, 59696728502, 59606325787, 59515327722, 59423735241, 59331549288, 59238770927, 59145401009, 59051440337,
  58956889725, 58861750026, 58766022015, 58669706450, 58572804070, 58475315595, 58377241727, 58278583177, 58179340638, 58079514755,
  57979106152, 57878115465, 57776543312, 57674390351, 57571657160, 57468344204, 57364451989, 57259981004, 57154932260, 57049305750,
  56943101934, 56836321252, 56728964123, 56621030945, 56512522096, 56403437934, 56293778795, 56183544961, 56072736726, 55961354364,
  55849398126, 55736868243, 55623764922, 55510088315, 55395838585, 55281015875, 55165620304, 55049651969, 54933110906, 54815997166,
  54698310776, 54580051740, 54461220037, 54341815623, 54221838429, 54101288362, 53980165262, 53858468986, 53736199364, 53613356201,
  53489939276, 53365948341, 53241383632, 53116245780, 52990534359, 52864249001, 52737389222, 52609954509, 52481944409, 52353358349,
  52224195725, 52094456456, 51964139871, 51833245269, 51701771915, 51569719042, 51437085848, 51303871498, 51170075221, 51035696110,
  50900733222, 50765185578, 50629052264, 50492332222, 50355024357, 50217127641, 50078640895, 49939563233, 49799893503, 49659630394,
  49518772550, 49377318570, 49235267005, 49092616479, 48949365445, 48805512304, 48661055406, 48515993046, 48370323596, 48224045239,
  48077156099, 47929654240, 47781537865, 47632805017, 47483453369, 47333480845, 47182885226, 47031664090, 46879815179, 46727335899,
  46574223877, 46420476320, 46266090576, 46111063839, 45955393200, 45799075672, 45642108146, 45484487382, 45326210048, 45167272695,
  45007671751, 44847403526, 44686464164, 44524849807, 44362556298, 44199579319, 44035914380, 43871556811, 43706501745, 43540744113,
  43374278620, 43207099739, 43039201686, 42870578469, 42701223714, 42531130722, 42360292443, 42188701439, 42016349845, 41843229326,
  41669331020, 41494645501, 41319162633, 41142871516, 40965760367, 40787816361, 40609025448, 40429372066, 40248838795, 40067405830,
  39885049343, 39702308491, 39519181569, 39335666846, 39151762582, 38967528616, 38782992194, 38598058895, 38412726916, 38226990168,
  38040851076, 37854307781, 37667358403, 37480001041, 37292229388, 37104045895, 36915448601, 36726435525, 36537004665, 36347149475,
  36156863326, 35966153260, 35775026404, 35583462147, 35391453630, 35199017401, 35006146567, 34812843668, 34619130394, 34424970969,
  34230358248, 34035294724, 33839787824, 33643825344, 33447404853, 33250523882, 33053179954, 32855370549, 32657098222, 32458360424,
  32259149401, 32059462497, 31859302300, 31658666121, 31457561880, 31255976196, 31053890081, 30851311475, 30648237494, 30444758830,
  30240701180, 30036144827, 29831086757, 29625523913, 29419453198, 29212871470, 29005775544, 28798162190, 28590022231, 28381358250,
  28172166876, 27962444688, 27752188216, 27541393936, 27330052083, 27118165225, 26905729677, 26692741710, 26479197512, 26265086756,
  26050411998, 25835169269, 25619354510, 25402963608, 25185992383, 24968436587, 24750291900, 24531547003, 24312204364, 24092259440,
  23871707607, 23650544160, 23428764312, 23206450965, 22983672490, 22760247544, 22536185733, 22311466773, 22086085157, 21860050666,
  21633342206, 21405953977, 21177975089, 20949304342, 20719935550, 20489862428, 20259078532, 20027577299, 19795352044, 19562413056,
  19328736165, 19094314241, 18859139959, 18623223865, 18386540269, 18149081372, 17910857873, 17671842824, 17432085407, 17191538753,
  16950174595, 16707983917, 16464957429, 16221085622, 15976379594, 15730808421, 15484361808, 15237029200, 14988799703, 14739684613,
  14489649900, 14238683692, 13986773784, 13733941900, 13480158871, 13225359296, 12969583703, 12712805598, 12454987846, 12196156282,
  11936250723, 11675306568, 11413249395, 11150100378, 10885830696, 10620419496, 10353850836, 10086100408, 9817142698, 9546958772,
  9275524954, 9002816701, 8728810242, 8453473218, 8176801539, 7898739817, 7619256162, 7338316950, 7055886375, 6771926165,
  6486396455, 6199253597, 5910452063, 5619942401, 5327683039, 5033601974, 4737637248, 4439721654, 4139781466, 3837735758,
  3533495829, 3226962793, 2918030698, 2606567972, 2292433054, 1975463073, 1655467421, 1332222144, 1005453433, 674825929,
  339912003, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 941 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 811 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117394515 118304550 1000000 tailC_130_1024 811 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 729067850001 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    729067850001 * 910035 ^ 250 ≤ 43 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 43 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 941, (runPrimalTours 941 130 1024 250 (gsInitList180 941)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 941) (b := 130) (epsP := 1024) (s_sub_b := 811) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117394515) (bp := 118304550) (p := 910035) (q := 1000000)
    (D := 1000000000) (A := 729067850001) (B := 43) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 941 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 772) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 941 170 44000 14 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 771) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 941 171 44000 8 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 770) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 941 172 44000 1 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 769) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 941 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 941 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 280035791 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 941 W14_D_FIN W14_EPS_172 (runCone 941 w14OuterCone c172_out) = 280035791 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 280035791 D24 (42121157 * 42121157) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 941 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 941 941 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 941 941 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 941, (gsSchedUQ24_180 941 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 941 w14OuterStages = (runPrimalTours 941 172 W14_EPS_172 1 (runPrimalTours 941 171 W14_EPS_172 8 (runPrimalTours 941 170 W14_EPS_172 14 (runPrimalTours 941 169 W14_EPS_172 3 (runPrimalTours 941 130 W14_EPS_PRE 250 (gsInitList180 941)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 941 w14OuterStages = (runPrimalTours 941 172 44000 1 (runPrimalTours 941 171 44000 8 (runPrimalTours 941 170 44000 14 (runPrimalTours 941 169 44000 3 (runPrimalTours 941 130 1024 250 (gsInitList180 941)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 941, (runPrimalTours 941 169 44000 3 (runPrimalTours 941 130 1024 250 (gsInitList180 941))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 941, (runPrimalTours 941 170 44000 14 (runPrimalTours 941 169 44000 3 (runPrimalTours 941 130 1024 250 (gsInitList180 941)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 14 h1 r hr
  have h3 : ∀ r ≤ 941, (runPrimalTours 941 171 44000 8 (runPrimalTours 941 170 44000 14 (runPrimalTours 941 169 44000 3 (runPrimalTours 941 130 1024 250 (gsInitList180 941))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 941 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 941) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 941) (le_refl 941)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 941) (le_refl 941)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 280035791 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 941 W14_D_FIN W14_EPS_172
            (runCone 941 w14OuterCone (gsSchedUQ24_180 941 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 941 W14_D_FIN W14_EPS_172 (runCone 941 w14OuterCone c172_out) := hmono_n
      _ = 280035791 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((280035791 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((42121157 * 42121157 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
