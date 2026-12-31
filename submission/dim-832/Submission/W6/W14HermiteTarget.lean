import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 832` Hermite Multiplier (`gamma = 15827473 / 10000 = 1582.747300`)

Certifies the complete Wave-16 outer schedule (`130x200 -> 169x3 -> 170x13 -> 171x3 -> 172x7` + 3-sweep `172`-cone [514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `247192563` (`gamma_exact = 1582.739451 <= 1582.747300`).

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
def W14_GAMMA_NUM : Nat := 15827473
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 200 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 13 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 7 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨514, 172, W14_EPS_172⟩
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
[0, 2099012928, 4192974080, 6281883456, 8365741056, 10444546880, 12518300928, 14587003200, 16650653696, 18709252416,
  20762799360, 22811294528, 24854737920, 26893129536, 28926469376, 30954757440, 32977993728, 34996178240, 37009310976, 39017391936,
  41020421120, 43018398528, 45011324160, 46999198016, 48982020096, 50959790400, 52932508928, 54900175680, 56862790656, 58820353856,
  60772865280, 62720324928, 64662732800, 66600088896, 68532393216, 70459645760, 72381846528, 74298995520, 76211092736, 78118138176,
  80020131840, 81917073728, 83808963840, 85695802176, 87577588736, 89454323520, 91326006528, 93192637760, 95054217216, 96910744896,
  98762220800, 100608644928, 102450017280, 104286337856, 106117606656, 107943823680, 109764988928, 111581102400, 113392164096, 115198174016,
  116999132160, 118795038528, 120585893120, 122371695936, 124152446976, 125928146240, 127698793728, 129464389440, 131224933376, 132980425536,
  134730865920, 136476254528, 138216591360, 139951876416, 141682109696, 143407291200, 145127420928, 146842498880, 148552525056, 150257499456,
  151957422080, 153652292928, 155342112000, 157026879296, 158706594816, 160381258560, 162050870528, 163715430720, 165374939136, 167029395776,
  168678800640, 170323153728, 171962455040, 173596704576, 175225902336, 176850048320, 178469142528, 180083184960, 181692175616, 183296114496,
  184895001600, 186488836928, 188077620480, 189661352256, 191240032256, 192813660480, 194382236928, 195945761600, 197504234496, 199057655616,
  200606024960, 202149342528, 203687608320, 205220822336, 206748984576, 208272095040, 209790153728, 211303160640, 212811115776, 214314019136,
  215811870720, 217304670528, 218792418560, 220275114816, 221752759296, 223225352000, 224692892928, 226155382080, 227612819456, 229065205056,
  230512538880, 231954820928, 233392051200, 234824229696, 236251356416, 237673431360, 239090454528, 240502425920, 241909345536, 243311213376,
  244708029440, 246099793728, 247486506240, 248868166976, 250244775936, 251616333120, 252982838528, 254344292160, 255700694016, 257052044096,
  258398342400, 259739588928, 261075783680, 262406926656, 263733017856, 265054057280, 266370044928, 267680980800, 268986864896, 270287697216,
  271583477760, 272874206528, 274159883520, 275440508736, 276716082176, 277986603840, 279252073728, 280512491840, 281767858176, 283018172736,
  284263435520, 285503646528, 286738805760, 287968913216, 289193968896, 290413972800, 291628924928, 292838825280, 294043673856, 295243470656,
  296438215680, 297627908928, 298812550400, 299992140096, 301166678016, 302336164160, 303500598528, 304659981120, 305814311936, 306963590976,
  308107818240, 309246993728, 310381117440, 311510189376, 312634209536, 313753177920, 314867094528, 315975959360, 317079772416, 318178533696,
  319272243200, 320360900928, 321444506880, 322523061056, 323596563456, 324665014080, 325728412928, 326786760000, 327840055296, 328888298816,
  329931490560, 330969630528, 332002718720, 333030755136, 334053739776, 335071672640, 336084553728, 337092383040, 338095160576, 339092886336,
  340085560320, 341073182528, 342055752960, 343033271616, 344005738496, 344973153600, 345935516928, 346892828480, 347845088256, 348792296256,
  349734452480, 350671556928, 351603609600, 352530610496, 353452559616, 354369456960, 355281302528, 356188096320, 357089838336, 357986528576,
  358878167040, 359764753728, 360646288640, 361522771776, 362394203136, 363260582720, 364121910528, 364978186560, 365829410816, 366675583296,
  367516704000, 368352772928, 369183790080, 370009755456, 370830669056, 371646530880, 372457340928, 373263099200, 374063805696, 374859460416,
  375650063360, 376435614528, 377216113920, 377991561536, 378761957376, 379527301440, 380287593728, 381042834240, 381793022976, 382538159936,
  383278245120, 384013278528, 384743260160, 385468190016, 386188068096, 386902894400, 387612668928, 388317391680, 389017062656, 389711681856,
  390401249280, 391085764928, 391765228800, 392439640896, 393109001216, 393773309760, 394432566528, 395086771520, 395735924736, 396380026176,
  397019075840, 397653073728, 398282019840, 398905914176, 399524756736, 400138547520, 400747286528, 401350973760, 401949609216, 402543192896,
  403131724800, 403715204928, 404293633280, 404867009856, 405435334656, 405998607680, 406556828928, 407109998400, 407658116096, 408201182016,
  408739196160, 409272158528, 409800069120, 410322927936, 410840734976, 411353490240, 411861193728, 412363845440, 412861445376, 413353993536,
  413841489920, 414323934528, 414801327360, 415273668416, 415740957696, 416203195200, 416660380928, 417112514880, 417559597056, 418001627456,
  418438606080, 418870532928, 419297408000, 419719231296, 420136002816, 420547722560, 420954390528, 421356006720, 421752571136, 422144083776,
  422530544640, 422911953728, 423288311040, 423659616576, 424025870336, 424387072320, 424743222528, 425094320960, 425440367616, 425781362496,
  426117305600, 426448196928, 426774036480, 427094824256, 427410560256, 427721244480, 428026876928, 428327457600, 428622986496, 428913463616,
  429198888960, 429479262528, 429754584320, 430024854336, 430290072576, 430550239040, 430805353728, 431055416640, 431300427776, 431540387136,
  431775294720, 432005150528, 432229954560, 432449706816, 432664407296, 432874056000, 433078652928, 433278198080, 433472691456, 433662133056,
  433846522880, 434025860928, 434200147200, 434369381696, 434533564416, 434692695360, 434846774528, 434995801920, 435139777536, 435278701376,
  435412573440, 435541393728, 435665162240, 435783878976, 435897543936, 436006157120, 436109718528, 436208228160, 436301686016, 436390092096,
  436473446400, 436551748928, 436624999680, 436693198656, 436756345856, 436814441280, 436867484928, 436915476800, 436958416896, 436996305216,
  437029141760, 437056926528, 437079659520, 437097340736, 437109970176, 437117547840, 437120073728, 437117547840, 437109970176, 437097340736,
  437079659520, 437056926528, 437029141760, 436996305216, 436958416896, 436915476800, 436867484928, 436814441280, 436756345856, 436693198656,
  436624999680, 436551748928, 436473446400, 436390092096, 436301686016, 436208228160, 436109718528, 436006157120, 435897543936, 435783878976,
  435665162240, 435541393728, 435412573440, 435278701376, 435139777536, 434995801920, 434846774528, 434692695360, 434533564416, 434369381696,
  434200147200, 434025860928, 433846522880, 433662133056, 433472691456, 433278198080, 433078652928, 432874056000, 432664407296, 432449706816,
  432229954560, 432005150528, 431775294720, 431540387136, 431300427776, 431055416640, 430805353728, 430550239040, 430290072576, 430024854336,
  429754584320, 429479262528, 429198888960, 428913463616, 428622986496, 428327457600, 428026876928, 427721244480, 427410560256, 427094824256,
  426774036480, 426448196928, 426117305600, 425781362496, 425440367616, 425094320960, 424743222528, 424387072320, 424025870336, 423659616576,
  423288311040, 422911953728, 422530544640, 422144083776, 421752571136, 421356006720, 420954390528, 420547722560, 420136002816, 419719231296,
  419297408000, 418870532928, 418438606080, 418001627456, 417559597056, 417112514880, 416660380928, 416203195200, 415740957696, 415273668416,
  414801327360, 414323934528, 413841489920, 413353993536, 412861445376, 412363845440, 411861193728, 411353490240, 410840734976, 410322927936,
  409800069120, 409272158528, 408739196160, 408201182016, 407658116096, 407109998400, 406556828928, 405998607680, 405435334656, 404867009856,
  404293633280, 403715204928, 403131724800, 402543192896, 401949609216, 401350973760, 400747286528, 400138547520, 399524756736, 398905914176,
  398282019840, 397653073728, 397019075840, 396380026176, 395735924736, 395086771520, 394432566528, 393773309760, 393109001216, 392439640896,
  391765228800, 391085764928, 390401249280, 389711681856, 389017062656, 388317391680, 387612668928, 386902894400, 386188068096, 385468190016,
  384743260160, 384013278528, 383278245120, 382538159936, 381793022976, 381042834240, 380287593728, 379527301440, 378761957376, 377991561536,
  377216113920, 376435614528, 375650063360, 374859460416, 374063805696, 373263099200, 372457340928, 371646530880, 370830669056, 370009755456,
  369183790080, 368352772928, 367516704000, 366675583296, 365829410816, 364978186560, 364121910528, 363260582720, 362394203136, 361522771776,
  360646288640, 359764753728, 358878167040, 357986528576, 357089838336, 356188096320, 355281302528, 354369456960, 353452559616, 352530610496,
  351603609600, 350671556928, 349734452480, 348792296256, 347845088256, 346892828480, 345935516928, 344973153600, 344005738496, 343033271616,
  342055752960, 341073182528, 340085560320, 339092886336, 338095160576, 337092383040, 336084553728, 335071672640, 334053739776, 333030755136,
  332002718720, 330969630528, 329931490560, 328888298816, 327840055296, 326786760000, 325728412928, 324665014080, 323596563456, 322523061056,
  321444506880, 320360900928, 319272243200, 318178533696, 317079772416, 315975959360, 314867094528, 313753177920, 312634209536, 311510189376,
  310381117440, 309246993728, 308107818240, 306963590976, 305814311936, 304659981120, 303500598528, 302336164160, 301166678016, 299992140096,
  298812550400, 297627908928, 296438215680, 295243470656, 294043673856, 292838825280, 291628924928, 290413972800, 289193968896, 287968913216,
  286738805760, 285503646528, 284263435520, 283018172736, 281767858176, 280512491840, 279252073728, 277986603840, 276716082176, 275440508736,
  274159883520, 272874206528, 271583477760, 270287697216, 268986864896, 267680980800, 266370044928, 265054057280, 263733017856, 262406926656,
  261075783680, 259739588928, 258398342400, 257052044096, 255700694016, 254344292160, 252982838528, 251616333120, 250244775936, 248868166976,
  247486506240, 246099793728, 244708029440, 243311213376, 241909345536, 240502425920, 239090454528, 237673431360, 236251356416, 234824229696,
  233392051200, 231954820928, 230512538880, 229065205056, 227612819456, 226155382080, 224692892928, 223225352000, 221752759296, 220275114816,
  218792418560, 217304670528, 215811870720, 214314019136, 212811115776, 211303160640, 209790153728, 208272095040, 206748984576, 205220822336,
  203687608320, 202149342528, 200606024960, 199057655616, 197504234496, 195945761600, 194382236928, 192813660480, 191240032256, 189661352256,
  188077620480, 186488836928, 184895001600, 183296114496, 181692175616, 180083184960, 178469142528, 176850048320, 175225902336, 173596704576,
  171962455040, 170323153728, 168678800640, 167029395776, 165374939136, 163715430720, 162050870528, 160381258560, 158706594816, 157026879296,
  155342112000, 153652292928, 151957422080, 150257499456, 148552525056, 146842498880, 145127420928, 143407291200, 141682109696, 139951876416,
  138216591360, 136476254528, 134730865920, 132980425536, 131224933376, 129464389440, 127698793728, 125928146240, 124152446976, 122371695936,
  120585893120, 118795038528, 116999132160, 115198174016, 113392164096, 111581102400, 109764988928, 107943823680, 106117606656, 104286337856,
  102450017280, 100608644928, 98762220800, 96910744896, 95054217216, 93192637760, 91326006528, 89454323520, 87577588736, 85695802176,
  83808963840, 81917073728, 80020131840, 78118138176, 76211092736, 74298995520, 72381846528, 70459645760, 68532393216, 66600088896,
  64662732800, 62720324928, 60772865280, 58820353856, 56862790656, 54900175680, 52932508928, 50959790400, 48982020096, 46999198016,
  45011324160, 43018398528, 41020421120, 39017391936, 37009310976, 34996178240, 32977993728, 30954757440, 28926469376, 26893129536,
  24854737920, 22811294528, 20762799360, 18709252416, 16650653696, 14587003200, 12518300928, 10444546880, 8365741056, 6281883456,
  4192974080, 2099012928, 0]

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
[0, 299640154, 598560802, 896761945, 1194243582, 1491005714, 1787048340, 2082371460, 2376975074, 2670859182,
  2964023784, 3256468879, 3548194468, 3839200551, 4129487127, 4419054197, 4707901760, 4996029816, 5283438365, 5570127407,
  5856096942, 6141346970, 6425877491, 6709688505, 6992780011, 7275152010, 7556804501, 7837737485, 8117950962, 8397444931,
  8676219392, 8954274346, 9231609792, 9508225731, 9784122162, 10059299086, 10333756503, 10607494412, 10880512814, 11152811709,
  11424391096, 11695250976, 11965391349, 12234812215, 12503513575, 12771495428, 13038757774, 13305300614, 13571123948, 13836227776,
  14100612098, 14364276914, 14627222225, 14889448031, 15150954332, 15411741128, 15671808420, 15931156207, 16189784490, 16447693270,
  16704882546, 16961352319, 17217102589, 17472133356, 17726444621, 17980036383, 18232908644, 18485061403, 18736494660, 18987208416,
  19237202671, 19486477426, 19735032680, 19982868434, 20229984688, 20476381442, 20722058696, 20967016451, 21211254706, 21454773462,
  21697572718, 21939652475, 22181012733, 22421653492, 22661574752, 22900776513, 23139258775, 23377021538, 23614064801, 23850388565,
  24085992830, 24320877595, 24555042860, 24788488625, 25021214890, 25253221655, 25484508919, 25715076682, 25944924943, 26174053703,
  26402462961, 26630152716, 26857122969, 27083373718, 27308904964, 27533716706, 27757808943, 27981181675, 28203834902, 28425768623,
  28646982837, 28867477544, 29087252743, 29306308434, 29524644616, 29742261289, 29959158452, 30175336105, 30390794247, 30605532877,
  30819551995, 31032851601, 31245431694, 31457292273, 31668433338, 31878854888, 32088556923, 32297539443, 32505802447, 32713345934,
  32920169905, 33126274358, 33331659294, 33536324712, 33740270612, 33943496994, 34146003858, 34347791203, 34548859029, 34749207336,
  34948836125, 35147745395, 35345935146, 35543405378, 35740156092, 35936187288, 36131498966, 36326091126, 36519963769, 36713116895,
  36905550504, 37097264597, 37288259175, 37478534238, 37668089787, 37856925823, 38045042347, 38232439359, 38419116860, 38605074852,
  38790313335, 38974832310, 39158631779, 39341711743, 39524072203, 39705713160, 39886634616, 40066836572, 40246319029, 40425081989,
  40603125453, 40780449423, 40957053900, 41132938886, 41308104382, 41482550390, 41656276912, 41829283949, 42001571502, 42173139573,
  42343988164, 42514117276, 42683526910, 42852217068, 43020187751, 43187438960, 43353970696, 43519782961, 43684875755, 43849249079,
  44012902933, 44175837319, 44338052236, 44499547685, 44660323666, 44820380178, 44979717222, 45138334797, 45296232902, 45453411537,
  45609870700, 45765610391, 45920630608, 46074931350, 46228512615, 46381374402, 46533516709, 46684939533, 46835642873, 46985626726,
  47134891089, 47283435960, 47431261337, 47578367217, 47724753596, 47870420472, 48015367842, 48159595703, 48303104052, 48445892885,
  48587962199, 48729311991, 48869942258, 49009852996, 49149044203, 49287515874, 49425268007, 49562300598, 49698613644, 49834207143,
  49969081091, 50103235485, 50236670322, 50369385599, 50501381314, 50632657464, 50763214047, 50893051060, 51022168501, 51150566369,
  51278244661, 51405203376, 51531442513, 51656962070, 51781762046, 51905842441, 52029203254, 52151844484, 52273766132, 52394968198,
  52515450682, 52635213584, 52754256906, 52872580649, 52990184814, 53107069403, 53223234418, 53338679861, 53453405735, 53567412042,
  53680698786, 53793265970, 53905113598, 54016241674, 54126650202, 54236339186, 54345308631, 54453558542, 54561088925, 54667899785,
  54773991128, 54879362960, 54984015287, 55087948116, 55191161453, 55293655306, 55395429681, 55496484586, 55596820028, 55696436014,
  55795332553, 55893509652, 55990967319, 56087705562, 56183724390, 56279023810, 56373603830, 56467464459, 56560605704, 56653027574,
  56744730076, 56835713218, 56925977008, 57015521453, 57104346560, 57192452336, 57279838788, 57366505921, 57452453742, 57537682256,
  57622191468, 57705981383, 57789052004, 57871403334, 57953035376, 58033948131, 58114141600, 58193615783, 58272370679, 58350406286,
  58427722601, 58504319620, 58580197336, 58655355743, 58729794832, 58803514592, 58876515012, 58948796077, 59020357773, 59091200084,
  59161322992, 59230726478, 59299410522, 59367375105, 59434620206, 59501145803, 59566951874, 59632038397, 59696405350, 59760052710,
  59822980455, 59885188562, 59946677009, 60007445775, 60067494838, 60126824176, 60185433769, 60243323597, 60300493641, 60356943882,
  60412674302, 60467684885, 60521975614, 60575546475, 60628397453, 60680528535, 60731939710, 60782630966, 60832602295, 60881853688,
  60930385138, 60978196639, 61025288187, 61071659778, 61117311411, 61162243086, 61206454804, 61249946567, 61292718380, 61334770248,
  61376102178, 61416714179, 61456606261, 61495778436, 61534230717, 61571963118, 61608975656, 61645268348, 61680841214, 61715694274,
  61749827549, 61783241063, 61815934841, 61847908908, 61879163292, 61909698021, 61939513124, 61968608632, 61996984576, 62024640989,
  62051577905, 62077795358, 62103293383, 62128072016, 62152131295, 62175471256, 62198091938, 62219993380, 62241175620, 62261638698,
  62281382653, 62300407526, 62318713356, 62336300183, 62353168047, 62369316988, 62384747045, 62399458256, 62413450661, 62426724297,
  62439279201, 62451115409, 62462232957, 62472631878, 62482312206, 62491273972, 62499517206, 62507041937, 62513848191, 62519935992,
  62525305363, 62529956324, 62533888893, 62537103085, 62539598912, 62541376383, 62542435504, 62542776278, 62542398704, 62541302777,
  62539488487, 62536955822, 62533704764, 62529735290, 62525047372, 62519640978, 62513516068, 62506672598, 62499110516, 62490829765,
  62481830280, 62472111989, 62461674812, 62450518660, 62438643437, 62426049036, 62412735342, 62398702228, 62383949556, 62368477178,
  62352284933, 62335372646, 62317740128, 62299387175, 62280313567, 62260519066, 62240003451, 62218766520, 62196808089, 62174127989,
  62150726068, 62126602189, 62101756237, 62076188106, 62049897705, 62022884958, 61995149802, 61966692190, 61937512086, 61907609467,
  61876984324, 61845636659, 61813566486, 61780773829, 61747258725, 61713021220, 61678061371, 61642379245, 61605974917, 61568848472,
  61531000004, 61492429615, 61453137415, 61413123522, 61372388060, 61330931161, 61288752963, 61245853611, 61202233255, 61157892052,
  61112830162, 61067047751, 61020544989, 60973322050, 60925379112, 60876716357, 60827333975, 60777232167, 60726411137, 60674871089,
  60622612230, 60569634764, 60515938899, 60461524840, 60406392792, 60350542965, 60293975567, 60236690804, 60178688880, 60119969995,
  60060534347, 60000382130, 59939513536, 59877928752, 59815627962, 59752611343, 59688879069, 59624431307, 59559268220, 59493389965,
  59426796691, 59359488544, 59291465663, 59222728179, 59153276215, 59083109884, 59012229291, 58940634530, 58868325687, 58795302836,
  58721566040, 58647115350, 58571950806, 58496072436, 58419480254, 58342174261, 58264154445, 58185420780, 58105973224, 58025811718,
  57944936189, 57863346545, 57781042677, 57698024458, 57614291742, 57529844363, 57444682136, 57358804853, 57272212285, 57184904180,
  57096880263, 57008140234, 56918683767, 56828510510, 56737620084, 56646012080, 56553686061, 56460641558, 56366878072, 56272395068,
  56177191977, 56081268193, 55984623071, 55887255927, 55789166033, 55690352619, 55590814867, 55490551912, 55389562838, 55287846673,
  55185402388, 55082228895, 54978325040, 54873689600, 54768321279, 54662218703, 54555380413, 54447804857, 54339490385, 54230435235,
  54120637526, 54010095240, 53898806209, 53786768088, 53673978322, 53560439034, 53446152393, 53331120446, 53215345079, 53098828225,
  52981571780, 52863578323, 52744849073, 52625385856, 52505190461, 52384264640, 52262610108, 52140228542, 52017121582, 51893290831,
  51768737809, 51643464044, 51517471026, 51390760207, 51263333002, 51135190788, 51006334856, 50876766506, 50746487002, 50615497567,
  50483799387, 50351393559, 50218281191, 50084463352, 49949941072, 49814715341, 49678787110, 49542157290, 49404826750, 49266796268,
  49128066633, 48988638593, 48848512857, 48707690090, 48566170915, 48423956590, 48281048888, 48137448173, 47993154882, 47848169290,
  47702491630, 47556122207, 47409061162, 47261308590, 47112865271, 46963731201, 46813906328, 46663390553, 46512183726, 46360285650,
  46207696078, 46054414842, 45900441592, 45745775925, 45590417384, 45434365597, 45277619999, 45120179967, 44962044966, 44803214259,
  44643687492, 44483463953, 44322542719, 44160922805, 43998603161, 43835582673, 43671860320, 43507434853, 43342304951, 43176469224,
  43009926209, 42842674540, 42674712601, 42506038696, 42336651050, 42166548067, 41995727940, 41824188374, 41651927401, 41478942867,
  41305232348, 41130793638, 40955624084, 40779721327, 40603082454, 40425704737, 40247585247, 40068720918, 39889108586, 39708744923,
  39527626432, 39345749497, 39163110348, 38979705055, 38795529536, 38610579493, 38424850628, 38238338253, 38051037469, 37862943157,
  37674049963, 37484352280, 37293844239, 37102519680, 36910372141, 36717394831, 36523580692, 36328922168, 36133411284, 35937039613,
  35739798226, 35541677642, 35342667773, 35142757851, 34941936378, 34740190936, 34537508118, 34333873375, 34129270809, 33923682934,
  33717090309, 33509471090, 33300800366, 33091048441, 32880820867, 32670125567, 32458949162, 32247272668, 32035104026, 31822440355,
  31609372351, 31395725713, 31181580728, 30966934383, 30751783626, 30536125362, 30319956452, 30103273715, 29886073924, 29668347904,
  29450098243, 29231321573, 29012014476, 28792173485, 28571795081, 28350869501, 28129399318, 27907380851, 27684810374, 27461684079,
  27237991643, 27013735627, 26788912066, 26563516904, 26337546033, 26110995278, 25883860395, 25656137069, 25427813985, 25198893616,
  24969371424, 24739242790, 24508503015, 24277147316, 24045258600, 23812905245, 23579905913, 23346270216, 23111977875, 22877023390,
  22641416548, 22405136261, 22168176735, 21930627087, 21692386125, 21453447668, 21213805440, 20973453004, 20732383803, 20490591161,
  20248085375, 20004842282, 19760854761, 19516115496, 19270635042, 19024387719, 18777365736, 18529579802, 18281002979, 18031684460,
  17781577386, 17530653501, 17278903800, 17026319005, 16772889620, 16518626755, 16263499499, 16007497571, 15750610429, 15492827194,
  15234159176, 14974572362, 14714054896, 14452594589, 14190213182, 13926881526, 13662534238, 13397211867, 13130887939, 12863525340,
  12595149929, 12325701546, 12055215615, 11783617741, 11510929125, 11237120975, 10962172468, 10686067695, 10408782382, 10130291051,
  9850574806, 9569610012, 9287372169, 9003837553, 8718973853, 8432777033, 8145191762, 7856186211, 7565726822, 7273777861,
  6980301133, 6685256858, 6388601482, 6090289578, 5790271809, 5488506727, 5184922470, 4879457238, 4572044003, 4262609244,
  3951072271, 3637344658, 3321327844, 3002916269, 2681978838, 2358374587, 2031941412, 1702489728, 1369797015, 1033591611,
  693541739, 349226932, 0]

private def eVec130 : List Nat :=
[0, 4822044, 9638002, 14447813, 19251412, 24048738, 28839729, 33624322, 38402456, 43174068,
  47939098, 52697484, 57449164, 62194078, 66932164, 71663363, 76387613, 81104854, 85815027, 90518070,
  95213925, 99902531, 104583830, 109257761, 113924266, 118583286, 123234763, 127878637, 132514850, 137143345,
  141764063, 146376946, 150981937, 155578978, 160168013, 164748983, 169321833, 173886506, 178442945, 182991093,
  187530896, 192062296, 196585238, 201099667, 205605527, 210102764, 214591322, 219071146, 223542182, 228004376,
  232457674, 236902021, 241337364, 245763649, 250180823, 254588833, 258987626, 263377149, 267757349, 272128174,
  276489573, 280841492, 285183881, 289516688, 293839861, 298153350, 302457103, 306751069, 311035199, 315309442,
  319573747, 323828066, 328072347, 332306543, 336530603, 340744478, 344948120, 349141479, 353324509, 357497160,
  361659383, 365811133, 369952360, 374083018, 378203060, 382312438, 386411105, 390499016, 394576124, 398642383,
  402697747, 406742170, 410775607, 414798013, 418809343, 422809551, 426798594, 430776427, 434743006, 438698287,
  442642226, 446574780, 450495906, 454405560, 458303700, 462190284, 466065268, 469928611, 473780271, 477620206,
  481448374, 485264735, 489069247, 492861870, 496642563, 500411286, 504167998, 507912660, 511645232, 515365674,
  519073948, 522770014, 526453834, 530125369, 533784580, 537431430, 541065881, 544687895, 548297435, 551894464,
  555478944, 559050839, 562610113, 566156729, 569690651, 573211844, 576720272, 580215899, 583698691, 587168612,
  590625629, 594069706, 597500809, 600918906, 604323960, 607715941, 611094813, 614460545, 617813103, 621152455,
  624478569, 627791412, 631090952, 634377159, 637650001, 640909446, 644155464, 647388024, 650607096, 653812649,
  657004653, 660183080, 663347899, 666499080, 669636596, 672760418, 675870516, 678966862, 682049429, 685118189,
  688173114, 691214176, 694241349, 697254605, 700253919, 703239263, 706210612, 709167939, 712111219, 715040426,
  717955536, 720856523, 723743362, 726616029, 729474500, 732318750, 735148756, 737964494, 740765941, 743553074,
  746325870, 749084306, 751828360, 754558010, 757273234, 759974010, 762660317, 765332133, 767989438, 770632211,
  773260431, 775874078, 778473133, 781057574, 783627384, 786182542, 788723029, 791248827, 793759917, 796256280,
  798737899, 801204756, 803656833, 806094112, 808516576, 810924209, 813316994, 815694914, 818057953, 820406095,
  822739325, 825057626, 827360984, 829649384, 831922810, 834181249, 836424685, 838653105, 840866495, 843064842,
  845248131, 847416351, 849569487, 851707528, 853830461, 855938273, 858030954, 860108490, 862170871, 864218086,
  866250123, 868266972, 870268621, 872255062, 874226284, 876182277, 878123031, 880048538, 881958788, 883853772,
  885733482, 887597909, 889447045, 891280882, 893099413, 894902630, 896690526, 898463094, 900220327, 901962218,
  903688763, 905399953, 907095785, 908776251, 910441347, 912091068, 913725408, 915344364, 916947931, 918536104,
  920108879, 921666254, 923208224, 924734786, 926245937, 927741675, 929221997, 930686900, 932136382, 933570442,
  934989078, 936392288, 937780072, 939152428, 940509355, 941850853, 943176922, 944487562, 945782772, 947062554,
  948326907, 949575833, 950809333, 952027407, 953230058, 954417287, 955589095, 956745486, 957886461, 959012023,
  960122175, 961216920, 962296260, 963360200, 964408744, 965441894, 966459654, 967462031, 968449027, 969420647,
  970376897, 971317781, 972243305, 973153474, 974048294, 974927771, 975791912, 976640722, 977474208, 978292377,
  979095235, 979882791, 980655051, 981412023, 982153715, 982880135, 983591291, 984287192, 984967846, 985633262,
  986283450, 986918418, 987538177, 988142735, 988732104, 989306292, 989865312, 990409173, 990937885, 991451461,
  991949912, 992433248, 992901483, 993354627, 993792692, 994215692, 994623639, 995016546, 995394425, 995757290,
  996105155, 996438033, 996755937, 997058883, 997346884, 997619955, 997878110, 998121365, 998349735, 998563235,
  998761881, 998945688, 999114673, 999268852, 999408240, 999532856, 999642714, 999737834, 999818231, 999883923,
  999934928, 999971264, 999992949, 1000000000, 999992437, 999970277, 999933540, 999882245, 999816411, 999736057,
  999641203, 999531869, 999408074, 999269838, 999117183, 998950128, 998768694, 998572902, 998362773, 998138328,
  997899589, 997646577, 997379314, 997097822, 996802123, 996492239, 996168192, 995830006, 995477702, 995111304,
  994730836, 994336319, 993927778, 993505236, 993068717, 992618244, 992153843, 991675536, 991183348, 990677304,
  990157429, 989623747, 989076283, 988515062, 987940109, 987351450, 986749110, 986133115, 985503491, 984860263,
  984203458, 983533102, 982849220, 982151840, 981440988, 980716691, 979978976, 979227868, 978463397, 977685588,
  976894469, 976090067, 975272410, 974441526, 973597443, 972740187, 971869788, 970986273, 970089670, 969180009,
  968257316, 967321621, 966372953, 965411339, 964436810, 963449393, 962449118, 961436015, 960410112, 959371442,
  958320033, 957255917, 956179125, 955089687, 953987637, 952873004, 951745822, 950606122, 949453938, 948289302,
  947112247, 945922806, 944721013, 943506902, 942280506, 941041860, 939790998, 938527954, 937252764, 935965461,
  934666082, 933354662, 932031235, 930695837, 929348505, 927989275, 926618181, 925235261, 923840551, 922434087,
  921015906, 919586045, 918144541, 916691430, 915226751, 913750539, 912262833, 910763670, 909253088, 907731124,
  906197816, 904653202, 903097320, 901530207, 899951903, 898362446, 896761872, 895150222, 893527533, 891893844,
  890249193, 888593619, 886927161, 885249857, 883561747, 881862868, 880153260, 878432962, 876702012, 874960449,
  873208314, 871445643, 869672478, 867888856, 866094816, 864290399, 862475642, 860650585, 858815268, 856969729,
  855114008, 853248143, 851372174, 849486139, 847590079, 845684033, 843768038, 841842135, 839906363, 837960760,
  836005366, 834040220, 832065361, 830080827, 828086659, 826082894, 824069572, 822046731, 820014411, 817972651,
  815921488, 813860962, 811791112, 809711976, 807623593, 805526002, 803419240, 801303347, 799178361, 797044320,
  794901262, 792749227, 790588252, 788418375, 786239635, 784052069, 781855716, 779650613, 777436798, 775214309,
  772983185, 770743461, 768495177, 766238370, 763973076, 761699334, 759417181, 757126654, 754827790, 752520626,
  750205199, 747881547, 745549706, 743209712, 740861603, 738505442, 736141289, 733769206, 731389255, 729001495,
  726605988, 724202792, 721791967, 719373571, 716947663, 714514300, 712073540, 709625440, 707170056, 704707444,
  702237660, 699760758, 697276795, 694785823, 692287897, 689783071, 687271397, 684752928, 682227717, 679695815,
  677157274, 674612144, 672060477, 669502323, 666937732, 664366752, 661789434, 659205827, 656615977, 654019934,
  651417746, 648809458, 646195119, 643574775, 640948472, 638316256, 635678173, 633034266, 630384583, 627729166,
  625068059, 622401308, 619728954, 617051042, 614367614, 611678711, 608984378, 606284654, 603579583, 600869204,
  598153558, 595432687, 592706630, 589975428, 587239119, 584497744, 581751340, 578999947, 576243604, 573482348,
  570716216, 567945247, 565169478, 562388946, 559603687, 556813737, 554019133, 551219911, 548416106, 545607753,
  542794888, 539977544, 537155757, 534329560, 531498989, 528664075, 525824853, 522981355, 520133616, 517281666,
  514425540, 511565268, 508700882, 505832415, 502959898, 500083362, 497202837, 494318355, 491429946, 488537639,
  485641466, 482741456, 479837638, 476930042, 474018697, 471103631, 468184873, 465262452, 462336395, 459406731,
  456473488, 453536693, 450596373, 447652555, 444705267, 441754535, 438800385, 435842844, 432881938, 429917693,
  426950134, 423979287, 421005178, 418027831, 415047271, 412063523, 409076611, 406086561, 403093395, 400097138,
  397097814, 394095446, 391090058, 388081673, 385073288, 382064903, 379056518, 376048133, 373039748, 370031363,
  367022978, 364014593, 361006208, 357997823, 354989438, 351981053, 348972668, 345964283, 342955898, 339947513,
  336939128, 333930743, 330922358, 327913973, 324905588, 321897203, 318888818, 315880433, 312872048, 309863663,
  306855278, 303846893, 300838508, 297830123, 294821738, 291813353, 288804968, 285796583, 282788198, 279779813,
  276771428, 273763043, 270754658, 267746273, 264737888, 261729503, 258721118, 255712733, 252704348, 249695963,
  246687578, 243679193, 240670808, 237662423, 234654038, 231645653, 228637268, 225628883, 222620498, 219612113,
  216603728, 213595343, 210586958, 207578573, 204570188, 201561803, 198553418, 195545033, 192536648, 189528263,
  186519878, 183511493, 180503108, 177494723, 174486338, 171477953, 168469568, 165461183, 162452798, 159444413,
  156436028, 153427643, 150419258, 147410873, 144402488, 141394103, 138385718, 135377333, 132368948, 129360563,
  126352178, 123343793, 120335408, 117327023, 114318638, 111310253, 108301868, 105293483, 102285098, 99276713,
  96268328, 93259943, 90251558, 87243173, 84234788, 81226403, 78218018, 75209633, 72201248, 69192863,
  66184478, 63176093, 60167708, 57159323, 54150938, 51142553, 48134168, 45125783, 42117398, 39109013,
  36100628, 33092243, 30083858, 27075473, 24067088, 21058702, 18050316, 15041930, 12033544, 9025158,
  6016772, 3008386, 0]

private def u130 : List Nat :=
[0, 299640155, 598560803, 896761946, 1194243583, 1491005715, 1787048341, 2082371461, 2376975075, 2670859183,
  2964023785, 3256468881, 3548194470, 3839200553, 4129487129, 4419054199, 4707901762, 4996029818, 5283438367, 5570127409,
  5856096944, 6141346972, 6425877493, 6709688508, 6992780014, 7275152013, 7556804504, 7837737488, 8117950965, 8397444934,
  8676219395, 8954274349, 9231609795, 9508225734, 9784122166, 10059299090, 10333756507, 10607494416, 10880512818, 11152811713,
  11424391100, 11695250980, 11965391353, 12234812219, 12503513579, 12771495432, 13038757779, 13305300619, 13571123953, 13836227781,
  14100612103, 14364276919, 14627222230, 14889448036, 15150954337, 15411741133, 15671808425, 15931156213, 16189784496, 16447693276,
  16704882552, 16961352325, 17217102595, 17472133362, 17726444627, 17980036389, 18232908650, 18485061409, 18736494666, 18987208422,
  19237202678, 19486477433, 19735032687, 19982868441, 20229984695, 20476381449, 20722058703, 20967016458, 21211254713, 21454773469,
  21697572725, 21939652482, 22181012741, 22421653500, 22661574760, 22900776521, 23139258783, 23377021546, 23614064809, 23850388573,
  24085992838, 24320877603, 24555042868, 24788488633, 25021214898, 25253221664, 25484508928, 25715076691, 25944924952, 26174053712,
  26402462970, 26630152725, 26857122978, 27083373727, 27308904973, 27533716715, 27757808952, 27981181684, 28203834912, 28425768633,
  28646982847, 28867477554, 29087252753, 29306308444, 29524644626, 29742261299, 29959158462, 30175336115, 30390794257, 30605532887,
  30819552005, 31032851611, 31245431705, 31457292284, 31668433349, 31878854899, 32088556934, 32297539454, 32505802458, 32713345945,
  32920169916, 33126274369, 33331659305, 33536324723, 33740270623, 33943497005, 34146003869, 34347791215, 34548859041, 34749207348,
  34948836137, 35147745407, 35345935158, 35543405390, 35740156104, 35936187300, 36131498978, 36326091138, 36519963781, 36713116907,
  36905550516, 37097264609, 37288259187, 37478534251, 37668089800, 37856925836, 38045042360, 38232439372, 38419116873, 38605074865,
  38790313348, 38974832323, 39158631792, 39341711756, 39524072216, 39705713173, 39886634629, 40066836585, 40246319042, 40425082003,
  40603125467, 40780449437, 40957053914, 41132938900, 41308104396, 41482550404, 41656276926, 41829283963, 42001571516, 42173139587,
  42343988178, 42514117290, 42683526924, 42852217082, 43020187765, 43187438974, 43353970710, 43519782976, 43684875770, 43849249094,
  44012902948, 44175837334, 44338052251, 44499547700, 44660323681, 44820380193, 44979717237, 45138334812, 45296232917, 45453411552,
  45609870715, 45765610406, 45920630623, 46074931365, 46228512630, 46381374417, 46533516724, 46684939549, 46835642889, 46985626742,
  47134891105, 47283435976, 47431261353, 47578367233, 47724753612, 47870420488, 48015367858, 48159595719, 48303104068, 48445892901,
  48587962215, 48729312007, 48869942274, 49009853012, 49149044219, 49287515890, 49425268023, 49562300614, 49698613660, 49834207160,
  49969081108, 50103235502, 50236670339, 50369385616, 50501381331, 50632657481, 50763214064, 50893051077, 51022168518, 51150566386,
  51278244678, 51405203393, 51531442530, 51656962087, 51781762063, 51905842458, 52029203271, 52151844501, 52273766149, 52394968215,
  52515450699, 52635213601, 52754256923, 52872580666, 52990184831, 53107069421, 53223234436, 53338679879, 53453405753, 53567412060,
  53680698804, 53793265988, 53905113616, 54016241692, 54126650220, 54236339204, 54345308649, 54453558560, 54561088943, 54667899803,
  54773991146, 54879362978, 54984015305, 55087948134, 55191161471, 55293655324, 55395429699, 55496484604, 55596820046, 55696436032,
  55795332571, 55893509670, 55990967337, 56087705580, 56183724408, 56279023828, 56373603848, 56467464477, 56560605722, 56653027592,
  56744730095, 56835713237, 56925977027, 57015521472, 57104346579, 57192452355, 57279838807, 57366505940, 57452453761, 57537682275,
  57622191487, 57705981402, 57789052023, 57871403353, 57953035395, 58033948150, 58114141619, 58193615802, 58272370698, 58350406305,
  58427722620, 58504319639, 58580197355, 58655355762, 58729794851, 58803514611, 58876515031, 58948796096, 59020357792, 59091200103,
  59161323011, 59230726497, 59299410541, 59367375124, 59434620225, 59501145822, 59566951893, 59632038416, 59696405369, 59760052729,
  59822980474, 59885188581, 59946677028, 60007445794, 60067494857, 60126824195, 60185433788, 60243323616, 60300493660, 60356943901,
  60412674321, 60467684904, 60521975633, 60575546494, 60628397472, 60680528554, 60731939729, 60782630985, 60832602314, 60881853707,
  60930385157, 60978196658, 61025288206, 61071659797, 61117311430, 61162243105, 61206454823, 61249946586, 61292718399, 61334770267,
  61376102197, 61416714198, 61456606280, 61495778455, 61534230736, 61571963137, 61608975675, 61645268367, 61680841233, 61715694293,
  61749827568, 61783241082, 61815934860, 61847908927, 61879163311, 61909698040, 61939513143, 61968608651, 61996984595, 62024641008,
  62051577924, 62077795377, 62103293402, 62128072035, 62152131314, 62175471275, 62198091957, 62219993399, 62241175639, 62261638717,
  62281382672, 62300407545, 62318713375, 62336300202, 62353168066, 62369317007, 62384747064, 62399458275, 62413450680, 62426724316,
  62439279220, 62451115428, 62462232976, 62472631897, 62482312225, 62491273991, 62499517225, 62507041956, 62513848210, 62519936011,
  62525305382, 62529956343, 62533888912, 62537103104, 62539598931, 62541376402, 62542435523, 62542776297, 62542398723, 62541302796,
  62539488506, 62536955841, 62533704783, 62529735309, 62525047391, 62519640997, 62513516087, 62506672617, 62499110535, 62490829784,
  62481830299, 62472112008, 62461674831, 62450518679, 62438643456, 62426049055, 62412735361, 62398702247, 62383949575, 62368477197,
  62352284952, 62335372665, 62317740147, 62299387194, 62280313586, 62260519085, 62240003470, 62218766539, 62196808108, 62174128008,
  62150726087, 62126602208, 62101756256, 62076188125, 62049897724, 62022884977, 61995149821, 61966692209, 61937512105, 61907609486,
  61876984342, 61845636677, 61813566504, 61780773847, 61747258743, 61713021238, 61678061389, 61642379263, 61605974935, 61568848490,
  61531000022, 61492429633, 61453137433, 61413123540, 61372388078, 61330931179, 61288752981, 61245853629, 61202233273, 61157892070,
  61112830180, 61067047769, 61020545007, 60973322068, 60925379130, 60876716375, 60827333993, 60777232185, 60726411155, 60674871107,
  60622612248, 60569634782, 60515938917, 60461524858, 60406392810, 60350542983, 60293975585, 60236690822, 60178688897, 60119970012,
  60060534364, 60000382147, 59939513553, 59877928769, 59815627979, 59752611360, 59688879086, 59624431324, 59559268237, 59493389982,
  59426796708, 59359488561, 59291465680, 59222728196, 59153276232, 59083109901, 59012229308, 58940634547, 58868325704, 58795302853,
  58721566057, 58647115367, 58571950823, 58496072453, 58419480271, 58342174278, 58264154462, 58185420796, 58105973240, 58025811734,
  57944936205, 57863346561, 57781042693, 57698024474, 57614291758, 57529844379, 57444682152, 57358804869, 57272212301, 57184904196,
  57096880279, 57008140250, 56918683783, 56828510526, 56737620100, 56646012096, 56553686077, 56460641574, 56366878088, 56272395084,
  56177191993, 56081268209, 55984623087, 55887255942, 55789166048, 55690352634, 55590814882, 55490551927, 55389562853, 55287846688,
  55185402403, 55082228910, 54978325055, 54873689615, 54768321294, 54662218718, 54555380428, 54447804872, 54339490400, 54230435250,
  54120637541, 54010095255, 53898806224, 53786768103, 53673978337, 53560439049, 53446152407, 53331120460, 53215345093, 53098828239,
  52981571794, 52863578337, 52744849087, 52625385870, 52505190475, 52384264654, 52262610122, 52140228556, 52017121596, 51893290845,
  51768737823, 51643464058, 51517471040, 51390760221, 51263333016, 51135190802, 51006334870, 50876766520, 50746487015, 50615497580,
  50483799400, 50351393572, 50218281204, 50084463365, 49949941085, 49814715354, 49678787123, 49542157303, 49404826763, 49266796281,
  49128066646, 48988638606, 48848512870, 48707690103, 48566170928, 48423956603, 48281048901, 48137448186, 47993154894, 47848169302,
  47702491642, 47556122219, 47409061174, 47261308602, 47112865283, 46963731213, 46813906340, 46663390565, 46512183738, 46360285662,
  46207696090, 46054414854, 45900441604, 45745775937, 45590417396, 45434365609, 45277620011, 45120179979, 44962044977, 44803214270,
  44643687503, 44483463964, 44322542730, 44160922816, 43998603172, 43835582684, 43671860331, 43507434864, 43342304962, 43176469235,
  43009926220, 42842674551, 42674712612, 42506038707, 42336651061, 42166548078, 41995727950, 41824188384, 41651927411, 41478942877,
  41305232358, 41130793648, 40955624094, 40779721337, 40603082464, 40425704747, 40247585257, 40068720928, 39889108596, 39708744933,
  39527626442, 39345749507, 39163110358, 38979705065, 38795529546, 38610579502, 38424850637, 38238338262, 38051037478, 37862943166,
  37674049972, 37484352289, 37293844248, 37102519689, 36910372150, 36717394840, 36523580701, 36328922177, 36133411293, 35937039622,
  35739798235, 35541677651, 35342667781, 35142757859, 34941936386, 34740190944, 34537508126, 34333873383, 34129270817, 33923682942,
  33717090317, 33509471098, 33300800374, 33091048449, 32880820875, 32670125575, 32458949170, 32247272676, 32035104034, 31822440363,
  31609372358, 31395725720, 31181580735, 30966934390, 30751783633, 30536125369, 30319956459, 30103273722, 29886073931, 29668347911,
  29450098250, 29231321580, 29012014483, 28792173492, 28571795088, 28350869508, 28129399325, 27907380858, 27684810380, 27461684085,
  27237991649, 27013735633, 26788912072, 26563516910, 26337546039, 26110995284, 25883860401, 25656137075, 25427813991, 25198893622,
  24969371430, 24739242796, 24508503021, 24277147322, 24045258606, 23812905250, 23579905918, 23346270221, 23111977880, 22877023395,
  22641416553, 22405136266, 22168176740, 21930627092, 21692386130, 21453447673, 21213805445, 20973453009, 20732383808, 20490591166,
  20248085380, 20004842287, 19760854766, 19516115500, 19270635046, 19024387723, 18777365740, 18529579806, 18281002983, 18031684464,
  17781577390, 17530653505, 17278903804, 17026319009, 16772889624, 16518626759, 16263499503, 16007497575, 15750610433, 15492827198,
  15234159179, 14974572365, 14714054899, 14452594592, 14190213185, 13926881529, 13662534241, 13397211870, 13130887942, 12863525343,
  12595149932, 12325701549, 12055215618, 11783617744, 11510929128, 11237120978, 10962172471, 10686067698, 10408782384, 10130291053,
  9850574808, 9569610014, 9287372171, 9003837555, 8718973855, 8432777035, 8145191764, 7856186213, 7565726824, 7273777863,
  6980301135, 6685256860, 6388601484, 6090289580, 5790271811, 5488506728, 5184922471, 4879457239, 4572044004, 4262609245,
  3951072272, 3637344659, 3321327845, 3002916270, 2681978839, 2358374588, 2031941413, 1702489729, 1369797016, 1033591612,
  693541740, 349226933, 0]

private def c169_out : List Nat :=
[0, 278090968, 555545998, 832364808, 1108547116, 1384092641, 1659001102, 1933272221, 2206905718, 2479901315,
  2752258734, 3023977699, 3295057934, 3565499163, 3835301112, 4104463506, 4372986073, 4640868539, 4908110633, 5174712084,
  5440672622, 5705991976, 5970669878, 6234706059, 6498100252, 6760852190, 7022961607, 7284428237, 7545251815, 7805432078,
  8064968762, 8323861605, 8582110345, 8839714720, 9096674470, 9352989336, 9608659058, 9863683378, 10118062039, 10371794784,
  10624881356, 10877321500, 11129114962, 11380261487, 11630760822, 11880612714, 12129816912, 12378373164, 12626281220, 12873540830,
  13120151745, 13366113717, 13611426498, 13856089841, 14100103500, 14343467229, 14586180783, 14828243918, 15069656390, 15310417957,
  15550528377, 15789987407, 16028794808, 16266950339, 16504453760, 16741304833, 16977503319, 17213048981, 17447941582, 17682180885,
  17915766655, 18148698657, 18380976656, 18612600419, 18843569712, 19073884303, 19303543959, 19532548450, 19760897544, 19988591011,
  20215628621, 20442010146, 20667735356, 20892804024, 21117215922, 21340970824, 21564068503, 21786508734, 22008291292, 22229415952,
  22449882490, 22669690683, 22888840309, 23107331145, 23325162969, 23542335561, 23758848700, 23974702167, 24189895742, 24404429207,
  24618302344, 24831514935, 25044066764, 25255957614, 25467187270, 25677755517, 25887662141, 26096906928, 26305489666, 26513410141,
  26720668142, 26927263458, 27133195879, 27338465195, 27543071196, 27747013675, 27950292423, 28152907233, 28354857899, 28556144215,
  28756765976, 28956722977, 29156015015, 29354641887, 29552603390, 29749899323, 29946529485, 30142493676, 30337791696, 30532423346,
  30726388429, 30919686747, 31112318103, 31304282301, 31495579147, 31686208446, 31876170004, 32065463628, 32254089126, 32442046306,
  32629334977, 32815954950, 33001906035, 33187188043, 33371800787, 33555744080, 33739017735, 33921621566, 34103555389, 34284819019,
  34465412273, 34645334968, 34824586922, 35003167953, 35181077881, 35358316526, 35534883709, 35710779251, 35886002974, 36060554702,
  36234434257, 36407641464, 36580176148, 36752038134, 36923227248, 37093743317, 37263586169, 37432755631, 37601251532, 37769073701,
  37936221968, 38102696164, 38268496119, 38433621664, 38598072632, 38761848855, 38924950166, 39087376398, 39249127385, 39410202961,
  39570602961, 39730327221, 39889375575, 40047747859, 40205443910, 40362463564, 40518806657, 40674473026, 40829462509, 40983774942,
  41137410163, 41290368010, 41442648320, 41594250930, 41745175678, 41895422402, 42044990938, 42193881124, 42342092797, 42489625793,
  42636479949, 42782655101, 42928151085, 43072967737, 43217104894, 43360562391, 43503340065, 43645437752, 43786855289, 43927592512,
  44067649259, 44207025368, 44345720677, 44483735024, 44621068248, 44757720189, 44893690687, 45028979582, 45163586716, 45297511932,
  45430755072, 45563315979, 45695194498, 45826390475, 45956903755, 46086734185, 46215881613, 46344345888, 46472126860, 46599224379,
  46725638297, 46851368467, 46976414742, 47100776977, 47224455028, 47347448752, 47469758007, 47591382652, 47712322547, 47832577554,
  47952147535, 48071032354, 48189231875, 48306745965, 48423574491, 48539717321, 48655174325, 48769945373, 48884030338, 48997429093,
  49110141512, 49222167471, 49333506846, 49444159515, 49554125358, 49663404254, 49771996084, 49879900731, 49987118078, 50093648009,
  50199490410, 50304645167, 50409112168, 50512891301, 50615982455, 50718385521, 50820100390, 50921126954, 51021465105, 51121114737,
  51220075745, 51318348024, 51415931469, 51512825977, 51609031445, 51704547771, 51799374853, 51893512589, 51986960879, 52079719622,
  52171788718, 52263168067, 52353857570, 52443857127, 52533166638, 52621786004, 52709715126, 52796953905, 52883502241, 52969360034,
  53054527184, 53139003591, 53222789155, 53305883774, 53388287346, 53469999768, 53551020937, 53631350749, 53710989099, 53789935881,
  53868190988, 53945754311, 54022625740, 54098805164, 54174292470, 54249087543, 54323190266, 54396600522, 54469318189, 54541343145,
  54612675264, 54683314418, 54753260477, 54822513307, 54891072771, 54958938729, 55026111037, 55092589548, 55158374110, 55223464567,
  55287860759, 55351562520, 55414569679, 55476882061, 55538499482, 55599421754, 55659648682, 55719180061, 55778015680, 55836155341,
  55893598859, 55950346068, 56006396812, 56061750949, 56116408348, 56170368890, 56223632468, 56276198986, 56328068359, 56379240513,
  56429715386, 56479492925, 56528573089, 56576955846, 56624641175, 56671629063, 56717919509, 56763512520, 56808408113, 56852606313,
  56896107155, 56938910682, 56981016946, 57022426008, 57063137938, 57103152814, 57142470720, 57181091749, 57219016001, 57256243584,
  57292774612, 57328609206, 57363747494, 57398189611, 57431935697, 57464985900, 57497340373, 57528999275, 57559962771, 57590231032,
  57619804234, 57648682558, 57676866191, 57704355323, 57731150153, 57757250881, 57782657713, 57807370857, 57831390527, 57854716941,
  57877350319, 57899290887, 57920538872, 57941094506, 57960958024, 57980129663, 57998609664, 58016398270, 58033495726, 58049902281,
  58065618184, 58080643687, 58094979044, 58108624510, 58121580342, 58133846799, 58145424139, 58156312623, 58166512513, 58176024070,
  58184847557, 58192983237, 58200431373, 58207192227, 58213266063, 58218653143, 58223353729, 58227368082, 58230696466, 58233339150,
  58235296399, 58236568479, 58237155653, 58237058181, 58236276322, 58234810332, 58232660464, 58229826971, 58226310104, 58222110109,
  58217227228, 58211661701, 58205413763, 58198483645, 58190871574, 58182577772, 58173602457, 58163945841, 58153608132, 58142589533,
  58130890240, 58118510444, 58105450331, 58091710082, 58077289872, 58062189869, 58046410233, 58029951119, 58012812672, 57994995031,
  57976498327, 57957322682, 57937468210, 57916935015, 57895723194, 57873832833, 57851264008, 57828016786, 57804091225, 57779487371,
  57754205259, 57728244912, 57701606343, 57674289550, 57646294522, 57617621232, 57588269642, 57558239698, 57527531333, 57496144466,
  57464079000, 57431334822, 57397911802, 57363809796, 57329028639, 57293568150, 57257428130, 57220608358, 57183108595, 57144928582,
  57106068037, 57066526656, 57026304111, 56985400050, 56943814095, 56901545842, 56858594859, 56814960684, 56770642826, 56725640762,
  56679953935, 56633581753, 56586523586, 56538778765, 56490346579, 56441226273, 56391417045, 56340918042, 56289728357, 56237847023,
  56185273011, 56132005222, 56078042481, 56023383526, 55968027001, 55911971440, 55855215243, 55797760251, 55739608648, 55680762766,
  55621224365, 55560995184, 55500076915, 55438471255, 55376179879, 55313204442, 55249546578, 55185207873, 55120189919, 55054494287,
  54988122526, 54921076165, 54853356685, 54784965519, 54715904133, 54646174026, 54575776567, 54504713077, 54432984965, 54360593593,
  54287540328, 54213826659, 54139453854, 54064423130, 53988735713, 53912392866, 53835395771, 53757745589, 53679443459, 53600490500,
  53520887809, 53440636491, 53359737630, 53278192258, 53196001384, 53113166027, 53029687184, 52945565893, 52860803107, 52775399660,
  52689356430, 52602674270, 52515354567, 52427397667, 52338804390, 52249575533, 52159711869, 52069214150, 51978083104, 51886319435,
  51793923826, 51700896899, 51607239290, 51512951609, 51418034444, 51322488359, 51226313892, 51129511522, 51032081739, 50934025009,
  50835341772, 50736032445, 50636097380, 50535536942, 50434351471, 50332541281, 50230106659, 50127047866, 50023365136, 49919058677,
  49814128628, 49708575142, 49602398343, 49495598330, 49388175170, 49280128904, 49171460062, 49062169575, 48952257297, 48841723138,
  48730566890, 48618788312, 48506387224, 48393363321, 48279716267, 48165446254, 48050552873, 47935035684, 47818894209, 47702127937,
  47584736320, 47466718775, 47348074782, 47228803681, 47108904774, 46988377325, 46867220663, 46745433970, 46623016387, 46499967122,
  46376285229, 46251970059, 46127020689, 46001436035, 45875214965, 45748356299, 45620858808, 45492721336, 45363942550, 45234521065,
  45104455441, 44973744183, 44842385871, 44710378892, 44577721573, 44444412178, 44310449110, 44175830608, 44040554536, 43904619009,
  43768021998, 43630761265, 43492834738, 43354240002, 43214974865, 43075036709, 42934423055, 42793131268, 42651158607, 42508502252,
  42365159256, 42221126538, 42076400924, 41930979117, 41784857697, 41638033121, 41490501676, 41342259648, 41193303017, 41043627597,
  40893229029, 40742102766, 40590244064, 40437647970, 40284309301, 40130222637, 39975382297, 39819782387, 39663416622, 39506278388,
  39348360713, 39189656228, 39030157131, 38869855139, 38708741435, 38546806627, 38384040598, 38220432456, 38055970408, 37890641603,
  37724431941, 37557325786, 37389305610, 37220351457, 37050439279, 36880137560, 36709506139, 36538572262, 36367241508, 36195512074,
  36023377871, 35850841324, 35677900574, 35504553741, 35330798924, 35156629816, 34982048868, 34807054119, 34631643588, 34455815273,
  34279562628, 34102879024, 33925771504, 33748247193, 33570285481, 33391879509, 33213045825, 33033777536, 32854077182, 32673966453,
  32493409573, 32312399398, 32130938419, 31949034065, 31766674130, 31583856184, 31400577758, 31216836375, 31032629515, 30847959733,
  30662824480, 30477216002, 30291131643, 30104573991, 29917540357, 29730038661, 29542055522, 29353571952, 29164595891, 28975124455,
  28785248336, 28594793231, 28403839423, 28212383898, 28020423599, 27827955429, 27634976246, 27441482865, 27247472056, 27052934642,
  26857873206, 26662284377, 26466164734, 26269510807, 26072319072, 25874579764, 25676295451, 25477462448, 25278077026, 25078135373,
  24877627162, 24676554949, 24474914765, 24272702551, 24069914194, 23866545514, 23662592264, 23458050122, 23252907770, 23047167676,
  22840825297, 22633876009, 22426315107, 22218137805, 22009427003, 21800251073, 21590428672, 21379969406, 21168852991, 20957073920,
  20744641974, 20531536059, 20317750375, 20103374032, 19888305830, 19672539583, 19456069006, 19238887656, 19020988968, 18802366258,
  18583029815, 18362955469, 18142136090, 17920564353, 17698250804, 17475169753, 17251313401, 17026692447, 16801279943, 16575125071,
  16348180962, 16120419349, 15891831216, 15662407273, 15432138011, 15201034528, 14969065900, 14736221832, 14502491769, 14267864817,
  14032352272, 13795920104, 13558556441, 13320249078, 13081019739, 12840839255, 12599642225, 12357469177, 12114293617, 11870078410,
  11624849391, 11378546377, 11131204767, 10882750139, 10633203667, 10382536530, 10130727875, 9877761760, 9623613877, 9368258713,
  9111677332, 8853846059, 8594740351, 8334336437, 8072601958, 7809532824, 7545073647, 7279192537, 7011855870, 6743027840,
  6472670175, 6200743010, 5927202697, 5652003708, 5375096591, 5096439774, 4815961254, 4533599073, 4249286024, 3962948381,
  3674505218, 3383867834, 3090937343, 2795607793, 2497747612, 2197215239, 1893847803, 1587454696, 1277811964, 964645798,
  647620839, 326309458, 0]

private def c170_out : List Nat :=
[0, 251115167, 501630087, 751544733, 1000859078, 1249573095, 1497686757, 1745200037, 1992112909, 2238425345,
  2484137319, 2729248804, 2973759773, 3217670199, 3460980056, 3703689317, 3945797955, 4187305943, 4428213255, 4668519865,
  4908225746, 5147330871, 5385835214, 5623738749, 5861041449, 6097743289, 6333844242, 6569344282, 6804243383, 7038541519,
  7272238664, 7505334793, 7737829879, 7969723898, 8201016824, 8431708631, 8661799294, 8891288788, 9120177088, 9348464170,
  9576150008, 9803234578, 10029717855, 10255599815, 10480880434, 10705559687, 10929637551, 11153114002, 11375989016, 11598262570,
  11819934640, 12041005204, 12261474238, 12481341720, 12700607627, 12919271936, 13137334626, 13354795674, 13571655059, 13787912758,
  14003568751, 14218623016, 14433075532, 14646926279, 14860175236, 15072822382, 15284867698, 15496311163, 15707152758, 15917392463,
  16127030259, 16336066127, 16544500049, 16752332005, 16959561978, 17166189949, 17372215901, 17577639816, 17782461677, 17986681466,
  18190299167, 18393314764, 18595728240, 18797539578, 18998748764, 19199355781, 19399360614, 19598763248, 19797563669, 19995761862,
  20193357812, 20390351506, 20586742929, 20782532068, 20977718910, 21172303441, 21366285649, 21559665521, 21752443045, 21944618208,
  22136190999, 22327161406, 22517529417, 22707295021, 22896458207, 23085018964, 23272977281, 23460333148, 23647086555, 23833237491,
  24018785947, 24203731912, 24388075378, 24571816334, 24754954772, 24937490682, 25119424055, 25300754882, 25481483154, 25661608863,
  25841132000, 26020052556, 26198370523, 26376085892, 26553198655, 26729708804, 26905616330, 27080921225, 27255623480, 27429723088,
  27603220039, 27776114326, 27948405939, 28120094870, 28291181111, 28461664652, 28631545484, 28800823599, 28969498987, 29137571638,
  29305041542, 29471908690, 29638173071, 29803834674, 29968893488, 30133349502, 30297202704, 30460453082, 30623100624, 30785145316,
  30946587145, 31107426096, 31267662155, 31427295306, 31586325534, 31744752821, 31902577150, 32059798502, 32216416858, 32372432199,
  32527844505, 32682653754, 32836859926, 32990463000, 33143462953, 33295859764, 33447653410, 33598843869, 33749431119, 33899415137,
  34048795900, 34197573385, 34345747570, 34493318432, 34640285948, 34786650096, 34932410854, 35077568200, 35222122113, 35366072571,
  35509419552, 35652163036, 35794303003, 35935839432, 36076772304, 36217101600, 36356827302, 36495949391, 36634467849, 36772382660,
  36909693806, 37046401273, 37182505044, 37318005105, 37452901443, 37587194043, 37720882893, 37853967982, 37986449298, 38118326830,
  38249600569, 38380270505, 38510336630, 38639798937, 38768657419, 38896912070, 39024562885, 39151609860, 39278052990, 39403892274,
  39529127709, 39653759294, 39777787029, 39901210914, 40024030951, 40146247142, 40267859490, 40388867999, 40509272673, 40629073518,
  40748270540, 40866863746, 40984853144, 41102238743, 41219020552, 41335198581, 41450772841, 41565743344, 41680110103, 41793873130,
  41907032440, 42019588047, 42131539967, 42242888216, 42353632811, 42463773769, 42573311108, 42682244847, 42790575005, 42898301602,
  43005424659, 43111944198, 43217860239, 43323172806, 43427881921, 43531987607, 43635489889, 43738388790, 43840684336, 43942376551,
  44043465461, 44143951092, 44243833470, 44343112621, 44441788572, 44539861350, 44637330982, 44734197494, 44830460914, 44926121270,
  45021178588, 45115632896, 45209484221, 45302732590, 45395378030, 45487420568, 45578860230, 45669697043, 45759931032, 45849562223,
  45938590641, 46027016311, 46114839257, 46202059502, 46288677069, 46374691980, 46460104257, 46544913920, 46629120989, 46712725482,
  46795727417, 46878126811, 46959923680, 47041118038, 47121709897, 47201699270, 47281086167, 47359870596, 47438052565, 47515632079,
  47592609142, 47668983755, 47744755919, 47819925631, 47894492888, 47968457682, 48041820005, 48114579846, 48186737191, 48258292024,
  48329244326, 48399594074, 48469341244, 48538485807, 48607027732, 48674966983, 48742303522, 48809037307, 48875168292, 48940696427,
  49005621656, 49069943921, 49133663159, 49196779300, 49259292271, 49321201993, 49382508381, 49443211345, 49503310788, 49562806606,
  49621698690, 49679986921, 49737671175, 49794751317, 49851227206, 49907098688, 49962365622, 50017027873, 50071085319, 50124537848,
  50177385359, 50229627758, 50281264958, 50332296882, 50382723460, 50432544630, 50481760337, 50530370533, 50578375178, 50625774239,
  50672567690, 50718755512, 50764337691, 50809314221, 50853685102, 50897450340, 50940609947, 50983163941, 51025112345, 51066455188,
  51107192504, 51147324335, 51186850727, 51225771731, 51264087402, 51301797800, 51338902991, 51375403044, 51411298032, 51446588033,
  51481273129, 51515353405, 51548828950, 51581699857, 51613966222, 51645628144, 51676685727, 51707139077, 51736988303, 51766233516,
  51794874831, 51822912365, 51850346239, 51877176575, 51903403497, 51929027131, 51954047604, 51978465046, 52002279588, 52025491363,
  52048100505, 52070107150, 52091511433, 52112313492, 52132513465, 52152111491, 52171107709, 52189502259, 52207295282, 52224486917,
  52241077305, 52257066586, 52272454899, 52287242384, 52301429180, 52315015425, 52328001257, 52340386812, 52352172226, 52363357633,
  52373943166, 52383928956, 52393315132, 52402101823, 52410289154, 52417877249, 52424866233, 52431256234, 52437047376, 52442239781,
  52446833568, 52450828852, 52454225744, 52457024352, 52459224780, 52460827130, 52461831501, 52462237986, 52462046674, 52461257649,
  52459870989, 52457886768, 52455305055, 52452125912, 52448349397, 52443975561, 52439004449, 52433436100, 52427270546, 52420507814,
  52413147923, 52405190887, 52396636713, 52387485400, 52377736940, 52367391317, 52356448505, 52344908471, 52332771173, 52320036561,
  52306704574, 52292775142, 52278248185, 52263123615, 52247401331, 52231081223, 52214163170, 52196647041, 52178532691, 52159819965,
  52140508695, 52120598699, 52100089784, 52078981743, 52057274355, 52034967385, 52012060582, 51988553682, 51964446404, 51939738452,
  51914429513, 51888519256, 51862007333, 51834893377, 51807177003, 51778857806, 51749935360, 51720409219, 51690278916, 51659543960,
  51628203836, 51596258006, 51563705905, 51530546942, 51496780498, 51462405924, 51427422542, 51391829641, 51355626477, 51318812272,
  51281386209, 51243347432, 51204695044, 51165428103, 51125545621, 51085046559, 51043929824, 51002194265, 50959838668, 50916861750,
  50873262152, 50829038431, 50784189048, 50738712355, 50692606574, 50645873124, 50598513406, 50550529164, 50501922293, 50452694121,
  50402845958, 50352379069, 50301294727, 50249594187, 50197278684, 50144349436, 50090807617, 50036654407, 49981890968, 49926518445,
  49870537962, 49813950600, 49756757393, 49698959412, 49640557763, 49581553423, 49521947325, 49461740492, 49400933902, 49339528540,
  49277525516, 49214925720, 49151729996, 49087939198, 49023554219, 48958575874, 48893004958, 48826842249, 48760088505, 48692744465,
  48624810877, 48556288472, 48487177929, 48417479909, 48347195083, 48276324103, 48204867664, 48132826378, 48060200742, 47986991296,
  47913198559, 47838823583, 47763866387, 47688327462, 47612207278, 47535506286, 47458224915, 47380363572, 47301922645, 47222902499,
  47143303444, 47063125802, 46982369875, 46901035942, 46819124260, 46736635064, 46653568530, 46569924849, 46485704188, 46400906691,
  46315532479, 46229581612, 46143054165, 46055950188, 45968269708, 45880012727, 45791179222, 45701769146, 45611782427, 45521218926,
  45430078520, 45338361059, 45246066368, 45153194244, 45059744458, 44965717271, 44871113342, 44775932261, 44680173677, 44583837122,
  44486922097, 44389428165, 44291354767, 44192701312, 44093467738, 43993653388, 43893257572, 43792279567, 43690718617, 43588573932,
  43485844686, 43382530119, 43278629334, 43174141397, 43069065336, 42963400246, 42857145078, 42750298743, 42642860220, 42534828336,
  42426202215, 42316980710, 42207162514, 42096746275, 41985730595, 41874114028, 41761895200, 41649072566, 41535644527, 41421609433,
  41306965580, 41191711338, 41075844889, 40959364355, 40842267796, 40724553413, 40606219245, 40487262959, 40367682472, 40247475559,
  40126639790, 40005172900, 39883072284, 39760335560, 39636959923, 39512942709, 39388281099, 39262972169, 39137012919, 39010400222,
  38883130820, 38755201364, 38626608383, 38497348284, 38367417355, 38236811715, 38105527482, 37973560471, 37840906334, 37707560551,
  37573518418, 37438775033, 37303325288, 37167163850, 37030285148, 36892683354, 36754352428, 36615285944, 36475477148, 36334918931,
  36193603792, 36051523798, 35908670541, 35765035081, 35620607907, 35475378790, 35329336728, 35182469827, 35034765140, 34886208481,
  34736784134, 34586474505, 34435259588, 34283115307, 34130583225, 33977661602, 33824410277, 33670856496, 33516905838, 33362556499,
  33207802392, 33052645941, 32897085287, 32741118549, 32584743828, 32427954816, 32270753964, 32113139311, 31955108876, 31796660657,
  31637788108, 31478484600, 31318757175, 31158612960, 30998031344, 30837005468, 30675551879, 30513663686, 30351343428, 30188612794,
  30025436009, 29861805929, 29697725046, 29533200787, 29368220947, 29202783096, 29036884766, 28870523479, 28703696715, 28536407029,
  28368651871, 28200423488, 28031719224, 27862541667, 27692888128, 27522766528, 27352163484, 27181060010, 27009464044, 26837372703,
  26664876680, 26491801671, 26318227959, 26144152529, 25969572326, 25794484251, 25618885163, 25442771877, 25266141164, 25088983845,
  24911302505, 24733093772, 24554354225, 24375080393, 24195268754, 24014909541, 23834005324, 23652552417, 23470547091, 23287985533,
  23104857418, 22921165301, 22736905213, 22552073094, 22366664832, 22180676248, 21994103093, 21806941047, 21619178791, 21430818793,
  21241856510, 21052287318, 20862106512, 20671309305, 20479978598, 20288182764, 20095740458, 19902661288, 19708924968, 19514525992,
  19319474142, 19123748322, 18927342733, 18730346485, 18532658379, 18334272227, 18135181746, 17935380491, 17734861899, 17533619285,
  17331662938, 17128968688, 16925529404, 16721337762, 16516404308, 16310703353, 16104227097, 15896986239, 15688953830, 15480179054,
  15270615041, 15060233524, 14849025486, 14636981638, 14424092472, 14210369085, 13995780553, 13780316581, 13563966614, 13346719758,
  13128587308, 12909535236, 12689551669, 12468624401, 12246775157, 12023974768, 11800157833, 11575364880, 11349569416, 11122734304,
  10894885381, 10665962463, 10436000949, 10204926417, 9972760041, 9739473000, 9505044440, 9269458420, 9032690632, 8794715563,
  8555514277, 8315063099, 8073337487, 7830313669, 7585959285, 7340270246, 7093191165, 6844690151, 6594733579, 6343285645,
  6090308075, 5835761005, 5579600787, 5321781893, 5062254872, 4800978151, 4537879726, 4272897641, 4005964688, 3737007141,
  3465944074, 3192686786, 2917136390, 2639186935, 2358706850, 2075554572, 1789567231, 1500554219, 1208291583, 912505513,
  612860649, 308929363, 0]

private def c171_out : List Nat :=
[0, 249644257, 498691668, 747142213, 994995871, 1242252622, 1488912446, 1734975322, 1980441229, 2225310147,
  2469582055, 2713256933, 2956334760, 3198815516, 3440699180, 3681985731, 3922675149, 4162767414, 4402262505, 4641160402,
  4879461084, 5117164531, 5354270722, 5590779637, 5826691256, 6062005559, 6296722525, 6530842134, 6764364366, 6997289201,
  7229616619, 7461346600, 7692479125, 7923014173, 8152951725, 8382291761, 8611034261, 8839179206, 9066726577, 9293676354,
  9520028519, 9745783052, 9970939934, 10195499146, 10419460670, 10642824487, 10865590578, 11087758925, 11309329510, 11530302315,
  11750677322, 11970454513, 12189633870, 12408215376, 12626199014, 12843584766, 13060372615, 13276562544, 13492154537, 13707148577,
  13921544648, 14135342734, 14348542818, 14561144885, 14773148919, 14984554904, 15195362826, 15405572669, 15615184418, 15824198059,
  16032613577, 16240430957, 16447650186, 16654271250, 16860294135, 17065718828, 17270545315, 17474773583, 17678403619, 17881435411,
  18083868946, 18285704212, 18486941197, 18687579890, 18887620278, 19087062350, 19285906095, 19484151502, 19681798560, 19878847259,
  20075297588, 20271149537, 20466403096, 20661058255, 20855115005, 21048573336, 21241433239, 21433694705, 21625357725, 21816422290,
  22006888392, 22196756023, 22386025174, 22574695838, 22762768006, 22950241671, 23137116825, 23323393461, 23509071572, 23694151150,
  23878632188, 24062514679, 24245798616, 24428483993, 24610570803, 24792059039, 24972948694, 25153239762, 25332932237, 25512026112,
  25690521380, 25868418035, 26045716071, 26222415481, 26398516259, 26574018398, 26748921892, 26923226733, 27096932915, 27270040431,
  27442549275, 27614459438, 27785770914, 27956483695, 28126597774, 28296113142, 28465029791, 28633347713, 28801066899, 28968187340,
  29134709027, 29300631950, 29465956099, 29630681463, 29794808031, 29958335792, 30121264734, 30283594844, 30445326109, 30606458515,
  30766992048, 30926926693, 31086262434, 31244999254, 31403137135, 31560676060, 31717616009, 31873956964, 32029698904, 32184841809,
  32339385659, 32493330432, 32646676107, 32799422663, 32951570077, 33103118328, 33254067393, 33404417250, 33554167877, 33703319251,
  33851871351, 33999824154, 34147177637, 34293931779, 34440086559, 34585641954, 34730597943, 34874954505, 35018711619, 35161869265,
  35304427423, 35446386073, 35587745195, 35728504771, 35868664782, 36008225210, 36147186038, 36285547248, 36423308824, 36560470751,
  36697033013, 36832995595, 36968358484, 37103121666, 37237285128, 37370848858, 37503812844, 37636177076, 37767941543, 37899106236,
  38029671147, 38159636267, 38289001590, 38417767108, 38545932816, 38673498709, 38800464783, 38926831034, 39052597460, 39177764058,
  39302330828, 39426297769, 39549664881, 39672432165, 39794599624, 39916167260, 40037135076, 40157503077, 40277271267, 40396439652,
  40515008239, 40632977034, 40750346046, 40867115283, 40983284754, 41098854470, 41213824441, 41328194679, 41441965195, 41555136002,
  41667707114, 41779678545, 41891050309, 42001822421, 42111994897, 42221567754, 42330541008, 42438914677, 42546688780, 42653863334,
  42760438359, 42866413875, 42971789902, 43076566460, 43180743570, 43284321253, 43387299531, 43489678427, 43591457962, 43692638159,
  43793219040, 43893200629, 43992582949, 44091366023, 44189549874, 44287134526, 44384120003, 44480506327, 44576293522, 44671481612,
  44766070619, 44860060567, 44953451478, 45046243375, 45138436279, 45230030213, 45321025198, 45411421255, 45501218405, 45590416667,
  45679016061, 45767016606, 45854418319, 45941221218, 46027425318, 46113030636, 46198037185, 46282444980, 46366254032, 46449464353,
  46532075953, 46614088840, 46695503022, 46776318504, 46856535292, 46936153387, 47015172792, 47093593505, 47171415524, 47248638844,
  47325263460, 47401289362, 47476716540, 47551544981, 47625774669, 47699405587, 47772437713, 47844871025, 47916705496, 47987941097,
  48058577795, 48128615555, 48198054338, 48266894101, 48335134798, 48402776379, 48469818789, 48536261970, 48602105860, 48667350390,
  48731995489, 48796041079, 48859487077, 48922333395, 48984579940, 49046226610, 49107273300, 49167719895, 49227566275, 49286812312,
  49345457869, 49403502800, 49460946951, 49517790176, 49574032339, 49629673311, 49684712976, 49739151227, 49792987968, 49846223109,
  49898856569, 49950888275, 50002318160, 50053146165, 50103372240, 50152996340, 50202018427, 50250438472, 50298256451, 50345472346,
  50392086147, 50438097849, 50483507453, 50528314968, 50572520406, 50616123785, 50659125130, 50701524471, 50743321842, 50784517285,
  50825110846, 50865102575, 50904492528, 50943280765, 50981467350, 51019052351, 51056035841, 51092417896, 51128198596, 51163378026,
  51197956272, 51231933426, 51265309582, 51298084838, 51330259293, 51361833052, 51392806222, 51423178911, 51452951231, 51482123296,
  51510695225, 51538667136, 51566039150, 51592811389, 51618983977, 51644557040, 51669530706, 51693905103, 51717680362, 51740856614,
  51763433991, 51785412627, 51806792655, 51827574210, 51847757427, 51867342440, 51886329386, 51904718400, 51922509617, 51939703173,
  51956299203, 51972297841, 51987699221, 52002503476, 52016710738, 52030321139, 52043334809, 52055751877, 52067572470, 52078796715,
  52089424735, 52099456653, 52108892589, 52117732661, 52125976989, 52133625694, 52140678896, 52147136710, 52152999250, 52158266624,
  52162938938, 52167016295, 52170498792, 52173386525, 52175679587, 52177378066, 52178482045, 52178991602, 52178906810, 52178227736,
  52176954443, 52175086989, 52172625424, 52169569794, 52165920139, 52161676491, 52156838878, 52151407320, 52145381831, 52138762419,
  52131549085, 52123741823, 52115340620, 52106345453, 52096756292, 52086573099, 52075795826, 52064424417, 52052458807, 52039898921,
  52026744674, 52012995972, 51998652710, 51983714773, 51968182036, 51952054362, 51935331602, 51918013597, 51900100174, 51881591148,
  51862486321, 51842785481, 51822488404, 51801594851, 51780104569, 51758017289, 51735332727, 51712050583, 51688170541, 51663692267,
  51638615411, 51612939603, 51586664455, 51559789560, 51532314491, 51504238799, 51475562016, 51446283649, 51416403182, 51385920076,
  51354833765, 51323143657, 51290849133, 51257949544, 51224444212, 51190332428, 51155613448, 51120286495, 51084350754, 51047805371,
  51010649451, 50972882056, 50934502200, 50895508849, 50855900914, 50815677250, 50774836648, 50733377831, 50691299447, 50648600061,
  50605278143, 50561332057, 50516760035, 50471563480, 50425743776, 50379302290, 50332240729, 50284560951, 50236264250, 50187351903,
  50137825143, 50087685210, 50036933326, 49985570695, 49933598502, 49881017890, 49827830008, 49774035988, 49719636942, 49664633966,
  49609028110, 49552820380, 49496011816, 49438603494, 49380596364, 49321991330, 49262789386, 49202991483, 49142598578, 49081611751,
  49020031867, 48957859742, 48895096204, 48831742119, 48767798275, 48703265444, 48638144376, 48572435805, 48506140444, 48439259017,
  48371792230, 48303740738, 48235105178, 48165886197, 48096084424, 48025700530, 47954735103, 47883188618, 47811061593, 47738354526,
  47665068442, 47591203342, 47516759695, 47441737950, 47366138536, 47289961862, 47213208315, 47135878261, 47057972046, 46979489959,
  46900432304, 46820799363, 46740591395, 46659808639, 46578451312, 46496519571, 46414013588, 46330933512, 46247279470, 46163051566,
  46078249843, 45992874358, 45906925145, 45820402214, 45733305550, 45645635115, 45557390846, 45468572655, 45379180388, 45289213907,
  45198673048, 45107557620, 45015867407, 44923602165, 44830762138, 44737347966, 44643359227, 44548795556, 44453656472, 44357941466,
  44261650087, 44164781764, 44067335896, 43969312407, 43870710628, 43771529859, 43671769368, 43571428387, 43470506117, 43369001723,
  43266914435, 43164243346, 43060987514, 42957145959, 42852717767, 42747701881, 42642097204, 42535902708, 42429117213, 42321739834,
  42213769417, 42105204649, 41996044172, 41886286583, 41775930430, 41664974334, 41553416745, 41441256061, 41328490627, 41215118735,
  41101138753, 40986548859, 40871347172, 40755531751, 40639100793, 40522052336, 40404384047, 40286093842, 40167179496, 40047638579,
  39927468826, 39806667634, 39685232622, 39563160988, 39440450069, 39317097051, 39193099013, 39068452958, 38943155765, 38817204181,
  38690594863, 38563324347, 38435389048, 38306785261, 38177509114, 38047556734, 37916923947, 37785606417, 37653599636, 37520898913,
  37387499361, 37253395888, 37118583178, 36983055678, 36846807579, 36709832863, 36572125126, 36433677639, 36294483319, 36154534694,
  36013823863, 35872342450, 35730081553, 35587031700, 35443182706, 35298523617, 35153042592, 35006726743, 34859561948, 34711532567,
  34562621090, 34412807609, 34262068171, 34110942663, 33959429354, 33807526504, 33655293952, 33502758944, 33349827059, 33196496493,
  33042761159, 32888623481, 32734081600, 32579133635, 32423777687, 32268007448, 32111825369, 31955229489, 31798217827, 31640788381,
  31482934605, 31324649870, 31165941218, 31006815776, 30847252933, 30687245830, 30526811014, 30365941594, 30204640109, 30042928248,
  29880770236, 29718158929, 29555096819, 29391591333, 29227630266, 29063211188, 28898331631, 28732989117, 28567181126, 28400910213,
  28234173828, 28066964218, 27899278727, 27731119943, 27562485177, 27393382350, 27223798079, 27053713378, 26883136185, 26712063617,
  26540586367, 26368530131, 26195975192, 26022918535, 25849357105, 25675287803, 25500707488, 25325612975, 25150001035, 24973862489,
  24797199922, 24620009962, 24442289188, 24264034130, 24085241264, 23905900824, 23726015380, 23545581246, 23364594693, 23183051908,
  23000942566, 22818269222, 22635027907, 22451214561, 22266825072, 22081855261, 21896300879, 21710157606, 21523414123, 21336072898,
  21148129388, 20959578969, 20770416936, 20580638502, 20390326568, 20199549507, 20008125975, 19816065578, 19623348031, 19429967828,
  19235934751, 19041227704, 18845840888, 18649863413, 18453194080, 18255826701, 18057754993, 17858972511, 17659472692, 17459248851,
  17258311277, 17056635800, 16854215289, 16651042420, 16447127739, 16242445557, 16036988074, 15830765989, 15623752354, 15415996351,
  15207451111, 14998088367, 14787899102, 14576874027, 14365003634, 14152299020, 13938729261, 13724284062, 13508952868, 13292724785,
  13075611108, 12857577809, 12638613015, 12418704520, 12197874049, 11976092433, 11753294271, 11529520091, 11304743400, 11078927061,
  10852096911, 10624192766, 10395250025, 10165194266, 9934046663, 9701778395, 9468368609, 9233801362, 8998052347, 8761096051,
  8522913538, 8283481133, 8042774294, 7800769249, 7557433638, 7312763372, 7066703064, 6819220823, 6570283025, 6319853864,
  6067895068, 5814366771, 5559225326, 5302425205, 5043916957, 4783659009, 4521579357, 4257616045, 3991701865, 3723763091,
  3453718797, 3181480282, 2906948659, 2630017978, 2350556666, 2068423161, 1783454593, 1495460354, 1204216491, 909449194,
  610823103, 307910590, 0]

private def c172_out : List Nat :=
[0, 247576098, 494559369, 740949805, 986747396, 1231952132, 1476564004, 1720583003, 1964009119, 2206842343,
  2449082665, 2690730076, 2931784566, 3172246126, 3412114746, 3651390416, 3890073127, 4128162870, 4365659634, 4602563410,
  4838874189, 5074591961, 5309716716, 5544248445, 5778187138, 6011532786, 6244285380, 6476444910, 6708011366, 6938984739,
  7169365020, 7399152200, 7628346270, 7856947220, 8084955042, 8312369726, 8539191264, 8765419646, 8991054864, 9216096909,
  9440545773, 9664401447, 9887663923, 10110333192, 10332409246, 10553892077, 10774781677, 10995078038, 11214781153, 11433891013,
  11652407611, 11870330940, 12087660992, 12304397761, 12520541239, 12736091419, 12951048295, 13165411859, 13379182106, 13592359029,
  13804942622, 14016932879, 14228329794, 14439133361, 14649343575, 14858960430, 15067983921, 15276414043, 15484250791, 15691494160,
  15898144146, 16104200744, 16309663950, 16514533760, 16718810169, 16922493175, 17125582773, 17328078960, 17529981733, 17731291089,
  17932007025, 18132129538, 18331658625, 18530594284, 18728936513, 18926685309, 19123840671, 19320402597, 19516371085, 19711746134,
  19906527743, 20100715910, 20294310634, 20487311914, 20679719750, 20871534140, 21062755085, 21253382583, 21443416635, 21632857240,
  21821704399, 22009958111, 22197618376, 22384685195, 22571158567, 22757038494, 22942324975, 23127018011, 23311117602, 23494623749,
  23677536453, 23859855714, 24041581533, 24222713910, 24403252846, 24583198341, 24762550396, 24941309011, 25119474187, 25297045924,
  25474024222, 25650409082, 25826200503, 26001398485, 26176003028, 26350014132, 26523431796, 26696256019, 26868486800, 27040124138,
  27211168031, 27381618478, 27551475476, 27720739023, 27889409116, 28057485752, 28224968928, 28391858639, 28558154881, 28723857649,
  28888966938, 29053482741, 29217405052, 29380733864, 29543469169, 29705610959, 29867159224, 30028113954, 30188475138, 30348242765,
  30507416822, 30665997296, 30823984173, 30981377440, 31138177081, 31294383082, 31449995426, 31605014098, 31759439082, 31913270361,
  32066507919, 32219151739, 32371201804, 32522658097, 32673520600, 32823789297, 32973464171, 33122545204, 33271032380, 33418925682,
  33566225094, 33712930598, 33859042179, 34004559821, 34149483508, 34293813224, 34437548955, 34580690686, 34723238402, 34865192090,
  35006551736, 35147317327, 35287488850, 35427066294, 35566049647, 35704438898, 35842234036, 35979435052, 36116041936, 36252054679,
  36387473273, 36522297711, 36656527986, 36790164092, 36923206023, 37055653774, 37187507341, 37318766720, 37449431909, 37579502905,
  37708979707, 37837862314, 37966150726, 38093844944, 38220944969, 38347450803, 38473362449, 38598679911, 38723403193, 38847532300,
  38971067238, 39094008013, 39216354632, 39338107103, 39459265435, 39579829637, 39699799719, 39819175692, 39937957567, 40056145356,
  40173739072, 40290738728, 40407144339, 40522955919, 40638173483, 40752797047, 40866826627, 40980262241, 41093103906, 41205351641,
  41317005464, 41428065394, 41538531452, 41648403657, 41757682031, 41866366595, 41974457370, 42081954379, 42188857645, 42295167191,
  42400883040, 42506005216, 42610533743, 42714468646, 42817809949, 42920557677, 43022711856, 43124272510, 43225239666, 43325613348,
  43425393582, 43524580394, 43623173810, 43721173855, 43818580555, 43915393935, 44011614020, 44107240836, 44202274407, 44296714758,
  44390561913, 44483815896, 44576476730, 44668544438, 44760019043, 44850900567, 44941189032, 45030884458, 45119986864, 45208496271,
  45296412696, 45383736157, 45470466670, 45556604252, 45642148916, 45727100676, 45811459544, 45895225531, 45978398646, 46060978898,
  46142966293, 46224360837, 46305162533, 46385371383, 46464987386, 46544010541, 46622440844, 46700278289, 46777522868, 46854174571,
  46930233385, 47005699295, 47080572284, 47154852331, 47228539413, 47301633504, 47374134575, 47446042594, 47517357526, 47588079332,
  47658207970, 47727743393, 47796685552, 47865034392, 47932789856, 47999951880, 48066520398, 48132495337, 48197876620, 48262664165,
  48326857884, 48390457684, 48453463464, 48515875118, 48577692533, 48638915589, 48699544158, 48759578104, 48819017282, 48877861539,
  48936110729, 48993764715, 49050823370, 49107286574, 49163154219, 49218426206, 49273102446, 49327182856, 49380667362, 49433555896,
  49485848397, 49537544813, 49588645098, 49639149212, 49689057122, 49738368802, 49787084233, 49835203400, 49882726297, 49929652921,
  49975983277, 50021717374, 50066855227, 50111396857, 50155342290, 50198691556, 50241444691, 50283601737, 50325162741, 50366127753,
  50406496829, 50446270028, 50485447413, 50524029053, 50562015018, 50599405384, 50636200229, 50672399635, 50708003688, 50743012476,
  50777426091, 50811244628, 50844468184, 50877096861, 50909130762, 50940569992, 50971414659, 51001664873, 51031320748, 51060382399,
  51088849942, 51116723495, 51144003177, 51170689110, 51196781415, 51222280217, 51247185640, 51271497810, 51295216853, 51318342896,
  51340876068, 51362816496, 51384164310, 51404919638, 51425082609, 51444653352, 51463631996, 51482018669, 51499813499, 51517016613,
  51533628138, 51549648200, 51565076923, 51579914431, 51594160847, 51607816292, 51620880885, 51633354745, 51645237987, 51656530726,
  51667233074, 51677345141, 51686867037, 51695798876, 51704140769, 51711892823, 51719055142, 51725627826, 51731610972, 51737004673,
  51741809019, 51746024097, 51749649990, 51752686777, 51755134532, 51756993324, 51758263216, 51758944268, 51759036532, 51758540057,
  51757454884, 51755781050, 51753518585, 51750667513, 51747227852, 51743199613, 51738582800, 51733377413, 51727583443, 51721200876,
  51714229688, 51706669848, 51698521316, 51689784045, 51680457978, 51670543050, 51660039187, 51648946305, 51637264310, 51624993099,
  51612132559, 51598682565, 51584642983, 51570013668, 51554794463, 51538985199, 51522585696, 51505595759, 51488015183, 51469843748,
  51451081222, 51431727357, 51411781891, 51391244549, 51370115039, 51348393053, 51326078268, 51303170343, 51279668920, 51255573622,
  51230884055, 51205599805, 51179720437, 51153245498, 51126174511, 51098506979, 51070242380, 51041380169, 51011919775, 50981860601,
  50951202022, 50919943386, 50888084010, 50855623180, 50822560150, 50788894138, 50754624327, 50719749860, 50684269840, 50648183327,
  50611489334, 50574186825, 50536274711, 50497751847, 50458617025, 50418868970, 50378506333, 50337527681, 50295931488, 50253716124,
  50210879827, 50167423973, 50123349920, 50078659006, 50033352554, 49987432225, 49940899830, 49893756621, 49846003830, 49797642648,
  49748674273, 49699099886, 49648920648, 49598137705, 49546752157, 49494765114, 49442177667, 49388990889, 49335205836, 49280823519,
  49225844905, 49170270996, 49114102830, 49057341319, 48999987329, 48942041819, 48883505701, 48824379897, 48764665449, 48704363185,
  48643473888, 48581998350, 48519937401, 48457291797, 48394062273, 48330249547, 48265854319, 48200877268, 48135319086, 48069180446,
  48002461971, 47935164265, 47867287944, 47798833605, 47729801887, 47660193348, 47590008432, 47519247627, 47447911401, 47376000746,
  47303515636, 47230456511, 47156823792, 47082617879, 47007839152, 46932487970, 46856564672, 46780069575, 46703002943, 46625365051,
  46547156155, 46468376488, 46389026263, 46309105670, 46228614841, 46147553923, 46065923041, 45983722296, 45900951768, 45817611475,
  45733701451, 45649221707, 45564172229, 45478552979, 45392363896, 45305604895, 45218275865, 45130376631, 45041907033, 44952866885,
  44863255975, 44773074066, 44682320895, 44590996680, 44499102038, 44406636526, 44313599761, 44219991243, 44125810444, 44031056896,
  43935730009, 43839829165, 43743354267, 43646304630, 43548679537, 43450478239, 43351699954, 43252343865, 43152409122, 43051894940,
  42950800398, 42849124538, 42746866366, 42644024955, 42540599233, 42436588090, 42331990484, 42226805223, 42121031407, 42014667870,
  41907713287, 41800166289, 41692025461, 41583289341, 41473956540, 41364025497, 41253494600, 41142362186, 41030626537, 40918286012,
  40805338781, 40691782955, 40577616587, 40462837865, 40347444820, 40231435114, 40114806657, 39997557218, 39879684363, 39761185822,
  39642058988, 39522301477, 39401910484, 39280883344, 39159217240, 39036909250, 38913956376, 38790355498, 38666103363, 38541196629,
  38415631835, 38289405397, 38162513615, 38034952620, 37906718544, 37777807219, 37648214315, 37517935332, 37386965588, 37255300206,
  37122934106, 36989861982, 36856078296, 36721577254, 36586352854, 36450398710, 36313708114, 36176274005, 36038088934, 35899145027,
  35759433938, 35618946795, 35477674163, 35335605895, 35192731081, 35049037927, 34904513600, 34759144039, 34612913674, 34465805074,
  34317798424, 34168869887, 34019556985, 33869858013, 33719771240, 33569294926, 33418488910, 33267380438, 33115875089, 32963971060,
  32811662262, 32658951120, 32505835775, 32352314347, 32198384935, 32044041232, 31889285689, 31734116345, 31578531219, 31422528309,
  31266101069, 31109242870, 30951960755, 30794261849, 30636125542, 30477544975, 30318536696, 30159093812, 29999218863, 29838933539,
  29678202064, 29517017294, 29355381720, 29193302770, 29030768240, 28867775699, 28704322678, 28540406700, 28376025245, 28211180868,
  28045871020, 27880087947, 27713828993, 27547096746, 27379888517, 27212212226, 27044054492, 26875396327, 26706245671, 26536599640,
  26366548926, 26195919226, 26024790823, 25853160703, 25681025809, 25508383044, 25335229266, 25161561290, 24987375886, 24812663877,
  24637427846, 24461664422, 24285370184, 24108541662, 23931175332, 23753261429, 23574802521, 23395794923, 23216234906, 23036118658,
  22855435852, 22674189044, 22492374265, 22309987456, 22127024504, 21943481229, 21759353384, 21574636647, 21389319700, 21203405011,
  21016888037, 20829764154, 20642028657, 20453676760, 20264791363, 20075440838, 19885443842, 19694809981, 19503518971, 19311565305,
  19118958764, 18925678254, 18731717975, 18537167037, 18341924240, 18145983398, 17949338226, 17751982281, 17553908998, 17355111693,
  17155600655, 16955351714, 16754357740, 16552611408, 16350123264, 16146867618, 15942836671, 15738041122, 15532454023, 15326124556,
  15119005852, 14911069644, 14702306916, 14492708378, 14282264521, 14070986443, 13858843220, 13645824557, 13431919899, 13217118352,
  13001431212, 12784824449, 12567286191, 12348804233, 12129400299, 11909045220, 11687673595, 11465325952, 11241975797, 11017585995,
  10792182381, 10565704772, 10338188567, 10109559344, 9879838277, 9648996545, 9417013295, 9183872585, 8949550107, 8714020348,
  8477264372, 8239258504, 7999978201, 7759399692, 7517490618, 7274246889, 7029613117, 6783557412, 6536046150, 6287043525,
  6036511265, 5784409505, 5530694597, 5275321013, 5018239301, 4759407889, 4498754774, 4236217998, 3971730354, 3705218116,
  3436600358, 3165788379, 2892683293, 2617179148, 2339144372, 2058437404, 1774895373, 1488327671, 1198510344, 905169583,
  607970029, 306484053, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 832 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 702 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 114312963 115199110 1000000 tailC_130_1024 702 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 581636131800 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    581636131800 * 886147 ^ 200 ≤ 19 * 1000000 ^ 200 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 19 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 832, (runPrimalTours 832 130 1024 200 (gsInitList180 832)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 832) (b := 130) (epsP := 1024) (s_sub_b := 702) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 114312963) (bp := 115199110) (p := 886147) (q := 1000000)
    (D := 1000000000) (A := 581636131800) (B := 19) (t := 200)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 832 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 663) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 832 170 44000 13 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 662) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 832 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 661) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 832 172 44000 7 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 660) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 832 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 c172_out))) := by
  have hcone_eq : w14OuterCone = [⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 832 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 c172_out))) = 247192563 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 832 W14_D_FIN W14_EPS_172 (runCone 832 w14OuterCone c172_out) = 247192563 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 247192563 D24 (15827473 * 15827473) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 832 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 832 832 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 832 832 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 832, (gsSchedUQ24_180 832 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 832 w14OuterStages = (runPrimalTours 832 172 W14_EPS_172 7 (runPrimalTours 832 171 W14_EPS_172 3 (runPrimalTours 832 170 W14_EPS_172 13 (runPrimalTours 832 169 W14_EPS_172 3 (runPrimalTours 832 130 W14_EPS_PRE 200 (gsInitList180 832)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 832 w14OuterStages = (runPrimalTours 832 172 44000 7 (runPrimalTours 832 171 44000 3 (runPrimalTours 832 170 44000 13 (runPrimalTours 832 169 44000 3 (runPrimalTours 832 130 1024 200 (gsInitList180 832)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 832, (runPrimalTours 832 169 44000 3 (runPrimalTours 832 130 1024 200 (gsInitList180 832))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 832, (runPrimalTours 832 170 44000 13 (runPrimalTours 832 169 44000 3 (runPrimalTours 832 130 1024 200 (gsInitList180 832)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 13 h1 r hr
  have h3 : ∀ r ≤ 832, (runPrimalTours 832 171 44000 3 (runPrimalTours 832 170 44000 13 (runPrimalTours 832 169 44000 3 (runPrimalTours 832 130 1024 200 (gsInitList180 832))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 832 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 832) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 832) (le_refl 832)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 832) (le_refl 832)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 247192563 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 832 W14_D_FIN W14_EPS_172
            (runCone 832 w14OuterCone (gsSchedUQ24_180 832 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 832 W14_D_FIN W14_EPS_172 (runCone 832 w14OuterCone c172_out) := hmono_n
      _ = 247192563 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((247192563 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((15827473 * 15827473 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
