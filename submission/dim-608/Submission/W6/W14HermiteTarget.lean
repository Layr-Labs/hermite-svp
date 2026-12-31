import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 608` Hermite Multiplier (`gamma = 2201507 / 10000 = 220.150700`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x8 -> 171x2 -> 172x19` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `181002820` (`gamma_exact = 220.148957 <= 220.150700`).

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
def W14_GAMMA_NUM : Nat := 2201507
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 170 8 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 19 W14_EPS_172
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
[0, 1533214016, 3061376256, 4584486720, 6102545408, 7615552320, 9123507456, 10626410816, 12124262400, 13617062208,
  15104810240, 16587506496, 18065150976, 19537743680, 21005284608, 22467773760, 23925211136, 25377596736, 26824930560, 28267212608,
  29704442880, 31136621376, 32563748096, 33985823040, 35402846208, 36814817600, 38221737216, 39623605056, 41020421120, 42412185408,
  43798897920, 45180558656, 46557167616, 47928724800, 49295230208, 50656683840, 52013085696, 53364435776, 54710734080, 56051980608,
  57388175360, 58719318336, 60045409536, 61366448960, 62682436608, 63993372480, 65299256576, 66600088896, 67895869440, 69186598208,
  70472275200, 71752900416, 73028473856, 74298995520, 75564465408, 76824883520, 78080249856, 79330564416, 80575827200, 81816038208,
  83051197440, 84281304896, 85506360576, 86726364480, 87941316608, 89151216960, 90356065536, 91555862336, 92750607360, 93940300608,
  95124942080, 96304531776, 97479069696, 98648555840, 99812990208, 100972372800, 102126703616, 103275982656, 104420209920, 105559385408,
  106693509120, 107822581056, 108946601216, 110065569600, 111179486208, 112288351040, 113392164096, 114490925376, 115584634880, 116673292608,
  117756898560, 118835452736, 119908955136, 120977405760, 122040804608, 123099151680, 124152446976, 125200690496, 126243882240, 127282022208,
  128315110400, 129343146816, 130366131456, 131384064320, 132396945408, 133404774720, 134407552256, 135405278016, 136397952000, 137385574208,
  138368144640, 139345663296, 140318130176, 141285545280, 142247908608, 143205220160, 144157479936, 145104687936, 146046844160, 146983948608,
  147916001280, 148843002176, 149764951296, 150681848640, 151593694208, 152500488000, 153402230016, 154298920256, 155190558720, 156077145408,
  156958680320, 157835163456, 158706594816, 159572974400, 160434302208, 161290578240, 162141802496, 162987974976, 163829095680, 164665164608,
  165496181760, 166322147136, 167143060736, 167958922560, 168769732608, 169575490880, 170376197376, 171171852096, 171962455040, 172748006208,
  173528505600, 174303953216, 175074349056, 175839693120, 176599985408, 177355225920, 178105414656, 178850551616, 179590636800, 180325670208,
  181055651840, 181780581696, 182500459776, 183215286080, 183925060608, 184629783360, 185329454336, 186024073536, 186713640960, 187398156608,
  188077620480, 188752032576, 189421392896, 190085701440, 190744958208, 191399163200, 192048316416, 192692417856, 193331467520, 193965465408,
  194594411520, 195218305856, 195837148416, 196450939200, 197059678208, 197663365440, 198262000896, 198855584576, 199444116480, 200027596608,
  200606024960, 201179401536, 201747726336, 202310999360, 202869220608, 203422390080, 203970507776, 204513573696, 205051587840, 205584550208,
  206112460800, 206635319616, 207153126656, 207665881920, 208173585408, 208676237120, 209173837056, 209666385216, 210153881600, 210636326208,
  211113719040, 211586060096, 212053349376, 212515586880, 212972772608, 213424906560, 213871988736, 214314019136, 214750997760, 215182924608,
  215609799680, 216031622976, 216448394496, 216860114240, 217266782208, 217668398400, 218064962816, 218456475456, 218842936320, 219224345408,
  219600702720, 219972008256, 220338262016, 220699464000, 221055614208, 221406712640, 221752759296, 222093754176, 222429697280, 222760588608,
  223086428160, 223407215936, 223722951936, 224033636160, 224339268608, 224639849280, 224935378176, 225225855296, 225511280640, 225791654208,
  226066976000, 226337246016, 226602464256, 226862630720, 227117745408, 227367808320, 227612819456, 227852778816, 228087686400, 228317542208,
  228542346240, 228762098496, 228976798976, 229186447680, 229391044608, 229590589760, 229785083136, 229974524736, 230158914560, 230338252608,
  230512538880, 230681773376, 230845956096, 231005087040, 231159166208, 231308193600, 231452169216, 231591093056, 231724965120, 231853785408,
  231977553920, 232096270656, 232209935616, 232318548800, 232422110208, 232520619840, 232614077696, 232702483776, 232785838080, 232864140608,
  232937391360, 233005590336, 233068737536, 233126832960, 233179876608, 233227868480, 233270808576, 233308696896, 233341533440, 233369318208,
  233392051200, 233409732416, 233422361856, 233429939520, 233432465408, 233429939520, 233422361856, 233409732416, 233392051200, 233369318208,
  233341533440, 233308696896, 233270808576, 233227868480, 233179876608, 233126832960, 233068737536, 233005590336, 232937391360, 232864140608,
  232785838080, 232702483776, 232614077696, 232520619840, 232422110208, 232318548800, 232209935616, 232096270656, 231977553920, 231853785408,
  231724965120, 231591093056, 231452169216, 231308193600, 231159166208, 231005087040, 230845956096, 230681773376, 230512538880, 230338252608,
  230158914560, 229974524736, 229785083136, 229590589760, 229391044608, 229186447680, 228976798976, 228762098496, 228542346240, 228317542208,
  228087686400, 227852778816, 227612819456, 227367808320, 227117745408, 226862630720, 226602464256, 226337246016, 226066976000, 225791654208,
  225511280640, 225225855296, 224935378176, 224639849280, 224339268608, 224033636160, 223722951936, 223407215936, 223086428160, 222760588608,
  222429697280, 222093754176, 221752759296, 221406712640, 221055614208, 220699464000, 220338262016, 219972008256, 219600702720, 219224345408,
  218842936320, 218456475456, 218064962816, 217668398400, 217266782208, 216860114240, 216448394496, 216031622976, 215609799680, 215182924608,
  214750997760, 214314019136, 213871988736, 213424906560, 212972772608, 212515586880, 212053349376, 211586060096, 211113719040, 210636326208,
  210153881600, 209666385216, 209173837056, 208676237120, 208173585408, 207665881920, 207153126656, 206635319616, 206112460800, 205584550208,
  205051587840, 204513573696, 203970507776, 203422390080, 202869220608, 202310999360, 201747726336, 201179401536, 200606024960, 200027596608,
  199444116480, 198855584576, 198262000896, 197663365440, 197059678208, 196450939200, 195837148416, 195218305856, 194594411520, 193965465408,
  193331467520, 192692417856, 192048316416, 191399163200, 190744958208, 190085701440, 189421392896, 188752032576, 188077620480, 187398156608,
  186713640960, 186024073536, 185329454336, 184629783360, 183925060608, 183215286080, 182500459776, 181780581696, 181055651840, 180325670208,
  179590636800, 178850551616, 178105414656, 177355225920, 176599985408, 175839693120, 175074349056, 174303953216, 173528505600, 172748006208,
  171962455040, 171171852096, 170376197376, 169575490880, 168769732608, 167958922560, 167143060736, 166322147136, 165496181760, 164665164608,
  163829095680, 162987974976, 162141802496, 161290578240, 160434302208, 159572974400, 158706594816, 157835163456, 156958680320, 156077145408,
  155190558720, 154298920256, 153402230016, 152500488000, 151593694208, 150681848640, 149764951296, 148843002176, 147916001280, 146983948608,
  146046844160, 145104687936, 144157479936, 143205220160, 142247908608, 141285545280, 140318130176, 139345663296, 138368144640, 137385574208,
  136397952000, 135405278016, 134407552256, 133404774720, 132396945408, 131384064320, 130366131456, 129343146816, 128315110400, 127282022208,
  126243882240, 125200690496, 124152446976, 123099151680, 122040804608, 120977405760, 119908955136, 118835452736, 117756898560, 116673292608,
  115584634880, 114490925376, 113392164096, 112288351040, 111179486208, 110065569600, 108946601216, 107822581056, 106693509120, 105559385408,
  104420209920, 103275982656, 102126703616, 100972372800, 99812990208, 98648555840, 97479069696, 96304531776, 95124942080, 93940300608,
  92750607360, 91555862336, 90356065536, 89151216960, 87941316608, 86726364480, 85506360576, 84281304896, 83051197440, 81816038208,
  80575827200, 79330564416, 78080249856, 76824883520, 75564465408, 74298995520, 73028473856, 71752900416, 70472275200, 69186598208,
  67895869440, 66600088896, 65299256576, 63993372480, 62682436608, 61366448960, 60045409536, 58719318336, 57388175360, 56051980608,
  54710734080, 53364435776, 52013085696, 50656683840, 49295230208, 47928724800, 46557167616, 45180558656, 43798897920, 42412185408,
  41020421120, 39623605056, 38221737216, 36814817600, 35402846208, 33985823040, 32563748096, 31136621376, 29704442880, 28267212608,
  26824930560, 25377596736, 23925211136, 22467773760, 21005284608, 19537743680, 18065150976, 16587506496, 15104810240, 13617062208,
  12124262400, 10626410816, 9123507456, 7615552320, 6102545408, 4584486720, 3061376256, 1533214016, 0]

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
[0, 219308915, 437898292, 655768127, 872918417, 1089349159, 1305060350, 1520051987, 1734324067, 1947876588,
  2160709546, 2372822940, 2584216766, 2794891023, 3004845708, 3214080819, 3422596355, 3630392314, 3837468694, 4043825495,
  4249462715, 4454380354, 4658578410, 4862056884, 5064815776, 5266855085, 5468174812, 5668774958, 5868655524, 6067816510,
  6266257919, 6463979752, 6660982011, 6857264698, 7052827816, 7247671367, 7441795355, 7635199783, 7827884655, 8019849974,
  8211095745, 8401621973, 8591428662, 8780515817, 8968883444, 9156531548, 9343460135, 9529669211, 9715158782, 9899928855,
  10083979436, 10267310532, 10449922151, 10631814299, 10812986984, 10993440214, 11173173997, 11352188340, 11530483251, 11708058738,
  11884914809, 12061051473, 12236468737, 12411166610, 12585145099, 12758404213, 12930943959, 13102764345, 13273865379, 13444247068,
  13613909419, 13782852439, 13951076134, 14118580511, 14285365576, 14451431334, 14616777790, 14781404948, 14945312812, 15108501386,
  15270970671, 15432720670, 15593751383, 15754062810, 15913654950, 16072527801, 16230681360, 16388115622, 16544830582, 16700826232,
  16856102564, 17010659568, 17164497231, 17317615540, 17470014480, 17621694034, 17772654185, 17922894915, 18072416203, 18221218030,
  18369300374, 18516663214, 18663306529, 18809230296, 18954434493, 19098919097, 19242684086, 19385729437, 19528055128, 19669661138,
  19810547444, 19950714026, 20090160863, 20228887935, 20366895223, 20504182708, 20640750372, 20776598199, 20911726172, 21046134276,
  21179822498, 21312790824, 21445039242, 21576567742, 21707376314, 21837464950, 21966833643, 22095482388, 22223411179, 22350620014,
  22477108891, 22602877810, 22727926772, 22852255779, 22975864836, 23098753948, 23220923122, 23342372367, 23463101693, 23583111111,
  23702400635, 23820970280, 23938820062, 24055949998, 24172360107, 24288050410, 24403020929, 24517271687, 24630802709, 24743614020,
  24855705648, 24967077621, 25077729968, 25187662720, 25296875908, 25405369565, 25513143725, 25620198422, 25726533691, 25832149568,
  25937046090, 26041223295, 26144681221, 26247419906, 26349439390, 26450739712, 26551320911, 26651183028, 26750326102, 26848750173,
  26946455281, 27043441465, 27139708765, 27235257220, 27330086868, 27424197747, 27517589895, 27610263347, 27702218138, 27793454303,
  27883971875, 27973770885, 28062851363, 28151213338, 28238856835, 28325781880, 28411988495, 28497476700, 28582246513, 28666297949,
  28749631020, 28832245735, 28914142100, 28995320118, 29075779788, 29155521104, 29234544058, 29312848637, 29390434823, 29467302593,
  29543451919, 29618882768, 29693595102, 29767588876, 29840864038, 29913420531, 29985258290, 30056377243, 30126777310, 30196458402,
  30265420423, 30333663266, 30401186815, 30467990944, 30534075516, 30599440382, 30664085381, 30728010338, 30791215064, 30853699355,
  30915462991, 30976505733, 31036827362, 31096427675, 31155306488, 31213463632, 31270898955, 31327612320, 31383603611, 31438872723,
  31493419565, 31547244061, 31600346149, 31652725780, 31704382919, 31755317544, 31805529645, 31855019224, 31903786294, 31951830881,
  31999153020, 32045752759, 32091630154, 32136785271, 32181218187, 32224928986, 32267917762, 32310184617, 32351729661, 32392553011,
  32432654792, 32472035136, 32510694182, 32548632074, 32585848962, 32622345002, 32658120356, 32693175189, 32727509671, 32761123976,
  32794018282, 32826192771, 32857647632, 32888383068, 32918399282, 32947696478, 32976274862, 33004134640, 33031276018, 33057699203,
  33083404399, 33108391816, 33132661662, 33156214143, 33179049462, 33201167821, 33222569416, 33243254443, 33263223093, 33282475553,
  33301012006, 33318832630, 33335937599, 33352327081, 33368001238, 33382960227, 33397204197, 33410733294, 33423547657, 33435647417,
  33447032697, 33457703610, 33467660260, 33476902743, 33485431144, 33493245537, 33500345984, 33506732537, 33512405237, 33517364111,
  33521609173, 33525140423, 33527957850, 33530061429, 33531451116, 33532126854, 33532088569, 33531336168, 33529869544, 33527688568,
  33524793096, 33521182961, 33516857977, 33511817938, 33506062614, 33499591753, 33492405080, 33484502295, 33475883072, 33466547059,
  33456493877, 33445723117, 33434234341, 33422027082, 33409100839, 33395455079, 33381089232, 33366002692, 33350194814, 33333664913,
  33316412263, 33298436093, 33279735585, 33260309874, 33240158043, 33219279122, 33197672081, 33175335832, 33152269221, 33128471025,
  33103939948, 33078674616, 33052673570, 33025935258, 32998458029, 32970240123, 32941279657, 32911574615, 32881122827, 32849921950,
  32817969428, 32785267384, 32751817986, 32717623282, 32682685159, 32647005549, 32610586348, 32573430135, 32535538129, 32496912155,
  32457554003, 32417465426, 32376648137, 32335103815, 32292834099, 32249840592, 32206124814, 32161688292, 32116532517, 32070658942,
  32024068981, 31976764011, 31928745322, 31880014216, 31830571955, 31780419764, 31729558828, 31677990244, 31625715120, 31572734525,
  31519049489, 31464661002, 31409570015, 31353777438, 31297284142, 31240090904, 31182198513, 31123607717, 31064319224, 31004333700,
  30943651769, 30882274688, 30820204230, 30757440759, 30693984711, 30629836363, 30564995947, 30499463768, 30433239967, 30366324639,
  30298718564, 30230421738, 30161434109, 30091755577, 30021385994, 29950325162, 29878572833, 29806128841, 29732992835, 29659164411,
  29584643114, 29509428571, 29433520216, 29356917428, 29279619671, 29201626208, 29122936685, 29043550390, 28963466400, 28882683730,
  28801201330, 28719018086, 28636132977, 28552544754, 28468252096, 28383253613, 28297547842, 28211133417, 28124008722, 28036172061,
  27947621658, 27858355919, 27768373036, 27677670713, 27586246984, 27494099694, 27401226419, 27307624952, 27213292642, 27118227129,
  27022425500, 26925885026, 26828602780, 26730575695, 26631800607, 26532274188, 26431992941, 26330953250, 26229151344, 26126583295,
  26023245020, 25919132221, 25814240600, 25708565468, 25602101927, 25494844859, 25386788909, 25277928470, 25168257673, 25057770358,
  24946460063, 24834319997, 24721343102, 24607521822, 24492848182, 24377313755, 24260909612, 24143626272, 24025453647, 23906380969,
  23786396740, 23665488542, 23543642968, 23420845468, 23297080146, 23172329515, 23046574134, 22919792159, 22791958679, 22663043997,
  22533653667, 22403795611, 22273456450, 22142617200, 22011285802, 21879459375, 21747228615, 21614419221, 21481111480, 21347302379,
  21212988866, 21078167845, 20942836179, 20806990685, 20670628138, 20533739362, 20396326945, 20258387518, 20119917665, 19980913918,
  19841372758, 19701284422, 19560651483, 19419470260, 19277737027, 19135447975, 18992592783, 18849174010, 18705187692, 18560629774,
  18415496147, 18269782635, 18123484996, 17976598913, 17829113073, 17681029948, 17532345000, 17383053610, 17233151078, 17082632623,
  16931581151, 16780065040, 16627902952, 16475104499, 16321649402, 16167532160, 16012762561, 15857319517, 15701197235, 15544484831,
  15387081113, 15228979900, 15070174916, 14910659723, 14750427766, 14589472368, 14427803826, 14265397977, 14102247700, 13938345679,
  13773702469, 13608292389, 13442107650, 13275158960, 13107419381, 12938938106, 12769668276, 12599581635, 12428669178, 12256921627,
  12084329486, 11910903865, 11736613853, 11561449168, 11385399270, 11208453278, 11030622504, 10851872934, 10672192711, 10491569647,
  10310025484, 10127531072, 9944021028, 9759535900, 9574049216, 9387523861, 9199985694, 9011374555, 8821725868, 8630965238,
  8439113865, 8246142959, 8052031696, 7856764166, 7660316096, 7462662009, 7263783007, 7063655456, 6862254857, 6659557485,
  6455531029, 6250171453, 6043423426, 5835255119, 5625632974, 5414521257, 5201881773, 4987674742, 4771856609, 4554381949,
  4335201423, 4114273585, 3891526571, 3666898583, 3440322592, 3211725076, 2981025346, 2748134977, 2512955407, 2275381076,
  2035280889, 1792513881, 1546917950, 1298303510, 1046448040, 791079880, 531867252, 268389689, 0]

private def eVec130 : List Nat :=
[0, 7187912, 14358658, 21512077, 28648012, 35766304, 42866796, 49949332, 57013756, 64059915,
  71087653, 78096820, 85087262, 92058829, 99011371, 105944738, 112858783, 119753358, 126628317, 133483514,
  140318804, 147134043, 153929090, 160703801, 167458036, 174191655, 180904518, 187596487, 194267425, 200917196,
  207545663, 214152692, 220738150, 227301904, 233843822, 240363773, 246861627, 253337255, 259790529, 266221321,
  272629506, 279014959, 285377554, 291717169, 298033680, 304326967, 310596909, 316843386, 323066279, 329265471,
  335440844, 341592283, 347719673, 353822900, 359901851, 365956413, 371986475, 377991927, 383972661, 389928567,
  395859537, 401765467, 407646249, 413501780, 419331955, 425136673, 430915831, 436669329, 442397066, 448098944,
  453774864, 459424730, 465048446, 470645917, 476217047, 481761744, 487279916, 492771471, 498236319, 503674369,
  509085534, 514469726, 519826858, 525156844, 530459600, 535735041, 540983084, 546203648, 551396651, 556562012,
  561699653, 566809495, 571891461, 576945474, 581971458, 586969339, 591939042, 596880496, 601793628, 606678368,
  611534644, 616362389, 621161534, 625932013, 630673759, 635386706, 640070791, 644725951, 649352123, 653949247,
  658517261, 663056107, 667565726, 672046061, 676497055, 680918654, 685310803, 689673448, 694006538, 698310020,
  702583845, 706827963, 711042325, 715226884, 719381594, 723506409, 727601285, 731666178, 735701045, 739705846,
  743680539, 747625084, 751539444, 755423581, 759277458, 763101038, 766894289, 770657175, 774389664, 778091724,
  781763324, 785404434, 789015026, 792595071, 796144542, 799663413, 803151658, 806609255, 810036178, 813432407,
  816797919, 820132693, 823436711, 826709953, 829952402, 833164041, 836344854, 839494825, 842613941, 845702189,
  848759555, 851786029, 854781599, 857746257, 860679993, 863582799, 866454668, 869295594, 872105571, 874884595,
  877632662, 880349769, 883035914, 885691097, 888315315, 890908571, 893470865, 896002199, 898502576, 900972001,
  903410476, 905818008, 908194603, 910540267, 912855008, 915138835, 917391756, 919613782, 921804924, 923965192,
  926094599, 928193157, 930260881, 932297785, 934303884, 936279194, 938223731, 940137513, 942020557, 943872882,
  945694509, 947485456, 949245744, 950975395, 952674431, 954342875, 955980750, 957588080, 959164890, 960711205,
  962227052, 963712456, 965167446, 966592049, 967986294, 969350209, 970683825, 971987172, 973260280, 974503182,
  975715910, 976898496, 978050974, 979173379, 980265748, 981328119, 982360531, 983363023, 984335637, 985278415,
  986191401, 987074639, 987928175, 988752056, 989546329, 990311044, 991046249, 991751996, 992428337, 993075324,
  993693010, 994281451, 994840702, 995370819, 995871858, 996343879, 996786940, 997201101, 997586421, 997942963,
  998270788, 998569959, 998840539, 999082593, 999296185, 999481381, 999638248, 999766852, 999867261, 999939542,
  999983765, 1000000000, 999988316, 999948783, 999881474, 999786459, 999663811, 999513602, 999335907, 999130798,
  998898350, 998638638, 998351737, 998037723, 997696672, 997328660, 996933764, 996512062, 996063632, 995588552,
  995086900, 994558755, 994004196, 993423304, 992816158, 992182839, 991523427, 990838002, 990126647, 989389443,
  988626471, 987837814, 987023554, 986183774, 985318556, 984427983, 983512139, 982571108, 981604972, 980613817,
  979597725, 978556782, 977491071, 976400678, 975285688, 974146184, 972982253, 971793980, 970581450, 969344748,
  968083961, 966799173, 965490472, 964157942, 962801670, 961421742, 960018244, 958591263, 957140885, 955667196,
  954170282, 952650231, 951107129, 949541063, 947952118, 946340382, 944705942, 943048883, 941369294, 939667260,
  937942868, 936196206, 934427359, 932636414, 930823458, 928988578, 927131861, 925253392, 923353258, 921431546,
  919488342, 917523733, 915537805, 913530644, 911502337, 909452969, 907382626, 905291396, 903179362, 901046612,
  898893231, 896719377, 894525209, 892310882, 890076552, 887822372, 885548495, 883255072, 880942255, 878610191,
  876259030, 873888918, 871500000, 869092423, 866666328, 864221858, 861759156, 859278360, 856779611, 854263046,
  851728803, 849177017, 846607823, 844021355, 841417747, 838797129, 836159634, 833505390, 830834526, 828147171,
  825443451, 822723492, 819987419, 817235355, 814467425, 811683750, 808884451, 806069648, 803239461, 800394007,
  797533405, 794657771, 791767220, 788861867, 785941826, 783007211, 780058133, 777094703, 774117032, 771125229,
  768119403, 765099662, 762066114, 759018863, 755958016, 752883677, 749795950, 746694939, 743580744, 740453468,
  737313211, 734160073, 730994153, 727815549, 724624360, 721420681, 718204610, 714976240, 711735667, 708482985,
  705218287, 701941665, 698653211, 695353016, 692041171, 688717764, 685382885, 682036623, 678679064, 675310295,
  671930404, 668539474, 665137592, 661724842, 658301307, 654867070, 651422213, 647966818, 644500967, 641024739,
  637538214, 634041472, 630534592, 627017650, 623490725, 619953894, 616407232, 612850815, 609284719, 605709017,
  602123784, 598529093, 594925017, 591311627, 587688996, 584057194, 580416293, 576766362, 573107470, 569439687,
  565763081, 562077720, 558383670, 554681000, 550969775, 547250061, 543521924, 539785427, 536040637, 532287615,
  528526426, 524757132, 520979797, 517194481, 513401245, 509600152, 505791262, 501974633, 498150327, 494318402,
  490486477, 486654552, 482822627, 478990702, 475158777, 471326852, 467494927, 463663002, 459831077, 455999152,
  452167227, 448335302, 444503377, 440671452, 436839527, 433007602, 429175677, 425343752, 421511827, 417679902,
  413847977, 410016052, 406184127, 402352202, 398520277, 394688352, 390856427, 387024502, 383192577, 379360652,
  375528727, 371696802, 367864877, 364032952, 360201027, 356369102, 352537177, 348705252, 344873327, 341041402,
  337209477, 333377552, 329545627, 325713702, 321881777, 318049852, 314217927, 310386002, 306554077, 302722152,
  298890227, 295058302, 291226376, 287394450, 283562524, 279730598, 275898672, 272066746, 268234820, 264402894,
  260570968, 256739042, 252907116, 249075190, 245243264, 241411338, 237579412, 233747486, 229915560, 226083634,
  222251708, 218419782, 214587856, 210755930, 206924004, 203092078, 199260152, 195428226, 191596300, 187764374,
  183932448, 180100522, 176268596, 172436670, 168604744, 164772818, 160940892, 157108966, 153277040, 149445114,
  145613188, 141781262, 137949336, 134117410, 130285484, 126453558, 122621632, 118789706, 114957780, 111125854,
  107293928, 103462002, 99630076, 95798150, 91966224, 88134298, 84302372, 80470446, 76638520, 72806594,
  68974668, 65142742, 61310816, 57478890, 53646964, 49815038, 45983112, 42151186, 38319260, 34487334,
  30655408, 26823482, 22991556, 19159630, 15327704, 11495778, 7663852, 3831926, 0]

private def u130 : List Nat :=
[0, 219308916, 437898293, 655768128, 872918419, 1089349161, 1305060352, 1520051990, 1734324070, 1947876591,
  2160709549, 2372822944, 2584216770, 2794891027, 3004845713, 3214080824, 3422596360, 3630392319, 3837468700, 4043825501,
  4249462721, 4454380361, 4658578417, 4862056891, 5064815783, 5266855093, 5468174820, 5668774966, 5868655532, 6067816519,
  6266257928, 6463979761, 6660982021, 6857264708, 7052827826, 7247671377, 7441795366, 7635199794, 7827884666, 8019849985,
  8211095757, 8401621985, 8591428674, 8780515829, 8968883457, 9156531561, 9343460148, 9529669224, 9715158796, 9899928869,
  10083979450, 10267310547, 10449922166, 10631814314, 10812986999, 10993440230, 11173174013, 11352188356, 11530483267, 11708058754,
  11884914826, 12061051490, 12236468754, 12411166627, 12585145117, 12758404231, 12930943977, 13102764363, 13273865398, 13444247087,
  13613909438, 13782852458, 13951076154, 14118580531, 14285365596, 14451431354, 14616777810, 14781404969, 14945312833, 15108501407,
  15270970692, 15432720692, 15593751405, 15754062832, 15913654972, 16072527823, 16230681383, 16388115645, 16544830605, 16700826255,
  16856102588, 17010659592, 17164497255, 17317615564, 17470014504, 17621694059, 17772654210, 17922894940, 18072416228, 18221218055,
  18369300400, 18516663240, 18663306555, 18809230322, 18954434519, 19098919124, 19242684113, 19385729464, 19528055155, 19669661165,
  19810547471, 19950714054, 20090160891, 20228887963, 20366895251, 20504182736, 20640750401, 20776598228, 20911726201, 21046134305,
  21179822527, 21312790853, 21445039272, 21576567772, 21707376344, 21837464980, 21966833673, 22095482418, 22223411210, 22350620045,
  22477108922, 22602877841, 22727926803, 22852255810, 22975864868, 23098753980, 23220923154, 23342372399, 23463101725, 23583111143,
  23702400668, 23820970313, 23938820095, 24055950031, 24172360140, 24288050443, 24403020962, 24517271721, 24630802743, 24743614054,
  24855705682, 24967077655, 25077730002, 25187662754, 25296875943, 25405369600, 25513143760, 25620198457, 25726533726, 25832149603,
  25937046125, 26041223330, 26144681257, 26247419942, 26349439426, 26450739748, 26551320947, 26651183064, 26750326138, 26848750209,
  26946455317, 27043441502, 27139708802, 27235257257, 27330086905, 27424197784, 27517589932, 27610263384, 27702218175, 27793454340,
  27883971913, 27973770923, 28062851401, 28151213376, 28238856873, 28325781918, 28411988533, 28497476738, 28582246551, 28666297987,
  28749631058, 28832245774, 28914142139, 28995320157, 29075779827, 29155521143, 29234544097, 29312848676, 29390434862, 29467302632,
  29543451958, 29618882807, 29693595141, 29767588915, 29840864078, 29913420571, 29985258330, 30056377283, 30126777350, 30196458442,
  30265420463, 30333663306, 30401186855, 30467990984, 30534075556, 30599440422, 30664085421, 30728010378, 30791215104, 30853699395,
  30915463032, 30976505774, 31036827403, 31096427716, 31155306529, 31213463673, 31270898996, 31327612361, 31383603652, 31438872764,
  31493419606, 31547244102, 31600346190, 31652725821, 31704382960, 31755317585, 31805529686, 31855019265, 31903786335, 31951830922,
  31999153061, 32045752800, 32091630195, 32136785312, 32181218228, 32224929027, 32267917803, 32310184658, 32351729702, 32392553052,
  32432654833, 32472035177, 32510694223, 32548632115, 32585849003, 32622345043, 32658120397, 32693175230, 32727509712, 32761124017,
  32794018323, 32826192812, 32857647673, 32888383109, 32918399323, 32947696519, 32976274903, 33004134681, 33031276059, 33057699244,
  33083404440, 33108391857, 33132661703, 33156214184, 33179049503, 33201167862, 33222569457, 33243254484, 33263223134, 33282475594,
  33301012047, 33318832671, 33335937640, 33352327122, 33368001279, 33382960268, 33397204238, 33410733335, 33423547698, 33435647458,
  33447032738, 33457703651, 33467660301, 33476902784, 33485431185, 33493245578, 33500346025, 33506732578, 33512405278, 33517364152,
  33521609214, 33525140464, 33527957891, 33530061470, 33531451156, 33532126894, 33532088609, 33531336208, 33529869584, 33527688608,
  33524793136, 33521183001, 33516858017, 33511817978, 33506062654, 33499591793, 33492405120, 33484502335, 33475883112, 33466547099,
  33456493917, 33445723157, 33434234380, 33422027121, 33409100878, 33395455118, 33381089271, 33366002731, 33350194853, 33333664952,
  33316412302, 33298436132, 33279735624, 33260309913, 33240158082, 33219279161, 33197672120, 33175335870, 33152269259, 33128471063,
  33103939986, 33078674654, 33052673608, 33025935296, 32998458067, 32970240161, 32941279695, 32911574653, 32881122865, 32849921987,
  32817969465, 32785267421, 32751818023, 32717623319, 32682685196, 32647005586, 32610586385, 32573430172, 32535538166, 32496912192,
  32457554039, 32417465462, 32376648173, 32335103851, 32292834135, 32249840628, 32206124850, 32161688328, 32116532553, 32070658978,
  32024069016, 31976764046, 31928745357, 31880014251, 31830571990, 31780419799, 31729558863, 31677990279, 31625715155, 31572734559,
  31519049523, 31464661036, 31409570049, 31353777472, 31297284176, 31240090938, 31182198547, 31123607751, 31064319257, 31004333733,
  30943651802, 30882274721, 30820204263, 30757440792, 30693984744, 30629836396, 30564995979, 30499463800, 30433239999, 30366324671,
  30298718596, 30230421770, 30161434141, 30091755609, 30021386025, 29950325193, 29878572864, 29806128872, 29732992866, 29659164442,
  29584643145, 29509428602, 29433520246, 29356917458, 29279619701, 29201626238, 29122936715, 29043550420, 28963466430, 28882683760,
  28801201359, 28719018115, 28636133006, 28552544783, 28468252125, 28383253642, 28297547871, 28211133445, 28124008750, 28036172089,
  27947621686, 27858355947, 27768373064, 27677670741, 27586247011, 27494099721, 27401226446, 27307624979, 27213292669, 27118227156,
  27022425527, 26925885052, 26828602806, 26730575721, 26631800633, 26532274214, 26431992967, 26330953276, 26229151369, 26126583320,
  26023245045, 25919132246, 25814240625, 25708565493, 25602101952, 25494844883, 25386788933, 25277928494, 25168257697, 25057770382,
  24946460087, 24834320021, 24721343125, 24607521845, 24492848205, 24377313778, 24260909635, 24143626295, 24025453669, 23906380991,
  23786396762, 23665488564, 23543642990, 23420845490, 23297080168, 23172329536, 23046574155, 22919792180, 22791958700, 22663044018,
  22533653688, 22403795631, 22273456470, 22142617220, 22011285822, 21879459395, 21747228635, 21614419241, 21481111499, 21347302398,
  21212988885, 21078167864, 20942836198, 20806990704, 20670628156, 20533739380, 20396326963, 20258387536, 20119917683, 19980913936,
  19841372775, 19701284439, 19560651500, 19419470277, 19277737044, 19135447992, 18992592800, 18849174026, 18705187708, 18560629790,
  18415496163, 18269782651, 18123485012, 17976598928, 17829113088, 17681029963, 17532345015, 17383053625, 17233151093, 17082632637,
  16931581165, 16780065054, 16627902966, 16475104513, 16321649416, 16167532174, 16012762574, 15857319530, 15701197248, 15544484844,
  15387081126, 15228979913, 15070174928, 14910659735, 14750427778, 14589472380, 14427803838, 14265397989, 14102247711, 13938345690,
  13773702480, 13608292400, 13442107661, 13275158971, 13107419392, 12938938116, 12769668286, 12599581645, 12428669188, 12256921637,
  12084329496, 11910903874, 11736613862, 11561449177, 11385399279, 11208453287, 11030622513, 10851872943, 10672192719, 10491569655,
  10310025492, 10127531080, 9944021036, 9759535908, 9574049223, 9387523868, 9199985701, 9011374562, 8821725875, 8630965245,
  8439113871, 8246142965, 8052031702, 7856764172, 7660316102, 7462662015, 7263783013, 7063655461, 6862254862, 6659557490,
  6455531034, 6250171458, 6043423431, 5835255123, 5625632978, 5414521261, 5201881777, 4987674746, 4771856613, 4554381952,
  4335201426, 4114273588, 3891526574, 3666898586, 3440322595, 3211725079, 2981025348, 2748134979, 2512955409, 2275381078,
  2035280891, 1792513883, 1546917951, 1298303511, 1046448041, 791079881, 531867253, 268389690, 0]

private def c170_out : List Nat :=
[0, 184625300, 368646885, 552064728, 734878804, 917089088, 1098695557, 1279698189, 1460096961, 1639891853,
  1819082845, 1997669919, 2175653056, 2353032238, 2529807450, 2705978676, 2881545901, 3056509112, 3230868295, 3404623438,
  3577774530, 3750321560, 3922264517, 4093603393, 4264338178, 4434468865, 4603995446, 4772917913, 4941236261, 5108950483,
  5276060574, 5442566529, 5608468342, 5773766010, 5938459528, 6102548893, 6266034101, 6428915148, 6591192032, 6752864749,
  6913933296, 7074397670, 7234257868, 7393513887, 7552165723, 7710213373, 7867656834, 8024496101, 8180731171, 8336362039,
  8491388699, 8645811147, 8799629376, 8952843379, 9105453150, 9257458680, 9408859960, 9559656980, 9709849730, 9859438198,
  10008422371, 10156802236, 10304577777, 10451748978, 10598315821, 10744278287, 10889636354, 11034390001, 11178539203, 11322083934,
  11465024166, 11607359869, 11749091010, 11890217556, 12030739470, 12170656712, 12309969241, 12448677013, 12586779980, 12724278092,
  12861171295, 12997459533, 13133142746, 13268220871, 13402693840, 13536561582, 13669824022, 13802481080, 13934532673, 14065978712,
  14196819103, 14327053747, 14456682541, 14585705374, 14714122130, 14841932687, 14969136916, 15095734681, 15221725838, 15347110235,
  15471887711, 15596058096, 15719621230, 15842576962, 15964925152, 16086665672, 16207798404, 16328323237, 16448240070, 16567548810,
  16686249371, 16804341676, 16921825655, 17038701247, 17154968397, 17270627058, 17385677190, 17500118761, 17613951744, 17727176120,
  17839791876, 17951799006, 18063197510, 18173987393, 18284168667, 18393741350, 18502705465, 18611061043, 18718808119, 18825946733,
  18932476930, 19038398761, 19143712281, 19248417550, 19352514632, 19456003595, 19558884512, 19661157460, 19762822520, 19863879776,
  19964329316, 20064171231, 20163405617, 20262032573, 20360052201, 20457464605, 20554269893, 20650468174, 20746059564, 20841044179,
  20935422136, 21029193555, 21122358558, 21214917268, 21306869812, 21398216317, 21488956912, 21579091728, 21668620896, 21757544549,
  21845862821, 21933575847, 22020683761, 22107186700, 22193084800, 22278378198, 22363067031, 22447151436, 22530631549, 22613507507,
  22695779445, 22777447500, 22858511806, 22938972498, 23018829709, 23098083571, 23176734215, 23254781770, 23332226365, 23409068125,
  23485307176, 23560943639, 23635977639, 23710409302, 23784238752, 23857466110, 23930091494, 24002115019, 24073536795, 24144356930,
  24214575528, 24284192691, 24353208518, 24421623103, 24489436534, 24556648896, 24623260269, 24689270726, 24754680337, 24819489165,
  24883697269, 24947304701, 25010311507, 25072717728, 25134523397, 25195728542, 25256333184, 25316337339, 25375741016, 25434544215,
  25492746931, 25550349148, 25607350844, 25663751988, 25719552541, 25774752454, 25829351669, 25883350119, 25936747727, 25989544406,
  26041740060, 26093334581, 26144327851, 26194719742, 26244510112, 26293698809, 26342285669, 26390270514, 26437653153, 26484433383,
  26530610987, 26576185733, 26621157375, 26665525652, 26709290287, 26752450988, 26795007445, 26836959333, 26878306307, 26919048004,
  26959184044, 26998714026, 27037637528, 27075954110, 27113663308, 27150764636, 27187257584, 27223141618, 27258416178, 27293080678,
  27327134503, 27360577010, 27393407526, 27425625345, 27457229728, 27488219901, 27518595053, 27548354334, 27577496851, 27606021668,
  27633927802, 27661214220, 27687879834, 27713923499, 27739344006, 27764140078, 27788310361, 27811853417, 27834767714, 27857051610,
  27878703332, 27899724318, 27920115986, 27939880099, 27959018569, 27977532741, 27995423943, 28012693459, 28029342579, 28045372574,
  28060784698, 28075580185, 28089760225, 28103326017, 28116278739, 28128619552, 28140349597, 28151469972, 28161981727, 28171885950,
  28181183762, 28189876157, 28197964083, 28205448581, 28212330643, 28218611271, 28224291589, 28229372504, 28233854876, 28237739573,
  28241027503, 28243719497, 28245816366, 28247318902, 28248227878, 28248544047, 28248268174, 28247401002, 28245943227, 28243895523,
  28241258576, 28238033053, 28234219662, 28229819030, 28224831667, 28219258127, 28213098945, 28206355185, 28199026880, 28191114535,
  28182618634, 28173539641, 28163877998, 28153634126, 28142808426, 28131401277, 28119413001, 28106843934, 28093694390, 28079964661,
  28065655017, 28050765706, 28035296917, 28019248852, 28002621692, 27985415593, 27967630689, 27949267052, 27930324769, 27910803902,
  27890704490, 27870026547, 27848770063, 27826935002, 27804521303, 27781528840, 27757957501, 27733807148, 27709077617, 27683768717,
  27657880231, 27631412429, 27604365984, 27576740496, 27548535625, 27519750914, 27490385875, 27460440082, 27429912987, 27398804010,
  27367113099, 27334839608, 27301982858, 27268542137, 27234516699, 27199905763, 27164708515, 27128924205, 27092551946, 27055590814,
  27018039847, 26979898151, 26941164687, 26901838375, 26861918204, 26821403012, 26780291931, 26738583825, 26696277396, 26653371303,
  26609864156, 26565754518, 26521041026, 26475722143, 26429796281, 26383261798, 26336116999, 26288360264, 26239989784, 26191003689,
  26141400050, 26091177075, 26040332813, 25988864939, 25936771380, 25884049919, 25830698134, 25776713769, 25722094228, 25666837138,
  25610939702, 25554399264, 25497213014, 25439378036, 25380891338, 25321749802, 25261950178, 25201489124, 25140363179, 25078568757,
  25016102154, 24952959497, 24889136912, 24824630221, 24759435085, 24693546991, 24626961243, 24559672946, 24491677001, 24422968081,
  24353540624, 24283388808, 24212506602, 24140887587, 24068525016, 23995411787, 23921540407, 23846902950, 23771491015, 23695295669,
  23618307408, 23540516011, 23461910483, 23382478936, 23302208431, 23221084787, 23139092297, 23056213373, 22972428015, 22887712155,
  22802608494, 22717115292, 22631292388, 22545167028, 22458644791, 22371723873, 22284398187, 22196670157, 22108537924, 22019999607,
  21931053307, 21841692716, 21751920285, 21661734053, 21571132039, 21480112241, 21388668113, 21296793026, 21204494022, 21111778228,
  21018625033, 20925027578, 20831002410, 20736542638, 20641650801, 20546348588, 20450600224, 20354398565, 20257746103, 20160650265,
  20063098846, 19965089416, 19866619507, 19767686641, 19668288298, 19568427033, 19468100296, 19367300334, 19266024491, 19164275355,
  19062050237, 18959357058, 18856182435, 18752507382, 18648339837, 18543676917, 18438609315, 18332962727, 18226817436, 18120170427,
  18013018645, 17905358991, 17797188324, 17688503459, 17579301167, 17469572269, 17359319350, 17248539038, 17137227912, 17025382501,
  16912999283, 16800068491, 16686592695, 16572568209, 16457991304, 16342858167, 16227158473, 16110894777, 15994063110, 15876659412,
  15758679571, 15640119408, 15520974674, 15401241049, 15280907214, 15159975637, 15038441775, 14916301004, 14793548619, 14670179833,
  14546277547, 14421910134, 14296896249, 14171245500, 14044937601, 13917967046, 13790343617, 13662046218, 13533069050, 13403501223,
  13273241538, 13142283807, 13010621747, 12878248913, 12745158742, 12611344549, 12476816623, 12341550794, 12205539931, 12068776710,
  11931271677, 11792999143, 11653951308, 11514138871, 11373534883, 11232188528, 11090052936, 10947099840, 10803320223, 10658704796,
  10513244051, 10366949085, 10219788974, 10071753423, 9922831877, 9773013442, 9622309413, 9470685762, 9318130616, 9164631769,
  9010210946, 8854838978, 8698450464, 8541085932, 8382718889, 8223312198, 8062891696, 7901397199, 7738864106, 7575217995,
  7410480040, 7244621420, 7077621282, 6909463683, 6740124316, 6569577668, 6397804803, 6224782046, 6050484855, 5874889458,
  5697963495, 5519702877, 5340052217, 5158979624, 4976451474, 4792431961, 4606882812, 4419764163, 4231032366, 4040641893,
  3848543293, 3654694993, 3459024989, 3261471325, 3061966793, 2860437667, 2656803021, 2450974154, 2242852179, 2032331146,
  1819279482, 1603555625, 1384996705, 1163412114, 938577899, 710220250, 478003807, 241500942, 0]

private def c171_out : List Nat :=
[0, 183097006, 365595617, 547495823, 728797615, 909500985, 1089605926, 1269112431, 1448020495, 1626330112,
  1804041279, 1981153991, 2157668245, 2333584040, 2508901373, 2683620244, 2857740653, 3031262600, 3204186085, 3376511110,
  3548237678, 3719365790, 3889895450, 4059826661, 4229159428, 4397893754, 4566029644, 4733567103, 4900506137, 5066846751,
  5232588951, 5397732742, 5562278131, 5726225125, 5889573729, 6052323950, 6214475795, 6376029269, 6536984379, 6697341132,
  6857099533, 7016259588, 7174821303, 7332784683, 7490149732, 7646916456, 7803084858, 7958654942, 8113626711, 8268000167,
  8421775311, 8574952145, 8727530669, 8879510881, 9030892781, 9181676365, 9331861630, 9481448571, 9630437182, 9778827455,
  9926619382, 10073812952, 10220408154, 10366404975, 10511803400, 10656603412, 10800804993, 10944408122, 11087412777, 11229818933,
  11371626563, 11512835638, 11653446127, 11793457995, 11932871206, 12071685720, 12209901494, 12347518483, 12484536638, 12620955907,
  12756776234, 12891997560, 13026619821, 13160642951, 13294066879, 13426891529, 13559116821, 13690742670, 13821768986, 13952195674,
  14082022634, 14211249759, 14339876936, 14467904047, 14595330966, 14722157560, 14848383689, 14974009204, 15099033948, 15223457753,
  15347280463, 15470501928, 15593122012, 15715140588, 15836557540, 15957372758, 16077586142, 16197197599, 16316207044, 16434614399,
  16552419595, 16669622569, 16786223266, 16902221637, 17017617641, 17132411244, 17246602418, 17360191141, 17473177397, 17585561178,
  17697342480, 17808521306, 17919097664, 18029071567, 18138443036, 18247212096, 18355378778, 18462943117, 18569905155, 18676264936,
  18782022510, 18887177932, 18991731260, 19095682557, 19199031888, 19301779325, 19403924942, 19505468816, 19606411029, 19706751665,
  19806490812, 19905628562, 20004165010, 20102100252, 20199434387, 20296167518, 20392299752, 20487831196, 20582761959, 20677092153,
  20770821890, 20863951286, 20956480458, 21048409524, 21139738604, 21230467819, 21320597291, 21410127143, 21499057499, 21587388485,
  21675120225, 21762252846, 21848786474, 21934721235, 22020057256, 22104794664, 22188933585, 22272474144, 22355416468, 22437760681,
  22519506907, 22600655270, 22681205892, 22761158894, 22840514396, 22919272516, 22997433371, 23074997076, 23151963745, 23228333489,
  23304106420, 23379282653, 23453862300, 23527845472, 23601232274, 23674022809, 23746217177, 23817815474, 23888817791, 23959224220,
  24029034846, 24098249753, 24166869017, 24234892711, 24302320903, 24369153655, 24435391024, 24501033063, 24566079818, 24630531329,
  24694387631, 24757648753, 24820314717, 24882385539, 24943861229, 25004741790, 25065027220, 25124717508, 25183812637, 25242312580,
  25300217304, 25357526766, 25414240915, 25470359692, 25525883027, 25580810842, 25635143050, 25688879553, 25742020243, 25794565001,
  25846513699, 25897866198, 25948622346, 25998781981, 26048344927, 26097310997, 26145679990, 26193451692, 26240625876, 26287202301,
  26333180711, 26378560836, 26423342389, 26467525068, 26511108556, 26554092516, 26596476596, 26638260425, 26679443614, 26720025753,
  26760006413, 26799385145, 26838161478, 26876334918, 26913904949, 26950871029, 26987232591, 27022989043, 27058139764, 27092684105,
  27126621386, 27159950897, 27192671893, 27224783597, 27256285192, 27287175824, 27317454598, 27347120574, 27376172767, 27404610141,
  27432431608, 27459636021, 27486222172, 27512188783, 27537534502, 27562257894, 27586357429, 27609831470, 27632678249, 27654899177,
  27676495646, 27697469030, 27717821045, 27737553555, 27756667863, 27775165252, 27793046963, 27810314244, 27826968324, 27843010414,
  27858441707, 27873263352, 27887476506, 27901082308, 27914081878, 27926476317, 27938266684, 27949453990, 27960039283, 27970023647,
  27979408038, 27988193366, 27996380633, 28003970795, 28010964818, 28017363787, 28023168574, 28028380002, 28032998905, 28037026156,
  28040462550, 28043308864, 28045565855, 28047234263, 28048314808, 28048808220, 28048715211, 28048036443, 28046772558, 28044924210,
  28042492034, 28039476707, 28035878823, 28031698863, 28026937350, 28021594789, 28015672211, 28009169622, 28002087497, 27994426292,
  27986186441, 27977368358, 27967972436, 27957999047, 27947448542, 27936321217, 27924617381, 27912337320, 27899481301, 27886049566,
  27872042338, 27857459780, 27842302069, 27826569360, 27810261785, 27793379454, 27775922414, 27757890727, 27739284433, 27720103547,
  27700348059, 27680017936, 27659113120, 27637633528, 27615579012, 27592949438, 27569744646, 27545964452, 27521608643, 27496676981,
  27471169714, 27445087488, 27418429884, 27391196543, 27363386989, 27335000717, 27306037281, 27276496115, 27246376622, 27215678730,
  27184401776, 27152545064, 27120107865, 27087089417, 27053488925, 27019305558, 26984538551, 26949187002, 26913249972, 26876726486,
  26839615635, 26801916365, 26763627584, 26724748268, 26685277241, 26645213622, 26604556261, 26563303850, 26521455035, 26479008416,
  26435962545, 26392316049, 26348067380, 26303214941, 26257757081, 26211692095, 26165018355, 26117734044, 26069837284, 26021326138,
  25972198808, 25922453334, 25872087387, 25821098888, 25769485614, 25717245140, 25664375204, 25610873207, 25556736772, 25501963100,
  25446549532, 25390493257, 25333791358, 25276440841, 25218438589, 25159781353, 25100465792, 25040488447, 24979845736, 24918533957,
  24856549242, 24793887721, 24730545223, 24666517416, 24601799795, 24536387672, 24470276164, 24403460182, 24335934412, 24267693305,
  24198731056, 24129041649, 24058618684, 23987455435, 23915544823, 23842879378, 23769451201, 23695251922, 23620272639, 23544503885,
  23467935477, 23390556465, 23312355010, 23233318227, 23153431998, 23072680685, 22991046782, 22908510382, 22825047536, 22741198620,
  22656961903, 22572335645, 22487379685, 22402121269, 22316465976, 22230412002, 22143953260, 22057092174, 21969826885, 21882155512,
  21794076156, 21705582509, 21616677022, 21527357734, 21437622664, 21347469810, 21256892626, 21165884483, 21074452423, 20982603573,
  20890317322, 20797586811, 20704428587, 20610835759, 20516810866, 20422375597, 20327494177, 20232159462, 20136373944, 20040145050,
  19943460575, 19846318089, 19748715124, 19650649202, 19552117803, 19453123482, 19353663689, 19253730671, 19153321772, 19052439580,
  18951081406, 18849255171, 18746947492, 18644139383, 18540838782, 18437042806, 18332842148, 18228062504, 18122784157, 18017004092,
  17910719254, 17803926544, 17696622821, 17588804900, 17480469552, 17371607598, 17262221623, 17152308255, 17041864073, 16930885606,
  16819369332, 16707305484, 16594696632, 16481539090, 16367829129, 16253562936, 16138730186, 16023333434, 15907368711, 15790831957,
  15673719060, 15556025841, 15437748051, 15318881370, 15199414479, 15079349846, 14958682928, 14837409101, 14715523660, 14593021818,
  14469986476, 14346486007, 14222339066, 14097555261, 13972114306, 13846010695, 13719254210, 13591823755, 13463713531, 13335012648,
  13205619907, 13075529120, 12944734004, 12813228114, 12681004887, 12548057638, 12414396656, 12279997771, 12144853852, 12008957575,
  11872319486, 11734913896, 11596733005, 11457787512, 11318050468, 11177571057, 11036302409, 10894216257, 10751303584, 10607555101,
  10462961300, 10317533278, 10171240111, 10024071504, 9876016902, 9727065411, 9577228326, 9426471619, 9274783417, 9122151514,
  8968597635, 8814092611, 8658571041, 8502073453, 8344573354, 8186033607, 8026480049, 7865852496, 7704186347, 7541407180,
  7377536169, 7212544493, 7046411299, 6879120644, 6710648221, 6540968517, 6370062596, 6197906783, 6024476536, 5849748083,
  5673689064, 5496295390, 5317511674, 5137306025, 4955644818, 4772492249, 4587810044, 4401558339, 4213693486, 4024169957,
  3832938301, 3639956945, 3445153885, 3248467165, 3049829577, 2849167395, 2646399693, 2441437770, 2234182739, 2024528650,
  1812343930, 1597487017, 1379795041, 1159077394, 935110123, 707619418, 476269919, 240633998, 0]

private def c172_m0 : List Nat :=
[0, 181010867, 361429830, 541256908, 720492118, 899135479, 1077187010, 1254646731, 1431514661, 1607790822,
  1783475234, 1958567919, 2133068900, 2306978198, 2480295836, 2653021838, 2825156227, 2996699027, 3167650262, 3338009956,
  3507778135, 3676954822, 3845540043, 4013533823, 4180936188, 4347747163, 4513966773, 4679595043, 4844631999, 5009077666,
  5172932069, 5336195234, 5498867185, 5660947946, 5822437543, 5983335999, 6143643338, 6303359583, 6462484757, 6621018883,
  6778961982, 6936314076, 7093075185, 7249245330, 7404824529, 7559812801, 7714210164, 7868016634, 8021232227, 8173856958,
  8325890840, 8477333886, 8628186107, 8778447513, 8928118112, 9077197911, 9225686916, 9373585132, 9520892560, 9667609201,
  9813735054, 9959270116, 10104214382, 10248567845, 10392330495, 10535502321, 10678083309, 10820073443, 10961472703, 11102281068,
  11242498514, 11382125013, 11521160535, 11659605046, 11797458509, 11934720884, 12071392127, 12207472191, 12342961024, 12477858570,
  12612164770, 12745879559, 12879002868, 13011534624, 13143474748, 13274823155, 13405579756, 13535744456, 13665317153, 13794297738,
  13922686097, 14050482108, 14177685641, 14304296558, 14430314713, 14555739949, 14680572120, 14804811087, 14928456720, 15051508898,
  15173967509, 15295832453, 15417103639, 15537780981, 15657864403, 15777353834, 15896249212, 16014550482, 16132257594, 16249370507,
  16365889186, 16481813602, 16597143732, 16711879560, 16826021076, 16939568276, 17052521160, 17164879736, 17276644016, 17387814018,
  17498389764, 17608371282, 17717758605, 17826551772, 17934750827, 18042355817, 18149366794, 18255783815, 18361606940, 18466836233,
  18571471763, 18675513601, 18778961823, 18881816507, 18984077736, 19085745595, 19186820173, 19287301561, 19387189853, 19486485146,
  19585187541, 19683297139, 19780814045, 19877738365, 19974070210, 20069809691, 20164956921, 20259512013, 20353475084, 20446846251,
  20539625632, 20631813348, 20723409519, 20814414268, 20904827717, 20994649990, 21083881211, 21172521504, 21260570994, 21348029807,
  21434898067, 21521175899, 21606863428, 21691960779, 21776468075, 21860385440, 21943712997, 22026450867, 22108599171, 22190158029,
  22271127560, 22351507880, 22431299106, 22510501351, 22589114727, 22667139344, 22744575310, 22821422732, 22897681715, 22973352370,
  23048434802, 23122929115, 23196835409, 23270153780, 23342884320, 23415027119, 23486582261, 23557549830, 23627929905, 23697722561,
  23766927867, 23835545888, 23903576684, 23971020308, 24037876810, 24104146234, 24169828618, 24234923993, 24299432385, 24363353815,
  24426688295, 24489435832, 24551596427, 24613170074, 24674156761, 24734556469, 24794369170, 24853594828, 24912233400, 24970284834,
  25027749069, 25084626035, 25140915654, 25196617837, 25251732487, 25306259496, 25360198746, 25413550108, 25466313444, 25518488605,
  25570075429, 25621073743, 25671483361, 25721304086, 25770535707, 25819178001, 25867230730, 25914693643, 25961566474, 26007848942,
  26053540751, 26098641590, 26143151130, 26187069026, 26230394916, 26273128419, 26315269136, 26356816648, 26397770517, 26438130285,
  26477895471, 26517065573, 26555640065, 26593618397, 26630999995, 26667784256, 26703970552, 26739558226, 26774546591, 26808934929,
  26842722489, 26875908485, 26908492094, 26940472457, 26971848671, 27002619792, 27032784829, 27062342742, 27091292438, 27119632766,
  27147362515, 27174480406, 27200985084, 27226875113, 27252148963, 27276804998, 27300841454, 27324259697, 27347061078, 27369246928,
  27390818561, 27411777632, 27432125943, 27451864738, 27470995242, 27489518639, 27507436119, 27524748855, 27541458003, 27557564699,
  27573070037, 27587975119, 27602281029, 27615988834, 27629099582, 27641614277, 27653533878, 27664859381, 27675591817, 27685732091,
  27695281063, 27704239684, 27712608859, 27720389504, 27727582654, 27734189131, 27740209711, 27745645178, 27750496357, 27754763997,
  27758448827, 27761551558, 27764072883, 27766013476, 27767374022, 27768155187, 27768357588, 27767981823, 27767028502, 27765498216,
  27763391598, 27760709199, 27757451458, 27753618856, 27749211856, 27744231444, 27738677587, 27732550721, 27725851259, 27718579597,
  27710736108, 27702321145, 27693335042, 27683778111, 27673650609, 27662952806, 27651684952, 27639847276, 27627439984, 27614463260,
  27600917232, 27586802041, 27572117807, 27556864625, 27541042570, 27524651655, 27507691909, 27490163336, 27472065918, 27453399613,
  27434164353, 27414360049, 27393986584, 27373043779, 27351531468, 27329449460, 27306797539, 27283575463, 27259782963, 27235420253,
  27210487945, 27184985591, 27158912804, 27132269078, 27105053881, 27077266739, 27048907060, 27019974219, 26990468115, 26960388059,
  26929733329, 26898503171, 26866696799, 26834313392, 26801352095, 26767812118, 26733692536, 26698992387, 26663710672, 26627846460,
  26591398675, 26554366202, 26516747995, 26478542858, 26439749887, 26400367911, 26360395601, 26319831585, 26278674443, 26236922709,
  26194574989, 26151629719, 26108085283, 26063940014, 26019192190, 25973840166, 25927882108, 25881316123, 25834140260, 25786352704,
  25737951481, 25688934249, 25639298915, 25589043244, 25538164799, 25486661305, 25434530153, 25381768953, 25328374898, 25274345319,
  25219677395, 25164368201, 25108414736, 25051813875, 24994562362, 24936656852, 24878093879, 24818869857, 24758981082, 24698423682,
  24637193785, 24575287220, 24512699653, 24449426581, 24385463319, 24320804987, 24255446500, 24189382551, 24122607597, 24055115842,
  23986901280, 23917957522, 23848277856, 23777855218, 23706682158, 23634750796, 23562052785, 23488579249, 23414320749, 23339267137,
  23263407499, 23186730038, 23109221918, 23030869075, 22951655935, 22871565065, 22790576647, 22708666841, 22626372670, 22543692430,
  22460624389, 22377166807, 22293379523, 22209289782, 22124803164, 22039917866, 21954627799, 21868935389, 21782838776, 21696336079,
  21609425399, 21522100427, 21434363615, 21346213003, 21257646608, 21168662429, 21079253921, 20989414453, 20899151069, 20808470895,
  20717353319, 20625791483, 20533801935, 20441377782, 20348521564, 20255254971, 20161542227, 20067376188, 19972759346, 19877699128,
  19782183329, 19686209519, 19589775230, 19492877984, 19395515261, 19297689615, 19199398498, 19100634156, 19001393933, 18901680417,
  18801490919, 18700833360, 18599694357, 18498054924, 18395922999, 18293295699, 18190263716, 18086652747, 17982543076, 17877931687,
  17772815524, 17667191490, 17561056443, 17454407198, 17347240526, 17239547248, 17131329948, 17022585255, 16913309749, 16803499958,
  16693152359, 16582257187, 16470817010, 16358828143, 16246286857, 16133189340, 16019525265, 15905297188, 15790501141, 15675133063,
  15559188842, 15442664298, 15325555184, 15207857179, 15089558963, 14970663005, 14851164762, 14731059611, 14610342846, 14489009680,
  14367143014, 14244811221, 14121832956, 13998217827, 13873945548, 13749010613, 13623422803, 13497161024, 13370219476, 13242687269,
  13114463204, 12985541093, 12855914653, 12725577439, 12594522888, 12462744314, 12330252008, 12197021798, 12063046555, 11928318954,
  11792849541, 11656612627, 11519600412, 11381823594, 11243255226, 11103944491, 10963844518, 10822927042, 10681183045, 10538603238,
  10395178113, 10250918767, 10105794275, 9959794343, 9812908417, 9665125601, 9516457192, 9366869160, 9216349633, 9064886406,
  8912501203, 8759164855, 8604811961, 8449483049, 8293151626, 8135780555, 7977395673, 7817936795, 7657439321, 7495828829,
  7333126493, 7169303493, 7004338974, 6838216995, 6670913248, 6502402220, 6332664975, 6161677838, 5989416266, 5815856489,
  5640966146, 5464741148, 5287126107, 5108089133, 4927596602, 4745612708, 4562099179, 4377016150, 4190319973, 4001965120,
  3811902139, 3620089458, 3426455074, 3230937029, 3033468117, 2833974610, 2632375584, 2428582336, 2222495981, 2014010567,
  1802994523, 1589306286, 1372782986, 1153234015, 930435419, 704113390, 473932567, 239465322, 0]

private def c172_out : List Nat :=
[0, 181003596, 361415312, 541235166, 720463176, 899099360, 1077143738, 1254596330, 1431457156, 1607726236,
  1783403592, 1958489246, 2132983219, 2306885535, 2480196216, 2652915285, 2825042766, 2996578683, 3167523061, 3337875924,
  3507637296, 3676807203, 3845385670, 4013372722, 4180768384, 4347572682, 4513785641, 4679407287, 4844437645, 5008876740,
  5172724598, 5335981244, 5498646703, 5660721000, 5822204159, 5983096204, 6143397160, 6303107049, 6462225895, 6620753720,
  6778690546, 6936036394, 7092791286, 7248955241, 7404528279, 7559510418, 7713901675, 7867702068, 8020911612, 8173530322,
  8325558212, 8476995294, 8627841580, 8778097079, 8927761800, 9076835751, 9225318937, 9373211362, 9520513029, 9667223938,
  9813344088, 9958873476, 10103812098, 10248159946, 10391917011, 10535083282, 10677658744, 10819643381, 10961037175, 11101840104,
  11242052143, 11381673265, 11520703440, 11659142634, 11796990811, 11934247930, 12070913948, 12206988816, 12342472484, 12477364896,
  12611665992, 12745375708, 12878493975, 13011020719, 13142955861, 13274299318, 13405051000, 13535210811, 13664778650, 13793754409,
  13922137973, 14049929219, 14177128019, 14303734234, 14429747718, 14555168315, 14679995877, 14804230267, 14927871354, 15050919017,
  15173373145, 15295233638, 15416500403, 15537173357, 15657252422, 15776737528, 15895628612, 16013925619, 16131628501, 16248737216,
  16365251728, 16481172008, 16596498035, 16711229792, 16825367268, 16938910459, 17051859367, 17164213998, 17275974365, 17387140486,
  17497712383, 17607690084, 17717073622, 17825863036, 17934058369, 18041659669, 18148666988, 18255080383, 18360899913, 18466125644,
  18570757643, 18674795983, 18778240738, 18881091988, 18983349814, 19085014302, 19186085540, 19286563620, 19386448636, 19485740685,
  19584439867, 19682546284, 19780060041, 19876981244, 19973310004, 20069046431, 20164190639, 20258742741, 20352702853, 20446071093,
  20538847579, 20631032431, 20722625770, 20813627718, 20904038398, 20993857933, 21083086447, 21171724065, 21259770912, 21347227112,
  21434092791, 21520368074, 21606053085, 21691147949, 21775652790, 21859567731, 21942892894, 22025628402, 22107774375, 22189330933,
  22270298195, 22350676277, 22430465295, 22509665363, 22588276593, 22666299095, 22743732977, 22820578345, 22896835306, 22972503969,
  23047584440, 23122076822, 23195981216, 23269297717, 23342026418, 23414167408, 23485720772, 23556686593, 23627064951, 23696855919,
  23766059568, 23834675962, 23902705160, 23970147217, 24037002182, 24103270099, 24168951005, 24234044932, 24298551906, 24362471947,
  24425805068, 24488551276, 24550710572, 24612282949, 24673268396, 24733666893, 24793478412, 24852702918, 24911340367, 24969390707,
  25026853877, 25083729807, 25140018419, 25195719624, 25250833325, 25305359414, 25359297772, 25412648272, 25465410774, 25517585130,
  25569171177, 25620168743, 25670577642, 25720397676, 25769628634, 25818270293, 25866322416, 25913784750, 25960657030, 26006938976,
  26052630291, 26097730663, 26142239764, 26186157249, 26229482756, 26272215904, 26314356293, 26355903505, 26396857101, 26437216623,
  26476981591, 26516151502, 26554725830, 26592704026, 26630085514, 26666869693, 26703055934, 26738643580, 26773631943, 26808020306,
  26841807917, 26874993991, 26907577705, 26939558199, 26970934571, 27001705876, 27031871123, 27061429272, 27090379230, 27118719847,
  27146449911, 27173568142, 27200073187, 27225963608, 27251237876, 27275894355, 27299931280, 27323350019, 27346151921, 27368338317,
  27389910521, 27410870187, 27431219118, 27450958558, 27470089732, 27488613823, 27506532021, 27523845500, 27540555414, 27556662900,
  27572169052, 27587074971, 27601381742, 27615090430, 27628202084, 27640717708, 27652638262, 27663964740, 27674698174, 27684839468,
  27694389482, 27703349167, 27711719429, 27719501182, 27726695462, 27733303091, 27739324844, 27744761506, 27749613901, 27753882778,
  27757568866, 27760672876, 27763195501, 27765137414, 27766499301, 27767281827, 27767485610, 27767111247, 27766159348, 27764630504,
  27762525348, 27759844431, 27756588191, 27752757110, 27748351649, 27743372796, 27737820518, 27731695249, 27724997404, 27717727376,
  27709885540, 27701472249, 27692487837, 27682932615, 27672806840, 27662110783, 27650844693, 27639008798, 27626603305, 27613628399,
  27600084206, 27585970868, 27571288503, 27556037209, 27540217059, 27523828066, 27506870258, 27489343641, 27471248196, 27452583880,
  27433350626, 27413548344, 27393176918, 27372236168, 27350725928, 27328646008, 27305996191, 27282776235, 27258985871, 27234625313,
  27209695172, 27184195001, 27158124412, 27131482900, 27104269932, 27076485035, 27048127615, 27019197049, 26989693235, 26959615483,
  26928963072, 26897735248, 26865931224, 26833550180, 26800591260, 26767053675, 26732936499, 26698238771, 26662959491, 26627097728,
  26590652406, 26553622410, 26516006694, 26477804061, 26439013608, 26399634163, 26359664398, 26319102940, 26277948369, 26236199220,
  26193854098, 26150911439, 26107369628, 26063226996, 26018481822, 25973132461, 25927177078, 25880613782, 25833440620, 25785655777,
  25737257280, 25688242787, 25638610204, 25588357296, 25537481626, 25485980919, 25433852566, 25381094177, 25327702945, 25273676200,
  25219011122, 25163704786, 25107754190, 25051156210, 24993907590, 24936004984, 24877444927, 24818223832, 24758337994, 24697783543,
  24636556606, 24574653012, 24512068427, 24448798348, 24384838090, 24320182772, 24254827310, 24188766396, 24121994488, 24054505789,
  23986294294, 23917353613, 23847677035, 23777257496, 23706087544, 23634159301, 23561464418, 23487994021, 23413738670, 23338688216,
  23262831746, 23186157463, 23108652530, 23030302884, 22951092951, 22871005298, 22790020106, 22708113536, 22625822601, 22543145596,
  22460080790, 22376626443, 22292842394, 22208755889, 22124272507, 22039390445, 21954103614, 21868414439, 21782321061, 21695821600,
  21608914155, 21521592419, 21433858843, 21345711466, 21257148307, 21168167364, 21078762091, 20988925859, 20898665710, 20807988771,
  20716874431, 20625315831, 20533329519, 20440908602, 20348055620, 20254792263, 20161082755, 20066919951, 19972306344, 19877249361,
  19781736798, 19685766224, 19589335170, 19492441159, 19395081671, 19297259261, 19198971380, 19100210274, 19000973287, 18901263007,
  18801076745, 18700422421, 18599286654, 18497650456, 18395521767, 18292897703, 18189868956, 18086261223, 17982154787, 17877546634,
  17772433707, 17666812909, 17560681098, 17454035089, 17346871652, 17239181610, 17130967546, 17022226089, 16912953818, 16803147263,
  16692802900, 16581910964, 16470474023, 16358488392, 16245950342, 16132856061, 16019195222, 15904970381, 15790177569, 15674812727,
  15558871742, 15442350434, 15325244555, 15207549785, 15089254805, 14970362083, 14850867076, 14730765160, 14610051630, 14488721699,
  14366858269, 14244529711, 14121554682, 13997942788, 13873673745, 13748742046, 13623157472, 13496898929, 13369960617, 13242431646,
  13114210816, 12985291941, 12855668736, 12725334757, 12594283441, 12462508103, 12330019032, 12196792058, 12062820051, 11928095686,
  11792629509, 11656395830, 11519386850, 11381613268, 11243048136, 11103740636, 10963643899, 10822729658, 10680988897, 10538412326,
  10394990436, 10250734325, 10105613069, 9959616373, 9812733682, 9664954102, 9516288929, 9366704133, 9216187842, 9064727851,
  8912345884, 8759012772, 8604663114, 8449337438, 8293009250, 8135641415, 7977259768, 7817804126, 7657309888, 7495702632,
  7333003532, 7169183767, 7004222484, 6838103741, 6670803230, 6502295437, 6332561428, 6161577527, 5989319191, 5815762649,
  5640875542, 5464653780, 5287041975, 5108008237, 4927518942, 4745538284, 4562027991, 4376948198, 4190255257, 4001903640,
  3811843895, 3620034450, 3426403302, 3230888493, 3033422816, 2833932545, 2632336754, 2428546742, 2222463623, 2013981445,
  1802968636, 1589283635, 1372763571, 1153217836, 930422476, 704103682, 473926095, 239462086, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 608 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 478 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 102670068 103465960 1000000 tailC_130_1024 478 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 330075352969 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    330075352969 * 795892 ^ 100 ≤ 41 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 41 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 608, (runPrimalTours 608 130 1024 100 (gsInitList180 608)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 608) (b := 130) (epsP := 1024) (s_sub_b := 478) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 102670068) (bp := 103465960) (p := 795892) (q := 1000000)
    (D := 1000000000) (A := 330075352969) (B := 41) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 608 170 44000 8 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 438) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 608 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 437) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 608 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 436) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 608 172 44000 5 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 436) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 608 172 44000 19 c171_out = c172_out := by
  have ha0 : runPrimalTours 608 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 608 172 44000 19 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 608 172 44000 t c171_out) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 608 172 44000 14 5 c171_out).trans
        ((congrArg (runPrimalTours 608 172 44000 5) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 608 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 608 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 181002820 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 608 W14_D_FIN W14_EPS_172 (runCone 608 w14OuterCone c172_out) = 181002820 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 181002820 D24 (2201507 * 2201507) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 608 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 608 608 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 608 608 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 608, (gsSchedUQ24_180 608 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 608 w14OuterStages = (runPrimalTours 608 172 W14_EPS_172 19 (runPrimalTours 608 171 W14_EPS_172 2 (runPrimalTours 608 170 W14_EPS_172 8 (runPrimalTours 608 130 W14_EPS_PRE 100 (gsInitList180 608))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 608 w14OuterStages = (runPrimalTours 608 172 44000 19 (runPrimalTours 608 171 44000 2 (runPrimalTours 608 170 44000 8 (runPrimalTours 608 130 1024 100 (gsInitList180 608))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 608, (runPrimalTours 608 170 44000 8 (runPrimalTours 608 130 1024 100 (gsInitList180 608))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h_stage0_le r hr
  have h2 : ∀ r ≤ 608, (runPrimalTours 608 171 44000 2 (runPrimalTours 608 170 44000 8 (runPrimalTours 608 130 1024 100 (gsInitList180 608)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 608 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 608) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 608) (le_refl 608)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 608) (le_refl 608)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 181002820 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 608 W14_D_FIN W14_EPS_172
            (runCone 608 w14OuterCone (gsSchedUQ24_180 608 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 608 W14_D_FIN W14_EPS_172 (runCone 608 w14OuterCone c172_out) := hmono_n
      _ = 181002820 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((181002820 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2201507 * 2201507 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
