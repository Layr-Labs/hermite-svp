import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 496` Hermite Multiplier (`gamma = 828031 / 10000 = 82.803100`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x3 -> 171x4 -> 172x27` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `148191622` (`gamma_exact = 82.802189 <= 82.803100`).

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
def W14_GAMMA_NUM : Nat := 828031
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 3 W14_EPS_172
  , .primal 171 4 W14_EPS_172
  , .primal 172 27 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨172, 172, W14_EPS_172⟩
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
[0, 1250314560, 2495577344, 3735788352, 4970947584, 6201055040, 7426110720, 8646114624, 9861066752, 11070967104,
  12275815680, 13475612480, 14670357504, 15860050752, 17044692224, 18224281920, 19398819840, 20568305984, 21732740352, 22892122944,
  24046453760, 25195732800, 26339960064, 27479135552, 28613259264, 29742331200, 30866351360, 31985319744, 33099236352, 34208101184,
  35311914240, 36410675520, 37504385024, 38593042752, 39676648704, 40755202880, 41828705280, 42897155904, 43960554752, 45018901824,
  46072197120, 47120440640, 48163632384, 49201772352, 50234860544, 51262896960, 52285881600, 53303814464, 54316695552, 55324524864,
  56327302400, 57325028160, 58317702144, 59305324352, 60287894784, 61265413440, 62237880320, 63205295424, 64167658752, 65124970304,
  66077230080, 67024438080, 67966594304, 68903698752, 69835751424, 70762752320, 71684701440, 72601598784, 73513444352, 74420238144,
  75321980160, 76218670400, 77110308864, 77996895552, 78878430464, 79754913600, 80626344960, 81492724544, 82354052352, 83210328384,
  84061552640, 84907725120, 85748845824, 86584914752, 87415931904, 88241897280, 89062810880, 89878672704, 90689482752, 91495241024,
  92295947520, 93091602240, 93882205184, 94667756352, 95448255744, 96223703360, 96994099200, 97759443264, 98519735552, 99274976064,
  100025164800, 100770301760, 101510386944, 102245420352, 102975401984, 103700331840, 104420209920, 105135036224, 105844810752, 106549533504,
  107249204480, 107943823680, 108633391104, 109317906752, 109997370624, 110671782720, 111341143040, 112005451584, 112664708352, 113318913344,
  113968066560, 114612168000, 115251217664, 115885215552, 116514161664, 117138056000, 117756898560, 118370689344, 118979428352, 119583115584,
  120181751040, 120775334720, 121363866624, 121947346752, 122525775104, 123099151680, 123667476480, 124230749504, 124788970752, 125342140224,
  125890257920, 126433323840, 126971337984, 127504300352, 128032210944, 128555069760, 129072876800, 129585632064, 130093335552, 130595987264,
  131093587200, 131586135360, 132073631744, 132556076352, 133033469184, 133505810240, 133973099520, 134435337024, 134892522752, 135344656704,
  135791738880, 136233769280, 136670747904, 137102674752, 137529549824, 137951373120, 138368144640, 138779864384, 139186532352, 139588148544,
  139984712960, 140376225600, 140762686464, 141144095552, 141520452864, 141891758400, 142258012160, 142619214144, 142975364352, 143326462784,
  143672509440, 144013504320, 144349447424, 144680338752, 145006178304, 145326966080, 145642702080, 145953386304, 146259018752, 146559599424,
  146855128320, 147145605440, 147431030784, 147711404352, 147986726144, 148256996160, 148522214400, 148782380864, 149037495552, 149287558464,
  149532569600, 149772528960, 150007436544, 150237292352, 150462096384, 150681848640, 150896549120, 151106197824, 151310794752, 151510339904,
  151704833280, 151894274880, 152078664704, 152258002752, 152432289024, 152601523520, 152765706240, 152924837184, 153078916352, 153227943744,
  153371919360, 153510843200, 153644715264, 153773535552, 153897304064, 154016020800, 154129685760, 154238298944, 154341860352, 154440369984,
  154533827840, 154622233920, 154705588224, 154783890752, 154857141504, 154925340480, 154988487680, 155046583104, 155099626752, 155147618624,
  155190558720, 155228447040, 155261283584, 155289068352, 155311801344, 155329482560, 155342112000, 155349689664, 155352215552, 155349689664,
  155342112000, 155329482560, 155311801344, 155289068352, 155261283584, 155228447040, 155190558720, 155147618624, 155099626752, 155046583104,
  154988487680, 154925340480, 154857141504, 154783890752, 154705588224, 154622233920, 154533827840, 154440369984, 154341860352, 154238298944,
  154129685760, 154016020800, 153897304064, 153773535552, 153644715264, 153510843200, 153371919360, 153227943744, 153078916352, 152924837184,
  152765706240, 152601523520, 152432289024, 152258002752, 152078664704, 151894274880, 151704833280, 151510339904, 151310794752, 151106197824,
  150896549120, 150681848640, 150462096384, 150237292352, 150007436544, 149772528960, 149532569600, 149287558464, 149037495552, 148782380864,
  148522214400, 148256996160, 147986726144, 147711404352, 147431030784, 147145605440, 146855128320, 146559599424, 146259018752, 145953386304,
  145642702080, 145326966080, 145006178304, 144680338752, 144349447424, 144013504320, 143672509440, 143326462784, 142975364352, 142619214144,
  142258012160, 141891758400, 141520452864, 141144095552, 140762686464, 140376225600, 139984712960, 139588148544, 139186532352, 138779864384,
  138368144640, 137951373120, 137529549824, 137102674752, 136670747904, 136233769280, 135791738880, 135344656704, 134892522752, 134435337024,
  133973099520, 133505810240, 133033469184, 132556076352, 132073631744, 131586135360, 131093587200, 130595987264, 130093335552, 129585632064,
  129072876800, 128555069760, 128032210944, 127504300352, 126971337984, 126433323840, 125890257920, 125342140224, 124788970752, 124230749504,
  123667476480, 123099151680, 122525775104, 121947346752, 121363866624, 120775334720, 120181751040, 119583115584, 118979428352, 118370689344,
  117756898560, 117138056000, 116514161664, 115885215552, 115251217664, 114612168000, 113968066560, 113318913344, 112664708352, 112005451584,
  111341143040, 110671782720, 109997370624, 109317906752, 108633391104, 107943823680, 107249204480, 106549533504, 105844810752, 105135036224,
  104420209920, 103700331840, 102975401984, 102245420352, 101510386944, 100770301760, 100025164800, 99274976064, 98519735552, 97759443264,
  96994099200, 96223703360, 95448255744, 94667756352, 93882205184, 93091602240, 92295947520, 91495241024, 90689482752, 89878672704,
  89062810880, 88241897280, 87415931904, 86584914752, 85748845824, 84907725120, 84061552640, 83210328384, 82354052352, 81492724544,
  80626344960, 79754913600, 78878430464, 77996895552, 77110308864, 76218670400, 75321980160, 74420238144, 73513444352, 72601598784,
  71684701440, 70762752320, 69835751424, 68903698752, 67966594304, 67024438080, 66077230080, 65124970304, 64167658752, 63205295424,
  62237880320, 61265413440, 60287894784, 59305324352, 58317702144, 57325028160, 56327302400, 55324524864, 54316695552, 53303814464,
  52285881600, 51262896960, 50234860544, 49201772352, 48163632384, 47120440640, 46072197120, 45018901824, 43960554752, 42897155904,
  41828705280, 40755202880, 39676648704, 38593042752, 37504385024, 36410675520, 35311914240, 34208101184, 33099236352, 31985319744,
  30866351360, 29742331200, 28613259264, 27479135552, 26339960064, 25195732800, 24046453760, 22892122944, 21732740352, 20568305984,
  19398819840, 18224281920, 17044692224, 15860050752, 14670357504, 13475612480, 12275815680, 11070967104, 9861066752, 8646114624,
  7426110720, 6201055040, 4970947584, 3735788352, 2495577344, 1250314560, 0]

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
[0, 179231429, 357743073, 535534915, 712606936, 888959119, 1064591449, 1239503910, 1413696488, 1587169171,
  1759921946, 1931954803, 2103267732, 2273860725, 2443733775, 2612886876, 2781320024, 2949033216, 3116026450, 3282299726,
  3447853044, 3612686408, 3776799821, 3940193289, 4102866819, 4264820420, 4426054102, 4586567877, 4746361758, 4905435760,
  5063789898, 5221424191, 5378338657, 5534533317, 5690008193, 5844763308, 5998798686, 6152114354, 6304710338, 6456586667,
  6607743370, 6758180478, 6907898023, 7056896037, 7205174553, 7352733606, 7499573231, 7645693465, 7791094344, 7935775906,
  8079738189, 8222981231, 8365505072, 8507309750, 8648395306, 8788761779, 8928409209, 9067337636, 9205547100, 9343037641,
  9479809298, 9615862110, 9751196115, 9885811351, 10019707855, 10152885664, 10285344812, 10417085334, 10548107262, 10678410629,
  10807995464, 10936861795, 11065009649, 11192439051, 11319150023, 11445142585, 11570416754, 11694972546, 11818809973, 11941929044,
  12064329766, 12186012140, 12306976166, 12427221839, 12546749150, 12665558085, 12783648627, 12901020753, 13017674436, 13133609642,
  13248826332, 13363324462, 13477103981, 13590164831, 13702506947, 13814130256, 13925034679, 14035220128, 14144686505, 14253433705,
  14361461611, 14468770097, 14575359026, 14681228249, 14786377604, 14890806917, 14994515999, 15097504647, 15199772640, 15301319739,
  15402145724, 15502250394, 15601633564, 15700295065, 15798234745, 15895452467, 15991948115, 16087721584, 16182772783, 16277101636,
  16370708081, 16463592069, 16555753565, 16647192547, 16737909005, 16827902940, 16917174367, 17005723311, 17093549807, 17180653902,
  17267035653, 17352695127, 17437632399, 17521847554, 17605340686, 17688111898, 17770161298, 17851489005, 17932095143, 18011979844,
  18091143246, 18169585494, 18247306739, 18324307136, 18400586846, 18476146035, 18550984873, 18625103534, 18698502197, 18771181043,
  18843140261, 18914380054, 18984900624, 19054702177, 19123784918, 19192149053, 19259794788, 19326722329, 19392931882, 19458423656,
  19523197859, 19587254697, 19650594373, 19713217088, 19775123040, 19836312423, 19896785429, 19956542246, 20015583056, 20073908037,
  20131517363, 20188411202, 20244589716, 20300053061, 20354801387, 20408834840, 20462153559, 20514757676, 20566647313, 20617822583,
  20668283590, 20718030430, 20767063187, 20815381936, 20862986740, 20909877650, 20956054706, 21001517936, 21046267354, 21090302961,
  21133624745, 21176232681, 21218126725, 21259306820, 21299772891, 21339524847, 21378562579, 21416885960, 21454494845, 21491389067,
  21527568440, 21563032757, 21597781789, 21631815285, 21665132969, 21697734540, 21729619674, 21760788018, 21791239192, 21820972789,
  21849988370, 21878285468, 21905863582, 21932722178, 21958860687, 21984278503, 22008974982, 22032949438, 22056201145, 22078729331,
  22100533180, 22121611826, 22141964352, 22161589787, 22180487103, 22198655210, 22216092955, 22232799115, 22248772395, 22264011420,
  22278514730, 22292280775, 22305307903, 22317594353, 22329138244, 22339937559, 22349990128, 22359293607, 22367845441, 22375647754,
  22382702713, 22389012366, 22394578599, 22399403346, 22403488502, 22406836646, 22409448996, 22411327379, 22412473584, 22412889363,
  22412576431, 22411536465, 22409771106, 22407281956, 22404070534, 22400138369, 22395486951, 22390117732, 22384032127, 22377231513,
  22369717181, 22361490432, 22352552528, 22342904693, 22332548113, 22321483885, 22309713117, 22297236879, 22284056200, 22270172070,
  22255585440, 22240297220, 22224308281, 22207619399, 22190231364, 22172144925, 22153360789, 22133879622, 22113702048, 22092829323,
  22071263221, 22049004107, 22026052416, 22002408425, 21978072365, 21953044542, 21927325097, 21900914125, 21873812407, 21846019938,
  21817536666, 21788362491, 21758497265, 21727940790, 21696692818, 21664753183, 21632121533, 21598797466, 21564780525, 21530070339,
  21494666341, 21458567909, 21421774509, 21384285402, 21346100235, 21307218297, 21267638664, 21227360350, 21186382306, 21144703418,
  21102322666, 21059238799, 21015450498, 20970956372, 20925754957, 20879844888, 20833224549, 20785892244, 20737846198, 20689084815,
  20639606289, 20589408323, 20538488951, 20486846018, 20434477099, 20381379989, 20327552035, 20272990878, 20217693605, 20161657488,
  20104879598, 20047356870, 19989086138, 19930064076, 19870287186, 19809751851, 19748454302, 19686390609, 19623556691, 19559948248,
  19495560984, 19430390209, 19364431025, 19297678313, 19230126719, 19161770637, 19092604196, 19022621237, 18951815299, 18880179590,
  18807707052, 18734390128, 18660220845, 18585190774, 18509290987, 18432512004, 18354843736, 18276275414, 18196795541, 18116391699,
  18035050482, 17952757339, 17869496373, 17785250098, 17699999073, 17613721454, 17526392331, 17437982006, 17349096032, 17259742333,
  17169907529, 17079572635, 16988745593, 16897423523, 16805697119, 16713392082, 16620588697, 16527283953, 16433474796, 16339158132,
  16244330822, 16148989685, 16053131494, 15956747075, 15859839014, 15762403944, 15664438447, 15565939057, 15466902253, 15367318274,
  15267189692, 15166512825, 15065283948, 14963499253, 14861148418, 14758234002, 14654752041, 14550698479, 14446069208, 14340860053,
  14235066770, 14128685044, 14021703560, 13914124791, 13805944199, 13697157166, 13587758991, 13477744893, 13367197778, 13256186024,
  13144528292, 13032234195, 12919283454, 12805670569, 12691405327, 12576466640, 12460848714, 12344640667, 12227741305, 12110144448,
  11991843820, 11872832984, 11753105384, 11632654342, 11511490156, 11389588664, 11266942744, 11143545080, 11019406226, 10894500503,
  10768820120, 10642375786, 10515140563, 10387163644, 10258398170, 10128815885, 9998407784, 9867164590, 9735076806, 9602155542,
  9468369886, 9333709558, 9198164016, 9061722381, 8924395963, 8786150749, 8646974883, 8506856176, 8365816370, 8223826314,
  8080820627, 7936839856, 7791857528, 7645836529, 7498802719, 7350695937, 7201551607, 7051295333, 6899948317, 6747481767,
  6593874860, 6439111687, 6283167974, 6126018243, 5967643598, 5808020404, 5647124162, 5484931146, 5321409047, 5156553827,
  4990310156, 4822646205, 4653528416, 4482921055, 4310785927, 4137083253, 3961769477, 3784799174, 3606123005, 3425699523,
  3243456866, 3059333234, 2873261599, 2685168440, 2494973067, 2302587054, 2107911841, 1910841866, 1711246035, 1508983384,
  1303891809, 1095781726, 884430613, 669566810, 450858538, 227885332, 0]

private def eVec130 : List Nat :=
[0, 9451404, 18868514, 28251047, 37598725, 46911270, 56188411, 65429874, 74635392, 83804698,
  92937529, 102033625, 111092727, 120114579, 129098928, 138045525, 146954121, 155824471, 164656333, 173449467,
  182203636, 190918606, 199594143, 208230019, 216826008, 225381884, 233897427, 242372418, 250806640, 259199880,
  267551926, 275862571, 284131608, 292358834, 300544049, 308687053, 316787653, 324845655, 332860868, 340833104,
  348762179, 356647910, 364490117, 372288621, 380043248, 387753826, 395420184, 403042154, 410619572, 418152276,
  425640104, 433082900, 440480508, 447832776, 455139553, 462400692, 469616047, 476785476, 483908838, 490985995,
  498016811, 505001153, 511938891, 518829894, 525674038, 532471198, 539221253, 545924083, 552579573, 559187606,
  565748072, 572260859, 578725861, 585142971, 591512086, 597833106, 604105931, 610330466, 616506615, 622634287,
  628713391, 634743840, 640725548, 646658432, 652542409, 658377402, 664163332, 669900124, 675587706, 681226007,
  686814957, 692354490, 697844542, 703285048, 708675949, 714017186, 719308701, 724550441, 729742352, 734884383,
  739976485, 745018611, 750010717, 754952758, 759844693, 764686482, 769478089, 774219477, 778910612, 783551461,
  788141997, 792682193, 797172028, 801611484, 806000544, 810339196, 814627432, 818865246, 823052635, 827189598,
  831276140, 835312267, 839297987, 843233312, 847118257, 850952840, 854737080, 858471001, 862154627, 865787988,
  869371112, 872904034, 876386790, 879819416, 883201953, 886534445, 889816936, 893049473, 896232105, 899364885,
  902447867, 905481106, 908464660, 911398589, 914282956, 917117825, 919903262, 922639334, 925326112, 927963667,
  930552073, 933091405, 935581740, 938023156, 940415735, 942759559, 945054710, 947301275, 949499340, 951648994,
  953750326, 955803428, 957808394, 959765316, 961674292, 963535417, 965348791, 967114513, 968832684, 970503407,
  972126784, 973702921, 975231924, 976713899, 978148955, 979537202, 980878749, 982173709, 983422193, 984624315,
  985780191, 986889935, 987953664, 988971496, 989943549, 990869942, 991750795, 992586230, 993376367, 994121331,
  994821244, 995476230, 996086415, 996651924, 997172884, 997649421, 998081664, 998469741, 998813781, 999113913,
  999370269, 999582980, 999752175, 999877989, 999960553, 1000000000, 999996464, 999950080, 999860982, 999729305,
  999555184, 999338756, 999080156, 998779523, 998436992, 998052702, 997626790, 997159395, 996650655, 996100710,
  995509698, 994877759, 994205033, 993491660, 992737781, 991943535, 991109064, 990234509, 989320011, 988365711,
  987371752, 986338274, 985265421, 984153334, 983002156, 981812028, 980583093, 979315495, 978009376, 976665032,
  975282757, 973862843, 972405579, 970911253, 969380151, 967812553, 966208743, 964568998, 962893594, 961182806,
  959436905, 957656163, 955840848, 953991224, 952107556, 950190106, 948239133, 946254897, 944237651, 942187651,
  940105149, 937990393, 935843634, 933665115, 931455083, 929213779, 926941444, 924638316, 922304633, 919940630,
  917546539, 915122592, 912669019, 910186048, 907673905, 905132814, 902562998, 899964678, 897338073, 894683401,
  892000877, 889290716, 886553131, 883788332, 880996529, 878177930, 875332740, 872461164, 869563405, 866639665,
  863690144, 860715039, 857714547, 854688865, 851638184, 848562699, 845462600, 842338075, 839189313, 836016501,
  832819823, 829599463, 826355603, 823088424, 819798105, 816484824, 813148758, 809790083, 806408971, 803005596,
  799580129, 796132740, 792663597, 789172868, 785660719, 782127314, 778572818, 774997392, 771401197, 767784394,
  764147140, 760489593, 756811909, 753114243, 749396749, 745659579, 741902884, 738126815, 734331522, 730517150,
  726683848, 722831761, 718961034, 715071810, 711164230, 707238437, 703294571, 699332770, 695353173, 691355916,
  687341135, 683308965, 679259540, 675192993, 671109455, 667009056, 662891927, 658758197, 654607993, 650441441,
  646258668, 642059798, 637844955, 633614262, 629367841, 625105813, 620828298, 616535415, 612227282, 607904016,
  603565735, 599212553, 594844585, 590461946, 586064746, 581653100, 577227117, 572786909, 568346701, 563906493,
  559466285, 555026077, 550585869, 546145661, 541705453, 537265245, 532825037, 528384829, 523944621, 519504413,
  515064205, 510623997, 506183789, 501743581, 497303373, 492863165, 488422957, 483982749, 479542541, 475102333,
  470662125, 466221917, 461781709, 457341501, 452901293, 448461085, 444020877, 439580669, 435140461, 430700253,
  426260045, 421819837, 417379629, 412939421, 408499213, 404059005, 399618797, 395178589, 390738381, 386298173,
  381857965, 377417757, 372977549, 368537341, 364097133, 359656925, 355216717, 350776509, 346336301, 341896093,
  337455884, 333015675, 328575466, 324135257, 319695048, 315254839, 310814630, 306374421, 301934212, 297494003,
  293053794, 288613585, 284173376, 279733167, 275292958, 270852749, 266412540, 261972331, 257532122, 253091913,
  248651704, 244211495, 239771286, 235331077, 230890868, 226450659, 222010450, 217570241, 213130032, 208689823,
  204249614, 199809405, 195369196, 190928987, 186488778, 182048569, 177608360, 173168151, 168727942, 164287733,
  159847524, 155407315, 150967106, 146526897, 142086688, 137646479, 133206270, 128766061, 124325852, 119885643,
  115445434, 111005225, 106565016, 102124807, 97684598, 93244389, 88804180, 84363971, 79923762, 75483553,
  71043344, 66603135, 62162926, 57722717, 53282508, 48842299, 44402090, 39961881, 35521672, 31081463,
  26641254, 22201045, 17760836, 13320627, 8880418, 4440209, 0]

private def u130 : List Nat :=
[0, 179231430, 357743074, 535534916, 712606937, 888959120, 1064591450, 1239503911, 1413696489, 1587169172,
  1759921947, 1931954804, 2103267733, 2273860726, 2443733776, 2612886877, 2781320025, 2949033217, 3116026451, 3282299727,
  3447853045, 3612686409, 3776799822, 3940193290, 4102866820, 4264820421, 4426054103, 4586567878, 4746361759, 4905435761,
  5063789899, 5221424192, 5378338658, 5534533318, 5690008194, 5844763309, 5998798687, 6152114355, 6304710339, 6456586668,
  6607743371, 6758180479, 6907898024, 7056896038, 7205174554, 7352733607, 7499573232, 7645693466, 7791094345, 7935775907,
  8079738190, 8222981232, 8365505073, 8507309751, 8648395307, 8788761780, 8928409210, 9067337637, 9205547101, 9343037642,
  9479809299, 9615862111, 9751196116, 9885811352, 10019707856, 10152885665, 10285344813, 10417085335, 10548107263, 10678410630,
  10807995465, 10936861796, 11065009650, 11192439052, 11319150024, 11445142586, 11570416755, 11694972547, 11818809974, 11941929045,
  12064329767, 12186012141, 12306976167, 12427221840, 12546749151, 12665558086, 12783648628, 12901020754, 13017674437, 13133609643,
  13248826333, 13363324463, 13477103982, 13590164832, 13702506948, 13814130257, 13925034680, 14035220129, 14144686506, 14253433706,
  14361461612, 14468770098, 14575359027, 14681228250, 14786377605, 14890806918, 14994516000, 15097504648, 15199772641, 15301319740,
  15402145725, 15502250395, 15601633565, 15700295066, 15798234746, 15895452468, 15991948116, 16087721585, 16182772784, 16277101637,
  16370708082, 16463592070, 16555753566, 16647192548, 16737909006, 16827902941, 16917174368, 17005723312, 17093549808, 17180653903,
  17267035654, 17352695128, 17437632400, 17521847555, 17605340687, 17688111899, 17770161299, 17851489006, 17932095144, 18011979845,
  18091143247, 18169585495, 18247306740, 18324307137, 18400586847, 18476146036, 18550984874, 18625103535, 18698502198, 18771181044,
  18843140262, 18914380055, 18984900625, 19054702178, 19123784919, 19192149054, 19259794789, 19326722330, 19392931883, 19458423657,
  19523197860, 19587254698, 19650594374, 19713217089, 19775123041, 19836312424, 19896785430, 19956542247, 20015583057, 20073908038,
  20131517364, 20188411203, 20244589717, 20300053062, 20354801388, 20408834841, 20462153560, 20514757677, 20566647314, 20617822584,
  20668283591, 20718030431, 20767063188, 20815381937, 20862986741, 20909877651, 20956054707, 21001517937, 21046267355, 21090302962,
  21133624746, 21176232682, 21218126726, 21259306821, 21299772892, 21339524848, 21378562580, 21416885961, 21454494846, 21491389068,
  21527568441, 21563032758, 21597781790, 21631815286, 21665132970, 21697734541, 21729619675, 21760788019, 21791239193, 21820972790,
  21849988371, 21878285469, 21905863583, 21932722179, 21958860688, 21984278504, 22008974983, 22032949439, 22056201146, 22078729332,
  22100533181, 22121611827, 22141964353, 22161589788, 22180487104, 22198655211, 22216092956, 22232799116, 22248772396, 22264011421,
  22278514731, 22292280776, 22305307904, 22317594354, 22329138245, 22339937560, 22349990129, 22359293608, 22367845442, 22375647755,
  22382702714, 22389012367, 22394578600, 22399403347, 22403488503, 22406836647, 22409448997, 22411327380, 22412473585, 22412889364,
  22412576432, 22411536466, 22409771107, 22407281957, 22404070535, 22400138370, 22395486952, 22390117733, 22384032128, 22377231514,
  22369717182, 22361490433, 22352552529, 22342904694, 22332548114, 22321483886, 22309713118, 22297236880, 22284056201, 22270172071,
  22255585441, 22240297221, 22224308282, 22207619400, 22190231365, 22172144926, 22153360790, 22133879623, 22113702049, 22092829324,
  22071263222, 22049004108, 22026052417, 22002408426, 21978072366, 21953044543, 21927325098, 21900914126, 21873812408, 21846019939,
  21817536667, 21788362492, 21758497266, 21727940791, 21696692819, 21664753184, 21632121534, 21598797467, 21564780526, 21530070340,
  21494666342, 21458567910, 21421774510, 21384285403, 21346100236, 21307218298, 21267638665, 21227360351, 21186382307, 21144703419,
  21102322667, 21059238800, 21015450499, 20970956373, 20925754958, 20879844889, 20833224550, 20785892245, 20737846199, 20689084816,
  20639606290, 20589408324, 20538488952, 20486846019, 20434477100, 20381379990, 20327552036, 20272990879, 20217693606, 20161657489,
  20104879599, 20047356871, 19989086139, 19930064077, 19870287187, 19809751852, 19748454303, 19686390610, 19623556692, 19559948249,
  19495560985, 19430390210, 19364431026, 19297678314, 19230126720, 19161770638, 19092604197, 19022621238, 18951815300, 18880179591,
  18807707053, 18734390129, 18660220846, 18585190775, 18509290988, 18432512005, 18354843737, 18276275415, 18196795542, 18116391700,
  18035050483, 17952757340, 17869496374, 17785250099, 17699999074, 17613721455, 17526392332, 17437982007, 17349096033, 17259742334,
  17169907530, 17079572636, 16988745594, 16897423524, 16805697120, 16713392083, 16620588698, 16527283954, 16433474797, 16339158133,
  16244330823, 16148989686, 16053131495, 15956747076, 15859839015, 15762403945, 15664438448, 15565939058, 15466902254, 15367318275,
  15267189693, 15166512826, 15065283949, 14963499254, 14861148419, 14758234003, 14654752042, 14550698480, 14446069209, 14340860054,
  14235066771, 14128685045, 14021703561, 13914124792, 13805944200, 13697157167, 13587758992, 13477744894, 13367197779, 13256186025,
  13144528293, 13032234196, 12919283455, 12805670570, 12691405328, 12576466641, 12460848715, 12344640668, 12227741306, 12110144449,
  11991843821, 11872832985, 11753105385, 11632654343, 11511490157, 11389588665, 11266942745, 11143545081, 11019406227, 10894500504,
  10768820121, 10642375787, 10515140564, 10387163645, 10258398171, 10128815886, 9998407785, 9867164591, 9735076807, 9602155543,
  9468369887, 9333709559, 9198164017, 9061722382, 8924395964, 8786150750, 8646974884, 8506856177, 8365816371, 8223826315,
  8080820628, 7936839857, 7791857529, 7645836530, 7498802720, 7350695938, 7201551608, 7051295334, 6899948318, 6747481768,
  6593874861, 6439111688, 6283167975, 6126018244, 5967643599, 5808020405, 5647124163, 5484931147, 5321409048, 5156553828,
  4990310157, 4822646206, 4653528417, 4482921056, 4310785928, 4137083254, 3961769478, 3784799175, 3606123006, 3425699524,
  3243456867, 3059333235, 2873261600, 2685168441, 2494973068, 2302587055, 2107911842, 1910841867, 1711246036, 1508983385,
  1303891810, 1095781727, 884430614, 669566811, 450858539, 227885333, 0]

private def c170_out : List Nat :=
[0, 157107045, 313578993, 469415609, 624616667, 779181953, 933111262, 1086404398, 1239061176, 1391081419,
  1542464961, 1693211643, 1843321315, 1992793837, 2141629077, 2289826913, 2437387230, 2584309922, 2730594890, 2876242042,
  3021251295, 3165622572, 3309355804, 3452450928, 3594907888, 3736726635, 3877907127, 4018449327, 4158353205, 4297618736,
  4436245902, 4574234691, 4711585096, 4848297115, 4984370751, 5119806013, 5254602916, 5388761479, 5522281724, 5655163678,
  5787407373, 5919012844, 6049980131, 6180309277, 6310000329, 6439053337, 6567468355, 6695245440, 6822384651, 6948886051,
  7074749706, 7199975684, 7324564055, 7448514892, 7571828269, 7694504262, 7816542950, 7937944412, 8058708730, 8178835986,
  8298326264, 8417179648, 8535396224, 8652976078, 8769919296, 8886225964, 9001896170, 9116930000, 9231327542, 9345088881,
  9458214106, 9570703311, 9682556589, 9793774030, 9904355724, 10014301758, 10123612218, 10232287188, 10340326748, 10447730980,
  10554499963, 10660633772, 10766132479, 10870996153, 10975224860, 11078818660, 11181777611, 11284101767, 11385791177, 11486845886,
  11587265933, 11687051354, 11786202179, 11884718433, 11982600136, 12079847302, 12176459942, 12272438059, 12367781649, 12462490703,
  12556565203, 12650005125, 12742810437, 12834981100, 12926517065, 13017418276, 13107684669, 13197316169, 13286312694, 13374674152,
  13462400440, 13549491448, 13635947052, 13721767118, 13806951502, 13891500047, 13975412585, 14058688935, 14141328903, 14223332282,
  14304698852, 14385428377, 14465520608, 14544975281, 14623792115, 14701970813, 14779511061, 14856412529, 14932674867, 15008297707,
  15083280662, 15157623325, 15231325268, 15304386040, 15376805168, 15448582156, 15519716481, 15590207596, 15660054926, 15729257867,
  15797815787, 15865728022, 15932993875, 15999612614, 16065583472, 16130905642, 16195578277, 16259600485, 16322971330, 16385689824,
  16447754928, 16509165543, 16569920509, 16630018597, 16689458502, 16748238837, 16806358119, 16863814758, 16920607032, 16976736568,
  17032204973, 17087014196, 17141166336, 17194662923, 17247505468, 17299695438, 17351234305, 17402123521, 17452364518, 17501958710,
  17550907465, 17599212157, 17646874140, 17693894749, 17740275299, 17786017060, 17831121253, 17875589136, 17919422000, 17962621007,
  18005187273, 18047122004, 18088426358, 18129101501, 18169148721, 18208569087, 18247363620, 18285533350, 18323079344, 18360002591,
  18396304060, 18431984700, 18467045440, 18501487188, 18535310862, 18568517359, 18601107527, 18633082191, 18664442188, 18695188334,
  18725321487, 18754842420, 18783751791, 18812050300, 18839738627, 18866817980, 18893288536, 18919150943, 18944405826, 18969053790,
  18993095418, 19016531270, 19039361885, 19061587780, 19083209414, 19104227259, 19124641764, 19144453356, 19163662439, 19182269393,
  19200274540, 19217678213, 19234480723, 19250682357, 19266283377, 19281283983, 19295684390, 19309484787, 19322685339, 19335286186,
  19347287441, 19358689193, 19369491504, 19379694369, 19389297799, 19398301777, 19406706259, 19414511174, 19421716422, 19428322393,
  19434329876, 19439738589, 19444548308, 19448758690, 19452369364, 19455380016, 19457790211, 19459599483, 19460807892, 19461414903,
  19461419948, 19460822424, 19459621695, 19457817089, 19455407900, 19452393486, 19448773066, 19444545822, 19439710899, 19434267507,
  19428214711, 19421551535, 19414277072, 19406390261, 19397890338, 19388776266, 19379046849, 19368700845, 19357736965, 19346153871,
  19333950298, 19321124806, 19307675905, 19293602050, 19278901641, 19263573154, 19247614875, 19231025028, 19213801778, 19195943427,
  19177448116, 19158313612, 19138537934, 19118118957, 19097054349, 19075341944, 19052979235, 19029963938, 19006293345, 18981964887,
  18956975843, 18931323383, 18905004601, 18878016465, 18850355811, 18822019382, 18793003801, 18763305566, 18732921056, 18701846481,
  18670078049, 18637611666, 18604443072, 18570567836, 18535981342, 18500678776, 18464655118, 18427905121, 18390423300, 18352203912,
  18313241004, 18273528233, 18233058930, 18191826069, 18149822233, 18107039571, 18063469757, 18019103933, 17973932669, 17927945817,
  17881132456, 17833480771, 17784977895, 17735609719, 17685360608, 17634213044, 17582147099, 17529138774, 17475742648, 17421956981,
  17367841612, 17313423787, 17258609084, 17203395701, 17147777550, 17091757055, 17035332357, 16978501575, 16921262810, 16863609753,
  16805544856, 16747066159, 16688171679, 16628859415, 16569122822, 16508955270, 16448363801, 16387355542, 16325909882, 16264019962,
  16201702329, 16138950092, 16075765789, 16012171111, 15948130282, 15883636158, 15818691231, 15753302928, 15687459044, 15621157149,
  15554394775, 15487169444, 15419478636, 15351324905, 15282705703, 15213613276, 15144044968, 15074003367, 15003485784, 14932500140,
  14861033052, 14789065534, 14716605524, 14643650139, 14570290071, 14496351017, 14421913261, 14346973787, 14271529540, 14195577421,
  14119114289, 14042136959, 13964642202, 13886620839, 13808075455, 13729002678, 13649399087, 13569261211, 13488585528, 13407362271,
  13325594009, 13243277057, 13160407686, 13076982084, 12992989924, 12908433762, 12823309630, 12737613467, 12651341161, 12564488533,
  12477051334, 12389025244, 12300398943, 12211174901, 12121348574, 12030915338, 11939870488, 11848209237, 11756014486, 11663354608,
  11570048258, 11476105044, 11381504680, 11286241660, 11190325765, 11093735901, 10996466268, 10898605976, 10800053826, 10700803630,
  10600849105, 10500183806, 10398801170, 10296694511, 10193874120, 10090315825, 9986012497, 9880956811, 9775159313, 9668594314,
  9561254014, 9453149111, 9344252658, 9234613838, 9124185780, 9012940219, 8900868137, 8787960245, 8674207035, 8559619604,
  8444167028, 8327839012, 8210625001, 8092514100, 7973517606, 7853601489, 7732753877, 7610962565, 7488249277, 7364584844,
  7239903865, 7114246868, 6987587360, 6859888204, 6731175237, 6601388274, 6470562715, 6338624139, 6205593718, 6071442633,
  5936150029, 5799699965, 5662068133, 5523229020, 5383163690, 5241848468, 5099258811, 4955370949, 4810152521, 4663599438,
  4515656312, 4366291254, 4215470638, 4063158660, 3909317046, 3753905932, 3596881670, 3438198732, 3277807666, 3115666901,
  2951704432, 2785858302, 2618061305, 2448239714, 2276312603, 2102191271, 1925776831, 1746963332, 1565619203, 1381602881,
  1194751496, 1004874440, 811747759, 615097645, 414588737, 209793407, 0]

private def c171_out : List Nat :=
[0, 149554512, 298508597, 446862218, 594615342, 741767944, 888320005, 1034271512, 1179622458, 1324372842,
  1468522668, 1612071946, 1755020692, 1897368928, 2039116680, 2180263981, 2320810867, 2460757379, 2600103563, 2738849470,
  2876995154, 3014540673, 3151486090, 3287831471, 3423576886, 3558722409, 3693268117, 3827214091, 3960560414, 4093307174,
  4225454461, 4357002368, 4487950990, 4618300425, 4748050775, 4877202144, 5005754637, 5133708360, 5261063423, 5387819936,
  5513978012, 5639537765, 5764499311, 5888862766, 6012628248, 6135795876, 6258365770, 6380338050, 6501712837, 6622490253,
  6742670420, 6862253459, 6981239493, 7099628644, 7217421034, 7334616784, 7451216015, 7567218848, 7682625403, 7797435798,
  7911650151, 8025268579, 8138291198, 8250718121, 8362549460, 8473785326, 8584425828, 8694471073, 8803921168, 8912776224,
  9021036349, 9128701648, 9235772223, 9342248172, 9448129590, 9553416568, 9658109193, 9762207552, 9865711727, 9968621796,
  10070937831, 10172659900, 10273788067, 10374322389, 10474262919, 10573609705, 10672362788, 10770522205, 10868087986, 10965060154,
  11061438728, 11157223719, 11252415131, 11347012964, 11441017211, 11534427857, 11627244879, 11719468247, 11811097922, 11902133858,
  11992575999, 12082424280, 12171678629, 12260338962, 12348405187, 12435877201, 12522754893, 12609038139, 12694726806, 12779820751,
  12864319817, 12948223837, 13031532632, 13114246009, 13196363763, 13277885676, 13358811516, 13439141038, 13518873981, 13598010069,
  13676549013, 13754490506, 13831834225, 13908579830, 13984726964, 14060275252, 14135224299, 14209573692, 14283322997, 14356471760,
  14429019506, 14500965737, 14572309932, 14643051545, 14713190005, 14782724714, 14851655047, 14919980351, 14987699942, 15054813105,
  15121319091, 15187217118, 15252506365, 15317185974, 15381255045, 15444712634, 15507557751, 15569789356, 15631406356, 15692407601,
  15752791877, 15812557903, 15871704322, 15930229695, 15988132487, 16045411058, 16102063635, 16158091622, 16213496403, 16268279345,
  16322442156, 16375986694, 16428914253, 16481226110, 16532923499, 16584007660, 16634479816, 16684341171, 16733592911, 16782236178,
  16830272122, 16877701875, 16924526550, 16970747242, 17016365003, 17061380837, 17105795786, 17149610927, 17192827209, 17235445536,
  17277466904, 17318892262, 17359722569, 17399958905, 17439602134, 17478653074, 17517112553, 17554981436, 17592260513, 17628950555,
  17665052313, 17700566521, 17735493892, 17769835151, 17803591003, 17836762105, 17869349093, 17901352615, 17932773300, 17963611819,
  17993868761, 18023544600, 18052639855, 18081155024, 18109091133, 18136448182, 18163226641, 18189426960, 18215049567, 18240094871,
  18264563260, 18288455101, 18311770739, 18334510464, 18356674580, 18378263369, 18399277091, 18419715985, 18439580267, 18458870095,
  18477585641, 18495727055, 18513294464, 18530287972, 18546707622, 18562553472, 18577825555, 18592523882, 18606648439, 18620199188,
  18633176065, 18645578983, 18657407788, 18668662342, 18679342481, 18689448015, 18698978728, 18707934377, 18716315204, 18724121851,
  18731353895, 18738010973, 18744092603, 18749598276, 18754527542, 18758879830, 18762654539, 18765851593, 18768470323, 18770510030,
  18771969981, 18772849410, 18773147516, 18772863465, 18771996488, 18770545678, 18768510093, 18765888753, 18762680745, 18758885011,
  18754500455, 18749526049, 18743960613, 18737803262, 18731052842, 18723708041, 18715767501, 18707229818, 18698093541, 18688357292,
  18678019520, 18667078623, 18655532948, 18643380786, 18630620504, 18617250281, 18603268237, 18588672431, 18573461060, 18557632162,
  18541183404, 18524112702, 18506417831, 18488096362, 18469146030, 18449564232, 18429348587, 18408496293, 18387004688, 18364870957,
  18342092179, 18318665358, 18294587373, 18269854972, 18244464811, 18218413427, 18191697234, 18164312528, 18136255437, 18107522088,
  18078108308, 18048009759, 18017221935, 17985740145, 17953559501, 17920674913, 17887081063, 17852772399, 17817743113, 17781987186,
  17745498215, 17708269471, 17670293871, 17631563943, 17592071786, 17551809025, 17510766757, 17468935510, 17426305100, 17382864573,
  17338602087, 17293504755, 17247558456, 17200747550, 17153054526, 17104459477, 17054938449, 17005031351, 16954736452, 16904052012,
  16853037870, 16801721272, 16750007797, 16697895642, 16645378718, 16592459450, 16539135979, 16485406425, 16431268887, 16376717058,
  16321753389, 16266375919, 16210582667, 16154371631, 16097736265, 16040669940, 15983179698, 15925272666, 15866928233, 15808139540,
  15748923134, 15689272124, 15629189049, 15568695598, 15507755996, 15446363099, 15384519399, 15322232323, 15259489666, 15196288998,
  15132627851, 15068503747, 15003914166, 14938861663, 14873343688, 14807352488, 14740885407, 14673945033, 14606528678, 14538644261,
  14470278401, 14401412110, 14332053328, 14262199170, 14191940330, 14121102504, 14049765975, 13977927728, 13905584708, 13832733816,
  13759371911, 13685495808, 13611102278, 13536182142, 13460737985, 13384766435, 13308264071, 13231227423, 13153652967, 13075530937,
  12996863903, 12917648179, 12837880036, 12757555661, 12676664729, 12595209795, 12513186890, 12430591955, 12347420877, 12263669476,
  12179333504, 12094408641, 12008883568, 11922760753, 11836035653, 11748703644, 11660760021, 11572199997, 11483106473, 11393547822,
  11303342700, 11212500713, 11121001576, 11028839784, 10936025117, 10842536481, 10748368075, 10653609011, 10558158088, 10462009119,
  10365155821, 10267591749, 10169310340, 10070304909, 9970585745, 9870128678, 9768926578, 9666972120, 9564275849, 9460812077,
  9356573004, 9251569329, 9145774104, 9039236511, 8931909681, 8823765347, 8714794493, 8604987829, 8494335846, 8382849642,
  8270498293, 8157271504, 8043158720, 7928149047, 7812253781, 7695438892, 7577692508, 7459002423, 7339390362, 7218827157,
  7097247405, 6974691635, 6851133354, 6726535425, 6600923685, 6474237950, 6346513619, 6217676270, 6087747077, 5956697219,
  5824505843, 5691157007, 5556626403, 5420888517, 5283924414, 5145710420, 5006221991, 4865435356, 4723318156, 4579866300,
  4435024402, 4288760571, 4141041183, 3991830432, 3841090046, 3688780159, 3534857124, 3379275413, 3221985575, 3062946037,
  2902084795, 2739339893, 2574644123, 2407923759, 2239097875, 2068077770, 1894764557, 1719052286, 1540809384, 1359894289,
  1176144132, 989368303, 799342850, 605793963, 408386282, 206692179, 0]

private def c172_m0 : List Nat :=
[0, 148191925, 295789573, 442792939, 589202025, 735016838, 880237390, 1024863699, 1168895787, 1312333683,
  1455177419, 1597427034, 1739082572, 1880144080, 2020611610, 2160485219, 2299764967, 2438450919, 2576543143, 2714041710,
  2850946696, 2987258180, 3122976244, 3258100973, 3392632455, 3526570782, 3659916048, 3792668351, 3924827790, 4056394467,
  4187368487, 4317749956, 4447538985, 4576735685, 4705340168, 4833352549, 4960772943, 5087601468, 5213838242, 5339483386,
  5464537020, 5588999266, 5712870247, 5836150086, 5958838908, 6080936837, 6202443997, 6323360514, 6443686513, 6563422118,
  6682567455, 6801122648, 6919087821, 7036463097, 7153248598, 7269444447, 7385050764, 7500067669, 7614495281, 7728333716,
  7841583091, 7954243519, 8066315111, 8177797978, 8288692229, 8398997969, 8508715304, 8617844344, 8726385195, 8834337960,
  8941702740, 9048479630, 9154668723, 9260270108, 9365283870, 9469710092, 9573548853, 9676800228, 9779464286, 9881541092,
  9983030705, 10083933180, 10184248566, 10283976906, 10383118239, 10481672596, 10579640003, 10677020479, 10773814038, 10870020687,
  10965640426, 11060673250, 11155119146, 11248978095, 11342250069, 11434935032, 11527032941, 11618543744, 11709467380, 11799803779,
  11889552862, 11978714541, 12067288718, 12155275286, 12242674126, 12329485110, 12415708100, 12501342946, 12586389486, 12670847547,
  12754716944, 12837997478, 12920688940, 13002791105, 13084303736, 13165226582, 13245559376, 13325301838, 13404453672, 13483014566,
  13560984192, 13638362204, 13715148240, 13791341920, 13866942844, 13941950593, 14016364729, 14090184793, 14163410306, 14236040764,
  14308075642, 14379514390, 14450356433, 14520601169, 14590247970, 14659296178, 14727745106, 14795594036, 14862842217, 14929488863,
  14995533152, 15060974223, 15125811174, 15190043061, 15253668892, 15316687628, 15379098175, 15440899384, 15502090042, 15562668870,
  15622634513, 15681985535, 15740720406, 15798837491, 15856335024, 15913214373, 15969476887, 16025123898, 16080156719, 16134577005,
  16188386558, 16241586622, 16294178422, 16346163141, 16397541970, 16448316081, 16498486629, 16548054752, 16597021543, 16645388103,
  16693155517, 16740324851, 16786897153, 16832873427, 16878254632, 16923041764, 16967235854, 17010837806, 17053848480, 17096268827,
  17138099753, 17179342172, 17219997120, 17260065419, 17299547844, 17338445180, 17376758251, 17414487805, 17451634572, 17488199263,
  17524182571, 17559585170, 17594407744, 17628650959, 17662315433, 17695401763, 17727910559, 17759842411, 17791197953, 17821977736,
  17852182198, 17881811820, 17910867065, 17939348919, 17967257350, 17994592792, 18021355659, 18047546346, 18073165226, 18098212653,
  18122688960, 18146594459, 18169929407, 18192694074, 18214888710, 18236513543, 18257568779, 18278054603, 18297971143, 18317318539,
  18336096910, 18354306353, 18371946941, 18389018688, 18405521622, 18421455748, 18436821048, 18451617478, 18465844972, 18479503439,
  18492592764, 18505112766, 18517063280, 18528444115, 18539255055, 18549495857, 18559166252, 18568266455, 18576797077, 18584757670,
  18592147846, 18598967101, 18605214901, 18610890773, 18615994124, 18620524330, 18624481290, 18627864314, 18630672680, 18632905634,
  18634562390, 18635642126, 18636143988, 18636067187, 18635410796, 18634173854, 18632355361, 18629954386, 18626969853, 18623400648,
  18619245724, 18614503885, 18609174226, 18603255577, 18596746609, 18589645949, 18581952178, 18573663829, 18564779510, 18555297655,
  18545216648, 18534534822, 18523250455, 18511361902, 18498867329, 18485764843, 18472052492, 18457728462, 18442790779, 18427237100,
  18411065333, 18394273242, 18376858390, 18358818503, 18340150970, 18320853403, 18300922993, 18280357072, 18259152819, 18237307309,
  18214817540, 18191680388, 18167892597, 18143450820, 18118351594, 18092591331, 18066166326, 18039072709, 18011306607, 17982863849,
  17953740101, 17923930860, 17893431441, 17862236963, 17830342342, 17797742270, 17764431205, 17730403350, 17695652700, 17660172865,
  17623957134, 17586998442, 17549289338, 17510821944, 17471587912, 17431578366, 17390783867, 17349194266, 17306798650, 17263585222,
  17219541145, 17174652356, 17128903281, 17082276486, 17034752154, 16986306444, 16937476369, 16888260225, 16838656280, 16788662794,
  16738339606, 16687713961, 16636691439, 16585270237, 16533444266, 16481215952, 16428583435, 16375544834, 16322098249, 16268237373,
  16213964657, 16159278141, 16104175842, 16048655759, 15992711347, 15936335975, 15879536687, 15822320609, 15764667129, 15706569389,
  15648043937, 15589083880, 15529691758, 15469889261, 15409640613, 15348938670, 15287785923, 15226189801, 15164138098, 15101628384,
  15038658190, 14975225039, 14911326412, 14846964862, 14782137841, 14716837595, 14651061468, 14584812048, 14518086646, 14450893183,
  14383218276, 14315042938, 14246375109, 14177211905, 14107644018, 14037497145, 13966851569, 13895704276, 13824052209, 13751892271,
  13679221320, 13606036171, 13532333594, 13458104412, 13383351208, 13308070611, 13232259200, 13155913505, 13079030002, 13001598926,
  12923622845, 12845098074, 12766020884, 12686387463, 12606187484, 12525423503, 12444091551, 12362187569, 12279707444, 12196646996,
  12113001978, 12028768069, 11943933949, 11858502087, 11772467940, 11685826884, 11598574214, 11510705144, 11422302574, 11333434877,
  11243920708, 11153769674, 11062961491, 10971490652, 10879366938, 10786569255, 10693091803, 10599023692, 10504263723, 10408805708,
  10312643364, 10215770246, 10118179791, 10019865313, 9920837103, 9821070989, 9720559842, 9619296337, 9517291020, 9414518201,
  9310970081, 9206657359, 9101553087, 8995706448, 8889070571, 8781617191, 8673337290, 8564221579, 8454260550, 8343465300,
  8231804904, 8119269068, 8005847238, 7891528518, 7776324205, 7660200269, 7543144838, 7425145707, 7306224600, 7186352348,
  7065463550, 6943598734, 6820731406, 6696824431, 6571903644, 6445908862, 6318875484, 6190729088, 6061490848, 5931131943,
  5799631520, 5666973637, 5533133986, 5398087054, 5261813905, 5124290864, 4985493388, 4845397707, 4703971460, 4561210558,
  4417059613, 4271486735, 4124458300, 3975938502, 3825889069, 3674270136, 3521038055, 3366147298, 3209548413, 3051199828,
  2891029540, 2728975591, 2564970774, 2398941363, 2230806432, 2060477280, 1887855021, 1712833703, 1535281755, 1355057614,
  1171998410, 985913535, 796579035, 603721102, 407004375, 206001226, 0]

private def c172_out : List Nat :=
[0, 148191623, 295788970, 442792037, 589200825, 735015342, 880235599, 1024861615, 1168893412, 1312331017,
  1455174464, 1597423792, 1739079044, 1880140268, 2020607516, 2160480844, 2299760313, 2438445987, 2576537934, 2714036227,
  2850940940, 2987252152, 3122969946, 3258094406, 3392625621, 3526563683, 3659908686, 3792660727, 3924819906, 4056386325,
  4187360088, 4317741302, 4447530078, 4576726526, 4705330759, 4833342891, 4960763038, 5087591317, 5213827847, 5339472748,
  5464526141, 5588988148, 5712858892, 5836138496, 5958827084, 6080924780, 6202431710, 6323347998, 6443673769, 6563409149,
  6682554262, 6801109232, 6919074184, 7036449241, 7153234525, 7269430158, 7385036261, 7500052954, 7614480355, 7728318582,
  7841567749, 7954227971, 8066299360, 8177782025, 8288676075, 8398981616, 8508698754, 8617827598, 8726368255, 8834320828,
  8941685417, 9048462118, 9154651024, 9260252224, 9365265802, 9469691842, 9573530423, 9676781619, 9779445500, 9881522131,
  9983011571, 10083913874, 10184229090, 10283957262, 10383098428, 10481652619, 10579619862, 10677000177, 10773793576, 10870000067,
  10965619649, 11060652317, 11155098060, 11248956857, 11342228681, 11434913496, 11527011258, 11618521916, 11709445408, 11799781665,
  11889530608, 11978692149, 12067266190, 12155252623, 12242651330, 12329462183, 12415685043, 12501319760, 12586366173, 12670824109,
  12754693382, 12837973795, 12920665137, 13002767184, 13084279698, 13165202428, 13245535109, 13325277459, 13404429183, 13482989968,
  13560959487, 13638337394, 13715123327, 13791316905, 13866917728, 13941925378, 14016339417, 14090159386, 14163384805, 14236015171,
  14308049959, 14379488618, 14450330573, 14520575223, 14590221939, 14659270064, 14727718911, 14795567761, 14862815864, 14929462434,
  14995506648, 15060947646, 15125784526, 15190016343, 15253642106, 15316660775, 15379071257, 15440872402, 15502062998, 15562641765,
  15622607349, 15681958314, 15740693130, 15798810161, 15856307642, 15913186940, 15969449404, 16025096367, 16080129142, 16134549383,
  16188358892, 16241558914, 16294150673, 16346135353, 16397514144, 16448288219, 16498458733, 16548026822, 16596993581, 16645360111,
  16693127496, 16740296802, 16786869077, 16832845326, 16878226508, 16923013618, 16967207687, 17010809620, 17053820276, 17096240607,
  17138071518, 17179313923, 17219968859, 17260037146, 17299519561, 17338416888, 17376729952, 17414459500, 17451606262, 17488170950,
  17524154256, 17559556853, 17594379427, 17628622644, 17662287120, 17695373454, 17727882255, 17759814114, 17791169663, 17821949455,
  17852153927, 17881783560, 17910838817, 17939320684, 17967229129, 17994564586, 18021327470, 18047518175, 18073137074, 18098184521,
  18122660849, 18146566370, 18169901341, 18192666033, 18214860695, 18236485555, 18257540819, 18278026672, 18297943242, 18317290669,
  18336069072, 18354278548, 18371919171, 18388990954, 18405493925, 18421428089, 18436793427, 18451589897, 18465817432, 18479475941,
  18492565309, 18505085355, 18517035913, 18528416794, 18539227780, 18549468629, 18559139073, 18568239325, 18576769997, 18584730641,
  18592120869, 18598940177, 18605188031, 18610863958, 18615967365, 18620497628, 18624454645, 18627837727, 18630646152, 18632879166,
  18634535983, 18635615781, 18636117706, 18636040968, 18635384642, 18634147765, 18632329339, 18629928431, 18626943966, 18623374830,
  18619219976, 18614478207, 18609148620, 18603230043, 18596721148, 18589620562, 18581926866, 18573638593, 18564754350, 18555272572,
  18545191643, 18534509895, 18523225607, 18511337134, 18498842641, 18485740237, 18472027969, 18457704022, 18442766423, 18427212829,
  18411041147, 18394249142, 18376834377, 18358794577, 18340127133, 18320829655, 18300899335, 18280333504, 18259129342, 18237283924,
  18214794248, 18191657189, 18167869492, 18143427810, 18118328679, 18092568512, 18066143604, 18039050084, 18011284080, 17982841420,
  17953717771, 17923908630, 17893409312, 17862214935, 17830320416, 17797720447, 17764409486, 17730381735, 17695631189, 17660151459,
  17623935833, 17586977248, 17549268252, 17510800966, 17471567042, 17431557605, 17390763216, 17349173725, 17306778220, 17263564903,
  17219520938, 17174632261, 17128883299, 17082256618, 17034732400, 16986286805, 16937456845, 16888240815, 16838636984, 16788643612,
  16738320538, 16687695008, 16636672601, 16585251514, 16533425658, 16481197458, 16428565055, 16375526569, 16322080099, 16268219338,
  16213946737, 16159260335, 16104158151, 16048638183, 15992693885, 15936318628, 15879519455, 15822303491, 15764650126, 15706552501,
  15648027164, 15589067222, 15529675215, 15469872833, 15409624300, 15348922472, 15287769840, 15226173832, 15164122244, 15101612645,
  15038642566, 14975209530, 14911311017, 14846949582, 14782122676, 14716822545, 14651046533, 14584797228, 14518071941, 14450878592,
  14383203800, 14315028577, 14246360863, 14177197774, 14107630002, 14037483244, 13966837783, 13895690605, 13824038653, 13751878830,
  13679207994, 13606022960, 13532320498, 13458091431, 13383338342, 13308057860, 13232246564, 13155900984, 13079017596, 13001586635,
  12923610669, 12845086013, 12766008938, 12686375632, 12606175768, 12525411902, 12444080065, 12362176198, 12279696188, 12196635855,
  12112990952, 12028757157, 11943923152, 11858491405, 11772457373, 11685816432, 11598563877, 11510694922, 11422292467, 11333424884,
  11243910830, 11153759911, 11062951843, 10971481119, 10879357520, 10786559952, 10693082615, 10599014619, 10504254764, 10408796864,
  10312634634, 10215761631, 10118171290, 10019856927, 9920828831, 9821062832, 9720551800, 9619288410, 9517283208, 9414510504,
  9310962499, 9206649892, 9101545735, 8995699210, 8889063448, 8781610182, 8673330396, 8564214800, 8454253885, 8343458749,
  8231798468, 8119262747, 8005841031, 7891522426, 7776318228, 7660194407, 7543139091, 7425140075, 7306219083, 7186346946,
  7065458263, 6943593562, 6820726349, 6696819489, 6571898817, 6445904150, 6318870887, 6190724606, 6061486481, 5931127691,
  5799627383, 5666969615, 5533130079, 5398083262, 5261810228, 5124287302, 4985489941, 4845394374, 4703968242, 4561207455,
  4417056625, 4271483862, 4124455542, 3975935859, 3825886541, 3674267723, 3521035757, 3366145115, 3209546345, 3051197875,
  2891027702, 2728973868, 2564969166, 2398939870, 2230805054, 2060476017, 1887853873, 1712832670, 1535280836, 1355056810,
  1171997721, 985912961, 796578576, 603720757, 407004145, 206001111, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 496 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 366 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 91278981 91986570 1000000 tailC_130_1024 366 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 230266014055 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    230266014055 * 707589 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 496, (runPrimalTours 496 130 1024 80 (gsInitList180 496)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 496) (b := 130) (epsP := 1024) (s_sub_b := 366) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 91278981) (bp := 91986570) (p := 707589) (q := 1000000)
    (D := 1000000000) (A := 230266014055) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 496 170 44000 3 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 326) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 496 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 325) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 496 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 324) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 496 172 44000 13 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 324) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 496 172 44000 27 c171_out = c172_out := by
  have ha0 : runPrimalTours 496 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 496 172 44000 27 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 496 172 44000 t c171_out) (show (27 : Nat) = 14 + 13 from rfl)).trans
      ((runPrimalTours_add 496 172 44000 14 13 c171_out).trans
        ((congrArg (runPrimalTours 496 172 44000 13) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 496 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 496 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 148191622 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 496 W14_D_FIN W14_EPS_172 (runCone 496 w14OuterCone c172_out) = 148191622 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 148191622 D24 (828031 * 828031) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 496 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 496 496 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 496 496 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 496, (gsSchedUQ24_180 496 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 496 w14OuterStages = (runPrimalTours 496 172 W14_EPS_172 27 (runPrimalTours 496 171 W14_EPS_172 4 (runPrimalTours 496 170 W14_EPS_172 3 (runPrimalTours 496 130 W14_EPS_PRE 80 (gsInitList180 496))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 496 w14OuterStages = (runPrimalTours 496 172 44000 27 (runPrimalTours 496 171 44000 4 (runPrimalTours 496 170 44000 3 (runPrimalTours 496 130 1024 80 (gsInitList180 496))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 496, (runPrimalTours 496 170 44000 3 (runPrimalTours 496 130 1024 80 (gsInitList180 496))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 496, (runPrimalTours 496 171 44000 4 (runPrimalTours 496 170 44000 3 (runPrimalTours 496 130 1024 80 (gsInitList180 496)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 27 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 496 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 496) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 496) (le_refl 496)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 496) (le_refl 496)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 148191622 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 496 W14_D_FIN W14_EPS_172
            (runCone 496 w14OuterCone (gsSchedUQ24_180 496 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 496 W14_D_FIN W14_EPS_172 (runCone 496 w14OuterCone c172_out) := hmono_n
      _ = 148191622 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((148191622 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((828031 * 828031 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
