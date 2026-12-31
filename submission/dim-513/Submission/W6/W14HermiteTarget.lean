import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 513` Hermite Multiplier (`gamma = 961295 / 10000 = 96.129500`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x8 -> 171x1 -> 172x23` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `153199342` (`gamma_exact = 96.129494 <= 96.129500`).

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
def W14_GAMMA_NUM : Nat := 961295
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 8 W14_EPS_172
  , .primal 171 1 W14_EPS_172
  , .primal 172 23 W14_EPS_172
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
[0, 1293254656, 2581457536, 3864608640, 5142707968, 6415755520, 7683751296, 8946695296, 10204587520, 11457427968,
  12705216640, 13947953536, 15185638656, 16418272000, 17645853568, 18868383360, 20085861376, 21298287616, 22505662080, 23707984768,
  24905255680, 26097474816, 27284642176, 28466757760, 29643821568, 30815833600, 31982793856, 33144702336, 34301559040, 35453363968,
  36600117120, 37741818496, 38878468096, 40010065920, 41136611968, 42258106240, 43374548736, 44485939456, 45592278400, 46693565568,
  47789800960, 48880984576, 49967116416, 51048196480, 52124224768, 53195201280, 54261126016, 55321998976, 56377820160, 57428589568,
  58474307200, 59514973056, 60550587136, 61581149440, 62606659968, 63627118720, 64642525696, 65652880896, 66658184320, 67658435968,
  68653635840, 69643783936, 70628880256, 71608924800, 72583917568, 73553858560, 74518747776, 75478585216, 76433370880, 77383104768,
  78327786880, 79267417216, 80201995776, 81131522560, 82055997568, 82975420800, 83889792256, 84799111936, 85703379840, 86602595968,
  87496760320, 88385872896, 89269933696, 90148942720, 91022899968, 91891805440, 92755659136, 93614461056, 94468211200, 95316909568,
  96160556160, 96999150976, 97832694016, 98661185280, 99484624768, 100303012480, 101116348416, 101924632576, 102727864960, 103526045568,
  104319174400, 105107251456, 105890276736, 106668250240, 107441171968, 108209041920, 108971860096, 109729626496, 110482341120, 111230003968,
  111972615040, 112710174336, 113442681856, 114170137600, 114892541568, 115609893760, 116322194176, 117029442816, 117731639680, 118428784768,
  119120878080, 119807919616, 120489909376, 121166847360, 121838733568, 122505568000, 123167350656, 123824081536, 124475760640, 125122387968,
  125763963520, 126400487296, 127031959296, 127658379520, 128279747968, 128896064640, 129507329536, 130113542656, 130714704000, 131310813568,
  131901871360, 132487877376, 133068831616, 133644734080, 134215584768, 134781383680, 135342130816, 135897826176, 136448469760, 136994061568,
  137534601600, 138070089856, 138600526336, 139125911040, 139646243968, 140161525120, 140671754496, 141176932096, 141677057920, 142172131968,
  142662154240, 143147124736, 143627043456, 144101910400, 144571725568, 145036488960, 145496200576, 145950860416, 146400468480, 146845024768,
  147284529280, 147718982016, 148148382976, 148572732160, 148992029568, 149406275200, 149815469056, 150219611136, 150618701440, 151012739968,
  151401726720, 151785661696, 152164544896, 152538376320, 152907155968, 153270883840, 153629559936, 153983184256, 154331756800, 154675277568,
  155013746560, 155347163776, 155675529216, 155998842880, 156317104768, 156630314880, 156938473216, 157241579776, 157539634560, 157832637568,
  158120588800, 158403488256, 158681335936, 158954131840, 159221875968, 159484568320, 159742208896, 159994797696, 160242334720, 160484819968,
  160722253440, 160954635136, 161181965056, 161404243200, 161621469568, 161833644160, 162040766976, 162242838016, 162439857280, 162631824768,
  162818740480, 163000604416, 163177416576, 163349176960, 163515885568, 163677542400, 163834147456, 163985700736, 164132202240, 164273651968,
  164410049920, 164541396096, 164667690496, 164788933120, 164905123968, 165016263040, 165122350336, 165223385856, 165319369600, 165410301568,
  165496181760, 165577010176, 165652786816, 165723511680, 165789184768, 165849806080, 165905375616, 165955893376, 166001359360, 166041773568,
  166077136000, 166107446656, 166132705536, 166152912640, 166168067968, 166178171520, 166183223296, 166183223296, 166178171520, 166168067968,
  166152912640, 166132705536, 166107446656, 166077136000, 166041773568, 166001359360, 165955893376, 165905375616, 165849806080, 165789184768,
  165723511680, 165652786816, 165577010176, 165496181760, 165410301568, 165319369600, 165223385856, 165122350336, 165016263040, 164905123968,
  164788933120, 164667690496, 164541396096, 164410049920, 164273651968, 164132202240, 163985700736, 163834147456, 163677542400, 163515885568,
  163349176960, 163177416576, 163000604416, 162818740480, 162631824768, 162439857280, 162242838016, 162040766976, 161833644160, 161621469568,
  161404243200, 161181965056, 160954635136, 160722253440, 160484819968, 160242334720, 159994797696, 159742208896, 159484568320, 159221875968,
  158954131840, 158681335936, 158403488256, 158120588800, 157832637568, 157539634560, 157241579776, 156938473216, 156630314880, 156317104768,
  155998842880, 155675529216, 155347163776, 155013746560, 154675277568, 154331756800, 153983184256, 153629559936, 153270883840, 152907155968,
  152538376320, 152164544896, 151785661696, 151401726720, 151012739968, 150618701440, 150219611136, 149815469056, 149406275200, 148992029568,
  148572732160, 148148382976, 147718982016, 147284529280, 146845024768, 146400468480, 145950860416, 145496200576, 145036488960, 144571725568,
  144101910400, 143627043456, 143147124736, 142662154240, 142172131968, 141677057920, 141176932096, 140671754496, 140161525120, 139646243968,
  139125911040, 138600526336, 138070089856, 137534601600, 136994061568, 136448469760, 135897826176, 135342130816, 134781383680, 134215584768,
  133644734080, 133068831616, 132487877376, 131901871360, 131310813568, 130714704000, 130113542656, 129507329536, 128896064640, 128279747968,
  127658379520, 127031959296, 126400487296, 125763963520, 125122387968, 124475760640, 123824081536, 123167350656, 122505568000, 121838733568,
  121166847360, 120489909376, 119807919616, 119120878080, 118428784768, 117731639680, 117029442816, 116322194176, 115609893760, 114892541568,
  114170137600, 113442681856, 112710174336, 111972615040, 111230003968, 110482341120, 109729626496, 108971860096, 108209041920, 107441171968,
  106668250240, 105890276736, 105107251456, 104319174400, 103526045568, 102727864960, 101924632576, 101116348416, 100303012480, 99484624768,
  98661185280, 97832694016, 96999150976, 96160556160, 95316909568, 94468211200, 93614461056, 92755659136, 91891805440, 91022899968,
  90148942720, 89269933696, 88385872896, 87496760320, 86602595968, 85703379840, 84799111936, 83889792256, 82975420800, 82055997568,
  81131522560, 80201995776, 79267417216, 78327786880, 77383104768, 76433370880, 75478585216, 74518747776, 73553858560, 72583917568,
  71608924800, 70628880256, 69643783936, 68653635840, 67658435968, 66658184320, 65652880896, 64642525696, 63627118720, 62606659968,
  61581149440, 60550587136, 59514973056, 58474307200, 57428589568, 56377820160, 55321998976, 54261126016, 53195201280, 52124224768,
  51048196480, 49967116416, 48880984576, 47789800960, 46693565568, 45592278400, 44485939456, 43374548736, 42258106240, 41136611968,
  40010065920, 38878468096, 37741818496, 36600117120, 35453363968, 34301559040, 33144702336, 31982793856, 30815833600, 29643821568,
  28466757760, 27284642176, 26097474816, 24905255680, 23707984768, 22505662080, 21298287616, 20085861376, 18868383360, 17645853568,
  16418272000, 15185638656, 13947953536, 12705216640, 11457427968, 10204587520, 8946695296, 7683751296, 6415755520, 5142707968,
  3864608640, 2581457536, 1293254656, 0]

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
[0, 185310432, 369901442, 553773011, 736925119, 919357744, 1101070865, 1282064461, 1462338509, 1641892986,
  1820727871, 1998843140, 2176238772, 2352914744, 2528871034, 2704107621, 2878624484, 3052421602, 3225498955, 3397856524,
  3569494290, 3740412235, 3910610342, 4080088596, 4248846981, 4416885483, 4584204090, 4750802789, 4916681570, 5081840423,
  5246279340, 5409998314, 5572997339, 5735276411, 5896835527, 6057674685, 6217793885, 6377193128, 6535872416, 6693831753,
  6851071145, 7007590600, 7163390126, 7318469733, 7472829432, 7626469237, 7779389163, 7931589225, 8083069442, 8233829832,
  8383870416, 8533191216, 8681792255, 8829673558, 8976835150, 9123277059, 9268999312, 9414001940, 9558284972, 9701848441,
  9844692379, 9986816819, 10128221796, 10268907346, 10408873504, 10548120307, 10686647793, 10824456000, 10961544966, 11097914731,
  11233565334, 11368496814, 11502709211, 11636202566, 11768976918, 11901032307, 12032368772, 12162986353, 12292885089, 12422065018,
  12550526178, 12678268606, 12805292339, 12931597411, 13057183857, 13182051710, 13306201001, 13429631760, 13552344015, 13674337793,
  13795613119, 13916170015, 14036008501, 14155128595, 14273530311, 14391213662, 14508178658, 14624425304, 14739953603, 14854763553,
  14968855150, 15082228385, 15194883245, 15306819711, 15418037762, 15528537369, 15638318499, 15747381114, 15855725168, 15963350611,
  16070257385, 16176445425, 16281914659, 16386665006, 16490696379, 16594008681, 16696601805, 16798475635, 16899630045, 17000064898,
  17099780045, 17198775324, 17297050561, 17394605568, 17491440140, 17587554057, 17682947080, 17777618989, 17871569583, 17964798677,
  18057306102, 18149091706, 18240155352, 18330496924, 18420116317, 18509013440, 18597188217, 18684640586, 18771370498, 18857377918,
  18942662824, 19027225206, 19111065066, 19194182417, 19276577285, 19358249705, 19439199725, 19519427401, 19598932799, 19677715995,
  19755777075, 19833116132, 19909733268, 19985628593, 20060802224, 20135254286, 20208984911, 20281994237, 20354282409, 20425849578,
  20496695899, 20566821533, 20636226646, 20704911408, 20772875994, 20840120581, 20906645351, 20972450493, 21037536210, 21101902704,
  21165550181, 21228478846, 21290688905, 21352180564, 21412954030, 21473009507, 21532347205, 21590967332, 21648870094, 21706055694,
  21762524333, 21818276209, 21873311517, 21927630448, 21981233189, 22034119923, 22086290828, 22137746078, 22188485841, 22238510279,
  22287819548, 22336413798, 22384293175, 22431457819, 22477907860, 22523643421, 22568664615, 22612971546, 22656564310, 22699442991,
  22741607664, 22783058392, 22823795226, 22863818206, 22903127360, 22941722702, 22979604233, 23016771941, 23053225801, 23088965769,
  23123991788, 23158303783, 23191901663, 23224785320, 23256954625, 23288409434, 23319149580, 23349174877, 23378485118, 23407080074,
  23434959494, 23462123102, 23488570598, 23514301656, 23539315924, 23563613023, 23587192544, 23610054049, 23632197071, 23653621109,
  23674325629, 23694310062, 23713573802, 23732116205, 23749936585, 23767034216, 23783408327, 23799058100, 23813982670, 23828181120,
  23841652479, 23854395719, 23866409751, 23877693420, 23888245505, 23898064709, 23907149658, 23915498893, 23923110862, 23929983914,
  23936116289, 23941506104, 23946151343, 23950049836, 23953199239, 23955596998, 23957245235, 23958146118, 23958301695, 23957713853,
  23956384524, 23954315604, 23951509672, 23947967946, 23943692253, 23938684382, 23932946085, 23926479077, 23919285036, 23911365601,
  23902722375, 23893356878, 23883270637, 23872465143, 23860941848, 23848702168, 23835747478, 23822079070, 23807698245, 23792606265,
  23776804355, 23760293699, 23743075395, 23725150551, 23706520237, 23687185482, 23667147276, 23646406570, 23624964274, 23602821259,
  23579978301, 23556436190, 23532195675, 23507257463, 23481622220, 23455290570, 23428263770, 23400543592, 23372130402, 23343024635,
  23313226568, 23282736432, 23251554533, 23219681012, 23187115965, 23153860171, 23119913626, 23085276278, 23049948027, 23013928725,
  22977218174, 22939816126, 22901722415, 22862936690, 22823458547, 22783287530, 22742423268, 22700865194, 22658612686, 22615665210,
  22572022027, 22527682784, 22482646770, 22436913061, 22390480671, 22343348551, 22295515587, 22246980759, 22197742816, 22147800439,
  22097152237, 22045796746, 21993732602, 21940958187, 21887471807, 21833271685, 21778356227, 21722723625, 21666371583, 21609298135,
  21551501126, 21492978132, 21433726946, 21373744917, 21313029685, 21251578336, 21189388143, 21126456178, 21062779374, 20998354567,
  20933178429, 20867247463, 20800558052, 20733106427, 20664888658, 20595900664, 20526138145, 20455596805, 20384271954, 20312158694,
  20239251906, 20165546237, 20091036079, 20015715562, 19939578527, 19862618513, 19784828728, 19706202114, 19626731114, 19546407755,
  19465223609, 19383169747, 19300236688, 19216414344, 19131691947, 19046057998, 18959500080, 18872004787, 18783557568, 18694142527,
  18603742177, 18512337076, 18419905381, 18326422182, 18231857781, 18136817732, 18041309957, 17945321077, 17848832107, 17751850990,
  17654374844, 17556494365, 17458035252, 17359077791, 17259618971, 17159655739, 17059184999, 16958203613, 16856708400, 16754696133,
  16652157638, 16549095502, 16445506356, 16341386784, 16236733318, 16131542438, 16025804383, 15919521725, 15812690782, 15705307829,
  15597369058, 15488864147, 15379795655, 15270159618, 15159951980, 15049168633, 14937805402, 14825858044, 14713322242, 14600186682,
  14486453838, 14372119171, 14257178062, 14141625811, 14025457637, 13908756446, 13791590616, 13673778808, 13555330635, 13436225818,
  13316458857, 13196039539, 13074946776, 12953174774, 12830812651, 12707759213, 12584008281, 12459553578, 12334388666, 12208506990,
  12081901872, 11954583610, 11826528042, 11697728046, 11568176306, 11437883376, 11306823577, 11174989119, 11042390710, 10909001411,
  10774870416, 10639950866, 10504214506, 10367652330, 10230255060, 10092013200, 9952937860, 9812998129, 9672183725, 9530484108,
  9387888397, 9244407904, 9100008614, 8954678672, 8808405889, 8661212007, 8513067876, 8363908113, 8213773266, 8062636863,
  7910461789, 7757273903, 7603013045, 7447714639, 7291304289, 7133803197, 6975182571, 6815421589, 6654504340, 6492406551,
  6329102745, 6164574024, 5998796754, 5831746436, 5663399345, 5493723170, 5322713875, 5150316129, 4976498103, 4801226238,
  4624464801, 4446175597, 4266318847, 4084850995, 3901726616, 3716896371, 3530318814, 3341922081, 3151644373, 2959418663,
  2765171428, 2568821979, 2370281890, 2169452601, 1966228550, 1760478643, 1552061916, 1340816265, 1126552106, 909046917,
  688029038, 463166690, 234039408, 0]

private def eVec130 : List Nat :=
[0, 9024935, 18019340, 26982959, 35915533, 44816811, 53686539, 62524468, 71330350, 80103941,
  88844996, 97553275, 106228538, 114870549, 123479072, 132053875, 140594728, 149101403, 157573673, 166011315,
  174414107, 182781830, 191114266, 199411201, 207672421, 215897717, 224086879, 232239702, 240355982, 248435518,
  256478109, 264483559, 272451672, 280382257, 288275122, 296130079, 303946942, 311725528, 319465655, 327167143,
  334829816, 342453498, 350038018, 357583203, 365088887, 372554903, 379981088, 387367279, 394713318, 402019046,
  409284311, 416508957, 423692835, 430835797, 437937696, 444998387, 452017730, 458995584, 465931811, 472826277,
  479678848, 486489392, 493257780, 499983887, 506667586, 513308755, 519907273, 526463022, 532975886, 539445749,
  545872501, 552256029, 558596227, 564892988, 571146208, 577355785, 583521619, 589643612, 595721667, 601755691,
  607745592, 613691279, 619592664, 625449662, 631262188, 637030159, 642753496, 648432119, 654065954, 659654923,
  665198956, 670697981, 676151929, 681560733, 686924328, 692242650, 697515638, 702743231, 707925373, 713062006,
  718153076, 723198531, 728198320, 733152394, 738060705, 742923207, 747739857, 752510613, 757235434, 761914281,
  766547117, 771133907, 775674617, 780169214, 784617669, 789019952, 793376036, 797685895, 801949506, 806166845,
  810337892, 814462628, 818541034, 822573094, 826558794, 830498120, 834391060, 838237607, 842037752, 845791495,
  849498833, 853159770, 856774311, 860342464, 863864238, 867339648, 870768708, 874151437, 877487854, 880777984,
  884021851, 887219484, 890370911, 893476166, 896535283, 899548298, 902515251, 905436182, 908311135, 911140154,
  913923287, 916660584, 919352094, 921997872, 924597972, 927152451, 929661368, 932124782, 934542758, 936915357,
  939242646, 941524693, 943761565, 945953335, 948100073, 950201854, 952258753, 954270847, 956238214, 958160933,
  960039086, 961872755, 963662024, 965406979, 967107705, 968764291, 970376826, 971945400, 973470104, 974951031,
  976388276, 977781933, 979132099, 980438870, 981702345, 982922624, 984099806, 985233994, 986325290, 987373797,
  988379619, 989342862, 990263632, 991142036, 991978182, 992772179, 993524136, 994234164, 994902374, 995528878,
  996113788, 996657219, 997159284, 997620098, 998039777, 998418436, 998756194, 999053167, 999309473, 999525232,
  999700562, 999835583, 999930415, 999985181, 1000000000, 999974995, 999910289, 999806004, 999662263, 999479191,
  999256912, 998995550, 998695231, 998356079, 997978221, 997561783, 997106892, 996613673, 996082255, 995512765,
  994905331, 994260081, 993577143, 992856646, 992098718, 991303489, 990471089, 989601646, 988695291, 987752153,
  986772363, 985756051, 984703347, 983614382, 982489288, 981328194, 980131231, 978898532, 977630227, 976326448,
  974987325, 973612992, 972203578, 970759216, 969280038, 967766175, 966217893, 964635459, 963019134, 961369179,
  959685854, 957969413, 956220114, 954438207, 952623944, 950777574, 948899343, 946989498, 945048280, 943075932,
  941072693, 939038800, 936974489, 934879995, 932755549, 930601382, 928417722, 926204797, 923962831, 921692048,
  919392669, 917064915, 914709003, 912325151, 909913573, 907474483, 905008091, 902514609, 899994245, 897447205,
  894873694, 892273916, 889648074, 886996368, 884318996, 881616156, 878888044, 876134854, 873356780, 870554013,
  867726742, 864875157, 861999443, 859099788, 856176374, 853229385, 850259002, 847265405, 844248773, 841209283,
  838147110, 835062429, 831955414, 828826235, 825675064, 822502070, 819307420, 816091282, 812853820, 809595198,
  806315580, 803015126, 799693998, 796352353, 792990351, 789608146, 786205896, 782783754, 779341873, 775880405,
  772399500, 768899309, 765379979, 761841657, 758284491, 754708624, 751114201, 747501364, 743870255, 740221015,
  736553782, 732868696, 729165894, 725445512, 721707685, 717952548, 714180233, 710390872, 706584598, 702761540,
  698921826, 695065586, 691192946, 687304033, 683398971, 679477885, 675540899, 671588133, 667619711, 663635751,
  659636375, 655621700, 651591844, 647546923, 643487055, 639412353, 635322932, 631218904, 627100384, 622967481,
  618820306, 614658970, 610483581, 606294247, 602091076, 597874174, 593643647, 589399599, 585142134, 580871356,
  576587367, 572290269, 567980162, 563657147, 559321323, 554985499, 550649675, 546313851, 541978027, 537642203,
  533306379, 528970555, 524634731, 520298907, 515963083, 511627259, 507291435, 502955611, 498619787, 494283963,
  489948139, 485612315, 481276491, 476940667, 472604843, 468269019, 463933195, 459597371, 455261547, 450925723,
  446589899, 442254075, 437918251, 433582427, 429246603, 424910779, 420574955, 416239131, 411903307, 407567483,
  403231659, 398895835, 394560011, 390224187, 385888363, 381552539, 377216715, 372880891, 368545067, 364209243,
  359873419, 355537595, 351201771, 346865947, 342530123, 338194299, 333858475, 329522651, 325186827, 320851003,
  316515179, 312179355, 307843531, 303507707, 299171883, 294836059, 290500235, 286164411, 281828587, 277492763,
  273156939, 268821115, 264485291, 260149467, 255813643, 251477819, 247141995, 242806171, 238470347, 234134523,
  229798699, 225462875, 221127051, 216791227, 212455403, 208119579, 203783755, 199447931, 195112107, 190776283,
  186440459, 182104635, 177768811, 173432987, 169097163, 164761339, 160425515, 156089691, 151753867, 147418043,
  143082219, 138746395, 134410571, 130074747, 125738923, 121403099, 117067275, 112731450, 108395625, 104059800,
  99723975, 95388150, 91052325, 86716500, 82380675, 78044850, 73709025, 69373200, 65037375, 60701550,
  56365725, 52029900, 47694075, 43358250, 39022425, 34686600, 30350775, 26014950, 21679125, 17343300,
  13007475, 8671650, 4335825, 0]

private def u130 : List Nat :=
[0, 185310433, 369901443, 553773012, 736925120, 919357745, 1101070866, 1282064462, 1462338510, 1641892987,
  1820727872, 1998843141, 2176238773, 2352914745, 2528871035, 2704107622, 2878624485, 3052421603, 3225498956, 3397856525,
  3569494291, 3740412236, 3910610343, 4080088597, 4248846982, 4416885484, 4584204091, 4750802790, 4916681571, 5081840424,
  5246279341, 5409998315, 5572997340, 5735276412, 5896835528, 6057674686, 6217793886, 6377193129, 6535872417, 6693831754,
  6851071146, 7007590601, 7163390127, 7318469734, 7472829433, 7626469238, 7779389164, 7931589226, 8083069443, 8233829833,
  8383870417, 8533191217, 8681792256, 8829673559, 8976835151, 9123277060, 9268999313, 9414001941, 9558284973, 9701848442,
  9844692380, 9986816820, 10128221797, 10268907347, 10408873506, 10548120309, 10686647795, 10824456002, 10961544968, 11097914733,
  11233565336, 11368496816, 11502709213, 11636202568, 11768976920, 11901032309, 12032368774, 12162986355, 12292885091, 12422065020,
  12550526180, 12678268608, 12805292341, 12931597413, 13057183859, 13182051712, 13306201003, 13429631762, 13552344017, 13674337795,
  13795613121, 13916170017, 14036008503, 14155128597, 14273530313, 14391213664, 14508178660, 14624425306, 14739953605, 14854763555,
  14968855152, 15082228387, 15194883247, 15306819713, 15418037764, 15528537371, 15638318501, 15747381116, 15855725170, 15963350613,
  16070257387, 16176445427, 16281914661, 16386665008, 16490696381, 16594008683, 16696601807, 16798475637, 16899630047, 17000064900,
  17099780047, 17198775326, 17297050563, 17394605570, 17491440142, 17587554059, 17682947082, 17777618991, 17871569585, 17964798679,
  18057306104, 18149091708, 18240155354, 18330496926, 18420116319, 18509013442, 18597188219, 18684640588, 18771370500, 18857377920,
  18942662826, 19027225208, 19111065068, 19194182419, 19276577287, 19358249707, 19439199727, 19519427403, 19598932801, 19677715997,
  19755777077, 19833116134, 19909733270, 19985628595, 20060802226, 20135254288, 20208984913, 20281994239, 20354282411, 20425849580,
  20496695901, 20566821535, 20636226648, 20704911410, 20772875996, 20840120583, 20906645353, 20972450495, 21037536212, 21101902706,
  21165550183, 21228478848, 21290688907, 21352180566, 21412954032, 21473009509, 21532347207, 21590967334, 21648870096, 21706055696,
  21762524335, 21818276211, 21873311519, 21927630450, 21981233191, 22034119925, 22086290830, 22137746080, 22188485843, 22238510281,
  22287819550, 22336413800, 22384293177, 22431457821, 22477907862, 22523643423, 22568664617, 22612971548, 22656564312, 22699442993,
  22741607666, 22783058394, 22823795228, 22863818208, 22903127362, 22941722704, 22979604235, 23016771943, 23053225803, 23088965771,
  23123991790, 23158303785, 23191901665, 23224785322, 23256954627, 23288409436, 23319149582, 23349174879, 23378485120, 23407080076,
  23434959496, 23462123104, 23488570600, 23514301658, 23539315926, 23563613025, 23587192546, 23610054051, 23632197073, 23653621111,
  23674325631, 23694310064, 23713573804, 23732116207, 23749936587, 23767034218, 23783408329, 23799058102, 23813982672, 23828181122,
  23841652481, 23854395721, 23866409753, 23877693422, 23888245507, 23898064711, 23907149660, 23915498895, 23923110864, 23929983916,
  23936116291, 23941506106, 23946151345, 23950049838, 23953199241, 23955597000, 23957245237, 23958146120, 23958301697, 23957713855,
  23956384526, 23954315606, 23951509674, 23947967948, 23943692255, 23938684384, 23932946087, 23926479079, 23919285038, 23911365603,
  23902722377, 23893356880, 23883270639, 23872465145, 23860941850, 23848702170, 23835747480, 23822079072, 23807698247, 23792606267,
  23776804357, 23760293701, 23743075397, 23725150553, 23706520239, 23687185484, 23667147278, 23646406572, 23624964276, 23602821261,
  23579978303, 23556436192, 23532195677, 23507257465, 23481622222, 23455290572, 23428263772, 23400543594, 23372130404, 23343024637,
  23313226570, 23282736434, 23251554535, 23219681014, 23187115967, 23153860173, 23119913628, 23085276280, 23049948029, 23013928727,
  22977218176, 22939816128, 22901722417, 22862936692, 22823458549, 22783287532, 22742423270, 22700865196, 22658612688, 22615665212,
  22572022029, 22527682786, 22482646772, 22436913063, 22390480673, 22343348553, 22295515589, 22246980761, 22197742818, 22147800441,
  22097152239, 22045796748, 21993732604, 21940958189, 21887471809, 21833271687, 21778356229, 21722723627, 21666371585, 21609298137,
  21551501128, 21492978134, 21433726948, 21373744919, 21313029687, 21251578338, 21189388145, 21126456180, 21062779376, 20998354569,
  20933178431, 20867247465, 20800558054, 20733106429, 20664888660, 20595900666, 20526138147, 20455596807, 20384271956, 20312158696,
  20239251908, 20165546239, 20091036081, 20015715564, 19939578529, 19862618515, 19784828730, 19706202116, 19626731116, 19546407757,
  19465223611, 19383169749, 19300236690, 19216414346, 19131691949, 19046058000, 18959500082, 18872004789, 18783557570, 18694142529,
  18603742179, 18512337078, 18419905383, 18326422184, 18231857783, 18136817734, 18041309959, 17945321079, 17848832109, 17751850992,
  17654374846, 17556494367, 17458035254, 17359077793, 17259618973, 17159655741, 17059185001, 16958203615, 16856708401, 16754696134,
  16652157639, 16549095503, 16445506357, 16341386785, 16236733319, 16131542439, 16025804384, 15919521726, 15812690783, 15705307830,
  15597369059, 15488864148, 15379795656, 15270159619, 15159951981, 15049168634, 14937805403, 14825858045, 14713322243, 14600186683,
  14486453839, 14372119172, 14257178063, 14141625812, 14025457638, 13908756447, 13791590617, 13673778809, 13555330636, 13436225819,
  13316458858, 13196039540, 13074946777, 12953174775, 12830812652, 12707759214, 12584008282, 12459553579, 12334388667, 12208506991,
  12081901873, 11954583611, 11826528043, 11697728047, 11568176307, 11437883377, 11306823578, 11174989120, 11042390711, 10909001412,
  10774870417, 10639950867, 10504214507, 10367652331, 10230255061, 10092013201, 9952937861, 9812998130, 9672183726, 9530484109,
  9387888398, 9244407905, 9100008615, 8954678673, 8808405890, 8661212008, 8513067877, 8363908114, 8213773267, 8062636864,
  7910461790, 7757273904, 7603013046, 7447714640, 7291304290, 7133803198, 6975182572, 6815421590, 6654504341, 6492406552,
  6329102746, 6164574025, 5998796755, 5831746437, 5663399346, 5493723171, 5322713876, 5150316130, 4976498104, 4801226239,
  4624464802, 4446175598, 4266318848, 4084850996, 3901726617, 3716896372, 3530318815, 3341922082, 3151644374, 2959418664,
  2765171429, 2568821980, 2370281891, 2169452602, 1966228551, 1760478644, 1552061917, 1340816266, 1126552107, 909046918,
  688029039, 463166691, 234039409, 0]

private def c170_out : List Nat :=
[0, 154969276, 309338908, 463108752, 616278656, 768848458, 920817988, 1072187084, 1222955594, 1373123377,
  1522690304, 1671656255, 1820021117, 1967784787, 2114947169, 2261508174, 2407467723, 2552825743, 2697582169, 2841736944,
  2985290016, 3128241342, 3270590886, 3412338617, 3553484511, 3694028550, 3833970724, 3973311028, 4112049462, 4250186033,
  4387720753, 4524653640, 4660984718, 4796714017, 4931841571, 5066367419, 5200291605, 5333614177, 5466335189, 5598454698,
  5729972766, 5860889457, 5991204841, 6120918992, 6250031986, 6378543904, 6506454829, 6633764849, 6760474054, 6886582538,
  7012090397, 7136997730, 7261304638, 7385011228, 7508117607, 7630623882, 7752530165, 7873836568, 7994543206, 8114650195,
  8234157653, 8353065699, 8471374453, 8589084038, 8706194576, 8822706190, 8938619005, 9053933147, 9168648740, 9282765910,
  9396284783, 9509205486, 9621528144, 9733252883, 9844379828, 9954909105, 10064840837, 10174175149, 10282912163, 10391052001,
  10498594783, 10605540629, 10711889656, 10817641981, 10922797718, 11027356979, 11131319875, 11234686518, 11337457022, 11439631498,
  11541210056, 11642192801, 11742579835, 11842371256, 11941567159, 12040167636, 12138172776, 12235582664, 12332397382, 12428617006,
  12524241607, 12619271251, 12713706000, 12807545910, 12900791031, 12993441408, 13085497080, 13176958080, 13267824435, 13358096166,
  13447773286, 13536855803, 13625343719, 13713237029, 13800535721, 13887239775, 13973349162, 14058863845, 14143783780, 14228108914,
  14311839184, 14394974518, 14477514835, 14559460044, 14640810045, 14721564726, 14801723966, 14881287633, 14960255584, 15038627664,
  15116403706, 15193583531, 15270166948, 15346153751, 15421543723, 15496336632, 15570532232, 15644130263, 15717130449, 15789532499,
  15861336106, 15932540946, 16003146678, 16073152944, 16142559366, 16211365549, 16279571078, 16347175517, 16414178410, 16480579279,
  16546377623, 16611572918, 16676164615, 16740152139, 16803534890, 16866312238, 16928483525, 16990048063, 17051005132, 17111353978,
  17171093812, 17230223808, 17288743101, 17346650784, 17403945907, 17460627471, 17516694428, 17572145676, 17626980055, 17681196341,
  17734793242, 17787769390, 17840123332, 17891853520, 17942958298, 17993435879, 18043287670, 18092515061, 18141119786, 18189103728,
  18236468205, 18283214515, 18329343913, 18374857662, 18419757005, 18464043168, 18507717358, 18550780737, 18593234476, 18635079728,
  18676317625, 18716949283, 18756975772, 18796398116, 18835217376, 18873434648, 18911050899, 18948067052, 18984484121, 19020303074,
  19055524887, 19090150659, 19124181271, 19157617558, 19190460364, 19222710573, 19254368990, 19285436402, 19315913577, 19345801264,
  19375100192, 19403811101, 19431934712, 19459471696, 19486422705, 19512788402, 19538569429, 19563766473, 19588380137, 19612410908,
  19635859319, 19658725881, 19681011636, 19702716595, 19723841241, 19744386036, 19764351422, 19783737820, 19802545629, 19820775229,
  19838426977, 19855501174, 19871998135, 19887918153, 19903261500, 19918028425, 19932219155, 19945833859, 19958872719, 19971335895,
  19983223523, 19994535717, 20005272530, 20015434028, 20025020255, 20034031229, 20042466946, 20050327375, 20057612462, 20064322128,
  20070456226, 20076014626, 20080997172, 20085403681, 20089233944, 20092487724, 20095165274, 20097267248, 20098793229, 20099742859,
  20100115662, 20099911134, 20099128830, 20097768185, 20095828601, 20093310010, 20090211748, 20086533119, 20082273393, 20077431808,
  20072007567, 20065999838, 20059407855, 20052230714, 20044467475, 20036117160, 20027178858, 20017651514, 20007534032, 19996825386,
  19985524397, 19973630182, 19961141589, 19948057304, 19934375971, 19920096184, 19905216492, 19889735516, 19873651704, 19856963452,
  19839669105, 19821766952, 19803255358, 19784132499, 19764396492, 19744045392, 19723077393, 19701490530, 19679282463, 19656451106,
  19632994227, 19608909390, 19584194326, 19558846424, 19532863298, 19506242137, 19478980271, 19451074877, 19422523026, 19393321712,
  19363467804, 19332958039, 19301789062, 19269957398, 19237459448, 19204291496, 19170449656, 19135930041, 19100728461, 19064840563,
  19028261823, 18990987531, 18953012781, 18914332462, 18874941234, 18834833522, 18794003494, 18752445105, 18710151925, 18667117195,
  18623333801, 18578794238, 18533490569, 18487414382, 18440556731, 18392908102, 18344458261, 18295196202, 18245110027, 18194186785,
  18142412284, 18089770806, 18036244752, 17981814111, 17926454803, 17870707694, 17814571044, 17758104692, 17701335884, 17644170199,
  17586605834, 17528636700, 17470265222, 17411489541, 17352307777, 17292718029, 17232713990, 17172298111, 17111468431, 17050222969,
  16988559723, 16926472147, 16863953612, 16801011160, 16737651918, 16673855275, 16609614372, 16544945757, 16479842537, 16414307252,
  16348361592, 16281969781, 16215124674, 16147828764, 16080089478, 16011894612, 15943241735, 15874128378, 15804552064, 15734510273,
  15664005560, 15593035376, 15521591967, 15449672677, 15377280094, 15304411529, 15231074902, 15157256832, 15082938331, 15008127339,
  14932820972, 14857109922, 14780819886, 14704031147, 14626740691, 14548945461, 14470642360, 14391828246, 14312499934, 14232654194,
  14152281849, 14071385482, 13989961722, 13908007148, 13825518290, 13742491624, 13658917385, 13574798141, 13490130207, 13404909854,
  13319133270, 13232790128, 13145882984, 13058407869, 12970360724, 12881737436, 12792533825, 12702745643, 12612368570, 12521391287,
  12429816262, 12337638952, 12244854733, 12151458900, 12057446666, 11962900933, 11867890072, 11772232740, 11675938543, 11578987197,
  11481373195, 11383106318, 11284165472, 11184544857, 11084333583, 10983430450, 10881829272, 10779523764, 10676507482, 10572773863,
  10468316222, 10363144848, 10257235571, 10150581261, 10043174593, 9935026113, 9826110131, 9716418848, 9605962963, 9494715528,
  9382725725, 9269946685, 9156350141, 9041927077, 8926668203, 8810564010, 8693625596, 8575822037, 8457143038, 8337578044,
  8217116161, 8095768685, 7973501586, 7850302992, 7726160698, 7601096428, 7475081013, 7348049052, 7220041073, 7091030582,
  6960980444, 6829916494, 6697778549, 6564602008, 6430312449, 6294931046, 6158428978, 6020785392, 5881984346, 5742001532,
  5600811436, 5458395124, 5314728920, 5169788281, 5023549436, 4875980026, 4727075961, 4576781853, 4425065812, 4271894214,
  4117231253, 3961038657, 3803276561, 3643901317, 3482867397, 3320125349, 3155633601, 2989320150, 2821123038, 2650975058,
  2478802484, 2304524390, 2128052075, 1949286653, 1768122172, 1584427060, 1398059756, 1208857389, 1016629351, 821151688,
  622150591, 419290701, 212144389, 0]

private def c171_out : List Nat :=
[0, 154527094, 308456684, 461788617, 614522730, 766658852, 918196820, 1069136480, 1219477690, 1369220320,
  1518364247, 1666909358, 1814855546, 1962202714, 2108950772, 2255099638, 2400649237, 2545599501, 2689950370, 2833701791,
  2976853718, 3119406111, 3261358937, 3402712170, 3543465789, 3683619780, 3823174135, 3962128852, 4100483933, 4238239388,
  4375395231, 4511951483, 4647908170, 4783265322, 4918022975, 5052181169, 5185739949, 5318699365, 5451059469, 5582820319,
  5713981977, 5844544508, 5974507981, 6103872468, 6232638046, 6360804794, 6488372796, 6615342137, 6741712907, 6867485197,
  6992659102, 7117234718, 7241212148, 7364591494, 7487372859, 7609556349, 7731142072, 7852130139, 7972520660, 8092313749,
  8211509520, 8330108089, 8448109573, 8565514089, 8682321756, 8798532693, 8914147021, 9029164860, 9143586331, 9257411554,
  9370640651, 9483273743, 9595310950, 9706752393, 9817598191, 9927848464, 10037503330, 10146562907, 10255027312, 10362896660,
  10470171065, 10576850639, 10682935494, 10788425739, 10893321481, 10997622825, 11101329878, 11204442749, 11306961545, 11408886369,
  11510217322, 11610954500, 11711097997, 11810647902, 11909604302, 12007967281, 12105736919, 12202913292, 12299496472, 12395486524,
  12490883510, 12585687486, 12679898504, 12773516608, 12866541839, 12958974231, 13050813811, 13142060602, 13232714620, 13322775874,
  13412244366, 13501120094, 13589403048, 13677093211, 13764190558, 13850695057, 13936606666, 14021925336, 14106651009, 14190783618,
  14274323087, 14357269330, 14439622252, 14521381748, 14602547703, 14683119991, 14763098477, 14842483013, 14921273440, 14999469588,
  15077071274, 15154078302, 15230490464, 15306307538, 15381529289, 15456155467, 15530185809, 15603620035, 15676457852, 15748698948,
  15820342998, 15891389657, 15961838564, 16031689339, 16100941583, 16169594879, 16237648788, 16305102852, 16371956590, 16438209500,
  16503861055, 16568910705, 16633357873, 16697201956, 16760442324, 16823078317, 16885109246, 16946534389, 17007352992, 17067564266,
  17127167384, 17186161480, 17244545648, 17302318937, 17359480349, 17416028837, 17471963299, 17527282577, 17581985449, 17636070624,
  17689536737, 17742382338, 17794605882, 17846205717, 17897180060, 17947530301, 17997257812, 18046364306, 18094851646, 18142721132,
  18189974046, 18236611627, 18282635120, 18328045752, 18372844732, 18417033252, 18460612459, 18503583507, 18545947534, 18587705657,
  18628858977, 18669408549, 18709355383, 18748700526, 18787445058, 18825589934, 18863136063, 18900084445, 18936436034, 18972191793,
  19007352807, 19041919945, 19075894029, 19109275891, 19142066401, 19174266353, 19205876523, 19236897666, 19267330520, 19297175803,
  19326434244, 19355106553, 19383193390, 19410695395, 19437613222, 19463947502, 19489698912, 19514868044, 19539455377, 19563461433,
  19586886715, 19609732252, 19631998049, 19653684580, 19674792298, 19695321636, 19715273007, 19734646802, 19753443391, 19771663125,
  19789306297, 19806373214, 19822864162, 19838779405, 19854119186, 19868883724, 19883073182, 19896687735, 19909727537, 19922192718,
  19934083386, 19945399587, 19956141383, 19966308811, 19975901884, 19984920593, 19993364902, 20001234752, 20008530059, 20015250672,
  20021396457, 20026967253, 20031962874, 20036383106, 20040227709, 20043496930, 20046191414, 20048310741, 20049854551, 20050822366,
  20051213679, 20051028043, 20050264891, 20048923626, 20047004173, 20044505868, 20041428014, 20037769882, 20033530708, 20028709695,
  20023306012, 20017318892, 20010747432, 20003590692, 19995847695, 19987517532, 19978599147, 19969091447, 19958993407, 19948303850,
  19937021894, 19925146388, 19912676022, 19899609441, 19885945244, 19871681983, 19856818283, 19841352595, 19825283321, 19808608808,
  19791327352, 19773437323, 19754936901, 19735824209, 19716097309, 19695754401, 19674793525, 19653212351, 19631008798, 19608180643,
  19584725458, 19560640982, 19535924615, 19510573978, 19484586271, 19457958835, 19430688857, 19402773419, 19374209528, 19344994064,
  19315123777, 19284595327, 19253405252, 19221549969, 19189025777, 19155828806, 19121955185, 19087400742, 19052161144, 19016231885,
  18979608277, 18942285435, 18904258270, 18865521467, 18826069476, 18785896491, 18744996495, 18703363087, 18660989541, 18617868776,
  18573993322, 18529355279, 18483946276, 18437757411, 18390779214, 18343001503, 18294413327, 18245002846, 18194757174, 18143662192,
  18091702262, 18038859876, 17985115128, 17930444067, 17875386936, 17819942004, 17764107531, 17707943356, 17651476725, 17594613217,
  17537351029, 17479684072, 17421614771, 17363141267, 17304261680, 17244974109, 17185272247, 17125158545, 17064631042, 17003687757,
  16942326688, 16880541289, 16818324931, 16755684656, 16692627591, 16629133125, 16565194399, 16500827960, 16436026917, 16370793809,
  16305150325, 16239060690, 16172517760, 16105524027, 16038086918, 15970194228, 15901843527, 15833032347, 15763758210, 15694018596,
  15623816060, 15553148052, 15482006819, 15410389705, 15338299298, 15265732910, 15192698460, 15119182567, 15045166243, 14970657428,
  14895653237, 14820244364, 14744256505, 14667769943, 14590781663, 14513288610, 14435287685, 14356775747, 14277749611, 14198206048,
  14118135879, 14037541689, 13956420106, 13874767709, 13792581028, 13709856539, 13626584476, 13542767409, 13458401652, 13373483476,
  13288009068, 13201968103, 13115363136, 13028190198, 12940445230, 12852124119, 12763222685, 12673736680, 12583661784, 12492986678,
  12401713830, 12309838697, 12217356655, 12124262999, 12030552942, 11936309385, 11841600701, 11746245546, 11650253526, 11553604356,
  11456292530, 11358327830, 11259689160, 11160370721, 11060461623, 10959860667, 10858561665, 10756558334, 10653844229, 10550412787,
  10446257323, 10341388126, 10235781026, 10129428893, 10022324401, 9914478097, 9805864292, 9696475186, 9586321478, 9475376220,
  9363688594, 9251211731, 9137917364, 9023796476, 8908839779, 8793037763, 8676401526, 8558900144, 8440523322, 8321260505,
  8201100799, 8080055500, 7958090578, 7835194161, 7711354043, 7586591949, 7460878711, 7334148926, 7206443123, 7077734809,
  6947986847, 6817225074, 6685389306, 6552514942, 6418527560, 6283448334, 6147248443, 6009907034, 5871408164, 5731727527,
  5590839608, 5448725472, 5305361444, 5160722982, 5014786314, 4867519080, 4718917191, 4568925260, 4417511396, 4264641975,
  4110281191, 3954390772, 3796930852, 3637857784, 3477126040, 3314686169, 3150496598, 2984485323, 2816590388, 2646744585,
  2474874188, 2300898271, 2124728133, 1946264887, 1765402583, 1582009648, 1395944520, 1207044330, 1015118468, 819942982,
  621244062, 418686348, 211842212, 0]

private def c172_m0 : List Nat :=
[0, 153199911, 305806651, 457820091, 609240109, 760066594, 910299446, 1059938573, 1208983890, 1357435320,
  1505292793, 1652556247, 1799225626, 1945300882, 2090781972, 2235668862, 2379961522, 2523659930, 2666764070, 2809273932,
  2951189511, 3092510809, 3233237832, 3373370593, 3512909110, 3651853405, 3790203506, 3927959446, 4065121264, 4201689003,
  4337662711, 4473042440, 4607828246, 4742020190, 4875618336, 5008622753, 5141033512, 5272850688, 5404074361, 5534704612,
  5664741527, 5794185194, 5923035705, 6051293153, 6178957637, 6306029256, 6432508112, 6558394309, 6683687954, 6808389158,
  6932498031, 7056014686, 7178939237, 7301271800, 7423012492, 7544161432, 7664718740, 7784684537, 7904058945, 8022842087,
  8141034086, 8258635066, 8375645151, 8492064467, 8607893138, 8723131289, 8837779046, 8951836533, 9065303874, 9178181194,
  9290468615, 9402166261, 9513274253, 9623792712, 9733721757, 9843061508, 9951812081, 10059973592, 10167546154, 10274529880,
  10380924880, 10486731261, 10591949130, 10696578593, 10800619760, 10904072736, 11006937625, 11109214527, 11210903538, 11312004751,
  11412518255, 11512444134, 11611782472, 11710533348, 11808696836, 11906273006, 12003261923, 12099663646, 12195478229, 12290705721,
  12385346167, 12479399603, 12572866062, 12665745570, 12758038146, 12849743804, 12940862550, 13031394385, 13121339303, 13210697292,
  13299468333, 13387652398, 13475249451, 13562259448, 13648682337, 13734518058, 13819766541, 13904427707, 13988501467, 14071987724,
  14154886371, 14237197289, 14318920349, 14400055413, 14480602332, 14560560944, 14639931076, 14718712543, 14796905146, 14874508675,
  14951522906, 15027947602, 15103782511, 15179027367, 15253681890, 15327745783, 15401218735, 15474100418, 15546390486, 15618088577,
  15689194310, 15759707286, 15829627086, 15898953272, 15967685385, 16035822945, 16103365449, 16170312372, 16236663163, 16302417248,
  16367574025, 16432132865, 16496093111, 16559454076, 16622215042, 16684375257, 16745933936, 16806890257, 16867243359, 16926992340,
  16986136255, 17044674114, 17102604876, 17159927448, 17216640680, 17272743360, 17328234209, 17383111872, 17437374913, 17491021802,
  17544050903, 17596460451, 17648251814, 17699426341, 17749985364, 17799930196, 17849262491, 17897984052, 17946096123, 17993599929,
  18040496653, 18086787486, 18132473600, 18177556150, 18222036273, 18265915063, 18309193622, 18351873033, 18393954363, 18435438660,
  18476326928, 18516620126, 18556319250, 18595425331, 18633939273, 18671861936, 18709194271, 18745937184, 18782091589, 18817658522,
  18852638805, 18887033213, 18920842531, 18954067583, 18986709117, 19018767863, 19050244532, 19081139817, 19111454392, 19141188941,
  19170344130, 19198920577, 19226918879, 19254339646, 19281183469, 19307450980, 19333142731, 19358259160, 19382800749, 19406767960,
  19430161779, 19452982174, 19475229579, 19496904408, 19518007056, 19538537897, 19558497284, 19577885550, 19596703007, 19614949912,
  19632626536, 19649733128, 19666269916, 19682237106, 19697634883, 19712463375, 19726722722, 19740413044, 19753534436, 19766086973,
  19778070668, 19789485550, 19800331623, 19810608868, 19820317243, 19829456682, 19838027093, 19846028361, 19853460305, 19860322760,
  19866615536, 19872338416, 19877491157, 19882073491, 19886085632, 19889528191, 19892400720, 19894702832, 19896434022, 19897593756,
  19898181562, 19898196846, 19897638984, 19896507875, 19894802829, 19892523125, 19889668008, 19886236692, 19882228356, 19877642145,
  19872477270, 19866732805, 19860407788, 19853501220, 19846012169, 19837939559, 19829282276, 19820039274, 19810209356, 19799791618,
  19788784889, 19777187841, 19764999100, 19752217247, 19738840816, 19724868413, 19710298474, 19695129383, 19679359472, 19662987019,
  19646010380, 19628427720, 19610237147, 19591436708, 19572024589, 19551998817, 19531357049, 19510097192, 19488217010, 19465714066,
  19442586087, 19418830462, 19394444802, 19369426299, 19343772284, 19317479936, 19290546330, 19262968465, 19234743216, 19205867328,
  19176337454, 19146150130, 19115301768, 19083788665, 19051606949, 19018752747, 18985221888, 18951010039, 18916112697, 18880525176,
  18844242596, 18807259872, 18769571697, 18731172529, 18692056570, 18652217815, 18611649875, 18570346038, 18528299240, 18485502030,
  18441946529, 18397624389, 18352526735, 18306644128, 18259966418, 18212482692, 18164181154, 18115048967, 18065072067, 18014234880,
  17962519973, 17909907528, 17856373705, 17802455517, 17748151260, 17693459202, 17638377603, 17582966302, 17527252545, 17471141910,
  17414632595, 17357718512, 17300402085, 17242681455, 17184554741, 17126020044, 17067071056, 17007710228, 16947935599, 16887745188,
  16827136992, 16766104467, 16704640983, 16642753582, 16580449391, 16517707799, 16454521947, 16390908382, 16326860213, 16262379979,
  16197489369, 16132152608, 16066362552, 16000121693, 15933437458, 15866297642, 15798699815, 15730641509, 15662120246, 15593133506,
  15523683844, 15453768710, 15383380351, 15312516111, 15241178578, 15169365063, 15097083487, 15024320467, 14951057017, 14877301075,
  14803049758, 14728393758, 14653158772, 14577425084, 14501189678, 14424449499, 14347201448, 14269442384, 14191169122, 14112378433,
  14033061138, 13953219822, 13872851113, 13791951590, 13710517782, 13628546167, 13546026978, 13462962785, 13379349902, 13295184599,
  13210463065, 13125174974, 13039322880, 12952902816, 12865910721, 12778342483, 12690193923, 12601460792, 12512138770, 12422216538,
  12331696564, 12240574305, 12148845137, 12056504355, 11963547172, 11870056489, 11776100679, 11681498397, 11586259251, 11490362955,
  11393804003, 11296592176, 11198706380, 11100140815, 11000984591, 10901136509, 10800590381, 10699339924, 10597378693, 10494700125,
  10391297535, 10287181212, 10182326986, 10076727726, 9970376108, 9863282678, 9755421747, 9646785515, 9537384681, 9427192296,
  9316257544, 9204533555, 9091992062, 8978624048, 8864420224, 8749371082, 8633487719, 8516739211, 8399115263, 8280605320,
  8161198488, 8040906062, 7919694014, 7797550471, 7674463227, 7550454007, 7425493642, 7299516731, 7172563802, 7044608362,
  6915613274, 6785604375, 6654521481, 6522399991, 6389165483, 6254839131, 6119392114, 5982803578, 5845057582, 5706129818,
  5565994773, 5424633511, 5282022357, 5138136769, 4992952975, 4846438615, 4698589600, 4549350542, 4398689552, 4246573004,
  4092965094, 3937827548, 3781120502, 3622800308, 3462821438, 3301134441, 3137697744, 2972439343, 2805297282, 2636204353,
  2465086830, 2291863787, 2116446523, 1938736151, 1758626720, 1575986659, 1390674405, 1202527088, 1011354100, 816931487,
  618985441, 417180601, 211089339, 0]

private def c172_out : List Nat :=
[0, 153199345, 305805522, 457818401, 609237861, 760063790, 910296089, 1059934665, 1208979434, 1357430319,
  1505287250, 1652550164, 1799219006, 1945293727, 2090774286, 2235660647, 2379952781, 2523650666, 2666754286, 2809263631,
  2951178696, 3092499482, 3233225996, 3373358251, 3512896264, 3651840058, 3790189661, 3927945106, 4065106431, 4201673681,
  4337646902, 4473026147, 4607811473, 4742002939, 4875600610, 5008604555, 5141014845, 5272831555, 5404054764, 5534684555,
  5664721013, 5794164226, 5923014285, 6051271285, 6178935323, 6306006499, 6432484915, 6558370675, 6683663886, 6808364659,
  6932473104, 7055989334, 7178913463, 7301245607, 7422985883, 7544134410, 7664691308, 7784656698, 7904030702, 8022813442,
  8141005042, 8258605626, 8375615319, 8492034246, 8607862531, 8723100299, 8837747676, 8951804786, 9065271753, 9178148702,
  9290435755, 9402133036, 9513240666, 9623758766, 9733687456, 9843026854, 9951777077, 10059938241, 10167510460, 10274493845,
  10380888507, 10486694554, 10591912091, 10696541225, 10800582066, 10904034720, 11006899290, 11109175876, 11210864574, 11311965476,
  11412478672, 11512404246, 11611742282, 11710492859, 11808656051, 11906231928, 12003220555, 12099621991, 12195436290, 12290663502,
  12385303670, 12479356832, 12572823020, 12665702259, 12757994570, 12849699965, 12940818452, 13031350030, 13121294695, 13210652434,
  13299423227, 13387607047, 13475203858, 13562213616, 13648636270, 13734471758, 13819720011, 13904380950, 13988454487, 14071940524,
  14154838953, 14237149656, 14318872504, 14400007359, 14480554072, 14560512481, 14639882413, 14718663682, 14796856091, 14874459429,
  14951473471, 15027897981, 15103732707, 15178977383, 15253631729, 15327695448, 15401168229, 15474049743, 15546339646, 15618037574,
  15689143147, 15759655966, 15829575612, 15898901647, 15967633612, 16035771026, 16103313388, 16170260171, 16236610826, 16302364777,
  16367521423, 16432080135, 16496040256, 16559401098, 16622161944, 16684322042, 16745880607, 16806836816, 16867189809, 16926938684,
  16986082496, 17044620254, 17102550919, 17159873397, 17216586537, 17272689128, 17328179890, 17383057470, 17437320430, 17490967241,
  17543996267, 17596405743, 17648197036, 17699371496, 17749930454, 17799875224, 17849207460, 17897928965, 17946040982, 17993544736,
  18040441411, 18086732197, 18132418267, 18177500776, 18221980860, 18265859614, 18309138139, 18351817519, 18393898820, 18435383090,
  18476271334, 18516564511, 18556263616, 18595369680, 18633883608, 18671806259, 18709138585, 18745881490, 18782035890, 18817602820,
  18852583102, 18886977511, 18920786833, 18954011891, 18986653434, 19018712191, 19050188874, 19081084174, 19111398766, 19141133335,
  19170288546, 19198865017, 19226863345, 19254284141, 19281127994, 19307395538, 19333087324, 19358203790, 19382745418, 19406712670,
  19430106532, 19452926972, 19475174424, 19496849302, 19517952001, 19538482895, 19558442337, 19577830660, 19596648176, 19614895142,
  19632571828, 19649678484, 19666215338, 19682182596, 19697580444, 19712409008, 19726668429, 19740358827, 19753480297, 19766032914,
  19778016691, 19789431656, 19800277814, 19810555146, 19820263610, 19829403139, 19837973642, 19845975004, 19853407044, 19860269597,
  19866562472, 19872285452, 19877438296, 19882020734, 19886032980, 19889475646, 19892348285, 19894650507, 19896381809, 19897541657,
  19898129578, 19898144979, 19897587236, 19896456247, 19894751323, 19892471742, 19889616750, 19886185561, 19882177353, 19877591272,
  19872426528, 19866682196, 19860357313, 19853450881, 19845961967, 19837889496, 19829232354, 19819989494, 19810159719, 19799742126,
  19788735543, 19777138642, 19764950050, 19752168348, 19738792069, 19724819820, 19710250036, 19695081101, 19679311347, 19662939053,
  19645962574, 19628380075, 19610189664, 19591389389, 19571977436, 19551951831, 19531310231, 19510050543, 19488170532, 19465667760,
  19442539954, 19418784503, 19394399019, 19369380693, 19343726856, 19317434688, 19290501263, 19262923581, 19234698516, 19205822812,
  19176293124, 19146105987, 19115257814, 19083744900, 19051563374, 19018709364, 18985178698, 18950967043, 18916069896, 18880482571,
  18844200188, 18807217663, 18769529688, 18731130720, 18692014963, 18652176411, 18611608675, 18570305043, 18528258451, 18485461448,
  18441906156, 18397584225, 18352486782, 18306604386, 18259926889, 18212443377, 18164142054, 18115010083, 18065033400, 18014196431,
  17962481743, 17909869518, 17856335916, 17802417949, 17748113913, 17693422076, 17638340698, 17582929618, 17527216082, 17471105668,
  17414596574, 17357682712, 17300366506, 17242646097, 17184519604, 17125985128, 17067036361, 17007675754, 16947901346, 16887711155,
  16827103180, 16766070876, 16704607613, 16642720433, 16580416463, 16517675092, 16454489461, 16390876117, 16326828169, 16262348156,
  16197457767, 16132121227, 16066331392, 16000090754, 15933406740, 15866267145, 15798669539, 15730611454, 15662090412, 15593103893,
  15523654452, 15453739539, 15383351401, 15312487382, 15241150070, 15169336776, 15097055421, 15024292622, 14951029393, 14877273672,
  14803022576, 14728366797, 14653132032, 14577398565, 14501163380, 14424423422, 14347175592, 14269416749, 14191143708, 14112353240,
  14033036166, 13953195071, 13872826583, 13791927281, 13710493694, 13628522300, 13546003332, 13462939360, 13379326698, 13295161616,
  13210440303, 13125152433, 13039300560, 12952880717, 12865888843, 12778320826, 12690172487, 12601439577, 12512117776, 12422195765,
  12331676012, 12240553974, 12148825027, 12056484466, 11963527504, 11870037042, 11776081453, 11681479392, 11586240467, 11490344392,
  11393785661, 11296574055, 11198688480, 11100123136, 11000967133, 10901119272, 10800573365, 10699323129, 10597362119, 10494683772,
  10391281403, 10287165301, 10182311296, 10076712257, 9970360860, 9863267651, 9755406941, 9646770930, 9537370317, 9427178153,
  9316243622, 9204519854, 9091978582, 8978610789, 8864407186, 8749358265, 8633475123, 8516726836, 8399103109, 8280593387,
  8161186776, 8040894571, 7919682744, 7797539422, 7674452399, 7550443400, 7425483256, 7299506566, 7172553858, 7044598639,
  6915603772, 6785595094, 6654512421, 6522391151, 6389156864, 6254830733, 6119383937, 5982795622, 5845049847, 5706122304,
  5565987480, 5424626439, 5282015506, 5138130139, 4992946566, 4846432427, 4698583633, 4549344796, 4398684027, 4246567700,
  4092960011, 3937822686, 3781115861, 3622795888, 3462817239, 3301130463, 3137693987, 2972435807, 2805293967, 2636201259,
  2465083957, 2291861135, 2116444092, 1938733941, 1758624731, 1575984891, 1390672858, 1202525762, 1011352995, 816930603,
  618984778, 417180159, 211089118, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 513 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 383 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 93407223 94131310 1000000 tailC_130_1024 383 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 244293819055 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    244293819055 * 724087 ^ 80 ≤ 2 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 513, (runPrimalTours 513 130 1024 80 (gsInitList180 513)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 513) (b := 130) (epsP := 1024) (s_sub_b := 383) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 93407223) (bp := 94131310) (p := 724087) (q := 1000000)
    (D := 1000000000) (A := 244293819055) (B := 2) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 513 170 44000 8 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 343) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 513 171 44000 1 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 342) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 513 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 341) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 513 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 341) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 513 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 513 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 513 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 513 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 513 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 513 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 513 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 513 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 153199342 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 513 W14_D_FIN W14_EPS_172 (runCone 513 w14OuterCone c172_out) = 153199342 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 153199342 D24 (961295 * 961295) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 513 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 513 513 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 513 513 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 513, (gsSchedUQ24_180 513 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 513 w14OuterStages = (runPrimalTours 513 172 W14_EPS_172 23 (runPrimalTours 513 171 W14_EPS_172 1 (runPrimalTours 513 170 W14_EPS_172 8 (runPrimalTours 513 130 W14_EPS_PRE 80 (gsInitList180 513))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 513 w14OuterStages = (runPrimalTours 513 172 44000 23 (runPrimalTours 513 171 44000 1 (runPrimalTours 513 170 44000 8 (runPrimalTours 513 130 1024 80 (gsInitList180 513))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 513, (runPrimalTours 513 170 44000 8 (runPrimalTours 513 130 1024 80 (gsInitList180 513))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h_stage0_le r hr
  have h2 : ∀ r ≤ 513, (runPrimalTours 513 171 44000 1 (runPrimalTours 513 170 44000 8 (runPrimalTours 513 130 1024 80 (gsInitList180 513)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 513 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 513) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 513) (le_refl 513)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 513) (le_refl 513)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 153199342 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 513 W14_D_FIN W14_EPS_172
            (runCone 513 w14OuterCone (gsSchedUQ24_180 513 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 513 W14_D_FIN W14_EPS_172 (runCone 513 w14OuterCone c172_out) := hmono_n
      _ = 153199342 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((153199342 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((961295 * 961295 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
