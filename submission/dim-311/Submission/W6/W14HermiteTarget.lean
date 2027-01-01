import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 311` Hermite Multiplier (`gamma = 16499256 / 1000000 = 16.499256`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x11` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `94063600` (`gamma_exact = 16.499230 <= 16.499256`).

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
def W14_GAMMA_NUM : Nat := 16499256
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 11 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  []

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
[0, 783025280, 1560998784, 2333920512, 3101790464, 3864608640, 4622375040, 5375089664, 6122752512, 6865363584,
  7602922880, 8335430400, 9062886144, 9785290112, 10502642304, 11214942720, 11922191360, 12624388224, 13321533312, 14013626624,
  14700668160, 15382657920, 16059595904, 16731482112, 17398316544, 18060099200, 18716830080, 19368509184, 20015136512, 20656712064,
  21293235840, 21924707840, 22551128064, 23172496512, 23788813184, 24400078080, 25006291200, 25607452544, 26203562112, 26794619904,
  27380625920, 27961580160, 28537482624, 29108333312, 29674132224, 30234879360, 30790574720, 31341218304, 31886810112, 32427350144,
  32962838400, 33493274880, 34018659584, 34538992512, 35054273664, 35564503040, 36069680640, 36569806464, 37064880512, 37554902784,
  38039873280, 38519792000, 38994658944, 39464474112, 39929237504, 40388949120, 40843608960, 41293217024, 41737773312, 42177277824,
  42611730560, 43041131520, 43465480704, 43884778112, 44299023744, 44708217600, 45112359680, 45511449984, 45905488512, 46294475264,
  46678410240, 47057293440, 47431124864, 47799904512, 48163632384, 48522308480, 48875932800, 49224505344, 49568026112, 49906495104,
  50239912320, 50568277760, 50891591424, 51209853312, 51523063424, 51831221760, 52134328320, 52432383104, 52725386112, 53013337344,
  53296236800, 53574084480, 53846880384, 54114624512, 54377316864, 54634957440, 54887546240, 55135083264, 55377568512, 55615001984,
  55847383680, 56074713600, 56296991744, 56514218112, 56726392704, 56933515520, 57135586560, 57332605824, 57524573312, 57711489024,
  57893352960, 58070165120, 58241925504, 58408634112, 58570290944, 58726896000, 58878449280, 59024950784, 59166400512, 59302798464,
  59434144640, 59560439040, 59681681664, 59797872512, 59909011584, 60015098880, 60116134400, 60212118144, 60303050112, 60388930304,
  60469758720, 60545535360, 60616260224, 60681933312, 60742554624, 60798124160, 60848641920, 60894107904, 60934522112, 60969884544,
  61000195200, 61025454080, 61045661184, 61060816512, 61070920064, 61075971840, 61075971840, 61070920064, 61060816512, 61045661184,
  61025454080, 61000195200, 60969884544, 60934522112, 60894107904, 60848641920, 60798124160, 60742554624, 60681933312, 60616260224,
  60545535360, 60469758720, 60388930304, 60303050112, 60212118144, 60116134400, 60015098880, 59909011584, 59797872512, 59681681664,
  59560439040, 59434144640, 59302798464, 59166400512, 59024950784, 58878449280, 58726896000, 58570290944, 58408634112, 58241925504,
  58070165120, 57893352960, 57711489024, 57524573312, 57332605824, 57135586560, 56933515520, 56726392704, 56514218112, 56296991744,
  56074713600, 55847383680, 55615001984, 55377568512, 55135083264, 54887546240, 54634957440, 54377316864, 54114624512, 53846880384,
  53574084480, 53296236800, 53013337344, 52725386112, 52432383104, 52134328320, 51831221760, 51523063424, 51209853312, 50891591424,
  50568277760, 50239912320, 49906495104, 49568026112, 49224505344, 48875932800, 48522308480, 48163632384, 47799904512, 47431124864,
  47057293440, 46678410240, 46294475264, 45905488512, 45511449984, 45112359680, 44708217600, 44299023744, 43884778112, 43465480704,
  43041131520, 42611730560, 42177277824, 41737773312, 41293217024, 40843608960, 40388949120, 39929237504, 39464474112, 38994658944,
  38519792000, 38039873280, 37554902784, 37064880512, 36569806464, 36069680640, 35564503040, 35054273664, 34538992512, 34018659584,
  33493274880, 32962838400, 32427350144, 31886810112, 31341218304, 30790574720, 30234879360, 29674132224, 29108333312, 28537482624,
  27961580160, 27380625920, 26794619904, 26203562112, 25607452544, 25006291200, 24400078080, 23788813184, 23172496512, 22551128064,
  21924707840, 21293235840, 20656712064, 20015136512, 19368509184, 18716830080, 18060099200, 17398316544, 16731482112, 16059595904,
  15382657920, 14700668160, 14013626624, 13321533312, 12624388224, 11922191360, 11214942720, 10502642304, 9785290112, 9062886144,
  8335430400, 7602922880, 6865363584, 6122752512, 5375089664, 4622375040, 3864608640, 3101790464, 2333920512, 1560998784,
  783025280, 0]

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
[0, 113411389, 226108952, 338092704, 449362644, 559918761, 669761030, 778889407, 887303835, 995004240,
  1101990529, 1208262595, 1313820309, 1418663527, 1522792082, 1626205788, 1728904438, 1830887803, 1932155632, 2032707649,
  2132543554, 2231663021, 2330065698, 2427751206, 2524719136, 2620969050, 2716500481, 2811312928, 2905405858, 2998778701,
  3091430850, 3183361662, 3274570451, 3365056491, 3454819011, 3543857193, 3632170172, 3719757031, 3806616799, 3892748448,
  3978150889, 4062822967, 4146763461, 4229971074, 4312444432, 4394182076, 4475182454, 4555443915, 4634964699, 4713742923,
  4791776571, 4869063473, 4945601285, 5021387453, 5096424099, 5170713391, 5244257377, 5317057944, 5389117024, 5460436513,
  5531018990, 5600865673, 5669978389, 5738358927, 5806009039, 5872930440, 5939124808, 6004593782, 6069338965, 6133361877,
  6196664045, 6259246960, 6321112075, 6382260804, 6442694523, 6502414524, 6561422108, 6619718537, 6677305036, 6734182790,
  6790352895, 6845816461, 6900574556, 6954628210, 7007978413, 7060626116, 7112572229, 7163817623, 7214363074, 7264209372,
  7313357266, 7361807463, 7409560629, 7456617388, 7502978997, 7548647229, 7593622448, 7637905090, 7681495432, 7724393705,
  7766600215, 7808115103, 7848938465, 7889071080, 7928512944, 7967264005, 8005324163, 8042693270, 8079371128, 8115357489,
  8150652187, 8185254871, 8219165137, 8252382529, 8284906676, 8316737011, 8347872912, 8378313845, 8408059072, 8437108239,
  8465460634, 8493115334, 8520071353, 8546327643, 8571883088, 8596736669, 8620887135, 8644333167, 8667073374, 8689106293,
  8710430558, 8731044552, 8750946581, 8770134868, 8788607819, 8806363626, 8823399993, 8839714954, 8855306354, 8870171769,
  8884308992, 8897715372, 8910388549, 8922325609, 8933523825, 8943980269, 8953691874, 8962655476, 8970867747, 8978325190,
  8985024189, 8990960973, 8996131613, 9000532028, 9004157918, 9007004987, 9009068545, 9010343694, 9010825316, 9010508056,
  9009386307, 9007454199, 9004705574, 9001133969, 8996732593, 8991494388, 8985411797, 8978476847, 8970681110, 8962015657,
  8952471007, 8942037072, 8930703084, 8918457544, 8905288036, 8891181152, 8876122342, 8860095710, 8843083769, 8825067078,
  8806023792, 8785929002, 8764753010, 8743101370, 8720982004, 8698381533, 8675280972, 8651688264, 8627600527, 8603108457,
  8578037753, 8552468701, 8526398290, 8499823467, 8472741136, 8445148160, 8417041356, 8388417499, 8359267413, 8329593686,
  8299392949, 8268661786, 8237396729, 8205594258, 8173244612, 8140350363, 8106907829, 8072913285, 8038362923, 8003246421,
  7967566338, 7931318710, 7894499481, 7857104543, 7819129721, 7780570772, 7741423379, 7701676228, 7661331793, 7620385535,
  7578832835, 7536668993, 7493889228, 7450576446, 7406799025, 7362375627, 7317315864, 7271599456, 7225220904, 7178189995,
  7130485641, 7082102049, 7033128335, 6983463307, 6933100784, 6882034490, 6830257987, 6777764720, 6724548011, 6670618158,
  6615950999, 6560539412, 6504376081, 6447471560, 6389800170, 6331354121, 6272144121, 6212143232, 6151400646, 6089869505,
  6027521554, 5964347787, 5900338926, 5835485475, 5769798544, 5703247222, 5635821227, 5567510019, 5498302717, 5428210633,
  5357199752, 5285258219, 5212373845, 5138568372, 5063812650, 4988041296, 4911294858, 4833546864, 4754760199, 4674960722,
  4594088273, 4512178276, 4429156336, 4345043653, 4259811436, 4173438863, 4085910023, 3997200643, 3907285246, 3816144934,
  3723756073, 3630094164, 3535135482, 3438847716, 3341226830, 3242217493, 3141787876, 3039904420, 2936531392, 2831630598,
  2725162257, 2617082814, 2507346844, 2395905008, 2282715860, 2167707536, 2050818237, 1931980936, 1811122110, 1688161070,
  1563009390, 1435568510, 1305732868, 1173371371, 1038343053, 900485811, 759610061, 615493281, 467863811, 316389872,
  160650999, 0]

private def eVec130 : List Nat :=
[0, 18792549, 37407511, 55844318, 74102424, 92181300, 110080436, 127799340, 145337541, 162694581,
  179870024, 196863450, 213674456, 230302656, 246747680, 263009177, 279086809, 294980256, 310689215, 326213395,
  341552523, 356706341, 371674604, 386457086, 401053570, 415463857, 429687761, 443725109, 457575745, 471239521,
  484716308, 498005985, 511108449, 524023605, 536751373, 549291685, 561644485, 573809728, 585787384, 597577430,
  609179858, 620594669, 631821877, 642861506, 653713589, 664378173, 674855313, 685145076, 695247536, 705162779,
  714890902, 724432010, 733786217, 742953648, 751935738, 760733915, 769349591, 777784172, 786039051, 794115609,
  802015218, 809739240, 817289026, 824665914, 831871237, 838906312, 845772450, 852470951, 859003103, 865370187,
  871573472, 877614218, 883493676, 889213086, 894773679, 900176677, 905423292, 910514728, 915452177, 920236825,
  924869846, 929352408, 933685667, 937870772, 941908863, 945801071, 949548517, 953152315, 956613570, 959933380,
  963112831, 966153003, 969054969, 971819790, 974448522, 976942212, 979301898, 981528612, 983623376, 985587205,
  987421107, 989126080, 990703117, 992153202, 993477311, 994676413, 995751470, 996703436, 997533258, 998241876,
  998830222, 999299220, 999649790, 999882841, 999999279, 1000000000, 999885894, 999657845, 999316728, 998863414,
  998298767, 997623641, 996838887, 995945349, 994943863, 993835259, 992620362, 991299988, 989874951, 988346054,
  986714096, 984979871, 983144165, 981207758, 979171425, 977035936, 974802052, 972470530, 970042122, 967517573,
  964897622, 962183003, 959374445, 956472670, 953478395, 950392332, 947215186, 943947659, 940590445, 937144235,
  933609713, 929987558, 926278445, 922483042, 918602013, 914636017, 910585708, 906451733, 902234737, 897935359,
  893554231, 889091983, 884549238, 879926617, 875224733, 870444196, 865585611, 860649579, 855636695, 850547550,
  845382732, 840142821, 834828397, 829440031, 823978293, 818443747, 812836953, 807158468, 801408841, 795588621,
  789698352, 783738570, 777709812, 771681054, 765652296, 759623538, 753594780, 747566022, 741537264, 735508506,
  729479748, 723450990, 717422232, 711393474, 705364716, 699335958, 693307200, 687278442, 681249684, 675220926,
  669192168, 663163410, 657134652, 651105894, 645077136, 639048378, 633019620, 626990862, 620962104, 614933346,
  608904588, 602875830, 596847072, 590818314, 584789556, 578760798, 572732040, 566703282, 560674524, 554645766,
  548617008, 542588250, 536559492, 530530734, 524501976, 518473218, 512444460, 506415702, 500386944, 494358186,
  488329428, 482300670, 476271912, 470243154, 464214396, 458185638, 452156880, 446128122, 440099364, 434070606,
  428041848, 422013090, 415984332, 409955574, 403926816, 397898058, 391869300, 385840542, 379811784, 373783026,
  367754268, 361725510, 355696752, 349667994, 343639236, 337610478, 331581720, 325552962, 319524204, 313495446,
  307466688, 301437930, 295409172, 289380414, 283351656, 277322898, 271294140, 265265382, 259236624, 253207866,
  247179108, 241150350, 235121592, 229092834, 223064076, 217035318, 211006560, 204977802, 198949044, 192920286,
  186891528, 180862770, 174834011, 168805252, 162776493, 156747734, 150718975, 144690216, 138661457, 132632698,
  126603939, 120575180, 114546421, 108517662, 102488903, 96460144, 90431385, 84402626, 78373867, 72345108,
  66316349, 60287590, 54258831, 48230072, 42201313, 36172554, 30143795, 24115036, 18086277, 12057518,
  6028759, 0]

private def u130 : List Nat :=
[0, 113411390, 226108953, 338092705, 449362645, 559918762, 669761031, 778889408, 887303836, 995004241,
  1101990530, 1208262596, 1313820310, 1418663528, 1522792083, 1626205789, 1728904439, 1830887804, 1932155633, 2032707650,
  2132543555, 2231663022, 2330065699, 2427751207, 2524719137, 2620969051, 2716500482, 2811312929, 2905405859, 2998778702,
  3091430851, 3183361663, 3274570452, 3365056492, 3454819012, 3543857194, 3632170173, 3719757032, 3806616800, 3892748449,
  3978150890, 4062822968, 4146763462, 4229971075, 4312444433, 4394182077, 4475182455, 4555443916, 4634964700, 4713742924,
  4791776572, 4869063474, 4945601286, 5021387454, 5096424100, 5170713392, 5244257378, 5317057945, 5389117025, 5460436514,
  5531018991, 5600865674, 5669978390, 5738358928, 5806009040, 5872930441, 5939124809, 6004593783, 6069338966, 6133361878,
  6196664046, 6259246961, 6321112076, 6382260805, 6442694524, 6502414525, 6561422109, 6619718538, 6677305037, 6734182791,
  6790352896, 6845816462, 6900574557, 6954628211, 7007978414, 7060626117, 7112572230, 7163817624, 7214363075, 7264209373,
  7313357267, 7361807464, 7409560630, 7456617389, 7502978998, 7548647230, 7593622449, 7637905091, 7681495433, 7724393706,
  7766600216, 7808115104, 7848938466, 7889071081, 7928512945, 7967264006, 8005324164, 8042693271, 8079371129, 8115357490,
  8150652188, 8185254872, 8219165138, 8252382530, 8284906677, 8316737012, 8347872913, 8378313846, 8408059073, 8437108240,
  8465460635, 8493115335, 8520071354, 8546327644, 8571883089, 8596736670, 8620887136, 8644333168, 8667073375, 8689106294,
  8710430559, 8731044553, 8750946582, 8770134869, 8788607820, 8806363627, 8823399994, 8839714955, 8855306355, 8870171770,
  8884308993, 8897715373, 8910388550, 8922325610, 8933523826, 8943980270, 8953691875, 8962655477, 8970867748, 8978325191,
  8985024190, 8990960974, 8996131614, 9000532029, 9004157919, 9007004988, 9009068546, 9010343695, 9010825317, 9010508057,
  9009386308, 9007454200, 9004705575, 9001133970, 8996732594, 8991494389, 8985411798, 8978476848, 8970681111, 8962015658,
  8952471008, 8942037073, 8930703085, 8918457545, 8905288037, 8891181153, 8876122343, 8860095711, 8843083770, 8825067079,
  8806023793, 8785929003, 8764753011, 8743101371, 8720982005, 8698381534, 8675280973, 8651688265, 8627600528, 8603108458,
  8578037754, 8552468702, 8526398291, 8499823468, 8472741137, 8445148161, 8417041357, 8388417500, 8359267414, 8329593687,
  8299392950, 8268661787, 8237396730, 8205594259, 8173244613, 8140350364, 8106907830, 8072913286, 8038362924, 8003246422,
  7967566339, 7931318711, 7894499482, 7857104544, 7819129722, 7780570773, 7741423380, 7701676229, 7661331794, 7620385536,
  7578832836, 7536668994, 7493889229, 7450576447, 7406799026, 7362375628, 7317315865, 7271599457, 7225220905, 7178189996,
  7130485642, 7082102050, 7033128336, 6983463308, 6933100785, 6882034491, 6830257988, 6777764721, 6724548012, 6670618159,
  6615951000, 6560539413, 6504376082, 6447471561, 6389800171, 6331354122, 6272144122, 6212143233, 6151400647, 6089869506,
  6027521555, 5964347788, 5900338927, 5835485476, 5769798545, 5703247223, 5635821228, 5567510020, 5498302718, 5428210634,
  5357199753, 5285258220, 5212373846, 5138568373, 5063812651, 4988041297, 4911294859, 4833546865, 4754760200, 4674960723,
  4594088274, 4512178277, 4429156337, 4345043654, 4259811437, 4173438864, 4085910024, 3997200644, 3907285247, 3816144935,
  3723756074, 3630094165, 3535135483, 3438847717, 3341226831, 3242217494, 3141787877, 3039904421, 2936531393, 2831630599,
  2725162258, 2617082815, 2507346845, 2395905009, 2282715861, 2167707537, 2050818238, 1931980937, 1811122111, 1688161071,
  1563009391, 1435568511, 1305732869, 1173371372, 1038343054, 900485812, 759610062, 615493282, 467863812, 316389873,
  160651000, 0]

private def c172_out : List Nat :=
[0, 94063601, 187543687, 280440987, 372756212, 464490055, 555643190, 646216301, 736210055, 825625068,
  914461939, 1002721277, 1090403673, 1177509760, 1264040089, 1349995098, 1435375269, 1520181063, 1604413468, 1688072450,
  1771158444, 1853671865, 1935613107, 2016982543, 2097780527, 2178007392, 2257663450, 2336748958, 2415264187, 2493209386,
  2570584783, 2647390584, 2723626974, 2799294081, 2874392045, 2948920985, 3022880998, 3096272158, 3169094478, 3241347986,
  3313032687, 3384148562, 3454695569, 3524673641, 3594082687, 3662922592, 3731193175, 3798894270, 3866025688, 3932587211,
  3998578597, 4063999578, 4128850367, 4193131576, 4256842757, 4319983522, 4382553367, 4444551758, 4505978222, 4566832166,
  4627112966, 4686820520, 4745954139, 4804513101, 4862496652, 4919904005, 4976734340, 5032986802, 5088660601, 5143754811,
  5198268471, 5252200581, 5305550210, 5358316282, 5410497682, 5462093364, 5513102132, 5563523082, 5613355042, 5662596684,
  5711246635, 5759303475, 5806765739, 5853632032, 5899900790, 5945570398, 5990639187, 6035105436, 6078967500, 6122223544,
  6164871676, 6206909944, 6248336534, 6289149471, 6329346414, 6368925269, 6407883801, 6446219572, 6483930309, 6521013401,
  6557466459, 6593286676, 6628471382, 6663017757, 6696922875, 6730183735, 6762797213, 6794760052, 6826068907, 6856720313,
  6886710683, 6916036312, 6944693329, 6972677862, 6999985739, 7026612627, 7052554023, 7077805241, 7102361401, 7126217419,
  7149367987, 7171807562, 7193530348, 7214530339, 7234801146, 7254336057, 7273128008, 7291169548, 7308452798, 7324969410,
  7340710509, 7355666656, 7369827702, 7383182733, 7395719953, 7407426525, 7418288385, 7428289959, 7437413814, 7445640132,
  7452945073, 7459865649, 7466400156, 7472546862, 7478304027, 7483731490, 7488856497, 7493584626, 7497914075, 7501838756,
  7505361093, 7508479227, 7511191277, 7513495344, 7515385119, 7516863054, 7517927189, 7518575541, 7518806109, 7518612348,
  7517987628, 7516938991, 7515473564, 7513570736, 7511223648, 7508448847, 7505239442, 7501597971, 7497546125, 7493048128,
  7488096836, 7482694741, 7476849270, 7470548218, 7463789155, 7456569613, 7448887114, 7440739138, 7432128239, 7423051869,
  7413502274, 7403476798, 7392978029, 7382003278, 7370560466, 7358636210, 7346211524, 7333294346, 7319881793, 7306064557,
  7291668335, 7276773411, 7261376769, 7245475354, 7229066067, 7212145767, 7194711269, 7176759344, 7158280813, 7139278261,
  7119748316, 7099687557, 7079092513, 7057959662, 7036279237, 7014053807, 6991279688, 6967953149, 6944070379, 6919621051,
  6894607721, 6869026421, 6842873090, 6816143616, 6788833820, 6760939453, 6732456195, 6703372727, 6673691517, 6643408022,
  6612517618, 6581015600, 6548897181, 6516245262, 6483128216, 6449364698, 6414964316, 6379906784, 6344186596, 6307813533,
  6270766501, 6233039700, 6194722240, 6155712922, 6116005558, 6075593865, 6034471398, 5992631594, 5950067767, 5906790208,
  5862774746, 5818014250, 5772501396, 5726246730, 5679224563, 5631427095, 5582865025, 5533511404, 5483415416, 5432530191,
  5380827462, 5328298212, 5274933152, 5220722774, 5165678175, 5109768431, 5052983247, 4995312068, 4936743999, 4877290337,
  4816917053, 4755612274, 4693363794, 4630193338, 4566071737, 4500933590, 4434819425, 4367702749, 4299546425, 4230376290,
  4160132159, 4088849432, 4016453688, 3942966099, 3868357846, 3792608074, 3715700842, 3637611842, 3558315561, 3477793063,
  3396020673, 3312973849, 3228628819, 3142953223, 3055942972, 2967542678, 2877720452, 2786442668, 2693673522, 2599374740,
  2503506458, 2406025028, 2306884922, 2206036689, 2103438756, 1999019119, 1892715822, 1784461657, 1674182898, 1561798619,
  1447220119, 1330348511, 1211077844, 1089276547, 964803057, 837494504, 707160280, 573576431, 436469149, 295503073,
  150250575, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 311 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 181 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 52105035 52508950 1000000 tailC_130_1024 181 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 103234227973 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    103234227973 * 403915 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 311, (runPrimalTours 311 130 1024 40 (gsInitList180 311)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 311) (b := 130) (epsP := 1024) (s_sub_b := 181) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 52105035) (bp := 52508950) (p := 403915) (q := 1000000)
    (D := 1000000000) (A := 103234227973) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 311 172 44000 11 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 139) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 311 W14_D_FIN W14_EPS_172 (runCone 311 w14OuterCone c172_out) = 94063600 := by
  change gsClosingVal 311 172 44000 c172_out = 94063600
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 94063600 D24 (16499256 * 16499256) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 311 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 311 311 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 311 311 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 311, (gsSchedUQ24_180 311 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 311 w14OuterStages = (runPrimalTours 311 172 W14_EPS_172 11 (runPrimalTours 311 130 W14_EPS_PRE 40 (gsInitList180 311))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 311 w14OuterStages = (runPrimalTours 311 172 44000 11 (runPrimalTours 311 130 1024 40 (gsInitList180 311))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 11 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 311 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 311) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 311) (le_refl 311)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 311) (le_refl 311)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 94063600 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 311 W14_D_FIN W14_EPS_172
            (runCone 311 w14OuterCone (gsSchedUQ24_180 311 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 311 W14_D_FIN W14_EPS_172 (runCone 311 w14OuterCone c172_out) := hmono_n
      _ = 94063600 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((94063600 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((16499256 * 16499256 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
