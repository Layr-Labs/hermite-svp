import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 619` Hermite Multiplier (`gamma = 2424178 / 10000 = 242.417800`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x9 -> 171x2 -> 172x18` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `184235117` (`gamma_exact = 242.410932 <= 242.417800`).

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
def W14_GAMMA_NUM : Nat := 2424178
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 9 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 18 W14_EPS_172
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
[0, 1560998784, 3116945792, 4667841024, 6213684480, 7754476160, 9290216064, 10820904192, 12346540544, 13867125120,
  15382657920, 16893138944, 18398568192, 19898945664, 21394271360, 22884545280, 24369767424, 25849937792, 27325056384, 28795123200,
  30260138240, 31720101504, 33175012992, 34624872704, 36069680640, 37509436800, 38944141184, 40373793792, 41798394624, 43217943680,
  44632440960, 46041886464, 47446280192, 48845622144, 50239912320, 51629150720, 53013337344, 54392472192, 55766555264, 57135586560,
  58499566080, 59858493824, 61212369792, 62561193984, 63904966400, 65243687040, 66577355904, 67905972992, 69229538304, 70548051840,
  71861513600, 73169923584, 74473281792, 75771588224, 77064842880, 78353045760, 79636196864, 80914296192, 82187343744, 83455339520,
  84718283520, 85976175744, 87229016192, 88476804864, 89719541760, 90957226880, 92189860224, 93417441792, 94639971584, 95857449600,
  97069875840, 98277250304, 99479572992, 100676843904, 101869063040, 103056230400, 104238345984, 105415409792, 106587421824, 107754382080,
  108916290560, 110073147264, 111224952192, 112371705344, 113513406720, 114650056320, 115781654144, 116908200192, 118029694464, 119146136960,
  120257527680, 121363866624, 122465153792, 123561389184, 124652572800, 125738704640, 126819784704, 127895812992, 128966789504, 130032714240,
  131093587200, 132149408384, 133200177792, 134245895424, 135286561280, 136322175360, 137352737664, 138378248192, 139398706944, 140414113920,
  141424469120, 142429772544, 143430024192, 144425224064, 145415372160, 146400468480, 147380513024, 148355505792, 149325446784, 150290336000,
  151250173440, 152204959104, 153154692992, 154099375104, 155039005440, 155973584000, 156903110784, 157827585792, 158747009024, 159661380480,
  160570700160, 161474968064, 162374184192, 163268348544, 164157461120, 165041521920, 165920530944, 166794488192, 167663393664, 168527247360,
  169386049280, 170239799424, 171088497792, 171932144384, 172770739200, 173604282240, 174432773504, 175256212992, 176074600704, 176887936640,
  177696220800, 178499453184, 179297633792, 180090762624, 180878839680, 181661864960, 182439838464, 183212760192, 183980630144, 184743448320,
  185501214720, 186253929344, 187001592192, 187744203264, 188481762560, 189214270080, 189941725824, 190664129792, 191381481984, 192093782400,
  192801031040, 193503227904, 194200372992, 194892466304, 195579507840, 196261497600, 196938435584, 197610321792, 198277156224, 198938938880,
  199595669760, 200247348864, 200893976192, 201535551744, 202172075520, 202803547520, 203429967744, 204051336192, 204667652864, 205278917760,
  205885130880, 206486292224, 207082401792, 207673459584, 208259465600, 208840419840, 209416322304, 209987172992, 210552971904, 211113719040,
  211669414400, 212220057984, 212765649792, 213306189824, 213841678080, 214372114560, 214897499264, 215417832192, 215933113344, 216443342720,
  216948520320, 217448646144, 217943720192, 218433742464, 218918712960, 219398631680, 219873498624, 220343313792, 220808077184, 221267788800,
  221722448640, 222172056704, 222616612992, 223056117504, 223490570240, 223919971200, 224344320384, 224763617792, 225177863424, 225587057280,
  225991199360, 226390289664, 226784328192, 227173314944, 227557249920, 227936133120, 228309964544, 228678744192, 229042472064, 229401148160,
  229754772480, 230103345024, 230446865792, 230785334784, 231118752000, 231447117440, 231770431104, 232088692992, 232401903104, 232710061440,
  233013168000, 233311222784, 233604225792, 233892177024, 234175076480, 234452924160, 234725720064, 234993464192, 235256156544, 235513797120,
  235766385920, 236013922944, 236256408192, 236493841664, 236726223360, 236953553280, 237175831424, 237393057792, 237605232384, 237812355200,
  238014426240, 238211445504, 238403412992, 238590328704, 238772192640, 238949004800, 239120765184, 239287473792, 239449130624, 239605735680,
  239757288960, 239903790464, 240045240192, 240181638144, 240312984320, 240439278720, 240560521344, 240676712192, 240787851264, 240893938560,
  240994974080, 241090957824, 241181889792, 241267769984, 241348598400, 241424375040, 241495099904, 241560772992, 241621394304, 241676963840,
  241727481600, 241772947584, 241813361792, 241848724224, 241879034880, 241904293760, 241924500864, 241939656192, 241949759744, 241954811520,
  241954811520, 241949759744, 241939656192, 241924500864, 241904293760, 241879034880, 241848724224, 241813361792, 241772947584, 241727481600,
  241676963840, 241621394304, 241560772992, 241495099904, 241424375040, 241348598400, 241267769984, 241181889792, 241090957824, 240994974080,
  240893938560, 240787851264, 240676712192, 240560521344, 240439278720, 240312984320, 240181638144, 240045240192, 239903790464, 239757288960,
  239605735680, 239449130624, 239287473792, 239120765184, 238949004800, 238772192640, 238590328704, 238403412992, 238211445504, 238014426240,
  237812355200, 237605232384, 237393057792, 237175831424, 236953553280, 236726223360, 236493841664, 236256408192, 236013922944, 235766385920,
  235513797120, 235256156544, 234993464192, 234725720064, 234452924160, 234175076480, 233892177024, 233604225792, 233311222784, 233013168000,
  232710061440, 232401903104, 232088692992, 231770431104, 231447117440, 231118752000, 230785334784, 230446865792, 230103345024, 229754772480,
  229401148160, 229042472064, 228678744192, 228309964544, 227936133120, 227557249920, 227173314944, 226784328192, 226390289664, 225991199360,
  225587057280, 225177863424, 224763617792, 224344320384, 223919971200, 223490570240, 223056117504, 222616612992, 222172056704, 221722448640,
  221267788800, 220808077184, 220343313792, 219873498624, 219398631680, 218918712960, 218433742464, 217943720192, 217448646144, 216948520320,
  216443342720, 215933113344, 215417832192, 214897499264, 214372114560, 213841678080, 213306189824, 212765649792, 212220057984, 211669414400,
  211113719040, 210552971904, 209987172992, 209416322304, 208840419840, 208259465600, 207673459584, 207082401792, 206486292224, 205885130880,
  205278917760, 204667652864, 204051336192, 203429967744, 202803547520, 202172075520, 201535551744, 200893976192, 200247348864, 199595669760,
  198938938880, 198277156224, 197610321792, 196938435584, 196261497600, 195579507840, 194892466304, 194200372992, 193503227904, 192801031040,
  192093782400, 191381481984, 190664129792, 189941725824, 189214270080, 188481762560, 187744203264, 187001592192, 186253929344, 185501214720,
  184743448320, 183980630144, 183212760192, 182439838464, 181661864960, 180878839680, 180090762624, 179297633792, 178499453184, 177696220800,
  176887936640, 176074600704, 175256212992, 174432773504, 173604282240, 172770739200, 171932144384, 171088497792, 170239799424, 169386049280,
  168527247360, 167663393664, 166794488192, 165920530944, 165041521920, 164157461120, 163268348544, 162374184192, 161474968064, 160570700160,
  159661380480, 158747009024, 157827585792, 156903110784, 155973584000, 155039005440, 154099375104, 153154692992, 152204959104, 151250173440,
  150290336000, 149325446784, 148355505792, 147380513024, 146400468480, 145415372160, 144425224064, 143430024192, 142429772544, 141424469120,
  140414113920, 139398706944, 138378248192, 137352737664, 136322175360, 135286561280, 134245895424, 133200177792, 132149408384, 131093587200,
  130032714240, 128966789504, 127895812992, 126819784704, 125738704640, 124652572800, 123561389184, 122465153792, 121363866624, 120257527680,
  119146136960, 118029694464, 116908200192, 115781654144, 114650056320, 113513406720, 112371705344, 111224952192, 110073147264, 108916290560,
  107754382080, 106587421824, 105415409792, 104238345984, 103056230400, 101869063040, 100676843904, 99479572992, 98277250304, 97069875840,
  95857449600, 94639971584, 93417441792, 92189860224, 90957226880, 89719541760, 88476804864, 87229016192, 85976175744, 84718283520,
  83455339520, 82187343744, 80914296192, 79636196864, 78353045760, 77064842880, 75771588224, 74473281792, 73169923584, 71861513600,
  70548051840, 69229538304, 67905972992, 66577355904, 65243687040, 63904966400, 62561193984, 61212369792, 59858493824, 58499566080,
  57135586560, 55766555264, 54392472192, 53013337344, 51629150720, 50239912320, 48845622144, 47446280192, 46041886464, 44632440960,
  43217943680, 41798394624, 40373793792, 38944141184, 37509436800, 36069680640, 34624872704, 33175012992, 31720101504, 30260138240,
  28795123200, 27325056384, 25849937792, 24369767424, 22884545280, 21394271360, 19898945664, 18398568192, 16893138944, 15382657920,
  13867125120, 12346540544, 10820904192, 9290216064, 7754476160, 6213684480, 4667841024, 3116945792, 1560998784, 0]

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
[0, 223249654, 445779805, 667590450, 888681586, 1109053210, 1328705318, 1547637907, 1765850974, 1983344516,
  2200118529, 2416173011, 2631507957, 2846123365, 3060019231, 3273195552, 3485652325, 3697389547, 3908407215, 4118705327,
  4328283879, 4537142869, 4745282294, 4952702151, 5159402439, 5365383155, 5570644298, 5775185865, 5979007855, 6182110267,
  6384493099, 6586156350, 6787100020, 6987324108, 7186828613, 7385613536, 7583678876, 7781024635, 7977650812, 8173557409,
  8368744427, 8563211867, 8756959731, 8949988021, 9142296739, 9333885888, 9524755470, 9714905489, 9904335948, 10093046851,
  10281038202, 10468310005, 10654862264, 10840694984, 11025808170, 11210201828, 11393875963, 11576830581, 11759065688, 11940581290,
  12121377394, 12301454006, 12480811133, 12659448783, 12837366963, 13014565680, 13191044941, 13366804755, 13541845129, 13716166071,
  13889767589, 14062649692, 14234812387, 14406255682, 14576979586, 14746984106, 14916269251, 15084835028, 15252681445, 15419808510,
  15586216230, 15751904612, 15916873663, 16081123390, 16244653798, 16407464894, 16569556683, 16730929170, 16891582359, 17051516255,
  17210730860, 17369226177, 17527002207, 17684058951, 17840396409, 17996014580, 18150913462, 18305093052, 18458553345, 18611294336,
  18763316018, 18914618382, 19065201417, 19215065112, 19364209452, 19512634423, 19660340009, 19807326192, 19953592953, 20099140272,
  20243968130, 20388076506, 20531465378, 20674134724, 20816084522, 20957314750, 21097825385, 21237616405, 21376687787, 21515039509,
  21652671550, 21789583888, 21925776501, 22061249369, 22196002472, 22330035791, 22463349307, 22595943002, 22727816860, 22858970864,
  22989405000, 23119119253, 23248113610, 23376388060, 23503942591, 23630777195, 23756891863, 23882286588, 24006961364, 24130916187,
  24254151053, 24376665961, 24498460911, 24619535904, 24739890942, 24859526030, 24978441173, 25096636378, 25214111654, 25330867011,
  25446902461, 25562218017, 25676813693, 25790689506, 25903845473, 26016281614, 26127997949, 26238994499, 26349271288, 26458828341,
  26567665683, 26675783342, 26783181346, 26889859724, 26995818507, 27101057726, 27205577414, 27309377605, 27412458333, 27514819633,
  27616461541, 27717384095, 27817587331, 27917071288, 28015836005, 28113881520, 28211207873, 28307815103, 28403703251, 28498872356,
  28593322458, 28687053597, 28780065813, 28872359145, 28963933631, 29054789311, 29144926222, 29234344401, 29323043884, 29411024707,
  29498286903, 29584830506, 29670655547, 29755762056, 29840150062, 29923819591, 30006770667, 30089003313, 30170517549, 30251313393,
  30331390860, 30410749962, 30489390708, 30567313104, 30644517153, 30721002854, 30796770202, 30871819187, 30946149797, 31019762014,
  31092655815, 31164831172, 31236288053, 31307026418, 31377046223, 31446347416, 31514929940, 31582793730, 31649938714, 31716364812,
  31782071935, 31847059987, 31911328861, 31974878442, 32037708603, 32099819206, 32161210103, 32221881133, 32281832121, 32341062878,
  32399573200, 32457362867, 32514431641, 32570779301, 32626405645, 32681310489, 32735493664, 32788955018, 32841694414, 32893711737,
  32945006881, 32995579755, 33045430283, 33094558402, 33142964065, 33190647236, 33237607892, 33283846024, 33329361634, 33374154736,
  33418225354, 33461573525, 33504199295, 33546102721, 33587283870, 33627742817, 33667479647, 33706494454, 33744787340, 33782358415,
  33819207797, 33855335610, 33890741986, 33925427063, 33959390986, 33992633905, 34025155977, 34056957362, 34088038226, 34118398739,
  34148039075, 34176959412, 34205159932, 34232640825, 34259402292, 34285444537, 34310767764, 34335372180, 34359257989, 34382425399,
  34404874615, 34426605842, 34447619290, 34467915167, 34487493679, 34506355030, 34524499420, 34541927047, 34558638105, 34574632786,
  34589911277, 34604473762, 34618320418, 34631451419, 34643866932, 34655567120, 34666552140, 34676822141, 34686377269, 34695217663,
  34703343454, 34710754765, 34717451709, 34723434391, 34728702905, 34733257337, 34737097761, 34740224240, 34742636825, 34744335556,
  34745320461, 34745591554, 34745148836, 34743992295, 34742121905, 34739537624, 34736239393, 34732227139, 34727500770, 34722060177,
  34715905233, 34709035792, 34701451688, 34693152736, 34684138728, 34674409435, 34663964605, 34652803963, 34640927209, 34628334017,
  34615024035, 34600996884, 34586252155, 34570789411, 34554608183, 34537707972, 34520088243, 34501748427, 34482687918, 34462906071,
  34442402202, 34421175583, 34399225444, 34376550967, 34353151287, 34329025488, 34304172598, 34278591588, 34252281370, 34225240790,
  34197468625, 34168963579, 34139724278, 34109749263, 34079036982, 34047585785, 34015393910, 33982459476, 33948780465, 33914354709,
  33879179863, 33843253372, 33806577359, 33769153993, 33730985321, 33692073229, 33652419650, 33612026480, 33570896298, 33529030323,
  33486430381, 33443098261, 33399035715, 33354244458, 33308726167, 33262482482, 33215515006, 33167825259, 33119414769, 33070285026,
  33020437482, 32969873552, 32918594613, 32866601956, 32813896881, 32760480652, 32706354492, 32651519587, 32595977034, 32539727941,
  32482773377, 32425114372, 32366751916, 32307686960, 32247920415, 32187453150, 32126285943, 32064419583, 32001854818, 31938592357,
  31874632865, 31809976965, 31744625915, 31678581488, 31611844048, 31544414032, 31476291715, 31407477330, 31337971182, 31267773412,
  31196884115, 31125304071, 31053033276, 30980071678, 30906419178, 30832075626, 30757040825, 30681314528, 30604896567, 30527786592,
  30449984200, 30371488934, 30292300422, 30212418099, 30131841342, 30050569616, 29968602184, 29885938692, 29802578428, 29718520469,
  29633763830, 29548307461, 29462150248, 29375291170, 29287728978, 29199462351, 29110489899, 29020810159, 28930421765, 28839323101,
  28747512471, 28654988100, 28561748392, 28467791540, 28373115249, 28277717551, 28181596292, 28084749048, 27987173613, 27888867334,
  27789827852, 27690052254, 27589537812, 27488281597, 27386280543, 27283531486, 27180031098, 27075775882, 26970762222, 26864986348,
  26758444330, 26651132086, 26543045318, 26434179728, 26324530628, 26214093119, 26102862082, 25990832163, 25877997755, 25764352989,
  25649891705, 25534607441, 25418493406, 25301542542, 25183747293, 25065099684, 24945591288, 24825213176, 24703955867, 24581809273,
  24458762626, 24334804428, 24209922261, 24084102718, 23957331250, 23829591959, 23700867359, 23571138009, 23440382065, 23308574616,
  23175685966, 23042321667, 22908489642, 22774176512, 22639363293, 22504057926, 22368257530, 22232052801, 22095269438, 21957987728,
  21820204658, 21681917176, 21543122187, 21403816552, 21263997090, 21123660574, 20982797829, 20841411443, 20699498048, 20557054226,
  20414076510, 20270561381, 20126499076, 19981892168, 19836736976, 19691029774, 19544766754, 19397937593, 19250544852, 19102584566,
  18954052679, 18804945083, 18655257603, 18504985995, 18354125944, 18202666135, 18050609041, 17897950124, 17744684765, 17590808265,
  17436315841, 17281290400, 17125800320, 16969664263, 16812891841, 16655462775, 16497371565, 16338627998, 16179210986, 16019114735,
  15858428362, 15697050675, 15534975493, 15372196540, 15208707379, 15044501453, 14879572086, 14713929575, 14547549757, 14380425511,
  14212549521, 14043932342, 13874548294, 13704389586, 13533466927, 13361753379, 13189298135, 13016054336, 12841993726, 12667107300,
  12491385780, 12314819670, 12137420080, 11959156099, 11780017446, 11599993579, 11419073619, 11237268876, 11054545337, 10870891146,
  10686294114, 10500775982, 10314307601, 10126823588, 9938364492, 9748903839, 9558404515, 9366892379, 9174307271, 8980684615,
  8785950016, 8590124675, 8393179800, 8195094568, 7995853070, 7795431032, 7593802976, 7390950006, 7186848487, 6981473919,
  6774802578, 6566802153, 6357468608, 6146746612, 5934604336, 5721008222, 5505922536, 5289309083, 5071128083, 4851335982,
  4629887353, 4406732859, 4181831052, 3955110070, 3726508113, 3495958153, 3263386669, 3028712971, 2791848633, 2552695094,
  2311146794, 2067072638, 1820331662, 1570761762, 1318173353, 1062343915, 803001786, 539815189, 272363657, 0]

private def eVec130 : List Nat :=
[0, 7020842, 14025521, 21013884, 27985782, 34941064, 41879581, 48801185, 55705726, 62593060,
  69463039, 76315518, 83150354, 89967401, 96766517, 103547561, 110310390, 117054865, 123780845, 130488193,
  137176769, 143846437, 150497061, 157128505, 163740634, 170333314, 176906412, 183459797, 189993337, 196506901,
  203000360, 209473584, 215926447, 222358820, 228770578, 235161595, 241531746, 247880909, 254208959, 260515775,
  266801236, 273065221, 279307611, 285528288, 291727133, 297904030, 304058863, 310191516, 316301876, 322389829,
  328455263, 334498065, 340518125, 346515334, 352489581, 358440760, 364368761, 370273480, 376154810, 382012647,
  387846887, 393657427, 399444165, 405207000, 410945830, 416660558, 422351084, 428017310, 433659140, 439276478,
  444869229, 450437298, 455980591, 461499018, 466992485, 472460903, 477904181, 483322230, 488714962, 494082290,
  499424128, 504740390, 510030992, 515295849, 520534878, 525747999, 530935128, 536096187, 541231096, 546339776,
  551422149, 556478139, 561507669, 566510665, 571487052, 576436756, 581359705, 586255828, 591125054, 595967311,
  600782532, 605570648, 610331592, 615065296, 619771696, 624450726, 629102321, 633726420, 638322959, 642891877,
  647433114, 651946610, 656432306, 660890143, 665320066, 669722017, 674095942, 678441786, 682759496, 687049019,
  691310303, 695543298, 699747953, 703924220, 708072051, 712191398, 716282215, 720344457, 724378080, 728383039,
  732359292, 736306798, 740225515, 744115403, 747976424, 751808539, 755611712, 759385905, 763131084, 766847213,
  770534260, 774192191, 777820975, 781420581, 784990978, 788532138, 792044032, 795526632, 798979913, 802403849,
  805798414, 809163586, 812499341, 815805657, 819082512, 822329887, 825547761, 828736117, 831894936, 835024202,
  838123897, 841194008, 844234520, 847245418, 850226691, 853178327, 856100314, 858992642, 861855302, 864688285,
  867491584, 870265191, 873009101, 875723307, 878407806, 881062594, 883687668, 886283026, 888848665, 891384587,
  893890790, 896367276, 898814047, 901231105, 903618453, 905976096, 908304038, 910602284, 912870841, 915109716,
  917318916, 919498450, 921648328, 923768558, 925859152, 927920121, 929951476, 931953231, 933925400, 935867995,
  937781032, 939664526, 941518494, 943342952, 945137917, 946903409, 948639445, 950346044, 952023228, 953671017,
  955289432, 956878494, 958438228, 959968655, 961469801, 962941688, 964384343, 965797790, 967182057, 968537170,
  969863156, 971160044, 972427862, 973666639, 974876405, 976057190, 977209025, 978331942, 979425973, 980491149,
  981527504, 982535071, 983513885, 984463981, 985385395, 986278165, 987142329, 987977928, 988785001, 989563591,
  990313742, 991035496, 991728899, 992393997, 993030837, 993639466, 994219934, 994772290, 995296585, 995792871,
  996261199, 996701624, 997114199, 997498978, 997856019, 998185377, 998487110, 998761275, 999007932, 999227139,
  999418958, 999583449, 999720673, 999830693, 999913572, 999969373, 999998161, 1000000000, 999974956, 999923094,
  999844482, 999739186, 999607275, 999448815, 999263877, 999052529, 998814841, 998550883, 998260727, 997944442,
  997602102, 997233777, 996839541, 996419466, 995973627, 995502095, 995004947, 994482255, 993934096, 993360544,
  992761675, 992137564, 991488289, 990813926, 990114551, 989390243, 988641077, 987867133, 987068488, 986245220,
  985397409, 984525132, 983628470, 982707501, 981762304, 980792960, 979799548, 978782149, 977740843, 976675711,
  975586832, 974474289, 973338161, 972178531, 970995479, 969789087, 968559437, 967306610, 966030688, 964731753,
  963409887, 962065172, 960697691, 959307526, 957894759, 956459472, 955001749, 953521672, 952019324, 950494787,
  948948144, 947379477, 945788871, 944176407, 942542169, 940886239, 939208700, 937509636, 935789129, 934047262,
  932284118, 930499780, 928694331, 926867854, 925020432, 923152147, 921263082, 919353320, 917422944, 915472036,
  913500680, 911508956, 909496949, 907464740, 905412412, 903340048, 901247728, 899135536, 897003553, 894851862,
  892680544, 890489681, 888279423, 886049920, 883801320, 881533769, 879247414, 876942398, 874618867, 872276961,
  869916822, 867538591, 865142407, 862728407, 860296729, 857847510, 855380882, 852896982, 850395941, 847877892,
  845342965, 842791290, 840222995, 837638210, 835037060, 832419672, 829786170, 827136678, 824471320, 821790217,
  819093491, 816381261, 813653647, 810910767, 808152740, 805379680, 802591704, 799788927, 796971463, 794139423,
  791292922, 788432069, 785556975, 782667750, 779764503, 776847340, 773916371, 770971699, 768013432, 765041673,
  762056527, 759058095, 756046482, 753021787, 749984111, 746933555, 743870218, 740794197, 737705591, 734604496,
  731491007, 728365222, 725227234, 722077136, 718915023, 715740986, 712555118, 709357509, 706148250, 702927429,
  699695137, 696451462, 693196490, 689930309, 686653006, 683364665, 680065371, 676755210, 673434264, 670102616,
  666760349, 663407544, 660044283, 656670645, 653286712, 649892561, 646488271, 643073922, 639649589, 636215349,
  632771280, 629317456, 625853952, 622380844, 618898204, 615406106, 611904624, 608393828, 604873791, 601344585,
  597806278, 594258942, 590702645, 587137458, 583563447, 579980682, 576389229, 572789155, 569180527, 565563410,
  561937869, 558303970, 554661777, 551011353, 547352762, 543686067, 540011330, 536328612, 532637976, 528939482,
  525233190, 521519161, 517797454, 514068128, 510331242, 506586854, 502835022, 499075802, 495309252, 491535429,
  487754388, 483973347, 480192306, 476411265, 472630224, 468849183, 465068142, 461287101, 457506060, 453725019,
  449943978, 446162937, 442381896, 438600855, 434819814, 431038773, 427257732, 423476691, 419695650, 415914609,
  412133568, 408352527, 404571486, 400790445, 397009404, 393228363, 389447322, 385666281, 381885240, 378104199,
  374323158, 370542116, 366761074, 362980032, 359198990, 355417948, 351636906, 347855864, 344074822, 340293780,
  336512738, 332731696, 328950654, 325169612, 321388570, 317607528, 313826486, 310045444, 306264402, 302483360,
  298702318, 294921276, 291140234, 287359192, 283578150, 279797108, 276016066, 272235024, 268453982, 264672940,
  260891898, 257110856, 253329814, 249548772, 245767730, 241986688, 238205646, 234424604, 230643562, 226862520,
  223081478, 219300436, 215519394, 211738352, 207957310, 204176268, 200395226, 196614184, 192833142, 189052100,
  185271058, 181490016, 177708974, 173927932, 170146890, 166365848, 162584806, 158803764, 155022722, 151241680,
  147460638, 143679596, 139898554, 136117512, 132336470, 128555428, 124774386, 120993344, 117212302, 113431260,
  109650218, 105869176, 102088134, 98307092, 94526050, 90745008, 86963966, 83182924, 79401882, 75620840,
  71839798, 68058756, 64277714, 60496672, 56715630, 52934588, 49153546, 45372504, 41591462, 37810420,
  34029378, 30248336, 26467294, 22686252, 18905210, 15124168, 11343126, 7562084, 3781042, 0]

private def u130 : List Nat :=
[0, 223249655, 445779806, 667590451, 888681587, 1109053211, 1328705319, 1547637908, 1765850975, 1983344517,
  2200118530, 2416173012, 2631507958, 2846123366, 3060019232, 3273195553, 3485652326, 3697389548, 3908407216, 4118705328,
  4328283880, 4537142870, 4745282295, 4952702152, 5159402440, 5365383156, 5570644299, 5775185866, 5979007856, 6182110268,
  6384493100, 6586156351, 6787100021, 6987324109, 7186828614, 7385613537, 7583678877, 7781024636, 7977650813, 8173557410,
  8368744428, 8563211868, 8756959732, 8949988022, 9142296740, 9333885889, 9524755471, 9714905490, 9904335949, 10093046852,
  10281038203, 10468310006, 10654862265, 10840694985, 11025808171, 11210201829, 11393875964, 11576830582, 11759065689, 11940581291,
  12121377395, 12301454007, 12480811134, 12659448784, 12837366964, 13014565681, 13191044942, 13366804756, 13541845130, 13716166072,
  13889767590, 14062649693, 14234812388, 14406255683, 14576979587, 14746984107, 14916269252, 15084835029, 15252681446, 15419808511,
  15586216231, 15751904614, 15916873665, 16081123392, 16244653800, 16407464896, 16569556685, 16730929172, 16891582361, 17051516257,
  17210730862, 17369226179, 17527002209, 17684058953, 17840396411, 17996014582, 18150913464, 18305093054, 18458553347, 18611294338,
  18763316020, 18914618384, 19065201419, 19215065114, 19364209454, 19512634425, 19660340011, 19807326194, 19953592955, 20099140274,
  20243968132, 20388076508, 20531465380, 20674134726, 20816084524, 20957314752, 21097825387, 21237616407, 21376687789, 21515039511,
  21652671552, 21789583890, 21925776503, 22061249371, 22196002474, 22330035793, 22463349309, 22595943004, 22727816862, 22858970866,
  22989405002, 23119119255, 23248113612, 23376388062, 23503942593, 23630777197, 23756891865, 23882286590, 24006961366, 24130916189,
  24254151055, 24376665963, 24498460913, 24619535906, 24739890944, 24859526032, 24978441175, 25096636380, 25214111656, 25330867013,
  25446902463, 25562218019, 25676813695, 25790689508, 25903845475, 26016281616, 26127997951, 26238994501, 26349271290, 26458828343,
  26567665685, 26675783344, 26783181348, 26889859726, 26995818509, 27101057728, 27205577416, 27309377607, 27412458335, 27514819635,
  27616461543, 27717384097, 27817587333, 27917071290, 28015836007, 28113881522, 28211207875, 28307815105, 28403703253, 28498872358,
  28593322460, 28687053599, 28780065815, 28872359147, 28963933633, 29054789313, 29144926224, 29234344403, 29323043886, 29411024709,
  29498286905, 29584830508, 29670655549, 29755762058, 29840150064, 29923819593, 30006770669, 30089003315, 30170517551, 30251313395,
  30331390862, 30410749964, 30489390710, 30567313106, 30644517155, 30721002856, 30796770204, 30871819189, 30946149799, 31019762016,
  31092655817, 31164831174, 31236288055, 31307026420, 31377046225, 31446347418, 31514929942, 31582793732, 31649938716, 31716364814,
  31782071937, 31847059989, 31911328863, 31974878444, 32037708605, 32099819208, 32161210105, 32221881135, 32281832123, 32341062880,
  32399573202, 32457362869, 32514431643, 32570779303, 32626405647, 32681310491, 32735493666, 32788955020, 32841694416, 32893711739,
  32945006883, 32995579757, 33045430285, 33094558404, 33142964067, 33190647238, 33237607894, 33283846026, 33329361636, 33374154738,
  33418225356, 33461573527, 33504199297, 33546102723, 33587283872, 33627742819, 33667479649, 33706494456, 33744787342, 33782358417,
  33819207799, 33855335612, 33890741988, 33925427065, 33959390988, 33992633907, 34025155979, 34056957364, 34088038228, 34118398741,
  34148039077, 34176959414, 34205159934, 34232640827, 34259402294, 34285444539, 34310767766, 34335372182, 34359257991, 34382425401,
  34404874617, 34426605844, 34447619292, 34467915169, 34487493681, 34506355032, 34524499422, 34541927049, 34558638107, 34574632788,
  34589911279, 34604473764, 34618320420, 34631451421, 34643866934, 34655567122, 34666552142, 34676822143, 34686377271, 34695217665,
  34703343456, 34710754767, 34717451711, 34723434393, 34728702907, 34733257339, 34737097763, 34740224242, 34742636827, 34744335558,
  34745320463, 34745591556, 34745148838, 34743992297, 34742121907, 34739537626, 34736239395, 34732227141, 34727500772, 34722060179,
  34715905235, 34709035794, 34701451690, 34693152738, 34684138730, 34674409437, 34663964607, 34652803965, 34640927211, 34628334019,
  34615024037, 34600996886, 34586252157, 34570789413, 34554608185, 34537707974, 34520088245, 34501748429, 34482687920, 34462906073,
  34442402204, 34421175585, 34399225446, 34376550969, 34353151289, 34329025490, 34304172600, 34278591590, 34252281372, 34225240792,
  34197468627, 34168963581, 34139724280, 34109749265, 34079036984, 34047585787, 34015393912, 33982459478, 33948780467, 33914354711,
  33879179865, 33843253374, 33806577361, 33769153995, 33730985323, 33692073231, 33652419652, 33612026482, 33570896300, 33529030325,
  33486430383, 33443098263, 33399035717, 33354244460, 33308726169, 33262482484, 33215515008, 33167825261, 33119414771, 33070285028,
  33020437484, 32969873554, 32918594615, 32866601958, 32813896883, 32760480654, 32706354494, 32651519589, 32595977036, 32539727943,
  32482773379, 32425114374, 32366751918, 32307686962, 32247920417, 32187453152, 32126285945, 32064419585, 32001854820, 31938592359,
  31874632867, 31809976967, 31744625917, 31678581490, 31611844050, 31544414034, 31476291717, 31407477332, 31337971184, 31267773414,
  31196884117, 31125304073, 31053033278, 30980071680, 30906419180, 30832075628, 30757040827, 30681314530, 30604896569, 30527786594,
  30449984202, 30371488936, 30292300424, 30212418101, 30131841344, 30050569618, 29968602186, 29885938694, 29802578430, 29718520471,
  29633763832, 29548307463, 29462150250, 29375291172, 29287728980, 29199462353, 29110489901, 29020810161, 28930421767, 28839323103,
  28747512473, 28654988102, 28561748394, 28467791542, 28373115251, 28277717553, 28181596294, 28084749050, 27987173615, 27888867336,
  27789827854, 27690052256, 27589537814, 27488281599, 27386280545, 27283531488, 27180031100, 27075775884, 26970762224, 26864986350,
  26758444332, 26651132088, 26543045320, 26434179730, 26324530630, 26214093121, 26102862084, 25990832165, 25877997757, 25764352991,
  25649891707, 25534607443, 25418493408, 25301542544, 25183747295, 25065099686, 24945591290, 24825213178, 24703955869, 24581809275,
  24458762628, 24334804430, 24209922263, 24084102720, 23957331252, 23829591961, 23700867361, 23571138010, 23440382066, 23308574617,
  23175685967, 23042321668, 22908489643, 22774176513, 22639363294, 22504057927, 22368257531, 22232052802, 22095269439, 21957987729,
  21820204659, 21681917177, 21543122188, 21403816553, 21263997091, 21123660575, 20982797830, 20841411444, 20699498049, 20557054227,
  20414076511, 20270561382, 20126499077, 19981892169, 19836736977, 19691029775, 19544766755, 19397937594, 19250544853, 19102584567,
  18954052680, 18804945084, 18655257604, 18504985996, 18354125945, 18202666136, 18050609042, 17897950125, 17744684766, 17590808266,
  17436315842, 17281290401, 17125800321, 16969664264, 16812891842, 16655462776, 16497371566, 16338627999, 16179210987, 16019114736,
  15858428363, 15697050676, 15534975494, 15372196541, 15208707380, 15044501454, 14879572087, 14713929576, 14547549758, 14380425512,
  14212549522, 14043932343, 13874548295, 13704389587, 13533466928, 13361753380, 13189298136, 13016054337, 12841993727, 12667107301,
  12491385781, 12314819671, 12137420081, 11959156100, 11780017447, 11599993580, 11419073620, 11237268877, 11054545338, 10870891147,
  10686294115, 10500775983, 10314307602, 10126823589, 9938364493, 9748903840, 9558404516, 9366892380, 9174307272, 8980684616,
  8785950017, 8590124676, 8393179801, 8195094569, 7995853071, 7795431033, 7593802977, 7390950007, 7186848488, 6981473920,
  6774802579, 6566802154, 6357468609, 6146746613, 5934604337, 5721008223, 5505922537, 5289309084, 5071128084, 4851335983,
  4629887354, 4406732860, 4181831053, 3955110071, 3726508114, 3495958154, 3263386670, 3028712972, 2791848634, 2552695095,
  2311146795, 2067072639, 1820331663, 1570761763, 1318173354, 1062343916, 803001787, 539815190, 272363658, 0]

private def c170_out : List Nat :=
[0, 187393219, 374184364, 560373410, 745960335, 930945116, 1115327731, 1299108160, 1482286383, 1664862382,
  1846836139, 2028207637, 2208976860, 2389143793, 2568708422, 2747670734, 2926030717, 3103788359, 3280943650, 3457496580,
  3633447140, 3808795321, 3983541117, 4157684520, 4331225525, 4504164127, 4676500322, 4848234106, 5019365477, 5189894432,
  5359820970, 5529145091, 5697866794, 5865986080, 6033502949, 6200417404, 6366729447, 6532439080, 6697546307, 6862051131,
  7025953556, 7189253587, 7351951228, 7514046484, 7675539360, 7836429862, 7996717995, 8156403766, 8315487180, 8473968243,
  8631846961, 8789123340, 8945797386, 9101869104, 9257338501, 9412205582, 9566470352, 9720132815, 9873192977, 10025650841,
  10177506411, 10328759691, 10479410683, 10629459388, 10778905808, 10927749944, 11075991795, 11223631360, 11370668637, 11517103623,
  11662936313, 11808166702, 11952794783, 12096820549, 12240243990, 12383065095, 12525283852, 12666900247, 12807914264, 12948325885,
  13088135091, 13227341861, 13365946171, 13503947996, 13641347307, 13778144074, 13914338263, 14049929840, 14184918765, 14319304998,
  14453088494, 14586269205, 14718847080, 14850822066, 14982194104, 15112963132, 15243129085, 15372691893, 15501651481, 15630007771,
  15757760679, 15884910117, 16011455990, 16137398200, 16262736641, 16387471202, 16511601766, 16635128208, 16758050396, 16880368191,
  17002081445, 17123190002, 17243693696, 17363592371, 17482885880, 17601574086, 17719656867, 17837134107, 17954005699, 18070271545,
  18185931555, 18300985647, 18415433746, 18529275786, 18642511708, 18755141460, 18867164998, 18978582284, 19089393288, 19199597986,
  19309196361, 19418188402, 19526574105, 19634353472, 19741526509, 19848093230, 19954053655, 20059407808, 20164155721, 20268297431,
  20371832978, 20474762410, 20577085778, 20678803138, 20779914550, 20880420079, 20980319795, 21079613770, 21178302082, 21276384812,
  21373862044, 21470733867, 21567000373, 21662661656, 21757717816, 21852168955, 21946015176, 22039256587, 22131893298, 22223925423,
  22315353078, 22406176379, 22496395446, 22586010399, 22675021363, 22763428461, 22851231821, 22938431571, 23025027840, 23111020758,
  23196410457, 23281197069, 23365380728, 23448961568, 23531939723, 23614315328, 23696088518, 23777259429, 23857828195, 23937794952,
  24017159834, 24095922975, 24174084509, 24251644569, 24328603287, 24404960795, 24480717222, 24555872697, 24630427347, 24704381298,
  24777734674, 24850487596, 24922640185, 24994192562, 25065144852, 25135497175, 25205249650, 25274402392, 25342955513, 25410909122,
  25478263322, 25545018215, 25611173900, 25676730473, 25741688024, 25806046640, 25869806402, 25932967385, 25995529661, 26057493296,
  26118858351, 26179624880, 26239792932, 26299362551, 26358333773, 26416706629, 26474481142, 26531657331, 26588235207, 26644214775,
  26699596034, 26754378973, 26808563574, 26862149810, 26915137647, 26967527041, 27019317940, 27070510283, 27121103998, 27171099005,
  27220495213, 27269292521, 27317490817, 27365089980, 27412089878, 27458490365, 27504291285, 27549492469, 27594093735, 27638094889,
  27681495722, 27724296014, 27766495529, 27808094016, 27849091210, 27889486830, 27929280580, 27968472145, 28007061195, 28045047382,
  28082430339, 28119209680, 28155385000, 28190955873, 28225921854, 28260282475, 28294037245, 28327185650, 28359727152, 28391661186,
  28422987161, 28453704458, 28483812429, 28513310396, 28542197648, 28570473443, 28598137002, 28625187508, 28651624107, 28677445902,
  28702651952, 28727241268, 28751212813, 28774565495, 28797298164, 28819409606, 28840898539, 28861763605, 28882003361, 28901616270,
  28920600685, 28938954828, 28956680126, 28973777986, 28990250160, 29006098549, 29021324487, 29035929291, 29049914234, 29063280595,
  29076029636, 29088162598, 29099680706, 29110585140, 29120877087, 29130557716, 29139628177, 29148089602, 29155943077, 29163189643,
  29169830377, 29175866390, 29181298667, 29186128146, 29190355857, 29193982783, 29197009917, 29199438373, 29201269048, 29202502792,
  29203140465, 29203182965, 29202631113, 29201485711, 29199747542, 29197417369, 29194495937, 29190984000, 29186882294, 29182191505,
  29176912298, 29171045351, 29164591321, 29157550908, 29149924730, 29141713288, 29132917128, 29123536776, 29113573288, 29103026688,
  29091897473, 29080186118, 29067893079, 29055018789, 29041563662, 29027528090, 29012912444, 28997717038, 28981942200, 28965588236,
  28948655431, 28931144046, 28913054321, 28894386437, 28875140590, 28855316951, 28834915670, 28813936873, 28792380624, 28770247002,
  28747536062, 28724247836, 28700382330, 28675939527, 28650919384, 28625321832, 28599146738, 28572393983, 28545063422, 28517154883,
  28488668169, 28459603055, 28429959805, 28399739084, 28368940486, 28337563664, 28305608154, 28273073462, 28239959154, 28206264676,
  28171989441, 28137133391, 28101695873, 28065676202, 28029073658, 27991887489, 27954116909, 27915761096, 27876819295, 27837290612,
  27797174117, 27756468841, 27715173885, 27673288202, 27630810707, 27587740384, 27544076063, 27499816872, 27454961667, 27409509145,
  27363457959, 27316806713, 27269553964, 27221698344, 27173238310, 27124172267, 27074498569, 27024215514, 26973321477, 26921814643,
  26869693137, 26816955023, 26763598506, 26709621628, 26655022058, 26599797718, 26543946386, 26487465635, 26430353204, 26372606490,
  26314223116, 26255200279, 26195535318, 26135225418, 26074267659, 26012659042, 25950396445, 25887476613, 25823896199, 25759651736,
  25694739634, 25629156184, 25562897507, 25495959725, 25428338656, 25360029955, 25291029105, 25221331404, 25150931954, 25079825651,
  25008007163, 24935470922, 24862211103, 24788221670, 24713496199, 24638027939, 24561809784, 24484834235, 24407093363, 24328578762,
  24249281494, 24169192052, 24088300209, 24006594966, 23924064431, 23840695661, 23756474471, 23671385150, 23585410105, 23498529332,
  23410718758, 23322520383, 23233932467, 23145014849, 23055794775, 22966177824, 22876162193, 22785741793, 22694919049, 22603692102,
  22512059072, 22420018058, 22327562753, 22234695608, 22141414662, 22047717934, 21953603422, 21859064580, 21764094779, 21668701061,
  21572890553, 21476642644, 21379950475, 21282830594, 21185276108, 21087289557, 20988892631, 20890049554, 20790753181, 20691006005,
  20590815453, 20490169321, 20389065178, 20287500555, 20185472975, 20082979918, 19980023939, 19876602489, 19772707814, 19668337258,
  19563493409, 19458173578, 19352385685, 19246116349, 19139346582, 19032084324, 18924326690, 18816164374, 18707423072, 18598183067,
  18488441345, 18378194849, 18267440482, 18156175102, 18044395524, 17932098518, 17819274907, 17705927274, 17592052248, 17477646408,
  17362706284, 17247228352, 17131202847, 17014632337, 16897513137, 16779841518, 16661613668, 16542819260, 16423460850, 16303534469,
  16183036058, 16061961504, 15940306627, 15818067179, 15695238840, 15571810291, 15447784000, 15323155424, 15197919939, 15072072840,
  14945609340, 14818612341, 14691150214, 14563041616, 14434296153, 14304893541, 14174828273, 14044110130, 13912718018, 13780646137,
  13647983597, 13514629198, 13380576754, 13245819980, 13110352432, 12974167547, 12837258640, 12699636000, 12561275457, 12422169881,
  12282311947, 12141712201, 12000344953, 11858202404, 11715295253, 11571596552, 11427155483, 11281925177, 11135877367, 10989003037,
  10841292897, 10692737438, 10543347758, 10393092933, 10241962668, 10089946408, 9937033259, 9783234517, 9628516152, 9472866292,
  9316272732, 9158757196, 9000290515, 8840807288, 8680348043, 8518886286, 8356384882, 8192869666, 8028280455, 7862652648,
  7695911823, 7528079154, 7359125820, 7189030968, 7017778656, 6845344576, 6671703214, 6496835636, 6320718166, 6143326261,
  5964636150, 5784615474, 5603260143, 5420514769, 5236347462, 5050724598, 4863610371, 4674966509, 4484753147, 4292926637,
  4099441451, 3904248137, 3707305123, 3508540406, 3307892028, 3105292782, 2900668942, 2693939582, 2485016001, 2273799313,
  2060183566, 1844037188, 1625218618, 1403564985, 1178885681, 950956752, 719504389, 484193233, 244595655, 0]

private def c171_out : List Nat :=
[0, 186157349, 371716906, 556678659, 741042594, 924808701, 1107976969, 1290547388, 1472519950, 1653894646,
  1834671469, 2014850413, 2194431472, 2373414641, 2551799915, 2729587291, 2906776767, 3083368340, 3259362010, 3434757775,
  3609555636, 3783755594, 3957357650, 4130361806, 4302768064, 4474576429, 4645786904, 4816399494, 4986414204, 5155831040,
  5324650008, 5492871115, 5660494368, 5827519775, 5993947344, 6159777083, 6325009001, 6489643108, 6653679413, 6817117926,
  6979958657, 7142201616, 7303846813, 7464894259, 7625343964, 7785195939, 7944450194, 8103106740, 8261165588, 8418626748,
  8575490230, 8731756044, 8887424200, 9042494708, 9196967577, 9350842815, 9504120431, 9656800432, 9808882826, 9960367619,
  10111254818, 10261544428, 10411236453, 10560330897, 10708827763, 10856727052, 11004028765, 11150732902, 11296839462, 11442348442,
  11587259837, 11731573643, 11875289852, 12018408456, 12160929446, 12302852809, 12444178532, 12584906599, 12725036993, 12864569695,
  13003504683, 13141841933, 13279581419, 13416723112, 13553266981, 13689212992, 13824561108, 13959311289, 14093463493, 14227017673,
  14359973780, 14492331761, 14624091559, 14755253113, 14885816359, 15015781229, 15145147649, 15273915542, 15402084825, 15529655411,
  15656627207, 15783000115, 15908774031, 16033948844, 16158524438, 16282500689, 16405877467, 16528654633, 16650832041, 16772409535,
  16893386951, 17013764133, 17133540935, 17252717221, 17371292867, 17489267758, 17606641787, 17723414854, 17839586868, 17955157746,
  18070127412, 18184495798, 18298262842, 18411428491, 18523992698, 18635955422, 18747316631, 18858076298, 18968234402, 19077790929,
  19186745870, 19295099224, 19402850994, 19510001190, 19616549826, 19722496922, 19827842505, 19932586607, 20036729264, 20140270518,
  20243210414, 20345549003, 20447286340, 20548422484, 20648957498, 20748891449, 20848224407, 20946956448, 21045087649, 21142618092,
  21239547862, 21335877047, 21431605739, 21526734033, 21621262026, 21715189817, 21808517509, 21901245209, 21993373023, 22084901061,
  22175829435, 22266158257, 22355887643, 22445017709, 22533548574, 22621480357, 22708813179, 22795547162, 22881682429, 22967219104,
  23052157312, 23136497177, 23220238825, 23303382382, 23385927974, 23467875727, 23549225768, 23629978221, 23710133213, 23789690868,
  23868651311, 23947014665, 24024781053, 24101950596, 24178523416, 24254499631, 24329879359, 24404662716, 24478849816, 24552440772,
  24625435695, 24697834695, 24769637887, 24840845383, 24911457291, 24981473717, 25050894763, 25119720527, 25187951104, 25255586585,
  25322627060, 25389072614, 25454923329, 25520179281, 25584840541, 25648907176, 25712379247, 25775256810, 25837539917, 25899228612,
  25960322935, 26020822920, 26080728594, 26140039978, 26198757087, 26256879929, 26314408506, 26371342815, 26427682844, 26483428574,
  26538579977, 26593137018, 26647099654, 26700467832, 26753241491, 26805420561, 26857004962, 26907994604, 26958389389, 27008189208,
  27057393940, 27106003456, 27154017615, 27201436264, 27248259238, 27294486361, 27340117443, 27385152283, 27429590665, 27473432361,
  27516677128, 27559324708, 27601374829, 27642827204, 27683681529, 27723937484, 27763594732, 27802652918, 27841111670, 27878970597,
  27916229288, 27952887312, 27988944218, 28024399534, 28059252764, 28093503390, 28127150869, 28160194632, 28192634085, 28224468605,
  28255697542, 28286320214, 28316335909, 28345743881, 28374543350, 28402733498, 28430313469, 28457282366, 28483639248, 28509383128,
  28534512968, 28559027678, 28582926109, 28606207051, 28628869225, 28650911277, 28672331770, 28693129172, 28713301844, 28732848017,
  28751769097, 28770066472, 28787741511, 28804795926, 28821231577, 28837049761, 28852251758, 28866838805, 28880812145, 28894173003,
  28906922586, 28919062082, 28930592637, 28941515404, 28951831516, 28961542091, 28970648226, 28979150974, 28987051344, 28994350379,
  29001049158, 29007148634, 29012649714, 29017553396, 29021860631, 29025572381, 29028689729, 29031213541, 29033144638, 29034483850,
  29035232045, 29035390015, 29034958533, 29033938353, 29032330211, 29030134823, 29027352916, 29023985198, 29020032327, 29015494943,
  29010373696, 29004669216, 28998382177, 28991513171, 28984062674, 28976031207, 28967419270, 28958227892, 28948457075, 28938107291,
  28927178992, 28915672609, 28903588553, 28890927213, 28877688959, 28863874138, 28849483043, 28834515979, 28818973230, 28802855058,
  28786161705, 28768893388, 28751050268, 28732632519, 28713640293, 28694073719, 28673932903, 28653217889, 28631928738, 28610065485,
  28587628143, 28564616699, 28541031117, 28516871336, 28492137271, 28466828769, 28440945695, 28414487886, 28387455154, 28359847284,
  28331664036, 28302905654, 28273572781, 28243664997, 28213181939, 28182123128, 28150488056, 28118276275, 28085487217, 28052120282,
  28018175395, 27983651890, 27948549069, 27912866201, 27876602521, 27839757230, 27802329496, 27764318552, 27725723492, 27686543376,
  27646777225, 27606424128, 27565483029, 27523952833, 27481832514, 27439120893, 27395817088, 27351919946, 27307428156, 27262340362,
  27216655161, 27170371104, 27123486815, 27076000744, 27027911291, 26979216803, 26929915573, 26880005971, 26829486177, 26778354311,
  26726608434, 26674246746, 26621267285, 26567667719, 26513445967, 26458599805, 26403126804, 26347024702, 26290290897, 26232923009,
  26174918237, 26116273921, 26056987248, 25997055298, 25936475076, 25875243462, 25813357206, 25750812964, 25687607276, 25623736556,
  25559197102, 25493985044, 25428096510, 25361527327, 25294273160, 25226329502, 25157691665, 25088354762, 25018313704, 24947563174,
  24876097622, 24803911240, 24730998012, 24657351534, 24582965080, 24507831567, 24431943525, 24355293054, 24277871780, 24199670801,
  24120680647, 24040891134, 23960291310, 23878869334, 23796612321, 23713506149, 23629535180, 23544681905, 23458926417, 23372244763,
  23285177040, 23197721516, 23109876451, 23021701684, 22933224461, 22844350360, 22755077579, 22665400030, 22575320137, 22484836041,
  22393945861, 22302647698, 22210935243, 22118810948, 22026272853, 21933318975, 21839947313, 21746151322, 21651924371, 21557273504,
  21462205847, 21366700789, 21270751471, 21174374440, 21077562805, 20980319104, 20882665028, 20784564801, 20686011279, 20587006954,
  20487559253, 20387655971, 20287294678, 20186472906, 20085188177, 19983437971, 19881224842, 19778546242, 19675394417, 19571766711,
  19467665712, 19363088731, 19258043689, 19152517203, 19046490287, 18939970879, 18832956096, 18725536630, 18617538178, 18509041024,
  18400042152, 18290538507, 18180526990, 18070004460, 17958967732, 17847413577, 17735332816, 17622728034, 17509595858, 17395932869,
  17281735595, 17167000514, 17051717859, 16935890199, 16819513849, 16702585080, 16585100080, 16467048522, 16348432962, 16229249432,
  16109493871, 15989162167, 15868250141, 15746753544, 15624668056, 15501982357, 15378698917, 15254813192, 15130320558, 15005216310,
  14879495661, 14753241512, 14626522236, 14499156488, 14371153876, 14242494114, 14113171696, 13983196403, 13852547141, 13721218110,
  13589298420, 13456686872, 13323377278, 13189363355, 13054638658, 12919196624, 12783030567, 12646150778, 12508533085, 12370170359,
  12231055275, 12091198379, 11950573982, 11809174284, 11667009983, 11524054132, 11380355914, 11235868458, 11090563499, 10944432019,
  10797464729, 10649652121, 10501005292, 10351493317, 10201105903, 10049832494, 9897662195, 9744606303, 9590630788, 9435723778,
  9279873068, 9123100382, 8965376551, 8806636174, 8646919779, 8486200873, 8324442319, 8161669954, 7997823593, 7832938636,
  7666940662, 7499850843, 7331640360, 7162288358, 6991778896, 6820087666, 6647189155, 6473064427, 6297689807, 6121040752,
  5943093492, 5763815666, 5583203185, 5401200661, 5217776205, 5032896191, 4846524815, 4658623803, 4469153291, 4278069631,
  4085327295, 3890876831, 3694676668, 3496654801, 3296749273, 3094892878, 2891011888, 2685025379, 2476844649, 2266370811,
  2053497914, 1838094387, 1620018667, 1399107884, 1175171430, 947985351, 717275839, 482707533, 243852805, 0]

private def c172_m0 : List Nat :=
[0, 184244041, 367896020, 550955948, 733423837, 915299699, 1096583547, 1277275394, 1457375254, 1636883142,
  1815799073, 1994123063, 2171855128, 2348995285, 2525543552, 2701499947, 2876864488, 3051637195, 3225818087, 3399407184,
  3572404507, 3744810077, 3916623916, 4087846045, 4258476487, 4428515265, 4597962402, 4766817922, 4935081848, 5102754205,
  5269835016, 5436324307, 5602222102, 5767528427, 5932243306, 6096366765, 6259898830, 6422839525, 6585188876, 6746946908,
  6908113647, 7068689118, 7228673345, 7388066354, 7546868169, 7705078815, 7862698315, 8019726694, 8176163975, 8332010180,
  8487265332, 8641929453, 8796002564, 8949484686, 9102375839, 9254676042, 9406385314, 9557503672, 9708031133, 9857967712,
  10007313424, 10156068283, 10304232301, 10451805489, 10598787858, 10745179415, 10890980168, 11036190123, 11180809283, 11324837651,
  11468275228, 11611122013, 11753378002, 11895043190, 12036117571, 12176601135, 12316493870, 12455795762, 12594506795, 12732626951,
  12870156207, 13007094539, 13143441920, 13279198319, 13414363702, 13548938033, 13682921272, 13816313374, 13949114292, 14081323975,
  14212942367, 14343969408, 14474405033, 14604249174, 14733501757, 14862162704, 14990231930, 15117709346, 15244594856, 15370888358,
  15496589744, 15621698900, 15746215703, 15870140024, 15993471724, 16116210657, 16238356668, 16359909609, 16480869341, 16601235735,
  16721008669, 16840188032, 16958773724, 17076765653, 17194163734, 17310967890, 17427178051, 17542794154, 17657816145, 17772243974,
  17886077600, 17999316987, 18111962106, 18224012935, 18335469458, 18446331665, 18556599551, 18666273117, 18775352370, 18883837323,
  18991727993, 19099024403, 19205726581, 19311834560, 19417348378, 19522268080, 19626593713, 19730325328, 19833462983, 19936006738,
  20037956657, 20139312808, 20240075263, 20340244098, 20439819391, 20538801224, 20637189683, 20734984857, 20832186836, 20928795715,
  21024811591, 21120234564, 21215064737, 21309302213, 21402947099, 21495999506, 21588459545, 21680327328, 21771602970, 21862286586,
  21952378294, 22041878212, 22130786461, 22219103161, 22306828435, 22393962405, 22480505195, 22566456928, 22651817730, 22736587725,
  22820767038, 22904355794, 22987354119, 23069762137, 23151579972, 23232807749, 23313445591, 23393493620, 23472951958, 23551820727,
  23630100046, 23707790033, 23784890806, 23861402480, 23937325169, 24012658985, 24087404039, 24161560438, 24235128288, 24308107696,
  24380498772, 24452301621, 24523516347, 24594143050, 24664181826, 24733632768, 24802495965, 24870771501, 24938459461, 25005559923,
  25072072962, 25137998647, 25203337043, 25268088210, 25332252202, 25395829068, 25458818852, 25521221592, 25583037319, 25644266060,
  25704907835, 25764962656, 25824430531, 25883311460, 25941605438, 25999312452, 26056432483, 26112965503, 26168911477, 26224270361,
  26279042103, 26333226643, 26386823911, 26439833828, 26492256305, 26544091245, 26595338541, 26645998074, 26696069716, 26745553328,
  26794448762, 26842755855, 26890474435, 26937604316, 26984145300, 27030097177, 27075459723, 27120232701, 27164415859, 27208008931,
  27251011637, 27293423681, 27335244751, 27376474519, 27417112640, 27457158751, 27496612472, 27535473404, 27573741128, 27611415205,
  27648495177, 27684980564, 27720870864, 27756165551, 27790864075, 27824965861, 27858470307, 27891376785, 27923684638, 27955393178,
  27986501688, 28017009416, 28046915577, 28076219349, 28104919871, 28133016241, 28160507515, 28187392701, 28213670760, 28239340599,
  28264401068, 28288850954, 28312688978, 28335913787, 28358523943, 28380517917, 28401894074, 28422650648, 28442789007, 28462310500,
  28481216460, 28499508200, 28517187374, 28534255785, 28550714677, 28566565276, 28581808765, 28596446334, 28610479156, 28623908387,
  28636735163, 28648960578, 28660585735, 28671611717, 28682039591, 28691870405, 28701105163, 28709744825, 28717790386, 28725242878,
  28732103205, 28738372227, 28744050895, 28749140115, 28753640802, 28757553992, 28760880506, 28763621120, 28765776619, 28767347828,
  28768335494, 28768740348, 28768563101, 28767804445, 28766465054, 28764545614, 28762046791, 28758969201, 28755313443, 28751080127,
  28746269843, 28740883225, 28734920824, 28728383078, 28721270469, 28713583459, 28705323035, 28696489164, 28687082281, 28677102801,
  28666551117, 28655427604, 28643732616, 28631466485, 28618629524, 28605221990, 28591244153, 28576696263, 28561578548, 28545891215,
  28529634449, 28512808376, 28495413138, 28477448854, 28458915621, 28439813513, 28420142543, 28399902739, 28379094107, 28357716628,
  28335770259, 28313254934, 28290170562, 28266517028, 28242294151, 28217501766, 28192139683, 28166207685, 28139705530, 28112632949,
  28084990157, 28056777764, 28027995324, 27998642448, 27968718632, 27938223343, 27907156108, 27875516333, 27843303395, 27810517192,
  27777157035, 27743222202, 27708711940, 27673625461, 27637961945, 27601720538, 27564900450, 27527500755, 27489520491, 27450958660,
  27411814329, 27372086424, 27331773829, 27290875499, 27249390237, 27207317139, 27164655035, 27121402595, 27077558447, 27033121172,
  26988089303, 26942461447, 26896236039, 26849411464, 26801986054, 26753958088, 26705325920, 26656087716, 26606241584, 26555785572,
  26504717866, 26453036492, 26400739107, 26347823619, 26294287792, 26240129189, 26185345536, 26129934224, 26073892863, 26017218645,
  25959908901, 25901960811, 25843371450, 25784137816, 25724256784, 25663725100, 25602539417, 25540696270, 25478192073, 25415023121,
  25351185543, 25286675467, 25221488721, 25155620972, 25089067717, 25021824270, 24953885752, 24885247078, 24815902940, 24745847796,
  24675075849, 24603581094, 24531357142, 24458397281, 24384694447, 24310241189, 24235029629, 24159051418, 24082297681, 24004758979,
  23926425163, 23847285320, 23767327653, 23686539326, 23604906275, 23522412926, 23439041846, 23354773217, 23269583198, 23184008815,
  23098048362, 23011700108, 22924962313, 22837894816, 22750524863, 22662758033, 22574592523, 22486022244, 22397049621, 22307672795,
  22217889886, 22127698993, 22037093809, 21946076785, 21854645960, 21762799353, 21670534962, 21577846241, 21484726561, 21391182964,
  21297222577, 21202824789, 21107982741, 21012712980, 20917008615, 20820872185, 20724325379, 20627332422, 20529886170, 20431989115,
  20333648684, 20234852672, 20135598649, 20035884147, 19935706688, 19835063752, 19733957894, 19632386564, 19530342009, 19427821573,
  19324827844, 19221358133, 19117420361, 19013001146, 18908081500, 18802669362, 18696761849, 18590449654, 18483558473, 18376168589,
  18268276987, 18159880612, 18050976365, 17941561105, 17831631647, 17721184762, 17610211271, 17498713759, 17386688854, 17274133135,
  17161043132, 17047415321, 16933239936, 16818519547, 16703250468, 16587428970, 16471051240, 16354106953, 16236598664, 16118522404,
  15999874113, 15880649679, 15760844923, 15640455596, 15519477378, 15397898950, 15275722780, 15152944325, 15029558961, 14905561983,
  14780948604, 14655801725, 14530189719, 14403931242, 14277035900, 14149483408, 14021268260, 13892400238, 13762858246, 13632636485,
  13501824065, 13370319787, 13238117463, 13105210810, 12971593383, 12837258619, 12702199833, 12566427314, 12429916892, 12292661436,
  12154653622, 12015903996, 11876386869, 11736094441, 11595037411, 11453188831, 11310597883, 11167217698, 11023020009, 10877995799,
  10732135780, 10585430442, 10437890883, 10289486179, 10140206035, 9990039896, 9838976868, 9687028247, 9534160003, 9380360264,
  9225616824, 9069951408, 8913334847, 8755701740, 8597092615, 8437480979, 8276829695, 8115164600, 7952425510, 7788647824,
  7623757120, 7457774572, 7290671359, 7122426628, 6953024436, 6782440476, 6610649235, 6437631777, 6263364427, 6087822643,
  5910982653, 5732812097, 5553306886, 5372411633, 5190094447, 5006321704, 4821057598, 4634263857, 4445900615, 4255924225,
  4064289159, 3870945966, 3675853073, 3478938476, 3280140219, 3079391094, 2876617375, 2671738136, 2464664676, 2255298108,
  2043532482, 1829236225, 1612267775, 1392464263, 1169635079, 943556271, 713954029, 480492993, 242745535, 0]

private def c172_out : List Nat :=
[0, 184236497, 367880956, 550933388, 733393804, 915262217, 1096538639, 1277223084, 1457315566, 1636816100,
  1815724702, 1994041387, 2171766172, 2348899074, 2525440110, 2701389299, 2876746660, 3051512212, 3225685974, 3399267967,
  3572258211, 3744656728, 3916463540, 4087678668, 4258302135, 4428333964, 4597774179, 4766622802, 4934879858, 5102545371,
  5269619366, 5436101867, 5601992900, 5767292489, 5932000660, 6096117438, 6259642849, 6422576918, 6584919670, 6746671131,
  6907831326, 7068400281, 7228378020, 7387764569, 7546559952, 7704764194, 7862377319, 8019399351, 8175830313, 8331670228,
  8486919119, 8641577008, 8795643916, 8949119863, 9102004870, 9254298956, 9406002140, 9557114439, 9707635870, 9857566449,
  10006906191, 10155655109, 10303813216, 10451380523, 10598357039, 10744742774, 10890537735, 11035741927, 11180355355, 11324378021,
  11467809926, 11610651069, 11752901446, 11894561053, 12035629883, 12176107926, 12315995171, 12455291604, 12593997209, 12732111967,
  12869635856, 13006568852, 13142910927, 13278662051, 13413822191, 13548391310, 13682369367, 13815756319, 13948552118, 14080756713,
  14212370048, 14343392064, 14473822696, 14603661875, 14732909528, 14861565575, 14989629933, 15117102512, 15243983217, 15370271946,
  15495968591, 15621073037, 15745585163, 15869504838, 15992831925, 16115566277, 16237707738, 16359256161, 16480211407, 16600573347,
  16720341859, 16839516833, 16958098168, 17076085772, 17193479560, 17310279455, 17426485388, 17542097295, 17657115122, 17771538819,
  17885368345, 17998603665, 18111244750, 18223291577, 18334744130, 18445602399, 18555866380, 18665536073, 18774611486, 18883092631,
  18990979526, 19098272193, 19204970660, 19311074961, 19416585134, 19521501222, 19625823274, 19729551341, 19832685480, 19935225751,
  20037172218, 20138524950, 20239284019, 20339449500, 20439021471, 20538000015, 20636385217, 20734177166, 20831375953, 20927981672,
  21023994420, 21119414298, 21214241407, 21308475852, 21402117739, 21495167179, 21587624283, 21679489164, 21770761935, 21861442713,
  21951531615, 22041028759, 22129934266, 22218248256, 22305970851, 22393102174, 22479642349, 22565591500, 22650949751, 22735717227,
  22819894053, 22903480354, 22986476255, 23068881880, 23150697355, 23231922803, 23312558347, 23392604110, 23472060214, 23550926780,
  23629203927, 23706891774, 23783990438, 23860500034, 23936420677, 24011752478, 24086495548, 24160649994, 24234215923, 24307193440,
  24379582656, 24451383676, 24522596604, 24593221540, 24663258580, 24732707817, 24801569339, 24869843231, 24937529577, 25004628456,
  25071139942, 25137064105, 25202401010, 25267150716, 25331313277, 25394888742, 25457877156, 25520278555, 25582092972, 25643320433,
  25703960957, 25764014558, 25823481243, 25882361011, 25940653858, 25998359771, 26055478730, 26112010708, 26167955670, 26223313571,
  26278084360, 26332267976, 26385864349, 26438873400, 26491295041, 26543129174, 26594375692, 26645034476, 26695105398, 26744588319,
  26793483090, 26841789550, 26889507525, 26936636830, 26983177266, 27029128624, 27074490679, 27119263194, 27163445918, 27207038585,
  27250040914, 27292452609, 27334273358, 27375502833, 27416140689, 27456186563, 27495640075, 27534500825, 27572768395, 27610442346,
  27647522220, 27684007536, 27719897792, 27755192462, 27789890997, 27823992821, 27857497332, 27890403902, 27922711874, 27954420561,
  27985529244, 28016037172, 28045943560, 28075247585, 28103948387, 28132045064, 28159536671, 28186422217, 28212700662, 28238370913,
  28263431820, 28287882171, 28311720686, 28334946012, 28357556711, 28379551254, 28400928005, 28421685199, 28441824204, 28461346369,
  28480253025, 28498545487, 28516225408, 28533294591, 28549754280, 28565605700, 28580850034, 28595488473, 28609522189, 28622952338,
  28635780056, 28648006437, 28659632583, 28670659578, 28681088488, 28690920361, 28700156201, 28708796968, 28716843657, 28724297299,
  28731158799, 28737429017, 28743108903, 28748199363, 28752701312, 28756615786, 28759943606, 28762685547, 28764842395, 28766414974,
  28767404032, 28767810298, 28767634484, 28766877282, 28765539367, 28763621423, 28761124116, 28758048063, 28754393862, 28750162123,
  28745353437, 28739968436, 28734007672, 28727471583, 28720360650, 28712675336, 28704416627, 28695584491, 28686179362, 28676201654,
  28665651762, 28654530060, 28642836901, 28630572618, 28617737523, 28604331873, 28590355939, 28575809970, 28560694194, 28545008818,
  28528754026, 28511929946, 28494536718, 28476574462, 28458043274, 28438943228, 28419274338, 28399036631, 28378230113, 28356854764,
  28334910543, 28312397382, 28289315191, 28265663854, 28241443191, 28216653037, 28191293200, 28165363465, 28138863589, 28111793303,
  28084152821, 28055942754, 28027162656, 27997812138, 27967890695, 27937397794, 27906332962, 27874695606, 27842485102, 27809701348,
  27776343655, 27742411301, 27707903533, 27672819563, 27637158571, 27600919702, 27564102166, 27526705038, 27488727355, 27450168119,
  27411026398, 27371301116, 27330991159, 27290095480, 27248612883, 27206542464, 27163883052, 27120633318, 27076791890, 27032357348,
  26987328225, 26941703128, 26895480493, 26848658704, 26801236093, 26753210938, 26704581594, 26655346228, 26605502946, 26555049797,
  26503984966, 26452306479, 26400011995, 26347099419, 26293566517, 26239410851, 26184630148, 26129221797, 26073183409, 26016512176,
  25959205429, 25901260348, 25842674007, 25783443405, 25723565417, 25663036788, 25601854172, 25540014103, 25477512995, 25414347144,
  25350512678, 25286005725, 25220822113, 25154957509, 25088407410, 25021167130, 24953231789, 24884596303, 24815255364, 24745203430,
  24674434704, 24602943180, 24530722469, 24457765860, 24384066288, 24309616302, 24234408024, 24158433105, 24081682671, 24004147282,
  23925816789, 23846680279, 23766725954, 23685940979, 23604311290, 23521821312, 23438453613, 23354188374, 23269001756, 23183430773,
  23097473720, 23011128866, 22924394471, 22837330374, 22749963821, 22662200391, 22574038281, 22485471402, 22396502179, 22307128753,
  22217349244, 22127161751, 22036559967, 21945546343, 21854118918, 21762275711, 21670014720, 21577329399, 21484213119, 21390672922,
  21296715935, 21202321547, 21107482899, 21012216538, 20916515573, 20820382543, 20723839138, 20626849581, 20529406729, 20431513074,
  20333176043, 20234383431, 20135132809, 20035421707, 19935247648, 19834608112, 19733505654, 19631937725, 19529896571, 19427379536,
  19324389207, 19220922897, 19116988525, 19012572710, 18907656464, 18802247727, 18696343614, 18590034819, 18483147038, 18375760554,
  18267872353, 18159479378, 18050578531, 17941166672, 17831240615, 17720797130, 17609827040, 17498332928, 17386311423, 17273759104,
  17160672501, 17047048090, 16932876106, 16818159117, 16702893438, 16587075340, 16470701010, 16353760123, 16236255234, 16118182374,
  15999537484, 15880316451, 15760515095, 15640129168, 15519154350, 15397579322, 15275406552, 15152631497, 15029249533, 14905255955,
  14780645976, 14655502498, 14529893892, 14403638815, 14276746873, 14149197782, 14020986035, 13892121413, 13762582822, 13632364462,
  13501555443, 13370054565, 13237855642, 13104952389, 12971338362, 12837006998, 12701951612, 12566182493, 12429675471, 12292423416,
  12154419003, 12015672777, 11876159050, 11735870022, 11594816392, 11452971212, 11310383664, 11167006879, 11022812590, 10877791781,
  10731935162, 10585233224, 10437697065, 10289295761, 10140019017, 9989856278, 9838796650, 9686851429, 9533986585, 9380190246,
  9225450207, 9069788191, 8913175031, 8755545325, 8596939601, 8437331365, 8276683481, 8115021786, 7952286096, 7788511810,
  7623624506, 7457645358, 7290545545, 7122304214, 6952905423, 6782324864, 6610537023, 6437522966, 6263259017, 6087720633,
  5910884043, 5732716888, 5553215078, 5372323225, 5190009439, 5006240096, 4820979390, 4634189049, 4445829208, 4255856219,
  4064224554, 3870884761, 3675795268, 3478884071, 3280089214, 3079343489, 2876573170, 2671697331, 2464627271, 2255264104,
  2043501878, 1829209021, 1612243972, 1392443860, 1169618077, 943542669, 713943827, 480486192, 242742134, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 619 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 489 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 103513083 104315510 1000000 tailC_130_1024 489 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 340814814277 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    340814814277 * 802427 ^ 120 ≤ 2 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 619, (runPrimalTours 619 130 1024 120 (gsInitList180 619)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 619) (b := 130) (epsP := 1024) (s_sub_b := 489) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 103513083) (bp := 104315510) (p := 802427) (q := 1000000)
    (D := 1000000000) (A := 340814814277) (B := 2) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 619 170 44000 9 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 449) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 619 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 448) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 619 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 447) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 619 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 447) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 619 172 44000 18 c171_out = c172_out := by
  have ha0 : runPrimalTours 619 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 619 172 44000 18 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 619 172 44000 t c171_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 619 172 44000 14 4 c171_out).trans
        ((congrArg (runPrimalTours 619 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 619 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 619 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 184235117 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 619 W14_D_FIN W14_EPS_172 (runCone 619 w14OuterCone c172_out) = 184235117 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 184235117 D24 (2424178 * 2424178) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 619 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 619 619 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 619 619 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 619, (gsSchedUQ24_180 619 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 619 w14OuterStages = (runPrimalTours 619 172 W14_EPS_172 18 (runPrimalTours 619 171 W14_EPS_172 2 (runPrimalTours 619 170 W14_EPS_172 9 (runPrimalTours 619 130 W14_EPS_PRE 120 (gsInitList180 619))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 619 w14OuterStages = (runPrimalTours 619 172 44000 18 (runPrimalTours 619 171 44000 2 (runPrimalTours 619 170 44000 9 (runPrimalTours 619 130 1024 120 (gsInitList180 619))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 619, (runPrimalTours 619 170 44000 9 (runPrimalTours 619 130 1024 120 (gsInitList180 619))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h_stage0_le r hr
  have h2 : ∀ r ≤ 619, (runPrimalTours 619 171 44000 2 (runPrimalTours 619 170 44000 9 (runPrimalTours 619 130 1024 120 (gsInitList180 619)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 619 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 619) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 619) (le_refl 619)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 619) (le_refl 619)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 184235117 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 619 W14_D_FIN W14_EPS_172
            (runCone 619 w14OuterCone (gsSchedUQ24_180 619 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 619 W14_D_FIN W14_EPS_172 (runCone 619 w14OuterCone c172_out) := hmono_n
      _ = 184235117 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((184235117 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2424178 * 2424178 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
