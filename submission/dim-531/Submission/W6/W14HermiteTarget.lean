import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 531` Hermite Multiplier (`gamma = 1124847 / 10000 = 112.484700`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x4 -> 171x3 -> 172x24` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `158471426` (`gamma_exact = 112.484623 <= 112.484700`).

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
def W14_GAMMA_NUM : Nat := 1124847
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 4 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 24 W14_EPS_172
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
[0, 1338720640, 2672389504, 4001006592, 5324571904, 6643085440, 7956547200, 9264957184, 10568315392, 11866621824,
  13159876480, 14448079360, 15731230464, 17009329792, 18282377344, 19550373120, 20813317120, 22071209344, 23324049792, 24571838464,
  25814575360, 27052260480, 28284893824, 29512475392, 30735005184, 31952483200, 33164909440, 34372283904, 35574606592, 36771877504,
  37964096640, 39151264000, 40333379584, 41510443392, 42682455424, 43849415680, 45011324160, 46168180864, 47319985792, 48466738944,
  49608440320, 50745089920, 51876687744, 53003233792, 54124728064, 55241170560, 56352561280, 57458900224, 58560187392, 59656422784,
  60747606400, 61833738240, 62914818304, 63990846592, 65061823104, 66127747840, 67188620800, 68244441984, 69295211392, 70340929024,
  71381594880, 72417208960, 73447771264, 74473281792, 75493740544, 76509147520, 77519502720, 78524806144, 79525057792, 80520257664,
  81510405760, 82495502080, 83475546624, 84450539392, 85420480384, 86385369600, 87345207040, 88299992704, 89249726592, 90194408704,
  91134039040, 92068617600, 92998144384, 93922619392, 94842042624, 95756414080, 96665733760, 97570001664, 98469217792, 99363382144,
  100252494720, 101136555520, 102015564544, 102889521792, 103758427264, 104622280960, 105481082880, 106334833024, 107183531392, 108027177984,
  108865772800, 109699315840, 110527807104, 111351246592, 112169634304, 112982970240, 113791254400, 114594486784, 115392667392, 116185796224,
  116973873280, 117756898560, 118534872064, 119307793792, 120075663744, 120838481920, 121596248320, 122348962944, 123096625792, 123839236864,
  124576796160, 125309303680, 126036759424, 126759163392, 127476515584, 128188816000, 128896064640, 129598261504, 130295406592, 130987499904,
  131674541440, 132356531200, 133033469184, 133705355392, 134372189824, 135033972480, 135690703360, 136342382464, 136989009792, 137630585344,
  138267109120, 138898581120, 139525001344, 140146369792, 140762686464, 141373951360, 141980164480, 142581325824, 143177435392, 143768493184,
  144354499200, 144935453440, 145511355904, 146082206592, 146648005504, 147208752640, 147764448000, 148315091584, 148860683392, 149401223424,
  149936711680, 150467148160, 150992532864, 151512865792, 152028146944, 152538376320, 153043553920, 153543679744, 154038753792, 154528776064,
  155013746560, 155493665280, 155968532224, 156438347392, 156903110784, 157362822400, 157817482240, 158267090304, 158711646592, 159151151104,
  159585603840, 160015004800, 160439353984, 160858651392, 161272897024, 161682090880, 162086232960, 162485323264, 162879361792, 163268348544,
  163652283520, 164031166720, 164404998144, 164773777792, 165137505664, 165496181760, 165849806080, 166198378624, 166541899392, 166880368384,
  167213785600, 167542151040, 167865464704, 168183726592, 168496936704, 168805095040, 169108201600, 169406256384, 169699259392, 169987210624,
  170270110080, 170547957760, 170820753664, 171088497792, 171351190144, 171608830720, 171861419520, 172108956544, 172351441792, 172588875264,
  172821256960, 173048586880, 173270865024, 173488091392, 173700265984, 173907388800, 174109459840, 174306479104, 174498446592, 174685362304,
  174867226240, 175044038400, 175215798784, 175382507392, 175544164224, 175700769280, 175852322560, 175998824064, 176140273792, 176276671744,
  176408017920, 176534312320, 176655554944, 176771745792, 176882884864, 176988972160, 177090007680, 177185991424, 177276923392, 177362803584,
  177443632000, 177519408640, 177590133504, 177655806592, 177716427904, 177771997440, 177822515200, 177867981184, 177908395392, 177943757824,
  177974068480, 177999327360, 178019534464, 178034689792, 178044793344, 178049845120, 178049845120, 178044793344, 178034689792, 178019534464,
  177999327360, 177974068480, 177943757824, 177908395392, 177867981184, 177822515200, 177771997440, 177716427904, 177655806592, 177590133504,
  177519408640, 177443632000, 177362803584, 177276923392, 177185991424, 177090007680, 176988972160, 176882884864, 176771745792, 176655554944,
  176534312320, 176408017920, 176276671744, 176140273792, 175998824064, 175852322560, 175700769280, 175544164224, 175382507392, 175215798784,
  175044038400, 174867226240, 174685362304, 174498446592, 174306479104, 174109459840, 173907388800, 173700265984, 173488091392, 173270865024,
  173048586880, 172821256960, 172588875264, 172351441792, 172108956544, 171861419520, 171608830720, 171351190144, 171088497792, 170820753664,
  170547957760, 170270110080, 169987210624, 169699259392, 169406256384, 169108201600, 168805095040, 168496936704, 168183726592, 167865464704,
  167542151040, 167213785600, 166880368384, 166541899392, 166198378624, 165849806080, 165496181760, 165137505664, 164773777792, 164404998144,
  164031166720, 163652283520, 163268348544, 162879361792, 162485323264, 162086232960, 161682090880, 161272897024, 160858651392, 160439353984,
  160015004800, 159585603840, 159151151104, 158711646592, 158267090304, 157817482240, 157362822400, 156903110784, 156438347392, 155968532224,
  155493665280, 155013746560, 154528776064, 154038753792, 153543679744, 153043553920, 152538376320, 152028146944, 151512865792, 150992532864,
  150467148160, 149936711680, 149401223424, 148860683392, 148315091584, 147764448000, 147208752640, 146648005504, 146082206592, 145511355904,
  144935453440, 144354499200, 143768493184, 143177435392, 142581325824, 141980164480, 141373951360, 140762686464, 140146369792, 139525001344,
  138898581120, 138267109120, 137630585344, 136989009792, 136342382464, 135690703360, 135033972480, 134372189824, 133705355392, 133033469184,
  132356531200, 131674541440, 130987499904, 130295406592, 129598261504, 128896064640, 128188816000, 127476515584, 126759163392, 126036759424,
  125309303680, 124576796160, 123839236864, 123096625792, 122348962944, 121596248320, 120838481920, 120075663744, 119307793792, 118534872064,
  117756898560, 116973873280, 116185796224, 115392667392, 114594486784, 113791254400, 112982970240, 112169634304, 111351246592, 110527807104,
  109699315840, 108865772800, 108027177984, 107183531392, 106334833024, 105481082880, 104622280960, 103758427264, 102889521792, 102015564544,
  101136555520, 100252494720, 99363382144, 98469217792, 97570001664, 96665733760, 95756414080, 94842042624, 93922619392, 92998144384,
  92068617600, 91134039040, 90194408704, 89249726592, 88299992704, 87345207040, 86385369600, 85420480384, 84450539392, 83475546624,
  82495502080, 81510405760, 80520257664, 79525057792, 78524806144, 77519502720, 76509147520, 75493740544, 74473281792, 73447771264,
  72417208960, 71381594880, 70340929024, 69295211392, 68244441984, 67188620800, 66127747840, 65061823104, 63990846592, 62914818304,
  61833738240, 60747606400, 59656422784, 58560187392, 57458900224, 56352561280, 55241170560, 54124728064, 53003233792, 51876687744,
  50745089920, 49608440320, 48466738944, 47319985792, 46168180864, 45011324160, 43849415680, 42682455424, 41510443392, 40333379584,
  39151264000, 37964096640, 36771877504, 35574606592, 34372283904, 33164909440, 31952483200, 30735005184, 29512475392, 28284893824,
  27052260480, 25814575360, 24571838464, 23324049792, 22071209344, 20813317120, 19550373120, 18282377344, 17009329792, 15731230464,
  14448079360, 13159876480, 11866621824, 10568315392, 9264957184, 7956547200, 6643085440, 5324571904, 4001006592, 2672389504,
  1338720640, 0]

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
[0, 191744785, 382770279, 573076485, 762663404, 951531038, 1139679386, 1327108447, 1513818219, 1699808699,
  1885079882, 2069631763, 2253464334, 2436577587, 2618971512, 2800646096, 2981601326, 3161837187, 3341353662, 3520150734,
  3698228384, 3875586593, 4052225341, 4228144606, 4403344367, 4577824603, 4751585291, 4924626408, 5096947933, 5268549842,
  5439432114, 5609594726, 5779037656, 5947760883, 6115764386, 6283048144, 6449612137, 6615456346, 6780580752, 6944985337,
  7108670084, 7271634978, 7433880003, 7595405145, 7756210392, 7916295731, 8075661152, 8234306645, 8392232202, 8549437816,
  8705923481, 8861689193, 9016734949, 9171060747, 9324666587, 9477552470, 9629718398, 9781164375, 9931890407, 10081896502,
  10231182668, 10379748915, 10527595254, 10674721699, 10821128265, 10966814967, 11111781824, 11256028854, 11399556078, 11542363518,
  11684451197, 11825819140, 11966467372, 12106395921, 12245604814, 12384094082, 12521863754, 12658913863, 12795244441, 12930855521,
  13065747138, 13199919328, 13333372126, 13466105569, 13598119695, 13729414542, 13859990148, 13989846553, 14118983796, 14247401916,
  14375100953, 14502080948, 14628341940, 14753883969, 14878707074, 15002811295, 15126196671, 15248863240, 15370811040, 15492040108,
  15612550481, 15732342193, 15851415279, 15969769772, 16087405703, 16204323102, 16320521997, 16436002415, 16550764381, 16664807917,
  16778133043, 16890739777, 17002628133, 17113798124, 17224249760, 17333983046, 17442997985, 17551294575, 17658872812, 17765732687,
  17871874187, 17977297293, 18082001984, 18185988231, 18289256001, 18391805256, 18493635950, 18594748033, 18695141447, 18794816127,
  18893772001, 18992008988, 19089527001, 19186325943, 19282405707, 19377766177, 19472407227, 19566328720, 19659530507, 19752012426,
  19843774303, 19934815950, 20025137162, 20114737719, 20203617382, 20291775931, 20379213165, 20465928899, 20551922964, 20637195208,
  20721745494, 20805573706, 20888679739, 20971063502, 21052724919, 21133663928, 21213880480, 21293374540, 21372146086, 21450195108,
  21527521608, 21604125599, 21680007107, 21755166167, 21829602827, 21903317143, 21976309181, 22048579017, 22120126737, 22190952434,
  22261056210, 22330438175, 22399098446, 22467037148, 22534254413, 22600750379, 22666525191, 22731579000, 22795911961, 22859524235,
  22922415988, 22984587390, 23046038616, 23106769843, 23166781253, 23226073035, 23284645392, 23342498526, 23399632643, 23456047948,
  23511744647, 23566722946, 23620983052, 23674525169, 23727349507, 23779456274, 23830845676, 23881517916, 23931473195, 23980711711,
  24029233659, 24077039230, 24124128611, 24170501985, 24216159530, 24261101420, 24305327823, 24348838901, 24391634810, 24433715700,
  24475081717, 24515733001, 24555669682, 24594891883, 24633399717, 24671193288, 24708272692, 24744638013, 24780289326, 24815226694,
  24849450168, 24882959788, 24915755582, 24947837565, 24979205736, 25009860084, 25039800584, 25069027192, 25097539851, 25125338487,
  25152423007, 25178793304, 25204449249, 25229390698, 25253617484, 25277129421, 25299926302, 25322007898, 25343373958, 25364024206,
  25383958342, 25403176040, 25421676948, 25439460687, 25456526848, 25472874993, 25488504655, 25503415333, 25517606494, 25531077568,
  25543827948, 25555856991, 25567164011, 25577748282, 25587609033, 25596745446, 25605156656, 25612841746, 25619799745, 25626029625,
  25631530297, 25636300606, 25640339331, 25643645175, 25646216764, 25648052639, 25649151248, 25649510940, 25649129955, 25648006410,
  25646138289, 25643523422, 25640159465, 25636043864, 25631178741, 25625566264, 25619208481, 25612107279, 25604264590, 25595682310,
  25586363018, 25576307932, 25565518879, 25553997648, 25541745991, 25528765623, 25515058222, 25500625427, 25485468841, 25469589984,
  25452990383, 25435671529, 25417634875, 25398881835, 25379413785, 25359232017, 25338337832, 25316732492, 25294417222, 25271393207,
  25247661543, 25223223339, 25198079665, 25172231550, 25145679984, 25118425918, 25090470262, 25061813887, 25032457569, 25002402098,
  24971648223, 24940196651, 24908048048, 24875203038, 24841662878, 24807429341, 24772502791, 24736883664, 24700572237, 24663568741,
  24625873482, 24587486601, 24548408194, 24508639040, 24468179135, 24427028427, 24385186816, 24342654154, 24299430243, 24255514835,
  24210907764, 24165608679, 24119617176, 24072932799, 24025555177, 23977483743, 23928717875, 23879257039, 23829100497, 23778247894,
  23726698520, 23674451451, 23621505701, 23567860222, 23513513898, 23458465710, 23402714407, 23346258670, 23289097108, 23231228258,
  23172650754, 23113362979, 23053363239, 22992649757, 22931220939, 22869074977, 22806209575, 22742622767, 22678312398, 22613276044,
  22547511498, 22481016109, 22413787517, 22345822808, 22277119255, 22207673930, 22137483766, 22066545599, 21994856101, 21922411775,
  21849209005, 21775244020, 21700512891, 21625011537, 21548735658, 21471680958, 21393842747, 21315216127, 21235795979, 21155576950,
  21074553432, 20992719555, 20910069160, 20826595786, 20742292641, 20657152667, 20571168307, 20484331588, 20396634082, 20308066860,
  20218620441, 20128284737, 20037048980, 19944901671, 19851830394, 19757821741, 19662861162, 19566932761, 19470019051, 19372100591,
  19273155536, 19173158977, 19072081216, 18970527807, 18868506672, 18766004432, 18663002102, 18559507625, 18455518119, 18351124280,
  18246151807, 18140680986, 18034708806, 17928232214, 17821248114, 17713753369, 17605744796, 17497219169, 17388167314, 17278591818,
  17168489312, 17057856380, 16946689554, 16834985314, 16722733899, 16609937881, 16496593578, 16382697265, 16268245134, 16153226863,
  16037645011, 15921495614, 15804774616, 15687477909, 15569601318, 15451140600, 15332091438, 15212442518, 15092196314, 14971348287,
  14849893818, 14727828207, 14605146673, 14481932122, 14358252932, 14233927764, 14108966232, 13983348055, 13857067734, 13730135056,
  13602528933, 13474243572, 13345368089, 13215801291, 13085536999, 12954568936, 12822890664, 12690495628, 12557377150, 12423545528,
  12288976600, 12153663244, 12017598144, 11880791854, 11743218695, 11604870877, 11465759108, 11325856450, 11185212095, 11043779185,
  10901529465, 10758453929, 10614543299, 10469788079, 10324199379, 10177746288, 10030418524, 9882205547, 9733096476, 9583102623,
  9432189973, 9280346671, 9127560528, 8973853286, 8819195795, 8663522672, 8506874465, 8349224702, 8190536268, 8030835022,
  7870060804, 7708249038, 7545325329, 7381310877, 7216176891, 7049902549, 6882471940, 6713860791, 6544043625, 6373001544,
  6200710914, 6027147236, 5852286785, 5676097250, 5498574595, 5319663489, 5139332103, 4957546878, 4774272081, 4589469517,
  4403099407, 4215118195, 4025480456, 3834136851, 3641045934, 3446135841, 3249344773, 3050605703, 2849845108, 2646982299,
  2441928850, 2234586201, 2024848790, 1812585523, 1597655436, 1379896425, 1159118906, 935100357, 707569118, 476193410,
  240552768, 0]

private def eVec130 : List Nat :=
[0, 8611331, 17195536, 25752383, 34281637, 42783070, 51256451, 59701555, 68118155, 76506028,
  84864951, 93194704, 101495069, 109765829, 118006768, 126217673, 134398331, 142548534, 150668071, 158756738,
  166814327, 174840638, 182835467, 190798617, 198729887, 206629084, 214496012, 222330479, 230132295, 237901270,
  245637219, 253339955, 261009297, 268645061, 276247069, 283815144, 291349109, 298848790, 306314016, 313744617,
  321140424, 328501270, 335826991, 343117426, 350372412, 357591791, 364775407, 371923103, 379034728, 386110129,
  393149158, 400151666, 407117509, 414046542, 420938624, 427793615, 434611377, 441391773, 448134669, 454839934,
  461507436, 468137046, 474728639, 481282089, 487797272, 494274069, 500712359, 507112026, 513472952, 519795026,
  526078134, 532322167, 538527016, 544692575, 550818740, 556905407, 562952475, 568959846, 574927422, 580855107,
  586742808, 592590432, 598397890, 604165092, 609891952, 615578385, 621224308, 626829640, 632394300, 637918210,
  643401295, 648843480, 654244691, 659604858, 664923911, 670201782, 675438406, 680633717, 685787653, 690900153,
  695971157, 701000607, 705988448, 710934623, 715839081, 720701771, 725522641, 730301644, 735038733, 739733863,
  744386990, 748998073, 753567071, 758093945, 762578658, 767021173, 771421457, 775779476, 780095199, 784368596,
  788599639, 792788300, 796934554, 801038377, 805099746, 809118640, 813095038, 817028923, 820920278, 824769086,
  828575333, 832339007, 836060095, 839738588, 843374477, 846967753, 850518411, 854026446, 857491853, 860914631,
  864294779, 867632296, 870927184, 874179445, 877389084, 880556107, 883680522, 886762341, 889801577, 892798246,
  895752367, 898663958, 901533044, 904359648, 907143798, 909885523, 912584853, 915241821, 917856463, 920428815,
  922958917, 925446810, 927892535, 930296139, 932657666, 934977165, 937254686, 939490281, 941684003, 943835907,
  945946050, 948014489, 950041285, 952026499, 953970193, 955872433, 957733283, 959552812, 961331087, 963068179,
  964764159, 966419101, 968033077, 969606164, 971138438, 972629976, 974080859, 975491166, 976860979, 978190380,
  979479452, 980728282, 981936955, 983105557, 984234177, 985322903, 986371826, 987381037, 988350628, 989280691,
  990171320, 991022610, 991834657, 992607557, 993341407, 994036306, 994692352, 995309644, 995888284, 996428373,
  996930011, 997393303, 997818352, 998205260, 998554134, 998865078, 999138198, 999373601, 999571394, 999731685,
  999854582, 999940194, 999988630, 1000000000, 999974415, 999911985, 999812823, 999677039, 999504746, 999296058,
  999051086, 998769945, 998452749, 998099612, 997710648, 997285974, 996825704, 996329954, 995798841, 995232480,
  994630989, 993994485, 993323084, 992616905, 991876065, 991100683, 990290876, 989446764, 988568464, 987656097,
  986709780, 985729634, 984715778, 983668331, 982587414, 981473146, 980325647, 979145038, 977931439, 976684971,
  975405754, 974093908, 972749554, 971372814, 969963808, 968522657, 967049481, 965544403, 964007542, 962439021,
  960838959, 959207479, 957544701, 955850746, 954125855, 952370264, 950584211, 948767930, 946921653, 945045610,
  943140032, 941205144, 939241173, 937248343, 935226874, 933176988, 931098903, 928992837, 926859003, 924697616,
  922508888, 920293030, 918050249, 915780753, 913484747, 911162436, 908814022, 906439705, 904039684, 901614158,
  899163323, 896687373, 894186502, 891660901, 889110760, 886536269, 883937614, 881314982, 878668556, 875998520,
  873305056, 870588344, 867848562, 865085888, 862300498, 859492567, 856662268, 853809774, 850935254, 848038879,
  845120817, 842181234, 839220296, 836238167, 833235010, 830210988, 827166259, 824100985, 821015322, 817909428,
  814783458, 811637567, 808471908, 805286633, 802081892, 798857837, 795614614, 792352372, 789071257, 785771414,
  782452988, 779116120, 775760954, 772387629, 768996285, 765587062, 762160096, 758715524, 755253482, 751774103,
  748277522, 744763870, 741233279, 737685879, 734121800, 730541170, 726944115, 723330763, 719701239, 716055667,
  712394170, 708716872, 705023893, 701315355, 697591376, 693852076, 690097573, 686327984, 682543424, 678744009,
  674929853, 671101069, 667257770, 663400068, 659528073, 655641896, 651741645, 647827429, 643899354, 639957529,
  636002058, 632033046, 628050599, 624054818, 620045806, 616023666, 611988498, 607940403, 603879480, 599805827,
  595719543, 591620725, 587509468, 583385870, 579250024, 575102026, 570941967, 566769942, 562586042, 558390359,
  554182983, 549964004, 545733512, 541503020, 537272528, 533042036, 528811544, 524581052, 520350560, 516120068,
  511889576, 507659084, 503428592, 499198100, 494967608, 490737116, 486506624, 482276132, 478045640, 473815148,
  469584656, 465354164, 461123672, 456893180, 452662688, 448432196, 444201704, 439971212, 435740720, 431510228,
  427279736, 423049244, 418818752, 414588260, 410357768, 406127276, 401896784, 397666292, 393435800, 389205308,
  384974816, 380744324, 376513832, 372283340, 368052848, 363822356, 359591864, 355361372, 351130880, 346900388,
  342669896, 338439404, 334208912, 329978420, 325747928, 321517436, 317286944, 313056452, 308825960, 304595468,
  300364976, 296134484, 291903992, 287673500, 283443008, 279212516, 274982024, 270751532, 266521040, 262290548,
  258060056, 253829564, 249599072, 245368580, 241138088, 236907596, 232677104, 228446612, 224216120, 219985628,
  215755136, 211524644, 207294152, 203063660, 198833168, 194602676, 190372184, 186141692, 181911199, 177680706,
  173450213, 169219720, 164989227, 160758734, 156528241, 152297748, 148067255, 143836762, 139606269, 135375776,
  131145283, 126914790, 122684297, 118453804, 114223311, 109992818, 105762325, 101531832, 97301339, 93070846,
  88840353, 84609860, 80379367, 76148874, 71918381, 67687888, 63457395, 59226902, 54996409, 50765916,
  46535423, 42304930, 38074437, 33843944, 29613451, 25382958, 21152465, 16921972, 12691479, 8460986,
  4230493, 0]

private def u130 : List Nat :=
[0, 191744786, 382770280, 573076486, 762663405, 951531039, 1139679387, 1327108448, 1513818220, 1699808700,
  1885079883, 2069631764, 2253464336, 2436577589, 2618971514, 2800646098, 2981601328, 3161837189, 3341353664, 3520150736,
  3698228386, 3875586595, 4052225343, 4228144608, 4403344369, 4577824606, 4751585294, 4924626411, 5096947936, 5268549845,
  5439432117, 5609594729, 5779037659, 5947760886, 6115764389, 6283048147, 6449612140, 6615456349, 6780580756, 6944985341,
  7108670088, 7271634982, 7433880007, 7595405149, 7756210396, 7916295735, 8075661156, 8234306649, 8392232206, 8549437820,
  8705923485, 8861689198, 9016734954, 9171060752, 9324666592, 9477552475, 9629718403, 9781164380, 9931890412, 10081896507,
  10231182673, 10379748920, 10527595259, 10674721704, 10821128270, 10966814972, 11111781830, 11256028860, 11399556084, 11542363524,
  11684451203, 11825819146, 11966467378, 12106395927, 12245604820, 12384094088, 12521863760, 12658913869, 12795244447, 12930855527,
  13065747144, 13199919334, 13333372132, 13466105576, 13598119702, 13729414549, 13859990155, 13989846560, 14118983803, 14247401923,
  14375100960, 14502080955, 14628341947, 14753883976, 14878707081, 15002811302, 15126196678, 15248863247, 15370811047, 15492040115,
  15612550488, 15732342201, 15851415287, 15969769780, 16087405711, 16204323110, 16320522005, 16436002423, 16550764389, 16664807925,
  16778133051, 16890739785, 17002628141, 17113798132, 17224249768, 17333983054, 17442997993, 17551294583, 17658872820, 17765732695,
  17871874195, 17977297301, 18082001992, 18185988240, 18289256010, 18391805265, 18493635959, 18594748042, 18695141456, 18794816136,
  18893772010, 18992008997, 19089527010, 19186325952, 19282405716, 19377766186, 19472407236, 19566328729, 19659530516, 19752012435,
  19843774312, 19934815959, 20025137171, 20114737728, 20203617391, 20291775940, 20379213174, 20465928908, 20551922973, 20637195217,
  20721745503, 20805573715, 20888679749, 20971063512, 21052724929, 21133663938, 21213880490, 21293374550, 21372146096, 21450195118,
  21527521618, 21604125609, 21680007117, 21755166177, 21829602837, 21903317153, 21976309191, 22048579027, 22120126747, 22190952444,
  22261056220, 22330438185, 22399098456, 22467037158, 22534254423, 22600750389, 22666525201, 22731579010, 22795911971, 22859524245,
  22922415998, 22984587400, 23046038626, 23106769853, 23166781263, 23226073045, 23284645402, 23342498536, 23399632653, 23456047958,
  23511744657, 23566722956, 23620983062, 23674525179, 23727349517, 23779456284, 23830845686, 23881517926, 23931473205, 23980711721,
  24029233669, 24077039240, 24124128621, 24170501995, 24216159540, 24261101430, 24305327833, 24348838911, 24391634820, 24433715710,
  24475081727, 24515733011, 24555669692, 24594891893, 24633399727, 24671193298, 24708272702, 24744638023, 24780289336, 24815226704,
  24849450178, 24882959798, 24915755592, 24947837575, 24979205746, 25009860094, 25039800594, 25069027202, 25097539861, 25125338497,
  25152423017, 25178793314, 25204449259, 25229390708, 25253617494, 25277129431, 25299926312, 25322007908, 25343373968, 25364024216,
  25383958352, 25403176050, 25421676958, 25439460697, 25456526858, 25472875003, 25488504665, 25503415343, 25517606504, 25531077578,
  25543827958, 25555857001, 25567164021, 25577748292, 25587609043, 25596745456, 25605156666, 25612841756, 25619799755, 25626029635,
  25631530307, 25636300616, 25640339341, 25643645185, 25646216774, 25648052649, 25649151258, 25649510950, 25649129965, 25648006420,
  25646138299, 25643523432, 25640159475, 25636043874, 25631178751, 25625566274, 25619208491, 25612107289, 25604264600, 25595682320,
  25586363028, 25576307942, 25565518889, 25553997658, 25541746001, 25528765633, 25515058232, 25500625437, 25485468851, 25469589994,
  25452990393, 25435671539, 25417634885, 25398881845, 25379413795, 25359232027, 25338337842, 25316732502, 25294417232, 25271393217,
  25247661552, 25223223348, 25198079674, 25172231559, 25145679993, 25118425927, 25090470271, 25061813896, 25032457578, 25002402107,
  24971648232, 24940196660, 24908048057, 24875203047, 24841662887, 24807429350, 24772502800, 24736883673, 24700572246, 24663568750,
  24625873491, 24587486610, 24548408203, 24508639049, 24468179144, 24427028436, 24385186825, 24342654163, 24299430252, 24255514844,
  24210907773, 24165608688, 24119617185, 24072932808, 24025555186, 23977483751, 23928717883, 23879257047, 23829100505, 23778247902,
  23726698528, 23674451459, 23621505709, 23567860230, 23513513906, 23458465718, 23402714415, 23346258678, 23289097116, 23231228266,
  23172650762, 23113362987, 23053363247, 22992649765, 22931220947, 22869074985, 22806209583, 22742622775, 22678312406, 22613276052,
  22547511506, 22481016117, 22413787525, 22345822816, 22277119262, 22207673937, 22137483773, 22066545606, 21994856108, 21922411782,
  21849209012, 21775244027, 21700512898, 21625011544, 21548735665, 21471680965, 21393842754, 21315216134, 21235795986, 21155576957,
  21074553439, 20992719562, 20910069167, 20826595793, 20742292648, 20657152674, 20571168314, 20484331595, 20396634089, 20308066866,
  20218620447, 20128284743, 20037048986, 19944901677, 19851830400, 19757821747, 19662861168, 19566932767, 19470019057, 19372100597,
  19273155542, 19173158983, 19072081222, 18970527813, 18868506678, 18766004438, 18663002108, 18559507631, 18455518125, 18351124286,
  18246151813, 18140680992, 18034708812, 17928232219, 17821248119, 17713753374, 17605744801, 17497219174, 17388167319, 17278591823,
  17168489317, 17057856385, 16946689559, 16834985319, 16722733904, 16609937886, 16496593583, 16382697270, 16268245139, 16153226868,
  16037645016, 15921495619, 15804774621, 15687477914, 15569601323, 15451140605, 15332091443, 15212442522, 15092196318, 14971348291,
  14849893822, 14727828211, 14605146677, 14481932126, 14358252936, 14233927768, 14108966236, 13983348059, 13857067738, 13730135060,
  13602528937, 13474243576, 13345368093, 13215801295, 13085537003, 12954568940, 12822890668, 12690495632, 12557377154, 12423545532,
  12288976604, 12153663247, 12017598147, 11880791857, 11743218698, 11604870880, 11465759111, 11325856453, 11185212098, 11043779188,
  10901529468, 10758453932, 10614543302, 10469788082, 10324199382, 10177746291, 10030418527, 9882205550, 9733096479, 9583102626,
  9432189976, 9280346674, 9127560531, 8973853289, 8819195797, 8663522674, 8506874467, 8349224704, 8190536270, 8030835024,
  7870060806, 7708249040, 7545325331, 7381310879, 7216176893, 7049902551, 6882471942, 6713860793, 6544043627, 6373001546,
  6200710916, 6027147238, 5852286787, 5676097252, 5498574597, 5319663491, 5139332105, 4957546880, 4774272082, 4589469518,
  4403099408, 4215118196, 4025480457, 3834136852, 3641045935, 3446135842, 3249344774, 3050605704, 2849845109, 2646982300,
  2441928851, 2234586202, 2024848791, 1812585524, 1597655437, 1379896426, 1159118907, 935100358, 707569119, 476193411,
  240552769, 0]

private def c170_out : List Nat :=
[0, 165711258, 330801973, 495271975, 659121092, 822349149, 984955969, 1146941372, 1308305175, 1469047192,
  1629167234, 1788665108, 1947540617, 2105793561, 2263423736, 2420430932, 2576814935, 2732575527, 2887712483, 3042225572,
  3196114559, 3349379200, 3502019246, 3654034438, 3805424510, 3956189207, 4106328285, 4255841514, 4404728676, 4552989565,
  4700623985, 4847631749, 4994012682, 5139766617, 5284893397, 5429392874, 5573264911, 5716509378, 5859126155, 6001115130,
  6142476200, 6283209270, 6423314254, 6562791073, 6701639656, 6839859940, 6977451870, 7114415396, 7250750478, 7386457082,
  7521535182, 7655984759, 7789805800, 7922998298, 8055562253, 8187497671, 8318804563, 8449482947, 8579532845, 8708954286,
  8837747304, 8965911937, 9093448229, 9220356228, 9346635988, 9472287567, 9597311027, 9721706436, 9845473865, 9968613388,
  10091125083, 10213009036, 10334265333, 10454894062, 10574895317, 10694269193, 10813015789, 10931135207, 11048627551, 11165492928,
  11281731447, 11397343219, 11512328358, 11626686980, 11740419202, 11853525143, 11966004923, 12077858665, 12189086491, 12299688525,
  12409664893, 12519015720, 12627741132, 12735841257, 12843316221, 12950166152, 13056391177, 13161991424, 13266967020, 13371318091,
  13475044763, 13578147161, 13680625410, 13782479633, 13883709952, 13984316490, 14084299376, 14183658735, 14282394691, 14380507365,
  14477996874, 14574863335, 14671106861, 14766727560, 14861725542, 14956100913, 15049853774, 15142984223, 15235492354, 15327378255,
  15418642011, 15509283702, 15599303404, 15688701187, 15777477116, 15865631251, 15953163646, 16040074350, 16126363405, 16212030848,
  16297076711, 16381501019, 16465303791, 16548485038, 16631044764, 16712982964, 16794299628, 16874994735, 16955068257, 17034520158,
  17113350391, 17191558901, 17269145624, 17346110486, 17422453402, 17498174278, 17573273010, 17647749481, 17721603563, 17794835117,
  17867443991, 17939430021, 18010793030, 18081532828, 18151649211, 18221141960, 18290010842, 18358255609, 18425875997, 18492871727,
  18559242501, 18624988006, 18690107909, 18754601860, 18818469490, 18881710408, 18944324205, 19006310450, 19067668689, 19128398445,
  19188499216, 19247970476, 19306811673, 19365022225, 19422601524, 19479548930, 19535863773, 19591545349, 19646592919, 19701005708,
  19754782901, 19807923641, 19860427029, 19912292119, 19963517914, 20014103364, 20064047361, 20113348733, 20162006241, 20210018570,
  20257384320, 20304101996, 20350169996, 20395586586, 20440353316, 20484471718, 20527943666, 20570771183, 20612955726, 20654498731,
  20695401592, 20735665707, 20775292456, 20814283199, 20852639278, 20890361989, 20927452635, 20963912500, 20999742848, 21034944926,
  21069519932, 21103469021, 21136793380, 21169494233, 21201572675, 21233029753, 21263866607, 21294084329, 21323684018, 21352666897,
  21381033969, 21408786190, 21435924526, 21462449979, 21488363474, 21513665918, 21538358195, 21562441172, 21585915695, 21608782620,
  21631042783, 21652696969, 21673745944, 21694190484, 21714031344, 21733269322, 21751905132, 21769939373, 21787372687, 21804205694,
  21820439545, 21836074359, 21851110726, 21865549215, 21879390373, 21892634727, 21905282782, 21917335020, 21928791903, 21939653834,
  21949921232, 21959594491, 21968673983, 21977160059, 21985053046, 21992353211, 21999060836, 22005176178, 22010699472, 22015630929,
  22019970698, 22023718941, 22026875797, 22029441380, 22031415778, 22032799056, 22033591252, 22033792379, 22033402384, 22032421227,
  22030848843, 22028685140, 22025929998, 22022583271, 22018645300, 22014116827, 22008997522, 22003287115, 21996985218, 21990091412,
  21982605338, 21974526516, 21965854433, 21956589106, 21946729954, 21936276363, 21925227688, 21913583248, 21901342328, 21888504177,
  21875068111, 21861033306, 21846398901, 21831163997, 21815327764, 21798889224, 21781847359, 21764201221, 21745949708, 21727092014,
  21707627063, 21687553617, 21666870394, 21645576065, 21623669252, 21601148650, 21578012781, 21554260115, 21529889068, 21504898001,
  21479285353, 21453049370, 21426188240, 21398700088, 21370583180, 21341835619, 21312455136, 21282439712, 21251787185, 21220495187,
  21188561516, 21155983629, 21122759206, 21088885503, 21054359917, 21019179690, 20983341958, 20946843781, 20909682092, 20871853692,
  20833355290, 20794183474, 20754334710, 20713805343, 20672591549, 20630689504, 20588095079, 20544803983, 20500811752, 20456113738,
  20410705094, 20364580769, 20317735483, 20270163720, 20221859705, 20172817454, 20123030593, 20072492422, 20021195885, 19969133533,
  19916297486, 19862679388, 19808270350, 19753060913, 19697040899, 19640199357, 19582524442, 19524003259, 19464621671, 19404364013,
  19343212739, 19281147891, 19218145443, 19154755195, 19090975406, 19026865914, 18962453966, 18897645141, 18832437636, 18766825362,
  18700810744, 18634391923, 18567567019, 18500334131, 18432686952, 18364627933, 18296155114, 18227266512, 18157960126, 18088229411,
  18018067736, 17947482145, 17876479764, 17805039981, 17733155938, 17660844183, 17588097823, 17514919398, 17441330598, 17367295647,
  17292807401, 17217868351, 17142485926, 17066647920, 16990351903, 16913595406, 16836375952, 16758691022, 16680543169, 16601929845,
  16522843296, 16443280866, 16363245143, 16282733438, 16201753672, 16120292462, 16038330821, 15955876689, 15872927182, 15789572992,
  15705639816, 15621207937, 15536274341, 15450835971, 15364889730, 15278432476, 15191461024, 15103972144, 15015956659, 14927417152,
  14838350252, 14748752538, 14658620540, 14567950734, 14476733355, 14384970971, 14292659897, 14199796404, 14106376680, 14012390398,
  13917840114, 13822721859, 13727031574, 13630765146, 13533918395, 13436487074, 13338466861, 13239846438, 13140628273, 13040807823,
  12940380464, 12839341491, 12737686118, 12635497245, 12532843245, 12429542773, 12325605436, 12221010950, 12115753808, 12009843791,
  11903259805, 11795996050, 11688141636, 11579595364, 11470351046, 11360402398, 11249742977, 11138366218, 11026265437, 10913450923,
  10799898506, 10685601056, 10570551248, 10454759628, 10338200506, 10220866083, 10102767058, 9983876483, 9864243540, 9743821360,
  9622581676, 9500515472, 9377613458, 9253866126, 9129284573, 9003837874, 8877515735, 8750307601, 8622202578, 8493211962,
  8363301723, 8232459989, 8100674555, 7967967145, 7834308590, 7699633489, 7563982370, 7427328739, 7289635461, 7150928371,
  7011147286, 6870327605, 6728394906, 6585370363, 6441225155, 6295938429, 6149494243, 6001868289, 5853035054, 5702975602,
  5551666258, 5399082479, 5245200495, 5089987945, 4933440740, 4775503492, 4616144311, 4455329573, 4293023472, 4129187736,
  3963782500, 3796764116, 3628087056, 3457701868, 3285566980, 3111610389, 2935770137, 2757979017, 2578163303, 2396242069,
  2212126614, 2025718052, 1836910431, 1645572179, 1451561735, 1254716228, 1054845050, 851724247, 645080011, 434576981,
  219787529, 0]

private def c171_out : List Nat :=
[0, 160524782, 320450098, 479775869, 638502012, 796628441, 954155065, 1111081790, 1267408516, 1423135140,
  1578261553, 1732787642, 1886713287, 2040038364, 2192762743, 2344886287, 2496408852, 2647330288, 2797650438, 2947369136,
  3096486207, 3245001468, 3392914745, 3540225873, 3686934696, 3833041071, 3978544865, 4123445954, 4267744222, 4411439563,
  4554531877, 4697021073, 4838907068, 4980189786, 5120869158, 5260945123, 5400417628, 5539286625, 5677552075, 5815213945,
  5952272207, 6088726841, 6224577832, 6359825173, 6494468861, 6628508900, 6761945299, 6894778073, 7027007243, 7158632836,
  7289654883, 7420073420, 7549888489, 7679100136, 7807708410, 7935713367, 8063115065, 8189913567, 8316108940, 8441701255,
  8566690586, 8691077011, 8814860612, 8938041473, 9060619683, 9182595333, 9303968517, 9424739332, 9544907877, 9664474257,
  9783438576, 9901800940, 10019561459, 10136720243, 10253277405, 10369233060, 10484587324, 10599340315, 10713492151, 10827042953,
  10939992842, 11052341941, 11164090372, 11275238259, 11385785727, 11495732900, 11605079903, 11713826862, 11821973901, 11929521145,
  12036468719, 12142816748, 12248565355, 12353714663, 12458264794, 12562215870, 12665568011, 12768321336, 12870475962, 12972032006,
  13072989582, 13173348802, 13273109778, 13372272620, 13470837444, 13568804362, 13666173482, 13762944911, 13859118751, 13954695102,
  14049674059, 14144055713, 14237840156, 14331027474, 14423617749, 14515611059, 14607007476, 14697807068, 14788009897, 14877616022,
  14966625494, 15055038360, 15142854661, 15230074433, 15316697704, 15402724497, 15488154828, 15572988708, 15657226140, 15740867123,
  15823911647, 15906359695, 15988211242, 16069466254, 16150124690, 16230186500, 16309651625, 16388519997, 16466791538, 16544466162,
  16621543772, 16698024261, 16773907512, 16849193397, 16923881779, 16997972507, 17071465419, 17144360341, 17216657087, 17288355458,
  17359455241, 17429956211, 17499858128, 17569160737, 17637863769, 17705966939, 17773469947, 17840372476, 17906674193, 17972374746,
  18037473765, 18101970863, 18165865632, 18229157645, 18291846454, 18353931590, 18415412561, 18476288852, 18536559924, 18596225211,
  18655284123, 18713736041, 18771580317, 18828816274, 18885443203, 18941460362, 18996866975, 19051662228, 19105845268, 19159415202,
  19212371093, 19264711957, 19316436761, 19367544418, 19418033784, 19467903652, 19517152748, 19565779721, 19613783138, 19661161471,
  19707913086, 19754036217, 19799532282, 19844402681, 19888648794, 19932272344, 19975275203, 20017658679, 20059424064, 20100572605,
  20141105556, 20181024153, 20220329615, 20259023141, 20297105887, 20334579016, 20371443673, 20407700986, 20443352063, 20478397967,
  20512839718, 20546678369, 20579915010, 20612550603, 20644586066, 20676022407, 20706860587, 20737101579, 20766746474, 20795796150,
  20824251436, 20852113172, 20879382237, 20906059432, 20932145540, 20957641324, 20982547530, 21006864883, 21030594120, 21053735958,
  21076291064, 21098260087, 21119643686, 21140442502, 21160657217, 21180288431, 21199336630, 21217802344, 21235686082, 21252988880,
  21269710751, 21285852174, 21301413611, 21316395501, 21330798264, 21344622297, 21357867978, 21370535664, 21382625655, 21394138264,
  21405073785, 21415432487, 21425214620, 21434420410, 21443050025, 21451103648, 21458581438, 21465483533, 21471810046, 21477561030,
  21482736552, 21487336656, 21491361362, 21494810665, 21497684537, 21499982924, 21501705748, 21502852865, 21503424146, 21503419436,
  21502838555, 21501681295, 21499947422, 21497637188, 21494751244, 21491289176, 21487250629, 21482635131, 21477442180, 21471671336,
  21465322037, 21458393690, 21450886228, 21442798991, 21434131287, 21424882393, 21415051550, 21404637967, 21393640817, 21382059339,
  21369892635, 21357139771, 21343799775, 21329871742, 21315354622, 21300247327, 21284548836, 21268257978, 21251373876, 21233895384,
  21215821196, 21197149963, 21177880289, 21158010730, 21137539915, 21116466302, 21094788296, 21072504250, 21049612463, 21026111311,
  21001998979, 20977273593, 20951933221, 20925976067, 20899400175, 20872203220, 20844383125, 20815937672, 20786864438, 20757161166,
  20726825259, 20695854344, 20664245625, 20631996447, 20599104001, 20565565374, 20531377576, 20496537493, 20461041878, 20424887395,
  20388070587, 20350587875, 20312435560, 20273609778, 20234106662, 20193922044, 20153051594, 20111490811, 20069235011, 20026279312,
  19982618629, 19938247652, 19893160834, 19847352372, 19800816255, 19753546084, 19705535137, 19656776337, 19607262217, 19556984882,
  19505935964, 19454106564, 19401487217, 19348067744, 19293837197, 19238783740, 19182894491, 19126155334, 19068550634, 19010062888,
  18950672192, 18890354598, 18829650935, 18768559471, 18707078466, 18645267759, 18583154595, 18520644554, 18457735833, 18394422343,
  18330706510, 18266586474, 18202060354, 18137126250, 18071777855, 18006017620, 17939843585, 17873253767, 17806246165, 17738814234,
  17670951343, 17602664536, 17533960939, 17464819940, 17395234681, 17325221710, 17254774134, 17183894493, 17112604477, 17040868310,
  16968678848, 16896038582, 16822954941, 16749415719, 16675418486, 16600960773, 16526040103, 16450653957, 16374804888, 16298490348,
  16221702583, 16144438937, 16066701998, 15988489077, 15909808095, 15830645669, 15750982813, 15670827465, 15590176742, 15509121336,
  15427486944, 15345353849, 15262719037, 15179579451, 15095931994, 15011773524, 14927100856, 14841910760, 14756194059, 14669953336,
  14583185220, 14495886290, 14408053076, 14319682054, 14230763459, 14141299859, 14051287569, 13960722860, 13869601920, 13777914422,
  13685662922, 13592843451, 13499451950, 13405484306, 13310936339, 13215803802, 13120082374, 13023760735, 12926841354, 12829319688,
  12731191113, 12632450924, 12533094335, 12433204246, 12332849030, 12231847342, 12130208789, 12027913087, 11924954729, 11821343496,
  11717058294, 11612093323, 11506537693, 11400290205, 11293344671, 11185694808, 11077334171, 10968256197, 10858454200, 10747938471,
  10636684838, 10524686172, 10411935148, 10298442312, 10184181974, 10069146335, 9953346094, 9836754303, 9719420145, 9601296749,
  9482355850, 9362588430, 9241985200, 9120536652, 8998253883, 8875105968, 8751082613, 8626173264, 8500367025, 8373675193,
  8246063738, 8117520788, 7988034138, 7857625512, 7726265741, 7593889424, 7460537089, 7326182242, 7190787748, 7054379442,
  6916897141, 6778376244, 6638742329, 6498016570, 6356170146, 6213182204, 6069036802, 5923709632, 5777175181, 5629414513,
  5480403953, 5330118958, 5178535758, 5025621992, 4871373571, 4715735107, 4558674710, 4400158756, 4240151439, 4078614487,
  3915508035, 3750788435, 3584410159, 3416323755, 3246487651, 3074829844, 2901288376, 2725796040, 2548279110, 2368656660,
  2186839989, 2002730211, 1816221374, 1627181907, 1435470247, 1240923524, 1043351130, 842529111, 638183659, 429979413,
  217488745, 0]

private def c172_m0 : List Nat :=
[0, 158472747, 316354237, 473644410, 630343202, 786450543, 941966361, 1096890576, 1251223105, 1404963857,
  1558112738, 1710669645, 1862634471, 2014007100, 2164787411, 2314975274, 2464570551, 2613573096, 2761982752, 2909799373,
  3057022820, 3203652963, 3349689680, 3495132861, 3639982405, 3784238221, 3927900223, 4070968335, 4213442487, 4355322616,
  4496608666, 4637300589, 4777398343, 4916901893, 5055811210, 5194126272, 5331847062, 5468973571, 5605505793, 5741443730,
  5876787389, 6011536782, 6145691927, 6279252846, 6412219567, 6544592124, 6676370555, 6807554904, 6938145218, 7068141549,
  7197543954, 7326352493, 7454567231, 7582188236, 7709215579, 7835649336, 7961489585, 8086736409, 8211389893, 8335450126,
  8458917199, 8581791206, 8704072244, 8825760413, 8946855816, 9067358556, 9187268740, 9306586479, 9425311884, 9543445067,
  9660986143, 9777935227, 9894292437, 10010057891, 10125231709, 10239814012, 10353804922, 10467204562, 10580013055, 10692230526,
  10803857098, 10914892897, 11025338048, 11135192675, 11244456904, 11353130859, 11461214665, 11568708446, 11675612325, 11781926424,
  11887650866, 11992785771, 12097331259, 12201287449, 12304654457, 12407432399, 12509621389, 12611221539, 12712232959, 12812655757,
  12912490039, 13011735911, 13110393483, 13208462861, 13305944149, 13402837446, 13499142848, 13594860448, 13689990335, 13784532594,
  13878487308, 13971854556, 14064634413, 14156826948, 14248432226, 14339450306, 14429881243, 14519725086, 14608981878, 14697651657,
  14785734455, 14873230299, 14960139207, 15046461193, 15132196264, 15217344420, 15301905656, 15385879959, 15469267310, 15552067681,
  15634281037, 15715907334, 15796946519, 15877398532, 15957263304, 16036540755, 16115230797, 16193333333, 16270848254, 16347775443,
  16424114771, 16499866100, 16575029280, 16649604149, 16723590535, 16796988252, 16869797101, 16942016873, 17013647343, 17084688275,
  17155139416, 17225000501, 17294271249, 17362951364, 17431040535, 17498538433, 17565444713, 17631759012, 17697480950, 17762610127,
  17827146125, 17891088505, 17954436809, 18017190556, 18079349244, 18140912348, 18201879317, 18262249576, 18322022524, 18381197532,
  18439773942, 18497751068, 18555128191, 18611904560, 18668079390, 18723651858, 18778621104, 18832986226, 18886746279, 18939900272,
  18992447165, 19044385865, 19095715222, 19146434024, 19196540991, 19246034769, 19294913921, 19343176918, 19390822124, 19437847774,
  19484255236, 19530045858, 19575220973, 19619781894, 19663730275, 19707067919, 19749796070, 19791915953, 19833428751, 19874335654,
  19914637836, 19954336451, 19993432636, 20031927485, 20069822099, 20107117563, 20143814943, 20179915287, 20215419599, 20250328839,
  20284644002, 20318366118, 20351496093, 20384034786, 20415983148, 20447342085, 20478112512, 20508295464, 20537891763, 20566902184,
  20595327513, 20623168573, 20650426113, 20677100862, 20703193532, 20728704815, 20753635385, 20777985926, 20801757105, 20824949539,
  20847563826, 20869600575, 20891060377, 20911943866, 20932251592, 20951983994, 20971141553, 20989724731, 21007734515, 21025170872,
  21042034237, 21058325024, 21074043628, 21089190422, 21103765759, 21117769973, 21131203376, 21144066225, 21156358790, 21168081321,
  21179234046, 21189817171, 21199830881, 21209275303, 21218150578, 21226456826, 21234194142, 21241362601, 21247962216, 21253993015,
  21259455003, 21264348161, 21268672447, 21272427794, 21275614112, 21278231285, 21280279132, 21281757488, 21282666162, 21283004938,
  21282773574, 21281971800, 21280599831, 21278658278, 21276146694, 21273064690, 21269411762, 21265187377, 21260391062, 21255022223,
  21249080236, 21242565000, 21235475825, 21227811990, 21219572741, 21210757291, 21201364819, 21191394471, 21180845456, 21169716849,
  21158007688, 21145716975, 21132843777, 21119387019, 21105345586, 21090718432, 21075504360, 21059702467, 21043311581, 21026330374,
  21008757473, 20990591458, 20971830863, 20952474295, 20932520189, 20911966929, 20890812847, 20869056222, 20846695409, 20823728573,
  20800153823, 20775969206, 20751172907, 20725762953, 20699737002, 20673092960, 20645828592, 20617941461, 20589429292, 20560289476,
  20530519623, 20500116926, 20469078716, 20437402172, 20405084368, 20372122304, 20338512854, 20304252763, 20269338685, 20233767156,
  20197534588, 20160637276, 20123071350, 20084832937, 20045917866, 20006321803, 19966040246, 19925068508, 19883401710, 19841034767,
  19797962371, 19754178981, 19709678799, 19664455819, 19618503653, 19571815589, 19524384563, 19476203123, 19427263391, 19377557019,
  19327075131, 19275808289, 19223746343, 19170878380, 19117192603, 19062676176, 19007315035, 18951093606, 18893994456, 18835997767,
  18777079699, 18717777266, 18658088763, 18598012459, 18537546614, 18476751067, 18415653064, 18354158184, 18292264624, 18229966295,
  18167265622, 18104160746, 18040649787, 17976730844, 17912397610, 17847652536, 17782493661, 17716919004, 17650926563, 17584509792,
  17517662062, 17450390415, 17382701978, 17314576140, 17246006042, 17177008232, 17107575817, 17037711337, 16967436482, 16896715476,
  16825541174, 16753916069, 16681847588, 16609323526, 16536341454, 16462898902, 16388993393, 16314622407, 16239788499, 16164489120,
  16088716516, 16012468031, 15935746252, 15858548492, 15780882670, 15702735405, 15624087709, 15544947522, 15465311959, 15385271714,
  15304652483, 15223534549, 15141914898, 15059790473, 14977158177, 14894014868, 14810357361, 14726182426, 14641480886, 14556255324,
  14470502369, 14384218600, 14297400547, 14210044686, 14122141252, 14033692813, 13944695684, 13855146136, 13765040356, 13674368019,
  13583131680, 13491327370, 13398951030, 13305998547, 13212465741, 13118348364, 13023642096, 12928335618, 12832431398, 12735924893,
  12638811479, 12541086451, 12442745022, 12343870094, 12244530038, 12144543511, 12043920119, 11942639578, 11840696381, 11738100309,
  11634830268, 11530880458, 11426339989, 11321107661, 11215177288, 11108542585, 11001197108, 10893134294, 10784347458, 10674846889,
  10564608417, 10453624912, 10341889049, 10229411374, 10116166197, 10002145719, 9887360639, 9771784009, 9655465011, 9538356776,
  9420431037, 9301678778, 9182090709, 9061657321, 8940389712, 8818256958, 8695248764, 8571354575, 8446563497, 8320886826,
  8194290532, 8066762743, 7938291254, 7808897789, 7678553179, 7547192023, 7414854849, 7281515163, 7147135830, 7011742685,
  6875275545, 6737769809, 6599151055, 6459440457, 6318609194, 6176636413, 6033506172, 5889194163, 5743674872, 5596929365,
  5448933966, 5299664132, 5149096092, 4997197487, 4843964227, 4689340924, 4533295688, 4375794895, 4216802739, 4056280948,
  3894189657, 3730485218, 3565122103, 3398050860, 3229229917, 3058587270, 2886060963, 2711583788, 2535082019, 2356474730,
  2175673220, 1992578603, 1807084927, 1619060620, 1428364121, 1234832559, 1038275326, 838468468, 635138176, 427949091,
  216473584, 0]

private def c172_out : List Nat :=
[0, 158471431, 316351611, 473640480, 630337973, 786444022, 941958553, 1096881487, 1251212740, 1404952222,
  1558099838, 1710655487, 1862619060, 2013990443, 2164769513, 2314956141, 2464550189, 2613551511, 2761959950, 2909775360,
  3056997602, 3203626546, 3349662071, 3495104066, 3639952430, 3784207072, 3927867906, 4070934856, 4213407852, 4355286831,
  4496571738, 4637262525, 4777359149, 4916861575, 5055769774, 5194083724, 5331803409, 5468928819, 5605459949, 5741396800,
  5876739379, 6011487699, 6145641777, 6279201636, 6412167304, 6544538813, 6676316203, 6807499517, 6938088803, 7068084113,
  7197485503, 7326293034, 7454506770, 7582126780, 7709153135, 7835585910, 7961425184, 8086671040, 8211323562, 8335382839,
  8458848963, 8581722027, 8704002129, 8825689369, 8946783849, 9067285674, 9187194949, 9306511786, 9425236296, 9543368591,
  9660908785, 9777856994, 9894213335, 10009977927, 10125150890, 10239732345, 10353722413, 10467121218, 10579928883, 10692145532,
  10803771289, 10914806280, 11025250629, 11135104462, 11244367903, 11353041077, 11461124108, 11568617121, 11675520239, 11781833584,
  11887557278, 11992691442, 12097236196, 12201191658, 12304557945, 12407335173, 12509523456, 12611122905, 12712133631, 12812555742,
  12912389343, 13011634541, 13110291446, 13208360164, 13305840798, 13402733448, 13499038210, 13594755176, 13689884436, 13784426074,
  13878380174, 13971746815, 14064526071, 14156718012, 14248322703, 14339340203, 14429770566, 14519613842, 14608870074, 14697539300,
  14785621551, 14873116854, 14960025228, 15046346687, 15132081238, 15217228880, 15301789608, 15385763410, 15469150267, 15551950151,
  15634163026, 15715788848, 15796827565, 15877279117, 15957143434, 16036420437, 16115110037, 16193212137, 16270726629, 16347653395,
  16423992307, 16499743226, 16574906003, 16649480475, 16723466470, 16796863803, 16869672275, 16941891676, 17013521782, 17084562355,
  17155013145, 17224873885, 17294144294, 17362824077, 17430912921, 17498410499, 17565316465, 17631630457, 17697352093, 17762480975,
  17827016684, 17890958782, 17954306810, 18017060288, 18079218713, 18140781559, 18201748277, 18262118291, 18321891000, 18381065775,
  18439641959, 18497618864, 18554995773, 18611771934, 18667946562, 18723518834, 18778487890, 18832852828, 18886612703, 18939766524,
  18992313251, 19044251791, 19095580994, 19146299648, 19196406473, 19245900115, 19294779138, 19343042012, 19390687101, 19437712639,
  19484119995, 19529910517, 19575085538, 19619646371, 19663594670, 19706932237, 19749660316, 19791780133, 19833292871, 19874199720,
  19914501853, 19954200424, 19993296571, 20031791387, 20069685975, 20106981418, 20143678782, 20179779115, 20215283421, 20250192660,
  20284507828, 20318229954, 20351359944, 20383898658, 20415847046, 20447206014, 20477976477, 20508159470, 20537755815, 20566766287,
  20595191671, 20623032792, 20650290397, 20676965217, 20703057962, 20728569325, 20753499979, 20777850610, 20801621884, 20824814417,
  20847428808, 20869465666, 20890925582, 20911809188, 20932117036, 20951849564, 20971007254, 20989590568, 21007600492, 21025036994,
  21041900508, 21058191449, 21073910210, 21089057166, 21103632670, 21117637055, 21131070633, 21143933661, 21156226409, 21167949127,
  21179102043, 21189685364, 21199699274, 21209143900, 21218019383, 21226325843, 21234063375, 21241232054, 21247831893, 21253862920,
  21259325140, 21264218534, 21268543060, 21272298651, 21275485216, 21278102640, 21280150742, 21281629357, 21282538294, 21282877336,
  21282646242, 21281844742, 21280473050, 21278531778, 21276020478, 21272938762, 21269286126, 21265062036, 21260266019, 21254897482,
  21248955801, 21242440874, 21235352012, 21227688493, 21219449563, 21210634436, 21201242290, 21191272271, 21180723589, 21169595318,
  21157886497, 21145596126, 21132723274, 21119266865, 21105225784, 21090598985, 21075385272, 21059583741, 21043193220, 21026212381,
  21008639851, 20990474210, 20971713993, 20952357805, 20932404082, 20911851208, 20890697516, 20868941284, 20846580866, 20823614429,
  20800040080, 20775855867, 20751059976, 20725650432, 20699624894, 20672981268, 20645717319, 20617830609, 20589318865, 20560179476,
  20530410053, 20500007788, 20468970013, 20437293907, 20404976544, 20372014923, 20338405919, 20304146277, 20269232651, 20233661575,
  20197429463, 20160532610, 20122967146, 20084729198, 20045814594, 20006219001, 19965937915, 19924966652, 19883300331, 19840933867,
  19797861953, 19754079047, 19709579351, 19664356860, 19618405186, 19571717616, 19524287086, 19476106145, 19427166914, 19377461045,
  19326979663, 19275713329, 19223651893, 19170784443, 19117099181, 19062583271, 19007222649, 18951001742, 18893903116, 18835906953,
  18776989413, 18717687508, 18657999533, 18597923757, 18537458440, 18476663421, 18415565946, 18354071594, 18292178562, 18229880761,
  18167180616, 18104076268, 18040565837, 17976647422, 17912314716, 17847570170, 17782411823, 17716837694, 17650845781, 17584429538,
  17517582336, 17450311217, 17382623308, 17314497998, 17245928428, 17176931145, 17107499258, 17037635306, 16967360979, 16896640501,
  16825466727, 16753842150, 16681774197, 16609250663, 16536269119, 16462827095, 16388922114, 16314551656, 16239718276, 16164419425,
  16088647349, 16012399392, 15935678141, 15858480909, 15780815615, 15702668878, 15624021710, 15544882051, 15465247016, 15385207299,
  15304588596, 15223471190, 15141852067, 15059728170, 14977096401, 14893953620, 14810296641, 14726122234, 14641421222, 14556196188,
  14470443761, 14384160520, 14297342995, 14209987662, 14122084756, 14033636845, 13944640244, 13855091224, 13764985972, 13674314163,
  13583078352, 13491274570, 13398898758, 13305946803, 13212414525, 13118297676, 13023591936, 12928285986, 12832382294, 12735876317,
  12638763431, 12541038931, 12442698030, 12343823630, 12244484102, 12144498103, 12043875239, 11942595226, 11840652557, 11738057013,
  11634787500, 11530838218, 11426298277, 11321066477, 11215136632, 11108502457, 11001157508, 10893095222, 10784308914, 10674808873,
  10564570929, 10453587952, 10341852617, 10229375470, 10116130821, 10002110871, 9887326319, 9771750217, 9655431747, 9538324040,
  9420398829, 9301647098, 9182059557, 9061626697, 8940359616, 8818227390, 8695219724, 8571326063, 8446535513, 8320859370,
  8194263604, 8066736343, 7938265382, 7808872445, 7678528363, 7547167735, 7414831089, 7281491931, 7147113126, 7011720509,
  6875253897, 6737748689, 6599130463, 6459420393, 6318589658, 6176617405, 6033487692, 5889176211, 5743657448, 5596912469,
  5448917598, 5299648292, 5149080780, 4997182703, 4843949971, 4689327196, 4533282488, 4375782223, 4216790595, 4056269332,
  3894178569, 3730474658, 3565112071, 3398041356, 3229220941, 3058578822, 2886053043, 2711576396, 2535075155, 2356468394,
  2175667412, 1992573323, 1807080175, 1619056396, 1428360425, 1234829391, 1038272686, 838466356, 635136592, 427948035,
  216473056, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 531 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 401 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 95482317 96222490 1000000 tailC_130_1024 401 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 259583900033 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    259583900033 * 740173 ^ 80 ≤ 10 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 10 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 531, (runPrimalTours 531 130 1024 80 (gsInitList180 531)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 531) (b := 130) (epsP := 1024) (s_sub_b := 401) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 95482317) (bp := 96222490) (p := 740173) (q := 1000000)
    (D := 1000000000) (A := 259583900033) (B := 10) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 531 170 44000 4 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 361) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 531 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 360) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 531 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 359) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 531 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 359) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 531 172 44000 24 c171_out = c172_out := by
  have ha0 : runPrimalTours 531 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 531 172 44000 24 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 531 172 44000 t c171_out) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 531 172 44000 14 10 c171_out).trans
        ((congrArg (runPrimalTours 531 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 531 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 531 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 158471426 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 531 W14_D_FIN W14_EPS_172 (runCone 531 w14OuterCone c172_out) = 158471426 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 158471426 D24 (1124847 * 1124847) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 531 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 531 531 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 531 531 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 531, (gsSchedUQ24_180 531 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 531 w14OuterStages = (runPrimalTours 531 172 W14_EPS_172 24 (runPrimalTours 531 171 W14_EPS_172 3 (runPrimalTours 531 170 W14_EPS_172 4 (runPrimalTours 531 130 W14_EPS_PRE 80 (gsInitList180 531))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 531 w14OuterStages = (runPrimalTours 531 172 44000 24 (runPrimalTours 531 171 44000 3 (runPrimalTours 531 170 44000 4 (runPrimalTours 531 130 1024 80 (gsInitList180 531))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 531, (runPrimalTours 531 170 44000 4 (runPrimalTours 531 130 1024 80 (gsInitList180 531))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h_stage0_le r hr
  have h2 : ∀ r ≤ 531, (runPrimalTours 531 171 44000 3 (runPrimalTours 531 170 44000 4 (runPrimalTours 531 130 1024 80 (gsInitList180 531)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 531 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 531) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 531) (le_refl 531)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 531) (le_refl 531)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 158471426 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 531 W14_D_FIN W14_EPS_172
            (runCone 531 w14OuterCone (gsSchedUQ24_180 531 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 531 W14_D_FIN W14_EPS_172 (runCone 531 w14OuterCone c172_out) := hmono_n
      _ = 158471426 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((158471426 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1124847 * 1124847 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
