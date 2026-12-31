import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 655` Hermite Multiplier (`gamma = 3323642 / 10000 = 332.364200`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x10 -> 171x2 -> 172x16` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `194824739` (`gamma_exact = 332.363643 <= 332.364200`).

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
def W14_GAMMA_NUM : Nat := 3323642
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 10 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 16 W14_EPS_172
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
[0, 1651930752, 3298809728, 4940636928, 6577412352, 8209136000, 9835807872, 11457427968, 13073996288, 14685512832,
  16291977600, 17893390592, 19489751808, 21081061248, 22667318912, 24248524800, 25824678912, 27395781248, 28961831808, 30522830592,
  32078777600, 33629672832, 35175516288, 36716307968, 38252047872, 39782736000, 41308372352, 42828956928, 44344489728, 45854970752,
  47360400000, 48860777472, 50356103168, 51846377088, 53331599232, 54811769600, 56286888192, 57756955008, 59221970048, 60681933312,
  62136844800, 63586704512, 65031512448, 66471268608, 67905972992, 69335625600, 70760226432, 72179775488, 73594272768, 75003718272,
  76408112000, 77807453952, 79201744128, 80590982528, 81975169152, 83354304000, 84728387072, 86097418368, 87461397888, 88820325632,
  90174201600, 91523025792, 92866798208, 94205518848, 95539187712, 96867804800, 98191370112, 99509883648, 100823345408, 102131755392,
  103435113600, 104733420032, 106026674688, 107314877568, 108598028672, 109876128000, 111149175552, 112417171328, 113680115328, 114938007552,
  116190848000, 117438636672, 118681373568, 119919058688, 121151692032, 122379273600, 123601803392, 124819281408, 126031707648, 127239082112,
  128441404800, 129638675712, 130830894848, 132018062208, 133200177792, 134377241600, 135549253632, 136716213888, 137878122368, 139034979072,
  140186784000, 141333537152, 142475238528, 143611888128, 144743485952, 145870032000, 146991526272, 148107968768, 149219359488, 150325698432,
  151426985600, 152523220992, 153614404608, 154700536448, 155781616512, 156857644800, 157928621312, 158994546048, 160055419008, 161111240192,
  162162009600, 163207727232, 164248393088, 165284007168, 166314569472, 167340080000, 168360538752, 169375945728, 170386300928, 171391604352,
  172391856000, 173387055872, 174377203968, 175362300288, 176342344832, 177317337600, 178287278592, 179252167808, 180212005248, 181166790912,
  182116524800, 183061206912, 184000837248, 184935415808, 185864942592, 186789417600, 187708840832, 188623212288, 189532531968, 190436799872,
  191336016000, 192230180352, 193119292928, 194003353728, 194882362752, 195756320000, 196625225472, 197489079168, 198347881088, 199201631232,
  200050329600, 200893976192, 201732571008, 202566114048, 203394605312, 204218044800, 205036432512, 205849768448, 206658052608, 207461284992,
  208259465600, 209052594432, 209840671488, 210623696768, 211401670272, 212174592000, 212942461952, 213705280128, 214463046528, 215215761152,
  215963424000, 216706035072, 217443594368, 218176101888, 218903557632, 219625961600, 220343313792, 221055614208, 221762862848, 222465059712,
  223162204800, 223854298112, 224541339648, 225223329408, 225900267392, 226572153600, 227238988032, 227900770688, 228557501568, 229209180672,
  229855808000, 230497383552, 231133907328, 231765379328, 232391799552, 233013168000, 233629484672, 234240749568, 234846962688, 235448124032,
  236044233600, 236635291392, 237221297408, 237802251648, 238378154112, 238949004800, 239514803712, 240075550848, 240631246208, 241181889792,
  241727481600, 242268021632, 242803509888, 243333946368, 243859331072, 244379664000, 244894945152, 245405174528, 245910352128, 246410477952,
  246905552000, 247395574272, 247880544768, 248360463488, 248835330432, 249305145600, 249769908992, 250229620608, 250684280448, 251133888512,
  251578444800, 252017949312, 252452402048, 252881803008, 253306152192, 253725449600, 254139695232, 254548889088, 254953031168, 255352121472,
  255746160000, 256135146752, 256519081728, 256897964928, 257271796352, 257640576000, 258004303872, 258362979968, 258716604288, 259065176832,
  259408697600, 259747166592, 260080583808, 260408949248, 260732262912, 261050524800, 261363734912, 261671893248, 261974999808, 262273054592,
  262566057600, 262854008832, 263136908288, 263414755968, 263687551872, 263955296000, 264217988352, 264475628928, 264728217728, 264975754752,
  265218240000, 265455673472, 265688055168, 265915385088, 266137663232, 266354889600, 266567064192, 266774187008, 266976258048, 267173277312,
  267365244800, 267552160512, 267734024448, 267910836608, 268082596992, 268249305600, 268410962432, 268567567488, 268719120768, 268865622272,
  269007072000, 269143469952, 269274816128, 269401110528, 269522353152, 269638544000, 269749683072, 269855770368, 269956805888, 270052789632,
  270143721600, 270229601792, 270310430208, 270386206848, 270456931712, 270522604800, 270583226112, 270638795648, 270689313408, 270734779392,
  270775193600, 270810556032, 270840866688, 270866125568, 270886332672, 270901488000, 270911591552, 270916643328, 270916643328, 270911591552,
  270901488000, 270886332672, 270866125568, 270840866688, 270810556032, 270775193600, 270734779392, 270689313408, 270638795648, 270583226112,
  270522604800, 270456931712, 270386206848, 270310430208, 270229601792, 270143721600, 270052789632, 269956805888, 269855770368, 269749683072,
  269638544000, 269522353152, 269401110528, 269274816128, 269143469952, 269007072000, 268865622272, 268719120768, 268567567488, 268410962432,
  268249305600, 268082596992, 267910836608, 267734024448, 267552160512, 267365244800, 267173277312, 266976258048, 266774187008, 266567064192,
  266354889600, 266137663232, 265915385088, 265688055168, 265455673472, 265218240000, 264975754752, 264728217728, 264475628928, 264217988352,
  263955296000, 263687551872, 263414755968, 263136908288, 262854008832, 262566057600, 262273054592, 261974999808, 261671893248, 261363734912,
  261050524800, 260732262912, 260408949248, 260080583808, 259747166592, 259408697600, 259065176832, 258716604288, 258362979968, 258004303872,
  257640576000, 257271796352, 256897964928, 256519081728, 256135146752, 255746160000, 255352121472, 254953031168, 254548889088, 254139695232,
  253725449600, 253306152192, 252881803008, 252452402048, 252017949312, 251578444800, 251133888512, 250684280448, 250229620608, 249769908992,
  249305145600, 248835330432, 248360463488, 247880544768, 247395574272, 246905552000, 246410477952, 245910352128, 245405174528, 244894945152,
  244379664000, 243859331072, 243333946368, 242803509888, 242268021632, 241727481600, 241181889792, 240631246208, 240075550848, 239514803712,
  238949004800, 238378154112, 237802251648, 237221297408, 236635291392, 236044233600, 235448124032, 234846962688, 234240749568, 233629484672,
  233013168000, 232391799552, 231765379328, 231133907328, 230497383552, 229855808000, 229209180672, 228557501568, 227900770688, 227238988032,
  226572153600, 225900267392, 225223329408, 224541339648, 223854298112, 223162204800, 222465059712, 221762862848, 221055614208, 220343313792,
  219625961600, 218903557632, 218176101888, 217443594368, 216706035072, 215963424000, 215215761152, 214463046528, 213705280128, 212942461952,
  212174592000, 211401670272, 210623696768, 209840671488, 209052594432, 208259465600, 207461284992, 206658052608, 205849768448, 205036432512,
  204218044800, 203394605312, 202566114048, 201732571008, 200893976192, 200050329600, 199201631232, 198347881088, 197489079168, 196625225472,
  195756320000, 194882362752, 194003353728, 193119292928, 192230180352, 191336016000, 190436799872, 189532531968, 188623212288, 187708840832,
  186789417600, 185864942592, 184935415808, 184000837248, 183061206912, 182116524800, 181166790912, 180212005248, 179252167808, 178287278592,
  177317337600, 176342344832, 175362300288, 174377203968, 173387055872, 172391856000, 171391604352, 170386300928, 169375945728, 168360538752,
  167340080000, 166314569472, 165284007168, 164248393088, 163207727232, 162162009600, 161111240192, 160055419008, 158994546048, 157928621312,
  156857644800, 155781616512, 154700536448, 153614404608, 152523220992, 151426985600, 150325698432, 149219359488, 148107968768, 146991526272,
  145870032000, 144743485952, 143611888128, 142475238528, 141333537152, 140186784000, 139034979072, 137878122368, 136716213888, 135549253632,
  134377241600, 133200177792, 132018062208, 130830894848, 129638675712, 128441404800, 127239082112, 126031707648, 124819281408, 123601803392,
  122379273600, 121151692032, 119919058688, 118681373568, 117438636672, 116190848000, 114938007552, 113680115328, 112417171328, 111149175552,
  109876128000, 108598028672, 107314877568, 106026674688, 104733420032, 103435113600, 102131755392, 100823345408, 99509883648, 98191370112,
  96867804800, 95539187712, 94205518848, 92866798208, 91523025792, 90174201600, 88820325632, 87461397888, 86097418368, 84728387072,
  83354304000, 81975169152, 80590982528, 79201744128, 77807453952, 76408112000, 75003718272, 73594272768, 72179775488, 70760226432,
  69335625600, 67905972992, 66471268608, 65031512448, 63586704512, 62136844800, 60681933312, 59221970048, 57756955008, 56286888192,
  54811769600, 53331599232, 51846377088, 50356103168, 48860777472, 47360400000, 45854970752, 44344489728, 42828956928, 41308372352,
  39782736000, 38252047872, 36716307968, 35175516288, 33629672832, 32078777600, 30522830592, 28961831808, 27395781248, 25824678912,
  24248524800, 22667318912, 21081061248, 19489751808, 17893390592, 16291977600, 14685512832, 13073996288, 11457427968, 9835807872,
  8209136000, 6577412352, 4940636928, 3298809728, 1651930752, 0]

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
[0, 236149055, 471578628, 706288721, 940279335, 1173550471, 1406102131, 1637934316, 1869047027, 2099440265,
  2329114032, 2558068328, 2786303154, 3013818511, 3240614399, 3466690818, 3692047769, 3916685252, 4140603267, 4363801813,
  4586280890, 4808040497, 5029080634, 5249401300, 5469002493, 5687884212, 5906046456, 6123489224, 6340212513, 6556216322,
  6771500648, 6986065490, 7199910845, 7413036710, 7625443084, 7837129963, 8048097345, 8258345227, 8467873606, 8676682478,
  8884771841, 9092141692, 9298792027, 9504722844, 9709934139, 9914425908, 10118198149, 10321250858, 10523584032, 10725197667,
  10926091760, 11126266309, 11325721310, 11524456760, 11722472656, 11919768995, 12116345774, 12312202991, 12507340643, 12701758728,
  12895457243, 13088436186, 13280695556, 13472235350, 13663055567, 13853156206, 14042537265, 14231198743, 14419140640, 14606362955,
  14792865688, 14978648838, 15163712406, 15348056392, 15531680796, 15714585620, 15896770865, 16078236532, 16258982623, 16439009140,
  16618316085, 16796903461, 16974771271, 17151919517, 17328348203, 17504057333, 17679046911, 17853316941, 18026867427, 18199698374,
  18371809788, 18543201673, 18713874035, 18883826880, 19053060214, 19221574043, 19389368374, 19556443213, 19722798568, 19888434445,
  20053350852, 20217547796, 20381025285, 20543783326, 20705821927, 20867141096, 21027740842, 21187621172, 21346782094, 21505223617,
  21662945748, 21819948496, 21976231868, 22131795872, 22286640516, 22440765808, 22594171755, 22746858364, 22898825642, 23050073596,
  23200602232, 23350411555, 23499501571, 23647872285, 23795523702, 23942455825, 24088668657, 24234162201, 24378936458, 24522991429,
  24666327114, 24808943513, 24950840623, 25092018440, 25232476961, 25372216179, 25511236088, 25649536679, 25787117941, 25923979863,
  26060122431, 26195545630, 26330249443, 26464233853, 26597498841, 26730044388, 26861870473, 26992977076, 27123364175, 27253031748,
  27381979773, 27510208228, 27637717090, 27764506337, 27890575947, 28015925897, 28140556165, 28264466730, 28387657570, 28510128665,
  28631879996, 28752911542, 28873223285, 28992815208, 29111687293, 29229839524, 29347271887, 29463984367, 29579976951, 29695249628,
  29809802387, 29923635218, 30036748113, 30149141065, 30260814068, 30371767118, 30482000212, 30591513348, 30700306525, 30808379745,
  30915733011, 31022366326, 31128279696, 31233473128, 31337946631, 31441700215, 31544733892, 31647047675, 31748641578, 31849515618,
  31949669812, 32049104180, 32147818742, 32245813520, 32343088537, 32439643817, 32535479387, 32630595273, 32724991504, 32818668109,
  32911625119, 33003862565, 33095380480, 33186178898, 33276257853, 33365617380, 33454257516, 33542178297, 33629379761, 33715861946,
  33801624890, 33886668632, 33970993212, 34054598670, 34137485045, 34219652377, 34301100706, 34381830072, 34461840515, 34541132074,
  34619704788, 34697558695, 34774693833, 34851110239, 34926807949, 35001786999, 35076047423, 35149589253, 35222412521, 35294517258,
  35365903491, 35436571247, 35506520551, 35575751424, 35644263888, 35712057959, 35779133653, 35845490982, 35911129955, 35976050579,
  36040252855, 36103736783, 36166502358, 36228549571, 36289878408, 36350488852, 36410380880, 36469554465, 36528009573, 36585746165,
  36642764197, 36699063618, 36754644369, 36809506386, 36863649597, 36917073922, 36969779273, 37021765552, 37073032654, 37123580462,
  37173408850, 37222517681, 37270906806, 37318576063, 37365525278, 37411754262, 37457262812, 37502050706, 37546117707, 37589463594,
  37632088166, 37673991237, 37715172640, 37755632222, 37795369846, 37834385396, 37872678767, 37910249868, 37947098623, 37983224970,
  38018628860, 38053310258, 38087269142, 38120505501, 38153019338, 38184810667, 38215879512, 38246225910, 38275849907, 38304751560,
  38332930936, 38360388110, 38387123167, 38413136201, 38438427314, 38462996616, 38486844225, 38509970265, 38532374868, 38554058172,
  38575020322, 38595261469, 38614781768, 38633581380, 38651660471, 38669019211, 38685657774, 38701576339, 38716775086, 38731254206,
  38745013900, 38758054372, 38770375827, 38781978470, 38792862507, 38803028144, 38812475587, 38821205042, 38829216718, 38836510823,
  38843087562, 38848947140, 38854089757, 38858515611, 38862224896, 38865217804, 38867494523, 38869055235, 38869900118, 38870029346,
  38869443087, 38868141503, 38866124750, 38863392978, 38859946333, 38855784954, 38850908973, 38845318511, 38839013683, 38831994592,
  38824261333, 38815813992, 38806652643, 38796777349, 38786188161, 38774885119, 38762868251, 38750137571, 38736693080, 38722534766,
  38707662603, 38692076549, 38675776546, 38658762519, 38641034377, 38622592011, 38603435294, 38583564080, 38562978204, 38541677479,
  38519661698, 38496930632, 38473484029, 38449321614, 38424443087, 38398848123, 38372536369, 38345507445, 38317760944, 38289296427,
  38260113427, 38230211443, 38199589941, 38168248352, 38136186070, 38103402450, 38069896808, 38035668417, 38000716505, 37965040256,
  37928638804, 37891511232, 37853656569, 37815073787, 37775761796, 37735719443, 37694945505, 37653438687, 37611197614, 37568220826,
  37524506773, 37480053803, 37434860155, 37388923948, 37342243165, 37294815636, 37246639017, 37197710753, 37148032968, 37097607829,
  37046437384, 36994523519, 36941868168, 36888473226, 36834341272, 36779473524, 36723871809, 36667537916, 36610473597, 36552680567,
  36494160503, 36434915046, 36374945798, 36314254278, 36252842015, 36190710499, 36127861182, 36064295479, 36000014767, 35935020337,
  35869313489, 35802895487, 35735767554, 35667930876, 35599386550, 35530135684, 35460179347, 35389518569, 35318154341, 35246087613,
  35173319295, 35099850258, 35025681278, 34950813145, 34875246608, 34798982374, 34722021109, 34644363437, 34566010614, 34486964414,
  34407225202, 34326793413, 34245669323, 34163853165, 34081345244, 33998145701, 33914254631, 33829672815, 33744400247, 33658436876,
  33571782603, 33484437278, 33396400704, 33307672634, 33218252901, 33128141153, 33037336988, 32945839949, 32853649665, 32760765569,
  32667187039, 32572913541, 32477944336, 32382279071, 32285917034, 32188857303, 32091098891, 31992640749, 31893481763, 31793620913,
  31693056948, 31591788549, 31489814325, 31387132812, 31283742645, 31179642208, 31074829805, 30969303661, 30863062180, 30756103556,
  30648425492, 30540026022, 30430902990, 30321053973, 30210476765, 30099168713, 29987127458, 29874350087, 29760833872, 29646575884,
  29531573058, 29415822228, 29299320068, 29182063079, 29064047646, 28945269999, 28825726208, 28705412192, 28584323651, 28462456289,
  28339805416, 28216366134, 28092133324, 27967101632, 27841265451, 27714618912, 27587155855, 27458869819, 27329754011, 27199801374,
  27069004352, 26937354971, 26804844802, 26671464917, 26537205835, 26402057469, 26266009049, 26129049078, 25991165138, 25852343823,
  25712570582, 25571829518, 25430103145, 25287372022, 25143614305, 24998805083, 24852914660, 24706548588, 24559714791, 24412399888,
  24264584896, 24116277756, 23967475588, 23818269086, 23668483951, 23518200468, 23367415626, 23216126371, 23064329609, 22912022201,
  22759200966, 22605862677, 22451998159, 22297610000, 22142694832, 21987249237, 21831269749, 21674752847, 21517688769, 21360080088,
  21201923123, 21043214148, 20883949355, 20724118422, 20563723908, 20402761849, 20241228189, 20079118820, 19916429567, 19753156186,
  19589294362, 19424832780, 19259773913, 19094113223, 18927846092, 18760967819, 18593473622, 18425446409, 18256954557, 18087816727,
  17918042532, 17747611693, 17576518710, 17404773370, 17232354585, 17059256561, 16885568415, 16711188955, 16536112000, 16360331274,
  16183840340, 16006632642, 15828701502, 15650057218, 15470675628, 15290549610, 15109671847, 14928052895, 14745667074, 14562506593,
  14378582161, 14193866840, 14008409823, 13822164251, 13635101868, 13447213669, 13258490377, 13068922495, 12878521133, 12687255379,
  12495114953, 12302089313, 12108167580, 11913361064, 11717635752, 11520979788, 11323380983, 11124861079, 10925390925, 10724905139,
  10523444270, 10320981844, 10117480747, 9912966839, 9707379958, 9500755530, 9293019158, 9084192044, 8874245396, 8663158391,
  8450915120, 8237491309, 8022861480, 7807006737, 7589903445, 7371527104, 7151853990, 6930851793, 6708516475, 6484792706,
  6259648657, 6033050770, 5804963311, 5575348085, 5344165312, 5111371438, 4876921037, 4640764770, 4402861190, 4163138435,
  3921534705, 3677982972, 3432409715, 3184734244, 2934868133, 2682712821, 2428162748, 2171086819, 1911344070, 1648772397,
  1383182216, 1114351005, 842007104, 565818734, 285365430, 0]

private def eVec130 : List Nat :=
[0, 6522894, 13032408, 19528413, 26010781, 32479386, 38934100, 45374797, 51801352, 58213640,
  64611536, 70994917, 77363659, 83717641, 90056739, 96380833, 102689802, 108983525, 115261884, 121524758,
  127772031, 134003583, 140219298, 146419060, 152602752, 158770260, 164921467, 171056262, 177174529, 183276157,
  189361032, 195429044, 201480081, 207514034, 213530792, 219530246, 225512289, 231476812, 237423708, 243352870,
  249264194, 255157573, 261032902, 266890079, 272729000, 278549562, 284351662, 290135201, 295900077, 301646189,
  307373440, 313081729, 318770959, 324441033, 330091853, 335723324, 341335350, 346927836, 352500689, 358053814,
  363587120, 369100514, 374593904, 380067200, 385520311, 390953149, 396365624, 401757648, 407129135, 412479997,
  417810148, 423119502, 428407976, 433675485, 438921945, 444147275, 449351391, 454534213, 459695660, 464835652,
  469954110, 475050956, 480126110, 485179497, 490211039, 495220660, 500208286, 505173842, 510117254, 515038449,
  519937355, 524813899, 529668011, 534499621, 539308657, 544095052, 548858738, 553599646, 558317709, 563012861,
  567685037, 572334172, 576960200, 581563060, 586142687, 590699020, 595231998, 599741558, 604227641, 608690188,
  613129140, 617544438, 621936025, 626303845, 630647840, 634967957, 639264139, 643536334, 647784486, 652008545,
  656208457, 660384171, 664535637, 668662804, 672765623, 676844046, 680898023, 684927508, 688932455, 692912816,
  696868546, 700799602, 704705938, 708587511, 712444278, 716276197, 720083228, 723865328, 727622457, 731354577,
  735061648, 738743632, 742400491, 746032189, 749638689, 753219956, 756775954, 760306650, 763812010, 767292001,
  770746590, 774175747, 777579440, 780957640, 784310316, 787637440, 790938984, 794214920, 797465222, 800689863,
  803888819, 807062064, 810209575, 813331328, 816427300, 819497471, 822541818, 825560320, 828552959, 831519715,
  834460569, 837375504, 840264502, 843127548, 845964625, 848775718, 851560814, 854319897, 857052957, 859759979,
  862440952, 865095866, 867724709, 870327474, 872904149, 875454728, 877979203, 880477566, 882949811, 885395933,
  887815927, 890209788, 892577512, 894919098, 897234541, 899523841, 901786997, 904024007, 906234873, 908419595,
  910578174, 912710613, 914816914, 916897081, 918951117, 920979027, 922980817, 924956492, 926906058, 928829523,
  930726894, 932598180, 934443388, 936262530, 938055613, 939822650, 941563652, 943278629, 944967595, 946630562,
  948267543, 949878554, 951463607, 953022719, 954555905, 956063182, 957544565, 959000073, 960429723, 961833534,
  963211525, 964563714, 965890123, 967190771, 968465680, 969714871, 970938366, 972136188, 973308359, 974454904,
  975575846, 976671210, 977741020, 978785303, 979804085, 980797391, 981765248, 982707685, 983624728, 984516407,
  985382749, 986223785, 987039543, 987830054, 988595349, 989335458, 990050412, 990740244, 991404986, 992044670,
  992659330, 993248999, 993813710, 994353499, 994868400, 995358447, 995823677, 996264125, 996679828, 997070822,
  997437146, 997778839, 998095940, 998388491, 998656532, 998900105, 999119255, 999314024, 999484458, 999630601,
  999752500, 999850202, 999923755, 999973206, 999998604, 1000000000, 999977443, 999930985, 999860676, 999766570,
  999648719, 999507176, 999341995, 999153232, 998940940, 998705176, 998445996, 998163456, 997857614, 997528528,
  997176255, 996800855, 996402387, 995980910, 995536484, 995069170, 994579029, 994066122, 993530510, 992972257,
  992391425, 991788076, 991162274, 990514082, 989843565, 989150787, 988435812, 987698706, 986939534, 986158361,
  985355253, 984530277, 983683499, 982814985, 981924804, 981013021, 980079705, 979124924, 978148745, 977151236,
  976132466, 975092503, 974031418, 972949277, 971846151, 970722110, 969577221, 968411557, 967225185, 966018177,
  964790603, 963542532, 962274036, 960985184, 959676049, 958346700, 956997208, 955627645, 954238082, 952828590,
  951399240, 949950104, 948481253, 946992759, 945484694, 943957129, 942410135, 940843785, 939258151, 937653304,
  936029317, 934386261, 932724208, 931043231, 929343401, 927624790, 925887470, 924131514, 922356994, 920563981,
  918752547, 916922765, 915074706, 913208443, 911324047, 909421590, 907501145, 905562782, 903606575, 901632594,
  899640911, 897631598, 895604727, 893560369, 891498595, 889419478, 887323087, 885209496, 883078774, 880930993,
  878766224, 876584538, 874386006, 872170698, 869938686, 867690039, 865424829, 863143126, 860845056, 858530746,
  856200320, 853853903, 851491617, 849113585, 846719927, 844310765, 841886216, 839446400, 836991434, 834521434,
  832036516, 829536795, 827022385, 824493398, 821949948, 819392144, 816820098, 814233919, 811633716, 809019596,
  806391667, 803750035, 801094806, 798426083, 795743971, 793048573, 790339990, 787618325, 784883678, 782136149,
  779375837, 776602840, 773817255, 771019181, 768208712, 765385944, 762550972, 759703890, 756844790, 753973765,
  751090908, 748196308, 745290056, 742372243, 739442956, 736502284, 733550315, 730587135, 727612831, 724627489,
  721631193, 718624027, 715606075, 712577421, 709538146, 706488332, 703428060, 700357411, 697276465, 694185300,
  691083995, 687972628, 684851278, 681720020, 678578930, 675428085, 672267559, 669097427, 665917762, 662728639,
  659530130, 656322306, 653105240, 649879003, 646643665, 643399297, 640145967, 636883745, 633612699, 630332897,
  627044407, 623747294, 620441626, 617127469, 613804887, 610473945, 607134708, 603787240, 600431603, 597067861,
  593696076, 590316311, 586928625, 583533080, 580129738, 576718656, 573299897, 569873517, 566439576, 562998132,
  559549243, 556092966, 552629357, 549158474, 545680373, 542195107, 538702734, 535203307, 531696881, 528183510,
  524663246, 521136144, 517602255, 514061632, 510514327, 506960390, 503399874, 499832829, 496259304, 492679350,
  489093017, 485500352, 481901406, 478296226, 474684860, 471067356, 467443761, 463820166, 460196571, 456572976,
  452949381, 449325786, 445702191, 442078596, 438455001, 434831406, 431207811, 427584216, 423960621, 420337026,
  416713431, 413089836, 409466241, 405842646, 402219051, 398595456, 394971861, 391348266, 387724671, 384101076,
  380477481, 376853886, 373230291, 369606696, 365983101, 362359506, 358735911, 355112316, 351488721, 347865126,
  344241531, 340617936, 336994341, 333370746, 329747151, 326123556, 322499961, 318876366, 315252771, 311629176,
  308005581, 304381986, 300758391, 297134796, 293511201, 289887606, 286264011, 282640416, 279016821, 275393226,
  271769631, 268146036, 264522441, 260898846, 257275251, 253651656, 250028061, 246404466, 242780871, 239157276,
  235533681, 231910086, 228286491, 224662896, 221039301, 217415706, 213792111, 210168516, 206544921, 202921326,
  199297731, 195674136, 192050541, 188426946, 184803351, 181179756, 177556161, 173932566, 170308971, 166685376,
  163061781, 159438186, 155814591, 152190996, 148567401, 144943806, 141320211, 137696616, 134073021, 130449426,
  126825831, 123202236, 119578641, 115955046, 112331451, 108707856, 105084261, 101460666, 97837071, 94213476,
  90589881, 86966286, 83342691, 79719096, 76095501, 72471906, 68848311, 65224716, 61601121, 57977526,
  54353931, 50730336, 47106741, 43483146, 39859551, 36235956, 32612361, 28988766, 25365171, 21741576,
  18117980, 14494384, 10870788, 7247192, 3623596, 0]

private def u130 : List Nat :=
[0, 236149056, 471578629, 706288722, 940279336, 1173550472, 1406102132, 1637934318, 1869047029, 2099440267,
  2329114034, 2558068330, 2786303156, 3013818513, 3240614402, 3466690821, 3692047772, 3916685255, 4140603270, 4363801816,
  4586280893, 4808040501, 5029080638, 5249401304, 5469002497, 5687884216, 5906046460, 6123489228, 6340212518, 6556216327,
  6771500653, 6986065495, 7199910850, 7413036715, 7625443089, 7837129969, 8048097351, 8258345233, 8467873612, 8676682484,
  8884771847, 9092141698, 9298792034, 9504722851, 9709934146, 9914425915, 10118198156, 10321250865, 10523584039, 10725197674,
  10926091768, 11126266317, 11325721318, 11524456768, 11722472664, 11919769003, 12116345782, 12312202999, 12507340652, 12701758737,
  12895457252, 13088436195, 13280695565, 13472235359, 13663055576, 13853156215, 14042537275, 14231198753, 14419140650, 14606362965,
  14792865698, 14978648848, 15163712416, 15348056402, 15531680807, 15714585631, 15896770876, 16078236543, 16258982634, 16439009151,
  16618316096, 16796903472, 16974771283, 17151919529, 17328348215, 17504057345, 17679046923, 17853316953, 18026867439, 18199698386,
  18371809800, 18543201686, 18713874048, 18883826893, 19053060227, 19221574056, 19389368387, 19556443226, 19722798581, 19888434458,
  20053350866, 20217547810, 20381025299, 20543783340, 20705821941, 20867141110, 21027740856, 21187621186, 21346782108, 21505223631,
  21662945763, 21819948511, 21976231883, 22131795887, 22286640531, 22440765823, 22594171770, 22746858379, 22898825657, 23050073611,
  23200602248, 23350411571, 23499501587, 23647872301, 23795523718, 23942455841, 24088668673, 24234162217, 24378936474, 24522991445,
  24666327131, 24808943530, 24950840640, 25092018457, 25232476978, 25372216196, 25511236105, 25649536696, 25787117958, 25923979880,
  26060122448, 26195545647, 26330249461, 26464233871, 26597498859, 26730044406, 26861870491, 26992977094, 27123364193, 27253031766,
  27381979791, 27510208246, 27637717108, 27764506355, 27890575966, 28015925916, 28140556184, 28264466749, 28387657589, 28510128684,
  28631880015, 28752911561, 28873223304, 28992815227, 29111687312, 29229839543, 29347271906, 29463984386, 29579976971, 29695249648,
  29809802407, 29923635238, 30036748133, 30149141085, 30260814088, 30371767138, 30482000232, 30591513368, 30700306545, 30808379765,
  30915733031, 31022366346, 31128279716, 31233473149, 31337946652, 31441700236, 31544733913, 31647047696, 31748641599, 31849515639,
  31949669833, 32049104201, 32147818763, 32245813541, 32343088558, 32439643838, 32535479408, 32630595294, 32724991525, 32818668130,
  32911625140, 33003862586, 33095380502, 33186178920, 33276257875, 33365617402, 33454257538, 33542178319, 33629379783, 33715861968,
  33801624912, 33886668654, 33970993234, 34054598692, 34137485067, 34219652399, 34301100728, 34381830094, 34461840537, 34541132096,
  34619704810, 34697558717, 34774693855, 34851110261, 34926807971, 35001787021, 35076047446, 35149589276, 35222412544, 35294517281,
  35365903514, 35436571270, 35506520574, 35575751447, 35644263911, 35712057982, 35779133676, 35845491005, 35911129978, 35976050602,
  36040252878, 36103736806, 36166502381, 36228549594, 36289878431, 36350488875, 36410380903, 36469554488, 36528009596, 36585746188,
  36642764220, 36699063641, 36754644392, 36809506409, 36863649620, 36917073945, 36969779296, 37021765575, 37073032677, 37123580485,
  37173408873, 37222517704, 37270906829, 37318576086, 37365525301, 37411754285, 37457262835, 37502050729, 37546117730, 37589463617,
  37632088189, 37673991260, 37715172663, 37755632245, 37795369869, 37834385419, 37872678790, 37910249891, 37947098646, 37983224993,
  38018628883, 38053310281, 38087269165, 38120505524, 38153019361, 38184810690, 38215879535, 38246225933, 38275849930, 38304751583,
  38332930959, 38360388133, 38387123190, 38413136224, 38438427337, 38462996639, 38486844248, 38509970288, 38532374891, 38554058195,
  38575020345, 38595261492, 38614781791, 38633581403, 38651660494, 38669019234, 38685657797, 38701576362, 38716775109, 38731254229,
  38745013923, 38758054395, 38770375850, 38781978493, 38792862530, 38803028167, 38812475610, 38821205065, 38829216741, 38836510846,
  38843087585, 38848947163, 38854089780, 38858515634, 38862224919, 38865217827, 38867494546, 38869055258, 38869900141, 38870029369,
  38869443110, 38868141526, 38866124773, 38863393001, 38859946356, 38855784977, 38850908996, 38845318534, 38839013706, 38831994615,
  38824261356, 38815814015, 38806652666, 38796777372, 38786188184, 38774885142, 38762868274, 38750137593, 38736693102, 38722534788,
  38707662625, 38692076571, 38675776568, 38658762541, 38641034399, 38622592033, 38603435316, 38583564102, 38562978226, 38541677501,
  38519661720, 38496930654, 38473484051, 38449321636, 38424443109, 38398848145, 38372536391, 38345507467, 38317760966, 38289296449,
  38260113449, 38230211465, 38199589963, 38168248374, 38136186091, 38103402471, 38069896829, 38035668438, 38000716526, 37965040277,
  37928638825, 37891511253, 37853656590, 37815073808, 37775761817, 37735719464, 37694945526, 37653438708, 37611197635, 37568220847,
  37524506794, 37480053824, 37434860176, 37388923969, 37342243186, 37294815656, 37246639037, 37197710773, 37148032988, 37097607849,
  37046437404, 36994523539, 36941868188, 36888473246, 36834341292, 36779473544, 36723871829, 36667537936, 36610473617, 36552680587,
  36494160523, 36434915066, 36374945818, 36314254297, 36252842034, 36190710518, 36127861201, 36064295498, 36000014786, 35935020356,
  35869313508, 35802895506, 35735767573, 35667930895, 35599386569, 35530135703, 35460179366, 35389518588, 35318154360, 35246087631,
  35173319313, 35099850276, 35025681296, 34950813163, 34875246626, 34798982392, 34722021127, 34644363455, 34566010632, 34486964432,
  34407225220, 34326793431, 34245669341, 34163853183, 34081345262, 33998145718, 33914254648, 33829672832, 33744400264, 33658436893,
  33571782620, 33484437295, 33396400721, 33307672651, 33218252918, 33128141170, 33037337005, 32945839966, 32853649682, 32760765585,
  32667187055, 32572913557, 32477944352, 32382279087, 32285917050, 32188857319, 32091098907, 31992640765, 31893481779, 31793620929,
  31693056964, 31591788565, 31489814341, 31387132827, 31283742660, 31179642223, 31074829820, 30969303676, 30863062195, 30756103571,
  30648425507, 30540026037, 30430903005, 30321053988, 30210476780, 30099168728, 29987127472, 29874350101, 29760833886, 29646575898,
  29531573072, 29415822242, 29299320082, 29182063093, 29064047660, 28945270013, 28825726222, 28705412206, 28584323665, 28462456302,
  28339805429, 28216366147, 28092133337, 27967101645, 27841265464, 27714618925, 27587155868, 27458869832, 27329754024, 27199801387,
  27069004365, 26937354983, 26804844814, 26671464929, 26537205847, 26402057481, 26266009061, 26129049090, 25991165150, 25852343835,
  25712570594, 25571829530, 25430103157, 25287372034, 25143614316, 24998805094, 24852914671, 24706548599, 24559714802, 24412399899,
  24264584907, 24116277767, 23967475599, 23818269097, 23668483962, 23518200479, 23367415636, 23216126381, 23064329619, 22912022211,
  22759200976, 22605862687, 22451998169, 22297610010, 22142694842, 21987249247, 21831269759, 21674752857, 21517688778, 21360080097,
  21201923132, 21043214157, 20883949364, 20724118431, 20563723917, 20402761858, 20241228198, 20079118829, 19916429576, 19753156195,
  19589294370, 19424832788, 19259773921, 19094113231, 18927846100, 18760967827, 18593473630, 18425446417, 18256954565, 18087816735,
  17918042540, 17747611701, 17576518717, 17404773377, 17232354592, 17059256568, 16885568422, 16711188962, 16536112007, 16360331281,
  16183840347, 16006632649, 15828701509, 15650057225, 15470675634, 15290549616, 15109671853, 14928052901, 14745667080, 14562506599,
  14378582167, 14193866846, 14008409829, 13822164257, 13635101874, 13447213675, 13258490382, 13068922500, 12878521138, 12687255384,
  12495114958, 12302089318, 12108167585, 11913361069, 11717635757, 11520979793, 11323380988, 11124861084, 10925390929, 10724905143,
  10523444274, 10320981848, 10117480751, 9912966843, 9707379962, 9500755534, 9293019162, 9084192048, 8874245400, 8663158395,
  8450915123, 8237491312, 8022861483, 7807006740, 7589903448, 7371527107, 7151853993, 6930851796, 6708516478, 6484792709,
  6259648660, 6033050773, 5804963313, 5575348087, 5344165314, 5111371440, 4876921039, 4640764772, 4402861192, 4163138437,
  3921534707, 3677982974, 3432409717, 3184734246, 2934868134, 2682712822, 2428162749, 2171086820, 1911344071, 1648772398,
  1383182217, 1114351006, 842007105, 565818735, 285365431, 0]

private def c170_out : List Nat :=
[0, 198174377, 395747154, 592718287, 789087732, 984855445, 1180021383, 1374585503, 1568547764, 1761908124,
  1954666543, 2146822980, 2338377396, 2529329752, 2719680010, 2909428132, 3098574082, 3287117823, 3475059321, 3662398541,
  3849135449, 4035270012, 4220802199, 4405731978, 4590059319, 4773784192, 4956906569, 5139426422, 5321343724, 5502658450,
  5683370574, 5863480072, 6042986921, 6221891098, 6400192582, 6577891353, 6754987391, 6931480677, 7107371193, 7282658923,
  7457343851, 7631425962, 7804905242, 7977781677, 8150055256, 8321725967, 8492793799, 8663258743, 8833120791, 9002379934,
  9171036166, 9339089480, 9506539871, 9673387335, 9839631869, 10005273469, 10170312133, 10334747861, 10498580651, 10661810504,
  10824437421, 10986461404, 11147882456, 11308700579, 11468915778, 11628528057, 11787537421, 11945943876, 12103747429, 12260948087,
  12417545857, 12573540748, 12728932768, 12883721926, 13037908232, 13191491695, 13344472326, 13496850136, 13648625135, 13799797335,
  13950366747, 14100333383, 14249697254, 14398458373, 14546616751, 14694172400, 14841125332, 14987475559, 15133223093, 15278367946,
  15422910129, 15566849653, 15710186529, 15852920768, 15995052380, 16136581375, 16277507763, 16417831552, 16557552750, 16696671365,
  16835187403, 16973100871, 17110411774, 17247120115, 17383225899, 17518729127, 17653629801, 17787927920, 17921623483, 18054716487,
  18187206928, 18319094801, 18450380098, 18581062811, 18711142929, 18840620439, 18969495327, 19097767576, 19225437168, 19352504082,
  19478968295, 19604829782, 19730088514, 19854744460, 19978797587, 20102247858, 20225095233, 20347339670, 20468981122, 20590019540,
  20710454870, 20830287056, 20949516035, 21068141743, 21186164110, 21303583061, 21420398518, 21536610396, 21652218606, 21767223052,
  21881623634, 21995420245, 22108612772, 22221201094, 22333185084, 22444564607, 22555339519, 22665509668, 22775074892, 22884035039,
  22992389966, 23100139541, 23207283644, 23313822164, 23419754998, 23525082051, 23629803238, 23733918479, 23837427704, 23940330850,
  24042627862, 24144318691, 24245403297, 24345881645, 24445753708, 24545019467, 24643678907, 24741732020, 24839178806, 24936019269,
  25032253420, 25127881275, 25222902857, 25317318194, 25411127320, 25504330275, 25596927103, 25688917854, 25780302582, 25871081346,
  25961254209, 26050821239, 26139782507, 26228138090, 26315888067, 26403032522, 26489571542, 26575505219, 26660833646, 26745556921,
  26829675146, 26913188425, 26996096865, 27078400575, 27160099667, 27241194258, 27321684465, 27401570408, 27480852208, 27559529989,
  27637603876, 27715073996, 27791940478, 27868203452, 27943863049, 28018919402, 28093372644, 28167222910, 28240470335, 28313115055,
  28385157207, 28456596927, 28527434352, 28597669619, 28667302865, 28736334226, 28804763839, 28872591840, 28939818365, 29006443548,
  29072467523, 29137890422, 29202712378, 29266933520, 29330553977, 29393573876, 29455993343, 29517812502, 29579031473, 29639650380,
  29699669348, 29759088500, 29817907955, 29876127830, 29933748238, 29990769289, 30047191089, 30103013740, 30158237342, 30212861992,
  30266887783, 30320314801, 30373143129, 30425372844, 30477004019, 30528036720, 30578471009, 30628306942, 30677544569, 30726183934,
  30774225075, 30821668024, 30868512805, 30914759437, 30960407933, 31005458299, 31049910534, 31093764628, 31137020565, 31179678318,
  31221737854, 31263199130, 31304062095, 31344326687, 31383992837, 31423060465, 31461529480, 31499399783, 31536671263, 31573343798,
  31609417258, 31644891497, 31679766360, 31714041678, 31747717270, 31780792943, 31813268489, 31845143688, 31876418304, 31907092088,
  31937164774, 31966636083, 31995505718, 32023773366, 32051438696, 32078501361, 32104960995, 32130817212, 32156069608, 32180717757,
  32204761214, 32228199512, 32251032161, 32273258646, 32294878430, 32315890948, 32336295610, 32356091797, 32375278862, 32393856126,
  32411822880, 32429178381, 32445921850, 32462052472, 32477569392, 32492471713, 32506758495, 32520428750, 32533481440, 32545915473,
  32557729699, 32568922905, 32579493809, 32589441053, 32598763195, 32607458697, 32615525913, 32622963065, 32629771578, 32635952858,
  32641508656, 32646440872, 32650750840, 32654439874, 32657509246, 32659960235, 32661794100, 32663012083, 32663615407, 32663605250,
  32662982798, 32661749219, 32659905663, 32657453259, 32654393093, 32650726206, 32646453672, 32641576602, 32636095980, 32630012742,
  32623327918, 32616042489, 32608157447, 32599673906, 32590592761, 32580914861, 32570641065, 32559772270, 32548309296, 32536252944,
  32523603996, 32510363214, 32496531342, 32482109133, 32467097323, 32451496595, 32435307615, 32418531059, 32401167583, 32383217886,
  32364682585, 32345562181, 32325857218, 32305568221, 32284696246, 32263241315, 32241203924, 32218584549, 32195383643, 32171601640,
  32147238952, 32122295970, 32096773064, 32070670547, 32043988747, 32016727968, 31988888494, 31960470587, 31931474485, 31901900368,
  31871748431, 31841018845, 31809711758, 31777827295, 31745365520, 31712326512, 31678710325, 31644516989, 31609746510, 31574398869,
  31538474023, 31501971903, 31464892374, 31427235316, 31389000584, 31350188006, 31310797384, 31270828491, 31230281591, 31189157348,
  31147455356, 31105175266, 31062316614, 31018878905, 30974861704, 30930264456, 30885086575, 30839328001, 30792988081, 30746066128,
  30698561422, 30650473211, 30601800707, 30552543089, 30502699599, 30452269344, 30401251392, 30349644775, 30297448592, 30244661797,
  30191283303, 30137312092, 30082746996, 30027587141, 29971831382, 29915478417, 29858526896, 29800975424, 29742822557, 29684066926,
  29624706988, 29564741147, 29504167756, 29442985113, 29381191593, 29318785379, 29255764596, 29192127308, 29127871718, 29062995868,
  28997497427, 28931374316, 28864624313, 28797244989, 28729234083, 28660588993, 28591307339, 28521386319, 28450823271, 28379615380,
  28307759724, 28235253304, 28162092998, 28088275550, 28013797612, 27938655718, 27862846276, 27786365577, 27709209742, 27631374892,
  27552856844, 27473651253, 27393753601, 27313159186, 27231863109, 27149860266, 27067145324, 26983712715, 26899556613, 26814670982,
  26729049397, 26642685107, 26555571005, 26467699592, 26379062938, 26289652637, 26199459751, 26108474771, 26016687470, 25924086850,
  25830661017, 25736397028, 25641280698, 25545296314, 25448426284, 25350650603, 25251945198, 25152851992, 25053369245, 24953556796,
  24853441891, 24752930109, 24652019647, 24550704416, 24448986841, 24346865063, 24244337202, 24141401357, 24038051221, 23934289245,
  23830113468, 23725521909, 23620512566, 23515078893, 23409214261, 23302925712, 23196220373, 23089077633, 22981490633, 22873475921,
  22765026604, 22656145222, 22546853465, 22437115557, 22326924353, 22216282346, 22105196963, 21993656000, 21881657026, 21769197572,
  21656275161, 21542887273, 21429036463, 21314720182, 21199930676, 21084665289, 20968926609, 20852711947, 20736029223, 20618865056,
  20501200458, 20383043369, 20264390904, 20145333757, 20025697624, 19905562788, 19784926235, 19663784908, 19542135710, 19419975499,
  19297301090, 19174109253, 19050390811, 18926148347, 18801378490, 18676077819, 18550242864, 18423870101, 18296949765, 18169484424,
  18041470393, 17912903943, 17783781262, 17654092023, 17523838782, 17393017570, 17261624328, 17129654943, 16997105235, 16863970956,
  16730247786, 16595924406, 16461003284, 16325479877, 16189349561, 16052607631, 15915249300, 15777357470, 15639000512, 15499997083,
  15360356789, 15220059346, 15079099247, 14937486273, 14795199330, 14652232618, 14508675247, 14364426017, 14219478742, 14073827137,
  13927464758, 13780385042, 13632581304, 13484063833, 13334808459, 13184808052, 13034055287, 12882560710, 12730298631, 12577261251,
  12423459269, 12268865737, 12113529837, 11957404700, 11800462059, 11642692898, 11484087927, 11324637637, 11164353126, 11003203470,
  10841178374, 10678267283, 10514459303, 10349765730, 10184152534, 10017607843, 9850119452, 9681709085, 9512347573, 9341969515,
  9170615439, 8998258851, 8824862616, 8650452569, 8474968527, 8298445889, 8120810233, 7942082733, 7762234568, 7581244885,
  7399097742, 7215768831, 7031232638, 6845470229, 6658457928, 6470171192, 6280586250, 6089670743, 5897420581, 5703780376,
  5508718238, 5312200543, 5114191485, 4914652792, 4713544599, 4510823258, 4306443241, 4100355096, 3892517251, 3682857702,
  3471314493, 3257820416, 3042301745, 2824677554, 2604859142, 2382747623, 2158237045, 1931195836, 1701482435, 1468933971,
  1233359836, 994536076, 752188882, 505982895, 255490486, 0]

private def c171_out : List Nat :=
[0, 196954055, 393310408, 589069024, 784229869, 978792908, 1172758108, 1366125435, 1558894857, 1751066341,
  1942639856, 2133615371, 2323992856, 2513772281, 2702953616, 2891536834, 3079521906, 3266908805, 3453697505, 3639887980,
  3825480205, 4010474155, 4194869807, 4378667139, 4561866128, 4744466754, 4926468996, 5107872834, 5288678249, 5468885224,
  5648493741, 5827503785, 6005915339, 6183728389, 6360942921, 6537558922, 6713576380, 6888995284, 7063815623, 7238037387,
  7411660567, 7584685156, 7757111146, 7928938530, 8100167303, 8270797461, 8440828999, 8610261914, 8779096203, 8947331865,
  9114968898, 9282007303, 9448447080, 9614288230, 9779530755, 9944174657, 10108219940, 10271666608, 10434514666, 10596764118,
  10758414971, 10919467231, 11079920905, 11239776001, 11399032528, 11557690494, 11715749909, 11873210782, 12030073124, 12186336945,
  12342002257, 12497069071, 12651537399, 12805407254, 12958678647, 13111351592, 13263426102, 13414902190, 13565779869, 13716059152,
  13865740054, 14014822587, 14163306766, 14311192603, 14458480112, 14605169307, 14751260200, 14896752805, 15041647134, 15185943200,
  15329641015, 15472740590, 15615241936, 15757145064, 15898449985, 16039156707, 16179265240, 16318775592, 16457687770, 16596001780,
  16733717628, 16870835319, 17007354856, 17143276242, 17278599477, 17413324562, 17547451496, 17680980276, 17813910898, 17946243356,
  18077977643, 18209113749, 18339651664, 18469591375, 18598932868, 18727676126, 18855821129, 18983367857, 19110316286, 19236666389,
  19362418139, 19487571503, 19612126448, 19736082936, 19859440927, 19982200377, 20104361239, 20225923463, 20346886995, 20467251777,
  20587017747, 20706184838, 20824752981, 20942722099, 21060092113, 21176862938, 21293034484, 21408606655, 21523579349, 21637952458,
  21751725869, 21864899460, 21977473102, 22089446660, 22200819990, 22311592939, 22421765344, 22531337052, 22640307919, 22748677812,
  22856446609, 22963614197, 23070180471, 23176145335, 23281508699, 23386270482, 23490430611, 23593989020, 23696945649, 23799300447,
  23901053370, 24002204379, 24102753444, 24202700540, 24302045648, 24400788756, 24498929859, 24596468957, 24693406055, 24789741164,
  24885474301, 24980605489, 25075134756, 25169062136, 25262387668, 25355111395, 25447233365, 25538753630, 25629672247, 25719989278,
  25809704787, 25898818843, 25987331520, 26075242893, 26162553043, 26249262054, 26335370012, 26420877008, 26505783135, 26590088489,
  26673793170, 26756897279, 26839400921, 26921304204, 27002607238, 27083310133, 27163413003, 27242915962, 27321819128, 27400122619,
  27477826555, 27554931057, 27631436249, 27707342253, 27782649195, 27857357200, 27931466395, 28004976906, 28077888861, 28150202387,
  28221917612, 28293034664, 28363553671, 28433474760, 28502798058, 28571523692, 28639651788, 28707182471, 28774115866, 28840452096,
  28906191283, 28971333547, 29035879009, 29099827785, 29163179992, 29225935744, 29288095152, 29349658330, 29410625394, 29470996457,
  29530771629, 29589951017, 29648534725, 29706522852, 29763915495, 29820712747, 29876914698, 29932521436, 29987533044, 30041949599,
  30095771174, 30148997837, 30201629651, 30253666674, 30305108958, 30355956550, 30406209491, 30455867816, 30504931553, 30553400725,
  30601275348, 30648555432, 30695240980, 30741331991, 30786828454, 30831730351, 30876037656, 30919750335, 30962868345, 31005391636,
  31047320149, 31088653814, 31129392552, 31169536276, 31209084888, 31248038280, 31286396333, 31324158919, 31361325899, 31397897121,
  31433872421, 31469251624, 31504034542, 31538220975, 31571810708, 31604803514, 31637199151, 31668997364, 31700197881, 31730800415,
  31760804665, 31790210311, 31819017018, 31847224433, 31874832184, 31901839881, 31928247115, 31954053456, 31979258454, 32003861638,
  32027862513, 32051260562, 32074055243, 32096245990, 32117832208, 32138813276, 32159188545, 32178957334, 32198118932, 32216672595,
  32234617543, 32251952960, 32268677991, 32284791739, 32300293265, 32315181582, 32329455654, 32343114392, 32356156648, 32368581213,
  32380386809, 32391572084, 32402135600, 32412075828, 32421391129, 32430079735, 32438143054, 32445582474, 32452399366, 32458595442,
  32464172564, 32469132030, 32473475122, 32477203076, 32480317137, 32482818531, 32484708467, 32485988134, 32486658679, 32486721255,
  32486176997, 32485027023, 32483272432, 32480914278, 32477953570, 32474391354, 32470228709, 32465466589, 32460105901, 32454147645,
  32447592773, 32440442248, 32432697154, 32424358358, 32415426682, 32405902956, 32395788050, 32385082756, 32373787849, 32361904084,
  32349432197, 32336372906, 32322726938, 32308495003, 32293677759, 32278275847, 32262289918, 32245720603, 32228568577, 32210834433,
  32192518647, 32173621742, 32154144218, 32134087105, 32113450406, 32092234594, 32070440122, 32048067422, 32025116905, 32001588962,
  31977483963, 31952802256, 31927544134, 31901709904, 31875299851, 31848314238, 31820753306, 31792617274, 31763906304, 31734620571,
  31704760227, 31674325401, 31643316201, 31611732672, 31579574875, 31546842847, 31513536600, 31479656123, 31445201381, 31410172313,
  31374568834, 31338390793, 31301638055, 31264310458, 31226407815, 31187929912, 31148876508, 31109247849, 31069044580, 31028266279,
  30986912586, 30944983022, 30902477079, 30859394311, 30815734149, 30771495994, 30726679773, 30681284820, 30635310437, 30588755894,
  30541620427, 30493903238, 30445603495, 30396720431, 30347253142, 30297200688, 30246562091, 30195336440, 30143522680, 30091119717,
  30038126525, 29984541926, 29930365038, 29875594709, 29820229629, 29764268442, 29707709746, 29650552093, 29592794106, 29534434237,
  29475470886, 29415902401, 29355727076, 29294943281, 29233549196, 29171542943, 29108922583, 29045686315, 28981832179, 28917357844,
  28852261229, 28786540110, 28720192060, 28653214816, 28585605776, 28517362562, 28448482374, 28378962552, 28308800282, 28237992646,
  28166536650, 28094429174, 28021666967, 27948246688, 27874164876, 27799417946, 27724002196, 27647913757, 27571148757, 27493703024,
  27415572223, 27336751849, 27257237212, 27177023428, 27096105407, 27014477833, 26932135156, 26849071569, 26765281055, 26680757213,
  26595493315, 26509482280, 26422716638, 26335188489, 26246889461, 26157810651, 26067942590, 25977275094, 25885797212, 25793497103,
  25700361882, 25606377429, 25511528105, 25415796402, 25319162413, 25221602186, 25123655890, 25025321793, 24926598155, 24827544815,
  24728189019, 24628436345, 24528284991, 24427728868, 24326770402, 24225407733, 24123638980, 24021462244, 23918871216, 23815868348,
  23712451680, 23608619229, 23504368994, 23399694430, 23294588906, 23189059466, 23083113236, 22976729604, 22869901712, 22762646108,
  22654955900, 22546833626, 22438300977, 22329322177, 22219890082, 22110007184, 21999680910, 21888899055, 21777659189, 21665958844,
  21553795542, 21441166763, 21328075061, 21214517888, 21100487490, 20985981211, 20871001639, 20755546085, 20639622470, 20523217411,
  20406311922, 20288913941, 20171020585, 20052722546, 19933845521, 19814469794, 19694592349, 19574210130, 19453320040, 19331918937,
  19210003636, 19087570908, 18964611574, 18841128218, 18717117469, 18592575907, 18467500060, 18341886405, 18215725177, 18089018944,
  17961764021, 17833956679, 17705593106, 17576662975, 17447168842, 17317106739, 17186472605, 17055262328, 16923471728, 16791096558,
  16658132497, 16524568225, 16390406212, 16255641913, 16120270706, 15984287885, 15847688663, 15710555941, 15572958092, 15434713771,
  15295832586, 15156294251, 15016093260, 14875239394, 14733711559, 14591503955, 14448705692, 14305215571, 14161027404, 14016134908,
  13870531638, 13724211031, 13577166401, 13429408039, 13280911773, 13131670474, 12981676817, 12830941348, 12679438378, 12527160107,
  12374117233, 12220282809, 12065706018, 11910339989, 11754156457, 11597146404, 11439300541, 11280609360, 11121083958, 10960693410,
  10799427422, 10637275440, 10474226568, 10310292103, 10145438015, 9979652432, 9812923149, 9645271890, 9476669486, 9307050536,
  9136455568, 8964858089, 8792220962, 8618570024, 8443845090, 8268081560, 8091205012, 7913236620, 7734147564, 7553916989,
  7372528954, 7189959151, 7006182067, 6821178766, 6634925573, 6447397945, 6258572112, 6068415713, 5876924659, 5684043562,
  5489740532, 5293981945, 5096731995, 4897952410, 4697603325, 4495641092, 4292020183, 4086691146, 3879612409, 3670711969,
  3459927868, 3247192900, 3032433337, 2815568255, 2596508952, 2375156541, 2151405071, 1925122971, 1696168678, 1464379322,
  1229564295, 991499643, 749911558, 504464679, 254731378, 0]

private def c172_m0 : List Nat :=
[0, 194840353, 389088664, 582744922, 775809116, 968281235, 1160161269, 1351449208, 1542145043, 1732248765,
  1921760366, 2110679838, 2299007174, 2486742368, 2673885414, 2860436306, 3046395039, 3231761610, 3416536015, 3600718251,
  3784308316, 3967306208, 4149711927, 4331525472, 4512746844, 4693376044, 4873413074, 5052857936, 5231710634, 5409971171,
  5587639552, 5764715783, 5941199869, 6117091817, 6292391635, 6467099330, 6641214911, 6814738388, 6987669771, 7160009070,
  7331756297, 7502911464, 7673474584, 7843445670, 8012824735, 8181611795, 8349806865, 8517409960, 8684421097, 8850840292,
  9016667564, 9181902930, 9346546408, 9510598018, 9674057780, 9836925713, 9999201838, 10160886176, 10321978749, 10482479578,
  10642388686, 10801706096, 10960431831, 11118565914, 11276108369, 11433059220, 11589418491, 11745186208, 11900362394, 12054947075,
  12208940276, 12362342023, 12515152340, 12667371253, 12818998787, 12970034967, 13120479819, 13270333368, 13419595639, 13568266656,
  13716346445, 13863835029, 14010732433, 14157038680, 14302753794, 14447877797, 14592410712, 14736352561, 14879703365, 15022463144,
  15164631919, 15306209709, 15447196532, 15587592406, 15727397347, 15866611371, 16005234493, 16143266726, 16280708082, 16417558573,
  16553818209, 16689486998, 16824564947, 16959052062, 17092948347, 17226253805, 17358968436, 17491092239, 17622625210, 17753567345,
  17883918636, 18013679075, 18142848649, 18271427345, 18399415146, 18526812034, 18653617986, 18779832978, 18905456983, 19030489971,
  19154931908, 19278782757, 19402042477, 19524711025, 19646788353, 19768274410, 19889169140, 20009472483, 20129184375, 20248304747,
  20366833525, 20484770631, 20602115980, 20718869483, 20835031044, 20950600561, 21065577927, 21179963026, 21293755737, 21406955930,
  21519563467, 21631578201, 21742999976, 21853828645, 21964064070, 22073706121, 22182754676, 22291209625, 22399070867, 22506338310,
  22613011869, 22719091468, 22824577036, 22929468511, 23033765837, 23137468966, 23240577856, 23343092472, 23445012785, 23546338772,
  23647070417, 23747207711, 23846750648, 23945699230, 24044053464, 24141813362, 24238978942, 24335550227, 24431527244, 24526910027,
  24621698614, 24715893049, 24809493380, 24902499659, 24994911942, 25086730290, 25177954767, 25268585441, 25358622384, 25448065672,
  25536915383, 25625171600, 25712834408, 25799903896, 25886380155, 25972263279, 26057553365, 26142250514, 26226354828, 26309866411,
  26392785369, 26475111814, 26556845857, 26637987610, 26718537187, 26798494704, 26877860279, 26956634030, 27034816078, 27112406543,
  27189405548, 27265813215, 27341629668, 27416855031, 27491489429, 27565532986, 27638985828, 27711848080, 27784119866, 27855801312,
  27926892542, 27997393681, 28067304851, 28136626176, 28205357777, 28273499775, 28341052290, 28408015441, 28474389345, 28540174117,
  28605369871, 28669976720, 28733994774, 28797424140, 28860264925, 28922517236, 28984181182, 29045256869, 29105744401, 29165643878,
  29224955396, 29283679048, 29341814922, 29399363104, 29456323677, 29512696721, 29568482310, 29623680514, 29678291397, 29732315020,
  29785751436, 29838600695, 29890862841, 29942537911, 29993625938, 30044126948, 30094040960, 30143367988, 30192108039, 30240261113,
  30287827205, 30334806303, 30381198387, 30427003430, 30472221396, 30516852242, 30560895916, 30604352357, 30647221496, 30689503254,
  30731197542, 30772304263, 30812823310, 30852754565, 30892097899, 30930853174, 30969020241, 31006598938, 31043589091, 31079990516,
  31115803015, 31151026378, 31185660381, 31219704787, 31253159344, 31286023787, 31318297835, 31349981192, 31381073546, 31411574570,
  31441483918, 31470801228, 31499526119, 31527658193, 31555197031, 31582142194, 31608493224, 31634249641, 31659410943, 31683976604,
  31707946074, 31731318778, 31754094115, 31776271457, 31797850146, 31818829495, 31839208786, 31858987269, 31878164157, 31896738629,
  31914709824, 31932076840, 31948838733, 31964994512, 31980543137, 31995483516, 32009814498, 32023534871, 32036643356, 32049138599,
  32061019163, 32072283519, 32082930032, 32092956936, 32102365599, 32111157371, 32119333583, 32126895550, 32133844926, 32140183515,
  32145912559, 32151033285, 32155546877, 32159454525, 32162757401, 32165456661, 32167553443, 32169048840, 32169943955, 32170239872,
  32169937657, 32169038358, 32167542980, 32165452483, 32162767863, 32159490150, 32155620250, 32151159022, 32146107418, 32140466344,
  32134236714, 32127419565, 32120015718, 32112025949, 32103451044, 32094291827, 32084549046, 32074223431, 32063315694, 32051826527,
  32039756605, 32027106613, 32013877216, 32000069033, 31985682661, 31970718711, 31955177773, 31939060480, 31922367384, 31905098924,
  31887255581, 31868837817, 31849846619, 31830281955, 31810144260, 31789433948, 31768151414, 31746297032, 31723871156, 31700874118,
  31677306231, 31653167753, 31628458954, 31603180083, 31577331369, 31550913019, 31523925218, 31496368093, 31468241785, 31439546413,
  31410282074, 31380448843, 31350046732, 31319075771, 31287535964, 31255427293, 31222749715, 31189503164, 31155687550, 31121302757,
  31086348604, 31050824927, 31014731535, 30978068212, 30940834716, 30903030778, 30864656612, 30825712830, 30786198985, 30746114688,
  30705459436, 30664232695, 30622433992, 30580062734, 30537118298, 30493600582, 30449508897, 30404842521, 30359600700, 30313782648,
  30267387545, 30220414536, 30172862831, 30124731504, 30076019594, 30026726102, 29976850097, 29926390503, 29875346206, 29823716159,
  29771499166, 29718694324, 29665300461, 29611316250, 29556740317, 29501571243, 29445807562, 29389447880, 29332490633, 29274934206,
  29216776931, 29158017086, 29098653026, 29038682918, 28978104869, 28916916927, 28855117278, 28792703949, 28729674597, 28666027129,
  28601759310, 28536868702, 28471353033, 28405209691, 28338436288, 28271030016, 28202988207, 28134308040, 28064986590, 27995020855,
  27924407711, 27853143903, 27781226084, 27708650790, 27635414434, 27561513312, 27486943553, 27411701284, 27335782334, 27259182370,
  27181896889, 27103921206, 27025250440, 26945879508, 26865803101, 26785015678, 26703511441, 26621284385, 26538328122, 26454635939,
  26370200773, 26285015173, 26199071260, 26112360686, 26024874576, 25936603491, 25847537282, 25757665036, 25666974956, 25575454206,
  25483088722, 25389862930, 25295759397, 25200758306, 25104835816, 25008528961, 24911836037, 24814755312, 24717285046, 24619485078,
  24521382653, 24422883351, 24323985369, 24224682618, 24124977524, 24024868227, 23924352846, 23823429482, 23722091826, 23620342330,
  23518179034, 23415599955, 23312603092, 23209181900, 23105329748, 23001053680, 22896360822, 22791230562, 22685656042, 22579653810,
  22473216973, 22366348071, 22259068794, 22151343366, 22043164643, 21934535116, 21825462214, 21715933731, 21605947237, 21495500263,
  21384590333, 21273214926, 21161376596, 21049072795, 20936295769, 20823042862, 20709316662, 20595114480, 20480444237, 20365292550,
  20249640433, 20133495824, 20016855840, 19899811173, 19782187520, 19664065164, 19545441091, 19426312244, 19306675526, 19186527795,
  19065865866, 18944686510, 18822980548, 18700750564, 18577993187, 18454704997, 18330882522, 18206522239, 18081614383, 17956161522,
  17830159971, 17703606001, 17576495800, 17448819041, 17320578280, 17191769548, 17062388786, 16932431881, 16801894653, 16670772855,
  16539062166, 16406751266, 16273842624, 16140331697, 16006213861, 15871484411, 15736138561, 15600259211, 15463914734, 15326923785,
  15189295971, 15051011008, 14912063389, 14772462895, 14632188432, 14491234200, 14349689309, 14207452560, 14064517765, 13920878641,
  13776528743, 13631461508, 13485670250, 13339165260, 13191922366, 13043934439, 12895194154, 12745712057, 12595462458, 12444437559,
  12292648057, 12140067005, 11986743586, 11832630929, 11677700769, 11521944088, 11365351597, 11207913788, 11049641758, 10890504582,
  10730491966, 10569593356, 10407797856, 10245116763, 10081516047, 9916983836, 9751507925, 9585110038, 9417761006, 9249395428,
  9080053832, 8909709724, 8738325969, 8565928402, 8392456840, 8217946682, 8042323506, 7865608486, 7687772801, 7508795598,
  7328660935, 7147344504, 6964820792, 6781070863, 6596071042, 6409796786, 6222224325, 6033321298, 5843083616, 5651455891,
  5458406233, 5263901018, 5067904440, 4870378227, 4671282514, 4470573653, 4268206116, 4064130451, 3858305086, 3650658018,
  3441127289, 3229645693, 3016139502, 2800527792, 2582721860, 2362622821, 2140124723, 1915095995, 1687395074, 1456859090,
  1223297435, 986486155, 746151442, 501957935, 253478006, 0]

private def c172_out : List Nat :=
[0, 194830857, 389069699, 582716514, 775771291, 968234020, 1160104691, 1351383294, 1542069820, 1732164260,
  1921666606, 2110576851, 2298894988, 2486621010, 2673754912, 2860296688, 3046246334, 3231603846, 3416369221, 3600542455,
  3784123547, 3967112496, 4149509300, 4331313960, 4512526476, 4693146850, 4873175083, 5052611178, 5231455139, 5409706969,
  5587366674, 5764434259, 5940909729, 6116793092, 6292084355, 6466783527, 6640890616, 6814405632, 6987328584, 7159659484,
  7331398344, 7502545175, 7673099990, 7843062803, 8012433628, 8181212480, 8349399373, 8516994324, 8683997349, 8850408465,
  9016227690, 9181455042, 9346090540, 9510134202, 9673586049, 9836446100, 9998714376, 10160390899, 10321475690, 10481968771,
  10641870165, 10801179894, 10959897982, 11118024452, 11275559328, 11432502634, 11588854395, 11744614635, 11899783379, 12054360653,
  12208346481, 12361740889, 12514543902, 12666755546, 12818375846, 12969404827, 13119842515, 13269688935, 13418944112, 13567608071,
  13715680837, 13863162434, 14010052886, 14156352217, 14302060450, 14447177608, 14591703714, 14735638790, 14878982856, 15021735934,
  15163898044, 15305469205, 15446449435, 15586838752, 15726637173, 15865844713, 16004461387, 16142487209, 16279922191, 16416766344,
  16553019679, 16688682204, 16823753926, 16958234851, 17092124983, 17225424324, 17358132875, 17490250635, 17621777601, 17752713767,
  17883059127, 18012813672, 18141977389, 18270550266, 18398532285, 18525923428, 18652723673, 18778932996, 18904551369, 19029578762,
  19154015142, 19277860471, 19401114710, 19523777814, 19645849736, 19767330424, 19888219823, 20008517873, 20128224510, 20247339665,
  20365863264, 20483795229, 20601135475, 20717883913, 20834040447, 20949604976, 21064577391, 21178957578, 21292745415, 21405940771,
  21518543510, 21630553484, 21741970538, 21852794524, 21963025304, 22072662748, 22181706735, 22290157153, 22398013903, 22505276892,
  22611946036, 22718021258, 22823502487, 22928389662, 23032682726, 23136381632, 23239486337, 23341996806, 23443913010, 23545234927,
  23645962541, 23746095841, 23845634823, 23944579488, 24042929843, 24140685901, 24237847679, 24334415200, 24430388492, 24525767588,
  24620552526, 24714743350, 24808340108, 24901342852, 24993751639, 25085566529, 25176787586, 25267414878, 25357448478, 25446888460,
  25535734904, 25623987891, 25711647507, 25798713841, 25885186983, 25971067028, 26056354074, 26141048220, 26225149569, 26308658225,
  26391574294, 26473897887, 26555629115, 26636768091, 26717314929, 26797269745, 26876632656, 26955403780, 27033583238, 27111171151,
  27188167641, 27264572830, 27340386842, 27415609802, 27490241833, 27564283061, 27637733611, 27710593607, 27782863175, 27854542439,
  27925631524, 27996130554, 28066039653, 28135358943, 28204088545, 28272228581, 28339779170, 28406740431, 28473112482, 28538895437,
  28604089411, 28668694516, 28732710862, 28796138556, 28858977705, 28921228416, 28982890798, 29043964957, 29104450996, 29164349016,
  29223659112, 29282381378, 29340515902, 29398062769, 29455022063, 29511393863, 29567178243, 29622375273, 29676985018, 29731007537,
  29784442885, 29837291110, 29889552257, 29941226363, 29992313460, 30042813575, 30092726727, 30142052929, 30190792188, 30238944505,
  30286509874, 30333488283, 30379879712, 30425684134, 30470901514, 30515531807, 30559574962, 30603030918, 30645899606, 30688180946,
  30729874850, 30770981221, 30811499951, 30851430922, 30890774005, 30929529062, 30967695944, 31005274489, 31042264524, 31078665864,
  31114478311, 31149701654, 31184335669, 31218380120, 31251834755, 31284699308, 31316973498, 31348657029, 31379749590, 31410250853,
  31440160472, 31469478085, 31498203311, 31526335751, 31553874987, 31580820580, 31607172072, 31632928982, 31658090808, 31682657025,
  31706627082, 31730000404, 31752776390, 31774954412, 31796533812, 31817513903, 31837893967, 31857673253, 31876850975, 31895426311,
  31913398401, 31930766342, 31947529191, 31963685956, 31979235597, 31994177021, 32008509078, 32022230556, 32035340176, 32047836584,
  32059718343, 32070983923, 32081631689, 32091659876, 32101069851, 32109862964, 32118040546, 32125603912, 32132554715, 32138894759,
  32144625287, 32149747525, 32154262656, 32158171871, 32161476342, 32164177224, 32166275655, 32167772728, 32168669546, 32168967192,
  32168666733, 32167769217, 32166275648, 32164186987, 32161504228, 32158228402, 32154360414, 32149901124, 32144851484, 32139212398,
  32132984782, 32126169672, 32118767889, 32110780209, 32102207417, 32093050337, 32083309717, 32072986288, 32062080760, 32050593826,
  32038526161, 32025878449, 32012651356, 31998845500, 31984461478, 31969499901, 31953961359, 31937846485, 31921155830, 31903889833,
  31886048976, 31867633720, 31848645053, 31829082942, 31808947821, 31788240105, 31766960188, 31745108445, 31722685229, 31699690872,
  31676125688, 31651989933, 31627283878, 31602007772, 31576161843, 31549746299, 31522761324, 31495207045, 31467083603, 31438391117,
  31409129684, 31379299378, 31348900213, 31317932217, 31286395394, 31254289726, 31221615171, 31188371662, 31154559108, 31120177394,
  31085226340, 31049705780, 31013615524, 30976955355, 30939725031, 30901924283, 30863553326, 30824612771, 30785102170, 30745021136,
  30704369164, 30663145721, 30621350333, 30578982407, 30536041320, 30492526971, 30448438669, 30403775694, 30358537291, 30312722674,
  30266331022, 30219361480, 30171813259, 30123685433, 30074977040, 30025687081, 29975814625, 29925358596, 29874317880, 29822691430,
  29770478050, 29717676836, 29664286617, 29610306065, 29555733806, 29500568422, 29444808446, 29388452485, 29331498973, 29273946296,
  29215792786, 29157036721, 29097676456, 29037710157, 28977135932, 28915951828, 28854156031, 28791746568, 28728721096, 28665077522,
  28600813612, 28535926927, 28470415194, 28404275803, 28337506364, 28270104070, 28202066252, 28133390089, 28064072656, 27994110952,
  27923501852, 27852242101, 27780328353, 27707757143, 27634524884, 27560627871, 27486062234, 27410824100, 27334909297, 27258313493,
  27181032184, 27103060686, 27024394117, 26945027394, 26864955208, 26784172018, 26702672027, 26620449229, 26537497235, 26453809333,
  26369378460, 26284197164, 26198257567, 26111551320, 26024069549, 25935802815, 25846740968, 25756873095, 25666187399, 25574671044,
  25482309967, 25389088593, 25294989489, 25199992837, 25104074797, 25007772393, 24911083919, 24814007644, 24716541828, 24618746310,
  24520648336, 24422153485, 24323259953, 24223961653, 24124261009, 24024156162, 23923645231, 23822726317, 23721393112, 23619648067,
  23517489221, 23414914593, 23311922181, 23208505439, 23104657738, 23000386120, 22895697712, 22790571903, 22685001834, 22579004052,
  22472571666, 22365707215, 22258432388, 22150711410, 22042537137, 21933912061, 21824843609, 21715319576, 21605337532, 21494895009,
  21383989529, 21272618572, 21160784693, 21048485342, 20935712766, 20822464309, 20708742559, 20594544827, 20479879034, 20364731797,
  20249084130, 20132943971, 20016308437, 19899268221, 19781649019, 19663531114, 19544911491, 19425787095, 19306154827, 19186011546,
  19065354067, 18944179161, 18822477649, 18700252116, 18577499190, 18454215450, 18330397425, 18206041593, 18081138187, 17955689777,
  17829692677, 17703143158, 17576037407, 17448365099, 17320128789, 17191324508, 17061948196, 16931995741, 16801462964, 16670345616,
  16538639377, 16406332928, 16273428737, 16139922261, 16005808876, 15871083877, 15735742477, 15599867577, 15463527550, 15326541052,
  15188917689, 15050637176, 14911694007, 14772097964, 14631827951, 14490878169, 14349337728, 14207105429, 14064175084, 13920540410,
  13776194962, 13631132177, 13485345370, 13338844830, 13191606387, 13043622910, 12894887075, 12745409428, 12595164280, 12444143831,
  12292358780, 12139782178, 11986463209, 11832355003, 11677429293, 11521677062, 11365089021, 11207655662, 11049388082, 10890255357,
  10730247192, 10569353032, 10407561983, 10244885340, 10081289075, 9916761315, 9751289854, 9584896417, 9417551835, 9249190707,
  9079853561, 8909513904, 8738134599, 8565741483, 8392274372, 8217768665, 8042149940, 7865439371, 7687608137, 7508635385,
  7328505172, 7147193191, 6964673929, 6780928450, 6595933079, 6409663274, 6222095263, 6033196686, 5842963454, 5651340180,
  5458294973, 5263794209, 5067802082, 4870280320, 4671189057, 4470484646, 4268121559, 4064050345, 3858229431, 3650586813,
  3441060535, 3229583389, 3016081649, 2800474389, 2582672908, 2362578319, 2140084672, 1915060394, 1687363923, 1456832389,
  1223275184, 986468355, 746138092, 501949035, 253473556, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 655 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 525 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 106015683 106837510 1000000 tailC_130_1024 525 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 377129603301 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    377129603301 * 821827 ^ 120 ≤ 23 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 23 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 655, (runPrimalTours 655 130 1024 120 (gsInitList180 655)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 655) (b := 130) (epsP := 1024) (s_sub_b := 525) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 106015683) (bp := 106837510) (p := 821827) (q := 1000000)
    (D := 1000000000) (A := 377129603301) (B := 23) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 655 170 44000 10 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 485) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 655 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 484) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 655 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 483) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 655 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 483) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 655 172 44000 16 c171_out = c172_out := by
  have ha0 : runPrimalTours 655 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 655 172 44000 16 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 655 172 44000 t c171_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 655 172 44000 14 2 c171_out).trans
        ((congrArg (runPrimalTours 655 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 655 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 655 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 194824739 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 655 W14_D_FIN W14_EPS_172 (runCone 655 w14OuterCone c172_out) = 194824739 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 194824739 D24 (3323642 * 3323642) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 655 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 655 655 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 655 655 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 655, (gsSchedUQ24_180 655 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 655 w14OuterStages = (runPrimalTours 655 172 W14_EPS_172 16 (runPrimalTours 655 171 W14_EPS_172 2 (runPrimalTours 655 170 W14_EPS_172 10 (runPrimalTours 655 130 W14_EPS_PRE 120 (gsInitList180 655))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 655 w14OuterStages = (runPrimalTours 655 172 44000 16 (runPrimalTours 655 171 44000 2 (runPrimalTours 655 170 44000 10 (runPrimalTours 655 130 1024 120 (gsInitList180 655))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 655, (runPrimalTours 655 170 44000 10 (runPrimalTours 655 130 1024 120 (gsInitList180 655))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 10 h_stage0_le r hr
  have h2 : ∀ r ≤ 655, (runPrimalTours 655 171 44000 2 (runPrimalTours 655 170 44000 10 (runPrimalTours 655 130 1024 120 (gsInitList180 655)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 655 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 655) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 655) (le_refl 655)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 655) (le_refl 655)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 194824739 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 655 W14_D_FIN W14_EPS_172
            (runCone 655 w14OuterCone (gsSchedUQ24_180 655 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 655 W14_D_FIN W14_EPS_172 (runCone 655 w14OuterCone c172_out) := hmono_n
      _ = 194824739 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((194824739 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((3323642 * 3323642 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
