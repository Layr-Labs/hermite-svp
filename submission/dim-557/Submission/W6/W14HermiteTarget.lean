import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 557` Hermite Multiplier (`gamma = 1410507 / 10000 = 141.050700`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x2 -> 170x3 -> 171x4 -> 172x22` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `166064324` (`gamma_exact = 141.048319 <= 141.050700`).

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
def W14_GAMMA_NUM : Nat := 1410507
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 2 W14_EPS_172
  , .primal 170 3 W14_EPS_172
  , .primal 171 4 W14_EPS_172
  , .primal 172 22 W14_EPS_172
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
[0, 1404393728, 2803735680, 4198025856, 5587264256, 6971450880, 8350585728, 9724668800, 11093700096, 12457679616,
  13816607360, 15170483328, 16519307520, 17863079936, 19201800576, 20535469440, 21864086528, 23187651840, 24506165376, 25819627136,
  27128037120, 28431395328, 29729701760, 31022956416, 32311159296, 33594310400, 34872409728, 36145457280, 37413453056, 38676397056,
  39934289280, 41187129728, 42434918400, 43677655296, 44915340416, 46147973760, 47375555328, 48598085120, 49815563136, 51027989376,
  52235363840, 53437686528, 54634957440, 55827176576, 57014343936, 58196459520, 59373523328, 60545535360, 61712495616, 62874404096,
  64031260800, 65183065728, 66329818880, 67471520256, 68608169856, 69739767680, 70866313728, 71987808000, 73104250496, 74215641216,
  75321980160, 76423267328, 77519502720, 78610686336, 79696818176, 80777898240, 81853926528, 82924903040, 83990827776, 85051700736,
  86107521920, 87158291328, 88204008960, 89244674816, 90280288896, 91310851200, 92336361728, 93356820480, 94372227456, 95382582656,
  96387886080, 97388137728, 98383337600, 99373485696, 100358582016, 101338626560, 102313619328, 103283560320, 104248449536, 105208286976,
  106163072640, 107112806528, 108057488640, 108997118976, 109931697536, 110861224320, 111785699328, 112705122560, 113619494016, 114528813696,
  115433081600, 116332297728, 117226462080, 118115574656, 118999635456, 119878644480, 120752601728, 121621507200, 122485360896, 123344162816,
  124197912960, 125046611328, 125890257920, 126728852736, 127562395776, 128390887040, 129214326528, 130032714240, 130846050176, 131654334336,
  132457566720, 133255747328, 134048876160, 134836953216, 135619978496, 136397952000, 137170873728, 137938743680, 138701561856, 139459328256,
  140212042880, 140959705728, 141702316800, 142439876096, 143172383616, 143899839360, 144622243328, 145339595520, 146051895936, 146759144576,
  147461341440, 148158486528, 148850579840, 149537621376, 150219611136, 150896549120, 151568435328, 152235269760, 152897052416, 153553783296,
  154205462400, 154852089728, 155493665280, 156130189056, 156761661056, 157388081280, 158009449728, 158625766400, 159237031296, 159843244416,
  160444405760, 161040515328, 161631573120, 162217579136, 162798533376, 163374435840, 163945286528, 164511085440, 165071832576, 165627527936,
  166178171520, 166723763328, 167264303360, 167799791616, 168330228096, 168855612800, 169375945728, 169891226880, 170401456256, 170906633856,
  171406759680, 171901833728, 172391856000, 172876826496, 173356745216, 173831612160, 174301427328, 174766190720, 175225902336, 175680562176,
  176130170240, 176574726528, 177014231040, 177448683776, 177878084736, 178302433920, 178721731328, 179135976960, 179545170816, 179949312896,
  180348403200, 180742441728, 181131428480, 181515363456, 181894246656, 182268078080, 182636857728, 183000585600, 183359261696, 183712886016,
  184061458560, 184404979328, 184743448320, 185076865536, 185405230976, 185728544640, 186046806528, 186360016640, 186668174976, 186971281536,
  187269336320, 187562339328, 187850290560, 188133190016, 188411037696, 188683833600, 188951577728, 189214270080, 189471910656, 189724499456,
  189972036480, 190214521728, 190451955200, 190684336896, 190911666816, 191133944960, 191351171328, 191563345920, 191770468736, 191972539776,
  192169559040, 192361526528, 192548442240, 192730306176, 192907118336, 193078878720, 193245587328, 193407244160, 193563849216, 193715402496,
  193861904000, 194003353728, 194139751680, 194271097856, 194397392256, 194518634880, 194634825728, 194745964800, 194852052096, 194953087616,
  195049071360, 195140003328, 195225883520, 195306711936, 195382488576, 195453213440, 195518886528, 195579507840, 195635077376, 195685595136,
  195731061120, 195771475328, 195806837760, 195837148416, 195862407296, 195882614400, 195897769728, 195907873280, 195912925056, 195912925056,
  195907873280, 195897769728, 195882614400, 195862407296, 195837148416, 195806837760, 195771475328, 195731061120, 195685595136, 195635077376,
  195579507840, 195518886528, 195453213440, 195382488576, 195306711936, 195225883520, 195140003328, 195049071360, 194953087616, 194852052096,
  194745964800, 194634825728, 194518634880, 194397392256, 194271097856, 194139751680, 194003353728, 193861904000, 193715402496, 193563849216,
  193407244160, 193245587328, 193078878720, 192907118336, 192730306176, 192548442240, 192361526528, 192169559040, 191972539776, 191770468736,
  191563345920, 191351171328, 191133944960, 190911666816, 190684336896, 190451955200, 190214521728, 189972036480, 189724499456, 189471910656,
  189214270080, 188951577728, 188683833600, 188411037696, 188133190016, 187850290560, 187562339328, 187269336320, 186971281536, 186668174976,
  186360016640, 186046806528, 185728544640, 185405230976, 185076865536, 184743448320, 184404979328, 184061458560, 183712886016, 183359261696,
  183000585600, 182636857728, 182268078080, 181894246656, 181515363456, 181131428480, 180742441728, 180348403200, 179949312896, 179545170816,
  179135976960, 178721731328, 178302433920, 177878084736, 177448683776, 177014231040, 176574726528, 176130170240, 175680562176, 175225902336,
  174766190720, 174301427328, 173831612160, 173356745216, 172876826496, 172391856000, 171901833728, 171406759680, 170906633856, 170401456256,
  169891226880, 169375945728, 168855612800, 168330228096, 167799791616, 167264303360, 166723763328, 166178171520, 165627527936, 165071832576,
  164511085440, 163945286528, 163374435840, 162798533376, 162217579136, 161631573120, 161040515328, 160444405760, 159843244416, 159237031296,
  158625766400, 158009449728, 157388081280, 156761661056, 156130189056, 155493665280, 154852089728, 154205462400, 153553783296, 152897052416,
  152235269760, 151568435328, 150896549120, 150219611136, 149537621376, 148850579840, 148158486528, 147461341440, 146759144576, 146051895936,
  145339595520, 144622243328, 143899839360, 143172383616, 142439876096, 141702316800, 140959705728, 140212042880, 139459328256, 138701561856,
  137938743680, 137170873728, 136397952000, 135619978496, 134836953216, 134048876160, 133255747328, 132457566720, 131654334336, 130846050176,
  130032714240, 129214326528, 128390887040, 127562395776, 126728852736, 125890257920, 125046611328, 124197912960, 123344162816, 122485360896,
  121621507200, 120752601728, 119878644480, 118999635456, 118115574656, 117226462080, 116332297728, 115433081600, 114528813696, 113619494016,
  112705122560, 111785699328, 110861224320, 109931697536, 108997118976, 108057488640, 107112806528, 106163072640, 105208286976, 104248449536,
  103283560320, 102313619328, 101338626560, 100358582016, 99373485696, 98383337600, 97388137728, 96387886080, 95382582656, 94372227456,
  93356820480, 92336361728, 91310851200, 90280288896, 89244674816, 88204008960, 87158291328, 86107521920, 85051700736, 83990827776,
  82924903040, 81853926528, 80777898240, 79696818176, 78610686336, 77519502720, 76423267328, 75321980160, 74215641216, 73104250496,
  71987808000, 70866313728, 69739767680, 68608169856, 67471520256, 66329818880, 65183065728, 64031260800, 62874404096, 61712495616,
  60545535360, 59373523328, 58196459520, 57014343936, 55827176576, 54634957440, 53437686528, 52235363840, 51027989376, 49815563136,
  48598085120, 47375555328, 46147973760, 44915340416, 43677655296, 42434918400, 41187129728, 39934289280, 38676397056, 37413453056,
  36145457280, 34872409728, 33594310400, 32311159296, 31022956416, 29729701760, 28431395328, 27128037120, 25819627136, 24506165376,
  23187651840, 21864086528, 20535469440, 19201800576, 17863079936, 16519307520, 15170483328, 13816607360, 12457679616, 11093700096,
  9724668800, 8350585728, 6971450880, 5587264256, 4198025856, 2803735680, 1404393728, 0]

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
[0, 201044851, 401370232, 600976150, 799862613, 998029628, 1195477203, 1392205347, 1588214067, 1783503371,
  1978073267, 2171923764, 2365054869, 2557466591, 2749158937, 2940131915, 3130385534, 3319919800, 3508734721, 3696830304,
  3884206556, 4070863484, 4256801094, 4442019392, 4626518383, 4810298072, 4993358463, 5175699560, 5357321366, 5538223884,
  5718407115, 5897871060, 6076615720, 6254641093, 6431947177, 6608533968, 6784401463, 6959549656, 7133978539, 7307688104,
  7480678340, 7652949236, 7824500778, 7995332951, 8165445738, 8334839122, 8503513084, 8671467605, 8838702664, 9005218241,
  9171014314, 9336090861, 9500447860, 9664085289, 9827003125, 9989201346, 10150679930, 10311438854, 10471478096, 10630797635,
  10789397450, 10947277520, 11104437825, 11260878345, 11416599063, 11571599960, 11725881019, 11879442225, 12032283562, 12184405016,
  12335806575, 12486488226, 12636449959, 12785691764, 12934213633, 13082015559, 13229097536, 13375459560, 13521101628, 13666023738,
  13810225890, 13953708084, 14096470324, 14238512613, 14379834957, 14520437363, 14660319840, 14799482398, 14937925049, 15075647806,
  15212650684, 15348933698, 15484496867, 15619340209, 15753463745, 15886867497, 16019551488, 16151515742, 16282760286, 16413285146,
  16543090351, 16672175930, 16800541914, 16928188335, 17055115225, 17181322617, 17306810546, 17431579047, 17555628157, 17678957912,
  17801568350, 17923459509, 18044631427, 18165084144, 18284817698, 18403832130, 18522127479, 18639703785, 18756561088, 18872699428,
  18988118845, 19102819378, 19216801066, 19330063947, 19442608059, 19554433439, 19665540124, 19775928148, 19885597546, 19994548350,
  20102780593, 20210294304, 20317089511, 20423166241, 20528524519, 20633164367, 20737085805, 20840288850, 20942773518, 21044539821,
  21145587768, 21245917366, 21345528616, 21444421518, 21542596067, 21640052254, 21736790065, 21832809483, 21928110485, 22022693044,
  22116557126, 22209702692, 22302129698, 22393838093, 22484827819, 22575098811, 22664650996, 22753484295, 22841598620, 22928993873,
  23015669949, 23101626731, 23186864093, 23271381898, 23355179997, 23438258228, 23520616417, 23602254375, 23683171899, 23763368768,
  23842844743, 23921599604, 23999633150, 24076945196, 24153535573, 24229404129, 24304550727, 24378975251, 24452677596, 24525657671,
  24597915400, 24669450721, 24740263585, 24810353957, 24879721815, 24948367149, 25016289960, 25083490263, 25149968082, 25215723454,
  25280756425, 25345067052, 25408655402, 25471521550, 25533665581, 25595087589, 25655787677, 25715765953, 25775022536, 25833557550,
  25891371127, 25948463405, 26004834529, 26060484650, 26115413923, 26169622509, 26223110574, 26275878288, 26327925825, 26379253364,
  26429861086, 26479749180, 26528917849, 26577367295, 26625097724, 26672109341, 26718402352, 26763976963, 26808833380, 26852971809,
  26896392459, 26939095538, 26981081252, 27022349804, 27062901395, 27102736223, 27141854482, 27180256364, 27217942057, 27254911743,
  27291165600, 27326703802, 27361526517, 27395633907, 27429026128, 27461703330, 27493665659, 27524913254, 27555446247, 27585264759,
  27614368905, 27642758788, 27670434504, 27697396137, 27723643762, 27749177442, 27773997228, 27798103160, 27821495266, 27844173560,
  27866138043, 27887388703, 27907925514, 27927748434, 27946857405, 27965252352, 27982933184, 27999899792, 28016152049, 28031689810,
  28046512908, 28060621157, 28074014350, 28086692258, 28098654630, 28109901190, 28120431637, 28130245647, 28139342867, 28147722917,
  28155385390, 28162329847, 28168555821, 28174062811, 28178850283, 28182917668, 28186264360, 28188889714, 28190793046, 28191973629,
  28192430691, 28192163416, 28191170938, 28189452340, 28187006651, 28183832843, 28179929826, 28175296447, 28169931483, 28163833639,
  28157001540, 28149433726, 28141128647, 28132084651, 28122299977, 28111772744, 28100500935, 28088482380, 28075714735, 28062195445,
  28047926634, 28032910469, 28017148998, 28000644107, 27983397730, 27965411762, 27946688782, 27927230008, 27907037267, 27886112348,
  27864457003, 27842072947, 27818961857, 27795125374, 27770565100, 27745282554, 27719279265, 27692556723, 27665116380, 27636959651,
  27608087913, 27578502457, 27548204584, 27517195556, 27485476597, 27453048893, 27419913541, 27386071649, 27351524286, 27316272483,
  27280317229, 27243659475, 27206300131, 27168240068, 27129480062, 27090020903, 27049863340, 27009008080, 26967455789, 26925207091,
  26882263242, 26838626016, 26794295778, 26749272963, 26703557848, 26657150664, 26610051717, 26562261148, 26513779052, 26464606210,
  26414742616, 26364188220, 26312942921, 26261006571, 26208378972, 26155059876, 26101049117, 26046346343, 25990951152, 25934863087,
  25878081777, 25820606655, 25762437099, 25703572575, 25644012344, 25583756053, 25522802991, 25461152234, 25398802796, 25335753628,
  25272003616, 25207551740, 25142396749, 25076537324, 25009972074, 24942699535, 24874718342, 24806026879, 24736623450, 24666506280,
  24595673773, 24524124123, 24451855033, 24378864537, 24305150479, 24230710436, 24155542202, 24079643124, 24003010843, 23925642446,
  23847535205, 23768686191, 23689092339, 23608750483, 23527657297, 23445809282, 23363202823, 23279834150, 23195699333, 23110794291,
  23025114724, 22938656336, 22851414437, 22763384129, 22674560293, 22584937575, 22494510369, 22403272804, 22311218721, 22218341659,
  22124634826, 22030091164, 21934703116, 21838462709, 21741361514, 21643390603, 21544540496, 21444801104, 21344161658, 21242610661,
  21140135695, 21036723354, 20932359087, 20827026997, 20720709598, 20613387449, 20505038706, 20395638458, 20285157009, 20174199911,
  20062775088, 19950869159, 19838463141, 19725564975, 19612171781, 19498374253, 19383998092, 19269123583, 19153747715, 19037867434,
  18921479646, 18804581212, 18687168951, 18569239636, 18450784093, 18331804908, 18212298714, 18092262093, 17971691579, 17850583651,
  17728928548, 17606728841, 17483980850, 17360680849, 17236825030, 17112403071, 16987417531, 16861864446, 16735739760, 16609039365,
  16481759086, 16353894679, 16225441829, 16096389221, 15966739328, 15836487612, 15705629455, 15574160156, 15442074934, 15309456695,
  15176373817, 15042644961, 14908279740, 14773257875, 14637573866, 14501237500, 14364227689, 14226538639, 14088259467, 13949288981,
  13809621000, 13669249248, 13528167288, 13386368564, 13243846398, 13100611088, 12956638472, 12811921428, 12666452640, 12520242662,
  12373265815, 12225514308, 12076998850, 11927692503, 11777644460, 11626807862, 11475154453, 11322675228, 11169360910, 11015202002,
  10860209614, 10704352834, 10547621382, 10390004716, 10231491957, 10072094415, 9911778077, 9750531087, 9588341256, 9425230326,
  9261169146, 9096092334, 8930040439, 8762986987, 8594894864, 8425789930, 8255612024, 8084396570, 7912069172, 7738651032,
  7564113358, 7388435327, 7211601030, 7033586193, 6854365338, 6673919569, 6492225251, 6309257884, 6124993744, 5939400521,
  5752474177, 5564159382, 5374424307, 5183235394, 4990556909, 4796350657, 4600576858, 4403191958, 4204150531, 4003403238,
  3800908632, 3596594851, 3390400095, 3182257336, 2972093053, 2759826556, 2545369419, 2328623081, 2109481982, 1887815027,
  1663481252, 1436318553, 1206137346, 972715109, 735780182, 495000786, 249956456, 0]

private def eVec130 : List Nat :=
[0, 8074065, 16125067, 24152801, 32157064, 40137655, 48094374, 56027020, 63935397, 71819308,
  79678558, 87512955, 95322304, 103106417, 110865103, 118598173, 126305443, 133986726, 141641838, 149270596,
  156872820, 164448330, 171996947, 179518494, 187012796, 194479678, 201918967, 209330492, 216714082, 224069569,
  231396786, 238695566, 245965744, 253207158, 260419646, 267603046, 274757201, 281881951, 288977142, 296042617,
  303078223, 310083807, 317059220, 324004311, 330918933, 337802938, 344656181, 351478519, 358269809, 365029910,
  371758683, 378455989, 385121691, 391755656, 398357748, 404927835, 411465788, 417971476, 424444771, 430885548,
  437293682, 443669048, 450011525, 456320993, 462597333, 468840428, 475050161, 481226418, 487369086, 493478055,
  499553213, 505594453, 511601667, 517574751, 523513601, 529418113, 535288188, 541123725, 546924628, 552690798,
  558422143, 564118568, 569779982, 575406293, 580997414, 586553256, 592073735, 597558764, 603008262, 608422147,
  613800339, 619142759, 624449331, 629719977, 634954626, 640153203, 645315638, 650441860, 655531802, 660585396,
  665602576, 670583280, 675527444, 680435006, 685305908, 690140091, 694937497, 699698071, 704421759, 709108508,
  713758267, 718370985, 722946614, 727485106, 731986416, 736450499, 740877311, 745266811, 749618958, 753933713,
  758211038, 762450896, 766653251, 770818071, 774945321, 779034971, 783086991, 787101351, 791078023, 795016983,
  798918203, 802781662, 806607335, 810395201, 814145241, 817857435, 821531765, 825168216, 828766771, 832327417,
  835850140, 839334929, 842781773, 846190662, 849561589, 852894545, 856189526, 859446525, 862665540, 865846567,
  868989604, 872094652, 875161711, 878190783, 881181870, 884134976, 887050106, 889927265, 892766462, 895567703,
  898330998, 901056358, 903743791, 906393312, 909004933, 911578668, 914114532, 916612541, 919072711, 921495062,
  923879611, 926226380, 928535391, 930806668, 933040239, 935236131, 937394375, 939515002, 941598047, 943643543,
  945651529, 947622043, 949555125, 951450816, 953309161, 955130205, 956913993, 958660574, 960369998, 962042314,
  963677576, 965275837, 966837152, 968361578, 969849171, 971299993, 972714101, 974091559, 975432429, 976736774,
  978004660, 979236154, 980431322, 981590233, 982712957, 983799565, 984850128, 985864719, 986843413, 987786283,
  988693405, 989564857, 990400716, 991201060, 991965970, 992695525, 993389806, 994048896, 994672878, 995261835,
  995815852, 996335014, 996819407, 997269118, 997684234, 998064844, 998411036, 998722899, 999000525, 999244004,
  999453428, 999628888, 999770477, 999878289, 999952417, 999992955, 1000000000, 999973646, 999913988, 999821125,
  999695152, 999536167, 999344268, 999119553, 998862122, 998572072, 998249505, 997894519, 997507216, 997087695,
  996636059, 996152409, 995636846, 995089472, 994510391, 993899705, 993257516, 992583929, 991879047, 991142973,
  990375813, 989577670, 988748648, 987888854, 986998391, 986077366, 985125883, 984144048, 983131968, 982089747,
  981017493, 979915311, 978783308, 977621590, 976430265, 975209438, 973959218, 972679710, 971371023, 970033263,
  968666537, 967270953, 965846619, 964393641, 962912128, 961402186, 959863924, 958297449, 956702868, 955080290,
  953429822, 951751571, 950045646, 948312154, 946551202, 944762899, 942947351, 941104666, 939234952, 937338316,
  935414966, 933465106, 931488941, 929486673, 927458503, 925404629, 923325251, 921220563, 919090762, 916936039,
  914756586, 912552595, 910324252, 908071747, 905795265, 903494989, 901171104, 898823790, 896453229, 894059598,
  891643076, 889203838, 886742059, 884257913, 881751571, 879223205, 876672983, 874101074, 871507645, 868892861,
  866256886, 863599884, 860922016, 858223443, 855504324, 852764817, 850005079, 847225265, 844425530, 841606028,
  838766909, 835908326, 833030428, 830133363, 827217279, 824282322, 821328637, 818356369, 815365660, 812356652,
  809329487, 806284303, 803221239, 800140433, 797042021, 793926139, 790792921, 787642500, 784475009, 781290580,
  778089341, 774871424, 771636955, 768386062, 765118872, 761835510, 758536101, 755220767, 751889632, 748542816,
  745180441, 741802626, 738409490, 735001151, 731577726, 728139330, 724686079, 721218088, 717735469, 714238335,
  710726798, 707200969, 703660957, 700106872, 696538821, 692956913, 689361254, 685751950, 682129105, 678492824,
  674843210, 671180365, 667504392, 663815392, 660113464, 656398709, 652671224, 648931108, 645178458, 641413370,
  637635940, 633846263, 630044433, 626230544, 622404688, 618566957, 614717443, 610856237, 606983428, 603099105,
  599203358, 595296273, 591377939, 587448442, 583507867, 579556301, 575593826, 571620528, 567636490, 563641794,
  559636521, 555620755, 551594575, 547558061, 543511293, 539454349, 535387309, 531310249, 527223248, 523136247,
  519049246, 514962245, 510875244, 506788243, 502701242, 498614241, 494527240, 490440239, 486353238, 482266236,
  478179234, 474092232, 470005230, 465918228, 461831226, 457744224, 453657222, 449570220, 445483218, 441396216,
  437309214, 433222212, 429135210, 425048208, 420961206, 416874204, 412787202, 408700200, 404613198, 400526196,
  396439194, 392352192, 388265190, 384178188, 380091186, 376004184, 371917182, 367830180, 363743178, 359656176,
  355569174, 351482172, 347395170, 343308168, 339221166, 335134164, 331047162, 326960160, 322873158, 318786156,
  314699154, 310612152, 306525150, 302438148, 298351146, 294264144, 290177142, 286090140, 282003138, 277916136,
  273829134, 269742132, 265655130, 261568128, 257481126, 253394124, 249307122, 245220120, 241133118, 237046116,
  232959114, 228872112, 224785110, 220698108, 216611106, 212524104, 208437102, 204350100, 200263098, 196176096,
  192089094, 188002092, 183915090, 179828088, 175741086, 171654084, 167567082, 163480080, 159393078, 155306076,
  151219074, 147132072, 143045070, 138958068, 134871066, 130784064, 126697062, 122610060, 118523058, 114436056,
  110349054, 106262052, 102175050, 98088048, 94001046, 89914044, 85827042, 81740040, 77653038, 73566036,
  69479034, 65392032, 61305030, 57218028, 53131026, 49044024, 44957022, 40870020, 36783018, 32696016,
  28609014, 24522012, 20435010, 16348008, 12261006, 8174004, 4087002, 0]

private def u130 : List Nat :=
[0, 201044852, 401370233, 600976151, 799862614, 998029629, 1195477204, 1392205348, 1588214068, 1783503372,
  1978073268, 2171923765, 2365054870, 2557466592, 2749158938, 2940131916, 3130385535, 3319919801, 3508734722, 3696830305,
  3884206557, 4070863485, 4256801095, 4442019393, 4626518384, 4810298073, 4993358464, 5175699561, 5357321367, 5538223885,
  5718407116, 5897871061, 6076615721, 6254641094, 6431947178, 6608533969, 6784401464, 6959549657, 7133978540, 7307688105,
  7480678341, 7652949237, 7824500779, 7995332952, 8165445739, 8334839123, 8503513085, 8671467606, 8838702665, 9005218242,
  9171014315, 9336090862, 9500447861, 9664085290, 9827003126, 9989201347, 10150679931, 10311438855, 10471478097, 10630797636,
  10789397451, 10947277521, 11104437826, 11260878346, 11416599064, 11571599961, 11725881020, 11879442226, 12032283563, 12184405017,
  12335806576, 12486488227, 12636449960, 12785691765, 12934213634, 13082015560, 13229097537, 13375459561, 13521101629, 13666023739,
  13810225891, 13953708085, 14096470325, 14238512614, 14379834958, 14520437364, 14660319841, 14799482399, 14937925050, 15075647807,
  15212650685, 15348933699, 15484496868, 15619340210, 15753463746, 15886867498, 16019551489, 16151515743, 16282760287, 16413285147,
  16543090352, 16672175931, 16800541915, 16928188336, 17055115226, 17181322618, 17306810547, 17431579048, 17555628158, 17678957913,
  17801568351, 17923459510, 18044631428, 18165084145, 18284817699, 18403832131, 18522127480, 18639703786, 18756561089, 18872699429,
  18988118846, 19102819379, 19216801067, 19330063948, 19442608060, 19554433440, 19665540125, 19775928149, 19885597547, 19994548351,
  20102780594, 20210294305, 20317089512, 20423166242, 20528524520, 20633164368, 20737085806, 20840288851, 20942773519, 21044539822,
  21145587769, 21245917367, 21345528617, 21444421519, 21542596068, 21640052255, 21736790066, 21832809484, 21928110486, 22022693045,
  22116557127, 22209702693, 22302129699, 22393838094, 22484827820, 22575098812, 22664650997, 22753484296, 22841598621, 22928993874,
  23015669950, 23101626732, 23186864094, 23271381899, 23355179998, 23438258229, 23520616418, 23602254376, 23683171900, 23763368769,
  23842844744, 23921599605, 23999633151, 24076945197, 24153535574, 24229404130, 24304550728, 24378975252, 24452677597, 24525657672,
  24597915401, 24669450722, 24740263586, 24810353958, 24879721816, 24948367150, 25016289961, 25083490264, 25149968083, 25215723455,
  25280756426, 25345067053, 25408655403, 25471521551, 25533665582, 25595087590, 25655787678, 25715765954, 25775022537, 25833557551,
  25891371128, 25948463406, 26004834530, 26060484651, 26115413924, 26169622510, 26223110575, 26275878289, 26327925826, 26379253365,
  26429861087, 26479749181, 26528917850, 26577367296, 26625097725, 26672109342, 26718402353, 26763976964, 26808833381, 26852971810,
  26896392460, 26939095539, 26981081253, 27022349805, 27062901396, 27102736224, 27141854483, 27180256365, 27217942058, 27254911744,
  27291165601, 27326703803, 27361526518, 27395633908, 27429026129, 27461703331, 27493665660, 27524913255, 27555446248, 27585264760,
  27614368906, 27642758789, 27670434505, 27697396138, 27723643763, 27749177443, 27773997229, 27798103161, 27821495267, 27844173561,
  27866138044, 27887388704, 27907925515, 27927748435, 27946857406, 27965252353, 27982933185, 27999899793, 28016152050, 28031689811,
  28046512909, 28060621158, 28074014351, 28086692259, 28098654631, 28109901191, 28120431638, 28130245648, 28139342868, 28147722918,
  28155385391, 28162329848, 28168555822, 28174062812, 28178850284, 28182917669, 28186264361, 28188889715, 28190793047, 28191973630,
  28192430692, 28192163417, 28191170939, 28189452341, 28187006652, 28183832844, 28179929827, 28175296448, 28169931484, 28163833640,
  28157001541, 28149433727, 28141128648, 28132084652, 28122299978, 28111772745, 28100500936, 28088482381, 28075714736, 28062195446,
  28047926635, 28032910470, 28017148999, 28000644108, 27983397731, 27965411763, 27946688783, 27927230009, 27907037268, 27886112349,
  27864457004, 27842072948, 27818961858, 27795125375, 27770565101, 27745282555, 27719279266, 27692556724, 27665116381, 27636959652,
  27608087914, 27578502458, 27548204585, 27517195557, 27485476598, 27453048894, 27419913542, 27386071650, 27351524287, 27316272484,
  27280317230, 27243659476, 27206300132, 27168240069, 27129480063, 27090020904, 27049863341, 27009008081, 26967455790, 26925207092,
  26882263243, 26838626017, 26794295779, 26749272964, 26703557849, 26657150665, 26610051718, 26562261149, 26513779053, 26464606211,
  26414742617, 26364188221, 26312942922, 26261006572, 26208378973, 26155059877, 26101049118, 26046346344, 25990951153, 25934863088,
  25878081778, 25820606656, 25762437100, 25703572576, 25644012345, 25583756054, 25522802992, 25461152235, 25398802797, 25335753629,
  25272003617, 25207551741, 25142396750, 25076537325, 25009972075, 24942699536, 24874718343, 24806026880, 24736623451, 24666506281,
  24595673774, 24524124124, 24451855034, 24378864538, 24305150480, 24230710437, 24155542203, 24079643125, 24003010844, 23925642447,
  23847535206, 23768686192, 23689092340, 23608750484, 23527657298, 23445809283, 23363202824, 23279834151, 23195699334, 23110794292,
  23025114725, 22938656337, 22851414438, 22763384130, 22674560294, 22584937576, 22494510370, 22403272805, 22311218722, 22218341660,
  22124634827, 22030091165, 21934703117, 21838462710, 21741361515, 21643390604, 21544540497, 21444801105, 21344161659, 21242610662,
  21140135696, 21036723355, 20932359088, 20827026998, 20720709599, 20613387450, 20505038707, 20395638459, 20285157010, 20174199912,
  20062775089, 19950869160, 19838463142, 19725564976, 19612171782, 19498374254, 19383998093, 19269123584, 19153747716, 19037867435,
  18921479647, 18804581213, 18687168952, 18569239637, 18450784094, 18331804909, 18212298715, 18092262094, 17971691580, 17850583652,
  17728928549, 17606728842, 17483980851, 17360680850, 17236825031, 17112403072, 16987417532, 16861864447, 16735739761, 16609039366,
  16481759087, 16353894680, 16225441830, 16096389222, 15966739329, 15836487613, 15705629456, 15574160157, 15442074935, 15309456696,
  15176373818, 15042644962, 14908279741, 14773257876, 14637573867, 14501237501, 14364227690, 14226538640, 14088259468, 13949288982,
  13809621001, 13669249249, 13528167289, 13386368565, 13243846399, 13100611089, 12956638473, 12811921429, 12666452641, 12520242663,
  12373265816, 12225514309, 12076998851, 11927692504, 11777644461, 11626807863, 11475154454, 11322675229, 11169360911, 11015202003,
  10860209615, 10704352835, 10547621383, 10390004717, 10231491958, 10072094416, 9911778078, 9750531088, 9588341257, 9425230327,
  9261169147, 9096092335, 8930040440, 8762986988, 8594894865, 8425789931, 8255612025, 8084396571, 7912069173, 7738651033,
  7564113359, 7388435328, 7211601031, 7033586194, 6854365339, 6673919570, 6492225252, 6309257885, 6124993745, 5939400522,
  5752474178, 5564159383, 5374424308, 5183235395, 4990556910, 4796350658, 4600576859, 4403191959, 4204150532, 4003403239,
  3800908633, 3596594852, 3390400096, 3182257337, 2972093054, 2759826557, 2545369420, 2328623082, 2109481983, 1887815028,
  1663481253, 1436318554, 1206137347, 972715110, 735780183, 495000787, 249956457, 0]

private def c169_out : List Nat :=
[0, 184530751, 368417492, 551659905, 734257673, 916210482, 1097518018, 1278179971, 1458196032, 1637565895,
  1816289255, 1994365810, 2171795258, 2348577302, 2524711644, 2700197991, 2875036049, 3049225528, 3222766139, 3395657596,
  3567899613, 3739491907, 3910434198, 4080726206, 4250367653, 4419358263, 4587697763, 4755385880, 4922422343, 5088806883,
  5254539233, 5419619127, 5584046300, 5747820490, 5910941434, 6073408873, 6235222548, 6396382202, 6556887578, 6716738421,
  6875934477, 7034475494, 7192361219, 7349591401, 7506165790, 7662084137, 7817346193, 7971951710, 8125900441, 8279192139,
  8431826557, 8583803449, 8735122569, 8885783672, 9035786512, 9185130843, 9333816419, 9481842995, 9629210324, 9775918159,
  9921966252, 10067354356, 10212082222, 10356149600, 10499556240, 10642301889, 10784386294, 10925809201, 11066570353, 11206669492,
  11346106358, 11484880689, 11622992220, 11760440684, 11897225812, 12033347331, 12168804965, 12303598435, 12437727459, 12571191750,
  12703991018, 12836124968, 12967593300, 13098395709, 13228531885, 13358001512, 13486804267, 13614939821, 13742407838, 13869207974,
  13995339876, 14120803182, 14245597520, 14369722529, 14493177860, 14615963173, 14738078140, 14859522442, 14980295770, 15100397827,
  15219828325, 15338586984, 15456673534, 15574087713, 15690829268, 15806897956, 15922293541, 16037015796, 16151064501, 16264439446,
  16377140426, 16489167244, 16600519712, 16711197647, 16821200874, 16930529223, 17039182532, 17147160645, 17254463412, 17361090687,
  17467042332, 17572318213, 17676918202, 17780842175, 17884090013, 17986661603, 18088556835, 18189775603, 18290317806, 18390183347,
  18489372131, 18587884067, 18685719068, 18782877052, 18879357947, 18975161681, 19070288185, 19164737393, 19258509238, 19351603656,
  19444020583, 19535759957, 19626821719, 19717205810, 19806912171, 19895940743, 19984291467, 20071964283, 20158959131, 20245275948,
  20330914672, 20415875239, 20500157582, 20583761634, 20666687324, 20748934581, 20830503329, 20911393492, 20991604990, 21071137741,
  21149991660, 21228166656, 21305662636, 21382479500, 21458617145, 21534075463, 21608854340, 21682953656, 21756373285, 21829113095,
  21901172947, 21972552696, 22043252189, 22113271266, 22182609760, 22251267493, 22319244280, 22386539927, 22453154229, 22519086972,
  22584337932, 22648906873, 22712793549, 22775997701, 22838519058, 22900357337, 22961512241, 23021983460, 23081770668, 23140873525,
  23199291674, 23257024744, 23314072344, 23370434068, 23426109490, 23481098165, 23535399627, 23589013390, 23641938945, 23694175760,
  23745723278, 23796580916, 23846748065, 23896224086, 23945008313, 23993100046, 24040498553, 24087203066, 24133212781, 24178526852,
  24223144393, 24267064470, 24310286103, 24352808259, 24394629847, 24435749716, 24476166647, 24515879346, 24554886436, 24593186447,
  24630777801, 24667658792, 24703831319, 24739297622, 24774060091, 24808120542, 24841480770, 24874142523, 24906107554, 24937377593,
  24967954350, 24997839513, 25027034722, 25055541624, 25083361843, 25110496982, 25136948622, 25162718297, 25187807492, 25212217725,
  25235950548, 25259007381, 25281389595, 25303098651, 25324135960, 25344502941, 25364201132, 25383231850, 25401596363, 25419295945,
  25436331907, 25452705480, 25468417874, 25483470276, 25497863852, 25511599746, 25524679110, 25537103075, 25548872719, 25559989098,
  25570453277, 25580266298, 25589429245, 25597943116, 25605808790, 25613027189, 25619599211, 25625526287, 25630808806, 25635447632,
  25639443605, 25642797542, 25645510237, 25647582461, 25649014960, 25649808458, 25649963621, 25649481125, 25648361622, 25646605740,
  25644214084, 25641187233, 25637525706, 25633230034, 25628300722, 25622738250, 25616543074, 25609715586, 25602256189, 25594165262,
  25585443157, 25576090199, 25566106688, 25555492896, 25544249067, 25532375378, 25519872019, 25506739152, 25492976911, 25478585401,
  25463564698, 25447915368, 25431638379, 25414733620, 25397201036, 25379040454, 25360251669, 25340834535, 25320788783, 25300114109,
  25278810740, 25256878302, 25234316387, 25211124552, 25187302318, 25162849172, 25137764562, 25112048001, 25085698863, 25058716482,
  25031100153, 25002849238, 24973962951, 24944440463, 24914281015, 24883483692, 24852047876, 24819972675, 24787257034, 24753899853,
  24719899982, 24685256222, 24649967447, 24614032355, 24577449590, 24540217741, 24502335342, 24463801003, 24424613139, 24384770106,
  24344270196, 24303111841, 24261293309, 24218812491, 24175667531, 24131856426, 24087376967, 24042227109, 23996404464, 23949906868,
  23902731729, 23854876595, 23806338858, 23757115803, 23707204637, 23656602438, 23605306151, 23553312628, 23500618599, 23447220668,
  23393115318, 23338298862, 23282767610, 23226517566, 23169544570, 23111844288, 23053412198, 22994243579, 22934333502, 22873676809,
  22812268104, 22750101729, 22687171814, 22623472097, 22558995988, 22493736538, 22427686401, 22360837798, 22293182469, 22224711620,
  22155415880, 22085285156, 22014308577, 21942474373, 21869769715, 21796180525, 21721691189, 21646284199, 21569939622, 21492633432,
  21414937701, 21336912268, 21258584378, 21179859611, 21100736164, 21021207948, 20941277389, 20860942627, 20780201781, 20699052952,
  20617489831, 20535514870, 20453126109, 20370321565, 20287099237, 20203452580, 20119374963, 20034873430, 19949955107, 19864599382,
  19778799397, 19692571700, 19605909398, 19518815031, 19431310289, 19343359396, 19254955208, 19166100216, 19076801849, 18987047901,
  18896835942, 18806163503, 18715028108, 18623427236, 18531363441, 18438834175, 18345831684, 18252353312, 18158401647, 18063974000,
  17969078292, 17873701140, 17777823558, 17681453484, 17584588035, 17487317903, 17389468785, 17291120964, 17192271426, 17092917114,
  16993054931, 16892681735, 16791794341, 16690389520, 16588458093, 16486002644, 16383019802, 16279506147, 16175458207, 16070872459,
  15965739138, 15860060812, 15753833796, 15647054361, 15539718695, 15431816471, 15323350245, 15214316048, 15104709821, 14994527451,
  14883764758, 14772417495, 14660481341, 14547944976, 14434810869, 14321074477, 14206731176, 14091776261, 13976204946, 13860100131,
  13743530189, 13626313775, 13508460496, 13389950068, 13270776984, 13150951025, 13030451097, 12909271400, 12787501044, 12665038830,
  12541878570, 12418013981, 12293438618, 12168145918, 12042129195, 11915398740, 11787930381, 11659716989, 11530751239, 11401043677,
  11270568613, 11139318249, 11007303282, 10874496765, 10740947881, 10606609759, 10471454134, 10335471988, 10198654032, 10060990758,
  9922493263, 9783130622, 9642892541, 9501768466, 9359747501, 9216840943, 9073014762, 8928257086, 8782555710, 8635932358,
  8488357861, 8339766818, 8190199757, 8039630184, 7888020964, 7735397932, 7581700905, 7426965282, 7271116641, 7114176156,
  6956115006, 6796912338, 6636552210, 6475010314, 6312261137, 6148285743, 5983060457, 5816560736, 5648762810, 5479634318,
  5309171171, 5137317981, 4964042858, 4789312178, 4613090135, 4435338457, 4256017279, 4075082953, 3892489951, 3708188821,
  3522137991, 3334265458, 3144509264, 2952802203, 2759070547, 2563233372, 2365201975, 2164877471, 1962153908, 1756899715,
  1548973329, 1338211880, 1124424760, 907388015, 686827837, 462408865, 233703471, 0]

private def c170_out : List Nat :=
[0, 172194851, 343775952, 514743220, 685096572, 854835925, 1023961196, 1192472301, 1360369157, 1527651678,
  1694319780, 1860373376, 2025812381, 2190636707, 2354846266, 2518440970, 2681420728, 2843785449, 3005535041, 3166669410,
  3327188460, 3487092095, 3646380217, 3805052726, 3963109520, 4120550494, 4277375543, 4433584559, 4589177431, 4744154045,
  4898514286, 5052258035, 5205385171, 5357895568, 5509789099, 5661065632, 5811725032, 5961767159, 6111191870, 6259999017,
  6408188448, 6555760006, 6702713528, 6849048847, 6994765788, 7139864172, 7284343812, 7428204515, 7571446080, 7714068297,
  7856070949, 7997453827, 8138216735, 8278359487, 8417881913, 8556783850, 8695065146, 8832725657, 8969765250, 9106183800,
  9241981192, 9377157318, 9511712079, 9645645385, 9778957154, 9911647312, 10043715793, 10175162539, 10305987498, 10436190627,
  10565771889, 10694731256, 10823068704, 10950784218, 11077877788, 11204349412, 11330199095, 11455426847, 11580032686, 11704016633,
  11827378717, 11950118972, 12072237436, 12193734154, 12314609174, 12434862551, 12554494343, 12673504613, 12791893430, 12909660865,
  13026806995, 13143331900, 13259235666, 13374518380, 13489180135, 13603221026, 13716641151, 13829440615, 13941619523, 14053177983,
  14164116105, 14274434003, 14384131793, 14493209594, 14601667526, 14709505712, 14816724277, 14923323347, 15029303050, 15134663516,
  15239404876, 15343527263, 15447030810, 15549915651, 15652181921, 15753829757, 15854859295, 15955270671, 16055064022, 16154239486,
  16252797199, 16350737298, 16448059920, 16544765200, 16640853275, 16736324278, 16831178344, 16925415604, 17019036190, 17112040232,
  17204427858, 17296199198, 17387354386, 17477893552, 17567816825, 17657124330, 17745816190, 17833892525, 17921353451, 18008199082,
  18094429529, 18180044901, 18265045302, 18349430832, 18433201586, 18516357655, 18598899125, 18680826078, 18762138590, 18842836731,
  18922920567, 19002390158, 19081245558, 19159486814, 19237113969, 19314127058, 19390526112, 19466311155, 19541482204, 19616039268,
  19689982348, 19763311438, 19836026524, 19908127583, 19979614584, 20050487487, 20120746241, 20190390789, 20259421061, 20327836980,
  20395638456, 20462825390, 20529397674, 20595355185, 20660697791, 20725425347, 20789537695, 20853034666, 20915916076, 20978181729,
  21039831414, 21100864906, 21161281966, 21221082338, 21280265752, 21338831920, 21396780539, 21454111286, 21510823822, 21566917788,
  21622392807, 21677248480, 21731484389, 21785100095, 21838095135, 21890469023, 21942221248, 21993351275, 22043858542, 22093742459,
  22143002407, 22191637737, 22239647768, 22287031787, 22333789045, 22379918756, 22425420094, 22470292193, 22514534143, 22558144986,
  22601123715, 22643469269, 22685180528, 22726256310, 22766695364, 22806496363, 22845657896, 22884178456, 22922056430, 22959290070,
  22995880886, 23031830368, 23067140349, 23101812812, 23135849172, 23169250826, 23202019126, 23234155431, 23265661081, 23296537397,
  23326785682, 23356407192, 23385403192, 23413774927, 23441523624, 23468650490, 23495156686, 23521043329, 23546311569, 23570962593,
  23594997458, 23618417175, 23641222847, 23663415529, 23684996286, 23705966303, 23726326549, 23746077944, 23765221417, 23783757937,
  23801688393, 23819013657, 23835734580, 23851851994, 23867366711, 23882279553, 23896591322, 23910302770, 23923414629, 23935927643,
  23947842534, 23959160067, 23969880923, 23980005669, 23989534915, 23998469249, 24006809791, 24014556628, 24021710318, 24028271399,
  24034240388, 24039617780, 24044404050, 24048599650, 24052205010, 24055220505, 24057646523, 24059483428, 24060731564, 24061391251,
  24061462787, 24060946410, 24059842373, 24058150905, 24055872212, 24053006477, 24049553820, 24045514376, 24040888255, 24035675544,
  24029876304, 24023490571, 24016518357, 24008959648, 24000814363, 23992082436, 23982763776, 23972858263, 23962365752, 23951286070,
  23939619533, 23927366857, 23914527687, 23901101726, 23887088561, 23872487748, 23857298903, 23841521521, 23825155065, 23808199526,
  23790654299, 23772518746, 23753792198, 23734473949, 23714563261, 23694059359, 23672961535, 23651268941, 23628980694, 23606095872,
  23582613621, 23558532940, 23533852789, 23508572196, 23482690037, 23456205484, 23429117438, 23401424640, 23373125785, 23344219522,
  23314704452, 23284579249, 23253842412, 23222492390, 23190527578, 23157946316, 23124747022, 23090927921, 23056487180, 23021422904,
  22985733338, 22949416565, 22912470294, 22874892488, 22836680964, 22797833334, 22758347377, 22718220530, 22677450453, 22636034383,
  22593969697, 22551253619, 22507883265, 22463855676, 22419167766, 22373816317, 22327798020, 22281109445, 22233747038, 22185707127,
  22136985870, 22087579424, 22037483642, 21986694216, 21935206663, 21883016317, 21830118315, 21776507587, 21722178836, 21667126529,
  21611344875, 21554827871, 21497569127, 21439561926, 21380799195, 21321273469, 21260976850, 21199900966, 21138036913, 21075375214,
  21011905675, 20947617330, 20882498318, 20816535727, 20749715404, 20682021669, 20613436960, 20543941305, 20473510661, 20402692216,
  20331484230, 20259946542, 20188106398, 20115869377, 20043233675, 19970193205, 19896750391, 19822903374, 19748650273, 19673989189,
  19598913814, 19523426599, 19447525583, 19371208785, 19294474202, 19217315290, 19139725419, 19061711631, 18983281053, 18904413074,
  18825100835, 18745360883, 18665186327, 18584579706, 18503562709, 18422099561, 18340183118, 18257815872, 18175005250, 18091739047,
  18008014833, 17923830140, 17839182490, 17754069363, 17668493314, 17582451793, 17495937047, 17408946420, 17321482500, 17233542598,
  17145134635, 17056245228, 16966855391, 16876973062, 16786595358, 16695812971, 16604451599, 16512591524, 16420229731, 16327363165,
  16233988727, 16140103276, 16045703627, 15950786551, 15855342869, 15759375166, 15662880070, 15565854160, 15468293965, 15370195963,
  15271550387, 15172359807, 15072620537, 14972328847, 14871480926, 14770066448, 14668087967, 14565541516, 14462423034, 14358728409,
  14254453462, 14149593944, 14044145535, 13938096916, 13831450555, 13724201909, 13616346354, 13507879185, 13398795615, 13289178545,
  13179096348, 13068367679, 12957002146, 12844979463, 12732294124, 12618955910, 12504943727, 12390251775, 12274969164, 12158994695,
  12042322180, 11924945336, 11806857718, 11688052763, 11568523786, 11448281076, 11327300463, 11205574816, 11083096811, 10959876994,
  10835889676, 10711127057, 10585599836, 10459281064, 10332219925, 10204369549, 10075701669, 9946207268, 9815877057, 9684701528,
  9552691778, 9419816883, 9286066548, 9151430218, 9015896999, 8879478186, 8742139751, 8603869821, 8464656190, 8324520583,
  8183433831, 8041330533, 7898251217, 7754169390, 7609047915, 7462912629, 7315703348, 7167455471, 7018094576, 6867641837,
  6716068433, 6563353510, 6409481127, 6254426976, 6098165544, 5940677895, 5781940354, 5621928379, 5460618198, 5297977451,
  5134002049, 4968636604, 4801849227, 4633606292, 4463871995, 4292608062, 4119774629, 3945328048, 3769222791, 3591409407,
  3411846323, 3230461535, 3047193087, 2861973771, 2674729861, 2485380431, 2293836780, 2100000021, 1903764203, 1704997755,
  1503559114, 1299285410, 1091986035, 881437035, 667364602, 449433375, 227215726, 0]

private def c171_out : List Nat :=
[0, 167578964, 334561437, 500947414, 666736890, 831929858, 996526310, 1160526237, 1323929629, 1486736473,
  1648946757, 1810560465, 1971577581, 2131998086, 2291821960, 2451049181, 2609679725, 2767713565, 2925150673, 3081991017,
  3238234565, 3393881281, 3548931126, 3703384058, 3857240034, 4010499006, 4163160924, 4315225733, 4466693377, 4617563795,
  4767836922, 4917512689, 5066591024, 5215071849, 5362955083, 5510240639, 5656928426, 5803018347, 5948510300, 6093404177,
  6237699865, 6381397243, 6524496184, 6666996554, 6808898210, 6950201003, 7090904775, 7231009357, 7370514591, 7509420326,
  7647726422, 7785432750, 7922539191, 8059045635, 8194951980, 8330258132, 8464964006, 8599069523, 8732574613, 8865479212,
  8997783264, 9129486720, 9260589537, 9391091681, 9520993122, 9650293839, 9778993815, 9907093040, 10034591510, 10161489228,
  10287786201, 10413482442, 10538577970, 10663072809, 10786966990, 10910260548, 11032953523, 11155045960, 11276537908, 11397429422,
  11517720559, 11637411382, 11756501957, 11874992354, 11992882647, 12110172914, 12226863236, 12342953697, 12458444385, 12573335392,
  12687626811, 12801318740, 12914411279, 13026904529, 13138798596, 13250093589, 13360789617, 13470886792, 13580385227, 13689285038,
  13797586342, 13905289258, 14012393906, 14118900407, 14224808885, 14330119462, 14434832264, 14538947416, 14642465045, 14745385277,
  14847708240, 14949434060, 15050562866, 15151094785, 15251029944, 15350368470, 15449110490, 15547256130, 15644805516, 15741758772,
  15838116023, 15933877391, 16029042997, 16123612962, 16217587404, 16310966440, 16403750185, 16495938753, 16587532254, 16678530801,
  16768934509, 16858743490, 16947957853, 17036577704, 17124603145, 17212034276, 17298871192, 17385113984, 17470762742, 17555817552,
  17640278496, 17724145650, 17807419086, 17890098870, 17972185064, 18053677724, 18134576902, 18214882642, 18294594984, 18373713961,
  18452239601, 18530171925, 18607510947, 18684256675, 18760409112, 18835968253, 18910934087, 18985306594, 19059085746, 19132271508,
  19204863835, 19276862675, 19348267967, 19419079639, 19489297612, 19558921795, 19627952089, 19696388384, 19764230560, 19831478486,
  19898132021, 19964191011, 20029655291, 20094524683, 20158798997, 20222478031, 20285561569, 20348049381, 20409941223, 20471236837,
  20531935950, 20592038274, 20651543503, 20710451318, 20768761380, 20826473333, 20883586804, 20940101401, 20996016712, 21051332305,
  21106047727, 21160162506, 21213676144, 21266588122, 21318897896, 21370604896, 21421708526, 21472208163, 21522103155, 21571392819,
  21620076441, 21668153275, 21715622538, 21762483412, 21808735040, 21854376522, 21899406917, 21943825235, 21987630438, 22030821434,
  22073397073, 22115356143, 22156697364, 22197419381, 22237520754, 22276999950, 22315855329, 22354085121, 22391690725, 22428673525,
  22465034884, 22500776509, 22535900255, 22570407414, 22604299260, 22637577025, 22670241947, 22702295247, 22733738126, 22764571768,
  22794797313, 22824415909, 22853428685, 22881836753, 22909641205, 22936843091, 22963443413, 22989443211, 23014843559, 23039645405,
  23063849651, 23087457290, 23110469269, 23132886546, 23154710198, 23175941088, 23196580031, 23216627853, 23236085417, 23254953512,
  23273232906, 23290924348, 23308028570, 23324546284, 23340478213, 23355825060, 23370587479, 23384766105, 23398361584, 23411374543,
  23423805651, 23435655496, 23446924550, 23457613329, 23467722330, 23477252577, 23486204069, 23494577274, 23502372639, 23509590592,
  23516231539, 23522295867, 23527783940, 23532696102, 23537032642, 23540793862, 23543980042, 23546591440, 23548628293, 23550090816,
  23550979166, 23551293513, 23551034005, 23550200768, 23548793904, 23546813454, 23544259474, 23541131997, 23537431031, 23533156561,
  23528308547, 23522886924, 23516891603, 23510322430, 23503179264, 23495461940, 23487170266, 23478304025, 23468862971, 23458847347,
  23448257792, 23437093882, 23425355252, 23413041420, 23400151874, 23386686163, 23372643715, 23358023927, 23342826722, 23327051430,
  23310697350, 23293763748, 23276249856, 23258154872, 23239477961, 23220218352, 23200375137, 23179947373, 23158934078, 23137334338,
  23115147094, 23092371248, 23069005771, 23045049482, 23020501495, 22995360654, 22969625646, 22943295112, 22916367647, 22888841798,
  22860716186, 22831989259, 22802659414, 22772724996, 22742184295, 22711035678, 22679277322, 22646907345, 22613923806, 22580324901,
  22546108666, 22511272766, 22475815118, 22439733495, 22403025466, 22365688765, 22327720789, 22289119155, 22249881060, 22210003841,
  22169484682, 22128320662, 22086508782, 22044045921, 22000928825, 21957154150, 21912718431, 21867618082, 21821849397, 21775408504,
  21728291529, 21680494296, 21632012468, 21582841537, 21532976811, 21482413402, 21431146218, 21379169941, 21326479017, 21273067637,
  21218929782, 21164059047, 21108448702, 21052091664, 20994980460, 20937107187, 20878463470, 20819040404, 20758828518, 20697817625,
  20635996771, 20573354114, 20509876765, 20445550602, 20380359984, 20314287400, 20247312941, 20179412653, 20111126295, 20042452136,
  19973388436, 19903995034, 19834299176, 19764206441, 19693715026, 19622818842, 19551520314, 19479817583, 19407708769, 19335191971,
  19262260882, 19188917953, 19115161223, 19040988711, 18966398415, 18891383789, 18815938204, 18740068702, 18663782410, 18587058717,
  18509890764, 18432295098, 18354264828, 18275802493, 18196929782, 18117610920, 18037838763, 17957615803, 17876949467, 17795827550,
  17714247622, 17632207215, 17549703851, 17466735010, 17383303247, 17299406012, 17215035552, 17130189211, 17044869577, 16959073962,
  16872810285, 16786065165, 16698819614, 16611081572, 16522848154, 16434210054, 16344992968, 16255277179, 16165059672, 16074337392,
  15983107240, 15891366075, 15799110712, 15706337922, 15613038526, 15519215109, 15424864299, 15329982675, 15234566767, 15138613051,
  15042111761, 14945065467, 14847470483, 14749323080, 14650619445, 14551349253, 14451515059, 14351112894, 14250138699, 14148588361,
  14046457700, 13943742468, 13840438345, 13736534012, 13632031937, 13526927577, 13421216308, 13314893425, 13207954141, 13100481357,
  12992543446, 12883959064, 12774737817, 12664859420, 12554318368, 12443124441, 12331256544, 12218708878, 12105570554, 11991740371,
  11877212142, 11761979584, 11646036252, 11529375583, 11411990892, 11293892468, 11175056141, 11055474781, 10935141062, 10814065531,
  10692222499, 10569604166, 10446221231, 10322046746, 10197129893, 10071423803, 9944900209, 9817550095, 9689364171, 9560332928,
  9430467464, 9299736855, 9168130806, 9035638762, 8902249829, 8767975303, 8632781154, 8496655510, 8359586165, 8221594844,
  8082652379, 7942693367, 7801758337, 7659820796, 7516843607, 7372852607, 7227787612, 7081684021, 6934467412, 6786158959,
  6636729841, 6486159205, 6334431108, 6181521244, 6027404098, 5872060735, 5715467481, 5557599792, 5398433897, 5237937436,
  5076106320, 4912885162, 4748242071, 4582143423, 4414553412, 4245433766, 4074744619, 3902442324, 3728481353, 3552812255,
  3375393457, 3196152955, 3015028793, 2831953763, 2646854139, 2459648995, 2270249630, 2078557157, 1884465626, 1687843464,
  1488549109, 1286419692, 1081264603, 872859890, 660931743, 445144802, 225071439, 0]

private def c172_m0 : List Nat :=
[0, 166066361, 331541932, 496426722, 660720738, 824423985, 987536468, 1150058189, 1311989148, 1473329345,
  1634078776, 1794237437, 1953805321, 2112782418, 2271168716, 2428964202, 2586168860, 2742782670, 2898805611, 3054237659,
  3209078786, 3363328962, 3516988153, 3670056322, 3822533430, 3974419432, 4125714281, 4276417925, 4426530309, 4576051372,
  4724981051, 4873319277, 5021065976, 5168221069, 5314784472, 5460756096, 5606135845, 5750923617, 5895119305, 6038722793,
  6181733960, 6324152675, 6465978801, 6607212191, 6747852690, 6887900150, 7027354433, 7166215409, 7304482956, 7442156963,
  7579237331, 7715723967, 7851616786, 7986915711, 8121620673, 8255731609, 8389248463, 8522171187, 8654499739, 8786234083,
  8917374191, 9047920041, 9177871616, 9307228906, 9435991906, 9564160617, 9691735047, 9818715208, 9945101118, 10070892799,
  10196090279, 10320693591, 10444702774, 10568117872, 10690938932, 10813166006, 10934799150, 11055838425, 11176283896, 11296135630,
  11415393699, 11534058179, 11652129148, 11769606689, 11886490887, 12002781830, 12118479610, 12233584320, 12348096059, 12462014926,
  12575341023, 12688074454, 12800215326, 12911763750, 13022719837, 13133083699, 13242855450, 13352035206, 13460623084, 13568619203,
  13676023683, 13782836646, 13889058212, 13994688505, 14099727648, 14204175765, 14308032981, 14411299421, 14513975209, 14616060471,
  14717555331, 14818459914, 14918774345, 15018498748, 15117633246, 15216177961, 15314133015, 15411498530, 15508274624, 15604461417,
  15700059025, 15795067564, 15889487148, 15983317889, 16076559897, 16169213280, 16261278144, 16352754595, 16443642743, 16533942694,
  16623654551, 16712778414, 16801314380, 16889262541, 16976622986, 17063395799, 17149581064, 17235178861, 17320189263, 17404612341,
  17488448159, 17571696776, 17654358247, 17736432621, 17817919941, 17898820245, 17979133566, 18058859929, 18137999354, 18216551854,
  18294517436, 18371896100, 18448687840, 18524892645, 18600510495, 18675541362, 18749985211, 18823841998, 18897111671, 18969794169,
  19041889422, 19113397352, 19184317870, 19254650879, 19324396271, 19393553927, 19462123720, 19530105510, 19597499149, 19664304474,
  19730521313, 19796149480, 19861188777, 19925638994, 19989499907, 20052771278, 20115452856, 20177544375, 20239045555, 20299956099,
  20360275695, 20420004016, 20479140716, 20537685433, 20595637786, 20652997375, 20709763782, 20765936569, 20821515277, 20876499426,
  20930888513, 20984682013, 21037879375, 21090480025, 21142483361, 21193888754, 21244695547, 21294903053, 21344510554, 21393517299,
  21441922502, 21489725340, 21536924953, 21583520440, 21629510855, 21674895208, 21719672458, 21763841513, 21807401222, 21850350373,
  21892687687, 21934411809, 21975521304, 22016014641, 22055890184, 22095146169, 22133783963, 22171804915, 22209210357, 22246001603,
  22282180306, 22317748270, 22352706738, 22387056936, 22420800047, 22453937261, 22486469751, 22518398671, 22549725159, 22580450309,
  22610575222, 22640100983, 22669028657, 22697359293, 22725093895, 22752233422, 22778778870, 22804731269, 22830091525, 22854860497,
  22879039136, 22902628348, 22925629047, 22948042269, 22969868836, 22991109523, 23011765116, 23031836438, 23051324238, 23070229245,
  23088552170, 23106293706, 23123454527, 23140035318, 23156036745, 23171459425, 23186303956, 23200570948, 23214260991, 23227374718,
  23239912680, 23251875316, 23263263107, 23274076516, 23284316529, 23293983113, 23303076703, 23311597713, 23319546538, 23326923551,
  23333729106, 23339963536, 23345627153, 23350720214, 23355242990, 23359195730, 23362578662, 23365391992, 23367635906, 23369310530,
  23370416006, 23370952452, 23370919965, 23370318619, 23369148427, 23367409418, 23365101596, 23362224943, 23358779416, 23354764949,
  23350181450, 23345028805, 23339306832, 23333015367, 23326154219, 23318723171, 23310721981, 23302150380, 23293008582, 23283297199,
  23273015783, 23262163946, 23250741184, 23238746963, 23226180810, 23213042131, 23199330304, 23185045226, 23170186208, 23154752528,
  23138743432, 23122158134, 23104995813, 23087255614, 23068936747, 23050038287, 23030559271, 23010498701, 22989855645, 22968629028,
  22946817734, 22924420718, 22901436783, 22877865025, 22853704273, 22828953199, 22803610429, 22777674544, 22751144078, 22724017638,
  22696293658, 22667970523, 22639046565, 22609520063, 22579389371, 22548652656, 22517308025, 22485353526, 22452787344, 22419607506,
  22385811669, 22351397740, 22316363484, 22280706463, 22244424404, 22207514696, 22169974951, 22131802360, 22092994254, 22053547813,
  22013460112, 21972728149, 21931348800, 21889318809, 21846634829, 21803293397, 21759290925, 21714623708, 21669287876, 21623279556,
  21576594576, 21529228604, 21481177136, 21432435487, 21382998776, 21332861920, 21282019610, 21230466304, 21178196205, 21125203308,
  21071481223, 21017023239, 20961822292, 20905870930, 20849161275, 20791684979, 20733433167, 20674396399, 20614564527, 20553926637,
  20492470932, 20430184576, 20367053505, 20303062145, 20238193063, 20172426441, 20105738438, 20038666071, 19971207634, 19903361396,
  19835125617, 19766560136, 19697692199, 19628427385, 19558763891, 19488695628, 19418225021, 19347350211, 19276069318, 19204380441,
  19132277273, 19059762265, 18986833456, 18913488865, 18839726490, 18765539785, 18690922121, 18615880540, 18540422169, 18464526397,
  18388186365, 18311418620, 18234216271, 18156581857, 18078537067, 18000046126, 17921101890, 17841706851, 17761868436, 17681574440,
  17600822433, 17519609947, 17437934504, 17355793584, 17273189742, 17190120428, 17106577889, 17022559469, 16938067756, 16853100062,
  16767664306, 16681747107, 16595329477, 16508419356, 16421013859, 16333203680, 16244814515, 16155926647, 16066537061, 15976642702,
  15886240471, 15795327227, 15703899785, 15611954916, 15519483442, 15426487946, 15332965057, 15238911354, 15144323367, 15049197572,
  14953524204, 14857305831, 14760538768, 14663219286, 14565343572, 14466901301, 14367895028, 14268320784, 14168174510, 14067452093,
  13966149353, 13864262042, 13761785840, 13658709428, 13555035274, 13450758835, 13345875487, 13240380525, 13134269162, 13027624299,
  12920514309, 12812757848, 12704364522, 12595314046, 12485600915, 12375234909, 12264194934, 12152475189, 12040164786, 11927162524,
  11813462216, 11699057579, 11583942168, 11468109420, 11351552650, 11234282147, 11116273741, 10997520302, 10878014505, 10757766895,
  10636751784, 10514961372, 10392406358, 10269059794, 10144970862, 10020092693, 9894397020, 9767874827, 9640516824, 9512313502,
  9383275959, 9253373271, 9122595143, 8990931020, 8858370008, 8724923403, 8590557175, 8455259452, 8319018028, 8181854628,
  8043740084, 7904608993, 7764501885, 7623392265, 7481242997, 7338079918, 7193842844, 7048567174, 6902178486, 6754697954,
  6606096757, 6456354042, 6305453867, 6153371924, 6000082699, 5845567258, 5689801925, 5532762157, 5374424183, 5214755644,
  5053752449, 4891359212, 4727544042, 4562273315, 4395511225, 4227219500, 4057358275, 3885883902, 3712750852, 3537909675,
  3361318798, 3182906217, 3002609976, 2820362867, 2636091164, 2449713941, 2261142497, 2070277946, 1877014336, 1681220095,
  1482753662, 1281452166, 1077124998, 869548206, 658447980, 443488960, 224243518, 0]

private def c172_out : List Nat :=
[0, 166064357, 331537931, 496420732, 660712766, 824414040, 987524557, 1150044320, 1311973330, 1473311585,
  1634059083, 1794215818, 1953781784, 2112756971, 2271141368, 2428934961, 2586137734, 2742749667, 2898770740, 3054200927,
  3209040202, 3363288534, 3516945890, 3670012233, 3822487522, 3974371714, 4125664762, 4276366613, 4426477213, 4575996501,
  4724924413, 4873260881, 5021005831, 5168159184, 5314720856, 5460690757, 5606068792, 5750854859, 5895048851, 6038650652,
  6181660140, 6324077186, 6465901652, 6607133391, 6747772248, 6887818075, 7027270734, 7166130095, 7304396036, 7442068447,
  7579147227, 7715632285, 7851523535, 7986820901, 8121524313, 8255633708, 8389149030, 8522070232, 8654397271, 8786130112,
  8917268726, 9047813091, 9177763190, 9307119014, 9435880558, 9564047823, 9691620816, 9818599549, 9944984040, 10070774312,
  10195970393, 10320572315, 10444580118, 10567993845, 10690813543, 10813039265, 10934671067, 11055709010, 11176153158, 11296003579,
  11415260345, 11533923531, 11651993216, 11769469482, 11886352415, 12002642103, 12118338637, 12233442111, 12347952623, 12461870273,
  12575195163, 12687927397, 12800067081, 12911614327, 13022569245, 13132931948, 13242702550, 13351881167, 13460467916, 13568462916,
  13675866286, 13782678148, 13888898624, 13994527836, 14099565908, 14204012964, 14307869128, 14411134525, 14513809281, 14615893520,
  14717387367, 14818290947, 14918604384, 15018327802, 15117461325, 15216005075, 15313959174, 15411323743, 15508098901, 15604284767,
  15699881459, 15794889091, 15889307778, 15983137631, 16076378761, 16169031275, 16261095280, 16352570882, 16443458190, 16533757311,
  16623468347, 16712591399, 16801126563, 16889073932, 16976433594, 17063205634, 17149390136, 17234987178, 17319996836, 17404419178,
  17488254270, 17571502171, 17654162935, 17736236611, 17817723243, 17898622869, 17978935520, 18058661223, 18137799997, 18216351855,
  18294316805, 18371694846, 18448485973, 18524690174, 18600307429, 18675337711, 18749780984, 18823637204, 18896906319, 18969588269,
  19041682983, 19113190383, 19184110381, 19254442878, 19324187767, 19393344930, 19461914239, 19529895554, 19597288727, 19664093596,
  19730309987, 19795937716, 19860976584, 19925426380, 19989286881, 20052557850, 20115239035, 20177330170, 20238830974, 20299741151,
  20360060390, 20419788362, 20478924722, 20537469107, 20595421137, 20652780413, 20709546516, 20765719007, 20821297428, 20876281299,
  20930670117, 20984463356, 21037660466, 21090260872, 21142263973, 21193669140, 21244475716, 21294683013, 21344290314, 21393296867,
  21441701886, 21489504550, 21536703997, 21583299326, 21629289592, 21674673804, 21719450922, 21763619853, 21807179446, 21850128490,
  21892465705, 21934189737, 21975299149, 22015792412, 22055667890, 22094923818, 22133561563, 22171582474, 22208987883, 22245779104,
  22281957791, 22317525747, 22352484214, 22386834419, 22420577545, 22453714782, 22486247302, 22518176261, 22549502795, 22580227999,
  22610352974, 22639878803, 22668806553, 22697137273, 22724871966, 22752011592, 22778557146, 22804509659, 22829870035, 22854639135,
  22878817909, 22902407262, 22925408110, 22947821488, 22969648218, 22990889075, 23011544844, 23031616350, 23051104340, 23070009544,
  23088332673, 23106074420, 23123235459, 23139816474, 23155818132, 23171241049, 23186085824, 23200353066, 23214043365, 23227157355,
  23239695587, 23251658499, 23263046572, 23273860269, 23284100576, 23293767461, 23302861358, 23311382681, 23319331825, 23326709163,
  23333515049, 23339749816, 23345413776, 23350507186, 23355030316, 23358983416, 23362366714, 23365180416, 23367424707, 23369099714,
  23370205579, 23370742420, 23370710333, 23370109393, 23368939613, 23367201021, 23364893622, 23362017397, 23358572303, 23354558274,
  23349975219, 23344823023, 23339101505, 23332810500, 23325949817, 23318519239, 23310518524, 23301947403, 23292806091, 23283095198,
  23272814278, 23261962942, 23250540685, 23238546975, 23225981337, 23212843179, 23199131877, 23184847329, 23169988846, 23154555706,
  23138547155, 23121962406, 23104800639, 23087060998, 23068742694, 23049844802, 23030366359, 23010306366, 22989663892, 22968437861,
  22946627158, 22924230737, 22901247401, 22877676247, 22853516104, 22828765642, 22803423489, 22777488226, 22750958386, 22723832575,
  22696109229, 22667786732, 22638863417, 22609337562, 22579207521, 22548471461, 22517127489, 22485173653, 22452608138, 22419428971,
  22385633809, 22351220559, 22316186986, 22280530652, 22244249284, 22207340271, 22169801224, 22131629335, 22092821936, 22053376205,
  22013289218, 21972557973, 21931179345, 21889150078, 21846466827, 21803126127, 21759124390, 21714457913, 21669122824, 21623115251,
  21576431021, 21529065802, 21481015091, 21432274202, 21382838255, 21332702166, 21281860627, 21230308095, 21178038774, 21125046658,
  21071325358, 21016868162, 20961668006, 20905717439, 20849008582, 20791533087, 20733282079, 20674246119, 20614415057, 20553777980,
  20492323092, 20430037556, 20366907308, 20302916774, 20238048521, 20172282731, 20105595564, 20038524032, 19971066431, 19903221029,
  19834986086, 19766421441, 19697554340, 19628290361, 19558627702, 19488560275, 19418090504, 19347216530, 19275936472, 19204248431,
  19132146098, 19059631925, 18986703952, 18913360196, 18839598656, 18765412787, 18690795958, 18615755213, 18540297678, 18464402741,
  18388063545, 18311296636, 18234095123, 18156461544, 18078417590, 17999927485, 17920984085, 17841589882, 17761752303, 17681459143,
  17600707972, 17519496322, 17437821715, 17355681631, 17273078624, 17190010146, 17106468443, 17022450859, 16937959982, 16852993123,
  16767558203, 16681641839, 16595225045, 16508315759, 16420911098, 16333101754, 16244713424, 16155826392, 16066437642, 15976544118,
  15886142723, 15795230315, 15703803709, 15611859676, 15519389037, 15426394377, 15332872323, 15238819456, 15144232304, 15049107344,
  14953434811, 14857217273, 14760451045, 14663132398, 14565257520, 14466816084, 14367810646, 14268237238, 14168091799, 14067370217,
  13966068312, 13864181837, 13761706471, 13658630894, 13554957576, 13450681972, 13345799460, 13240305334, 13134194807, 13027550780,
  12920441626, 12812686000, 12704293510, 12595243870, 12485531574, 12375166403, 12264127263, 12152408354, 12040098786, 11927097360,
  11813397888, 11698994087, 11583879512, 11468047600, 11351491665, 11234221998, 11116214427, 10997461823, 10877956861, 10757710087,
  10636695812, 10514906236, 10392352057, 10269006328, 10144918232, 10020040898, 9894346061, 9767824703, 9640467535, 9512265049,
  9383228342, 9253326489, 9122549196, 8990885909, 8858325732, 8724879962, 8590514569, 8455217681, 8318977093, 8181814529,
  8043700820, 7904570565, 7764464292, 7623355508, 7481207076, 7338044833, 7193808594, 7048533759, 6902145907, 6754666210,
  6606065849, 6456323969, 6305424629, 6153343521, 6000055132, 5845540526, 5689776028, 5532737095, 5374399957, 5214732253,
  5053729894, 4891337492, 4727523157, 4562253265, 4395492010, 4227201120, 4057340730, 3885867192, 3712734978, 3537894636,
  3361304594, 3182892849, 3002597443, 2820351170, 2636080302, 2449703915, 2261133307, 2070269591, 1877006816, 1681213411,
  1482747813, 1281447152, 1077120820, 869544863, 658445473, 443487289, 224242683, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 557 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 427 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 98190801 98951970 1000000 tailC_130_1024 427 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 282465551033 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    282465551033 * 761169 ^ 100 ≤ 1 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 557, (runPrimalTours 557 130 1024 100 (gsInitList180 557)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 557) (b := 130) (epsP := 1024) (s_sub_b := 427) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 98190801) (bp := 98951970) (p := 761169) (q := 1000000)
    (D := 1000000000) (A := 282465551033) (B := 1) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 557 169 44000 2 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 388) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 557 170 44000 3 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 387) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 557 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 386) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 557 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 385) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 557 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 385) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 557 172 44000 22 c171_out = c172_out := by
  have ha0 : runPrimalTours 557 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 557 172 44000 22 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 557 172 44000 t c171_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 557 172 44000 14 8 c171_out).trans
        ((congrArg (runPrimalTours 557 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 557 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 557 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 166064324 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 557 W14_D_FIN W14_EPS_172 (runCone 557 w14OuterCone c172_out) = 166064324 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 166064324 D24 (1410507 * 1410507) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 557 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 557 557 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 557 557 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 557, (gsSchedUQ24_180 557 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 557 w14OuterStages = (runPrimalTours 557 172 W14_EPS_172 22 (runPrimalTours 557 171 W14_EPS_172 4 (runPrimalTours 557 170 W14_EPS_172 3 (runPrimalTours 557 169 W14_EPS_172 2 (runPrimalTours 557 130 W14_EPS_PRE 100 (gsInitList180 557)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 557 w14OuterStages = (runPrimalTours 557 172 44000 22 (runPrimalTours 557 171 44000 4 (runPrimalTours 557 170 44000 3 (runPrimalTours 557 169 44000 2 (runPrimalTours 557 130 1024 100 (gsInitList180 557)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 557, (runPrimalTours 557 169 44000 2 (runPrimalTours 557 130 1024 100 (gsInitList180 557))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h_stage0_le r hr
  have h2 : ∀ r ≤ 557, (runPrimalTours 557 170 44000 3 (runPrimalTours 557 169 44000 2 (runPrimalTours 557 130 1024 100 (gsInitList180 557)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  have h3 : ∀ r ≤ 557, (runPrimalTours 557 171 44000 4 (runPrimalTours 557 170 44000 3 (runPrimalTours 557 169 44000 2 (runPrimalTours 557 130 1024 100 (gsInitList180 557))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 557 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 557) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 557) (le_refl 557)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 557) (le_refl 557)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 166064324 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 557 W14_D_FIN W14_EPS_172
            (runCone 557 w14OuterCone (gsSchedUQ24_180 557 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 557 W14_D_FIN W14_EPS_172 (runCone 557 w14OuterCone c172_out) := hmono_n
      _ = 166064324 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((166064324 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1410507 * 1410507 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
