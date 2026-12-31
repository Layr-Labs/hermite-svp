import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 526` Hermite Multiplier (`gamma = 1076896 / 10000 = 107.689600`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x5 -> 171x1 -> 172x24` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `157009666` (`gamma_exact = 107.689564 <= 107.689600`).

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
def W14_GAMMA_NUM : Nat := 1076896
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 5 W14_EPS_172
  , .primal 171 1 W14_EPS_172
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
[0, 1326091200, 2647130624, 3963118272, 5274054144, 6579938240, 7880770560, 9176551104, 10467279872, 11752956864,
  13033582080, 14309155520, 15579677184, 16845147072, 18105565184, 19360931520, 20611246080, 21856508864, 23096719872, 24331879104,
  25561986560, 26787042240, 28007046144, 29221998272, 30431898624, 31636747200, 32836544000, 34031289024, 35220982272, 36405623744,
  37585213440, 38759751360, 39929237504, 41093671872, 42253054464, 43407385280, 44556664320, 45700891584, 46840067072, 47974190784,
  49103262720, 50227282880, 51346251264, 52460167872, 53569032704, 54672845760, 55771607040, 56865316544, 57953974272, 59037580224,
  60116134400, 61189636800, 62258087424, 63321486272, 64379833344, 65433128640, 66481372160, 67524563904, 68562703872, 69595792064,
  70623828480, 71646813120, 72664745984, 73677627072, 74685456384, 75688233920, 76685959680, 77678633664, 78666255872, 79648826304,
  80626344960, 81598811840, 82566226944, 83528590272, 84485901824, 85438161600, 86385369600, 87327525824, 88264630272, 89196682944,
  90123683840, 91045632960, 91962530304, 92874375872, 93781169664, 94682911680, 95579601920, 96471240384, 97357827072, 98239361984,
  99115845120, 99987276480, 100853656064, 101714983872, 102571259904, 103422484160, 104268656640, 105109777344, 105945846272, 106776863424,
  107602828800, 108423742400, 109239604224, 110050414272, 110856172544, 111656879040, 112452533760, 113243136704, 114028687872, 114809187264,
  115584634880, 116355030720, 117120374784, 117880667072, 118635907584, 119386096320, 120131233280, 120871318464, 121606351872, 122336333504,
  123061263360, 123781141440, 124495967744, 125205742272, 125910465024, 126610136000, 127304755200, 127994322624, 128678838272, 129358302144,
  130032714240, 130702074560, 131366383104, 132025639872, 132679844864, 133328998080, 133973099520, 134612149184, 135246147072, 135875093184,
  136498987520, 137117830080, 137731620864, 138340359872, 138944047104, 139542682560, 140136266240, 140724798144, 141308278272, 141886706624,
  142460083200, 143028408000, 143591681024, 144149902272, 144703071744, 145251189440, 145794255360, 146332269504, 146865231872, 147393142464,
  147916001280, 148433808320, 148946563584, 149454267072, 149956918784, 150454518720, 150947066880, 151434563264, 151917007872, 152394400704,
  152866741760, 153334031040, 153796268544, 154253454272, 154705588224, 155152670400, 155594700800, 156031679424, 156463606272, 156890481344,
  157312304640, 157729076160, 158140795904, 158547463872, 158949080064, 159345644480, 159737157120, 160123617984, 160505027072, 160881384384,
  161252689920, 161618943680, 161980145664, 162336295872, 162687394304, 163033440960, 163374435840, 163710378944, 164041270272, 164367109824,
  164687897600, 165003633600, 165314317824, 165619950272, 165920530944, 166216059840, 166506536960, 166791962304, 167072335872, 167347657664,
  167617927680, 167883145920, 168143312384, 168398427072, 168648489984, 168893501120, 169133460480, 169368368064, 169598223872, 169823027904,
  170042780160, 170257480640, 170467129344, 170671726272, 170871271424, 171065764800, 171255206400, 171439596224, 171618934272, 171793220544,
  171962455040, 172126637760, 172285768704, 172439847872, 172588875264, 172732850880, 172871774720, 173005646784, 173134467072, 173258235584,
  173376952320, 173490617280, 173599230464, 173702791872, 173801301504, 173894759360, 173983165440, 174066519744, 174144822272, 174218073024,
  174286272000, 174349419200, 174407514624, 174460558272, 174508550144, 174551490240, 174589378560, 174622215104, 174649999872, 174672732864,
  174690414080, 174703043520, 174710621184, 174713147072, 174710621184, 174703043520, 174690414080, 174672732864, 174649999872, 174622215104,
  174589378560, 174551490240, 174508550144, 174460558272, 174407514624, 174349419200, 174286272000, 174218073024, 174144822272, 174066519744,
  173983165440, 173894759360, 173801301504, 173702791872, 173599230464, 173490617280, 173376952320, 173258235584, 173134467072, 173005646784,
  172871774720, 172732850880, 172588875264, 172439847872, 172285768704, 172126637760, 171962455040, 171793220544, 171618934272, 171439596224,
  171255206400, 171065764800, 170871271424, 170671726272, 170467129344, 170257480640, 170042780160, 169823027904, 169598223872, 169368368064,
  169133460480, 168893501120, 168648489984, 168398427072, 168143312384, 167883145920, 167617927680, 167347657664, 167072335872, 166791962304,
  166506536960, 166216059840, 165920530944, 165619950272, 165314317824, 165003633600, 164687897600, 164367109824, 164041270272, 163710378944,
  163374435840, 163033440960, 162687394304, 162336295872, 161980145664, 161618943680, 161252689920, 160881384384, 160505027072, 160123617984,
  159737157120, 159345644480, 158949080064, 158547463872, 158140795904, 157729076160, 157312304640, 156890481344, 156463606272, 156031679424,
  155594700800, 155152670400, 154705588224, 154253454272, 153796268544, 153334031040, 152866741760, 152394400704, 151917007872, 151434563264,
  150947066880, 150454518720, 149956918784, 149454267072, 148946563584, 148433808320, 147916001280, 147393142464, 146865231872, 146332269504,
  145794255360, 145251189440, 144703071744, 144149902272, 143591681024, 143028408000, 142460083200, 141886706624, 141308278272, 140724798144,
  140136266240, 139542682560, 138944047104, 138340359872, 137731620864, 137117830080, 136498987520, 135875093184, 135246147072, 134612149184,
  133973099520, 133328998080, 132679844864, 132025639872, 131366383104, 130702074560, 130032714240, 129358302144, 128678838272, 127994322624,
  127304755200, 126610136000, 125910465024, 125205742272, 124495967744, 123781141440, 123061263360, 122336333504, 121606351872, 120871318464,
  120131233280, 119386096320, 118635907584, 117880667072, 117120374784, 116355030720, 115584634880, 114809187264, 114028687872, 113243136704,
  112452533760, 111656879040, 110856172544, 110050414272, 109239604224, 108423742400, 107602828800, 106776863424, 105945846272, 105109777344,
  104268656640, 103422484160, 102571259904, 101714983872, 100853656064, 99987276480, 99115845120, 98239361984, 97357827072, 96471240384,
  95579601920, 94682911680, 93781169664, 92874375872, 91962530304, 91045632960, 90123683840, 89196682944, 88264630272, 87327525824,
  86385369600, 85438161600, 84485901824, 83528590272, 82566226944, 81598811840, 80626344960, 79648826304, 78666255872, 77678633664,
  76685959680, 75688233920, 74685456384, 73677627072, 72664745984, 71646813120, 70623828480, 69595792064, 68562703872, 67524563904,
  66481372160, 65433128640, 64379833344, 63321486272, 62258087424, 61189636800, 60116134400, 59037580224, 57953974272, 56865316544,
  55771607040, 54672845760, 53569032704, 52460167872, 51346251264, 50227282880, 49103262720, 47974190784, 46840067072, 45700891584,
  44556664320, 43407385280, 42253054464, 41093671872, 39929237504, 38759751360, 37585213440, 36405623744, 35220982272, 34031289024,
  32836544000, 31636747200, 30431898624, 29221998272, 28007046144, 26787042240, 25561986560, 24331879104, 23096719872, 21856508864,
  20611246080, 19360931520, 18105565184, 16845147072, 15579677184, 14309155520, 13033582080, 11752956864, 10467279872, 9176551104,
  7880770560, 6579938240, 5274054144, 3963118272, 2647130624, 1326091200, 0]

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
[0, 189957342, 379195397, 567714163, 755513637, 942593814, 1128954689, 1314596255, 1499518502, 1683721421,
  1867205000, 2049969224, 2232014079, 2413339549, 2593945615, 2773832260, 2952999463, 3131447205, 3309175465, 3486184221,
  3662473451, 3838043133, 4012893245, 4187023764, 4360434668, 4533125934, 4705097540, 4876349465, 5046881686, 5216694183,
  5385786935, 5554159922, 5721813125, 5888746525, 6054960104, 6220453846, 6385227734, 6549281754, 6712615891, 6875230132,
  7037124466, 7198298881, 7358753369, 7518487921, 7677502529, 7835797189, 7993371896, 8150226646, 8306361438, 8461776272,
  8616471149, 8770446071, 8923701043, 9076236070, 9228051159, 9379146319, 9529521560, 9679176894, 9828112334, 9976327894,
  10123823591, 10270599442, 10416655467, 10561991686, 10706608120, 10850504793, 10993681730, 11136138956, 11277876499, 11418894387,
  11559192649, 11698771316, 11837630419, 11975769991, 12113190066, 12249890678, 12385871862, 12521133654, 12655676092, 12789499212,
  12922603053, 13054987654, 13186653053, 13317599290, 13447826404, 13577334436, 13706123425, 13834193411, 13961544434, 14088176534,
  14214089749, 14339284119, 14463759683, 14587516478, 14710554541, 14832873908, 14954474615, 15075356695, 15195520182, 15314965107,
  15433691500, 15551699390, 15668988803, 15785559763, 15901412293, 16016546413, 16130962141, 16244659492, 16357638478, 16469899108,
  16581441388, 16692265321, 16802370906, 16911758138, 17020427007, 17128377501, 17235609602, 17342123287, 17447918528, 17552995293,
  17657353542, 17760993231, 17863914308, 17966116716, 18067600390, 18168365258, 18268411240, 18367738247, 18466346183, 18564234941,
  18661404406, 18757854451, 18853584938, 18948595719, 19042886633, 19136457505, 19229308146, 19321438352, 19412847903, 19503536561,
  19593504105, 19682750333, 19771275061, 19859078120, 19946159358, 20032518638, 20118155845, 20203070873, 20287263631, 20370734043,
  20453482046, 20535507593, 20616810648, 20697391188, 20777249204, 20856384698, 20934797684, 21012488186, 21089456241, 21165701895,
  21241225205, 21316026237, 21390105068, 21463461782, 21536096473, 21608009243, 21679200202, 21749669468, 21819417165, 21888443425,
  21956748386, 22024332193, 22091194996, 22157336952, 22222758221, 22287458969, 22351439366, 22414699586, 22477239807, 22539060211,
  22600160988, 22660542339, 22720204468, 22779147579, 22837371879, 22894877572, 22951664866, 23007733966, 23063085077, 23117718409,
  23171634170, 23224832566, 23277313801, 23329078075, 23380125586, 23430456528, 23480071093, 23528969468, 23577151837, 23624618377,
  23671369262, 23717404659, 23762724731, 23807329635, 23851219520, 23894394532, 23936854810, 23978600485, 24019631680, 24059948508,
  24099551074, 24138439472, 24176613788, 24214074096, 24250820458, 24286852927, 24322171542, 24356776331, 24390667308, 24423844474,
  24456307817, 24488057311, 24519092914, 24549414567, 24579022197, 24607915712, 24636095003, 24663559943, 24690310386, 24716346166,
  24741667098, 24766272974, 24790163565, 24813338619, 24835797861, 24857540991, 24878567683, 24898877585, 24918470318, 24937345473,
  24955502613, 24972941269, 24989660942, 25005661097, 25020941165, 25035500540, 25049338577, 25062454592, 25074847857, 25086517602,
  25097463009, 25107683213, 25117177298, 25125944292, 25133983166, 25141292832, 25147872136, 25153719855, 25158834693, 25163215276,
  25166860145, 25169767748, 25171936435, 25173364444, 25174049894, 25173990767, 25173184895, 25171629933, 25169323326, 25166267197,
  25162463714, 25157914926, 25152622718, 25146589023, 25139815737, 25132305439, 25124059348, 25115079289, 25105367053, 25094924391,
  25083753018, 25071854611, 25059230810, 25045883218, 25031813355, 25017022749, 25001512890, 24985285230, 24968341184, 24950682129,
  24932309356, 24913224165, 24893427819, 24872921543, 24851706522, 24829783853, 24807154644, 24783819964, 24759780843, 24735038271,
  24709593199, 24683446538, 24656599157, 24629051834, 24600805358, 24571860477, 24542217900, 24511878291, 24480842275, 24449111109,
  24416686566, 24383569010, 24349758878, 24315256445, 24280061944, 24244175680, 24207597794, 24170328381, 24132368221, 24093717310,
  24054375596, 24014342979, 23973619311, 23932204394, 23890097981, 23847299904, 23803809813, 23759627305, 23714751923, 23669183295,
  23622920855, 23575963982, 23528312140, 23479964592, 23430920984, 23381180604, 23330742529, 23279605774, 23227769289, 23175231960,
  23121992766, 23068050458, 23013403715, 22958051147, 22901991291, 22845222781, 22787744001, 22729553255, 22670648767, 22611028943,
  22550691975, 22489635568, 22427857754, 22365356379, 22302129019, 22238173468, 22173487073, 22108067475, 22041911761, 21975017203,
  21907380872, 21838999702, 21769870529, 21699990025, 21629354693, 21557960917, 21485804927, 21412882793, 21339190433, 21264723549,
  21189477843, 21113448627, 21036631002, 20959019849, 20880609814, 20801395290, 20721370408, 20640529008, 20558864628, 20476370477,
  20393039497, 20308864132, 20223836407, 20137947895, 20051189667, 19963552242, 19875025532, 19785598769, 19695260455, 19603998172,
  19511798513, 19418646929, 19324527522, 19229422806, 19133313340, 19036177280, 18937989715, 18838720949, 18738976534, 18638764393,
  18538071147, 18436877812, 18335192329, 18233011817, 18130426972, 18027263493, 17923601667, 17819438481, 17714770883, 17609595778,
  17503910027, 17397710448, 17290993816, 17183750955, 17075984453, 16967690942, 16858867004, 16749509172, 16639613927, 16529171506,
  16418184482, 16306649174, 16194561856, 16081918720, 15968709443, 15854936586, 15740596183, 15625684180, 15510196468, 15394128872,
  15277477148, 15160236981, 15042397056, 14923959846, 14804920813, 14685275338, 14565018721, 14444146181, 14322740624, 14200870428,
  14078354255, 13955201717, 13831392535, 13706921209, 13581797525, 13456000396, 13329524029, 13202457540, 13074699737, 12946244439,
  12817085370, 12687216092, 12556630050, 12425320567, 12293297940, 12160538006, 12027033644, 11892777538, 11757780243, 11622016078,
  11485477254, 11348174479, 11210080815, 11071245455, 10931621540, 10791180814, 10649914272, 10507812636, 10364866410, 10221086704,
  10076442607, 9930923837, 9784519854, 9637219777, 9489034918, 9339931263, 9189896955, 9038919806, 8887021558, 8734173061,
  8580308932, 8425469719, 8269628950, 8112749510, 7954857258, 7795892034, 7635889262, 7474774547, 7312569090, 7149244099,
  6984778751, 6819157136, 6652354981, 6484346809, 6315113723, 6144632088, 5972877404, 5799825947, 5625445406, 5449731745,
  5272629633, 5094107241, 4914131011, 4732665209, 4549671640, 4365110524, 4178938307, 3991109562, 3801574951, 3610293028,
  3417191929, 3222209856, 3025279780, 2826328180, 2625274365, 2422029911, 2216496256, 2008567840, 1798113568, 1584992475,
  1369042459, 1150073934, 927864379, 702142134, 472575421, 238743773, 0]

private def eVec130 : List Nat :=
[0, 8722578, 17417140, 26083446, 34721256, 43330335, 51910447, 60461360, 68982840, 77474659,
  85936589, 94368404, 102769879, 111140791, 119480920, 127790047, 136067955, 144314429, 152529254, 160712220,
  168863118, 176981738, 185067876, 193121327, 201141890, 209129364, 217083552, 225004256, 232891282, 240744439,
  248563536, 256348383, 264098796, 271814588, 279495578, 287141585, 294752430, 302327936, 309867930, 317372237,
  324840687, 332273112, 339669344, 347029219, 354352574, 361639248, 368889081, 376101918, 383277603, 390415984,
  397516908, 404580228, 411605795, 418593466, 425543097, 432454546, 439327675, 446162347, 452958425, 459715777,
  466434272, 473113780, 479754173, 486355326, 492917116, 499439420, 505922119, 512365096, 518768234, 525131419,
  531454539, 537737483, 543980145, 550182417, 556344194, 562465374, 568545857, 574585543, 580584334, 586542137,
  592458858, 598334404, 604168686, 609961617, 615713110, 621423081, 627091448, 632718129, 638303046, 643846122,
  649347281, 654806449, 660223556, 665598530, 670931303, 676221809, 681469983, 686675761, 691839082, 696959886,
  702038114, 707073712, 712066622, 717016793, 721924173, 726788712, 731610361, 736389074, 741124807, 745817515,
  750467156, 755073691, 759637081, 764157288, 768634277, 773068014, 777458467, 781805604, 786109396, 790369816,
  794586836, 798760431, 802890579, 806977256, 811020444, 815020121, 818976271, 822888878, 826757926, 830583402,
  834365294, 838103592, 841798285, 845449367, 849056830, 852620669, 856140881, 859617462, 863050413, 866439731,
  869785421, 873087487, 876345938, 879560782, 882732034, 885859707, 888943819, 891984389, 894981440, 897934996,
  900845083, 903711729, 906534965, 909314825, 912051341, 914744552, 917394497, 920001215, 922564751, 925085148,
  927562452, 929996713, 932387980, 934736306, 937041743, 939304348, 941524177, 943701289, 945835745, 947927606,
  949976936, 951983800, 953948264, 955870397, 957750268, 959587948, 961383510, 963137026, 964848573, 966518227,
  968146065, 969732167, 971276612, 972779483, 974240862, 975660833, 977039480, 978376891, 979673153, 980928354,
  982142583, 983315932, 984448491, 985540353, 986591613, 987602364, 988572702, 989502724, 990392526, 991242207,
  992051867, 992821605, 993551521, 994241718, 994892298, 995503364, 996075020, 996607371, 997100521, 997554578,
  997969647, 998345837, 998683256, 998982011, 999242213, 999463972, 999647397, 999792601, 999899694, 999968790,
  1000000000, 999993438, 999949219, 999867455, 999748263, 999591756, 999398051, 999167264, 998899510, 998594908,
  998253575, 997875627, 997461183, 997010361, 996523281, 996000060, 995440819, 994845676, 994214753, 993548169,
  992846044, 992108500, 991335657, 990527636, 989684559, 988806548, 987893724, 986946210, 985964127, 984947599,
  983896747, 982811695, 981692564, 980539479, 979352562, 978131937, 976877727, 975590054, 974269044, 972914819,
  971527503, 970107220, 968654094, 967168248, 965649807, 964098893, 962515632, 960900147, 959252562, 957573124,
  955862077, 954119666, 952346132, 950541713, 948706647, 946841171, 944945517, 943019919, 941064606, 939079808,
  937065750, 935022658, 932950756, 930850265, 928721404, 926564392, 924379446, 922166781, 919926609, 917659143,
  915364592, 913043164, 910695067, 908320505, 905919683, 903492801, 901040061, 898561662, 896057800, 893528672,
  890974472, 888395393, 885791626, 883163362, 880510788, 877834092, 875133459, 872409073, 869661117, 866889773,
  864095220, 861277636, 858437200, 855574086, 852688470, 849780524, 846850419, 843898328, 840924418, 837928857,
  834911812, 831873449, 828813931, 825733421, 822632080, 819510069, 816367547, 813204671, 810021598, 806818484,
  803595482, 800352746, 797090427, 793808676, 790507642, 787187474, 783848320, 780490324, 777113632, 773718388,
  770304735, 766872813, 763422764, 759954728, 756468841, 752965243, 749444068, 745905453, 742349531, 738776435,
  735186298, 731579251, 727955423, 724314944, 720657942, 716984544, 713294876, 709589064, 705867231, 702129501,
  698375995, 694606836, 690822144, 687022038, 683206637, 679376058, 675530418, 671669834, 667794420, 663904289,
  659999556, 656080333, 652146730, 648198860, 644236831, 640260752, 636270732, 632266877, 628249294, 624218089,
  620173367, 616115231, 612043785, 607959131, 603861370, 599750604, 595626932, 591490455, 587341269, 583179473,
  579005165, 574818440, 570619393, 566408120, 562184715, 557949271, 553701880, 549442635, 545183390, 540924145,
  536664900, 532405655, 528146410, 523887165, 519627920, 515368675, 511109430, 506850185, 502590940, 498331695,
  494072450, 489813205, 485553960, 481294715, 477035470, 472776225, 468516980, 464257735, 459998490, 455739245,
  451480000, 447220755, 442961510, 438702265, 434443020, 430183775, 425924530, 421665285, 417406040, 413146795,
  408887550, 404628305, 400369060, 396109815, 391850570, 387591325, 383332080, 379072835, 374813590, 370554345,
  366295100, 362035855, 357776610, 353517365, 349258120, 344998875, 340739630, 336480385, 332221140, 327961895,
  323702650, 319443405, 315184160, 310924915, 306665670, 302406425, 298147180, 293887935, 289628690, 285369445,
  281110200, 276850955, 272591710, 268332465, 264073220, 259813975, 255554730, 251295485, 247036240, 242776995,
  238517750, 234258505, 229999260, 225740015, 221480770, 217221525, 212962280, 208703035, 204443790, 200184545,
  195925300, 191666055, 187406810, 183147565, 178888320, 174629075, 170369830, 166110585, 161851340, 157592095,
  153332850, 149073605, 144814360, 140555115, 136295870, 132036625, 127777380, 123518134, 119258888, 114999642,
  110740396, 106481150, 102221904, 97962658, 93703412, 89444166, 85184920, 80925674, 76666428, 72407182,
  68147936, 63888690, 59629444, 55370198, 51110952, 46851706, 42592460, 38333214, 34073968, 29814722,
  25555476, 21296230, 17036984, 12777738, 8518492, 4259246, 0]

private def u130 : List Nat :=
[0, 189957343, 379195398, 567714164, 755513638, 942593815, 1128954690, 1314596256, 1499518503, 1683721422,
  1867205001, 2049969225, 2232014080, 2413339550, 2593945616, 2773832261, 2952999464, 3131447206, 3309175466, 3486184222,
  3662473453, 3838043135, 4012893247, 4187023766, 4360434670, 4533125936, 4705097542, 4876349467, 5046881688, 5216694185,
  5385786937, 5554159924, 5721813127, 5888746527, 6054960106, 6220453848, 6385227736, 6549281756, 6712615893, 6875230134,
  7037124468, 7198298883, 7358753372, 7518487924, 7677502532, 7835797192, 7993371899, 8150226649, 8306361441, 8461776275,
  8616471152, 8770446074, 8923701046, 9076236073, 9228051162, 9379146322, 9529521563, 9679176897, 9828112337, 9976327897,
  10123823594, 10270599445, 10416655470, 10561991689, 10706608123, 10850504796, 10993681734, 11136138960, 11277876503, 11418894391,
  11559192653, 11698771320, 11837630423, 11975769995, 12113190070, 12249890682, 12385871866, 12521133658, 12655676096, 12789499216,
  12922603057, 13054987658, 13186653057, 13317599294, 13447826408, 13577334440, 13706123429, 13834193415, 13961544438, 14088176538,
  14214089753, 14339284123, 14463759687, 14587516482, 14710554546, 14832873913, 14954474620, 15075356700, 15195520187, 15314965112,
  15433691505, 15551699395, 15668988808, 15785559768, 15901412298, 16016546418, 16130962146, 16244659497, 16357638483, 16469899113,
  16581441393, 16692265326, 16802370911, 16911758143, 17020427012, 17128377506, 17235609607, 17342123292, 17447918533, 17552995298,
  17657353547, 17760993236, 17863914313, 17966116721, 18067600395, 18168365263, 18268411245, 18367738252, 18466346188, 18564234946,
  18661404412, 18757854457, 18853584944, 18948595725, 19042886639, 19136457511, 19229308152, 19321438358, 19412847909, 19503536567,
  19593504111, 19682750339, 19771275067, 19859078126, 19946159364, 20032518644, 20118155851, 20203070879, 20287263637, 20370734049,
  20453482052, 20535507599, 20616810654, 20697391194, 20777249210, 20856384704, 20934797690, 21012488192, 21089456247, 21165701901,
  21241225211, 21316026243, 21390105074, 21463461788, 21536096479, 21608009249, 21679200208, 21749669474, 21819417171, 21888443431,
  21956748392, 22024332199, 22091195002, 22157336958, 22222758227, 22287458975, 22351439372, 22414699592, 22477239813, 22539060217,
  22600160994, 22660542345, 22720204474, 22779147585, 22837371885, 22894877578, 22951664872, 23007733972, 23063085083, 23117718415,
  23171634176, 23224832572, 23277313807, 23329078081, 23380125592, 23430456534, 23480071099, 23528969474, 23577151843, 23624618383,
  23671369268, 23717404665, 23762724737, 23807329641, 23851219526, 23894394538, 23936854816, 23978600491, 24019631686, 24059948514,
  24099551080, 24138439478, 24176613794, 24214074102, 24250820464, 24286852933, 24322171548, 24356776337, 24390667314, 24423844480,
  24456307823, 24488057317, 24519092920, 24549414573, 24579022203, 24607915718, 24636095009, 24663559949, 24690310392, 24716346172,
  24741667104, 24766272980, 24790163571, 24813338625, 24835797867, 24857540997, 24878567689, 24898877591, 24918470324, 24937345479,
  24955502619, 24972941275, 24989660948, 25005661103, 25020941171, 25035500546, 25049338583, 25062454598, 25074847863, 25086517608,
  25097463015, 25107683219, 25117177304, 25125944298, 25133983172, 25141292838, 25147872142, 25153719861, 25158834699, 25163215282,
  25166860151, 25169767754, 25171936441, 25173364450, 25174049900, 25173990773, 25173184901, 25171629939, 25169323332, 25166267203,
  25162463720, 25157914932, 25152622724, 25146589029, 25139815743, 25132305445, 25124059354, 25115079295, 25105367059, 25094924397,
  25083753024, 25071854617, 25059230816, 25045883224, 25031813361, 25017022755, 25001512896, 24985285236, 24968341190, 24950682135,
  24932309362, 24913224171, 24893427825, 24872921549, 24851706528, 24829783859, 24807154650, 24783819970, 24759780849, 24735038277,
  24709593205, 24683446544, 24656599163, 24629051840, 24600805364, 24571860483, 24542217906, 24511878297, 24480842281, 24449111115,
  24416686572, 24383569016, 24349758884, 24315256451, 24280061950, 24244175686, 24207597800, 24170328387, 24132368227, 24093717316,
  24054375602, 24014342984, 23973619316, 23932204399, 23890097986, 23847299909, 23803809818, 23759627310, 23714751928, 23669183300,
  23622920860, 23575963987, 23528312145, 23479964597, 23430920989, 23381180609, 23330742534, 23279605779, 23227769294, 23175231965,
  23121992771, 23068050463, 23013403720, 22958051152, 22901991296, 22845222786, 22787744006, 22729553260, 22670648772, 22611028948,
  22550691980, 22489635573, 22427857759, 22365356384, 22302129024, 22238173473, 22173487078, 22108067480, 22041911766, 21975017208,
  21907380877, 21838999707, 21769870534, 21699990030, 21629354698, 21557960922, 21485804932, 21412882798, 21339190438, 21264723553,
  21189477847, 21113448631, 21036631006, 20959019853, 20880609818, 20801395294, 20721370412, 20640529012, 20558864632, 20476370481,
  20393039501, 20308864136, 20223836411, 20137947899, 20051189671, 19963552246, 19875025536, 19785598773, 19695260459, 19603998176,
  19511798517, 19418646933, 19324527526, 19229422810, 19133313344, 19036177284, 18937989719, 18838720953, 18738976538, 18638764397,
  18538071151, 18436877816, 18335192333, 18233011821, 18130426976, 18027263497, 17923601671, 17819438485, 17714770887, 17609595781,
  17503910030, 17397710451, 17290993819, 17183750958, 17075984456, 16967690945, 16858867007, 16749509175, 16639613930, 16529171509,
  16418184485, 16306649177, 16194561859, 16081918723, 15968709446, 15854936589, 15740596186, 15625684183, 15510196471, 15394128875,
  15277477151, 15160236984, 15042397059, 14923959849, 14804920816, 14685275341, 14565018724, 14444146184, 14322740627, 14200870431,
  14078354258, 13955201720, 13831392538, 13706921212, 13581797528, 13456000399, 13329524032, 13202457543, 13074699739, 12946244441,
  12817085372, 12687216094, 12556630052, 12425320569, 12293297942, 12160538008, 12027033646, 11892777540, 11757780245, 11622016080,
  11485477256, 11348174481, 11210080817, 11071245457, 10931621542, 10791180816, 10649914274, 10507812638, 10364866412, 10221086706,
  10076442609, 9930923839, 9784519856, 9637219779, 9489034920, 9339931265, 9189896957, 9038919808, 8887021560, 8734173063,
  8580308934, 8425469721, 8269628952, 8112749512, 7954857260, 7795892036, 7635889264, 7474774548, 7312569091, 7149244100,
  6984778752, 6819157137, 6652354982, 6484346810, 6315113724, 6144632089, 5972877405, 5799825948, 5625445407, 5449731746,
  5272629634, 5094107242, 4914131012, 4732665210, 4549671641, 4365110525, 4178938308, 3991109563, 3801574952, 3610293029,
  3417191930, 3222209857, 3025279781, 2826328181, 2625274366, 2422029912, 2216496257, 2008567841, 1798113569, 1584992476,
  1369042460, 1150073935, 927864380, 702142135, 472575422, 238743774, 0]

private def c170_out : List Nat :=
[0, 161628195, 322645967, 483053186, 642849719, 802035428, 960610172, 1118573805, 1275926178, 1432667135,
  1588796517, 1744314160, 1899219892, 2053513538, 2207194914, 2360263831, 2512720093, 2664563496, 2815793827, 2966410865,
  3116414400, 3265804230, 3414580167, 3562742035, 3710289669, 3857222912, 4003541616, 4149245643, 4294334864, 4438809157,
  4582668411, 4725912522, 4868541394, 5010554939, 5151953078, 5292735739, 5432902858, 5572454377, 5711390247, 5849710425,
  5987414875, 6124503568, 6260976481, 6396833598, 6532074909, 6666700413, 6800710112, 6934104016, 7066882140, 7199044504,
  7330591134, 7461522062, 7591837323, 7721536958, 7850621012, 7979089536, 8106942585, 8234180219, 8360802500, 8486809496,
  8612201279, 8736977925, 8861139513, 8984686125, 9107617848, 9229934770, 9351636987, 9472724594, 9593197689, 9713056373,
  9832300750, 9950930926, 10068947009, 10186349110, 10303137341, 10419311817, 10534872654, 10649819969, 10764153882, 10877874513,
  10990981984, 11103476417, 11215357936, 11326626665, 11437282729, 11547326253, 11656757363, 11765576185, 11873782844, 11981377466,
  12088360176, 12194731100, 12300490362, 12405638085, 12510174393, 12614099407, 12717413248, 12820116036, 12922207888, 13023688921,
  13124559253, 13224819005, 13324468296, 13423507242, 13521935957, 13619754551, 13716963132, 13813561804, 13909550667, 14004929821,
  14099699362, 14193859381, 14287409966, 14380351200, 14472683161, 14564405922, 14655519552, 14746024114, 14835919666, 14925206261,
  15013883946, 15101952762, 15189412744, 15276263921, 15362506316, 15448139946, 15533164822, 15617580948, 15701388320, 15784586927,
  15867176748, 15949157757, 16030529918, 16111293186, 16191447507, 16270992818, 16349929048, 16428256115, 16505973927, 16583082381,
  16659581365, 16735470757, 16810750422, 16885420213, 16959479972, 17032929528, 17105768698, 17177997285, 17249615079, 17320621856,
  17391017377, 17460801389, 17529973624, 17598533797, 17666481607, 17733816737, 17800538851, 17866647596, 17932142599, 17997023469,
  18061289795, 18124941145, 18187977065, 18250397079, 18312200688, 18373387367, 18433956567, 18493907713, 18553240200, 18611953397,
  18670046640, 18727519235, 18784370455, 18840599538, 18896205683, 18951188052, 19005545765, 19059277897, 19112383478, 19164861486,
  19216710846, 19267930426, 19318519029, 19368475391, 19417798171, 19466485945, 19514537192, 19561950285, 19608723463, 19654858210,
  19700355990, 19745218610, 19789448027, 19833045632, 19876012795, 19918350845, 19960061115, 20001144920, 20041603557, 20081438303,
  20120650391, 20159241062, 20197211536, 20234563016, 20271296686, 20307413684, 20342915102, 20377802067, 20412075743, 20445737164,
  20478787318, 20511227285, 20543058097, 20574280797, 20604896547, 20634906294, 20664310935, 20693111379, 20721308571, 20748903380,
  20775896656, 20802289228, 20828081906, 20853275481, 20877870754, 20901868506, 20925269469, 20948074354, 20970283883, 20991898758,
  21012919724, 21033347443, 21053182460, 21072425365, 21091076727, 21109137645, 21126608187, 21143488891, 21159780277, 21175482841,
  21190597060, 21205123388, 21219062259, 21232414085, 21245179222, 21257358038, 21268950880, 21279958072, 21290379916, 21300216692,
  21309468621, 21318135937, 21326218851, 21333717552, 21340632204, 21346962910, 21352709787, 21357872928, 21362452403, 21366448255,
  21369860504, 21372689145, 21374934146, 21376595410, 21377672854, 21378166370, 21378075823, 21377401050, 21376141862, 21374298559,
  21371871841, 21368861337, 21365266734, 21361087603, 21356323484, 21350973978, 21345038564, 21338516690, 21331408331, 21323712867,
  21315429646, 21306557982, 21297097155, 21287046411, 21276404962, 21265172084, 21253346915, 21240928557, 21227916073, 21214308595,
  21200105108, 21185304557, 21169905957, 21153908169, 21137310351, 21120111391, 21102310015, 21083904905, 21064894697, 21045277977,
  21025053405, 21004219468, 20982774601, 20960717186, 20938045551, 20914758099, 20890853043, 20866328536, 20841182671, 20815413680,
  20789019634, 20761998229, 20734347414, 20706064995, 20677148572, 20647595910, 20617404434, 20586571793, 20555095211, 20522972054,
  20490199532, 20456774751, 20422694738, 20387956397, 20352556498, 20316491720, 20279758622, 20242353638, 20204273084, 20165513107,
  20126069853, 20085939164, 20045116720, 20003598028, 19961378410, 19918452992, 19874816694, 19830464207, 19785389988, 19739588235,
  19693052934, 19645777685, 19597755760, 19548980076, 19499443157, 19449137096, 19398053509, 19346183482, 19293517528, 19240045444,
  19185756252, 19130638083, 19074678014, 19017861883, 18960173999, 18901596791, 18842110276, 18781690403, 18720882729, 18659685514,
  18598158597, 18536329224, 18474102973, 18411478042, 18348448342, 18285016299, 18221180053, 18156937723, 18092287410, 18027222805,
  17961746360, 17895856115, 17829550087, 17762826275, 17695678134, 17628099033, 17560096016, 17491676209, 17422819000, 17353517531,
  17283788350, 17213624565, 17143028714, 17072022488, 17000570111, 16928664439, 16856307964, 16783508113, 16710252681, 16636539238,
  16562365316, 16487728437, 16412626081, 16337060802, 16261030052, 16184526077, 16107546221, 16030093072, 15952163941, 15873766749,
  15794888113, 15715509047, 15635637489, 15555270556, 15474498940, 15393148338, 15311299034, 15228948012, 15146092216, 15062728549,
  14978853869, 14894464991, 14809558686, 14724125775, 14638168842, 14551684516, 14464669377, 14377119953, 14289032721, 14200397916,
  14111218106, 14021489606, 13931208687, 13840371537, 13748967829, 13657000119, 13564464439, 13471356728, 13377672874, 13283408697,
  13188559950, 13093122312, 12997084463, 12900448873, 12803210997, 12705366213, 12606909815, 12507837016, 12408230717, 12308159291,
  12207441393, 12106086631, 12004074719, 11901400151, 11798072708, 11694071296, 11589390115, 11484118275, 11378154577, 11271492833,
  11164126760, 11056049913, 10947255729, 10837737522, 10727505583, 10616535740, 10504820864, 10392353630, 10279144584, 10165168037,
  10050416189, 9934899738, 9818591737, 9701541369, 9583701763, 9465044654, 9345561024, 9225241584, 9104076826, 8982077847,
  8859213722, 8735474157, 8610848598, 8485326149, 8358918107, 8231590442, 8103331282, 7974128422, 7844003586, 7712927605,
  7580835078, 7447766533, 7313695477, 7178584773, 7042460258, 6905261747, 6767024640, 6627674515, 6487232546, 6345669913,
  6202965761, 6059104149, 5914060769, 5767810108, 5620333230, 5471606460, 5321605255, 5170305845, 5017675869, 4863711238,
  4708356564, 4551579957, 4393347793, 4233624266, 4072371104, 3909548442, 3745112632, 3579018146, 3411215532, 3241663218,
  3070289201, 2897031523, 2721822978, 2544589838, 2365251179, 2183718299, 1999892311, 1813667264, 1624911587, 1433483717,
  1239220784, 1041932180, 841393951, 637332289, 429411833, 217204955, 0]

private def c171_out : List Nat :=
[0, 160022707, 319442072, 478257985, 636470332, 794078995, 951083851, 1107484773, 1263281629, 1418474281,
  1573062586, 1727046396, 1880425555, 2033199903, 2185369271, 2336933483, 2487892356, 2638245698, 2787993309, 2937134996,
  3085670579, 3233599887, 3380922763, 3527639058, 3673748633, 3819251357, 3964147108, 4108435771, 4252117241, 4395191421,
  4537658220, 4679517556, 4820769355, 4961413550, 5101450081, 5240878895, 5379699947, 5517913197, 5655518613, 5792516170,
  5928905847, 6064687631, 6199861515, 6334427497, 6468385583, 6601735784, 6734478116, 6866612601, 6998139265, 7129058141,
  7259369265, 7389072678, 7518168426, 7646656559, 7774537131, 7901810201, 8028475832, 8154534090, 8279985046, 8404828773,
  8529065350, 8652694857, 8775717379, 8898133003, 9019941818, 9141143920, 9261739405, 9381728371, 9501110918, 9619887149,
  9738057170, 9855621087, 9972579010, 10088931049, 10204677317, 10319817927, 10434352995, 10548282637, 10661606970, 10774326112,
  10886440183, 10997949302, 11108853590, 11219153167, 11328848153, 11437938670, 11546424838, 11654306778, 11761584610, 11868258454,
  11974328429, 12079794653, 12184657244, 12288916319, 12392571993, 12495624379, 12598073590, 12699919737, 12801162929, 12901803276,
  13001840891, 13101275886, 13200108368, 13298338443, 13395966213, 13492991777, 13589415230, 13685236663, 13780456168, 13875073831,
  13969089734, 14062503956, 14155316569, 14247527642, 14339137238, 14430145416, 14520552230, 14610357727, 14699561949, 14788164933,
  14876166710, 14963567303, 15050366732, 15136565007, 15222162136, 15307158118, 15391552946, 15475346604, 15558539070, 15641130313,
  15723120294, 15804508965, 15885296271, 15965482146, 16045066515, 16124049294, 16202430390, 16280209699, 16357387106, 16433962487,
  16509935708, 16585306621, 16660075068, 16734240878, 16807803868, 16880763843, 16953120593, 17024873896, 17096023516, 17166569201,
  17236510686, 17305847690, 17374579916, 17442707051, 17510228765, 17577144710, 17643454520, 17709157811, 17774254179, 17838743200,
  17902624430, 17965897403, 18028561631, 18090616602, 18152061780, 18212896604, 18273120485, 18332732809, 18391732931, 18450120176,
  18507893839, 18565053181, 18621597428, 18677525769, 18732837354, 18787531292, 18841606648, 18895062440, 18947897637, 19000111154,
  19051701848, 19102668514, 19153009877, 19202724588, 19251811214, 19300268227, 19348093991, 19395286740, 19441847907, 19487778908,
  19533081501, 19577757591, 19621808521, 19665235615, 19708040155, 19750223429, 19791786705, 19832731235, 19873058251, 19912768942,
  19951864504, 19990346114, 20028214930, 20065472094, 20102118700, 20138155799, 20173584476, 20208405852, 20242620921, 20276230630,
  20309236018, 20341638078, 20373437811, 20404636339, 20435234569, 20465233361, 20494633585, 20523436147, 20551641879, 20579251592,
  20606266079, 20632686114, 20658512451, 20683745854, 20708387069, 20732436792, 20755895699, 20778764477, 20801043793, 20822734358,
  20843836799, 20864351629, 20884279404, 20903620660, 20922376461, 20940546844, 20958132317, 20975133366, 20991550457, 21007384034,
  21022634522, 21037302324, 21051387821, 21064891339, 21077813217, 21090153772, 21101913300, 21113092074, 21123690345, 21133708305,
  21143146161, 21152004097, 21160282274, 21167980829, 21175099839, 21181639394, 21187599562, 21192980385, 21197781883, 21202004049,
  21205646853, 21208710240, 21211194087, 21213098288, 21214422711, 21215167197, 21215331561, 21214915591, 21213919560, 21212344141,
  21210188942, 21207453628, 21204137749, 21200240825, 21195762436, 21190702041, 21185059069, 21178833472, 21172024611, 21164631815,
  21156654380, 21148091568, 21138942608, 21129206693, 21118883082, 21107970897, 21096469222, 21084377105, 21071693661, 21058417860,
  21044548632, 21030084976, 21015025739, 20999370062, 20983116818, 20966264721, 20948812440, 20930758597, 20912101766, 20892840595,
  20872973559, 20852499081, 20831415532, 20809721229, 20787414565, 20764493743, 20740956908, 20716802143, 20692027670, 20666631551,
  20640611476, 20613965386, 20586691080, 20558786152, 20530248361, 20501075127, 20471264093, 20440812479, 20409717647, 20377976804,
  20345587053, 20312545420, 20278848806, 20244493981, 20209477624, 20173796293, 20137446425, 20100424338, 20062726181, 20024348103,
  19985285952, 19945535412, 19905091997, 19863951037, 19822107667, 19779556816, 19736293187, 19692311249, 19647605213, 19602169082,
  19555996472, 19509080675, 19461414628, 19412990879, 19363801545, 19313838272, 19263092177, 19211553807, 19159212997, 19106058812,
  19052079430, 18997261982, 18941592366, 18885054960, 18827632273, 18769304415, 18710047451, 18650404418, 18590373584, 18529953209,
  18469203132, 18408150599, 18346701188, 18284853097, 18222600238, 18159945035, 18096885629, 18033420139, 17969546666, 17905258901,
  17840559296, 17775445891, 17709916703, 17643969731, 17577598430, 17510796170, 17443569993, 17375927026, 17307846658, 17239322030,
  17170369689, 17100982744, 17031163733, 16960934347, 16890258810, 16819129978, 16747550343, 16675527332, 16603048740, 16530112137,
  16456715055, 16382855016, 16308529500, 16233741061, 16158487151, 16082760016, 16006557000, 15929880691, 15852728400, 15775108048,
  15697006252, 15618404026, 15539309308, 15459719215, 15379724439, 15299150677, 15218078213, 15136504031, 15054425076, 14971838249,
  14888740409, 14805128371, 14720998906, 14636342835, 14551162743, 14465455258, 14379216959, 14292444375, 14205133984, 14117276019,
  14028873049, 13939921390, 13850417311, 13760357001, 13669730133, 13578539263, 13486780423, 13394449552, 13301542538, 13208055202,
  13113983295, 13019322497, 12924061489, 12828202739, 12731741704, 12634673760, 12536994202, 12438698243, 12339868784, 12240574198,
  12140633140, 12040055218, 11938820146, 11836922418, 11734371815, 11631147243, 11527242902, 11422747902, 11317561044, 11211676140,
  11105086907, 10997786900, 10889769556, 10781028189, 10671573090, 10561380088, 10450442052, 10338751658, 10226319452, 10113119745,
  9999144737, 9884405127, 9768873966, 9652600438, 9535537673, 9417657404, 9298950614, 9179408014, 9059020096, 8937797957,
  8815710673, 8692747949, 8568899230, 8444153621, 8318522419, 8191971595, 8064489275, 7936063255, 7806715259, 7676416118,
  7545100431, 7412808726, 7279514510, 7145180646, 7009832971, 6873411300, 6735951033, 6597377749, 6457712620, 6316926827,
  6174999515, 6031914743, 5887648203, 5742174382, 5595474344, 5447524414, 5298300049, 5147777479, 4995924343, 4842736552,
  4688158718, 4532158952, 4374703628, 4215756942, 4055280620, 3893234798, 3729575828, 3564258182, 3397232409, 3228456936,
  3057859759, 2885378922, 2710947217, 2534490918, 2355929099, 2175173059, 1992123911, 1806675704, 1618696867, 1428045837,
  1234559744, 1038047980, 838286591, 635001769, 427858153, 216428115, 0]

private def c172_m0 : List Nat :=
[0, 157011331, 313431058, 469259097, 624495358, 779139746, 933192159, 1086652489, 1239520622, 1391796435,
  1543479798, 1694570574, 1845068616, 1994973768, 2144285882, 2293004821, 2441130454, 2588662660, 2735601328, 2881946358,
  3027697658, 3172855143, 3317418736, 3461388367, 3604763973, 3747545499, 3889732897, 4031326124, 4172325145, 4312729931,
  4452540460, 4591756716, 4730378689, 4868406373, 5005839770, 5142678888, 5278923738, 5414574338, 5549630711, 5684092884,
  5817960891, 5951234771, 6083914566, 6216000325, 6347492100, 6478389946, 6608693925, 6738404101, 6867520542, 6996043319,
  7123972508, 7251308188, 7378050441, 7504199352, 7629755010, 7754717506, 7879086934, 8002863392, 8126046979, 8248637798,
  8370635953, 8492041550, 8612854700, 8733075514, 8852704105, 8971740586, 9090185073, 9208037684, 9325298538, 9441967754,
  9558045453, 9673531758, 9788426791, 9902730675, 10016443534, 10129565493, 10242096677, 10354037211, 10465387220, 10576146828,
  10686316161, 10795895343, 10904884498, 11013283749, 11121093219, 11228313029, 11334943301, 11440984154, 11546435706, 11651298075,
  11755571376, 11859255723, 11962351228, 12064858001, 12166776150, 12268105782, 12368847002, 12468999920, 12568564642, 12667541272,
  12765929909, 12863730649, 12960943586, 13057568808, 13153606399, 13249056444, 13343919021, 13438194205, 13531882065, 13624982666,
  13717496068, 13809422325, 13900761486, 13991513594, 14081678688, 14171256799, 14260247953, 14348652170, 14436469463, 14523699839,
  14610343298, 14696399835, 14781869438, 14866752087, 14951047754, 15034756404, 15117877993, 15200412469, 15282359771, 15363719829,
  15444492565, 15524677890, 15604275707, 15683285908, 15761708375, 15839542979, 15916789581, 15993448033, 16069518172, 16144999826,
  16219892809, 16294196923, 16367911958, 16441037689, 16513573880, 16585520279, 16656876620, 16727642622, 16797817990, 16867402411,
  16936395557, 17004797084, 17072606628, 17139823809, 17206448228, 17272479466, 17337917084, 17402760624, 17467009606, 17530663527,
  17593721862, 17656184060, 17718049546, 17779317719, 17839987951, 17900059583, 17959531929, 18018404271, 18076675857, 18134345902,
  18191413584, 18247878042, 18303738374, 18358993635, 18413642835, 18467684933, 18521118836, 18573943394, 18626157395, 18677759560,
  18728748534, 18779122881, 18828881071, 18878021468, 18926542308, 18974444957, 19021730765, 19068401064, 19114457168, 19159900730,
  19204733554, 19248956883, 19292571942, 19335579915, 19377981991, 19419779344, 19460973129, 19501564482, 19541554498, 19580944278,
  19619734906, 19657927448, 19695522952, 19732522423, 19768926820, 19804737139, 19839954410, 19874579538, 19908613383, 19942056896,
  19974910982, 20007176556, 20038854654, 20069946097, 20100451661, 20130372131, 20159708331, 20188461010, 20216630897, 20244218703,
  20271225120, 20297650823, 20323496496, 20348762806, 20373450369, 20397559784, 20421091660, 20444046588, 20466425201, 20488228050,
  20509455573, 20530108252, 20550186549, 20569691451, 20588622925, 20606981405, 20624767306, 20641981022, 20658622927, 20674693375,
  20690192698, 20705121209, 20719479164, 20733266835, 20746484470, 20759132298, 20771210525, 20782719336, 20793658858, 20804029232,
  20813830577, 20823062989, 20831726543, 20839821252, 20847347144, 20854304224, 20860692473, 20866511849, 20871762285, 20876443690,
  20880555949, 20884098881, 20887072321, 20889476078, 20891309936, 20892573653, 20893266959, 20893390069, 20892943594, 20891927087,
  20890340159, 20888182306, 20885452995, 20882151752, 20878277984, 20873831068, 20868810902, 20863216796, 20857048029, 20850303847,
  20842983463, 20835086056, 20826610772, 20817556820, 20807923275, 20797709175, 20786913522, 20775535383, 20763573683, 20751027307,
  20737895209, 20724176193, 20709869354, 20694973522, 20679487368, 20663409519, 20646738555, 20629473010, 20611611491, 20593152433,
  20574094220, 20554435185, 20534173606, 20513307838, 20491836047, 20469756340, 20447066765, 20423765508, 20399850595, 20375319684,
  20350170681, 20324401352, 20298009258, 20270992126, 20243347346, 20215072529, 20186164866, 20156621689, 20126440178, 20095617407,
  20064150374, 20032035955, 19999270894, 19965851846, 19931775345, 19897037804, 19861635519, 19825564619, 19788821232, 19751401186,
  19713300147, 19674513613, 19635036898, 19594865122, 19553993201, 19512415826, 19470127456, 19427122293, 19383394332, 19338937184,
  19293744137, 19247808127, 19201121703, 19153676986, 19105465628, 19056478754, 19006706925, 18956139992, 18904767041, 18852576276,
  18799554860, 18745688729, 18690962310, 18635358169, 18578856488, 18521433427, 18463626001, 18405432506, 18346851210, 18287880373,
  18228579834, 18168976839, 18108976966, 18048578413, 17987775092, 17926569427, 17864959559, 17802943607, 17740519672, 17677681445,
  17614431378, 17550767511, 17486687861, 17422190427, 17357268664, 17291915941, 17226139302, 17159945873, 17093315043, 17026239953,
  16958737150, 16890799743, 16822430270, 16753650422, 16684424423, 16614745129, 16544615032, 16474041559, 16403012505, 16331525440,
  16259577896, 16187167395, 16114291417, 16040952516, 15967148144, 15892870547, 15818117069, 15742890298, 15667187545, 15591016731,
  15514364473, 15437211785, 15359566605, 15281426050, 15202880812, 15123756588, 15044133662, 14964009018, 14883379601, 14802242312,
  14720594010, 14638431510, 14555751583, 14472545050, 14388814496, 14304556548, 14219767787, 14134444741, 14048583888, 13962175461,
  13875222029, 13787719907, 13699665366, 13611054594, 13521877264, 13432135932, 13341826630, 13250945297, 13159487821, 13067450023,
  12974827654, 12881616394, 12787804923, 12693395711, 12598384214, 12502765808, 12406535788, 12309689367, 12212309446, 12114464398,
  12015972878, 11916844494, 11817058960, 11716610770, 11615509705, 11513734671, 11411279868, 11308234406, 11204497086, 11100061720,
  10994922025, 10889071556, 10782503750, 10675211921, 10567206360, 10458462895, 10348974397, 10238733541, 10127750873, 10016000704,
  9903475234, 9790185161, 9676103538, 9561279548, 9445666320, 9329235589, 9211978337, 9093885275, 8974946895, 8855174294,
  8734536548, 8613023362, 8490624181, 8367328110, 8243146446, 8118045159, 7992012377, 7865035895, 7737137437, 7608287834,
  7478421685, 7347579518, 7215734840, 7082850514, 6948952377, 6813980244, 6677969515, 6540845769, 6402630178, 6263293923,
  6122816149, 5981180915, 5838363913, 5694339630, 5549089130, 5402588738, 5254813911, 5105740879, 4955337281, 4803599028,
  4650470732, 4495920504, 4339914718, 4182417570, 4023390786, 3862794502, 3700585070, 3536716962, 3371140726, 3203814791,
  3034667152, 2863635852, 2690653685, 2515646924, 2338534643, 2159228141, 1977628531, 1793629862, 1607100563, 1417899071,
  1225862516, 1030800290, 832488439, 630653155, 424959077, 214978577, 0]

private def c172_out : List Nat :=
[0, 157009672, 313427747, 469254141, 624488765, 779131523, 933182314, 1086641029, 1239507554, 1391781766,
  1543463536, 1694552726, 1845049190, 1994952771, 2144263322, 2292980706, 2441104792, 2588635458, 2735572594, 2881916100,
  3027665883, 3172821859, 3317383951, 3461352089, 3604726210, 3747506259, 3889692187, 4031283952, 4172281520, 4312684861,
  4452493953, 4591708780, 4730329331, 4868355602, 5005787594, 5142625315, 5278868776, 5414517995, 5549572995, 5684033804,
  5817900455, 5951172987, 6083851443, 6215935871, 6347426322, 6478322854, 6608625527, 6738334405, 6867449556, 6995971052,
  7123898968, 7251233384, 7377974381, 7504122045, 7629676464, 7754637729, 7879005935, 8002781179, 8125963561, 8248553183,
  8370550149, 8491954566, 8612766545, 8732986196, 8852613632, 8971648967, 9090092317, 9207943799, 9325203532, 9441871636,
  9557948232, 9673433442, 9788327388, 9902630194, 10016341984, 10129462883, 10241993015, 10353932505, 10465281479, 10576040061,
  10686208376, 10795786549, 10904774703, 11013172962, 11120981448, 11228200283, 11334829588, 11440869483, 11546320086, 11651181515,
  11755453884, 11859137308, 11962231898, 12064737765, 12166655017, 12267983760, 12368724100, 12468876146, 12568440005, 12667415780,
  12765803571, 12863603474, 12960815582, 13057439983, 13153476762, 13248926003, 13343787785, 13438062183, 13531749265, 13624849097,
  13717361738, 13809287242, 13900625659, 13991377032, 14081541399, 14171118791, 14260109235, 14348512751, 14436329351, 14523559043,
  14610201826, 14696257695, 14781726638, 14866608636, 14950903661, 15034611677, 15117732640, 15200266498, 15282213191, 15363572649,
  15444344793, 15524529534, 15604126775, 15683136408, 15761558316, 15839392369, 15916638429, 15993296347, 16069365961, 16144847097,
  16219739571, 16294043184, 16367757726, 16440882973, 16513418687, 16585364618, 16656720499, 16727486049, 16797660973, 16867244958,
  16936237677, 17004638784, 17072447916, 17139664693, 17206288716, 17272319566, 17337756805, 17402599974, 17466848592, 17530502158,
  17593560145, 17656022004, 17717887159, 17779155009, 17839824925, 17899896250, 17959368296, 18018240346, 18076511648, 18134181417,
  18191248830, 18247713027, 18303573106, 18358828122, 18413477084, 18467518952, 18520952633, 18573776977, 18625990772, 18677592738,
  18728581521, 18778955685, 18828713700, 18877853929, 18926374608, 18974277104, 19021562767, 19068232928, 19114288901, 19159732340,
  19204565048, 19248788268, 19292403226, 19335411105, 19377813095, 19419610369, 19460804081, 19501395369, 19541385326, 19580775054,
  19619565637, 19657758141, 19695353615, 19732353062, 19768757442, 19804567750, 19839785017, 19874410148, 19908444002, 19941887531,
  19974741640, 20007007243, 20038685376, 20069776861, 20100282474, 20130202999, 20159539260, 20188292006, 20216461966, 20244049852,
  20271056355, 20297482150, 20323327922, 20348594336, 20373282010, 20397391541, 20420923540, 20443878596, 20466257343, 20488060332,
  20509288001, 20529940832, 20550019287, 20569524352, 20588455995, 20606814650, 20624600731, 20641814633, 20658456729, 20674527373,
  20690026898, 20704955616, 20719313784, 20733101673, 20746319532, 20758967589, 20771046050, 20782555100, 20793494867, 20803865491,
  20813667091, 20822899764, 20831563584, 20839658563, 20847184731, 20854142092, 20860530627, 20866350293, 20871601024, 20876282730,
  20880395294, 20883938536, 20886912291, 20889316368, 20891150551, 20892414597, 20893108237, 20893231686, 20892785555, 20891769396,
  20890182821, 20888025326, 20885296377, 20881995501, 20878122104, 20873675564, 20868655778, 20863062057, 20856893679, 20850149890,
  20842829903, 20834932898, 20826458020, 20817404479, 20807771349, 20797557668, 20786762438, 20775384727, 20763423459, 20750877519,
  20737745861, 20724027288, 20709720897, 20694825517, 20679339819, 20663262429, 20646591929, 20629326852, 20611465805, 20593007223,
  20573949490, 20554290938, 20534029846, 20513164569, 20491693272, 20469614064, 20446924992, 20423624241, 20399709838, 20375179440,
  20350030954, 20324262145, 20297870575, 20270853971, 20243209723, 20214935441, 20186028317, 20156485682, 20126304716, 20095482493,
  20064016013, 20031902150, 19999137648, 19965719162, 19931643227, 19896906256, 19861504544, 19825434220, 19788691412, 19751271948,
  19713171495, 19674385550, 19634909427, 19594738246, 19553866923, 19512290150, 19470002384, 19426997829, 19383270479, 19338813945,
  19293621515, 19247686125, 19201000324, 19153556233, 19105345504, 19056359262, 19006588068, 18956021773, 18904649463, 18852459341,
  18799438572, 18745573091, 18690847324, 18635243838, 18578742815, 18521320415, 18463513650, 18405320816, 18346740181, 18287770005,
  18228470127, 18168867792, 18108868580, 18048470688, 17987668027, 17926463023, 17864853816, 17802838525, 17740415251, 17677577685,
  17614328279, 17550665073, 17486586084, 17422089311, 17357168209, 17291816147, 17226040169, 17159847401, 17093217231, 17026142801,
  16958640659, 16890703912, 16822335100, 16753555913, 16684330575, 16614651942, 16544522506, 16473949694, 16402921301, 16331434897,
  16259488014, 16187078174, 16114202857, 16040864617, 15967060906, 15892783970, 15818031153, 15742805043, 15667102951, 15590932798,
  15514281201, 15437129174, 15359484655, 15281344761, 15202800184, 15123676621, 15044054356, 14963930373, 14883301616, 14802164988,
  14720517347, 14638355508, 14555676242, 14472470370, 14388740476, 14304483189, 14219695089, 14134372704, 14048512511, 13962104745,
  13875151974, 13787650513, 13699596633, 13610986522, 13521809853, 13432069182, 13341760541, 13250879869, 13159423054, 13067385916,
  12974764208, 12881553609, 12787742799, 12693334247, 12598323410, 12502705665, 12406476306, 12309630546, 12212251286, 12114406899,
  12015916040, 11916788317, 11817003444, 11716555915, 11615455511, 11513681138, 11411226996, 11308182195, 11204445536, 11100010831,
  10994871797, 10889021989, 10782454844, 10675163676, 10567158776, 10458415972, 10348928135, 10238687940, 10127705933, 10015956425,
  9903431616, 9790142204, 9676061242, 9561237913, 9445625346, 9329195276, 9211938685, 9093846284, 8974908565, 8855136625,
  8734499539, 8612987013, 8490588493, 8367293083, 8243112080, 8118011454, 7991979333, 7865003512, 7737105715, 7608256773,
  7478391285, 7347549779, 7215705762, 7082822097, 6948924621, 6813953149, 6677943081, 6540819995, 6402605065, 6263269471,
  6122792358, 5981157785, 5838341444, 5694317822, 5549067983, 5402568252, 5254794086, 5105721715, 4955318778, 4803581186,
  4650453551, 4495903983, 4339898858, 4182402370, 4023376247, 3862780624, 3700571853, 3536704406, 3371128831, 3203803556,
  3034656578, 2863625939, 2690644433, 2515638332, 2338526712, 2159220870, 1977621921, 1793623913, 1607095275, 1417894444,
  1225858550, 1030796985, 832485795, 630651172, 424957755, 214977916, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 526 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 396 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 94923231 95659070 1000000 tailC_130_1024 396 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 255291060202 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    255291060202 * 735839 ^ 80 ≤ 6 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 6 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 526, (runPrimalTours 526 130 1024 80 (gsInitList180 526)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 526) (b := 130) (epsP := 1024) (s_sub_b := 396) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 94923231) (bp := 95659070) (p := 735839) (q := 1000000)
    (D := 1000000000) (A := 255291060202) (B := 6) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 526 170 44000 5 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 356) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 526 171 44000 1 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 355) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 526 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 354) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 526 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 354) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 526 172 44000 24 c171_out = c172_out := by
  have ha0 : runPrimalTours 526 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 526 172 44000 24 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 526 172 44000 t c171_out) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 526 172 44000 14 10 c171_out).trans
        ((congrArg (runPrimalTours 526 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 526 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 526 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 157009666 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 526 W14_D_FIN W14_EPS_172 (runCone 526 w14OuterCone c172_out) = 157009666 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 157009666 D24 (1076896 * 1076896) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 526 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 526 526 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 526 526 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 526, (gsSchedUQ24_180 526 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 526 w14OuterStages = (runPrimalTours 526 172 W14_EPS_172 24 (runPrimalTours 526 171 W14_EPS_172 1 (runPrimalTours 526 170 W14_EPS_172 5 (runPrimalTours 526 130 W14_EPS_PRE 80 (gsInitList180 526))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 526 w14OuterStages = (runPrimalTours 526 172 44000 24 (runPrimalTours 526 171 44000 1 (runPrimalTours 526 170 44000 5 (runPrimalTours 526 130 1024 80 (gsInitList180 526))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 526, (runPrimalTours 526 170 44000 5 (runPrimalTours 526 130 1024 80 (gsInitList180 526))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  have h2 : ∀ r ≤ 526, (runPrimalTours 526 171 44000 1 (runPrimalTours 526 170 44000 5 (runPrimalTours 526 130 1024 80 (gsInitList180 526)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 526 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 526) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 526) (le_refl 526)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 526) (le_refl 526)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 157009666 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 526 W14_D_FIN W14_EPS_172
            (runCone 526 w14OuterCone (gsSchedUQ24_180 526 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 526 W14_D_FIN W14_EPS_172 (runCone 526 w14OuterCone c172_out) := hmono_n
      _ = 157009666 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((157009666 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1076896 * 1076896 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
