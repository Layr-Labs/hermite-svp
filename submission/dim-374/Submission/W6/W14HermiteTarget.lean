import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 374` Hermite Multiplier (`gamma = 28894310 / 1000000 = 28.894310`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x16` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `112865030` (`gamma_exact = 28.894175 <= 28.894310`).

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
def W14_GAMMA_NUM : Nat := 28894310
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 16 W14_EPS_172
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
[0, 942156224, 1879260672, 2811313344, 3738314240, 4660263360, 5577160704, 6489006272, 7395800064, 8297542080,
  9194232320, 10085870784, 10972457472, 11853992384, 12730475520, 13601906880, 14468286464, 15329614272, 16185890304, 17037114560,
  17883287040, 18724407744, 19560476672, 20391493824, 21217459200, 22038372800, 22854234624, 23665044672, 24470802944, 25271509440,
  26067164160, 26857767104, 27643318272, 28423817664, 29199265280, 29969661120, 30735005184, 31495297472, 32250537984, 33000726720,
  33745863680, 34485948864, 35220982272, 35950963904, 36675893760, 37395771840, 38110598144, 38820372672, 39525095424, 40224766400,
  40919385600, 41608953024, 42293468672, 42972932544, 43647344640, 44316704960, 44981013504, 45640270272, 46294475264, 46943628480,
  47587729920, 48226779584, 48860777472, 49489723584, 50113617920, 50732460480, 51346251264, 51954990272, 52558677504, 53157312960,
  53750896640, 54339428544, 54922908672, 55501337024, 56074713600, 56643038400, 57206311424, 57764532672, 58317702144, 58865819840,
  59408885760, 59946899904, 60479862272, 61007772864, 61530631680, 62048438720, 62561193984, 63068897472, 63571549184, 64069149120,
  64561697280, 65049193664, 65531638272, 66009031104, 66481372160, 66948661440, 67410898944, 67868084672, 68320218624, 68767300800,
  69209331200, 69646309824, 70078236672, 70505111744, 70926935040, 71343706560, 71755426304, 72162094272, 72563710464, 72960274880,
  73351787520, 73738248384, 74119657472, 74496014784, 74867320320, 75233574080, 75594776064, 75950926272, 76302024704, 76648071360,
  76989066240, 77325009344, 77655900672, 77981740224, 78302528000, 78618264000, 78928948224, 79234580672, 79535161344, 79830690240,
  80121167360, 80406592704, 80686966272, 80962288064, 81232558080, 81497776320, 81757942784, 82013057472, 82263120384, 82508131520,
  82748090880, 82982998464, 83212854272, 83437658304, 83657410560, 83872111040, 84081759744, 84286356672, 84485901824, 84680395200,
  84869836800, 85054226624, 85233564672, 85407850944, 85577085440, 85741268160, 85900399104, 86054478272, 86203505664, 86347481280,
  86486405120, 86620277184, 86749097472, 86872865984, 86991582720, 87105247680, 87213860864, 87317422272, 87415931904, 87509389760,
  87597795840, 87681150144, 87759452672, 87832703424, 87900902400, 87964049600, 88022145024, 88075188672, 88123180544, 88166120640,
  88204008960, 88236845504, 88264630272, 88287363264, 88305044480, 88317673920, 88325251584, 88327777472, 88325251584, 88317673920,
  88305044480, 88287363264, 88264630272, 88236845504, 88204008960, 88166120640, 88123180544, 88075188672, 88022145024, 87964049600,
  87900902400, 87832703424, 87759452672, 87681150144, 87597795840, 87509389760, 87415931904, 87317422272, 87213860864, 87105247680,
  86991582720, 86872865984, 86749097472, 86620277184, 86486405120, 86347481280, 86203505664, 86054478272, 85900399104, 85741268160,
  85577085440, 85407850944, 85233564672, 85054226624, 84869836800, 84680395200, 84485901824, 84286356672, 84081759744, 83872111040,
  83657410560, 83437658304, 83212854272, 82982998464, 82748090880, 82508131520, 82263120384, 82013057472, 81757942784, 81497776320,
  81232558080, 80962288064, 80686966272, 80406592704, 80121167360, 79830690240, 79535161344, 79234580672, 78928948224, 78618264000,
  78302528000, 77981740224, 77655900672, 77325009344, 76989066240, 76648071360, 76302024704, 75950926272, 75594776064, 75233574080,
  74867320320, 74496014784, 74119657472, 73738248384, 73351787520, 72960274880, 72563710464, 72162094272, 71755426304, 71343706560,
  70926935040, 70505111744, 70078236672, 69646309824, 69209331200, 68767300800, 68320218624, 67868084672, 67410898944, 66948661440,
  66481372160, 66009031104, 65531638272, 65049193664, 64561697280, 64069149120, 63571549184, 63068897472, 62561193984, 62048438720,
  61530631680, 61007772864, 60479862272, 59946899904, 59408885760, 58865819840, 58317702144, 57764532672, 57206311424, 56643038400,
  56074713600, 55501337024, 54922908672, 54339428544, 53750896640, 53157312960, 52558677504, 51954990272, 51346251264, 50732460480,
  50113617920, 49489723584, 48860777472, 48226779584, 47587729920, 46943628480, 46294475264, 45640270272, 44981013504, 44316704960,
  43647344640, 42972932544, 42293468672, 41608953024, 40919385600, 40224766400, 39525095424, 38820372672, 38110598144, 37395771840,
  36675893760, 35950963904, 35220982272, 34485948864, 33745863680, 33000726720, 32250537984, 31495297472, 30735005184, 29969661120,
  29199265280, 28423817664, 27643318272, 26857767104, 26067164160, 25271509440, 24470802944, 23665044672, 22854234624, 22038372800,
  21217459200, 20391493824, 19560476672, 18724407744, 17883287040, 17037114560, 16185890304, 15329614272, 14468286464, 13601906880,
  12730475520, 11853992384, 10972457472, 10085870784, 9194232320, 8297542080, 7395800064, 6489006272, 5577160704, 4660263360,
  3738314240, 2811313344, 1879260672, 942156224, 0]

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
[0, 135705702, 270688880, 404949536, 538487684, 671303348, 803396565, 934767381, 1065415853, 1195342048,
  1324546041, 1453027917, 1580787770, 1707825702, 1834141823, 1959736251, 2084609110, 2208760532, 2332190655, 2454899624,
  2576887589, 2698154707, 2818701138, 2938527048, 3057632607, 3176017989, 3293683373, 3410628939, 3526854878, 3642361391,
  3757148682, 3871216956, 3984566418, 4097197274, 4209109730, 4320303992, 4430780266, 4540538761, 4649579684, 4757903242,
  4865509639, 4972399075, 5078571748, 5184027852, 5288767579, 5392791116, 5496098647, 5598690349, 5700566396, 5801726956,
  5902172190, 6001902256, 6100917303, 6199217477, 6296802917, 6393673754, 6489830111, 6585272101, 6679999829, 6774013389,
  6867312867, 6959898337, 7051769862, 7142927493, 7233371270, 7323101221, 7412117360, 7500419688, 7588008193, 7674882849,
  7761043614, 7846490429, 7931223221, 8015241898, 8098546351, 8181136453, 8263012058, 8344173001, 8424619095, 8504350133,
  8583365886, 8661666102, 8739250506, 8816118798, 8892270652, 8967705717, 9042423612, 9116423929, 9189706231, 9262270049,
  9334114884, 9405240201, 9475645431, 9545329968, 9614293167, 9682534344, 9750052771, 9816847678, 9882918247, 9948263613,
  10012882860, 10076775016, 10139939053, 10202373881, 10264078347, 10325051228, 10385291229, 10444796975, 10503567006, 10561599772,
  10618893621, 10675446792, 10731257404, 10786323439, 10840642729, 10894212929, 10947031484, 10999100518, 11050422198, 11100998572,
  11150831526, 11199922993, 11248274870, 11295889735, 11342768806, 11388913910, 11434326836, 11479009336, 11522963125, 11566189880,
  11608691241, 11650468811, 11691524110, 11731858666, 11771473969, 11810371471, 11848552587, 11886018694, 11922771083, 11958811054,
  11994139871, 12028758757, 12062668898, 12095871391, 12128367344, 12160157826, 12191243867, 12221626458, 12251306548, 12280285049,
  12308562830, 12336140669, 12363019355, 12389199637, 12414682222, 12439467776, 12463556922, 12486950918, 12509651537, 12531659143,
  12552974173, 12573596902, 12593527563, 12612766461, 12631313737, 12649169486, 12666334488, 12682808739, 12698592187, 12713684733,
  12728086227, 12741796472, 12754815221, 12767142306, 12778777377, 12789720031, 12799969811, 12809526345, 12818389068, 12826557357,
  12834030677, 12840808291, 12846889845, 12852274627, 12856961714, 12860950121, 12864238798, 12866826631, 12868712599, 12869895453,
  12870373873, 12870146468, 12869211774, 12867568426, 12865214808, 12862149224, 12858369899, 12853875237, 12848663431, 12842732186,
  12836079535, 12828703322, 12820601124, 12811770735, 12802209502, 12791915066, 12780884514, 12769115118, 12756603949, 12743347942,
  12729343931, 12714588590, 12699078420, 12682809806, 12665778978, 12647982006, 12629414808, 12610073086, 12589952543, 12569048489,
  12547356026, 12524870035, 12501585162, 12477495800, 12452596080, 12426879842, 12400340624, 12372971635, 12344765817, 12315715614,
  12285813052, 12255049702, 12223416636, 12190904373, 12157502826, 12123201225, 12087988073, 12051850952, 12014776456, 11976750034,
  11937755789, 11897776235, 11856791931, 11814781033, 11771718630, 11727575026, 11682955773, 11637868795, 11592300711, 11546232538,
  11499672217, 11452616867, 11405157184, 11357118868, 11308582204, 11259544180, 11210001744, 11159951801, 11109391212, 11058316796,
  11006725326, 10954607627, 10901966287, 10848797938, 10795099162, 10740866492, 10686096409, 10630779150, 10574917288, 10518507142,
  10461544986, 10404027012, 10345942897, 10287295202, 10228079962, 10168293121, 10107930571, 10046988137, 9985461575, 9923346570,
  9860631807, 9797319759, 9733405888, 9668885575, 9603754121, 9538006743, 9471726348, 9404981315, 9337590304, 9269562928,
  9200878908, 9131532744, 9061534223, 8990862257, 8919511052, 8847569725, 8774937084, 8701606948, 8627573041, 8552828926,
  8477368046, 8401183725, 8324286260, 8246651489, 8168272290, 8089141346, 8009269213, 7928630211, 7847216549, 7765038936,
  7682070434, 7598360236, 7513861483, 7428545919, 7342404539, 7255428065, 7167607001, 7078952457, 6989433522, 6899039915,
  6807761094, 6715586180, 6622526483, 6528547990, 6433638845, 6337786859, 6241013774, 6143290439, 6044551472, 5944837422,
  5844121815, 5742367537, 5639600447, 5535760385, 5430882775, 5324893222, 5217812927, 5109613098, 5000272912, 4889776460,
  4778099468, 4665216458, 4551108534, 4435752061, 4319122539, 4201196244, 4081940865, 3961352366, 3839375416, 3715978186,
  3591127118, 3464786478, 3336918071, 3207482117, 3076435062, 2943731479, 2809322031, 2673165270, 2535189334, 2395332423,
  2253527509, 2109701071, 1963772419, 1815653127, 1665244634, 1512441380, 1357112270, 1199116340, 1038291486, 874448123,
  707363731, 536766648, 362325097, 183618611, 0]

private def eVec130 : List Nat :=
[0, 14160472, 28228009, 42202107, 56082275, 69868035, 83558923, 97154488, 110654289, 124057899,
  137364905, 150574902, 163687502, 176702324, 189619001, 202437177, 215156507, 227776659, 240297309, 252718146,
  265038868, 277259185, 289378818, 301397495, 313314958, 325130956, 336845250, 348457610, 359967814, 371375651,
  382680920, 393883427, 404982990, 415979432, 426872588, 437662300, 448348420, 458930807, 469409329, 479783861,
  490054288, 500220503, 510282403, 520239898, 530092902, 539841338, 549485136, 559024232, 568458572, 577788106,
  587012794, 596132600, 605147496, 614057461, 622862480, 631562545, 640157653, 648647808, 657033022, 665313309,
  673488694, 681559203, 689524870, 697385736, 705141845, 712793249, 720340003, 727782169, 735119813, 742353008,
  749481830, 756506362, 763426690, 770242906, 776955106, 783563392, 790067869, 796468647, 802765842, 808959573,
  815049962, 821037137, 826921230, 832702378, 838380719, 843956397, 849429561, 854800362, 860068954, 865235497,
  870300153, 875263088, 880124472, 884884478, 889543281, 894101061, 898558002, 902914288, 907170110, 911325659,
  915381130, 919336720, 923192632, 926949069, 930606237, 934164345, 937623605, 940984232, 944246442, 947410456,
  950476494, 953444782, 956315545, 959089014, 961765418, 964344992, 966827971, 969215098, 971507111, 973704740,
  975808713, 977819749, 979738564, 981565866, 983302360, 984948745, 986505713, 987973952, 989354145, 990646968,
  991853096, 992973193, 994007922, 994957939, 995823896, 996606441, 997306213, 997923851, 998459985, 998915244,
  999290248, 999585615, 999801959, 999939886, 1000000000, 999982900, 999889179, 999719427, 999474228, 999154164,
  998759810, 998291737, 997750512, 997136699, 996450855, 995693535, 994865289, 993966661, 992998194, 991960425,
  990853886, 989679107, 988436613, 987126925, 985750559, 984308028, 982799841, 981226504, 979588518, 977886379,
  976120581, 974291615, 972399965, 970446115, 968430542, 966353721, 964216124, 962018218, 959760467, 957443331,
  955067267, 952632728, 950140165, 947590023, 944982745, 942318772, 939598538, 936822477, 933991018, 931104588,
  928163609, 925168501, 922119680, 919017560, 915862550, 912655057, 909395485, 906084234, 902721703, 899308285,
  895844373, 892330353, 888766613, 885153534, 881491495, 877780874, 874022045, 870215377, 866361239, 862459996,
  858512011, 854517643, 850477249, 846391183, 842259796, 838083436, 833862451, 829597182, 825287971, 820935156,
  816539072, 812100052, 807618426, 803094523, 798528666, 793921179, 789272383, 784582594, 779852128, 775081299,
  770270416, 765419788, 760529721, 755600517, 750632478, 745625903, 740581088, 735498327, 730377912, 725220132,
  720025276, 714793629, 709525472, 704221088, 698880755, 693504750, 688128745, 682752740, 677376735, 672000730,
  666624725, 661248720, 655872715, 650496710, 645120705, 639744700, 634368695, 628992690, 623616685, 618240680,
  612864675, 607488670, 602112665, 596736660, 591360655, 585984650, 580608645, 575232640, 569856635, 564480630,
  559104624, 553728618, 548352612, 542976606, 537600600, 532224594, 526848588, 521472582, 516096576, 510720570,
  505344564, 499968558, 494592552, 489216546, 483840540, 478464534, 473088528, 467712522, 462336516, 456960510,
  451584504, 446208498, 440832492, 435456486, 430080480, 424704474, 419328468, 413952462, 408576456, 403200450,
  397824444, 392448438, 387072432, 381696426, 376320420, 370944414, 365568408, 360192402, 354816396, 349440390,
  344064384, 338688378, 333312372, 327936366, 322560360, 317184354, 311808348, 306432342, 301056336, 295680330,
  290304324, 284928318, 279552312, 274176306, 268800300, 263424294, 258048288, 252672282, 247296276, 241920270,
  236544264, 231168258, 225792252, 220416246, 215040240, 209664234, 204288228, 198912222, 193536216, 188160210,
  182784204, 177408198, 172032192, 166656186, 161280180, 155904174, 150528168, 145152162, 139776156, 134400150,
  129024144, 123648138, 118272132, 112896126, 107520120, 102144114, 96768108, 91392102, 86016096, 80640090,
  75264084, 69888078, 64512072, 59136066, 53760060, 48384054, 43008048, 37632042, 32256036, 26880030,
  21504024, 16128018, 10752012, 5376006, 0]

private def u130 : List Nat :=
[0, 135705703, 270688881, 404949537, 538487685, 671303349, 803396566, 934767382, 1065415854, 1195342049,
  1324546042, 1453027918, 1580787771, 1707825703, 1834141824, 1959736252, 2084609111, 2208760533, 2332190656, 2454899625,
  2576887590, 2698154708, 2818701139, 2938527049, 3057632608, 3176017990, 3293683375, 3410628941, 3526854880, 3642361393,
  3757148684, 3871216958, 3984566420, 4097197276, 4209109732, 4320303994, 4430780268, 4540538763, 4649579686, 4757903244,
  4865509641, 4972399077, 5078571750, 5184027854, 5288767581, 5392791118, 5496098649, 5598690351, 5700566398, 5801726958,
  5902172192, 6001902258, 6100917305, 6199217479, 6296802919, 6393673756, 6489830113, 6585272103, 6679999831, 6774013391,
  6867312870, 6959898340, 7051769865, 7142927496, 7233371273, 7323101224, 7412117363, 7500419691, 7588008196, 7674882852,
  7761043617, 7846490432, 7931223224, 8015241901, 8098546354, 8181136456, 8263012061, 8344173004, 8424619098, 8504350136,
  8583365889, 8661666105, 8739250509, 8816118801, 8892270655, 8967705720, 9042423615, 9116423932, 9189706234, 9262270052,
  9334114887, 9405240204, 9475645434, 9545329971, 9614293170, 9682534347, 9750052774, 9816847681, 9882918250, 9948263616,
  10012882863, 10076775019, 10139939056, 10202373884, 10264078350, 10325051231, 10385291232, 10444796978, 10503567009, 10561599775,
  10618893624, 10675446795, 10731257407, 10786323442, 10840642732, 10894212932, 10947031487, 10999100521, 11050422201, 11100998575,
  11150831529, 11199922996, 11248274873, 11295889738, 11342768809, 11388913913, 11434326839, 11479009339, 11522963128, 11566189883,
  11608691244, 11650468814, 11691524113, 11731858669, 11771473972, 11810371474, 11848552590, 11886018697, 11922771086, 11958811057,
  11994139874, 12028758760, 12062668901, 12095871394, 12128367347, 12160157829, 12191243870, 12221626461, 12251306551, 12280285052,
  12308562833, 12336140672, 12363019358, 12389199640, 12414682225, 12439467779, 12463556925, 12486950921, 12509651540, 12531659146,
  12552974176, 12573596905, 12593527566, 12612766464, 12631313740, 12649169489, 12666334491, 12682808742, 12698592190, 12713684736,
  12728086230, 12741796475, 12754815224, 12767142309, 12778777380, 12789720034, 12799969814, 12809526348, 12818389071, 12826557360,
  12834030680, 12840808294, 12846889848, 12852274630, 12856961717, 12860950124, 12864238801, 12866826634, 12868712602, 12869895456,
  12870373876, 12870146471, 12869211777, 12867568429, 12865214811, 12862149227, 12858369902, 12853875240, 12848663434, 12842732189,
  12836079538, 12828703325, 12820601127, 12811770738, 12802209505, 12791915069, 12780884517, 12769115121, 12756603952, 12743347945,
  12729343934, 12714588593, 12699078423, 12682809809, 12665778981, 12647982009, 12629414811, 12610073089, 12589952546, 12569048492,
  12547356029, 12524870038, 12501585165, 12477495803, 12452596083, 12426879845, 12400340627, 12372971638, 12344765820, 12315715617,
  12285813055, 12255049705, 12223416639, 12190904376, 12157502829, 12123201228, 12087988076, 12051850955, 12014776459, 11976750037,
  11937755792, 11897776238, 11856791934, 11814781036, 11771718633, 11727575029, 11682955776, 11637868798, 11592300714, 11546232541,
  11499672219, 11452616869, 11405157186, 11357118870, 11308582206, 11259544182, 11210001746, 11159951803, 11109391214, 11058316798,
  11006725328, 10954607629, 10901966289, 10848797940, 10795099164, 10740866494, 10686096411, 10630779152, 10574917290, 10518507144,
  10461544988, 10404027014, 10345942899, 10287295204, 10228079964, 10168293123, 10107930573, 10046988139, 9985461577, 9923346572,
  9860631809, 9797319761, 9733405890, 9668885577, 9603754123, 9538006745, 9471726350, 9404981317, 9337590306, 9269562930,
  9200878910, 9131532746, 9061534225, 8990862259, 8919511054, 8847569727, 8774937086, 8701606950, 8627573043, 8552828928,
  8477368048, 8401183727, 8324286262, 8246651491, 8168272292, 8089141348, 8009269215, 7928630213, 7847216551, 7765038938,
  7682070436, 7598360238, 7513861484, 7428545920, 7342404540, 7255428066, 7167607002, 7078952458, 6989433523, 6899039916,
  6807761095, 6715586181, 6622526484, 6528547991, 6433638846, 6337786860, 6241013775, 6143290440, 6044551473, 5944837423,
  5844121816, 5742367538, 5639600448, 5535760386, 5430882776, 5324893223, 5217812928, 5109613099, 5000272913, 4889776461,
  4778099469, 4665216459, 4551108535, 4435752062, 4319122540, 4201196245, 4081940866, 3961352367, 3839375417, 3715978187,
  3591127119, 3464786479, 3336918072, 3207482118, 3076435063, 2943731480, 2809322032, 2673165271, 2535189335, 2395332424,
  2253527510, 2109701072, 1963772420, 1815653128, 1665244635, 1512441381, 1357112271, 1199116341, 1038291487, 874448124,
  707363732, 536766649, 362325098, 183618612, 0]

private def c172_m0 : List Nat :=
[0, 112865039, 225137323, 336816434, 447901934, 558393364, 668290244, 777592071, 886298319, 994408439,
  1101921855, 1208837966, 1315156143, 1420875729, 1525996036, 1630516347, 1734435910, 1837753940, 1940469614, 2042582071,
  2144090410, 2244993687, 2345290910, 2444981039, 2544062981, 2642535585, 2740397640, 2837647866, 2934284909, 3030307333,
  3125713608, 3220502097, 3314671036, 3408221792, 3501155715, 3593474136, 3685178369, 3776270068, 3866751036, 3956622516,
  4045885733, 4134541871, 4222592120, 4310037653, 4396879625, 4483119172, 4568757389, 4653795377, 4738234220, 4822074984,
  4905318717, 4987966423, 5070019062, 5151477629, 5232343155, 5312616545, 5392298658, 5471390446, 5549892813, 5627806675,
  5705133067, 5781872811, 5858026682, 5933595466, 6008579986, 6082980991, 6156799210, 6230035354, 6302690116, 6374764170,
  6446258200, 6517172873, 6587508805, 6657266595, 6726446852, 6795050166, 6863077171, 6930528418, 6997404345, 7063705434,
  7129432147, 7194585470, 7259165371, 7323172284, 7386606623, 7449468783, 7511759137, 7573478039, 7634625822, 7695202798,
  7755209224, 7814645371, 7873511488, 7931807802, 7989534521, 8046691829, 8103279853, 8159298734, 8214748592, 8269629522,
  8323941599, 8377684836, 8430859261, 8483464879, 8535501671, 8586969595, 8637868584, 8688198547, 8737959369, 8787150869,
  8835772881, 8883825215, 8931307655, 8978219958, 9024561855, 9070333561, 9115535686, 9160167784, 9204229466, 9247720227,
  9290639535, 9332986916, 9374761776, 9415963492, 9456591963, 9496646498, 9536126376, 9575030844, 9613359114, 9651110365,
  9688283743, 9724878458, 9760893584, 9796328160, 9831181186, 9865451731, 9899138719, 9932241035, 9964757633, 9996687317,
  10028029182, 10058782058, 10088944616, 10118515483, 10147493239, 10175876418, 10203663627, 10230853301, 10257443824, 10283433528,
  10308820693, 10333603672, 10357780631, 10381349679, 10404308863, 10426656368, 10448390221, 10469508079, 10490007849, 10509887296,
  10529143982, 10547775634, 10565779641, 10583153614, 10599894746, 10616000367, 10631467657, 10646293690, 10660475465, 10674009857,
  10686893611, 10699123381, 10710695701, 10721606985, 10731853528, 10741431460, 10750336907, 10758565698, 10766113500, 10772975810,
  10779147943, 10784625017, 10789401949, 10793473431, 10796833921, 10799477621, 10801398526, 10802590247, 10803046072, 10802758937,
  10801721391, 10799925556, 10797363083, 10794025097, 10789902158, 10784984118, 10779260063, 10772718197, 10765345683, 10757128457,
  10748050945, 10738095714, 10727242946, 10715468801, 10703310291, 10690765712, 10677833332, 10664511411, 10650859788, 10636905709,
  10622554752, 10607805115, 10592650710, 10577093961, 10561133009, 10544765973, 10527990954, 10510801643, 10493200492, 10475185541,
  10456754807, 10437906289, 10418633442, 10398929635, 10378801912, 10358257399, 10337275484, 10315849310, 10293995423, 10271706932,
  10248986375, 10225855443, 10202278360, 10178247982, 10153766801, 10128842244, 10103462106, 10077623957, 10051325329, 10024563744,
  9997336682, 9969646697, 9941491241, 9912862560, 9883757998, 9854180143, 9824126306, 9793604408, 9762601066, 9731097294,
  9699101030, 9666609391, 9633713069, 9600237761, 9566263751, 9531788023, 9496807521, 9461319148, 9425319762, 9388806178,
  9351775167, 9314217550, 9276135912, 9237526880, 9198387035, 9158712905, 9118500967, 9077741456, 9036436940, 8994583734,
  8952178109, 8909216253, 8865687839, 8821595423, 8776935037, 8731702620, 8685894060, 8639505177, 8592531724, 8544969380,
  8496806825, 8448046529, 8398683948, 8348714458, 8298133354, 8246935849, 8195204844, 8143008712, 8090166108, 8036686640,
  7982550022, 7927750748, 7872298599, 7816172481, 7759366594, 7701970048, 7643881644, 7585095194, 7525604415, 7465402862,
  7404483972, 7342841059, 7280484414, 7217389865, 7153550283, 7088958343, 7023624591, 6957523338, 6890646784, 6823005627,
  6754572920, 6685397846, 6615433534, 6544651719, 6473043383, 6400599237, 6327309773, 6253186088, 6178197257, 6102332986,
  6025582721, 5947935566, 5869402818, 5789950447, 5709566581, 5628239015, 5545989473, 5462788786, 5378571553, 5293378302,
  5207182540, 5119947130, 5031697909, 4942374692, 4852012879, 4760538049, 4667971374, 4574284035, 4479455177, 4383468859,
  4286300773, 4187925406, 4088323822, 3987472346, 3885346435, 3781922319, 3677167637, 3571078300, 3463598920, 3354697607,
  3244340737, 3132492504, 3019114636, 2904167268, 2787606752, 2669387560, 2549460240, 2427783220, 2304284497, 2178902113,
  2051568862, 1922211016, 1790747651, 1657090065, 1521139371, 1382789618, 1241909235, 1098356659, 951969020, 802555710,
  649892775, 493706407, 333661245, 169329661, 0]

private def c172_out : List Nat :=
[0, 112865031, 225137308, 336816412, 447901905, 558393328, 668290200, 777592020, 886298261, 994408374,
  1101921783, 1208837887, 1315156057, 1420875636, 1525995936, 1630516240, 1734435796, 1837753819, 1940469487, 2042581938,
  2144090271, 2244993541, 2345290758, 2444980881, 2544062817, 2642535416, 2740397465, 2837647686, 2934284724, 3030307142,
  3125713411, 3220501895, 3314670829, 3408221580, 3501155498, 3593473914, 3685178142, 3776269836, 3866750799, 3956622274,
  4045885487, 4134541620, 4222591865, 4310037393, 4396879360, 4483118903, 4568757115, 4653795098, 4738233936, 4822074695,
  4905318424, 4987966126, 5070018761, 5151477324, 5232342846, 5312616232, 5392298341, 5471390125, 5549892489, 5627806347,
  5705132736, 5781872477, 5858026345, 5933595125, 6008579642, 6082980643, 6156798859, 6230035000, 6302689759, 6374763810,
  6446257837, 6517172507, 6587508436, 6657266223, 6726446477, 6795049789, 6863076791, 6930528036, 6997403961, 7063705047,
  7129431757, 7194585077, 7259164975, 7323171885, 7386606222, 7449468380, 7511758732, 7573477632, 7634625413, 7695202387,
  7755208811, 7814644956, 7873511071, 7931807384, 7989534101, 8046691407, 8103279429, 8159298309, 8214748165, 8269629094,
  8323941169, 8377684404, 8430858828, 8483464445, 8535501236, 8586969158, 8637868146, 8688198108, 8737958928, 8787150426,
  8835772437, 8883824770, 8931307209, 8978219511, 9024561407, 9070333112, 9115535237, 9160167334, 9204229015, 9247719776,
  9290639083, 9332986463, 9374761323, 9415963039, 9456591509, 9496646044, 9536125922, 9575030389, 9613358658, 9651109909,
  9688283287, 9724878002, 9760893128, 9796327704, 9831180730, 9865451275, 9899138263, 9932240579, 9964757177, 9996686861,
  10028028727, 10058781603, 10088944161, 10118515028, 10147492784, 10175875964, 10203663173, 10230852847, 10257443370, 10283433075,
  10308820240, 10333603220, 10357780180, 10381349228, 10404308412, 10426655918, 10448389771, 10469507630, 10490007401, 10509886849,
  10529143536, 10547775189, 10565779197, 10583153171, 10599894304, 10615999926, 10631467217, 10646293251, 10660475027, 10674009421,
  10686893176, 10699122947, 10710695269, 10721606555, 10731853100, 10741431033, 10750336482, 10758565275, 10766113079, 10772975391,
  10779147525, 10784624601, 10789401535, 10793473019, 10796833510, 10799477212, 10801398119, 10802589842, 10803045669, 10802758536,
  10801720992, 10799925158, 10797362686, 10794024701, 10789901764, 10784983726, 10779259673, 10772717809, 10765345297, 10757128073,
  10748050563, 10738095334, 10727242568, 10715468425, 10703309917, 10690765340, 10677832962, 10664511043, 10650859422, 10636905345,
  10622554390, 10607804755, 10592650352, 10577093605, 10561132655, 10544765621, 10527990604, 10510801296, 10493200148, 10475185199,
  10456754468, 10437905952, 10418633107, 10398929303, 10378801582, 10358257071, 10337275159, 10315848987, 10293995102, 10271706613,
  10248986059, 10225855129, 10202278048, 10178247672, 10153766493, 10128841938, 10103461802, 10077623655, 10051325029, 10024563446,
  9997336386, 9969646404, 9941490950, 9912862271, 9883757711, 9854179858, 9824126023, 9793604127, 9762600787, 9731097017,
  9699100755, 9666609118, 9633712798, 9600237492, 9566263484, 9531787758, 9496807259, 9461318888, 9425319504, 9388805922,
  9351774913, 9314217298, 9276135662, 9237526633, 9198386790, 9158712662, 9118500727, 9077741218, 9036436705, 8994583502,
  8952177879, 8909216025, 8865687614, 8821595200, 8776934816, 8731702401, 8685893843, 8639504963, 8592531512, 8544969170,
  8496806618, 8448046324, 8398683745, 8348714257, 8298133155, 8246935652, 8195204649, 8143008519, 8090165917, 8036686451,
  7982549835, 7927750563, 7872298416, 7816172300, 7759366415, 7701969871, 7643881469, 7585095021, 7525604244, 7465402693,
  7404483805, 7342840895, 7280484252, 7217389706, 7153550126, 7088958188, 7023624438, 6957523187, 6890646635, 6823005481,
  6754572776, 6685397704, 6615433395, 6544651582, 6473043248, 6400599104, 6327309642, 6253185959, 6178197131, 6102332863,
  6025582600, 5947935448, 5869402702, 5789950334, 5709566471, 5628238907, 5545989367, 5462788682, 5378571451, 5293378202,
  5207182442, 5119947034, 5031697815, 4942374601, 4852012791, 4760537963, 4667971291, 4574283954, 4479455098, 4383468782,
  4286300698, 4187925333, 4088323751, 3987472277, 3885346369, 3781922255, 3677167575, 3571078240, 3463598862, 3354697552,
  3244340684, 3132492454, 3019114588, 2904167222, 2787606708, 2669387518, 2549460201, 2427783184, 2304284463, 2178902082,
  2051568833, 1922210990, 1790747627, 1657090043, 1521139351, 1382789600, 1241909219, 1098356645, 951969008, 802555700,
  649892767, 493706401, 333661241, 169329659, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 374 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 244 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 69508296 70047120 1000000 tailC_130_1024 244 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 141096868754 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    141096868754 * 538824 ^ 40 ≤ 3 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 374, (runPrimalTours 374 130 1024 40 (gsInitList180 374)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 374) (b := 130) (epsP := 1024) (s_sub_b := 244) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 69508296) (bp := 70047120) (p := 538824) (q := 1000000)
    (D := 1000000000) (A := 141096868754) (B := 3) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 374 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 202) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 374 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 202) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 374 172 44000 16 u130 = c172_out := by
  have ha0 : runPrimalTours 374 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 374 172 44000 16 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 374 172 44000 t u130) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 374 172 44000 14 2 u130).trans
        ((congrArg (runPrimalTours 374 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 374 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 374 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 112865030 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 374 W14_D_FIN W14_EPS_172 (runCone 374 w14OuterCone c172_out) = 112865030 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 112865030 D24 (28894310 * 28894310) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 374 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 374 374 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 374 374 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 374, (gsSchedUQ24_180 374 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 374 w14OuterStages = (runPrimalTours 374 172 W14_EPS_172 16 (runPrimalTours 374 130 W14_EPS_PRE 40 (gsInitList180 374))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 374 w14OuterStages = (runPrimalTours 374 172 44000 16 (runPrimalTours 374 130 1024 40 (gsInitList180 374))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 374 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 374) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 374) (le_refl 374)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 374) (le_refl 374)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 112865030 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 374 W14_D_FIN W14_EPS_172
            (runCone 374 w14OuterCone (gsSchedUQ24_180 374 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 374 W14_D_FIN W14_EPS_172 (runCone 374 w14OuterCone c172_out) := hmono_n
      _ = 112865030 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((112865030 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((28894310 * 28894310 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
