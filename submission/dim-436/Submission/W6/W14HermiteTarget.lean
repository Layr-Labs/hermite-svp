import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 436` Hermite Multiplier (`gamma = 490847 / 10000 = 49.084700`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x21` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `130645469` (`gamma_exact = 49.084259 <= 49.084700`).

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
def W14_GAMMA_NUM : Nat := 490847
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 21 W14_EPS_172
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
[0, 1098761280, 2192470784, 3281128512, 4364734464, 5443288640, 6516791040, 7585241664, 8648640512, 9706987584,
  10760282880, 11808526400, 12851718144, 13889858112, 14922946304, 15950982720, 16973967360, 17991900224, 19004781312, 20012610624,
  21015388160, 22013113920, 23005787904, 23993410112, 24975980544, 25953499200, 26925966080, 27893381184, 28855744512, 29813056064,
  30765315840, 31712523840, 32654680064, 33591784512, 34523837184, 35450838080, 36372787200, 37289684544, 38201530112, 39108323904,
  40010065920, 40906756160, 41798394624, 42684981312, 43566516224, 44442999360, 45314430720, 46180810304, 47042138112, 47898414144,
  48749638400, 49595810880, 50436931584, 51273000512, 52104017664, 52929983040, 53750896640, 54566758464, 55377568512, 56183326784,
  56984033280, 57779688000, 58570290944, 59355842112, 60136341504, 60911789120, 61682184960, 62447529024, 63207821312, 63963061824,
  64713250560, 65458387520, 66198472704, 66933506112, 67663487744, 68388417600, 69108295680, 69823121984, 70532896512, 71237619264,
  71937290240, 72631909440, 73321476864, 74005992512, 74685456384, 75359868480, 76029228800, 76693537344, 77352794112, 78006999104,
  78656152320, 79300253760, 79939303424, 80573301312, 81202247424, 81826141760, 82444984320, 83058775104, 83667514112, 84271201344,
  84869836800, 85463420480, 86051952384, 86635432512, 87213860864, 87787237440, 88355562240, 88918835264, 89477056512, 90030225984,
  90578343680, 91121409600, 91659423744, 92192386112, 92720296704, 93243155520, 93760962560, 94273717824, 94781421312, 95284073024,
  95781672960, 96274221120, 96761717504, 97244162112, 97721554944, 98193896000, 98661185280, 99123422784, 99580608512, 100032742464,
  100479824640, 100921855040, 101358833664, 101790760512, 102217635584, 102639458880, 103056230400, 103467950144, 103874618112, 104276234304,
  104672798720, 105064311360, 105450772224, 105832181312, 106208538624, 106579844160, 106946097920, 107307299904, 107663450112, 108014548544,
  108360595200, 108701590080, 109037533184, 109368424512, 109694264064, 110015051840, 110330787840, 110641472064, 110947104512, 111247685184,
  111543214080, 111833691200, 112119116544, 112399490112, 112674811904, 112945081920, 113210300160, 113470466624, 113725581312, 113975644224,
  114220655360, 114460614720, 114695522304, 114925378112, 115150182144, 115369934400, 115584634880, 115794283584, 115998880512, 116198425664,
  116392919040, 116582360640, 116766750464, 116946088512, 117120374784, 117289609280, 117453792000, 117612922944, 117767002112, 117916029504,
  118060005120, 118198928960, 118332801024, 118461621312, 118585389824, 118704106560, 118817771520, 118926384704, 119029946112, 119128455744,
  119221913600, 119310319680, 119393673984, 119471976512, 119545227264, 119613426240, 119676573440, 119734668864, 119787712512, 119835704384,
  119878644480, 119916532800, 119949369344, 119977154112, 119999887104, 120017568320, 120030197760, 120037775424, 120040301312, 120037775424,
  120030197760, 120017568320, 119999887104, 119977154112, 119949369344, 119916532800, 119878644480, 119835704384, 119787712512, 119734668864,
  119676573440, 119613426240, 119545227264, 119471976512, 119393673984, 119310319680, 119221913600, 119128455744, 119029946112, 118926384704,
  118817771520, 118704106560, 118585389824, 118461621312, 118332801024, 118198928960, 118060005120, 117916029504, 117767002112, 117612922944,
  117453792000, 117289609280, 117120374784, 116946088512, 116766750464, 116582360640, 116392919040, 116198425664, 115998880512, 115794283584,
  115584634880, 115369934400, 115150182144, 114925378112, 114695522304, 114460614720, 114220655360, 113975644224, 113725581312, 113470466624,
  113210300160, 112945081920, 112674811904, 112399490112, 112119116544, 111833691200, 111543214080, 111247685184, 110947104512, 110641472064,
  110330787840, 110015051840, 109694264064, 109368424512, 109037533184, 108701590080, 108360595200, 108014548544, 107663450112, 107307299904,
  106946097920, 106579844160, 106208538624, 105832181312, 105450772224, 105064311360, 104672798720, 104276234304, 103874618112, 103467950144,
  103056230400, 102639458880, 102217635584, 101790760512, 101358833664, 100921855040, 100479824640, 100032742464, 99580608512, 99123422784,
  98661185280, 98193896000, 97721554944, 97244162112, 96761717504, 96274221120, 95781672960, 95284073024, 94781421312, 94273717824,
  93760962560, 93243155520, 92720296704, 92192386112, 91659423744, 91121409600, 90578343680, 90030225984, 89477056512, 88918835264,
  88355562240, 87787237440, 87213860864, 86635432512, 86051952384, 85463420480, 84869836800, 84271201344, 83667514112, 83058775104,
  82444984320, 81826141760, 81202247424, 80573301312, 79939303424, 79300253760, 78656152320, 78006999104, 77352794112, 76693537344,
  76029228800, 75359868480, 74685456384, 74005992512, 73321476864, 72631909440, 71937290240, 71237619264, 70532896512, 69823121984,
  69108295680, 68388417600, 67663487744, 66933506112, 66198472704, 65458387520, 64713250560, 63963061824, 63207821312, 62447529024,
  61682184960, 60911789120, 60136341504, 59355842112, 58570290944, 57779688000, 56984033280, 56183326784, 55377568512, 54566758464,
  53750896640, 52929983040, 52104017664, 51273000512, 50436931584, 49595810880, 48749638400, 47898414144, 47042138112, 46180810304,
  45314430720, 44442999360, 43566516224, 42684981312, 41798394624, 40906756160, 40010065920, 39108323904, 38201530112, 37289684544,
  36372787200, 35450838080, 34523837184, 33591784512, 32654680064, 31712523840, 30765315840, 29813056064, 28855744512, 27893381184,
  26925966080, 25953499200, 24975980544, 23993410112, 23005787904, 22013113920, 21015388160, 20012610624, 19004781312, 17991900224,
  16973967360, 15950982720, 14922946304, 13889858112, 12851718144, 11808526400, 10760282880, 9706987584, 8648640512, 7585241664,
  6516791040, 5443288640, 4364734464, 3281128512, 2192470784, 1098761280, 0]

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
[0, 157795494, 314872181, 471230099, 626869285, 781789775, 935991605, 1089474809, 1242239419, 1394285467,
  1545612984, 1696221997, 1846112533, 1995284616, 2143738269, 2291473513, 2438490364, 2584788838, 2730368947, 2875230700,
  3019374104, 3162799160, 3305505868, 3447494223, 3588764216, 3729315833, 3869149057, 4008263865, 4146660230, 4284338118,
  4421297490, 4557538302, 4693060503, 4827864034, 4961948831, 5095314822, 5227961927, 5359890058, 5491099117, 5621588999,
  5751359587, 5880410755, 6008742366, 6136354271, 6263246308, 6389418303, 6514870067, 6639601397, 6763612071, 6886901852,
  7009470519, 7131317871, 7252443722, 7372847905, 7492530267, 7611490671, 7729729001, 7847245152, 7964039033, 8080110568,
  8195459694, 8310086364, 8423990542, 8537172206, 8649631345, 8761367962, 8872382071, 8982673696, 9092242874, 9201089651,
  9309214084, 9416616240, 9523296194, 9629254031, 9734489845, 9839003738, 9942795820, 10045866209, 10148215029, 10249842412,
  10350748496, 10450933426, 10550397352, 10649140431, 10747162823, 10844464694, 10941046214, 11036907557, 11132048902, 11226470429,
  11320172329, 11413154803, 11505418055, 11596962290, 11687787713, 11777894530, 11867282947, 11955953170, 12043905405, 12131139861,
  12217656746, 12303456265, 12388538623, 12472904020, 12556552654, 12639484719, 12721700407, 12803199906, 12883983398, 12964051061,
  13043403069, 13122039590, 13199960786, 13277166813, 13353657821, 13429433956, 13504495357, 13578842156, 13652474474, 13725392426,
  13797596115, 13869085636, 13939861075, 14009922506, 14079269992, 14147903584, 14215823322, 14283029234, 14349521334, 14415299623,
  14480364089, 14544714706, 14608351432, 14671274208, 14733482961, 14794977599, 14855758013, 14915824076, 14975175642, 15033812546,
  15091734601, 15148941600, 15205433314, 15261209491, 15316269856, 15370614109, 15424241925, 15477152951, 15529346807, 15580823086,
  15631581349, 15681621128, 15730941924, 15779543202, 15827424393, 15874584891, 15921024051, 15966741189, 16011735578, 16056006446,
  16099552977, 16142374305, 16184469513, 16225837630, 16266477628, 16306388417, 16345568844, 16384017686, 16421733648, 16458715355,
  16494961347, 16530470074, 16565239884, 16599269016, 16632555589, 16665097586, 16696892837, 16727938998, 16758233514, 16787778509,
  16816576150, 16844628485, 16871937400, 16898504829, 16924332667, 16949423493, 16973778525, 16997399590, 17020288477, 17042446938,
  17063876688, 17084579404, 17104556727, 17123810259, 17142341519, 17160152036, 17177243300, 17193616763, 17209273840, 17224215908,
  17238444258, 17251960190, 17264764968, 17276859815, 17288245917, 17298924371, 17308896285, 17318162728, 17326724730, 17334583282,
  17341739334, 17348193796, 17353947539, 17359001339, 17363355986, 17367012229, 17369970775, 17372232290, 17373797398, 17374667355,
  17374843935, 17374327503, 17373118494, 17371217184, 17368623806, 17365338665, 17361361902, 17356693612, 17351334576, 17345284788,
  17338544197, 17331112704, 17322990159, 17314176365, 17304671075, 17294474122, 17283585154, 17272003769, 17259729510, 17246762006,
  17233100690, 17218744940, 17203694221, 17187947796, 17171505311, 17154366054, 17136529103, 17117993471, 17098758109, 17078821903,
  17058183833, 17036842648, 17014797029, 16992045585, 16968586852, 16944419465, 16919541808, 16893952185, 16867648821, 16840630120,
  16812894276, 16784438992, 16755262302, 16725362050, 16694735813, 16663381385, 16631296113, 16598477638, 16564923047, 16530629612,
  16495594404, 16459814358, 16423286308, 16386006928, 16347972719, 16309180066, 16269625199, 16229304188, 16188212952, 16146347191,
  16103702609, 16060274516, 16016058014, 15971047984, 15925239072, 15878625671, 15831201912, 15782961635, 15733898379, 15684005351,
  15633275494, 15581701252, 15529274651, 15475987262, 15421830157, 15366793855, 15310868269, 15254042629, 15196305438, 15137644278,
  15078045743, 15017495282, 14955976998, 14893473405, 14829965062, 14765430125, 14699843683, 14633176040, 14566032748, 14498421731,
  14430329608, 14361737396, 14292653036, 14223073648, 14153089926, 14082527571, 14011466868, 13939904806, 13867838331, 13795264349,
  13722179721, 13648581266, 13574465757, 13499824019, 13424658640, 13348966252, 13272743437, 13195986729, 13118692607, 13040851309,
  12962465408, 12883531223, 12804045028, 12724003015, 12643394862, 12562223128, 12480483849, 12398172969, 12315286380, 12231819907,
  12147769306, 12063130262, 11977891460, 11892055373, 11805617463, 11718573112, 11630917619, 11542646202, 11453841769, 11364572697,
  11274657647, 11184106232, 11092898173, 11001027970, 10908505410, 10815309405, 10721434161, 10626968795, 10531812115, 10435957940,
  10339399994, 10242131840, 10144146922, 10045438562, 9946017058, 9845858248, 9744955010, 9643300027, 9540903855, 9437740814,
  9333803113, 9229101461, 9123608920, 9017374683, 8910351891, 8802512288, 8693846869, 8584346357, 8474001255, 8362822673,
  8250779699, 8137862053, 8024059193, 7909360240, 7793776504, 7677273972, 7559840788, 7441464763, 7322167639, 7201920265,
  7080657259, 6958419170, 6835179524, 6710901207, 6585610079, 6459245978, 6331844330, 6203330738, 6073726404, 5943002536,
  5811138311, 5678117820, 5543916789, 5408509740, 5271877777, 5133997265, 4994843704, 4854393370, 4712613953, 4569501415,
  4425000426, 4279079157, 4131704050, 3982839371, 3832446925, 3680486932, 3526915838, 3371688217, 3214754730, 3056073930,
  2895573955, 2733193005, 2568864052, 2402513575, 2234060884, 2063417553, 1890485021, 1715157728, 1537304579, 1356784610,
  1173435717, 987068316, 797459885, 604338764, 407373174, 206142650, 0]

private def eVec130 : List Nat :=
[0, 11319467, 22585462, 33797602, 44955510, 56058812, 67107138, 78100126, 89037415, 99918650,
  110743481, 121511561, 132222550, 142876109, 153471907, 164009616, 174488911, 184909474, 195270989, 205573147,
  215815641, 225998169, 236120434, 246182143, 256183007, 266122742, 276001066, 285817705, 295572386, 305264842,
  314894809, 324462028, 333966243, 343407203, 352784662, 362098376, 371348107, 380533619, 389654682, 398711069,
  407702557, 416628926, 425489962, 434285454, 443015193, 451678977, 460276607, 468807885, 477272620, 485670624,
  494001715, 502265719, 510462467, 518591798, 526653556, 534647593, 542573768, 550431942, 558221987, 565943778,
  573597197, 581182132, 588698476, 596146128, 603524994, 610834983, 618076011, 625248000, 632350876, 639384570,
  646349020, 653244167, 660069958, 666826344, 673513283, 680130736, 686678668, 693157052, 699565861, 705905075,
  712174680, 718374663, 724505018, 730565740, 736556833, 742478300, 748330152, 754112402, 759825067, 765468168,
  771041730, 776545782, 781980356, 787345488, 792641218, 797867589, 803024647, 808112441, 813131026, 818080457,
  822960795, 827772102, 832514444, 837187890, 841792512, 846328386, 850795589, 855194202, 859524309, 863785995,
  867979352, 872104469, 876161442, 880150367, 884071345, 887924477, 891709867, 895427623, 899077855, 902660672,
  906176191, 909624525, 913005795, 916320120, 919567623, 922748429, 925862664, 928910457, 931891939, 934807242,
  937656501, 940439852, 943157433, 945809384, 948395847, 950916965, 953372883, 955763747, 958089707, 960350911,
  962547511, 964679661, 966747513, 968751225, 970690953, 972566856, 974379093, 976127827, 977813218, 979435432,
  980994633, 982490988, 983924663, 985295827, 986604650, 987851303, 989035957, 990158785, 991219961, 992219659,
  993158056, 994035329, 994851654, 995607210, 996302177, 996936735, 997511065, 998025348, 998479767, 998874506,
  999209748, 999485679, 999702483, 999860346, 999959456, 1000000000, 999982165, 999906140, 999772115, 999580534,
  999331842, 999026477, 998664875, 998247469, 997774688, 997246958, 996664701, 996028338, 995338284, 994594953,
  993798754, 992950093, 992049375, 991097000, 990093365, 989038865, 987933891, 986778830, 985574069, 984319990,
  983016971, 981665390, 980265621, 978818032, 977322994, 975780870, 974192022, 972556811, 970875593, 969148721,
  967376548, 965559420, 963697685, 961791685, 959841761, 957848251, 955811489, 953731810, 951609542, 949445013,
  947238549, 944990472, 942701102, 940370757, 937999752, 935588400, 933137011, 930645893, 928115351, 925545690,
  922937209, 920290208, 917604983, 914881828, 912121034, 909322891, 906487687, 903615707, 900707232, 897762545,
  894781924, 891765645, 888713982, 885627208, 882505592, 879349403, 876158907, 872934367, 869676046, 866384203,
  863059096, 859700981, 856310112, 852886741, 849431118, 845943491, 842424106, 838873207, 835291037, 831677837,
  828033845, 824359298, 820654430, 816919476, 813154667, 809360232, 805536399, 801683395, 797801443, 793890767,
  789951587, 785984123, 781988592, 777965210, 773914192, 769835750, 765730094, 761597434, 757437979, 753251934,
  749039503, 744800890, 740536296, 736245920, 731929962, 727588618, 723222083, 718830551, 714414214, 709973263,
  705507888, 701018276, 696504614, 691967086, 687405877, 682821168, 678213141, 673581974, 668927846, 664250933,
  659551411, 654829453, 650085232, 645318919, 640530685, 635720697, 630889123, 626036130, 621183137, 616330144,
  611477151, 606624158, 601771165, 596918172, 592065179, 587212186, 582359193, 577506200, 572653207, 567800214,
  562947221, 558094228, 553241235, 548388242, 543535249, 538682256, 533829263, 528976270, 524123277, 519270284,
  514417291, 509564298, 504711305, 499858312, 495005319, 490152326, 485299333, 480446340, 475593347, 470740354,
  465887361, 461034368, 456181375, 451328382, 446475389, 441622396, 436769403, 431916410, 427063417, 422210424,
  417357431, 412504438, 407651445, 402798452, 397945459, 393092466, 388239473, 383386480, 378533487, 373680494,
  368827501, 363974508, 359121515, 354268522, 349415529, 344562536, 339709543, 334856550, 330003557, 325150564,
  320297571, 315444578, 310591585, 305738592, 300885599, 296032606, 291179613, 286326620, 281473627, 276620634,
  271767641, 266914648, 262061655, 257208662, 252355669, 247502676, 242649683, 237796690, 232943697, 228090704,
  223237711, 218384718, 213531725, 208678732, 203825739, 198972746, 194119753, 189266760, 184413767, 179560774,
  174707781, 169854788, 165001795, 160148802, 155295808, 150442814, 145589820, 140736826, 135883832, 131030838,
  126177844, 121324850, 116471856, 111618862, 106765868, 101912874, 97059880, 92206886, 87353892, 82500898,
  77647904, 72794910, 67941916, 63088922, 58235928, 53382934, 48529940, 43676946, 38823952, 33970958,
  29117964, 24264970, 19411976, 14558982, 9705988, 4852994, 0]

private def u130 : List Nat :=
[0, 157795495, 314872182, 471230100, 626869286, 781789776, 935991606, 1089474810, 1242239420, 1394285468,
  1545612985, 1696221998, 1846112534, 1995284617, 2143738270, 2291473514, 2438490365, 2584788839, 2730368948, 2875230701,
  3019374105, 3162799161, 3305505869, 3447494224, 3588764217, 3729315834, 3869149058, 4008263866, 4146660231, 4284338119,
  4421297491, 4557538303, 4693060504, 4827864035, 4961948832, 5095314823, 5227961928, 5359890059, 5491099118, 5621589000,
  5751359588, 5880410756, 6008742367, 6136354272, 6263246309, 6389418304, 6514870068, 6639601398, 6763612072, 6886901853,
  7009470520, 7131317872, 7252443723, 7372847906, 7492530268, 7611490672, 7729729002, 7847245153, 7964039034, 8080110569,
  8195459695, 8310086365, 8423990543, 8537172207, 8649631346, 8761367963, 8872382072, 8982673697, 9092242875, 9201089652,
  9309214085, 9416616241, 9523296195, 9629254032, 9734489846, 9839003739, 9942795821, 10045866210, 10148215030, 10249842413,
  10350748497, 10450933427, 10550397353, 10649140432, 10747162824, 10844464695, 10941046215, 11036907558, 11132048903, 11226470430,
  11320172330, 11413154804, 11505418056, 11596962291, 11687787714, 11777894531, 11867282948, 11955953171, 12043905406, 12131139862,
  12217656747, 12303456266, 12388538624, 12472904021, 12556552655, 12639484720, 12721700408, 12803199907, 12883983399, 12964051062,
  13043403070, 13122039591, 13199960787, 13277166814, 13353657822, 13429433957, 13504495358, 13578842157, 13652474475, 13725392427,
  13797596116, 13869085637, 13939861076, 14009922507, 14079269993, 14147903585, 14215823323, 14283029235, 14349521335, 14415299624,
  14480364090, 14544714707, 14608351433, 14671274209, 14733482962, 14794977600, 14855758014, 14915824077, 14975175643, 15033812547,
  15091734602, 15148941601, 15205433315, 15261209492, 15316269857, 15370614110, 15424241926, 15477152952, 15529346808, 15580823087,
  15631581350, 15681621129, 15730941925, 15779543203, 15827424394, 15874584892, 15921024052, 15966741190, 16011735579, 16056006447,
  16099552978, 16142374306, 16184469514, 16225837631, 16266477629, 16306388418, 16345568845, 16384017687, 16421733649, 16458715356,
  16494961348, 16530470075, 16565239885, 16599269017, 16632555590, 16665097587, 16696892838, 16727938999, 16758233515, 16787778510,
  16816576151, 16844628486, 16871937401, 16898504830, 16924332668, 16949423494, 16973778526, 16997399591, 17020288478, 17042446939,
  17063876689, 17084579405, 17104556728, 17123810260, 17142341520, 17160152037, 17177243301, 17193616764, 17209273841, 17224215909,
  17238444259, 17251960191, 17264764969, 17276859816, 17288245918, 17298924372, 17308896286, 17318162729, 17326724731, 17334583283,
  17341739335, 17348193797, 17353947540, 17359001340, 17363355987, 17367012230, 17369970776, 17372232291, 17373797399, 17374667356,
  17374843936, 17374327504, 17373118495, 17371217185, 17368623807, 17365338666, 17361361903, 17356693613, 17351334577, 17345284789,
  17338544198, 17331112705, 17322990160, 17314176366, 17304671076, 17294474123, 17283585155, 17272003770, 17259729511, 17246762007,
  17233100691, 17218744941, 17203694222, 17187947797, 17171505312, 17154366055, 17136529104, 17117993472, 17098758110, 17078821904,
  17058183834, 17036842649, 17014797030, 16992045586, 16968586853, 16944419466, 16919541809, 16893952186, 16867648822, 16840630121,
  16812894277, 16784438993, 16755262303, 16725362051, 16694735814, 16663381386, 16631296114, 16598477639, 16564923048, 16530629613,
  16495594405, 16459814359, 16423286309, 16386006929, 16347972720, 16309180067, 16269625200, 16229304189, 16188212953, 16146347192,
  16103702610, 16060274517, 16016058015, 15971047985, 15925239073, 15878625672, 15831201913, 15782961636, 15733898380, 15684005352,
  15633275495, 15581701253, 15529274652, 15475987263, 15421830158, 15366793856, 15310868270, 15254042630, 15196305439, 15137644279,
  15078045744, 15017495283, 14955976999, 14893473406, 14829965063, 14765430126, 14699843684, 14633176041, 14566032749, 14498421732,
  14430329609, 14361737397, 14292653037, 14223073649, 14153089927, 14082527572, 14011466869, 13939904807, 13867838332, 13795264350,
  13722179722, 13648581267, 13574465758, 13499824020, 13424658641, 13348966253, 13272743438, 13195986730, 13118692608, 13040851310,
  12962465409, 12883531224, 12804045029, 12724003016, 12643394863, 12562223129, 12480483850, 12398172970, 12315286381, 12231819908,
  12147769307, 12063130263, 11977891461, 11892055374, 11805617464, 11718573113, 11630917620, 11542646203, 11453841770, 11364572698,
  11274657648, 11184106233, 11092898174, 11001027971, 10908505411, 10815309406, 10721434162, 10626968796, 10531812116, 10435957941,
  10339399995, 10242131841, 10144146923, 10045438563, 9946017059, 9845858249, 9744955011, 9643300028, 9540903856, 9437740815,
  9333803114, 9229101462, 9123608921, 9017374684, 8910351892, 8802512289, 8693846870, 8584346358, 8474001256, 8362822674,
  8250779700, 8137862054, 8024059194, 7909360241, 7793776505, 7677273973, 7559840789, 7441464764, 7322167640, 7201920266,
  7080657260, 6958419171, 6835179525, 6710901208, 6585610080, 6459245979, 6331844331, 6203330739, 6073726405, 5943002537,
  5811138312, 5678117821, 5543916790, 5408509741, 5271877778, 5133997266, 4994843705, 4854393371, 4712613954, 4569501416,
  4425000427, 4279079158, 4131704051, 3982839372, 3832446926, 3680486933, 3526915839, 3371688218, 3214754731, 3056073931,
  2895573956, 2733193006, 2568864053, 2402513576, 2234060885, 2063417554, 1890485022, 1715157729, 1537304580, 1356784611,
  1173435718, 987068317, 797459886, 604338765, 407373175, 206142651, 0]

private def c172_m0 : List Nat :=
[0, 130646078, 260703318, 390171831, 519051725, 647343106, 775046080, 902160757, 1028687243, 1154625641,
  1279976051, 1404738569, 1528913288, 1652500296, 1775499679, 1897911519, 2019735896, 2140972885, 2261622555, 2381684970,
  2501160190, 2620048270, 2738349258, 2856063198, 2973190128, 3089730080, 3205683080, 3321049147, 3435828294, 3550020529,
  3663625851, 3776644256, 3889075731, 4000920256, 4112177804, 4222848339, 4332931817, 4442428186, 4551337386, 4659659347,
  4767393989, 4874541225, 4981100957, 5087073077, 5192457467, 5297253998, 5401462532, 5505082920, 5608115000, 5710558598,
  5812413530, 5913679597, 6014356589, 6114444281, 6213942437, 6312850805, 6411169119, 6508897098, 6606034447, 6702580853,
  6798535988, 6893899508, 6988671049, 7082850231, 7176436655, 7269429902, 7361829533, 7453635090, 7544846093, 7635462039,
  7725482402, 7814906632, 7903734155, 7991964368, 8079596643, 8166630323, 8253064721, 8338899118, 8424132764, 8508764872,
  8592794621, 8676221149, 8759043555, 8841260894, 8922872175, 9003876358, 9084272350, 9164059001, 9243235099, 9321799364,
  9399750442, 9477086896, 9553807197, 9629909709, 9705392667, 9780257438, 9854505372, 9928137800, 10001156036, 10073561734,
  10145356697, 10216542168, 10287119373, 10357089495, 10426453725, 10495213235, 10563369179, 10630922695, 10697874877, 10764226827,
  10829979628, 10895134346, 10959692030, 11023653684, 11087020267, 11149792775, 11211972238, 11273559561, 11334555604, 11394961318,
  11454777609, 11514005391, 11572645700, 11630699357, 11688167138, 11745049828, 11801348251, 11857063156, 11912195272, 11966745310,
  12020713962, 12074101903, 12126909817, 12179138370, 12230788180, 12281859844, 12332353972, 12382271155, 12431612025, 12480377134,
  12528566920, 12576181865, 12623222431, 12669689604, 12715583352, 12760904109, 12805652289, 12849828287, 12893432477, 12936465212,
  12978926825, 13020817628, 13062137878, 13102887846, 13143067781, 13182677911, 13221718443, 13260189561, 13298091393, 13335424079,
  13372187739, 13408382469, 13444008343, 13479065374, 13513553590, 13547472997, 13580823575, 13613605282, 13645818052, 13677461793,
  13708536390, 13739041663, 13768977446, 13798343549, 13827139755, 13855365821, 13883021479, 13910106943, 13936622824, 13962568675,
  13987944108, 14012748618, 14036981672, 14060642797, 14083731399, 14106246855, 14128189063, 14149557333, 14170350944, 14190569142,
  14210211140, 14229276117, 14247763219, 14265671655, 14283000500, 14299748793, 14315915534, 14331499791, 14346500489, 14360916513,
  14374746817, 14387990204, 14400645771, 14412712346, 14424188601, 14435073163, 14445364612, 14455061482, 14464162380, 14472665741,
  14480569949, 14487873337, 14494574183, 14500670841, 14506161478, 14511044201, 14515317058, 14518978234, 14522025756, 14524457281,
  14526270717, 14527463828, 14528034176, 14527979488, 14527297153, 14525984783, 14524039569, 14521458843, 14518239784, 14514379466,
  14509874888, 14504722926, 14498920324, 14492463735, 14485349696, 14477574619, 14469134799, 14460026366, 14450245447, 14439787870,
  14428649302, 14416825240, 14404310999, 14391101698, 14377192253, 14362577356, 14347251465, 14331208783, 14314443305, 14296948641,
  14278718080, 14259744557, 14240020622, 14219538395, 14198289529, 14176265148, 14153455813, 14129851375, 14105440921, 14080212654,
  14054153738, 14027250108, 13999486191, 13970844554, 13941305378, 13910844823, 13879999904, 13848768915, 13817150125, 13785141794,
  13752803761, 13720163272, 13687125906, 13653689860, 13619849045, 13585605886, 13550958524, 13515905079, 13480443650, 13444567930,
  13408280370, 13371579009, 13334461866, 13296926939, 13258967682, 13220577466, 13181763333, 13142532410, 13102864086, 13062751502,
  13022211205, 12981236304, 12939829338, 12898011997, 12855748504, 12813031716, 12769864125, 12726253158, 12682186610, 12637662052,
  12592677014, 12547229019, 12501315547, 12454939153, 12408097287, 12360782196, 12312991224, 12264726959, 12215986713, 12166778405,
  12117088654, 12066898472, 12016215799, 11965037750, 11913455019, 11861293302, 11808632882, 11755470744, 11701803833, 11647629050,
  11592943254, 11537743261, 11482025840, 11425781814, 11369013766, 11311718325, 11253892070, 11195531531, 11136633184, 11077187264,
  11017196339, 10956656724, 10895564690, 10833916424, 10771701601, 10708922776, 10645575980, 10581657154, 10517162185, 10452086893,
  10386427030, 10320178276, 10253329312, 10185882606, 10117833615, 10049177715, 9979910201, 9910026286, 9839608872, 9768726330,
  9697197317, 9625031439, 9552208412, 9478722729, 9404584171, 9329771644, 9254279348, 9178196393, 9101421579, 9023948719,
  8945771530, 8866883567, 8787278267, 8706948945, 8625905890, 8544124932, 8461598941, 8378320592, 8294300430, 8209512767,
  8123949803, 8037622237, 7950503121, 7862641637, 7773990916, 7684522691, 7594227946, 7503097391, 7411121517, 7318311422,
  7224636182, 7130085502, 7034648827, 6938315263, 6841096106, 6742957326, 6643887051, 6543873075, 6442937123, 6341050027,
  6238146384, 6134266724, 6029384552, 5923462732, 5816527101, 5708517475, 5599469253, 5489308013, 5378054929, 5265681180,
  5152165913, 5037493186, 4921638691, 4804576914, 4686288921, 4566751036, 4445938716, 4323828190, 4200387099, 4075611353,
  3949445564, 3821857842, 3692814563, 3562279921, 3430215644, 3296581867, 3161334942, 3024429340, 2885815611, 2745452182,
  2603267049, 2459198256, 2313178595, 2165134340, 2014984565, 1862640569, 1708003466, 1550967304, 1391400511, 1229161526,
  1064087478, 895987758, 724638414, 549765636, 371034064, 188016070, 0]

private def c172_out : List Nat :=
[0, 130645471, 260702109, 390170023, 519049322, 647340112, 775042499, 902156593, 1028682499, 1154620321,
  1279970159, 1404732109, 1528906264, 1652492713, 1775491540, 1897902829, 2019726659, 2140963104, 2261612234, 2381674114,
  2501148803, 2620036355, 2738336820, 2856050241, 2973176656, 3089716096, 3205668588, 3321034151, 3435812799, 3550004539,
  3663609370, 3776627287, 3889058278, 4000902324, 4112159397, 4222829461, 4332912472, 4442408378, 4551317119, 4659638625,
  4767372817, 4874519606, 4981078895, 5087050577, 5192434533, 5297230634, 5401438742, 5505058708, 5608090370, 5710533555,
  5812388077, 5913653738, 6014330328, 6114417623, 6213915386, 6312823365, 6411141294, 6508868893, 6606005865, 6702551899,
  6798506666, 6893869821, 6988641002, 7082819828, 7176405900, 7269398799, 7361798086, 7453603303, 7544813970, 7635429584,
  7725449620, 7814873527, 7903700731, 7991930630, 8079562595, 8166595969, 8253030064, 8338864163, 8424097514, 8508729332,
  8592758794, 8676185040, 8759007168, 8841224233, 8922835244, 9003839161, 9084234891, 9164021284, 9243197128, 9321761143,
  9399711975, 9477048188, 9553768252, 9629870531, 9705353259, 9780217805, 9854465517, 9928097728, 10001115751, 10073521240,
  10145315997, 10216501266, 10287078273, 10357048201, 10426412240, 10495171563, 10563327324, 10630880661, 10697832668, 10764184446,
  10829937079, 10895091633, 10959649156, 11023610653, 11086977083, 11149749441, 11211928758, 11273515938, 11334511842, 11394917420,
  11454733578, 11513961231, 11572601414, 11630654949, 11688122611, 11745005186, 11801303497, 11857018293, 11912150303, 11966700238,
  12020668791, 12074056636, 12126864458, 12179092922, 12230742646, 12281814227, 12332308275, 12382225381, 12431566178, 12480331217,
  12528520936, 12576135817, 12623176321, 12669643436, 12715537128, 12760857833, 12805605964, 12849781916, 12893386062, 12936418757,
  12978880332, 13020771100, 13062091319, 13102841258, 13143021167, 13182631274, 13221671785, 13260142886, 13298044703, 13335377377,
  13372141027, 13408335750, 13443961620, 13479018650, 13513506868, 13547426279, 13580776864, 13613558581, 13645771363, 13677415119,
  13708489734, 13738995027, 13768930833, 13798296961, 13827093194, 13855319290, 13882974981, 13910060480, 13936576399, 13962522290,
  13987897765, 14012702320, 14036935421, 14060596595, 14083685249, 14106200759, 14128143023, 14149511352, 14170305024, 14190523285,
  14210165349, 14229230394, 14247717566, 14265626075, 14282954996, 14299703366, 14315870186, 14331454525, 14346455307, 14360871417,
  14374701810, 14387945288, 14400600948, 14412667618, 14424143970, 14435028631, 14445320181, 14455017155, 14464118159, 14472621627,
  14480525945, 14487829444, 14494530403, 14500627177, 14506117931, 14511000773, 14515273751, 14518935051, 14521982698, 14524414351,
  14526227916, 14527421158, 14527991639, 14527937086, 14527254888, 14525942656, 14523997583, 14521416999, 14518198084, 14514337912,
  14509833482, 14504681670, 14498879219, 14492422784, 14485308900, 14477533980, 14469094319, 14459986046, 14450205289, 14439747876,
  14428609474, 14416785580, 14404271508, 14391062378, 14377153106, 14362538384, 14347212669, 14331170165, 14314404866, 14296910383,
  14278680004, 14259706665, 14239982915, 14219500875, 14198252197, 14176228006, 14153418863, 14129814619, 14105404360, 14080176290,
  14054117572, 14027214142, 13999450426, 13970808991, 13941270019, 13910809670, 13879964956, 13848734173, 13817115589, 13785107464,
  13752769637, 13720129354, 13687092193, 13653656352, 13619815743, 13585572790, 13550925634, 13515872394, 13480411171, 13444535656,
  13408248301, 13371547146, 13334430208, 13296895486, 13258936435, 13220546425, 13181732498, 13142501781, 13102833663, 13062721285,
  13022181194, 12981206499, 12939799738, 12897982602, 12855719315, 12813002733, 12769835348, 12726224587, 12682158245, 12637633892,
  12592649060, 12547201271, 12501288005, 12454911816, 12408070156, 12360755271, 12312964505, 12264700446, 12215960405, 12166752303,
  12117062757, 12066872781, 12016190313, 11965012470, 11913429944, 11861268432, 11808608218, 11755446286, 11701779581, 11647605004,
  11592919414, 11537719626, 11482002411, 11425758590, 11368990748, 11311695513, 11253869464, 11195509130, 11136610989, 11077165274,
  11017174554, 10956635144, 10895543315, 10833895255, 10771680637, 10708902017, 10645555427, 10581636806, 10517142042, 10452066956,
  10386407299, 10320158751, 10253309992, 10185863492, 10117814707, 10049159013, 9979891705, 9910007996, 9839590787, 9768708451,
  9697179643, 9625013971, 9552191149, 9478705671, 9404567318, 9329754996, 9254262905, 9178180155, 9101405547, 9023932893,
  8945755910, 8866868153, 8787263059, 8706933942, 8625891093, 8544110341, 8461584555, 8378306411, 8294286455, 8209498998,
  8123936240, 8037608879, 7950489968, 7862628690, 7773978174, 7684510155, 7594215615, 7503085265, 7411109597, 7318299708,
  7224624674, 7130074200, 7034637731, 6938304372, 6841085420, 6742946845, 6643876775, 6543863005, 6442927259, 6341040368,
  6238136931, 6134257476, 6029375510, 5923453896, 5816518471, 5708509050, 5599461033, 5489299999, 5378047120, 5265673577,
  5152158515, 5037485993, 4921631703, 4804570132, 4686282344, 4566744664, 4445932549, 4323822229, 4200381343, 4075605802,
  3949440218, 3821852702, 3692809628, 3562275192, 3430211120, 3296577548, 3161330828, 3024425432, 2885811909, 2745448686,
  2603263759, 2459195172, 2313175717, 2165131668, 2014982099, 1862638309, 1708001411, 1550965454, 1391398867, 1229160087,
  1064086244, 895986730, 724637591, 549765019, 371033653, 188015865, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 436 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 306 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 82201896 82839120 1000000 tailC_130_1024 306 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 183931533812 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    183931533812 * 637224 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 436, (runPrimalTours 436 130 1024 60 (gsInitList180 436)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 436) (b := 130) (epsP := 1024) (s_sub_b := 306) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 82201896) (bp := 82839120) (p := 637224) (q := 1000000)
    (D := 1000000000) (A := 183931533812) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 436 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 264) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 436 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 264) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 436 172 44000 21 u130 = c172_out := by
  have ha0 : runPrimalTours 436 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 436 172 44000 21 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 436 172 44000 t u130) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 436 172 44000 14 7 u130).trans
        ((congrArg (runPrimalTours 436 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 436 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 436 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 130645469 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 436 W14_D_FIN W14_EPS_172 (runCone 436 w14OuterCone c172_out) = 130645469 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 130645469 D24 (490847 * 490847) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 436 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 436 436 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 436 436 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 436, (gsSchedUQ24_180 436 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 436 w14OuterStages = (runPrimalTours 436 172 W14_EPS_172 21 (runPrimalTours 436 130 W14_EPS_PRE 60 (gsInitList180 436))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 436 w14OuterStages = (runPrimalTours 436 172 44000 21 (runPrimalTours 436 130 1024 60 (gsInitList180 436))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 436 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 436) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 436) (le_refl 436)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 436) (le_refl 436)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 130645469 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 436 W14_D_FIN W14_EPS_172
            (runCone 436 w14OuterCone (gsSchedUQ24_180 436 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 436 W14_D_FIN W14_EPS_172 (runCone 436 w14OuterCone c172_out) := hmono_n
      _ = 130645469 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((130645469 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((490847 * 490847 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
