import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 372` Hermite Multiplier (`gamma = 28398510 / 1000000 = 28.398510`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x15` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `112284311` (`gamma_exact = 28.398412 <= 28.398510`).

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
def W14_GAMMA_NUM : Nat := 28398510
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 15 W14_EPS_172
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
[0, 937104448, 1869157120, 2796158016, 3718107136, 4635004480, 5546850048, 6453643840, 7355385856, 8252076096,
  9143714560, 10030301248, 10911836160, 11788319296, 12659750656, 13526130240, 14387458048, 15243734080, 16094958336, 16941130816,
  17782251520, 18618320448, 19449337600, 20275302976, 21096216576, 21912078400, 22722888448, 23528646720, 24329353216, 25125007936,
  25915610880, 26701162048, 27481661440, 28257109056, 29027504896, 29792848960, 30553141248, 31308381760, 32058570496, 32803707456,
  33543792640, 34278826048, 35008807680, 35733737536, 36453615616, 37168441920, 37878216448, 38582939200, 39282610176, 39977229376,
  40666796800, 41351312448, 42030776320, 42705188416, 43374548736, 44038857280, 44698114048, 45352319040, 46001472256, 46645573696,
  47284623360, 47918621248, 48547567360, 49171461696, 49790304256, 50404095040, 51012834048, 51616521280, 52215156736, 52808740416,
  53397272320, 53980752448, 54559180800, 55132557376, 55700882176, 56264155200, 56822376448, 57375545920, 57923663616, 58466729536,
  59004743680, 59537706048, 60065616640, 60588475456, 61106282496, 61619037760, 62126741248, 62629392960, 63126992896, 63619541056,
  64107037440, 64589482048, 65066874880, 65539215936, 66006505216, 66468742720, 66925928448, 67378062400, 67825144576, 68267174976,
  68704153600, 69136080448, 69562955520, 69984778816, 70401550336, 70813270080, 71219938048, 71621554240, 72018118656, 72409631296,
  72796092160, 73177501248, 73553858560, 73925164096, 74291417856, 74652619840, 75008770048, 75359868480, 75705915136, 76046910016,
  76382853120, 76713744448, 77039584000, 77360371776, 77676107776, 77986792000, 78292424448, 78593005120, 78888534016, 79179011136,
  79464436480, 79744810048, 80020131840, 80290401856, 80555620096, 80815786560, 81070901248, 81320964160, 81565975296, 81805934656,
  82040842240, 82270698048, 82495502080, 82715254336, 82929954816, 83139603520, 83344200448, 83543745600, 83738238976, 83927680576,
  84112070400, 84291408448, 84465694720, 84634929216, 84799111936, 84958242880, 85112322048, 85261349440, 85405325056, 85544248896,
  85678120960, 85806941248, 85930709760, 86049426496, 86163091456, 86271704640, 86375266048, 86473775680, 86567233536, 86655639616,
  86738993920, 86817296448, 86890547200, 86958746176, 87021893376, 87079988800, 87133032448, 87181024320, 87223964416, 87261852736,
  87294689280, 87322474048, 87345207040, 87362888256, 87375517696, 87383095360, 87385621248, 87383095360, 87375517696, 87362888256,
  87345207040, 87322474048, 87294689280, 87261852736, 87223964416, 87181024320, 87133032448, 87079988800, 87021893376, 86958746176,
  86890547200, 86817296448, 86738993920, 86655639616, 86567233536, 86473775680, 86375266048, 86271704640, 86163091456, 86049426496,
  85930709760, 85806941248, 85678120960, 85544248896, 85405325056, 85261349440, 85112322048, 84958242880, 84799111936, 84634929216,
  84465694720, 84291408448, 84112070400, 83927680576, 83738238976, 83543745600, 83344200448, 83139603520, 82929954816, 82715254336,
  82495502080, 82270698048, 82040842240, 81805934656, 81565975296, 81320964160, 81070901248, 80815786560, 80555620096, 80290401856,
  80020131840, 79744810048, 79464436480, 79179011136, 78888534016, 78593005120, 78292424448, 77986792000, 77676107776, 77360371776,
  77039584000, 76713744448, 76382853120, 76046910016, 75705915136, 75359868480, 75008770048, 74652619840, 74291417856, 73925164096,
  73553858560, 73177501248, 72796092160, 72409631296, 72018118656, 71621554240, 71219938048, 70813270080, 70401550336, 69984778816,
  69562955520, 69136080448, 68704153600, 68267174976, 67825144576, 67378062400, 66925928448, 66468742720, 66006505216, 65539215936,
  65066874880, 64589482048, 64107037440, 63619541056, 63126992896, 62629392960, 62126741248, 61619037760, 61106282496, 60588475456,
  60065616640, 59537706048, 59004743680, 58466729536, 57923663616, 57375545920, 56822376448, 56264155200, 55700882176, 55132557376,
  54559180800, 53980752448, 53397272320, 52808740416, 52215156736, 51616521280, 51012834048, 50404095040, 49790304256, 49171461696,
  48547567360, 47918621248, 47284623360, 46645573696, 46001472256, 45352319040, 44698114048, 44038857280, 43374548736, 42705188416,
  42030776320, 41351312448, 40666796800, 39977229376, 39282610176, 38582939200, 37878216448, 37168441920, 36453615616, 35733737536,
  35008807680, 34278826048, 33543792640, 32803707456, 32058570496, 31308381760, 30553141248, 29792848960, 29027504896, 28257109056,
  27481661440, 26701162048, 25915610880, 25125007936, 24329353216, 23528646720, 22722888448, 21912078400, 21096216576, 20275302976,
  19449337600, 18618320448, 17782251520, 16941130816, 16094958336, 15243734080, 14387458048, 13526130240, 12659750656, 11788319296,
  10911836160, 10030301248, 9143714560, 8252076096, 7355385856, 6453643840, 5546850048, 4635004480, 3718107136, 2796158016,
  1869157120, 937104448, 0]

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
[0, 134988314, 269254120, 402797443, 535618318, 667716792, 799092922, 929746775, 1059678426, 1188887960,
  1317375471, 1445141062, 1572184841, 1698506927, 1824107444, 1948986524, 2073144305, 2196580932, 2319296556, 2441291332,
  2562565421, 2683118989, 2802952206, 2922065246, 3040458288, 3158131513, 3275085110, 3391319282, 3506834231, 3621630163,
  3735707283, 3849065797, 3961705911, 4073627831, 4184831763, 4295317916, 4405086498, 4514137715, 4622471770, 4730088864,
  4836989195, 4943172957, 5048640342, 5153391538, 5257426727, 5360746087, 5463349792, 5565238010, 5666410903, 5766868627,
  5866611332, 5965639164, 6063952262, 6161550758, 6258434774, 6354604423, 6450059809, 6544801028, 6638828164, 6732141292,
  6824740475, 6916625764, 7007797199, 7098254808, 7187998605, 7277028591, 7365344754, 7452947069, 7539835492, 7626009966,
  7711470416, 7796216751, 7880248862, 7963566622, 8046169886, 8128058487, 8209232239, 8289690935, 8369434346, 8448462221,
  8526774284, 8604370234, 8681249747, 8757412470, 8832858023, 8907585999, 8981595959, 9054887436, 9127459929, 9199312904,
  9270445792, 9340857987, 9410548845, 9479517680, 9547763766, 9615286331, 9682084559, 9748157584, 9813504489, 9878124303,
  9942015998, 10005178484, 10067610608, 10129311147, 10190278806, 10250512210, 10310009899, 10368770323, 10426791830, 10484072659,
  10540610929, 10596404623, 10651451571, 10705749429, 10759295642, 10812092334, 10864141672, 10915445704, 10966006316, 11015825442,
  11064904977, 11113247500, 11160854229, 11207726991, 11253867575, 11299277733, 11343959180, 11387913593, 11431142613, 11473647842,
  11515430799, 11556493013, 11596835974, 11636461134, 11675369908, 11713563673, 11751043720, 11787811350, 11823867825, 11859214369,
  11893852168, 11927782319, 11961005930, 11993524071, 12025337771, 12056448020, 12086855769, 12116561928, 12145567368, 12173872865,
  12201479209, 12228387149, 12254597392, 12280110604, 12304927409, 12329049063, 12352477340, 12375212605, 12397255293, 12418605681,
  12439264000, 12459230556, 12478505490, 12497088897, 12514981558, 12532183468, 12548694575, 12564514779, 12579643932, 12594081836,
  12607828243, 12620882987, 12633245716, 12644916028, 12655893466, 12666177659, 12675768040, 12684663987, 12692864966, 12700370238,
  12707179450, 12713291891, 12718706637, 12723422702, 12727439037, 12730754528, 12733368155, 12735278667, 12736484745, 12736984998,
  12736777962, 12735862272, 12734236312, 12731898387, 12728846720, 12725079716, 12720595569, 12715391982, 12709466989, 12702818435,
  12695443896, 12687341165, 12678507590, 12668940813, 12658637919, 12647596181, 12635812670, 12623284321, 12610007968, 12595980285,
  12581197774, 12565656818, 12549353648, 12532284334, 12514444795, 12495830731, 12476437846, 12456261450, 12435296645, 12413538312,
  12390981097, 12367619394, 12343447332, 12318458752, 12292647193, 12266005863, 12238527704, 12210205159, 12181030255, 12150994564,
  12120089156, 12088304552, 12055630663, 12022056720, 11987571226, 11952161763, 11915814925, 11878516161, 11840249574, 11800997679,
  11760741033, 11719457793, 11677123049, 11633707103, 11589815508, 11545456188, 11500615763, 11455275248, 11409442586, 11363114895,
  11316382871, 11269072213, 11221263207, 11172952842, 11124138064, 11074815779, 11024982848, 10974636090, 10923772278, 10872382238,
  10820468556, 10768027865, 10715056747, 10661551736, 10607509311, 10552919711, 10497785508, 10442103020, 10385868522, 10329078206,
  10271721750, 10213801713, 10155314131, 10096254948, 10036620056, 9976405280, 9915606377, 9854219030, 9792231925, 9729647535,
  9666461323, 9602668669, 9538264873, 9473245154, 9407692418, 9341675043, 9275011690, 9207711972, 9139755610, 9071137104,
  9001866241, 8931921933, 8861298386, 8790084718, 8718179735, 8645577257, 8572271008, 8498254551, 8423521330, 8348064667,
  8271894860, 8194987747, 8117336206, 8038932921, 7959788446, 7879877102, 7799191098, 7717741143, 7635500299, 7552517759,
  7468746664, 7384158759, 7298745038, 7212496223, 7125402818, 7037475933, 6948684656, 6859018707, 6768467544, 6677020288,
  6584688250, 6491437415, 6397255928, 6302131600, 6206086173, 6109090497, 6011079189, 5912092797, 5812104849, 5711078229,
  5609038798, 5505926395, 5401776444, 5296514549, 5190161912, 5082689741, 4974077213, 4864308419, 4753359085, 4641203733,
  4527823467, 4413194652, 4297292789, 4180094152, 4061566432, 3941705591, 3820456299, 3697786728, 3573663318, 3448050336,
  3320909587, 3192201292, 3061881895, 2929905971, 2796224181, 2660795079, 2523546801, 2384417548, 2243340293, 2100241513,
  1955040519, 1807648885, 1657968051, 1505892455, 1351291003, 1194022731, 1033925535, 870809831, 704453097, 534583673,
  360869780, 182890953, 0]

private def eVec130 : List Nat :=
[0, 14272968, 28451217, 42534246, 56521567, 70412702, 84207190, 97904581, 111504436, 125006332,
  138409856, 151714607, 164920198, 178026250, 191032400, 203938295, 216743591, 229447958, 242051077, 254552638,
  266952343, 279249905, 291445046, 303537499, 315527009, 327413328, 339196219, 350875455, 362450820, 373922105,
  385289111, 396551650, 407709540, 418762611, 429710701, 440553654, 451291326, 461923581, 472450290, 482871332,
  493186595, 503395976, 513499379, 523496713, 533387899, 543172864, 552851541, 562423871, 571889804, 581249294,
  590502305, 599648805, 608688772, 617622187, 626449041, 635169329, 643783053, 652290223, 660690852, 668984963,
  677172581, 685253739, 693228475, 701096835, 708858867, 716514627, 724064177, 731507581, 738844911, 746076245,
  753201663, 760221253, 767135105, 773943317, 780645990, 787243229, 793735146, 800121855, 806403476, 812580133,
  818651954, 824619071, 830481622, 836239747, 841893591, 847443302, 852889034, 858230942, 863469187, 868603933,
  873635346, 878563599, 883388865, 888111323, 892731154, 897248542, 901663676, 905976745, 910187945, 914297472,
  918305526, 922212311, 926018033, 929722900, 933327124, 936830919, 940234502, 943538092, 946741912, 949846187,
  952851142, 955757008, 958564017, 961272402, 963882399, 966394767, 968810255, 971129608, 973353568, 975482866,
  977518231, 979460387, 981310049, 983067929, 984734734, 986311164, 987797914, 989195674, 990505128, 991726957,
  992861833, 993910425, 994873398, 995751411, 996545115, 997255161, 997882191, 998426845, 998889756, 999271552,
  999572857, 999794292, 999936470, 1000000000, 999985488, 999893535, 999724735, 999479680, 999158957, 998763147,
  998292829, 997748575, 997130954, 996440530, 995677864, 994843511, 993938023, 992961946, 991915825, 990800196,
  989615597, 988362555, 987041600, 985653252, 984198030, 982676448, 981089018, 979436245, 977718632, 975936678,
  974090878, 972181723, 970209700, 968175293, 966078982, 963921243, 961702548, 959423367, 957084164, 954685402,
  952227538, 949711028, 947136322, 944503867, 941814109, 939067488, 936264441, 933405402, 930490803, 927521070,
  924496628, 921417897, 918285296, 915099237, 911860134, 908568393, 905224419, 901828615, 898381379, 894883107,
  891334191, 887735021, 884085983, 880387462, 876639837, 872843486, 868998785, 865106105, 861165815, 857178281,
  853143867, 849062934, 844935839, 840762937, 836544582, 832281121, 827972903, 823620272, 819223568, 814783133,
  810299300, 805772406, 801202780, 796590751, 791936647, 787240789, 782503500, 777725098, 772905900, 768046219,
  763146367, 758206652, 753227381, 748208860, 743151388, 738055267, 732920793, 727748262, 722537966, 717290196,
  712005239, 706683383, 701324910, 695930103, 690535296, 685140489, 679745682, 674350875, 668956068, 663561261,
  658166454, 652771647, 647376840, 641982033, 636587226, 631192419, 625797612, 620402805, 615007998, 609613191,
  604218384, 598823577, 593428770, 588033963, 582639156, 577244349, 571849542, 566454735, 561059928, 555665121,
  550270314, 544875507, 539480700, 534085893, 528691086, 523296279, 517901472, 512506665, 507111858, 501717051,
  496322244, 490927437, 485532630, 480137823, 474743016, 469348209, 463953402, 458558595, 453163788, 447768981,
  442374174, 436979367, 431584560, 426189753, 420794946, 415400139, 410005332, 404610525, 399215718, 393820911,
  388426104, 383031297, 377636490, 372241683, 366846876, 361452069, 356057262, 350662455, 345267648, 339872841,
  334478034, 329083227, 323688420, 318293613, 312898806, 307503999, 302109192, 296714385, 291319578, 285924771,
  280529964, 275135157, 269740350, 264345543, 258950736, 253555929, 248161122, 242766315, 237371508, 231976701,
  226581894, 221187087, 215792280, 210397473, 205002666, 199607859, 194213052, 188818245, 183423438, 178028631,
  172633824, 167239017, 161844210, 156449403, 151054596, 145659789, 140264982, 134870175, 129475368, 124080561,
  118685754, 113290947, 107896140, 102501333, 97106526, 91711719, 86316912, 80922105, 75527298, 70132491,
  64737684, 59342877, 53948070, 48553263, 43158456, 37763649, 32368842, 26974035, 21579228, 16184421,
  10789614, 5394807, 0]

private def u130 : List Nat :=
[0, 134988315, 269254121, 402797444, 535618319, 667716793, 799092923, 929746776, 1059678427, 1188887961,
  1317375472, 1445141063, 1572184842, 1698506928, 1824107445, 1948986525, 2073144306, 2196580933, 2319296557, 2441291333,
  2562565422, 2683118990, 2802952207, 2922065247, 3040458289, 3158131514, 3275085111, 3391319283, 3506834232, 3621630164,
  3735707284, 3849065798, 3961705912, 4073627832, 4184831764, 4295317917, 4405086499, 4514137716, 4622471771, 4730088865,
  4836989196, 4943172959, 5048640344, 5153391540, 5257426729, 5360746089, 5463349794, 5565238012, 5666410905, 5766868629,
  5866611334, 5965639166, 6063952264, 6161550760, 6258434776, 6354604425, 6450059811, 6544801030, 6638828166, 6732141294,
  6824740477, 6916625766, 7007797201, 7098254810, 7187998607, 7277028593, 7365344756, 7452947071, 7539835494, 7626009968,
  7711470418, 7796216753, 7880248864, 7963566624, 8046169888, 8128058489, 8209232241, 8289690937, 8369434348, 8448462223,
  8526774286, 8604370236, 8681249749, 8757412472, 8832858025, 8907586001, 8981595961, 9054887438, 9127459931, 9199312906,
  9270445794, 9340857989, 9410548847, 9479517682, 9547763768, 9615286333, 9682084561, 9748157586, 9813504491, 9878124305,
  9942016000, 10005178486, 10067610610, 10129311149, 10190278808, 10250512212, 10310009901, 10368770325, 10426791832, 10484072661,
  10540610931, 10596404625, 10651451573, 10705749431, 10759295644, 10812092336, 10864141674, 10915445706, 10966006318, 11015825444,
  11064904979, 11113247502, 11160854231, 11207726993, 11253867577, 11299277735, 11343959182, 11387913595, 11431142615, 11473647844,
  11515430801, 11556493015, 11596835976, 11636461136, 11675369910, 11713563675, 11751043722, 11787811352, 11823867827, 11859214371,
  11893852170, 11927782321, 11961005932, 11993524073, 12025337773, 12056448022, 12086855771, 12116561930, 12145567370, 12173872867,
  12201479211, 12228387151, 12254597394, 12280110606, 12304927411, 12329049065, 12352477342, 12375212607, 12397255295, 12418605683,
  12439264002, 12459230558, 12478505492, 12497088899, 12514981560, 12532183470, 12548694577, 12564514781, 12579643934, 12594081838,
  12607828245, 12620882989, 12633245718, 12644916030, 12655893468, 12666177661, 12675768042, 12684663989, 12692864968, 12700370240,
  12707179452, 12713291893, 12718706639, 12723422704, 12727439039, 12730754530, 12733368157, 12735278669, 12736484747, 12736985000,
  12736777964, 12735862274, 12734236314, 12731898389, 12728846722, 12725079718, 12720595571, 12715391984, 12709466991, 12702818437,
  12695443898, 12687341167, 12678507592, 12668940815, 12658637921, 12647596183, 12635812672, 12623284323, 12610007970, 12595980287,
  12581197776, 12565656820, 12549353650, 12532284336, 12514444797, 12495830733, 12476437848, 12456261452, 12435296647, 12413538314,
  12390981099, 12367619396, 12343447334, 12318458754, 12292647195, 12266005865, 12238527706, 12210205161, 12181030257, 12150994566,
  12120089158, 12088304554, 12055630665, 12022056722, 11987571228, 11952161765, 11915814927, 11878516163, 11840249576, 11800997681,
  11760741035, 11719457795, 11677123051, 11633707105, 11589815510, 11545456190, 11500615765, 11455275250, 11409442588, 11363114897,
  11316382873, 11269072215, 11221263209, 11172952844, 11124138066, 11074815781, 11024982850, 10974636092, 10923772280, 10872382240,
  10820468558, 10768027867, 10715056749, 10661551738, 10607509313, 10552919713, 10497785510, 10442103022, 10385868524, 10329078208,
  10271721752, 10213801715, 10155314133, 10096254950, 10036620058, 9976405282, 9915606379, 9854219032, 9792231927, 9729647537,
  9666461324, 9602668670, 9538264874, 9473245155, 9407692419, 9341675044, 9275011691, 9207711973, 9139755611, 9071137105,
  9001866242, 8931921934, 8861298387, 8790084719, 8718179736, 8645577258, 8572271009, 8498254552, 8423521331, 8348064668,
  8271894861, 8194987748, 8117336207, 8038932922, 7959788447, 7879877103, 7799191099, 7717741144, 7635500300, 7552517760,
  7468746665, 7384158760, 7298745039, 7212496224, 7125402819, 7037475934, 6948684657, 6859018708, 6768467545, 6677020289,
  6584688251, 6491437416, 6397255929, 6302131601, 6206086174, 6109090498, 6011079190, 5912092798, 5812104850, 5711078230,
  5609038799, 5505926396, 5401776445, 5296514550, 5190161913, 5082689742, 4974077214, 4864308420, 4753359086, 4641203734,
  4527823468, 4413194653, 4297292790, 4180094153, 4061566433, 3941705592, 3820456300, 3697786729, 3573663319, 3448050337,
  3320909588, 3192201293, 3061881896, 2929905972, 2796224182, 2660795080, 2523546802, 2384417549, 2243340294, 2100241514,
  1955040520, 1807648886, 1657968052, 1505892456, 1351291004, 1194022732, 1033925536, 870809832, 704453098, 534583674,
  360869781, 182890954, 0]

private def c172_m0 : List Nat :=
[0, 112284318, 223975025, 335071661, 445573747, 555480780, 664792235, 773507561, 881626184, 989147501,
  1096070884, 1202395676, 1308121190, 1413246707, 1517771477, 1621694713, 1725015594, 1827733258, 1929846804, 2031355287,
  2132257717, 2232553053, 2332240202, 2431318013, 2529785275, 2627640708, 2724882958, 2821510589, 2917522071, 3012915767,
  3107689913, 3201845876, 3295385006, 3388308634, 3480618074, 3572314980, 3663401155, 3753877842, 3843746267, 3933007612,
  4021663068, 4109713808, 4197160987, 4284005741, 4370249165, 4455892360, 4540936410, 4625382381, 4709231321, 4792484234,
  4875142080, 4957205855, 5038676588, 5119555185, 5199842506, 5279539501, 5358647076, 5437166145, 5515097745, 5592442696,
  5669201775, 5745375766, 5820965493, 5895971705, 5970395131, 6044236482, 6117496451, 6190175712, 6262274950, 6333794830,
  6404735970, 6475098967, 6544884431, 6614092953, 6682725165, 6750781620, 6818262755, 6885169051, 6951500971, 7017259501,
  7082444609, 7147056729, 7211096276, 7274563643, 7337459205, 7399783315, 7461536306, 7522718490, 7583330124, 7643371478,
  7702842802, 7761744324, 7820076250, 7877838766, 7935031998, 7991656087, 8047711152, 8103197290, 8158114575, 8212463020,
  8266242653, 8319453478, 8372095478, 8424168609, 8475672805, 8526607976, 8576974005, 8626770712, 8675997932, 8724655474,
  8772743122, 8820260633, 8867207738, 8913584652, 8959391985, 9004629291, 9049296181, 9093392150, 9136916665, 9179869253,
  9222249321, 9264056245, 9305289923, 9345949666, 9386034752, 9425544427, 9464477905, 9502834364, 9540612950, 9577812873,
  9614433207, 9650472991, 9685931225, 9720806978, 9755099174, 9788806698, 9821928504, 9854463396, 9886410469, 9917768553,
  9948536319, 9978712394, 10008295358, 10037283745, 10065676162, 10093471044, 10120666775, 10147261687, 10173254059, 10198642246,
  10223424413, 10247598669, 10271163061, 10294115774, 10316454835, 10338177901, 10359282879, 10379767534, 10399629428, 10418866288,
  10437475503, 10455454684, 10472801024, 10489511853, 10505584351, 10521015592, 10535802575, 10549942175, 10563431137, 10576266115,
  10588443644, 10599960136, 10610811888, 10620995028, 10630505684, 10639339684, 10647492695, 10654960213, 10661737554, 10667819837,
  10673201977, 10677878667, 10681844365, 10685093273, 10687619386, 10689416315, 10690477348, 10690795422, 10690363084, 10689172457,
  10687215192, 10684482414, 10680964684, 10676651852, 10671533005, 10665596347, 10658829041, 10651217023, 10642744719, 10633394696,
  10623147136, 10611978199, 10600424897, 10588485526, 10576158354, 10563441641, 10550395226, 10537046355, 10523300606, 10509156177,
  10494606980, 10479655439, 10464299695, 10448537867, 10432368056, 10415783954, 10398788012, 10381378269, 10363552744, 10345309434,
  10326641795, 10307543197, 10288020682, 10268081377, 10247704671, 10226883705, 10205635026, 10183951743, 10161836395, 10139310671,
  10116338796, 10092913626, 10069037653, 10044718304, 10019943374, 9994710433, 9969017013, 9942860636, 9916238782, 9889154006,
  9861603758, 9833580285, 9805080931, 9776108284, 9746659655, 9716742965, 9686344831, 9655446267, 9624055211, 9592168780,
  9559877666, 9527007566, 9493638764, 9459768244, 9425392951, 9390509786, 9355115608, 9319207232, 9282781429, 9245829020,
  9208352590, 9170348767, 9131814130, 9092745208, 9053138479, 9012984176, 8972284869, 8931036872, 8889236455, 8846879807,
  8803956602, 8760469394, 8716414216, 8671787007, 8626583655, 8580799981, 8534431736, 8487474600, 8439917254, 8391762166,
  8343004793, 8293640511, 8243664615, 8193072318, 8141946521, 8090355597, 8038118201, 7985243941, 7931712531, 7877518465,
  7822671524, 7767150614, 7710949935, 7654158597, 7596675401, 7538494159, 7479608588, 7420012243, 7359698561, 7298660857,
  7236909420, 7174420080, 7111185706, 7047198974, 6982470430, 6916974385, 6850703039, 6783667091, 6715839592, 6647269726,
  6577910623, 6507734016, 6436730888, 6364891950, 6292207694, 6218689217, 6144305595, 6069046533, 5992901476, 5915859530,
  5837931990, 5759084828, 5679306171, 5598583813, 5516939479, 5434344000, 5350731975, 5266143932, 5180553378, 5093923176,
  5006279163, 4917561155, 4827804551, 4736934929, 4644973463, 4551891332, 4457667682, 4362286572, 4265723694, 4167953535,
  4068957159, 3968710891, 3867190189, 3764371281, 3660221807, 3554737678, 3447863506, 3339567402, 3229815740, 3118572716,
  3005800056, 2891457896, 2775502588, 2657888604, 2538566493, 2417494682, 2294601167, 2169823992, 2043095949, 1914343312,
  1783485155, 1650432777, 1515087291, 1377342746, 1237067571, 1094120203, 948337772, 799529670, 647471943, 491890783,
  332450829, 168724453, 0]

private def c172_out : List Nat :=
[0, 112284313, 223975015, 335071647, 445573729, 555480758, 664792208, 773507530, 881626148, 989147461,
  1096070840, 1202395628, 1308121138, 1413246651, 1517771416, 1621694648, 1725015525, 1827733185, 1929846727, 2031355206,
  2132257632, 2232552964, 2332240109, 2431317917, 2529785175, 2627640604, 2724882851, 2821510478, 2917521956, 3012915649,
  3107689792, 3201845752, 3295384879, 3388308504, 3480617941, 3572314844, 3663401016, 3753877700, 3843746121, 3933007463,
  4021662916, 4109713653, 4197160829, 4284005580, 4370249001, 4455892193, 4540936240, 4625382208, 4709231145, 4792484056,
  4875141900, 4957205672, 5038676403, 5119554998, 5199842316, 5279539308, 5358646880, 5437165947, 5515097544, 5592442493,
  5669201569, 5745375558, 5820965283, 5895971493, 5970394917, 6044236266, 6117496233, 6190175492, 6262274728, 6333794606,
  6404735744, 6475098739, 6544884201, 6614092721, 6682724932, 6750781385, 6818262518, 6885168813, 6951500731, 7017259260,
  7082444366, 7147056485, 7211096030, 7274563396, 7337458956, 7399783064, 7461536053, 7522718235, 7583329867, 7643371220,
  7702842543, 7761744064, 7820075989, 7877838503, 7935031734, 7991655822, 8047710886, 8103197023, 8158114307, 8212462751,
  8266242383, 8319453208, 8372095207, 8424168337, 8475672533, 8526607703, 8576973731, 8626770438, 8675997657, 8724655198,
  8772742845, 8820260355, 8867207459, 8913584372, 8959391705, 9004629010, 9049295899, 9093391868, 9136916383, 9179868971,
  9222249039, 9264055963, 9305289641, 9345949384, 9386034470, 9425544145, 9464477622, 9502834081, 9540612667, 9577812590,
  9614432924, 9650472708, 9685930942, 9720806695, 9755098891, 9788806415, 9821928221, 9854463113, 9886410186, 9917768270,
  9948536036, 9978712111, 10008295075, 10037283462, 10065675879, 10093470761, 10120666492, 10147261405, 10173253778, 10198641965,
  10223424133, 10247598389, 10271162781, 10294115494, 10316454555, 10338177621, 10359282600, 10379767256, 10399629151, 10418866012,
  10437475228, 10455454410, 10472800750, 10489511580, 10505584079, 10521015321, 10535802305, 10549941906, 10563430869, 10576265847,
  10588443376, 10599959869, 10610811621, 10620994762, 10630505418, 10639339418, 10647492430, 10654959949, 10661737291, 10667819575,
  10673201716, 10677878407, 10681844106, 10685093015, 10687619129, 10689416059, 10690477093, 10690795168, 10690362832, 10689172206,
  10687214942, 10684482165, 10680964436, 10676651605, 10671532760, 10665596103, 10658828798, 10651216781, 10642744479, 10633394458,
  10623146900, 10611977965, 10600424665, 10588485295, 10576158124, 10563441412, 10550394998, 10537046128, 10523300381, 10509155954,
  10494606758, 10479655218, 10464299475, 10448537649, 10432367839, 10415783738, 10398787797, 10381378055, 10363552531, 10345309223,
  10326641585, 10307542988, 10288020474, 10268081170, 10247704465, 10226883500, 10205634822, 10183951540, 10161836193, 10139310471,
  10116338597, 10092913428, 10069037456, 10044718108, 10019943179, 9994710240, 9969016821, 9942860445, 9916238592, 9889153817,
  9861603571, 9833580100, 9805080748, 9776108102, 9746659475, 9716742786, 9686344654, 9655446091, 9624055037, 9592168607,
  9559877495, 9527007397, 9493638596, 9459768078, 9425392786, 9390509622, 9355115445, 9319207071, 9282781269, 9245828862,
  9208352433, 9170348611, 9131813975, 9092745055, 9053138327, 9012984026, 8972284720, 8931036724, 8889236309, 8846879662,
  8803956458, 8760469252, 8716414075, 8671786868, 8626583518, 8580799845, 8534431601, 8487474466, 8439917121, 8391762034,
  8343004662, 8293640381, 8243664486, 8193072190, 8141946395, 8090355472, 8038118078, 7985243819, 7931712411, 7877518347,
  7822671408, 7767150500, 7710949823, 7654158487, 7596675292, 7538494052, 7479608482, 7420012138, 7359698457, 7298660754,
  7236909318, 7174419979, 7111185607, 7047198877, 6982470334, 6916974290, 6850702945, 6783666998, 6715839501, 6647269636,
  6577910534, 6507733928, 6436730802, 6364891866, 6292207611, 6218689135, 6144305514, 6069046453, 5992901397, 5915859452,
  5837931914, 5759084753, 5679306097, 5598583741, 5516939408, 5434343931, 5350731908, 5266143867, 5180553314, 5093923113,
  5006279101, 4917561094, 4827804491, 4736934870, 4644973405, 4551891275, 4457667627, 4362286519, 4265723643, 4167953485,
  4068957111, 3968710845, 3867190144, 3764371237, 3660221765, 3554737638, 3447863468, 3339567365, 3229815705, 3118572682,
  3005800024, 2891457866, 2775502560, 2657888577, 2538566467, 2417494657, 2294601143, 2169823969, 2043095927, 1914343291,
  1783485135, 1650432758, 1515087274, 1377342731, 1237067557, 1094120191, 948337762, 799529662, 647471937, 491890778,
  332450826, 168724451, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 372 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 242 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 69030609 69565730 1000000 tailC_130_1024 242 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 139803610213 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    139803610213 * 535121 ^ 40 ≤ 2 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 372, (runPrimalTours 372 130 1024 40 (gsInitList180 372)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 372) (b := 130) (epsP := 1024) (s_sub_b := 242) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 69030609) (bp := 69565730) (p := 535121) (q := 1000000)
    (D := 1000000000) (A := 139803610213) (B := 2) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 372 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 200) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 372 172 44000 1 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 200) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 372 172 44000 15 u130 = c172_out := by
  have ha0 : runPrimalTours 372 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 372 172 44000 15 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 372 172 44000 t u130) (show (15 : Nat) = 14 + 1 from rfl)).trans
      ((runPrimalTours_add 372 172 44000 14 1 u130).trans
        ((congrArg (runPrimalTours 372 172 44000 1) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 372 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 372 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 112284311 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 372 W14_D_FIN W14_EPS_172 (runCone 372 w14OuterCone c172_out) = 112284311 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 112284311 D24 (28398510 * 28398510) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 372 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 372 372 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 372 372 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 372, (gsSchedUQ24_180 372 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 372 w14OuterStages = (runPrimalTours 372 172 W14_EPS_172 15 (runPrimalTours 372 130 W14_EPS_PRE 40 (gsInitList180 372))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 372 w14OuterStages = (runPrimalTours 372 172 44000 15 (runPrimalTours 372 130 1024 40 (gsInitList180 372))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 15 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 372 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 372) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 372) (le_refl 372)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 372) (le_refl 372)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 112284311 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 372 W14_D_FIN W14_EPS_172
            (runCone 372 w14OuterCone (gsSchedUQ24_180 372 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 372 W14_D_FIN W14_EPS_172 (runCone 372 w14OuterCone c172_out) := hmono_n
      _ = 112284311 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((112284311 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((28398510 * 28398510 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
