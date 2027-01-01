import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 335` Hermite Multiplier (`gamma = 20332909 / 1000000 = 20.332909`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x12` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `101074025` (`gamma_exact = 20.332908 <= 20.332909`).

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
def W14_GAMMA_NUM : Nat := 20332909
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 12 W14_EPS_172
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
[0, 843646592, 1682241408, 2515784448, 3344275712, 4167715200, 4986102912, 5799438848, 6607723008, 7410955392,
  8209136000, 9002264832, 9790341888, 10573367168, 11351340672, 12124262400, 12892132352, 13654950528, 14412716928, 15165431552,
  15913094400, 16655705472, 17393264768, 18125772288, 18853228032, 19575632000, 20292984192, 21005284608, 21712533248, 22414730112,
  23111875200, 23803968512, 24491010048, 25172999808, 25849937792, 26521824000, 27188658432, 27850441088, 28507171968, 29158851072,
  29805478400, 30447053952, 31083577728, 31715049728, 32341469952, 32962838400, 33579155072, 34190419968, 34796633088, 35397794432,
  35993904000, 36584961792, 37170967808, 37751922048, 38327824512, 38898675200, 39464474112, 40025221248, 40580916608, 41131560192,
  41677152000, 42217692032, 42753180288, 43283616768, 43809001472, 44329334400, 44844615552, 45354844928, 45860022528, 46360148352,
  46855222400, 47345244672, 47830215168, 48310133888, 48785000832, 49254816000, 49719579392, 50179291008, 50633950848, 51083558912,
  51528115200, 51967619712, 52402072448, 52831473408, 53255822592, 53675120000, 54089365632, 54498559488, 54902701568, 55301791872,
  55695830400, 56084817152, 56468752128, 56847635328, 57221466752, 57590246400, 57953974272, 58312650368, 58666274688, 59014847232,
  59358368000, 59696836992, 60030254208, 60358619648, 60681933312, 61000195200, 61313405312, 61621563648, 61924670208, 62222724992,
  62515728000, 62803679232, 63086578688, 63364426368, 63637222272, 63904966400, 64167658752, 64425299328, 64677888128, 64925425152,
  65167910400, 65405343872, 65637725568, 65865055488, 66087333632, 66304560000, 66516734592, 66723857408, 66925928448, 67122947712,
  67314915200, 67501830912, 67683694848, 67860507008, 68032267392, 68198976000, 68360632832, 68517237888, 68668791168, 68815292672,
  68956742400, 69093140352, 69224486528, 69350780928, 69472023552, 69588214400, 69699353472, 69805440768, 69906476288, 70002460032,
  70093392000, 70179272192, 70260100608, 70335877248, 70406602112, 70472275200, 70532896512, 70588466048, 70638983808, 70684449792,
  70724864000, 70760226432, 70790537088, 70815795968, 70836003072, 70851158400, 70861261952, 70866313728, 70866313728, 70861261952,
  70851158400, 70836003072, 70815795968, 70790537088, 70760226432, 70724864000, 70684449792, 70638983808, 70588466048, 70532896512,
  70472275200, 70406602112, 70335877248, 70260100608, 70179272192, 70093392000, 70002460032, 69906476288, 69805440768, 69699353472,
  69588214400, 69472023552, 69350780928, 69224486528, 69093140352, 68956742400, 68815292672, 68668791168, 68517237888, 68360632832,
  68198976000, 68032267392, 67860507008, 67683694848, 67501830912, 67314915200, 67122947712, 66925928448, 66723857408, 66516734592,
  66304560000, 66087333632, 65865055488, 65637725568, 65405343872, 65167910400, 64925425152, 64677888128, 64425299328, 64167658752,
  63904966400, 63637222272, 63364426368, 63086578688, 62803679232, 62515728000, 62222724992, 61924670208, 61621563648, 61313405312,
  61000195200, 60681933312, 60358619648, 60030254208, 59696836992, 59358368000, 59014847232, 58666274688, 58312650368, 57953974272,
  57590246400, 57221466752, 56847635328, 56468752128, 56084817152, 55695830400, 55301791872, 54902701568, 54498559488, 54089365632,
  53675120000, 53255822592, 52831473408, 52402072448, 51967619712, 51528115200, 51083558912, 50633950848, 50179291008, 49719579392,
  49254816000, 48785000832, 48310133888, 47830215168, 47345244672, 46855222400, 46360148352, 45860022528, 45354844928, 44844615552,
  44329334400, 43809001472, 43283616768, 42753180288, 42217692032, 41677152000, 41131560192, 40580916608, 40025221248, 39464474112,
  38898675200, 38327824512, 37751922048, 37170967808, 36584961792, 35993904000, 35397794432, 34796633088, 34190419968, 33579155072,
  32962838400, 32341469952, 31715049728, 31083577728, 30447053952, 29805478400, 29158851072, 28507171968, 27850441088, 27188658432,
  26521824000, 25849937792, 25172999808, 24491010048, 23803968512, 23111875200, 22414730112, 21712533248, 21005284608, 20292984192,
  19575632000, 18853228032, 18125772288, 17393264768, 16655705472, 15913094400, 15165431552, 14412716928, 13654950528, 12892132352,
  12124262400, 11351340672, 10573367168, 9790341888, 9002264832, 8209136000, 7410955392, 6607723008, 5799438848, 4986102912,
  4167715200, 3344275712, 2515784448, 1682241408, 843646592, 0]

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
[0, 121809093, 242901225, 363276594, 482935394, 601877817, 720104051, 837614278, 954408676, 1070487419,
  1185850675, 1300498606, 1414431368, 1527649111, 1640151981, 1751940117, 1863013651, 1973372705, 2083017392, 2191947816,
  2300164073, 2407666247, 2514454413, 2620528634, 2725888961, 2830535434, 2934468081, 3037686916, 3140191940, 3241983141,
  3343060494, 3443423955, 3543073467, 3642008955, 3740230328, 3837737477, 3934530275, 4030608577, 4125972216, 4220621006,
  4314554740, 4407773189, 4500276102, 4592063203, 4683134191, 4773488742, 4863126503, 4952047094, 5040250108, 5127735106,
  5214501621, 5300549152, 5385877165, 5470485091, 5554372324, 5637538220, 5719982093, 5801703217, 5882700820, 5962974086,
  6042522149, 6121344092, 6199438944, 6276805677, 6353443201, 6429350363, 6504525940, 6578968637, 6652677079, 6725649806,
  6797885268, 6869381813, 6940137680, 7010150988, 7079419720, 7147941706, 7215714602, 7282735853, 7349007583, 7414531959,
  7479311029, 7543346679, 7606640843, 7669195416, 7731012977, 7792094744, 7852442544, 7912058166, 7970943362, 8029099847,
  8086529298, 8143233356, 8199213623, 8254471618, 8309008870, 8362826869, 8415927067, 8468310879, 8519979682, 8570934767,
  8621177435, 8670708948, 8719530530, 8767643367, 8815048556, 8861747205, 8907740384, 8953029122, 8997614409, 9041497196,
  9084678393, 9127158871, 9168939406, 9210020788, 9250403766, 9290089047, 9329077297, 9367369140, 9404965832, 9441869147,
  9478079450, 9513597176, 9548422602, 9582555959, 9615997553, 9648747525, 9680805970, 9712173669, 9742850617, 9772836762,
  9802132004, 9830736195, 9858649137, 9885870582, 9912400364, 9938238131, 9963383481, 9987835957, 10011595188, 10034660607,
  10057031592, 10078707609, 10099687919, 10119972169, 10139559648, 10158449432, 10176640535, 10194131908, 10210922437, 10227011102,
  10242396652, 10257077768, 10271053059, 10284321061, 10296880409, 10308729487, 10319866599, 10330289970, 10339998004, 10348988895,
  10357260346, 10364810391, 10371636875, 10377737373, 10383109680, 10387751143, 10391659403, 10394831547, 10397264847, 10398956374,
  10399903063, 10400101748, 10399549103, 10398241630, 10396175712, 10393347580, 10389753304, 10385388803, 10380249777, 10374331930,
  10367630572, 10360140805, 10351857510, 10342775333, 10332888668, 10322191644, 10310678102, 10298341581, 10285175289, 10271172168,
  10256324661, 10240624795, 10224064141, 10206633771, 10188324205, 10169125354, 10149026449, 10128015993, 10106081568, 10083209768,
  10059386042, 10034594493, 10008817636, 9982036028, 9954227826, 9925368120, 9895427212, 9865010655, 9834126373, 9802760986,
  9770895509, 9738537884, 9705685231, 9672428244, 9638592624, 9604258656, 9569423329, 9534083589, 9498236342, 9461878449,
  9425006729, 9387617955, 9349702953, 9311264309, 9272298656, 9232802576, 9192772603, 9152205216, 9111090654, 9069431489,
  9027224039, 8984464579, 8941149301, 8897267883, 8852822884, 8807810340, 8762226195, 8716066341, 8669326603, 8622002737,
  8574090428, 8525578361, 8476469009, 8426757834, 8376440218, 8325511460, 8273966779, 8221889081, 8169346744, 8116158429,
  8062333749, 8007852425, 7952708957, 7896913132, 7840443862, 7783295353, 7725556723, 7667126778, 7607999338, 7548168127,
  7487626708, 7426368525, 7364386900, 7301692131, 7238260056, 7174083553, 7109155306, 7043485869, 6977049563, 6909838597,
  6841863680, 6773097874, 6703590372, 6633294315, 6562181447, 6490242763, 6417468986, 6343850619, 6269398772, 6194082533,
  6117891622, 6040815497, 5962843279, 5883986279, 5804210482, 5723504033, 5641854743, 5559284354, 5475763715, 5391227445,
  5305716091, 5219203180, 5131651598, 5043087205, 4953449840, 4862774927, 4770988070, 4678110471, 4584113338, 4488975848,
  4392682092, 4295207796, 4196527482, 4096622254, 3995468477, 3893041652, 3789318053, 3684265371, 3577879568, 3470105314,
  3360910780, 3250262408, 3138124464, 3024458753, 2909225496, 2792381137, 2673880251, 2553673499, 2431719434, 2307946194,
  2182291979, 2054689761, 1925066019, 1793340063, 1659423467, 1523217671, 1384617113, 1243490699, 1099697465, 953075307,
  803434641, 650552945, 494158559, 333919704, 169415915, 0]

private def eVec130 : List Nat :=
[0, 16712555, 33288976, 49728756, 66031402, 82196439, 98223406, 114111857, 129861361, 145471505,
  160941885, 176272116, 191461826, 206510656, 221418261, 236184311, 250808488, 265290488, 279630021, 293826806,
  307880581, 321791090, 335558094, 349181365, 362660685, 375995851, 389186669, 402232958, 415134547, 427891279,
  440503004, 452969587, 465290900, 477466827, 489497264, 501382115, 513121294, 524714727, 536162348, 547464102,
  558619941, 569629829, 580493738, 591211649, 601783553, 612209449, 622489343, 632623253, 642611203, 652453225,
  662149361, 671699659, 681104177, 690362978, 699476136, 708443729, 717265846, 725942579, 734474032, 742860312,
  751101535, 759197823, 767149306, 774956118, 782618402, 790136307, 797509987, 804739604, 811825323, 818767318,
  825565768, 832220857, 838732776, 845101720, 851327890, 857411494, 863352742, 869151851, 874809916, 880328021,
  885707243, 890948650, 896053302, 901022251, 905856541, 910557208, 915125280, 919561776, 923867709, 928044083,
  932091895, 936012134, 939805781, 943473809, 947017186, 950436869, 953733811, 956908955, 959963239, 962897593,
  965712937, 968410190, 970990257, 973454042, 975802438, 978036333, 980156608, 982164137, 984059788, 985844420,
  987518887, 989084038, 990540713, 991889746, 993131966, 994268194, 995299246, 996225930, 997049049, 997769401,
  998387775, 998904956, 999321722, 999638846, 999857094, 999977227, 1000000000, 999926161, 999756454, 999491616,
  999132379, 998679469, 998133607, 997495507, 996765879, 995945428, 995034851, 994034843, 992946090, 991769277,
  990505079, 989154170, 987717216, 986194879, 984587816, 982896679, 981122114, 979264764, 977325264, 975304247,
  973202341, 971020166, 968758341, 966417479, 963998187, 961501068, 958926722, 956275742, 953548718, 950746234,
  947868872, 944917208, 941891811, 938793251, 935622090, 932378886, 929064193, 925678562, 922222538, 918696662,
  915101472, 911437501, 907705278, 903905328, 900038172, 896104327, 892104307, 888038619, 883907770, 879712260,
  875452586, 871129244, 866742721, 862293505, 857782077, 853208915, 848574496, 843879290, 839123765, 834308384,
  829433608, 824499894, 819507696, 814457463, 809349641, 804184674, 798963001, 793685059, 788351280, 782962093,
  777517926, 772019200, 766466336, 760859750, 755199856, 749487062, 743721777, 737956492, 732191207, 726425922,
  720660637, 714895352, 709130067, 703364782, 697599497, 691834212, 686068927, 680303642, 674538357, 668773072,
  663007787, 657242502, 651477217, 645711932, 639946647, 634181362, 628416077, 622650792, 616885507, 611120222,
  605354937, 599589652, 593824367, 588059082, 582293797, 576528512, 570763227, 564997942, 559232657, 553467372,
  547702087, 541936802, 536171517, 530406232, 524640947, 518875662, 513110377, 507345092, 501579807, 495814522,
  490049237, 484283952, 478518667, 472753382, 466988097, 461222812, 455457527, 449692242, 443926957, 438161672,
  432396387, 426631102, 420865817, 415100532, 409335247, 403569962, 397804677, 392039392, 386274107, 380508822,
  374743537, 368978252, 363212967, 357447682, 351682397, 345917112, 340151827, 334386542, 328621257, 322855972,
  317090687, 311325402, 305560117, 299794832, 294029547, 288264262, 282498977, 276733692, 270968407, 265203122,
  259437837, 253672552, 247907267, 242141982, 236376697, 230611412, 224846127, 219080842, 213315557, 207550272,
  201784987, 196019702, 190254417, 184489132, 178723847, 172958562, 167193277, 161427992, 155662707, 149897422,
  144132137, 138366852, 132601567, 126836282, 121070997, 115305712, 109540427, 103775142, 98009857, 92244572,
  86479287, 80714002, 74948717, 69183432, 63418146, 57652860, 51887574, 46122288, 40357002, 34591716,
  28826430, 23061144, 17295858, 11530572, 5765286, 0]

private def u130 : List Nat :=
[0, 121809094, 242901226, 363276595, 482935395, 601877818, 720104052, 837614279, 954408677, 1070487420,
  1185850676, 1300498607, 1414431369, 1527649112, 1640151982, 1751940118, 1863013652, 1973372706, 2083017393, 2191947817,
  2300164074, 2407666248, 2514454414, 2620528635, 2725888962, 2830535435, 2934468082, 3037686917, 3140191941, 3241983142,
  3343060495, 3443423956, 3543073468, 3642008956, 3740230329, 3837737478, 3934530276, 4030608578, 4125972217, 4220621007,
  4314554741, 4407773190, 4500276103, 4592063204, 4683134192, 4773488743, 4863126504, 4952047095, 5040250109, 5127735107,
  5214501622, 5300549153, 5385877166, 5470485092, 5554372325, 5637538221, 5719982094, 5801703218, 5882700821, 5962974087,
  6042522150, 6121344093, 6199438945, 6276805678, 6353443202, 6429350364, 6504525941, 6578968638, 6652677080, 6725649807,
  6797885269, 6869381814, 6940137681, 7010150989, 7079419721, 7147941707, 7215714603, 7282735854, 7349007584, 7414531960,
  7479311030, 7543346680, 7606640844, 7669195417, 7731012978, 7792094745, 7852442545, 7912058167, 7970943363, 8029099848,
  8086529299, 8143233357, 8199213624, 8254471619, 8309008871, 8362826870, 8415927068, 8468310880, 8519979683, 8570934768,
  8621177436, 8670708949, 8719530531, 8767643368, 8815048557, 8861747206, 8907740385, 8953029123, 8997614410, 9041497197,
  9084678394, 9127158872, 9168939407, 9210020789, 9250403767, 9290089048, 9329077298, 9367369141, 9404965833, 9441869148,
  9478079451, 9513597177, 9548422603, 9582555960, 9615997554, 9648747526, 9680805971, 9712173670, 9742850618, 9772836763,
  9802132005, 9830736196, 9858649138, 9885870583, 9912400365, 9938238132, 9963383482, 9987835958, 10011595189, 10034660608,
  10057031593, 10078707610, 10099687920, 10119972170, 10139559649, 10158449433, 10176640536, 10194131909, 10210922438, 10227011103,
  10242396653, 10257077769, 10271053060, 10284321062, 10296880410, 10308729488, 10319866600, 10330289971, 10339998005, 10348988896,
  10357260347, 10364810392, 10371636876, 10377737374, 10383109681, 10387751144, 10391659404, 10394831548, 10397264848, 10398956375,
  10399903064, 10400101749, 10399549104, 10398241631, 10396175713, 10393347581, 10389753305, 10385388804, 10380249778, 10374331931,
  10367630573, 10360140806, 10351857511, 10342775334, 10332888669, 10322191645, 10310678103, 10298341582, 10285175290, 10271172169,
  10256324662, 10240624796, 10224064142, 10206633772, 10188324206, 10169125355, 10149026450, 10128015994, 10106081569, 10083209769,
  10059386043, 10034594494, 10008817637, 9982036029, 9954227827, 9925368121, 9895427213, 9865010656, 9834126374, 9802760987,
  9770895510, 9738537885, 9705685232, 9672428245, 9638592625, 9604258657, 9569423330, 9534083590, 9498236343, 9461878450,
  9425006730, 9387617956, 9349702954, 9311264310, 9272298657, 9232802577, 9192772604, 9152205217, 9111090655, 9069431490,
  9027224040, 8984464580, 8941149302, 8897267884, 8852822885, 8807810341, 8762226196, 8716066342, 8669326604, 8622002738,
  8574090429, 8525578362, 8476469010, 8426757835, 8376440219, 8325511461, 8273966780, 8221889082, 8169346745, 8116158430,
  8062333750, 8007852426, 7952708958, 7896913133, 7840443863, 7783295354, 7725556724, 7667126779, 7607999339, 7548168128,
  7487626709, 7426368526, 7364386901, 7301692132, 7238260057, 7174083554, 7109155307, 7043485870, 6977049564, 6909838598,
  6841863681, 6773097875, 6703590373, 6633294316, 6562181448, 6490242764, 6417468987, 6343850620, 6269398773, 6194082534,
  6117891623, 6040815498, 5962843280, 5883986280, 5804210483, 5723504034, 5641854744, 5559284355, 5475763716, 5391227446,
  5305716092, 5219203181, 5131651599, 5043087206, 4953449841, 4862774928, 4770988071, 4678110472, 4584113339, 4488975849,
  4392682093, 4295207797, 4196527483, 4096622255, 3995468478, 3893041653, 3789318054, 3684265372, 3577879569, 3470105315,
  3360910781, 3250262409, 3138124465, 3024458754, 2909225497, 2792381138, 2673880252, 2553673500, 2431719435, 2307946195,
  2182291980, 2054689762, 1925066020, 1793340064, 1659423468, 1523217672, 1384617114, 1243490700, 1099697466, 953075308,
  803434642, 650552946, 494158560, 333919705, 169415916, 0]

private def c172_out : List Nat :=
[0, 101074027, 201540975, 301402034, 400658377, 499311158, 597361515, 694810541, 791659339, 887908992,
  983560566, 1078615109, 1173073625, 1266937074, 1360206452, 1452882788, 1544966988, 1636459912, 1727362510, 1817675688,
  1907400360, 1996537563, 2085088118, 2173052800, 2260432394, 2347227725, 2433439540, 2519068570, 2604115525, 2688581098,
  2772465962, 2855770803, 2938496287, 3020643030, 3102211631, 3183202699, 3263616825, 3343454641, 3422716699, 3501403437,
  3579515337, 3657052861, 3734016995, 3810407707, 3886225431, 3961470581, 4036143552, 4110244718, 4183774432, 4256733027,
  4329120815, 4400938053, 4472185011, 4542861939, 4612969065, 4682506596, 4751474716, 4819873552, 4887703245, 4954963915,
  5021655657, 5087778546, 5153332595, 5218317832, 5282734262, 5346581866, 5409860602, 5472570403, 5534711178, 5596282812,
  5657285124, 5717717949, 5777581096, 5836874348, 5895597463, 5953750173, 6011332691, 6068345629, 6124788539, 6180661033,
  6235962607, 6290692727, 6344850920, 6398436593, 6451449122, 6503888405, 6555753753, 6607044444, 6657759724, 6707898806,
  6757460870, 6806445061, 6854850589, 6902676528, 6949921917, 6996585756, 7042667114, 7088164915, 7133078044, 7177405455,
  7221145952, 7264298630, 7306862319, 7348835690, 7390217370, 7431005939, 7471199931, 7510797953, 7549798440, 7588199776,
  7626000294, 7663198272, 7699792064, 7735779837, 7771159698, 7805929695, 7840088013, 7873632679, 7906561350, 7938871934,
  7970562195, 8001629695, 8032072161, 8061886982, 8091071769, 8119623714, 8147540149, 8174818253, 8201455100, 8227447689,
  8252792895, 8277487463, 8301528046, 8324911180, 8347633278, 8369690635, 8391079381, 8411795642, 8431835247, 8451193864,
  8469866988, 8487849935, 8505137823, 8521725569, 8537607865, 8552779169, 8567233683, 8580965402, 8593967937, 8606234576,
  8617758256, 8628531525, 8638546504, 8647794845, 8656267673, 8663955549, 8670848323, 8676935083, 8682204031, 8686642331,
  8690235919, 8692969222, 8694824806, 8695782853, 8695819522, 8695471827, 8694738062, 8693616496, 8692105389, 8690264580,
  8688121315, 8685581173, 8682642351, 8679298760, 8675552825, 8671402687, 8666846466, 8661882261, 8656503765, 8650713429,
  8644509292, 8637889373, 8630851670, 8623389637, 8615496645, 8607179736, 8598446037, 8589274937, 8579659577, 8569616504,
  8559138827, 8548229085, 8536908968, 8525142699, 8512923135, 8500252768, 8487139025, 8473569701, 8459542367, 8445054553,
  8430103782, 8414687534, 8398808364, 8382463722, 8365645855, 8348352107, 8330585066, 8312342044, 8293630960, 8274438433,
  8254745475, 8234560026, 8213879201, 8192793694, 8171129201, 8148966005, 8126301091, 8103131404, 8079453845, 8055265273,
  8030562503, 8005342306, 7979595504, 7953324680, 7926526463, 7899197432, 7871334117, 7842932994, 7813984298, 7784490597,
  7754448206, 7723853396, 7692702354, 7660984755, 7628703154, 7595853582, 7562431980, 7528434235, 7493856167, 7458693528,
  7422941998, 7386590258, 7349640776, 7312089009, 7273930333, 7235160043, 7195773352, 7155853162, 7115467844, 7074436055,
  7032767401, 6990441597, 6947453138, 6903811804, 6859496501, 6814501429, 6768915698, 6722638108, 6675662472, 6627982507,
  6579591768, 6530483692, 6480651594, 6430105763, 6378822029, 6326793262, 6274012137, 6220489199, 6166198760, 6111133020,
  6055302678, 5998680786, 5941316526, 5883163029, 5824192028, 5764394507, 5703761176, 5642282526, 5579969655, 5516791639,
  5452738183, 5387798732, 5321962392, 5255240459, 5187598903, 5119025852, 5049509100, 4979070372, 4907680500, 4835274081,
  4761891645, 4687506697, 4612082101, 4535643694, 4458131292, 4379580294, 4299916278, 4219160418, 4137283893, 4054265850,
  3970090347, 3884733076, 3798168523, 3710377754, 3621337093, 3531021997, 3439408695, 3346464828, 3252186305, 3156517740,
  3059427242, 2960881187, 2860843769, 2759276716, 2656140163, 2551390462, 2444982084, 2336865579, 2226999374, 2115311465,
  2001739896, 1886217459, 1768670428, 1649017877, 1527171105, 1403031226, 1276492288, 1147422719, 1015680958, 881104134,
  743501638, 602649518, 458273964, 310039616, 157518846, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 335 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 205 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 59326713 59786610 1000000 tailC_130_1024 205 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 116946614097 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    116946614097 * 459897 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 335, (runPrimalTours 335 130 1024 40 (gsInitList180 335)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 335) (b := 130) (epsP := 1024) (s_sub_b := 205) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 59326713) (bp := 59786610) (p := 459897) (q := 1000000)
    (D := 1000000000) (A := 116946614097) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 335 172 44000 12 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 163) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 335 W14_D_FIN W14_EPS_172 (runCone 335 w14OuterCone c172_out) = 101074025 := by
  change gsClosingVal 335 172 44000 c172_out = 101074025
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 101074025 D24 (20332909 * 20332909) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 335 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 335 335 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 335 335 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 335, (gsSchedUQ24_180 335 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 335 w14OuterStages = (runPrimalTours 335 172 W14_EPS_172 12 (runPrimalTours 335 130 W14_EPS_PRE 40 (gsInitList180 335))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 335 w14OuterStages = (runPrimalTours 335 172 44000 12 (runPrimalTours 335 130 1024 40 (gsInitList180 335))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 12 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 335 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 335) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 335) (le_refl 335)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 335) (le_refl 335)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 101074025 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 335 W14_D_FIN W14_EPS_172
            (runCone 335 w14OuterCone (gsSchedUQ24_180 335 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 335 W14_D_FIN W14_EPS_172 (runCone 335 w14OuterCone c172_out) := hmono_n
      _ = 101074025 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((101074025 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((20332909 * 20332909 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
