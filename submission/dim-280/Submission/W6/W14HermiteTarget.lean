import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 280` Hermite Multiplier (`gamma = 12855882 / 1000000 = 12.855882`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x9` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `85691356` (`gamma_exact = 12.855882 <= 12.855882`).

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
def W14_GAMMA_NUM : Nat := 12855882
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 9 W14_EPS_172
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
[0, 704722752, 1404393728, 2099012928, 2788580352, 3473096000, 4152559872, 4826971968, 5496332288, 6160640832,
  6819897600, 7474102592, 8123255808, 8767357248, 9406406912, 10040404800, 10669350912, 11293245248, 11912087808, 12525878592,
  13134617600, 13738304832, 14336940288, 14930523968, 15519055872, 16102536000, 16680964352, 17254340928, 17822665728, 18385938752,
  18944160000, 19497329472, 20045447168, 20588513088, 21126527232, 21659489600, 22187400192, 22710259008, 23228066048, 23740821312,
  24248524800, 24751176512, 25248776448, 25741324608, 26228820992, 26711265600, 27188658432, 27660999488, 28128288768, 28590526272,
  29047712000, 29499845952, 29946928128, 30388958528, 30825937152, 31257864000, 31684739072, 32106562368, 32523333888, 32935053632,
  33341721600, 33743337792, 34139902208, 34531414848, 34917875712, 35299284800, 35675642112, 36046947648, 36413201408, 36774403392,
  37130553600, 37481652032, 37827698688, 38168693568, 38504636672, 38835528000, 39161367552, 39482155328, 39797891328, 40108575552,
  40414208000, 40714788672, 41010317568, 41300794688, 41586220032, 41866593600, 42141915392, 42412185408, 42677403648, 42937570112,
  43192684800, 43442747712, 43687758848, 43927718208, 44162625792, 44392481600, 44617285632, 44837037888, 45051738368, 45261387072,
  45465984000, 45665529152, 45860022528, 46049464128, 46233853952, 46413192000, 46587478272, 46756712768, 46920895488, 47080026432,
  47234105600, 47383132992, 47527108608, 47666032448, 47799904512, 47928724800, 48052493312, 48171210048, 48284875008, 48393488192,
  48497049600, 48595559232, 48689017088, 48777423168, 48860777472, 48939080000, 49012330752, 49080529728, 49143676928, 49201772352,
  49254816000, 49302807872, 49345747968, 49383636288, 49416472832, 49444257600, 49466990592, 49484671808, 49497301248, 49504878912,
  49507404800, 49504878912, 49497301248, 49484671808, 49466990592, 49444257600, 49416472832, 49383636288, 49345747968, 49302807872,
  49254816000, 49201772352, 49143676928, 49080529728, 49012330752, 48939080000, 48860777472, 48777423168, 48689017088, 48595559232,
  48497049600, 48393488192, 48284875008, 48171210048, 48052493312, 47928724800, 47799904512, 47666032448, 47527108608, 47383132992,
  47234105600, 47080026432, 46920895488, 46756712768, 46587478272, 46413192000, 46233853952, 46049464128, 45860022528, 45665529152,
  45465984000, 45261387072, 45051738368, 44837037888, 44617285632, 44392481600, 44162625792, 43927718208, 43687758848, 43442747712,
  43192684800, 42937570112, 42677403648, 42412185408, 42141915392, 41866593600, 41586220032, 41300794688, 41010317568, 40714788672,
  40414208000, 40108575552, 39797891328, 39482155328, 39161367552, 38835528000, 38504636672, 38168693568, 37827698688, 37481652032,
  37130553600, 36774403392, 36413201408, 36046947648, 35675642112, 35299284800, 34917875712, 34531414848, 34139902208, 33743337792,
  33341721600, 32935053632, 32523333888, 32106562368, 31684739072, 31257864000, 30825937152, 30388958528, 29946928128, 29499845952,
  29047712000, 28590526272, 28128288768, 27660999488, 27188658432, 26711265600, 26228820992, 25741324608, 25248776448, 24751176512,
  24248524800, 23740821312, 23228066048, 22710259008, 22187400192, 21659489600, 21126527232, 20588513088, 20045447168, 19497329472,
  18944160000, 18385938752, 17822665728, 17254340928, 16680964352, 16102536000, 15519055872, 14930523968, 14336940288, 13738304832,
  13134617600, 12525878592, 11912087808, 11293245248, 10669350912, 10040404800, 9406406912, 8767357248, 8123255808, 7474102592,
  6819897600, 6160640832, 5496332288, 4826971968, 4152559872, 3473096000, 2788580352, 2099012928, 1404393728, 704722752,
  0]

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
[0, 102577938, 204433127, 305564795, 405972126, 505654254, 604610262, 702839179, 800339977, 897111566,
  993152793, 1088462435, 1183039197, 1276881704, 1369988496, 1462358023, 1553988633, 1644878565, 1735025938, 1824428735,
  1913084786, 2000991747, 2088147063, 2174552858, 2260211299, 2345124434, 2429294149, 2512722378, 2595411016, 2677362642,
  2758578474, 2839060339, 2918810026, 2997829287, 3076119837, 3153683353, 3230521476, 3306635808, 3382027868, 3456699185,
  3530651249, 3603885512, 3676403389, 3748206257, 3819295407, 3889672140, 3959337718, 4028293365, 4096540267, 4164079521,
  4230912235, 4297039479, 4362462282, 4427181634, 4491198486, 4554513748, 4617128291, 4679042891, 4740258338, 4800775381,
  4860594727, 4919717042, 4978142950, 5035873708, 5092911088, 5149255456, 5204907247, 5259866738, 5314134160, 5367709819,
  5420593856, 5472786366, 5524288130, 5575099143, 5625219353, 5674648660, 5723386916, 5771433923, 5818789433, 5865453280,
  5911425113, 5956704528, 6001291069, 6045184365, 6088383849, 6130888899, 6172698981, 6213813356, 6254231671, 6293953215,
  6332977064, 6371302232, 6408927670, 6445852264, 6482074994, 6517594609, 6552409790, 6586519146, 6619921213, 6652614626,
  6684597769, 6715868947, 6746426383, 6776268482, 6805393438, 6833798954, 6861483064, 6888443613, 6914678177, 6940184549,
  6964960077, 6989002403, 7012308612, 7034875977, 7056701570, 7077782324, 7098115074, 7117696494, 7136523086, 7154591233,
  7171897166, 7188436955, 7204206519, 7219201558, 7233417776, 7246850483, 7259494781, 7271345551, 7282397439, 7292644839,
  7302081880, 7310702403, 7318499947, 7325467720, 7331598664, 7336885222, 7341319421, 7344892833, 7347596528, 7349421027,
  7350356241, 7350391401, 7349515010, 7347714650, 7344976915, 7341287254, 7336629770, 7330986978, 7324339435, 7316665298,
  7307939657, 7298132814, 7287850323, 7277100106, 7265868784, 7254137372, 7241913813, 7229195225, 7216072304, 7202370749,
  7188170846, 7173469584, 7158263909, 7142550727, 7126326899, 7109589244, 7092334535, 7074553598, 7056249019, 7037417431,
  7018055416, 6998159508, 6977726186, 6956745689, 6935220589, 6913147204, 6890521809, 6867340596, 6843593243, 6819282309,
  6794403830, 6768953750, 6742927961, 6716322288, 6689132488, 6661354244, 6632976242, 6604000955, 6574423846, 6544240295,
  6513445602, 6482034986, 6450091353, 6417683081, 6384628831, 6350938216, 6316590957, 6281581554, 6245919794, 6209584589,
  6172570145, 6134965580, 6096669700, 6057676325, 6017979179, 5977571825, 5936447707, 5894600147, 5852039443, 5808741433,
  5764698995, 5719904813, 5674369441, 5628067200, 5580990299, 5533149447, 5484517706, 5435144269, 5384982277, 5334003475,
  5282198857, 5229559145, 5176074843, 5121757061, 5066574887, 5010518041, 4953575981, 4895737828, 4837014893, 4777373161,
  4716800777, 4655285552, 4592849228, 4529462655, 4465060450, 4399683161, 4333304316, 4265886799, 4197456471, 4127953171,
  4057412323, 3985759531, 3913015997, 3839152929, 3764149504, 3687989813, 3610649582, 3532103334, 3452332171, 3371312459,
  3289019699, 3205430165, 3120511548, 3034259810, 2946619621, 2857559153, 2767044846, 2675040967, 2581509321, 2486410129,
  2389699835, 2291333014, 2191260327, 2089440328, 1985801153, 1880281003, 1772812851, 1663323174, 1551731283, 1437948752,
  1321877021, 1203410528, 1082418179, 958759010, 832270917, 702764316, 570016685, 433756364, 293651574, 149281850,
  0]

private def eVec130 : List Nat :=
[0, 22282613, 44294870, 66035988, 87505215, 108701823, 129625115, 150274417, 170649084, 190748498,
  210572064, 230119215, 249389406, 268382121, 287096864, 305533166, 323690581, 341568685, 359167079, 376485385,
  393523248, 410280336, 426756337, 442953414, 458873711, 474519359, 489892470, 504995139, 519829448, 534397461,
  548701227, 562742777, 576524129, 590047285, 603314231, 616326937, 629087359, 641597438, 653859099, 665874254,
  677644799, 689172615, 700459569, 711507515, 722318290, 732893720, 743235614, 753345768, 763225967, 772877977,
  782303556, 791504443, 800482369, 809239048, 817776181, 826095458, 834198555, 842087134, 849762846, 857227327,
  864482204, 871529087, 878369578, 885005264, 891437719, 897668509, 903699183, 909531281, 915166331, 920605848,
  925851336, 930904289, 935766187, 940438499, 944922684, 949220190, 953332452, 957260895, 961006933, 964571969,
  967957396, 971164596, 974194938, 977049784, 979730483, 982238376, 984574791, 986741047, 988738454, 990568311,
  992231905, 993730516, 995065414, 996237857, 997249095, 998100368, 998792907, 999327933, 999706657, 999930282,
  1000000000, 999916996, 999682445, 999297511, 998763353, 998081117, 997251943, 996276962, 995157294, 993894053,
  992488343, 990941261, 989253893, 987427318, 985462608, 983360825, 981123024, 978750250, 976243543, 973603931,
  970832439, 967930079, 964897859, 961736778, 958447827, 955031989, 951490241, 947823551, 944032881, 940119183,
  936083404, 931926484, 927649354, 923252940, 918738157, 914105918, 909357125, 904492675, 899513458, 894420357,
  889214247, 883895998, 878466473, 872926527, 867277010, 861518765, 855652628, 849679429, 843599991, 837415133,
  831125664, 824732390, 818339116, 811945842, 805552568, 799159294, 792766020, 786372746, 779979472, 773586198,
  767192924, 760799650, 754406376, 748013102, 741619828, 735226554, 728833280, 722440006, 716046732, 709653458,
  703260184, 696866910, 690473636, 684080362, 677687088, 671293814, 664900540, 658507266, 652113992, 645720718,
  639327444, 632934170, 626540896, 620147622, 613754348, 607361074, 600967800, 594574526, 588181252, 581787978,
  575394704, 569001430, 562608156, 556214882, 549821608, 543428334, 537035060, 530641786, 524248512, 517855238,
  511461964, 505068690, 498675416, 492282142, 485888868, 479495594, 473102320, 466709046, 460315772, 453922498,
  447529224, 441135950, 434742676, 428349402, 421956128, 415562854, 409169580, 402776306, 396383032, 389989758,
  383596484, 377203210, 370809936, 364416662, 358023388, 351630114, 345236840, 338843566, 332450292, 326057018,
  319663744, 313270470, 306877196, 300483922, 294090648, 287697374, 281304100, 274910825, 268517550, 262124275,
  255731000, 249337725, 242944450, 236551175, 230157900, 223764625, 217371350, 210978075, 204584800, 198191525,
  191798250, 185404975, 179011700, 172618425, 166225150, 159831875, 153438600, 147045325, 140652050, 134258775,
  127865500, 121472225, 115078950, 108685675, 102292400, 95899125, 89505850, 83112575, 76719300, 70326025,
  63932750, 57539475, 51146200, 44752925, 38359650, 31966375, 25573100, 19179825, 12786550, 6393275,
  0]

private def u130 : List Nat :=
[0, 102577939, 204433128, 305564796, 405972127, 505654255, 604610263, 702839180, 800339978, 897111567,
  993152794, 1088462436, 1183039198, 1276881705, 1369988497, 1462358024, 1553988634, 1644878566, 1735025939, 1824428736,
  1913084787, 2000991748, 2088147064, 2174552859, 2260211300, 2345124435, 2429294150, 2512722379, 2595411017, 2677362643,
  2758578475, 2839060340, 2918810027, 2997829288, 3076119838, 3153683354, 3230521477, 3306635809, 3382027869, 3456699186,
  3530651250, 3603885513, 3676403390, 3748206258, 3819295408, 3889672141, 3959337719, 4028293366, 4096540268, 4164079522,
  4230912236, 4297039480, 4362462283, 4427181635, 4491198487, 4554513749, 4617128292, 4679042892, 4740258339, 4800775382,
  4860594728, 4919717043, 4978142951, 5035873709, 5092911089, 5149255457, 5204907248, 5259866739, 5314134161, 5367709820,
  5420593857, 5472786367, 5524288131, 5575099144, 5625219354, 5674648661, 5723386917, 5771433924, 5818789434, 5865453281,
  5911425114, 5956704529, 6001291070, 6045184366, 6088383850, 6130888900, 6172698982, 6213813357, 6254231672, 6293953216,
  6332977065, 6371302233, 6408927671, 6445852265, 6482074995, 6517594610, 6552409791, 6586519147, 6619921214, 6652614627,
  6684597770, 6715868948, 6746426384, 6776268483, 6805393439, 6833798955, 6861483065, 6888443614, 6914678178, 6940184550,
  6964960078, 6989002404, 7012308613, 7034875978, 7056701571, 7077782325, 7098115075, 7117696495, 7136523087, 7154591234,
  7171897167, 7188436956, 7204206520, 7219201559, 7233417777, 7246850484, 7259494782, 7271345552, 7282397440, 7292644840,
  7302081881, 7310702404, 7318499948, 7325467721, 7331598665, 7336885223, 7341319422, 7344892834, 7347596529, 7349421028,
  7350356242, 7350391402, 7349515011, 7347714651, 7344976916, 7341287255, 7336629771, 7330986979, 7324339436, 7316665299,
  7307939658, 7298132815, 7287850324, 7277100107, 7265868785, 7254137373, 7241913814, 7229195226, 7216072305, 7202370750,
  7188170847, 7173469585, 7158263910, 7142550728, 7126326900, 7109589245, 7092334536, 7074553599, 7056249020, 7037417432,
  7018055417, 6998159509, 6977726187, 6956745690, 6935220590, 6913147205, 6890521810, 6867340597, 6843593244, 6819282310,
  6794403831, 6768953751, 6742927962, 6716322289, 6689132489, 6661354245, 6632976243, 6604000956, 6574423847, 6544240296,
  6513445603, 6482034987, 6450091354, 6417683082, 6384628832, 6350938217, 6316590958, 6281581555, 6245919795, 6209584590,
  6172570146, 6134965581, 6096669701, 6057676326, 6017979180, 5977571826, 5936447708, 5894600148, 5852039444, 5808741434,
  5764698996, 5719904814, 5674369442, 5628067201, 5580990300, 5533149448, 5484517707, 5435144270, 5384982278, 5334003476,
  5282198858, 5229559146, 5176074844, 5121757062, 5066574888, 5010518042, 4953575982, 4895737829, 4837014894, 4777373162,
  4716800778, 4655285553, 4592849229, 4529462656, 4465060451, 4399683162, 4333304317, 4265886800, 4197456472, 4127953172,
  4057412324, 3985759532, 3913015998, 3839152930, 3764149505, 3687989814, 3610649583, 3532103335, 3452332172, 3371312460,
  3289019700, 3205430166, 3120511549, 3034259811, 2946619622, 2857559154, 2767044847, 2675040968, 2581509322, 2486410130,
  2389699836, 2291333015, 2191260328, 2089440329, 1985801154, 1880281004, 1772812852, 1663323175, 1551731284, 1437948753,
  1321877022, 1203410529, 1082418180, 958759011, 832270918, 702764317, 570016686, 433756365, 293651575, 149281851,
  0]

private def c172_out : List Nat :=
[0, 85691357, 170813430, 255366360, 339350267, 422765246, 505611372, 587888658, 669597132, 750736799,
  831307640, 911309613, 990742651, 1069606663, 1147901534, 1225627083, 1302783145, 1379369529, 1455386019, 1530832372,
  1605708319, 1680014075, 1753750250, 1826916398, 1899512130, 1971536941, 2042990299, 2113871730, 2184180640, 2253916406,
  2323078927, 2391667512, 2459681440, 2527119958, 2593982278, 2660267579, 2725975007, 2791103773, 2855652950, 2919621576,
  2983008653, 3045813248, 3108034286, 3169670653, 3230721302, 3291185036, 3351060952, 3410347879, 3469044488, 3527149405,
  3584661212, 3641578442, 3697899702, 3753623427, 3808748001, 3863271756, 3917192971, 3970510001, 4023221011, 4075324110,
  4126817345, 4177698901, 4227966805, 4277618714, 4326652535, 4375066033, 4422856771, 4470022474, 4516560533, 4562468558,
  4607743741, 4652383413, 4696384754, 4739744839, 4782460666, 4824529110, 4865946916, 4906710737, 4946817109, 4986262445,
  5025043040, 5063155023, 5100594522, 5137357365, 5173439219, 5208835581, 5243541765, 5277552891, 5310863875, 5343469409,
  5375363951, 5406541703, 5436996660, 5466722433, 5495712310, 5523959228, 5551455734, 5578193951, 5604165530, 5629361596,
  5653772710, 5677388722, 5700198720, 5722190906, 5743352444, 5763669270, 5783125811, 5801704633, 5819385918, 5836145825,
  5852521368, 5868510841, 5884112513, 5899324644, 5914207073, 5928787046, 5942970142, 5956754558, 5970134205, 5983111508,
  5995684608, 6007851625, 6019610658, 6030955400, 6041888302, 6052407403, 6062510722, 6072196257, 6081457462, 6090287708,
  6098694037, 6106683576, 6114235714, 6121343592, 6128023757, 6134269318, 6140082814, 6145485935, 6150442904, 6154946578,
  6158999449, 6162608944, 6165762858, 6168458761, 6170694185, 6172466652, 6173773642, 6174617710, 6174996306, 6174901677,
  6174331167, 6173287364, 6171767580, 6169779734, 6167310445, 6164340725, 6160878514, 6156920927, 6152558658, 6147617403,
  6142177445, 6136235769, 6129789320, 6122834999, 6115369665, 6107390133, 6098893174, 6089869610, 6080322024, 6070247045,
  6059641252, 6048501175, 6036823290, 6024597832, 6011827369, 5998508216, 5984636644, 5970208840, 5955214479, 5939656116,
  5923529782, 5906831418, 5889556911, 5871702081, 5853262680, 5834234388, 5814605886, 5794379642, 5773551113, 5752115675,
  5730068623, 5707405170, 5684208218, 5660546138, 5636237587, 5611292171, 5585689605, 5559424384, 5532506288, 5504914223,
  5476642389, 5447779896, 5418225544, 5387973146, 5357016419, 5325348918, 5292964080, 5259855220, 5226032627, 5191472131,
  5156166602, 5120108715, 5083309015, 5045741814, 5007399312, 4968292208, 4928393554, 4887752532, 4846322273, 4804074510,
  4761000227, 4717090134, 4672334722, 4626745089, 4580290311, 4532960093, 4484743880, 4435630778, 4385632083, 4334713765,
  4282863952, 4230070438, 4176354948, 4121688314, 4066005133, 4009345935, 3951684225, 3892982867, 3833267698, 3772478534,
  3710650774, 3647709996, 3583677374, 3518524087, 3452229282, 3384777017, 3316142984, 3246301669, 3175234138, 3102916715,
  3029324857, 2954434793, 2878214164, 2800658879, 2721713552, 2641346292, 2559523475, 2476209295, 2391365480, 2304952165,
  2216925702, 2127240562, 2035847295, 1942704328, 1847739657, 1750891326, 1652092127, 1551268334, 1448339021, 1343215487,
  1235798846, 1125983146, 1013636815, 898618292, 780764706, 659885448, 535756566, 408104250, 276593140, 140795608,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 280 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 150 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 41689704 42012880 1000000 tailC_130_1024 150 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 86878931690 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    86878931690 * 323176 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 280, (runPrimalTours 280 130 1024 40 (gsInitList180 280)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 280) (b := 130) (epsP := 1024) (s_sub_b := 150) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 41689704) (bp := 42012880) (p := 323176) (q := 1000000)
    (D := 1000000000) (A := 86878931690) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 280 172 44000 9 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 108) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 280 W14_D_FIN W14_EPS_172 (runCone 280 w14OuterCone c172_out) = 85691356 := by
  change gsClosingVal 280 172 44000 c172_out = 85691356
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 85691356 D24 (12855882 * 12855882) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 280 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 280 280 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 280 280 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 280, (gsSchedUQ24_180 280 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 280 w14OuterStages = (runPrimalTours 280 172 W14_EPS_172 9 (runPrimalTours 280 130 W14_EPS_PRE 40 (gsInitList180 280))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 280 w14OuterStages = (runPrimalTours 280 172 44000 9 (runPrimalTours 280 130 1024 40 (gsInitList180 280))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 280 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 280) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 280) (le_refl 280)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 280) (le_refl 280)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 85691356 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 280 W14_D_FIN W14_EPS_172
            (runCone 280 w14OuterCone (gsSchedUQ24_180 280 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 280 W14_D_FIN W14_EPS_172 (runCone 280 w14OuterCone c172_out) := hmono_n
      _ = 85691356 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((85691356 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((12855882 * 12855882 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
