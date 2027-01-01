import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 317` Hermite Multiplier (`gamma = 17356064 / 1000000 = 17.356064`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x11` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `95762269` (`gamma_exact = 17.355996 <= 17.356064`).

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
def W14_GAMMA_NUM : Nat := 17356064
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 11 W14_EPS_172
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
[0, 798180608, 1591309440, 2379386496, 3162411776, 3940385280, 4713307008, 5481176960, 6243995136, 7001761536,
  7754476160, 8502139008, 9244750080, 9982309376, 10714816896, 11442272640, 12164676608, 12882028800, 13594329216, 14301577856,
  15003774720, 15700919808, 16393013120, 17080054656, 17762044416, 18438982400, 19110868608, 19777703040, 20439485696, 21096216576,
  21747895680, 22394523008, 23036098560, 23672622336, 24304094336, 24930514560, 25551883008, 26168199680, 26779464576, 27385677696,
  27986839040, 28582948608, 29174006400, 29760012416, 30340966656, 30916869120, 31487719808, 32053518720, 32614265856, 33169961216,
  33720604800, 34266196608, 34806736640, 35342224896, 35872661376, 36398046080, 36918379008, 37433660160, 37943889536, 38449067136,
  38949192960, 39444267008, 39934289280, 40419259776, 40899178496, 41374045440, 41843860608, 42308624000, 42768335616, 43222995456,
  43672603520, 44117159808, 44556664320, 44991117056, 45420518016, 45844867200, 46264164608, 46678410240, 47087604096, 47491746176,
  47890836480, 48284875008, 48673861760, 49057796736, 49436679936, 49810511360, 50179291008, 50543018880, 50901694976, 51255319296,
  51603891840, 51947412608, 52285881600, 52619298816, 52947664256, 53270977920, 53589239808, 53902449920, 54210608256, 54513714816,
  54811769600, 55104772608, 55392723840, 55675623296, 55953470976, 56226266880, 56494011008, 56756703360, 57014343936, 57266932736,
  57514469760, 57756955008, 57994388480, 58226770176, 58454100096, 58676378240, 58893604608, 59105779200, 59312902016, 59514973056,
  59711992320, 59903959808, 60090875520, 60272739456, 60449551616, 60621312000, 60788020608, 60949677440, 61106282496, 61257835776,
  61404337280, 61545787008, 61682184960, 61813531136, 61939825536, 62061068160, 62177259008, 62288398080, 62394485376, 62495520896,
  62591504640, 62682436608, 62768316800, 62849145216, 62924921856, 62995646720, 63061319808, 63121941120, 63177510656, 63228028416,
  63273494400, 63313908608, 63349271040, 63379581696, 63404840576, 63425047680, 63440203008, 63450306560, 63455358336, 63455358336,
  63450306560, 63440203008, 63425047680, 63404840576, 63379581696, 63349271040, 63313908608, 63273494400, 63228028416, 63177510656,
  63121941120, 63061319808, 62995646720, 62924921856, 62849145216, 62768316800, 62682436608, 62591504640, 62495520896, 62394485376,
  62288398080, 62177259008, 62061068160, 61939825536, 61813531136, 61682184960, 61545787008, 61404337280, 61257835776, 61106282496,
  60949677440, 60788020608, 60621312000, 60449551616, 60272739456, 60090875520, 59903959808, 59711992320, 59514973056, 59312902016,
  59105779200, 58893604608, 58676378240, 58454100096, 58226770176, 57994388480, 57756955008, 57514469760, 57266932736, 57014343936,
  56756703360, 56494011008, 56226266880, 55953470976, 55675623296, 55392723840, 55104772608, 54811769600, 54513714816, 54210608256,
  53902449920, 53589239808, 53270977920, 52947664256, 52619298816, 52285881600, 51947412608, 51603891840, 51255319296, 50901694976,
  50543018880, 50179291008, 49810511360, 49436679936, 49057796736, 48673861760, 48284875008, 47890836480, 47491746176, 47087604096,
  46678410240, 46264164608, 45844867200, 45420518016, 44991117056, 44556664320, 44117159808, 43672603520, 43222995456, 42768335616,
  42308624000, 41843860608, 41374045440, 40899178496, 40419259776, 39934289280, 39444267008, 38949192960, 38449067136, 37943889536,
  37433660160, 36918379008, 36398046080, 35872661376, 35342224896, 34806736640, 34266196608, 33720604800, 33169961216, 32614265856,
  32053518720, 31487719808, 30916869120, 30340966656, 29760012416, 29174006400, 28582948608, 27986839040, 27385677696, 26779464576,
  26168199680, 25551883008, 24930514560, 24304094336, 23672622336, 23036098560, 22394523008, 21747895680, 21096216576, 20439485696,
  19777703040, 19110868608, 18438982400, 17762044416, 17080054656, 16393013120, 15700919808, 15003774720, 14301577856, 13594329216,
  12882028800, 12164676608, 11442272640, 10714816896, 9982309376, 9244750080, 8502139008, 7754476160, 7001761536, 6243995136,
  5481176960, 4713307008, 3940385280, 3162411776, 2379386496, 1591309440, 798180608, 0]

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
[0, 115501457, 230288746, 344361953, 457721152, 570366406, 682297766, 793515272, 904018952, 1013808820,
  1122884877, 1231247111, 1338895496, 1445829990, 1552050534, 1657557055, 1762349461, 1866427643, 1969791474, 2072440808,
  2174375480, 2275595303, 2376100070, 2475889552, 2574963497, 2673321630, 2770963651, 2867889234, 2964098028, 3059589652,
  3154363698, 3248419729, 3341757276, 3434375840, 3526274886, 3617453845, 3707912111, 3797649039, 3886663945, 3974956101,
  4062524737, 4149369035, 4235488131, 4320881107, 4405546992, 4489484758, 4572693315, 4655171510, 4736918120, 4817931850,
  4898211325, 4977755085, 5056561580, 5134629158, 5211956058, 5288540399, 5364380163, 5439473182, 5513817111, 5587409395,
  5660252158, 5732347567, 5803697670, 5874304353, 5944169549, 6013295155, 6081683749, 6149336549, 6216255382, 6282442037,
  6347898266, 6412625784, 6476626268, 6539901358, 6602452657, 6664281685, 6725389970, 6785779002, 6845450233, 6904405078,
  6962644914, 7020171032, 7076984732, 7133087278, 7188479893, 7243163763, 7297139985, 7350409667, 7402973878, 7454833648,
  7505989968, 7556443787, 7606196017, 7655247528, 7703599096, 7751251511, 7798205522, 7844461836, 7890021119, 7934883994,
  7979051719, 8022526067, 8065307402, 8107396161, 8148792619, 8189497009, 8229509636, 8268830641, 8307460119, 8345398850,
  8382646830, 8419204007, 8455070282, 8490245505, 8524729479, 8558521957, 8591622772, 8624031572, 8655747955, 8686771464,
  8717101727, 8746738179, 8775680197, 8803927246, 8831478589, 8858333872, 8884492383, 8909953199, 8934715335, 8958777741,
  8982139303, 9004799000, 9026755583, 9048007732, 9068554056, 9088393091, 9107523472, 9125943583, 9143651728, 9160646132,
  9176925199, 9192487122, 9207329606, 9221450684, 9234848200, 9247519731, 9259463071, 9270675567, 9281154860, 9290898037,
  9299902370, 9308164930, 9315682652, 9322452370, 9328470758, 9333734317, 9338239432, 9341982333, 9344959090, 9347165621,
  9348597628, 9349250814, 9349120489, 9348201755, 9346489493, 9343978349, 9340662716, 9336536725, 9331594216, 9325828727,
  9319233467, 9311801378, 9303524904, 9294396071, 9284406450, 9273547113, 9261808579, 9249180761, 9235652889, 9221213466,
  9205850074, 9189549307, 9172296614, 9154076098, 9134870273, 9114659698, 9093422529, 9071133855, 9047763980, 9023918456,
  8999605207, 8974810852, 8949516408, 8923729816, 8897448195, 8870762241, 8843497654, 8815734719, 8787470424, 8758701717,
  8729425503, 8699638643, 8669337956, 8638520215, 8607176245, 8575308634, 8542914014, 8509988967, 8476530026, 8442533672,
  8407990142, 8372902009, 8337265592, 8301077165, 8264332920, 8227022535, 8189148569, 8150707058, 8111693946, 8072105125,
  8031936420, 7991183587, 7949842311, 7907901277, 7865362958, 7822222816, 7778476232, 7734118507, 7689144858, 7643638192,
  7597666888, 7551049606, 7503795959, 7455885668, 7407313233, 7358088441, 7308190204, 7257612728, 7206445130, 7154586218,
  7102029811, 7048769633, 6994799247, 6940112097, 6884701505, 6828577769, 6771716727, 6714111257, 6655754042, 6596655638,
  6536790365, 6476150432, 6414746548, 6352551775, 6289615306, 6225890282, 6161348447, 6095980796, 6029778052, 5962730717,
  5894849902, 5826104696, 5756484818, 5685979726, 5614578541, 5542292573, 5469087809, 5394952393, 5319874136, 5243874780,
  5166925174, 5088959936, 5010019615, 4930077737, 4849097188, 4767103827, 4684037494, 4599933614, 4514717790, 4428411224,
  4340985124, 4252418667, 4162695944, 4071792681, 3979683400, 3886349205, 3791766461, 3695910668, 3598758102, 3500276452,
  3400461682, 3299258461, 3196634960, 3092557621, 2986990710, 2879896032, 2771233807, 2660960481, 2549030627, 2435394908,
  2320011876, 2202809669, 2083726487, 1962695302, 1839642593, 1714487670, 1587142107, 1457507343, 1325477818, 1190922437,
  1053700236, 913649111, 770579477, 624268814, 474445461, 320777639, 162844882, 0]

private def eVec130 : List Nat :=
[0, 18226076, 36286585, 54180981, 71908738, 89469344, 106862308, 124087156, 141143429, 158030688,
  174748509, 191296484, 207674223, 223881352, 239917510, 255782355, 271475558, 286996808, 302345806, 317522269,
  332525929, 347356531, 362013836, 376497617, 390807663, 404943774, 418905764, 432693463, 446306709, 459745357,
  473009272, 486098334, 499012431, 511751468, 524315358, 536704028, 548917416, 560955469, 572818149, 584505426,
  596017283, 607353711, 618514715, 629500307, 640310511, 650945360, 661404899, 671689180, 681798266, 691732229,
  701491150, 711075121, 720484240, 729718616, 738778365, 747663613, 756374495, 764911152, 773273735, 781462401,
  789478489, 797323326, 804998230, 812504508, 819843456, 827016362, 834024504, 840869148, 847551552, 854072965,
  860434625, 866637760, 872683590, 878573325, 884308166, 889889304, 895317922, 900595193, 905722280, 910700340,
  915530519, 920213954, 924751773, 929145098, 933395040, 937502701, 941469176, 945295551, 948982904, 952532305,
  955944813, 959221483, 962363359, 965371479, 968246870, 970990554, 973603545, 976086847, 978441458, 980668368,
  982768560, 984743008, 986592679, 988318533, 989921523, 991402593, 992762682, 994002721, 995123632, 996126332,
  997011730, 997780729, 998434224, 998973104, 999398250, 999710537, 999910833, 1000000000, 999978892, 999848359,
  999609240, 999262373, 998808585, 998248699, 997583532, 996813892, 995940585, 994964406, 993886148, 992706596,
  991426528, 990046719, 988567935, 986990938, 985316483, 983545320, 981678192, 979715839, 977658992, 975508378,
  973264719, 970928730, 968501122, 965982599, 963373861, 960675601, 957888509, 955013267, 952050554, 949001043,
  945865401, 942644290, 939338369, 935948289, 932474698, 928918239, 925279548, 921559259, 917757999, 913876391,
  909915052, 905874597, 901755634, 897558766, 893284594, 888933711, 884506708, 880004170, 875426679, 870774811,
  866049137, 861250226, 856378642, 851434942, 846419683, 841333414, 836176681, 830950027, 825653989, 820289102,
  814855894, 809354892, 803786617, 798151586, 792450312, 786683306, 780851074, 774954115, 768992930, 763031745,
  757070560, 751109375, 745148190, 739187005, 733225820, 727264635, 721303450, 715342265, 709381080, 703419895,
  697458710, 691497525, 685536340, 679575155, 673613970, 667652785, 661691600, 655730415, 649769230, 643808045,
  637846860, 631885675, 625924490, 619963305, 614002120, 608040935, 602079750, 596118565, 590157380, 584196195,
  578235010, 572273825, 566312640, 560351455, 554390270, 548429085, 542467900, 536506715, 530545530, 524584345,
  518623160, 512661975, 506700790, 500739605, 494778420, 488817235, 482856050, 476894865, 470933680, 464972495,
  459011310, 453050125, 447088940, 441127755, 435166570, 429205385, 423244200, 417283015, 411321830, 405360645,
  399399460, 393438275, 387477090, 381515904, 375554718, 369593532, 363632346, 357671160, 351709974, 345748788,
  339787602, 333826416, 327865230, 321904044, 315942858, 309981672, 304020486, 298059300, 292098114, 286136928,
  280175742, 274214556, 268253370, 262292184, 256330998, 250369812, 244408626, 238447440, 232486254, 226525068,
  220563882, 214602696, 208641510, 202680324, 196719138, 190757952, 184796766, 178835580, 172874394, 166913208,
  160952022, 154990836, 149029650, 143068464, 137107278, 131146092, 125184906, 119223720, 113262534, 107301348,
  101340162, 95378976, 89417790, 83456604, 77495418, 71534232, 65573046, 59611860, 53650674, 47689488,
  41728302, 35767116, 29805930, 23844744, 17883558, 11922372, 5961186, 0]

private def u130 : List Nat :=
[0, 115501458, 230288747, 344361954, 457721153, 570366407, 682297767, 793515273, 904018953, 1013808821,
  1122884878, 1231247112, 1338895497, 1445829991, 1552050535, 1657557056, 1762349462, 1866427644, 1969791475, 2072440809,
  2174375481, 2275595304, 2376100071, 2475889553, 2574963498, 2673321631, 2770963652, 2867889235, 2964098029, 3059589653,
  3154363699, 3248419730, 3341757277, 3434375841, 3526274887, 3617453846, 3707912112, 3797649040, 3886663946, 3974956102,
  4062524738, 4149369036, 4235488132, 4320881108, 4405546993, 4489484759, 4572693316, 4655171511, 4736918121, 4817931851,
  4898211326, 4977755086, 5056561581, 5134629159, 5211956059, 5288540400, 5364380164, 5439473183, 5513817112, 5587409396,
  5660252159, 5732347568, 5803697671, 5874304354, 5944169550, 6013295156, 6081683750, 6149336550, 6216255383, 6282442038,
  6347898267, 6412625785, 6476626269, 6539901359, 6602452658, 6664281686, 6725389971, 6785779003, 6845450234, 6904405079,
  6962644915, 7020171033, 7076984733, 7133087279, 7188479894, 7243163764, 7297139986, 7350409668, 7402973879, 7454833649,
  7505989969, 7556443788, 7606196018, 7655247529, 7703599097, 7751251512, 7798205523, 7844461837, 7890021120, 7934883995,
  7979051720, 8022526068, 8065307403, 8107396162, 8148792620, 8189497010, 8229509637, 8268830642, 8307460120, 8345398851,
  8382646831, 8419204008, 8455070283, 8490245506, 8524729480, 8558521958, 8591622773, 8624031573, 8655747956, 8686771465,
  8717101728, 8746738180, 8775680198, 8803927247, 8831478590, 8858333873, 8884492384, 8909953200, 8934715336, 8958777742,
  8982139304, 9004799001, 9026755584, 9048007733, 9068554057, 9088393092, 9107523473, 9125943584, 9143651729, 9160646133,
  9176925200, 9192487123, 9207329607, 9221450685, 9234848201, 9247519732, 9259463072, 9270675568, 9281154861, 9290898038,
  9299902371, 9308164931, 9315682653, 9322452371, 9328470759, 9333734318, 9338239433, 9341982334, 9344959091, 9347165622,
  9348597629, 9349250815, 9349120490, 9348201756, 9346489494, 9343978350, 9340662717, 9336536726, 9331594217, 9325828728,
  9319233468, 9311801379, 9303524905, 9294396072, 9284406451, 9273547114, 9261808580, 9249180762, 9235652890, 9221213467,
  9205850075, 9189549308, 9172296615, 9154076099, 9134870274, 9114659699, 9093422530, 9071133856, 9047763981, 9023918457,
  8999605208, 8974810853, 8949516409, 8923729817, 8897448196, 8870762242, 8843497655, 8815734720, 8787470425, 8758701718,
  8729425504, 8699638644, 8669337957, 8638520216, 8607176246, 8575308635, 8542914015, 8509988968, 8476530027, 8442533673,
  8407990143, 8372902010, 8337265593, 8301077166, 8264332921, 8227022536, 8189148570, 8150707059, 8111693947, 8072105126,
  8031936421, 7991183588, 7949842312, 7907901278, 7865362959, 7822222817, 7778476233, 7734118508, 7689144859, 7643638193,
  7597666889, 7551049607, 7503795960, 7455885669, 7407313234, 7358088442, 7308190205, 7257612729, 7206445131, 7154586219,
  7102029812, 7048769634, 6994799248, 6940112098, 6884701506, 6828577770, 6771716728, 6714111258, 6655754043, 6596655639,
  6536790366, 6476150433, 6414746549, 6352551776, 6289615307, 6225890283, 6161348448, 6095980797, 6029778053, 5962730718,
  5894849903, 5826104697, 5756484819, 5685979727, 5614578542, 5542292574, 5469087810, 5394952394, 5319874137, 5243874781,
  5166925175, 5088959937, 5010019616, 4930077738, 4849097189, 4767103828, 4684037495, 4599933615, 4514717791, 4428411225,
  4340985125, 4252418668, 4162695945, 4071792682, 3979683401, 3886349206, 3791766462, 3695910669, 3598758103, 3500276453,
  3400461683, 3299258462, 3196634961, 3092557622, 2986990711, 2879896033, 2771233808, 2660960482, 2549030628, 2435394909,
  2320011877, 2202809670, 2083726488, 1962695303, 1839642594, 1714487671, 1587142108, 1457507344, 1325477819, 1190922438,
  1053700237, 913649112, 770579478, 624268815, 474445462, 320777640, 162844883, 0]

private def c172_out : List Nat :=
[0, 95762270, 190936035, 285522330, 379521977, 472935751, 565764438, 658008861, 749669769, 840747891,
  931243939, 1021158604, 1110492561, 1199246495, 1287421071, 1375016907, 1462034600, 1548474761, 1634337979, 1719624888,
  1804336039, 1888471870, 1972032863, 2055019480, 2137432707, 2219272512, 2300539329, 2381233572, 2461355636, 2540905895,
  2619884702, 2698292389, 2776129270, 2853395601, 2930091652, 3006217673, 3081773892, 3156760515, 3231177728, 3305025657,
  3378304443, 3451014205, 3523155040, 3594727022, 3665730164, 3736164494, 3806030017, 3875326714, 3944054543, 4012213437,
  4079803305, 4146824032, 4213275437, 4279157354, 4344469594, 4409211939, 4473384147, 4536985950, 4600017561, 4662479592,
  4724371595, 4785693182, 4846443849, 4906623062, 4966230348, 5025265114, 5083726736, 5141615112, 5198929553, 5255669337,
  5311833710, 5367421885, 5422433042, 5476866326, 5530720947, 5583995979, 5636690461, 5688803393, 5740333844, 5791280738,
  5841642960, 5891419464, 5940609054, 5989210825, 6037223607, 6084646071, 6131476844, 6177714506, 6223357591, 6268404706,
  6312854286, 6356704715, 6399954326, 6442601397, 6484644282, 6526081148, 6566910102, 6607129192, 6646736603, 6685730362,
  6724108127, 6761867804, 6799007158, 6835523751, 6871415310, 6906679224, 6941313104, 6975314142, 7008679670, 7041406867,
  7073492807, 7104934489, 7135728788, 7165872449, 7195362126, 7224194353, 7252365544, 7279871995, 7306709834, 7332875189,
  7358363888, 7383171598, 7407293815, 7430725855, 7453462837, 7475499677, 7496831066, 7517451463, 7537355070, 7556535882,
  7574987511, 7592703244, 7609676017, 7625898379, 7641362451, 7656059885, 7669981806, 7683118775, 7695460642, 7706996495,
  7717714536, 7727601929, 7736644611, 7744827007, 7752131684, 7758538824, 7764024587, 7769125985, 7773841313, 7778168840,
  7782106826, 7785715110, 7789020938, 7791929889, 7794440160, 7796545662, 7798248820, 7799547775, 7800440647, 7800925535,
  7800996132, 7800654889, 7799899845, 7798729019, 7797140409, 7795127469, 7792683570, 7789815755, 7786531149, 7782809142,
  7778642875, 7774048896, 7769020312, 7763559663, 7757688639, 7751371464, 7744600994, 7737379720, 7729715070, 7721594840,
  7713016599, 7703977878, 7694476200, 7684509045, 7674078968, 7663183420, 7651814647, 7639969993, 7627652046, 7614858117,
  7601596126, 7587852692, 7573608827, 7558872471, 7543640740, 7528004326, 7511788926, 7495074823, 7477859003, 7460138409,
  7441909944, 7423170466, 7403916790, 7384145686, 7363847977, 7343026246, 7321677122, 7299797184, 7277382962, 7254430932,
  7230931329, 7206886721, 7182293423, 7157147706, 7131445758, 7105177252, 7078344744, 7050944265, 7022971756, 6994423104,
  6965294129, 6935580584, 6905278147, 6874375500, 6842875111, 6810772437, 6778062854, 6744741657, 6710804060, 6676332963,
  6641396738, 6605814042, 6569594481, 6532717771, 6495178405, 6456986164, 6418119954, 6378573975, 6338437337, 6297608840,
  6256082298, 6213851426, 6170909781, 6127250798, 6082867793, 6037771055, 5991936414, 5945356740, 5898024708, 5849950864,
  5801109518, 5751492871, 5701111622, 5649938823, 5598023656, 5545319252, 5491797344, 5437448916, 5382264678, 5326235121,
  5269371343, 5211642420, 5153038057, 5093547699, 5033160452, 4971887612, 4909695149, 4846571191, 4782503533, 4717513899,
  4651573120, 4584615795, 4516682452, 4447746597, 4377771095, 4306781781, 4234718472, 4161616567, 4087401644, 4012094877,
  3935667445, 3858098495, 3779372085, 3699463907, 3618348448, 3536006772, 3452415204, 3367549201, 3281384992, 3193890218,
  3105060789, 3014841317, 2923199912, 2830102950, 2735514625, 2639396665, 2541709205, 2442408597, 2341449313, 2238781901,
  2134364789, 2028125974, 1920003498, 1809930154, 1697832216, 1583628758, 1467231079, 1348540293, 1227450448, 1103829972,
  977537304, 848409573, 716256171, 580853144, 441926683, 299141429, 152069753, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 317 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 187 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 53980953 54399410 1000000 tailC_130_1024 187 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 106578745572 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    106578745572 * 418457 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 317, (runPrimalTours 317 130 1024 40 (gsInitList180 317)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 317) (b := 130) (epsP := 1024) (s_sub_b := 187) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 53980953) (bp := 54399410) (p := 418457) (q := 1000000)
    (D := 1000000000) (A := 106578745572) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 317 172 44000 11 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 145) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 317 W14_D_FIN W14_EPS_172 (runCone 317 w14OuterCone c172_out) = 95762269 := by
  change gsClosingVal 317 172 44000 c172_out = 95762269
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 95762269 D24 (17356064 * 17356064) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 317 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 317 317 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 317 317 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 317, (gsSchedUQ24_180 317 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 317 w14OuterStages = (runPrimalTours 317 172 W14_EPS_172 11 (runPrimalTours 317 130 W14_EPS_PRE 40 (gsInitList180 317))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 317 w14OuterStages = (runPrimalTours 317 172 44000 11 (runPrimalTours 317 130 1024 40 (gsInitList180 317))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 11 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 317 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 317) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 317) (le_refl 317)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 317) (le_refl 317)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 95762269 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 317 W14_D_FIN W14_EPS_172
            (runCone 317 w14OuterCone (gsSchedUQ24_180 317 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 317 W14_D_FIN W14_EPS_172 (runCone 317 w14OuterCone c172_out) := hmono_n
      _ = 95762269 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((95762269 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((17356064 * 17356064 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
