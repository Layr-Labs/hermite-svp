import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 481` Hermite Multiplier (`gamma = 725818 / 10000 = 72.581800`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 171x5 -> 172x22` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `143771113` (`gamma_exact = 72.581717 <= 72.581800`).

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
def W14_GAMMA_NUM : Nat := 725818
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 171 5 W14_EPS_172
  , .primal 172 22 W14_EPS_172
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
[0, 1212426240, 2419800704, 3622123392, 4819394304, 6011613440, 7198780800, 8380896384, 9557960192, 10729972224,
  11896932480, 13058840960, 14215697664, 15367502592, 16514255744, 17655957120, 18792606720, 19924204544, 21050750592, 22172244864,
  23288687360, 24400078080, 25506417024, 26607704192, 27703939584, 28795123200, 29881255040, 30962335104, 32038363392, 33109339904,
  34175264640, 35236137600, 36291958784, 37342728192, 38388445824, 39429111680, 40464725760, 41495288064, 42520798592, 43541257344,
  44556664320, 45567019520, 46572322944, 47572574592, 48567774464, 49557922560, 50543018880, 51523063424, 52498056192, 53467997184,
  54432886400, 55392723840, 56347509504, 57297243392, 58241925504, 59181555840, 60116134400, 61045661184, 61970136192, 62889559424,
  63803930880, 64713250560, 65617518464, 66516734592, 67410898944, 68300011520, 69184072320, 70063081344, 70937038592, 71805944064,
  72669797760, 73528599680, 74382349824, 75231048192, 76074694784, 76913289600, 77746832640, 78575323904, 79398763392, 80217151104,
  81030487040, 81838771200, 82642003584, 83440184192, 84233313024, 85021390080, 85804415360, 86582388864, 87355310592, 88123180544,
  88885998720, 89643765120, 90396479744, 91144142592, 91886753664, 92624312960, 93356820480, 94084276224, 94806680192, 95524032384,
  96236332800, 96943581440, 97645778304, 98342923392, 99035016704, 99722058240, 100404048000, 101080985984, 101752872192, 102419706624,
  103081489280, 103738220160, 104389899264, 105036526592, 105678102144, 106314625920, 106946097920, 107572518144, 108193886592, 108810203264,
  109421468160, 110027681280, 110628842624, 111224952192, 111816009984, 112402016000, 112982970240, 113558872704, 114129723392, 114695522304,
  115256269440, 115811964800, 116362608384, 116908200192, 117448740224, 117984228480, 118514664960, 119040049664, 119560382592, 120075663744,
  120585893120, 121091070720, 121591196544, 122086270592, 122576292864, 123061263360, 123541182080, 124016049024, 124485864192, 124950627584,
  125410339200, 125864999040, 126314607104, 126759163392, 127198667904, 127633120640, 128062521600, 128486870784, 128906168192, 129320413824,
  129729607680, 130133749760, 130532840064, 130926878592, 131315865344, 131699800320, 132078683520, 132452514944, 132821294592, 133185022464,
  133543698560, 133897322880, 134245895424, 134589416192, 134927885184, 135261302400, 135589667840, 135912981504, 136231243392, 136544453504,
  136852611840, 137155718400, 137453773184, 137746776192, 138034727424, 138317626880, 138595474560, 138868270464, 139136014592, 139398706944,
  139656347520, 139908936320, 140156473344, 140398958592, 140636392064, 140868773760, 141096103680, 141318381824, 141535608192, 141747782784,
  141954905600, 142156976640, 142353995904, 142545963392, 142732879104, 142914743040, 143091555200, 143263315584, 143430024192, 143591681024,
  143748286080, 143899839360, 144046340864, 144187790592, 144324188544, 144455534720, 144581829120, 144703071744, 144819262592, 144930401664,
  145036488960, 145137524480, 145233508224, 145324440192, 145410320384, 145491148800, 145566925440, 145637650304, 145703323392, 145763944704,
  145819514240, 145870032000, 145915497984, 145955912192, 145991274624, 146021585280, 146046844160, 146067051264, 146082206592, 146092310144,
  146097361920, 146097361920, 146092310144, 146082206592, 146067051264, 146046844160, 146021585280, 145991274624, 145955912192, 145915497984,
  145870032000, 145819514240, 145763944704, 145703323392, 145637650304, 145566925440, 145491148800, 145410320384, 145324440192, 145233508224,
  145137524480, 145036488960, 144930401664, 144819262592, 144703071744, 144581829120, 144455534720, 144324188544, 144187790592, 144046340864,
  143899839360, 143748286080, 143591681024, 143430024192, 143263315584, 143091555200, 142914743040, 142732879104, 142545963392, 142353995904,
  142156976640, 141954905600, 141747782784, 141535608192, 141318381824, 141096103680, 140868773760, 140636392064, 140398958592, 140156473344,
  139908936320, 139656347520, 139398706944, 139136014592, 138868270464, 138595474560, 138317626880, 138034727424, 137746776192, 137453773184,
  137155718400, 136852611840, 136544453504, 136231243392, 135912981504, 135589667840, 135261302400, 134927885184, 134589416192, 134245895424,
  133897322880, 133543698560, 133185022464, 132821294592, 132452514944, 132078683520, 131699800320, 131315865344, 130926878592, 130532840064,
  130133749760, 129729607680, 129320413824, 128906168192, 128486870784, 128062521600, 127633120640, 127198667904, 126759163392, 126314607104,
  125864999040, 125410339200, 124950627584, 124485864192, 124016049024, 123541182080, 123061263360, 122576292864, 122086270592, 121591196544,
  121091070720, 120585893120, 120075663744, 119560382592, 119040049664, 118514664960, 117984228480, 117448740224, 116908200192, 116362608384,
  115811964800, 115256269440, 114695522304, 114129723392, 113558872704, 112982970240, 112402016000, 111816009984, 111224952192, 110628842624,
  110027681280, 109421468160, 108810203264, 108193886592, 107572518144, 106946097920, 106314625920, 105678102144, 105036526592, 104389899264,
  103738220160, 103081489280, 102419706624, 101752872192, 101080985984, 100404048000, 99722058240, 99035016704, 98342923392, 97645778304,
  96943581440, 96236332800, 95524032384, 94806680192, 94084276224, 93356820480, 92624312960, 91886753664, 91144142592, 90396479744,
  89643765120, 88885998720, 88123180544, 87355310592, 86582388864, 85804415360, 85021390080, 84233313024, 83440184192, 82642003584,
  81838771200, 81030487040, 80217151104, 79398763392, 78575323904, 77746832640, 76913289600, 76074694784, 75231048192, 74382349824,
  73528599680, 72669797760, 71805944064, 70937038592, 70063081344, 69184072320, 68300011520, 67410898944, 66516734592, 65617518464,
  64713250560, 63803930880, 62889559424, 61970136192, 61045661184, 60116134400, 59181555840, 58241925504, 57297243392, 56347509504,
  55392723840, 54432886400, 53467997184, 52498056192, 51523063424, 50543018880, 49557922560, 48567774464, 47572574592, 46572322944,
  45567019520, 44556664320, 43541257344, 42520798592, 41495288064, 40464725760, 39429111680, 38388445824, 37342728192, 36291958784,
  35236137600, 34175264640, 33109339904, 32038363392, 30962335104, 29881255040, 28795123200, 27703939584, 26607704192, 25506417024,
  24400078080, 23288687360, 22172244864, 21050750592, 19924204544, 18792606720, 17655957120, 16514255744, 15367502592, 14215697664,
  13058840960, 11896932480, 10729972224, 9557960192, 8380896384, 7198780800, 6011613440, 4819394304, 3622123392, 2419800704,
  1212426240, 0]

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
[0, 173865345, 347010734, 519436165, 691141638, 862127154, 1032392715, 1201938325, 1370763991, 1538869719,
  1706255518, 1872921398, 2038867370, 2204093448, 2368599647, 2532385982, 2695452472, 2857799135, 3019425992, 3180333065,
  3340520377, 3499987953, 3658735818, 3816764000, 3974072526, 4130661427, 4286530732, 4441680474, 4596110685, 4749821398,
  4902812648, 5055084471, 5206636902, 5357469978, 5507583737, 5656978217, 5805653456, 5953609494, 6100846370, 6247364123,
  6393162793, 6538242421, 6682603046, 6826244708, 6969167446, 7111371300, 7252856309, 7393622511, 7533669944, 7672998645,
  7811608651, 7949499996, 8086672715, 8223126841, 8358862405, 8493879437, 8628177965, 8761758016, 8894619615, 9026762784,
  9158187543, 9288893910, 9418881899, 9548151523, 9676702792, 9804535711, 9931650283, 10058046506, 10183724376, 10308683884,
  10432925017, 10556447756, 10679252080, 10801337960, 10922705363, 11043354251, 11163284578, 11282496294, 11400989341, 11518763654,
  11635819161, 11752155781, 11867773427, 11982672002, 12096851399, 12210311502, 12323052185, 12435073311, 12546374731, 12656956283,
  12766817793, 12875959073, 12984379918, 13092080108, 13199059404, 13305317586, 13410854453, 13515669820, 13619763518, 13723135395,
  13825785314, 13927713159, 14028918825, 14129402221, 14229163271, 14328201913, 14426518098, 14524111791, 14620982970, 14717131625,
  14812557758, 14907261382, 15001242523, 15094501216, 15187037509, 15278851458, 15369943129, 15460312598, 15549959951, 15638885281,
  15727088690, 15814570288, 15901330192, 15987368527, 16072685425, 16157281025, 16241155470, 16324308912, 16406741506, 16488453413,
  16569444799, 16649715834, 16729266693, 16808097553, 16886208596, 16963600011, 17040272001, 17116224768, 17191458518, 17265973456,
  17339769788, 17412847720, 17485207459, 17556849209, 17627773180, 17697979580, 17767468615, 17836240488, 17904295400, 17971633549,
  18038255130, 18104160334, 18169349348, 18233822355, 18297579533, 18360621056, 18422947092, 18484557803, 18545453345, 18605633868,
  18665099518, 18723850435, 18781886749, 18839208583, 18895816050, 18951709254, 19006888291, 19061353245, 19115104191, 19168141192,
  19220464299, 19272073552, 19322968979, 19373150595, 19422618399, 19471372380, 19519412513, 19566738754, 19613351046, 19659249315,
  19704433468, 19748903398, 19792658976, 19835700058, 19878026477, 19919638047, 19960534561, 20000715790, 20040181483, 20078931364,
  20116965133, 20154282464, 20190883005, 20226766377, 20261932171, 20296379949, 20330109244, 20363119555, 20395410349, 20426981056,
  20457831069, 20487959745, 20517366398, 20546050302, 20574010686, 20601246732, 20627757575, 20653542298, 20678599930, 20702929443,
  20726529748, 20749399690, 20771538048, 20792943525, 20813614747, 20833550255, 20852748497, 20871207822, 20888926470, 20905902558,
  20922134070, 20937618836, 20952354512, 20966338544, 20979573054, 20992060210, 21003802060, 21014800491, 21025057435, 21034574788,
  21043355129, 21051399676, 21058710256, 21065288658, 21071136634, 21076255899, 21080648131, 21084314969, 21087258016, 21089478792,
  21090978824, 21091759603, 21091822582, 21091169175, 21089800758, 21087718623, 21084924071, 21081418364, 21077202727, 21072278345,
  21066646314, 21060307744, 21053263703, 21045515221, 21037063288, 21027908855, 21018052832, 21007496090, 20996239405, 20984283567,
  20971629325, 20958277386, 20944228416, 20929483039, 20914042512, 20897908608, 20881081691, 20863562197, 20845350403, 20826446540,
  20806850914, 20786563666, 20765584892, 20743915371, 20721555099, 20698504024, 20674762046, 20650329017, 20625204739, 20599388964,
  20572881526, 20545682074, 20517790204, 20489205460, 20459927471, 20429955670, 20399289435, 20367928232, 20335871323, 20303118354,
  20269668613, 20235521177, 20200675060, 20165129214, 20128882523, 20091933968, 20054282298, 20015926194, 19976864265, 19937095048,
  19896617177, 19855429035, 19813528928, 19770915079, 19727585894, 19683539565, 19638773796, 19593286621, 19547075885, 19500139164,
  19452474251, 19404078495, 19354949536, 19305084460, 19254480540, 19203134848, 19151044317, 19098205783, 19044615918, 18990271225,
  18935168088, 18879302736, 18822671240, 18765269519, 18707093273, 18648138206, 18588399628, 18527872641, 18466552127, 18404432731,
  18341508846, 18277774602, 18213223841, 18147850100, 18081646588, 18014606247, 17946721520, 17877984434, 17808386561, 17737918972,
  17666572186, 17594336115, 17521199991, 17447152315, 17372180671, 17296271651, 17219410705, 17141581937, 17062767860, 16982949033,
  16902103611, 16820206685, 16737228557, 16653774781, 16569853279, 16485450672, 16400547975, 16315153131, 16229263258, 16142969052,
  16056096212, 15968725024, 15880852477, 15792475518, 15703591051, 15614195939, 15524286999, 15433861005, 15342908783, 15251432920,
  15159430047, 15066896748, 14973829555, 14880224948, 14786073166, 14691376781, 14596132111, 14500335431, 14403982933, 14307064295,
  14209582076, 14111532312, 14012910947, 13913713873, 13813936915, 13713575830, 13612626301, 13511077014, 13408930443, 13306182049,
  13202827213, 13098861235, 12994279334, 12889164416, 12783584859, 12677359324, 12570497425, 12462978881, 12354798193, 12245965148,
  12136458658, 12026272930, 11915497080, 11804029916, 11691865257, 11578996827, 11465418188, 11351122785, 11236103940, 11120371951,
  11003902656, 10886688933, 10768723466, 10650016809, 10530543283, 10410295098, 10289282962, 10167479937, 10044935215, 9921601938,
  9797451851, 9672475948, 9546664951, 9420009364, 9292520297, 9164166839, 9034938708, 8904825364, 8773815926, 8641921706,
  8509108689, 8375365020, 8240678510, 8105070901, 7968513043, 7830939553, 7692390979, 7552840849, 7412252048, 7270650435,
  7127975850, 6984263717, 6839439641, 6693524822, 6546490469, 6398315760, 6248984784, 6098473268, 5946755735, 5793813287,
  5639622290, 5484158245, 5327397427, 5169307525, 5009884503, 4849073030, 4686841277, 4523155685, 4357980521, 4191277590,
  4023007113, 3853125534, 3681587428, 3508343456, 3333352172, 3156541712, 2977850277, 2797210840, 2614549878, 2429786702,
  2242832886, 2053589870, 1861952092, 1667788459, 1470958005, 1271298627, 1068620741, 862701825, 653270219, 439994144,
  222453135, 0]

private def eVec130 : List Nat :=
[0, 9860342, 19682559, 29466348, 39211409, 48917444, 58584160, 68211266, 77798473, 87345497,
  96852056, 106317871, 115742667, 125126171, 134468112, 143768225, 153026245, 162241912, 171414968, 180545160,
  189632234, 198675943, 207676041, 216632286, 225544437, 234412258, 243235516, 252013980, 260747422, 269435617,
  278078343, 286675383, 295226519, 303731539, 312190232, 320602392, 328967814, 337286297, 345557642, 353781654,
  361958139, 370086908, 378167774, 386200552, 394185061, 402121123, 410008561, 417847202, 425636877, 433377418,
  441068659, 448710440, 456302600, 463844983, 471337435, 478779805, 486171946, 493513709, 500804954, 508045539,
  515235326, 522374180, 529461969, 536498562, 543483831, 550417653, 557299905, 564130467, 570909221, 577636053,
  584310851, 590933505, 597503907, 604021953, 610487541, 616900569, 623260942, 629568563, 635823341, 642025184,
  648174004, 654269717, 660312238, 666301486, 672237383, 678119853, 683948821, 689724215, 695445966, 701114006,
  706728271, 712288696, 717795221, 723247788, 728646340, 733990824, 739281193, 744517401, 749699409, 754827178,
  759900677, 764919876, 769884749, 774795274, 779651433, 784453212, 789200597, 793893582, 798532161, 803116333,
  807646100, 812121467, 816542441, 820909035, 825221261, 829479138, 833682685, 837831927, 841926888, 845967597,
  849954086, 853886389, 857764544, 861588589, 865358567, 869074522, 872736503, 876344558, 879898739, 883399102,
  886845703, 890238601, 893577858, 896863537, 900095704, 903274427, 906399778, 909471826, 912490648, 915456319,
  918368917, 921228523, 924035219, 926789089, 929490218, 932138695, 934734609, 937278050, 939769112, 942207889,
  944594478, 946928976, 949211483, 951442099, 953620927, 955748071, 957823636, 959847729, 961820459, 963741935,
  965612268, 967431570, 969199955, 970917539, 972584436, 974200764, 975766642, 977282190, 978747529, 980162779,
  981528066, 982843512, 984109242, 985325384, 986492064, 987609410, 988677552, 989696619, 990666744, 991588056,
  992460690, 993284778, 994060456, 994787858, 995467121, 996098381, 996681775, 997217443, 997705522, 998146153,
  998539475, 998885630, 999184760, 999437006, 999642511, 999801419, 999913873, 999980019, 1000000000, 999973963,
  999902053, 999784417, 999621203, 999412556, 999158625, 998859559, 998515506, 998126614, 997693034, 997214914,
  996692406, 996125659, 995514825, 994860053, 994161496, 993419305, 992633632, 991804628, 990932447, 990017241,
  989059162, 988058363, 987014998, 985929220, 984801355, 983631726, 982420656, 981168462, 979875461, 978541968,
  977168293, 975754746, 974301633, 972809259, 971277925, 969707932, 968099576, 966453154, 964768957, 963047276,
  961288400, 959492615, 957660204, 955791450, 953886632, 951946026, 949969910, 947958555, 945912234, 943831214,
  941715762, 939566145, 937382624, 935165459, 932914911, 930631236, 928314689, 925965522, 923583986, 921170331,
  918724803, 916247648, 913739108, 911199427, 908628842, 906027591, 903395911, 900734036, 898042198, 895320627,
  892569552, 889789200, 886979796, 884141564, 881274725, 878379500, 875456107, 872504762, 869525681, 866519076,
  863485161, 860424144, 857336234, 854221638, 851080562, 847913208, 844719780, 841500478, 838255500, 834985044,
  831689307, 828368482, 825022764, 821652342, 818257407, 814838149, 811394753, 807927406, 804436291, 800921593,
  797383491, 793822166, 790237797, 786630561, 783000634, 779348190, 775673403, 771976444, 768257484, 764516693,
  760754238, 756970286, 753165001, 749338550, 745491093, 741622793, 737733810, 733824304, 729894431, 725944349,
  721974213, 717984177, 713974395, 709945019, 705896198, 701828083, 697740823, 693634563, 689509451, 685365632,
  681203249, 677022445, 672823362, 668606141, 664370921, 660117840, 655847036, 651558646, 647252803, 642929644,
  638589301, 634231906, 629857590, 625466483, 621058715, 616634414, 612193707, 607736721, 603263579, 598774407,
  594269329, 589748465, 585211939, 580675413, 576138887, 571602361, 567065835, 562529309, 557992783, 553456257,
  548919731, 544383205, 539846679, 535310153, 530773627, 526237101, 521700575, 517164049, 512627523, 508090997,
  503554471, 499017945, 494481419, 489944893, 485408367, 480871841, 476335315, 471798789, 467262263, 462725737,
  458189211, 453652685, 449116159, 444579633, 440043107, 435506581, 430970055, 426433529, 421897003, 417360477,
  412823951, 408287425, 403750899, 399214373, 394677847, 390141321, 385604795, 381068268, 376531741, 371995214,
  367458687, 362922160, 358385633, 353849106, 349312579, 344776052, 340239525, 335702998, 331166471, 326629944,
  322093417, 317556890, 313020363, 308483836, 303947309, 299410782, 294874255, 290337728, 285801201, 281264674,
  276728147, 272191620, 267655093, 263118566, 258582039, 254045512, 249508985, 244972458, 240435931, 235899404,
  231362877, 226826350, 222289823, 217753296, 213216769, 208680242, 204143715, 199607188, 195070661, 190534134,
  185997607, 181461080, 176924553, 172388026, 167851499, 163314972, 158778445, 154241918, 149705391, 145168864,
  140632337, 136095810, 131559283, 127022756, 122486229, 117949702, 113413175, 108876648, 104340121, 99803594,
  95267067, 90730540, 86194013, 81657486, 77120959, 72584432, 68047905, 63511378, 58974851, 54438324,
  49901797, 45365270, 40828743, 36292216, 31755689, 27219162, 22682635, 18146108, 13609581, 9073054,
  4536527, 0]

private def u130 : List Nat :=
[0, 173865346, 347010735, 519436166, 691141639, 862127155, 1032392716, 1201938326, 1370763992, 1538869720,
  1706255519, 1872921399, 2038867371, 2204093449, 2368599648, 2532385983, 2695452473, 2857799136, 3019425993, 3180333066,
  3340520378, 3499987954, 3658735819, 3816764001, 3974072527, 4130661428, 4286530733, 4441680475, 4596110686, 4749821399,
  4902812649, 5055084472, 5206636903, 5357469979, 5507583738, 5656978218, 5805653457, 5953609495, 6100846371, 6247364124,
  6393162794, 6538242422, 6682603047, 6826244709, 6969167447, 7111371301, 7252856310, 7393622512, 7533669945, 7672998646,
  7811608652, 7949499997, 8086672716, 8223126842, 8358862406, 8493879438, 8628177966, 8761758017, 8894619616, 9026762785,
  9158187544, 9288893911, 9418881900, 9548151524, 9676702793, 9804535712, 9931650284, 10058046507, 10183724377, 10308683885,
  10432925018, 10556447757, 10679252081, 10801337961, 10922705364, 11043354252, 11163284579, 11282496295, 11400989342, 11518763655,
  11635819162, 11752155782, 11867773428, 11982672003, 12096851400, 12210311503, 12323052186, 12435073312, 12546374732, 12656956284,
  12766817794, 12875959074, 12984379919, 13092080109, 13199059405, 13305317587, 13410854454, 13515669821, 13619763519, 13723135396,
  13825785315, 13927713160, 14028918826, 14129402222, 14229163272, 14328201914, 14426518099, 14524111792, 14620982971, 14717131626,
  14812557759, 14907261383, 15001242524, 15094501217, 15187037510, 15278851459, 15369943130, 15460312599, 15549959952, 15638885282,
  15727088691, 15814570289, 15901330193, 15987368528, 16072685426, 16157281026, 16241155471, 16324308913, 16406741507, 16488453414,
  16569444800, 16649715835, 16729266694, 16808097554, 16886208597, 16963600012, 17040272002, 17116224769, 17191458519, 17265973457,
  17339769789, 17412847721, 17485207460, 17556849210, 17627773181, 17697979581, 17767468616, 17836240489, 17904295401, 17971633550,
  18038255131, 18104160335, 18169349349, 18233822356, 18297579534, 18360621057, 18422947093, 18484557804, 18545453346, 18605633869,
  18665099519, 18723850436, 18781886750, 18839208584, 18895816051, 18951709255, 19006888292, 19061353246, 19115104192, 19168141193,
  19220464300, 19272073553, 19322968980, 19373150596, 19422618400, 19471372381, 19519412514, 19566738755, 19613351047, 19659249316,
  19704433469, 19748903399, 19792658977, 19835700059, 19878026478, 19919638048, 19960534562, 20000715791, 20040181484, 20078931365,
  20116965134, 20154282465, 20190883006, 20226766378, 20261932172, 20296379950, 20330109245, 20363119556, 20395410350, 20426981057,
  20457831070, 20487959746, 20517366399, 20546050303, 20574010687, 20601246733, 20627757576, 20653542299, 20678599931, 20702929444,
  20726529749, 20749399691, 20771538049, 20792943526, 20813614748, 20833550256, 20852748498, 20871207823, 20888926471, 20905902559,
  20922134071, 20937618837, 20952354513, 20966338545, 20979573055, 20992060211, 21003802061, 21014800492, 21025057436, 21034574789,
  21043355130, 21051399677, 21058710257, 21065288659, 21071136635, 21076255900, 21080648132, 21084314970, 21087258017, 21089478793,
  21090978825, 21091759604, 21091822583, 21091169176, 21089800759, 21087718624, 21084924072, 21081418365, 21077202728, 21072278346,
  21066646315, 21060307745, 21053263704, 21045515222, 21037063289, 21027908856, 21018052833, 21007496091, 20996239406, 20984283568,
  20971629326, 20958277387, 20944228417, 20929483040, 20914042513, 20897908609, 20881081692, 20863562198, 20845350404, 20826446541,
  20806850915, 20786563667, 20765584893, 20743915372, 20721555100, 20698504025, 20674762047, 20650329018, 20625204740, 20599388965,
  20572881527, 20545682075, 20517790205, 20489205461, 20459927472, 20429955671, 20399289436, 20367928233, 20335871324, 20303118355,
  20269668614, 20235521178, 20200675061, 20165129215, 20128882524, 20091933969, 20054282299, 20015926195, 19976864266, 19937095049,
  19896617178, 19855429036, 19813528929, 19770915080, 19727585895, 19683539566, 19638773797, 19593286622, 19547075886, 19500139165,
  19452474252, 19404078496, 19354949537, 19305084461, 19254480541, 19203134849, 19151044318, 19098205784, 19044615919, 18990271226,
  18935168089, 18879302737, 18822671241, 18765269520, 18707093274, 18648138207, 18588399629, 18527872642, 18466552128, 18404432732,
  18341508847, 18277774603, 18213223842, 18147850101, 18081646589, 18014606248, 17946721521, 17877984435, 17808386562, 17737918973,
  17666572187, 17594336116, 17521199992, 17447152316, 17372180672, 17296271652, 17219410706, 17141581938, 17062767861, 16982949034,
  16902103612, 16820206686, 16737228558, 16653774782, 16569853280, 16485450673, 16400547976, 16315153132, 16229263259, 16142969053,
  16056096213, 15968725025, 15880852478, 15792475519, 15703591052, 15614195940, 15524287000, 15433861006, 15342908784, 15251432921,
  15159430048, 15066896749, 14973829556, 14880224949, 14786073167, 14691376782, 14596132112, 14500335432, 14403982934, 14307064296,
  14209582077, 14111532313, 14012910948, 13913713874, 13813936916, 13713575831, 13612626302, 13511077015, 13408930444, 13306182050,
  13202827214, 13098861236, 12994279335, 12889164417, 12783584860, 12677359325, 12570497426, 12462978882, 12354798194, 12245965149,
  12136458659, 12026272931, 11915497081, 11804029917, 11691865258, 11578996828, 11465418189, 11351122786, 11236103941, 11120371952,
  11003902657, 10886688934, 10768723467, 10650016810, 10530543284, 10410295099, 10289282963, 10167479938, 10044935216, 9921601939,
  9797451852, 9672475949, 9546664952, 9420009365, 9292520298, 9164166840, 9034938709, 8904825365, 8773815927, 8641921707,
  8509108690, 8375365021, 8240678511, 8105070902, 7968513044, 7830939554, 7692390980, 7552840850, 7412252049, 7270650436,
  7127975851, 6984263718, 6839439642, 6693524823, 6546490470, 6398315761, 6248984785, 6098473269, 5946755736, 5793813288,
  5639622291, 5484158246, 5327397428, 5169307526, 5009884504, 4849073031, 4686841278, 4523155686, 4357980522, 4191277591,
  4023007114, 3853125535, 3681587429, 3508343457, 3333352173, 3156541713, 2977850278, 2797210841, 2614549879, 2429786703,
  2242832887, 2053589871, 1861952093, 1667788460, 1470958006, 1271298628, 1068620742, 862701826, 653270220, 439994145,
  222453136, 0]

private def c171_out : List Nat :=
[0, 146222140, 291838092, 436847877, 581251521, 725049053, 868240508, 1010825925, 1152805348, 1294178824,
  1434946405, 1575108146, 1714664107, 1853614350, 1991958944, 2129697958, 2266831466, 2403359545, 2539282273, 2674599736,
  2809312019, 2943419210, 3076921399, 3209818678, 3342111143, 3473798890, 3604882019, 3735360630, 3865234825, 3994504709,
  4123170386, 4251231963, 4378689548, 4505543249, 4631793176, 4757439438, 4882482147, 5006921413, 5130757348, 5253990064,
  5376619671, 5498646282, 5620070007, 5740890957, 5861109242, 5980724971, 6099738254, 6218149198, 6335957909, 6453164493,
  6569769053, 6685771692, 6801172510, 6915971609, 7030169094, 7143765067, 7256759629, 7369152877, 7480944904, 7592135801,
  7702725656, 7812714552, 7922102572, 8030889796, 8139076297, 8246662147, 8353647410, 8460032148, 8565816417, 8671000268,
  8775583747, 8879566895, 8982949748, 9085732334, 9187914678, 9289496797, 9390478702, 9490860399, 9590641887, 9689823160,
  9788404204, 9886384998, 9983765513, 10080545711, 10176725548, 10272304970, 10367283915, 10461662312, 10555440080, 10648617130,
  10741193363, 10833168670, 10924542931, 11015316017, 11105487788, 11195058091, 11284026764, 11372393631, 11460158504, 11547321182,
  11633881452, 11719839088, 11805193849, 11889945480, 11974093711, 12057638257, 12140578818, 12222915077, 12304646700, 12385773336,
  12466294616, 12546210152, 12625519538, 12704222347, 12782318132, 12859806424, 12936686733, 13012958545, 13088621322, 13163674500,
  13238117490, 13311949675, 13385170408, 13457779015, 13529774788, 13601156988, 13671924840, 13742077533, 13811614217, 13880534001,
  13948835950, 14016519083, 14083582370, 14150024727, 14215845013, 14281042024, 14345614488, 14409561059, 14472880307, 14535570707,
  14597630629, 14659058310, 14719855191, 14780022692, 14839562216, 14898475507, 14956764459, 15014430402, 15071474648, 15127898465,
  15183703129, 15238889896, 15293460006, 15347414679, 15400755091, 15453482425, 15505597847, 15557102504, 15607997525, 15658283993,
  15707962947, 15757035461, 15805502643, 15853365476, 15900624896, 15947281930, 15993337559, 16038792774, 16083648686, 16127906191,
  16171566137, 16214629383, 16257096825, 16298969283, 16340247559, 16380932434, 16421024671, 16460525013, 16499434215, 16537753012,
  16575482089, 16612622111, 16649173756, 16685137681, 16720514586, 16755305088, 16789509690, 16823128938, 16856163358, 16888614004,
  16920480904, 16951764555, 16982465434, 17012583997, 17042120679, 17071075895, 17099450038, 17127243480, 17154456538, 17181089542,
  17207142799, 17232616595, 17257511195, 17281826841, 17305563716, 17328722018, 17351301921, 17373303577, 17394727116, 17415572604,
  17435840124, 17455529734, 17474641469, 17493175339, 17511131329, 17528509401, 17545309490, 17561531466, 17577175214, 17592240594,
  17606727439, 17620635555, 17633964722, 17646715206, 17658887671, 17670481717, 17681497002, 17691933067, 17701789424, 17711065646,
  17719761184, 17727875458, 17735408414, 17742359405, 17748727752, 17754512744, 17759713635, 17764329646, 17768359964, 17771803840,
  17774660388, 17776928686, 17778607774, 17779696760, 17780194606, 17780100235, 17779412639, 17778130659, 17776253429, 17773779815,
  17770708523, 17767038215, 17762767507, 17757894966, 17752419233, 17746338777, 17739652014, 17732357308, 17724452970, 17715937386,
  17706808753, 17697065208, 17686704829, 17675725831, 17664126270, 17651903830, 17639056446, 17625581909, 17611477808, 17596741895,
  17581371585, 17565364514, 17548717897, 17531429088, 17513495290, 17494913599, 17475681035, 17455794494, 17435250739, 17414046443,
  17392178160, 17369642320, 17346435235, 17322553049, 17297991905, 17272747645, 17246815948, 17220192322, 17192872092, 17164850387,
  17136122130, 17106682020, 17076524520, 17045643836, 17014033965, 16981688518, 16948600781, 16914763686, 16880169776, 16844811164,
  16808679490, 16771765864, 16734060830, 16695554217, 16656235086, 16616091609, 16575110913, 16533278890, 16490579914, 16446996489,
  16402508720, 16357092667, 16311290544, 16265100620, 16218521155, 16171611988, 16124400365, 16076791865, 16028784685, 15980372736,
  15931558443, 15882339947, 15832715368, 15782682805, 15732235951, 15681377257, 15630104762, 15578416485, 15526310424, 15473780033,
  15420818683, 15367433416, 15313631359, 15259391901, 15204708183, 15149596752, 15094050717, 15038072617, 14981684142, 14924849516,
  14867561594, 14809822869, 14751640768, 14693003086, 14633907394, 14574351222, 14514332093, 14453847487, 14392899959, 14331486960,
  14269600736, 14207238631, 14144403232, 14081091852, 14017312410, 13953051525, 13888290209, 13823036402, 13757287219, 13691133354,
  13624400503, 13557168949, 13489435678, 13421197633, 13352451717, 13283194788, 13213423661, 13143135106, 13072319946, 13000980764,
  12929114189, 12856716800, 12783785127, 12710315646, 12636298592, 12561736533, 12486625784, 12410962616, 12334743216, 12257957259,
  12180607300, 12102689370, 12024199410, 11945133307, 11865486881, 11785255884, 11704435996, 11623015898, 11540998058, 11458377933,
  11375150899, 11291312251, 11206857202, 11121868654, 11036414978, 10950314831, 10863577819, 10776183658, 10688126841, 10599417149,
  10510033488, 10419970058, 10329315969, 10237970021, 10145926028, 10053177705, 9959718608, 9865542174, 9770641718, 9675027529,
  9578675437, 9481578312, 9383728829, 9285137534, 9185778737, 9085644639, 8984745939, 8883055689, 8780623071, 8677401216,
  8573361857, 8468495978, 8362794289, 8256247281, 8148866052, 8040619678, 7931497864, 7821490055, 7710585357, 7598795066,
  7486085152, 7372443743, 7257858634, 7142351549, 7025893319, 6908418543, 6789967749, 6670514443, 6550021490, 6428514725,
  6305933965, 6182314609, 6057582235, 5931758017, 5804813134, 5676726733, 5547482872, 5417057243, 5285424332, 5152565205,
  5018456186, 4883072732, 4746391072, 4608378847, 4469031967, 4328295044, 4186136188, 4042521775, 3897415999, 3750780588,
  3602575677, 3452757618, 3301280883, 3148096020, 2993161457, 2836405190, 2677765263, 2517174468, 2354559079, 2189838170,
  2022923040, 1853714803, 1682107507, 1507969580, 1331159461, 1151514279, 968843426, 782922948, 593479036, 400176331,
  202587204, 0]

private def c172_m0 : List Nat :=
[0, 143771396, 286948996, 429532868, 571523083, 712919717, 853722849, 993932561, 1133548938, 1272572069,
  1411002044, 1548838959, 1686082910, 1822733998, 1958792324, 2094257993, 2229131111, 2363411789, 2497100138, 2630196271,
  2762700301, 2894612345, 3025932519, 3156660943, 3286797736, 3416343019, 3545296915, 3673659546, 3801431035, 3928611506,
  4055201084, 4181199894, 4306608061, 4431425710, 4555652966, 4679289953, 4802336796, 4924793619, 5046660545, 5167937697,
  5288625196, 5408723164, 5528231720, 5647150982, 5765481068, 5883222093, 6000374171, 6116937414, 6232911932, 6348297833,
  6463095224, 6577304210, 6690924901, 6803957403, 6916401820, 7028258251, 7139526792, 7250207536, 7360300572, 7469805985,
  7578723858, 7687054270, 7794797296, 7901953006, 8008521464, 8114502729, 8219896856, 8324703894, 8428923886, 8532556870,
  8635602878, 8738061936, 8839934064, 8941219275, 9041917576, 9142028967, 9241553442, 9340490990, 9438841591, 9536605217,
  9633781833, 9730371394, 9826373849, 9921789137, 10016617188, 10110857923, 10204511254, 10297577084, 10390055304, 10481945797,
  10573248434, 10663963076, 10754089574, 10843627766, 10932577479, 11020938528, 11108710715, 11195893829, 11282487647, 11368491931,
  11453906429, 11538730876, 11622964991, 11706608478, 11789661025, 11872122303, 11953991968, 12035269657, 12115954989, 12196047566,
  12275546968, 12354452757, 12432764474, 12510481640, 12587603751, 12664130282, 12740060683, 12815394379, 12890130768, 12964269222,
  13037809083, 13110749664, 13183090247, 13254830081, 13325968380, 13396504322, 13466437046, 13535765650, 13604489190, 13672606675,
  13740117064, 13807019265, 13873312127, 13938994438, 14004064919, 14068522215, 14132364890, 14195591415, 14258200153, 14320189339,
  14381560341, 14442314508, 14502453172, 14561977647, 14620889586, 14679190792, 14736882509, 14793965962, 14850442335, 14906312817,
  14961578582, 15016240784, 15070300560, 15123759004, 15176617218, 15228876285, 15280537272, 15331601227, 15382069154, 15431942013,
  15481220799, 15529906542, 15578000148, 15625502476, 15672414477, 15718737056, 15764471129, 15809617731, 15854177683, 15898151761,
  15941540750, 15984345475, 16026566683, 16068205104, 16109261449, 16149736411, 16189630663, 16228944890, 16267679759, 16305835886,
  16343413870, 16380414320, 16416837826, 16452685022, 16487956459, 16522652574, 16556773850, 16590320749, 16623294257, 16655694341,
  16687521436, 16718775957, 16749458297, 16779568831, 16809107912, 16838075873, 16866473026, 16894299627, 16921555948, 16948242238,
  16974358725, 16999905615, 17024883093, 17049291286, 17073130336, 17096400361, 17119101458, 17141233700, 17162797101, 17183791689,
  17204217469, 17224074422, 17243362506, 17262081654, 17280231775, 17297812754, 17314824410, 17331266578, 17347139067, 17362441661,
  17377174117, 17391336166, 17404928023, 17417950299, 17430402546, 17442284376, 17453595285, 17464334739, 17474502265, 17484097270,
  17493119130, 17501567744, 17509442422, 17516742442, 17523467050, 17529615459, 17535186849, 17540180365, 17544595218, 17548430481,
  17551685192, 17554358353, 17556449032, 17557956153, 17558878602, 17559215332, 17558965147, 17558127142, 17556700147, 17554682833,
  17552073827, 17548871710, 17545075015, 17540682350, 17535692149, 17530102796, 17523912624, 17517119911, 17509723012, 17501720093,
  17493109261, 17483888564, 17474056188, 17463610159, 17452548134, 17440868021, 17428567584, 17415644386, 17402096153, 17387920274,
  17373114361, 17357675605, 17341601338, 17324888739, 17307534883, 17289536768, 17270891270, 17251595133, 17231645011, 17211037439,
  17189768830, 17167835480, 17145233517, 17121959069, 17098007965, 17073375871, 17048058284, 17022050519, 16995347695, 16967944728,
  16939836310, 16911016900, 16881480699, 16851221703, 16820233522, 16788509445, 16756042407, 16722824958, 16688849218, 16654106840,
  16618588948, 16582286103, 16545188156, 16507284194, 16468562420, 16429009997, 16388612862, 16347355441, 16305220300, 16262187622,
  16218233566, 16173895145, 16129170655, 16084058364, 16038556532, 15992724998, 15946591008, 15900060140, 15853130592, 15805796276,
  15758059616, 15709918753, 15661371806, 15612416876, 15563047654, 15513266592, 15463071730, 15412461085, 15361432656, 15309979898,
  15258096181, 15205788547, 15153064123, 15099902298, 15046296213, 14992262415, 14937794013, 14882893545, 14827582702, 14771825708,
  14715615419, 14658954327, 14601849859, 14544289810, 14486271750, 14427793211, 14368851715, 14309444742, 14249574846, 14189239479,
  14128430887, 14067146414, 14005388648, 13943154900, 13880453091, 13817269838, 13753586155, 13689409980, 13624738430, 13559662197,
  13494006978, 13427853057, 13361197418, 13294037006, 13226368722, 13158189425, 13089495930, 13020285008, 12950547480, 12880285931,
  12809496989, 12738177233, 12666323192, 12593931344, 12520991922, 12447507495, 12373474379, 12298888843, 12223747076, 12148038751,
  12071766424, 11994926127, 11917513799, 11839525328, 11760956535, 11681803171, 11602060916, 11521718450, 11440778243, 11359235751,
  11277086350, 11194325335, 11110947919, 11027037003, 10942660960, 10857638445, 10771979066, 10685662537, 10598683352, 10511051292,
  10422745263, 10333759465, 10244183008, 10153914693, 10062948332, 9971277642, 9878896178, 9785797377, 9691974553, 9597437997,
  9502163538, 9406144045, 9309372194, 9211858531, 9113577367, 9014520902, 8914699834, 8814087216, 8712732231, 8610588008,
  8507626282, 8403838035, 8299213978, 8193744603, 8087441007, 7980272266, 7872228085, 7763297909, 7653470843, 7542758184,
  7431125902, 7318562125, 7205054648, 7090625195, 6975244597, 6858847453, 6741474291, 6623098618, 6503683297, 6383254165,
  6261751037, 6139209313, 6015554572, 5890807986, 5764940736, 5637931967, 5509765738, 5380417741, 5249862463, 5118080968,
  4985049581, 4850743759, 4715139732, 4578205139, 4439935891, 4300276600, 4159195377, 4016658596, 3872630453, 3727072674,
  3579945395, 3431204968, 3280805865, 3128698635, 2974841705, 2819163071, 2661600777, 2502087615, 2340549859, 2176906583,
  2011069086, 1842938481, 1672408817, 1499348523, 1323616036, 1145048486, 963455265, 778612419, 590246140, 398021067,
  201509572, 0]

private def c172_out : List Nat :=
[0, 143771115, 286948435, 429532028, 571521966, 712918324, 853721182, 993930621, 1133546727, 1272569588,
  1410999295, 1548835943, 1686079629, 1822730453, 1958788517, 2094253925, 2229126784, 2363407205, 2497095298, 2630191176,
  2762694954, 2894606746, 3025926671, 3156654847, 3286791394, 3416336433, 3545290085, 3673652474, 3801423723, 3928603956,
  4055193298, 4181191873, 4306599806, 4431417223, 4555644248, 4679281006, 4802327622, 4924784219, 5046650921, 5167927850,
  5288615128, 5408712876, 5528221214, 5647140260, 5765470132, 5883210945, 6000362812, 6116925846, 6232900156, 6348285851,
  6463083037, 6577291820, 6690912310, 6803944612, 6916388831, 7028245065, 7139513411, 7250193962, 7360286807, 7469792030,
  7578709715, 7687039941, 7794782782, 7901938308, 8008506584, 8114487669, 8219881617, 8324688478, 8428908295, 8532541106,
  8635586942, 8738045830, 8839917790, 8941202834, 9041900970, 9142012197, 9241536510, 9340473898, 9438824340, 9536587809,
  9633764269, 9730353676, 9826355978, 9921771115, 10016599017, 10110839605, 10204492791, 10297558477, 10390036555, 10481926907,
  10573229404, 10663943908, 10754070270, 10843608328, 10932557909, 11020918827, 11108690885, 11195873872, 11282467563, 11368471722,
  11453886097, 11538710422, 11622944417, 11706587785, 11789640215, 11872101379, 11953970931, 12035248508, 12115933730, 12196026198,
  12275525493, 12354431177, 12432742791, 12510459855, 12587581866, 12664108298, 12740038602, 12815372202, 12890108497, 12964246858,
  13037786628, 13110727120, 13183067615, 13254807363, 13325945577, 13396481436, 13466414078, 13535742602, 13604466064, 13672583472,
  13740093786, 13806995913, 13873288703, 13938970943, 14004041355, 14068498584, 14132341193, 14195567653, 14258176328, 14320165453,
  14381536395, 14442290504, 14502429111, 14561953530, 14620865415, 14679166569, 14736858235, 14793941639, 14850417964, 14906288400,
  14961554120, 15016216278, 15070276012, 15123734415, 15176592589, 15228851618, 15280512569, 15331576489, 15382044382, 15431917208,
  15481195963, 15529881676, 15577975253, 15625477554, 15672389529, 15718712084, 15764446134, 15809592714, 15854152646, 15898126705,
  15941515677, 15984320385, 16026541578, 16068179985, 16109236317, 16149711267, 16189605509, 16228919727, 16267654588, 16305810708,
  16343388686, 16380389131, 16416812634, 16452659828, 16487931264, 16522627380, 16556748658, 16590295559, 16623269071, 16655669160,
  16687496261, 16718750789, 16749433138, 16779543681, 16809082772, 16838050744, 16866447909, 16894274524, 16921530860, 16948217166,
  16974333670, 16999880578, 17024858075, 17049266289, 17073105360, 17096375407, 17119076527, 17141208794, 17162772221, 17183766836,
  17204192644, 17224049626, 17243337740, 17262056919, 17280207072, 17297788084, 17314799774, 17331241976, 17347114501, 17362417131,
  17377149624, 17391311712, 17404903608, 17417925924, 17430378212, 17442260084, 17453571036, 17464310534, 17474478105, 17484073156,
  17493095063, 17501543724, 17509418450, 17516718519, 17523443177, 17529591638, 17535163080, 17540156649, 17544571555, 17548406873,
  17551661640, 17554334857, 17556425593, 17557932772, 17558855279, 17559192069, 17558941944, 17558104001, 17556677068, 17554659817,
  17552050875, 17548848823, 17545052194, 17540659595, 17535669460, 17530080175, 17523890071, 17517097427, 17509700598, 17501697749,
  17493086988, 17483866363, 17474034060, 17463588105, 17452526155, 17440846117, 17428545756, 17415622634, 17402074478, 17387898677,
  17373092843, 17357654167, 17341579980, 17324867462, 17307513687, 17289515655, 17270870240, 17251574187, 17231624149, 17211016662,
  17189748139, 17167814875, 17145212999, 17121938639, 17097987623, 17073355618, 17048038121, 17022030446, 16995327713, 16967924838,
  16939816513, 16910997195, 16881461088, 16851202186, 16820214100, 16788490118, 16756023176, 16722805823, 16688830181, 16654087901,
  16618570108, 16582267362, 16545169515, 16507265653, 16468543980, 16428991659, 16388594626, 16347337307, 16305202269, 16262169695,
  16218215743, 16173877427, 16129153041, 16084040854, 16038539126, 15992707696, 15946573810, 15900043047, 15853113604, 15805779392,
  15758042836, 15709902077, 15661355235, 15612400409, 15563031292, 15513250335, 15463055577, 15412445037, 15361416713, 15309964059,
  15258080446, 15205772916, 15153048596, 15099886875, 15046280894, 14992247200, 14937778902, 14882878539, 14827567800, 14771810910,
  14715600725, 14658939737, 14601835373, 14544275428, 14486257472, 14427779037, 14368837645, 14309430776, 14249560985, 14189225722,
  14128417234, 14067132865, 14005375203, 13943141559, 13880439854, 13817256705, 13753573126, 13689397055, 13624725609, 13559649481,
  13493994367, 13427840550, 13361185015, 13294024707, 13226356527, 13158177334, 13089483943, 13020273125, 12950535701, 12880274256,
  12809485418, 12738165766, 12666311830, 12593920086, 12520980768, 12447496446, 12373463434, 12298878003, 12223736340, 12148028120,
  12071755898, 11994915705, 11917503481, 11839515114, 11760946425, 11681793165, 11602051014, 11521708653, 11440768550, 11359226162,
  11277076865, 11194315954, 11110938642, 11027027830, 10942651891, 10857629481, 10771970206, 10685653781, 10598674700, 10511042745,
  10422736820, 10333751126, 10244174773, 10153906562, 10062940305, 9971269719, 9878888359, 9785789662, 9691966943, 9597430491,
  9502156136, 9406136747, 9309365000, 9211851441, 9113570381, 9014514020, 8914693057, 8814080544, 8712725663, 8610581545,
  8507619923, 8403831780, 8299207827, 8193738556, 8087435064, 7980266427, 7872222350, 7763292278, 7653465317, 7542752763,
  7431120586, 7318556914, 7205049541, 7090620192, 6975239698, 6858842658, 6741469600, 6623094031, 6503678814, 6383249786,
  6261746763, 6139205144, 6015550507, 5890804026, 5764936880, 5637928216, 5509762091, 5380414198, 5249859024, 5118077633,
  4985046350, 4850740633, 4715136710, 4578202221, 4439933077, 4300273891, 4159192772, 4016656096, 3872628057, 3727070383,
  3579943208, 3431202885, 3280803886, 3128696760, 2974839934, 2819161404, 2661599214, 2502086156, 2340548504, 2176905332,
  2011067939, 1842937438, 1672407879, 1499347689, 1323615306, 1145047861, 963454744, 778612003, 590245828, 398020859,
  201509468, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 481 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 351 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 89252133 89944010 1000000 tailC_130_1024 351 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 218222685548 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    218222685548 * 691877 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 481, (runPrimalTours 481 130 1024 80 (gsInitList180 481)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 481) (b := 130) (epsP := 1024) (s_sub_b := 351) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 89252133) (bp := 89944010) (p := 691877) (q := 1000000)
    (D := 1000000000) (A := 218222685548) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 481 171 44000 5 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 310) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 481 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 309) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 481 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 309) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 481 172 44000 22 c171_out = c172_out := by
  have ha0 : runPrimalTours 481 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 481 172 44000 22 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 481 172 44000 t c171_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 481 172 44000 14 8 c171_out).trans
        ((congrArg (runPrimalTours 481 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 481 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 481 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 143771113 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 481 W14_D_FIN W14_EPS_172 (runCone 481 w14OuterCone c172_out) = 143771113 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 143771113 D24 (725818 * 725818) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 481 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 481 481 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 481 481 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 481, (gsSchedUQ24_180 481 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 481 w14OuterStages = (runPrimalTours 481 172 W14_EPS_172 22 (runPrimalTours 481 171 W14_EPS_172 5 (runPrimalTours 481 130 W14_EPS_PRE 80 (gsInitList180 481)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 481 w14OuterStages = (runPrimalTours 481 172 44000 22 (runPrimalTours 481 171 44000 5 (runPrimalTours 481 130 1024 80 (gsInitList180 481)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 481, (runPrimalTours 481 171 44000 5 (runPrimalTours 481 130 1024 80 (gsInitList180 481))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 481 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 481) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 481) (le_refl 481)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 481) (le_refl 481)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 143771113 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 481 W14_D_FIN W14_EPS_172
            (runCone 481 w14OuterCone (gsSchedUQ24_180 481 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 481 W14_D_FIN W14_EPS_172 (runCone 481 w14OuterCone c172_out) := hmono_n
      _ = 143771113 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((143771113 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((725818 * 725818 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
