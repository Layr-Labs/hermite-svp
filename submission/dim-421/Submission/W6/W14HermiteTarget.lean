import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 421` Hermite Multiplier (`gamma = 431631 / 10000 = 43.163100`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x22` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `126331910` (`gamma_exact = 43.163029 <= 43.163100`).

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
def W14_GAMMA_NUM : Nat := 431631
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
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
[0, 1060872960, 2116694144, 3167463552, 4213181184, 5253847040, 6289461120, 7320023424, 8345533952, 9365992704,
  10381399680, 11391754880, 12397058304, 13397309952, 14392509824, 15382657920, 16367754240, 17347798784, 18322791552, 19292732544,
  20257621760, 21217459200, 22172244864, 23121978752, 24066660864, 25006291200, 25940869760, 26870396544, 27794871552, 28714294784,
  29628666240, 30537985920, 31442253824, 32341469952, 33235634304, 34124746880, 35008807680, 35887816704, 36761773952, 37630679424,
  38494533120, 39353335040, 40207085184, 41055783552, 41899430144, 42738024960, 43571568000, 44400059264, 45223498752, 46041886464,
  46855222400, 47663506560, 48466738944, 49264919552, 50058048384, 50846125440, 51629150720, 52407124224, 53180045952, 53947915904,
  54710734080, 55468500480, 56221215104, 56968877952, 57711489024, 58449048320, 59181555840, 59909011584, 60631415552, 61348767744,
  62061068160, 62768316800, 63470513664, 64167658752, 64859752064, 65546793600, 66228783360, 66905721344, 67577607552, 68244441984,
  68906224640, 69562955520, 70214634624, 70861261952, 71502837504, 72139361280, 72770833280, 73397253504, 74018621952, 74634938624,
  75246203520, 75852416640, 76453577984, 77049687552, 77640745344, 78226751360, 78807705600, 79383608064, 79954458752, 80520257664,
  81081004800, 81636700160, 82187343744, 82732935552, 83273475584, 83808963840, 84339400320, 84864785024, 85385117952, 85900399104,
  86410628480, 86915806080, 87415931904, 87911005952, 88401028224, 88885998720, 89365917440, 89840784384, 90310599552, 90775362944,
  91235074560, 91689734400, 92139342464, 92583898752, 93023403264, 93457856000, 93887256960, 94311606144, 94730903552, 95145149184,
  95554343040, 95958485120, 96357575424, 96751613952, 97140600704, 97524535680, 97903418880, 98277250304, 98646029952, 99009757824,
  99368433920, 99722058240, 100070630784, 100414151552, 100752620544, 101086037760, 101414403200, 101737716864, 102055978752, 102369188864,
  102677347200, 102980453760, 103278508544, 103571511552, 103859462784, 104142362240, 104420209920, 104693005824, 104960749952, 105223442304,
  105481082880, 105733671680, 105981208704, 106223693952, 106461127424, 106693509120, 106920839040, 107143117184, 107360343552, 107572518144,
  107779640960, 107981712000, 108178731264, 108370698752, 108557614464, 108739478400, 108916290560, 109088050944, 109254759552, 109416416384,
  109573021440, 109724574720, 109871076224, 110012525952, 110148923904, 110280270080, 110406564480, 110527807104, 110643997952, 110755137024,
  110861224320, 110962259840, 111058243584, 111149175552, 111235055744, 111315884160, 111391660800, 111462385664, 111528058752, 111588680064,
  111644249600, 111694767360, 111740233344, 111780647552, 111816009984, 111846320640, 111871579520, 111891786624, 111906941952, 111917045504,
  111922097280, 111922097280, 111917045504, 111906941952, 111891786624, 111871579520, 111846320640, 111816009984, 111780647552, 111740233344,
  111694767360, 111644249600, 111588680064, 111528058752, 111462385664, 111391660800, 111315884160, 111235055744, 111149175552, 111058243584,
  110962259840, 110861224320, 110755137024, 110643997952, 110527807104, 110406564480, 110280270080, 110148923904, 110012525952, 109871076224,
  109724574720, 109573021440, 109416416384, 109254759552, 109088050944, 108916290560, 108739478400, 108557614464, 108370698752, 108178731264,
  107981712000, 107779640960, 107572518144, 107360343552, 107143117184, 106920839040, 106693509120, 106461127424, 106223693952, 105981208704,
  105733671680, 105481082880, 105223442304, 104960749952, 104693005824, 104420209920, 104142362240, 103859462784, 103571511552, 103278508544,
  102980453760, 102677347200, 102369188864, 102055978752, 101737716864, 101414403200, 101086037760, 100752620544, 100414151552, 100070630784,
  99722058240, 99368433920, 99009757824, 98646029952, 98277250304, 97903418880, 97524535680, 97140600704, 96751613952, 96357575424,
  95958485120, 95554343040, 95145149184, 94730903552, 94311606144, 93887256960, 93457856000, 93023403264, 92583898752, 92139342464,
  91689734400, 91235074560, 90775362944, 90310599552, 89840784384, 89365917440, 88885998720, 88401028224, 87911005952, 87415931904,
  86915806080, 86410628480, 85900399104, 85385117952, 84864785024, 84339400320, 83808963840, 83273475584, 82732935552, 82187343744,
  81636700160, 81081004800, 80520257664, 79954458752, 79383608064, 78807705600, 78226751360, 77640745344, 77049687552, 76453577984,
  75852416640, 75246203520, 74634938624, 74018621952, 73397253504, 72770833280, 72139361280, 71502837504, 70861261952, 70214634624,
  69562955520, 68906224640, 68244441984, 67577607552, 66905721344, 66228783360, 65546793600, 64859752064, 64167658752, 63470513664,
  62768316800, 62061068160, 61348767744, 60631415552, 59909011584, 59181555840, 58449048320, 57711489024, 56968877952, 56221215104,
  55468500480, 54710734080, 53947915904, 53180045952, 52407124224, 51629150720, 50846125440, 50058048384, 49264919552, 48466738944,
  47663506560, 46855222400, 46041886464, 45223498752, 44400059264, 43571568000, 42738024960, 41899430144, 41055783552, 40207085184,
  39353335040, 38494533120, 37630679424, 36761773952, 35887816704, 35008807680, 34124746880, 33235634304, 32341469952, 31442253824,
  30537985920, 29628666240, 28714294784, 27794871552, 26870396544, 25940869760, 25006291200, 24066660864, 23121978752, 22172244864,
  21217459200, 20257621760, 19292732544, 18322791552, 17347798784, 16367754240, 15382657920, 14392509824, 13397309952, 12397058304,
  11391754880, 10381399680, 9365992704, 8345533952, 7320023424, 6289461120, 5253847040, 4213181184, 3167463552, 2116694144,
  1060872960, 0]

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
[0, 152459781, 304201185, 455224224, 605528907, 755115241, 903983227, 1052132865, 1199564150, 1346277073,
  1492271620, 1637547774, 1782105512, 1925944807, 2069065625, 2211467927, 2353151669, 2494116800, 2634363261, 2773890988,
  2912699909, 3050789944, 3188161005, 3324812994, 3460745806, 3595959324, 3730453422, 3864227963, 3997282798, 4129617765,
  4261232690, 4392127384, 4522301644, 4651755248, 4780487959, 4908499556, 5035789838, 5162358619, 5288205732, 5413331023,
  5537734357, 5661415617, 5784374698, 5906611509, 6028125974, 6148918030, 6268987630, 6388334738, 6506959332, 6624861401,
  6742040948, 6858497987, 6974232542, 7089244650, 7203534357, 7317101720, 7429946806, 7542069690, 7653470457, 7764149201,
  7874106024, 7983341036, 8091854355, 8199646105, 8306716418, 8413065432, 8518693292, 8623600148, 8727786157, 8831251479,
  8933996280, 9036020730, 9137325003, 9237909278, 9337773735, 9436918565, 9535343969, 9633050151, 9730037316, 9826305669,
  9921855416, 10016686763, 10110799916, 10204195081, 10296872467, 10388832282, 10480074731, 10570600019, 10660408346, 10749499910,
  10837874905, 10925533523, 11012475952, 11098702374, 11184212967, 11269007905, 11353087356, 11436451482, 11519100439, 11601034377,
  11682253442, 11762757773, 11842547502, 11921622750, 11999983632, 12077630251, 12154562702, 12230781071, 12306285432, 12381075848,
  12455152370, 12528515038, 12601163880, 12673098910, 12744320129, 12814827525, 12884621072, 12953700728, 13022066434, 13089718117,
  13156655685, 13222879029, 13288388022, 13353182518, 13417262352, 13480627337, 13543277266, 13605211910, 13666431017, 13726934312,
  13786721495, 13845792241, 13904146197, 13961782983, 14018702192, 14074903385, 14130386094, 14185149820, 14239194028, 14292518149,
  14345121577, 14397003667, 14448163735, 14498601054, 14548314852, 14597304313, 14645568571, 14693106709, 14739917756, 14786000684,
  14831354403, 14875977760, 14919869532, 14963028424, 15005453061, 15047141983, 15088093640, 15128306380, 15167778442, 15206507945,
  15244492871, 15281731052, 15318220143, 15353957589, 15388945514, 15423186085, 15456681350, 15489433195, 15521443553, 15552714321,
  15583248077, 15613046039, 15642110034, 15670441851, 15698043242, 15724915922, 15751061568, 15776481821, 15801178283, 15825152473,
  15848405920, 15870940114, 15892756507, 15913856514, 15934241512, 15953912792, 15972871654, 15991119362, 16008657139, 16025486171,
  16041607555, 16057022399, 16071731772, 16085736704, 16099038186, 16111637167, 16123534559, 16134731232, 16145227962, 16155025539,
  16164124712, 16172526188, 16180230633, 16187238671, 16193551558, 16199171068, 16204097566, 16208331487, 16211873107, 16214722659,
  16216880448, 16218346615, 16219121255, 16219205148, 16218598290, 16217300629, 16215312066, 16212632451, 16209261587, 16205199227,
  16200445204, 16194999166, 16188860711, 16182029382, 16174504807, 16166286421, 16157373601, 16147765812, 16137462317, 16126462762,
  16114766435, 16102372413, 16089279711, 16075487279, 16060994003, 16045798863, 16029900608, 16013297919, 15995989405, 15977973602,
  15959249145, 15939814418, 15919667725, 15898807291, 15877231520, 15854938605, 15831926251, 15808192491, 15783735169, 15758551862,
  15732640364, 15705998022, 15678622477, 15650510816, 15621660311, 15592068033, 15561730917, 15530645797, 15498809347, 15466218068,
  15432868345, 15398756408, 15363878327, 15328230020, 15291807189, 15254605537, 15216620374, 15177846802, 15138279702, 15097913720,
  15056743249, 15014762420, 14971965073, 14928344746, 14883894648, 14838607721, 14792476409, 14745492738, 14697648279, 14648934104,
  14599340732, 14548858076, 14497475366, 14445181105, 14391962875, 14337807270, 14282699739, 14226624385, 14169563722, 14111498309,
  14052406302, 13992262790, 13931038077, 13869337715, 13807169628, 13744520435, 13681371153, 13617729723, 13553593264, 13489052472,
  13423933047, 13358315274, 13292196142, 13225572597, 13158441545, 13090799847, 13022644322, 12953971743, 12884772935, 12815050486,
  12744801028, 12674021143, 12602707364, 12530856172, 12458457804, 12385514833, 12312023578, 12237980313, 12163381230, 12088216007,
  12012487203, 11936190854, 11859322904, 11781879245, 11703855702, 11625248031, 11546051917, 11466256045, 11385862888, 11304867908,
  11223266486, 11141053923, 11058225436, 10974863932, 10891037790, 10806565670, 10721457185, 10635692056, 10549264783, 10462185153,
  10374432078, 10285999764, 10196977328, 10107263578, 10016852333, 9925737317, 9833912093, 9741370105, 9648104675, 9554126101,
  9459410221, 9363949913, 9267737860, 9170784618, 9073064507, 8974569736, 8875311014, 8775261403, 8674470096, 8572890234,
  8470493561, 8367271072, 8263213490, 8158311318, 8052575666, 7945975622, 7838500906, 7730140976, 7620884953, 7510744147,
  7399684545, 7287694291, 7174761196, 7060907002, 6946102558, 6830282482, 6713487323, 6595690607, 6476855220, 6357007021,
  6236085850, 6114127132, 5991056470, 5866895066, 5741614128, 5615192833, 5487615272, 5358857171, 5228893052, 5097704019,
  4965266437, 4831555806, 4696548402, 4560211915, 4422542307, 4283484248, 4143005909, 4001073732, 3857651983, 3712702467,
  3566185404, 3418057240, 3268272548, 3116781991, 2963544121, 2808487076, 2651549056, 2492663033, 2331755486, 2168745725,
  2003545324, 1836055722, 1666171359, 1493761140, 1318684101, 1140778138, 959853667, 775688166, 588009975, 396487315,
  200699720, 0]

private def eVec130 : List Nat :=
[0, 11904374, 23748315, 35531403, 47253226, 58913375, 70511447, 82047045, 93519776, 104929253,
  116275093, 127556921, 138774363, 149927054, 161014631, 172036739, 182993025, 193883143, 204706752, 215463516,
  226153101, 236775183, 247329438, 257815551, 268233208, 278582104, 288861935, 299072403, 309213217, 319284087,
  329284730, 339214867, 349074225, 358862533, 368579526, 378224948, 387798551, 397300093, 406729343, 416086075,
  425370073, 434581127, 443719036, 452783605, 461774647, 470691983, 479535439, 488304850, 497000057, 505620908,
  514167259, 522638969, 531035908, 539357950, 547604975, 555776870, 563873529, 571894852, 579840742, 587711112,
  595505878, 603224963, 610868297, 618435811, 625927448, 633343150, 640682868, 647946559, 655134182, 662245704,
  669281095, 676240331, 683123393, 689930266, 696660941, 703315412, 709893678, 716395744, 722821619, 729171314,
  735444847, 741642240, 747763517, 753808709, 759777850, 765670976, 771488129, 777229356, 782894705, 788484229,
  793997984, 799436032, 804798436, 810085263, 815296583, 820432473, 825493007, 830478268, 835388340, 840223308,
  844983265, 849668303, 854278517, 858814009, 863274879, 867661232, 871973177, 876210825, 880374287, 884463681,
  888479124, 892420738, 896288646, 900082975, 903803852, 907451409, 911025780, 914527098, 917955502, 921311133,
  924594131, 927804642, 930942812, 934008788, 937002721, 939924764, 942775071, 945553797, 948261101, 950897143,
  953462083, 955956086, 958379315, 960731939, 963014124, 965226041, 967367861, 969439756, 971441902, 973374475,
  975237650, 977031608, 978756527, 980412590, 981999979, 983518877, 984969471, 986351945, 987666489, 988913289,
  990092537, 991204423, 992249139, 993226878, 994137833, 994982200, 995760175, 996471954, 997117735, 997697716,
  998212098, 998661081, 999044864, 999363651, 999617941, 999808231, 999935012, 999998774, 1000000000, 999939172,
  999816768, 999633261, 999389121, 999084814, 998720804, 998297549, 997815505, 997275125, 996676857, 996021146,
  995308435, 994539162, 993713762, 992832666, 991896304, 990905099, 989859475, 988759850, 987606638, 986400253,
  985141103, 983829595, 982466130, 981051109, 979584928, 978067982, 976500659, 974883348, 973216433, 971500297,
  969735316, 967921868, 966060325, 964151057, 962194431, 960190812, 958140560, 956044036, 953901593, 951713587,
  949480366, 947202280, 944879673, 942512887, 940102264, 937648138, 935150846, 932610720, 930028088, 927403278,
  924736615, 922028420, 919279012, 916488709, 913657826, 910786674, 907875563, 904924801, 901934692, 898905540,
  895837644, 892731303, 889586813, 886404466, 883184554, 879927366, 876633189, 873302308, 869935003, 866531557,
  863092246, 859617348, 856107134, 852561878, 848981848, 845367313, 841718537, 838035783, 834319315, 830569390,
  826786266, 822970198, 819121440, 815240244, 811326858, 807381530, 803404507, 799396032, 795356347, 791285691,
  787184304, 783052421, 778890278, 774698106, 770476137, 766224601, 761943724, 757633732, 753294849, 748927298,
  744531299, 740107071, 735654831, 731174794, 726667175, 722132185, 717570034, 712980933, 708365088, 703722705,
  699053988, 694359140, 689638361, 684891852, 680119810, 675322431, 670499910, 665652441, 660780216, 655883425,
  650962257, 646016899, 641047539, 636078179, 631108819, 626139459, 621170099, 616200739, 611231379, 606262019,
  601292659, 596323299, 591353939, 586384579, 581415219, 576445859, 571476499, 566507139, 561537779, 556568419,
  551599059, 546629699, 541660339, 536690979, 531721619, 526752259, 521782899, 516813539, 511844179, 506874819,
  501905459, 496936099, 491966739, 486997378, 482028017, 477058656, 472089295, 467119934, 462150573, 457181212,
  452211851, 447242490, 442273129, 437303768, 432334407, 427365046, 422395685, 417426324, 412456963, 407487602,
  402518241, 397548880, 392579519, 387610158, 382640797, 377671436, 372702075, 367732714, 362763353, 357793992,
  352824631, 347855270, 342885909, 337916548, 332947187, 327977826, 323008465, 318039104, 313069743, 308100382,
  303131021, 298161660, 293192299, 288222938, 283253577, 278284216, 273314855, 268345494, 263376133, 258406772,
  253437411, 248468050, 243498689, 238529328, 233559967, 228590606, 223621245, 218651884, 213682523, 208713162,
  203743801, 198774440, 193805079, 188835718, 183866357, 178896996, 173927635, 168958274, 163988913, 159019552,
  154050191, 149080830, 144111469, 139142108, 134172747, 129203386, 124234025, 119264664, 114295303, 109325942,
  104356581, 99387220, 94417859, 89448498, 84479137, 79509776, 74540415, 69571054, 64601693, 59632332,
  54662971, 49693610, 44724249, 39754888, 34785527, 29816166, 24846805, 19877444, 14908083, 9938722,
  4969361, 0]

private def u130 : List Nat :=
[0, 152459782, 304201186, 455224225, 605528908, 755115242, 903983228, 1052132866, 1199564151, 1346277074,
  1492271621, 1637547775, 1782105513, 1925944808, 2069065626, 2211467928, 2353151670, 2494116801, 2634363262, 2773890989,
  2912699910, 3050789945, 3188161006, 3324812995, 3460745807, 3595959325, 3730453423, 3864227964, 3997282799, 4129617766,
  4261232691, 4392127385, 4522301645, 4651755249, 4780487960, 4908499557, 5035789839, 5162358620, 5288205733, 5413331024,
  5537734358, 5661415618, 5784374699, 5906611510, 6028125975, 6148918031, 6268987631, 6388334739, 6506959333, 6624861402,
  6742040949, 6858497988, 6974232543, 7089244651, 7203534358, 7317101721, 7429946807, 7542069691, 7653470458, 7764149202,
  7874106025, 7983341037, 8091854356, 8199646106, 8306716419, 8413065433, 8518693293, 8623600149, 8727786158, 8831251480,
  8933996281, 9036020731, 9137325004, 9237909279, 9337773736, 9436918566, 9535343970, 9633050152, 9730037317, 9826305670,
  9921855417, 10016686764, 10110799917, 10204195082, 10296872468, 10388832283, 10480074732, 10570600020, 10660408347, 10749499911,
  10837874906, 10925533524, 11012475953, 11098702375, 11184212968, 11269007906, 11353087357, 11436451483, 11519100440, 11601034378,
  11682253443, 11762757774, 11842547503, 11921622751, 11999983633, 12077630252, 12154562703, 12230781072, 12306285433, 12381075849,
  12455152371, 12528515039, 12601163881, 12673098911, 12744320130, 12814827526, 12884621073, 12953700729, 13022066435, 13089718118,
  13156655686, 13222879030, 13288388023, 13353182519, 13417262353, 13480627338, 13543277267, 13605211911, 13666431018, 13726934313,
  13786721496, 13845792242, 13904146198, 13961782984, 14018702193, 14074903386, 14130386095, 14185149821, 14239194029, 14292518150,
  14345121578, 14397003668, 14448163736, 14498601055, 14548314853, 14597304314, 14645568572, 14693106710, 14739917757, 14786000685,
  14831354404, 14875977761, 14919869533, 14963028425, 15005453062, 15047141984, 15088093641, 15128306381, 15167778443, 15206507946,
  15244492872, 15281731053, 15318220144, 15353957590, 15388945515, 15423186086, 15456681351, 15489433196, 15521443554, 15552714322,
  15583248078, 15613046040, 15642110035, 15670441852, 15698043243, 15724915923, 15751061569, 15776481822, 15801178284, 15825152474,
  15848405921, 15870940115, 15892756508, 15913856515, 15934241513, 15953912793, 15972871655, 15991119363, 16008657140, 16025486172,
  16041607556, 16057022400, 16071731773, 16085736705, 16099038187, 16111637168, 16123534560, 16134731233, 16145227963, 16155025540,
  16164124713, 16172526189, 16180230634, 16187238672, 16193551559, 16199171069, 16204097567, 16208331488, 16211873108, 16214722660,
  16216880449, 16218346616, 16219121256, 16219205149, 16218598291, 16217300630, 16215312067, 16212632452, 16209261588, 16205199228,
  16200445205, 16194999167, 16188860712, 16182029383, 16174504808, 16166286422, 16157373602, 16147765813, 16137462318, 16126462763,
  16114766436, 16102372414, 16089279712, 16075487280, 16060994004, 16045798864, 16029900609, 16013297920, 15995989406, 15977973603,
  15959249146, 15939814419, 15919667726, 15898807292, 15877231521, 15854938606, 15831926252, 15808192492, 15783735170, 15758551863,
  15732640365, 15705998023, 15678622478, 15650510817, 15621660312, 15592068034, 15561730918, 15530645798, 15498809348, 15466218069,
  15432868346, 15398756409, 15363878328, 15328230021, 15291807190, 15254605538, 15216620375, 15177846803, 15138279703, 15097913721,
  15056743250, 15014762421, 14971965074, 14928344747, 14883894649, 14838607722, 14792476410, 14745492739, 14697648280, 14648934105,
  14599340733, 14548858077, 14497475367, 14445181106, 14391962876, 14337807271, 14282699740, 14226624386, 14169563723, 14111498310,
  14052406303, 13992262791, 13931038078, 13869337716, 13807169629, 13744520436, 13681371154, 13617729724, 13553593265, 13489052473,
  13423933048, 13358315275, 13292196143, 13225572598, 13158441546, 13090799848, 13022644323, 12953971744, 12884772936, 12815050487,
  12744801029, 12674021144, 12602707365, 12530856173, 12458457805, 12385514834, 12312023579, 12237980314, 12163381231, 12088216008,
  12012487204, 11936190855, 11859322905, 11781879246, 11703855703, 11625248032, 11546051918, 11466256046, 11385862889, 11304867909,
  11223266487, 11141053924, 11058225437, 10974863933, 10891037791, 10806565671, 10721457186, 10635692057, 10549264784, 10462185154,
  10374432079, 10285999765, 10196977329, 10107263579, 10016852334, 9925737318, 9833912094, 9741370106, 9648104676, 9554126102,
  9459410222, 9363949914, 9267737861, 9170784619, 9073064508, 8974569737, 8875311015, 8775261404, 8674470097, 8572890235,
  8470493562, 8367271073, 8263213491, 8158311319, 8052575667, 7945975623, 7838500907, 7730140977, 7620884954, 7510744148,
  7399684546, 7287694292, 7174761197, 7060907003, 6946102559, 6830282483, 6713487324, 6595690608, 6476855221, 6357007022,
  6236085851, 6114127133, 5991056471, 5866895067, 5741614129, 5615192834, 5487615273, 5358857172, 5228893053, 5097704020,
  4965266438, 4831555807, 4696548403, 4560211916, 4422542308, 4283484249, 4143005910, 4001073733, 3857651984, 3712702468,
  3566185405, 3418057241, 3268272549, 3116781992, 2963544122, 2808487077, 2651549057, 2492663034, 2331755487, 2168745726,
  2003545325, 1836055723, 1666171360, 1493761141, 1318684102, 1140778139, 959853668, 775688167, 588009976, 396487316,
  200699721, 0]

private def c172_m0 : List Nat :=
[0, 126332168, 252076950, 377234415, 501804628, 625787649, 749183531, 871992324, 994214071, 1115848810,
  1236896573, 1357357386, 1477231269, 1596518235, 1715218290, 1833331435, 1950857664, 2067796966, 2184149320, 2299914699,
  2415093068, 2529684382, 2643688590, 2757105630, 2869935434, 2982177922, 3093833005, 3204900587, 3315380559, 3425272803,
  3534577191, 3643293584, 3751421833, 3858961776, 3965913240, 4072276040, 4178049977, 4283234841, 4387830408, 4491836441,
  4595252688, 4698078884, 4800314747, 4901959982, 5003014277, 5103477303, 5203348716, 5302628153, 5401315233, 5499409556,
  5596910705, 5693818240, 5790131704, 5885850616, 5980974473, 6075502750, 6169434896, 6262770337, 6355508471, 6447648669,
  6539190274, 6630132599, 6720474925, 6810216502, 6899356544, 6987894228, 7075828694, 7163159040, 7249884322, 7336003548,
  7421515678, 7506419619, 7590714221, 7674398272, 7757470493, 7839929529, 7921773944, 8003002208, 8083612685, 8163603610,
  8242976350, 8321732255, 8399872657, 8477398869, 8554312545, 8630615488, 8706308941, 8781394130, 8855872238, 8929744456,
  9003011956, 9075675893, 9147737404, 9219197583, 9290057531, 9360318332, 9429981053, 9499046741, 9567516401, 9635390993,
  9702671511, 9769358986, 9835454324, 9900958384, 9965872116, 10030196427, 10093932231, 10157080563, 10219642246, 10281618054,
  10343008773, 10403815227, 10464038164, 10523678314, 10582736388, 10641213078, 10699109059, 10756425015, 10813161612, 10869319467,
  10924899178, 10979901355, 11034326588, 11088175510, 11141448673, 11194146515, 11246269517, 11297818141, 11348793374, 11399195184,
  11449024005, 11498280251, 11546964316, 11595076574, 11642617379, 11689587064, 11735985940, 11781814265, 11827072309, 11871760322,
  11915878532, 11959427145, 12002406346, 12044816262, 12086657034, 12127928781, 12168631599, 12208765563, 12248330685, 12287326994,
  12325754495, 12363613169, 12400902974, 12437623842, 12473775683, 12509358382, 12544371758, 12578815646, 12612689855, 12645994168,
  12678728343, 12710892111, 12742485687, 12773509681, 12803963646, 12833847194, 12863159821, 12891900993, 12920070237, 12947666960,
  12974690538, 13001140869, 13027017263, 13052318999, 13077045324, 13101195450, 13124768556, 13147763788, 13170180356, 13192017335,
  13213273762, 13233948638, 13254041032, 13273549868, 13292474032, 13310812477, 13328564006, 13345727716, 13362302435, 13378286835,
  13393679543, 13408479140, 13422684159, 13436293207, 13449304719, 13461717079, 13473528620, 13484737620, 13495342433, 13505341226,
  13514732106, 13523513121, 13531682457, 13539238140, 13546177827, 13552499425, 13558200700, 13563279213, 13567732691, 13571558523,
  13574754321, 13577317276, 13579244720, 13580533832, 13581181686, 13581185281, 13580541493, 13579247066, 13577298653, 13574692791,
  13571425891, 13567494250, 13562893996, 13557621257, 13551671862, 13545041477, 13537725599, 13529719543, 13521018428, 13511617170,
  13501510461, 13490692759, 13479158266, 13466900978, 13453914505, 13440192135, 13425726805, 13410511063, 13394537031, 13377796360,
  13360280175, 13341979037, 13322882797, 13302980542, 13282260475, 13260709759, 13238314331, 13215058616, 13190925182, 13165894210,
  13139941860, 13113605145, 13086882361, 13059771776, 13032271650, 13004441822, 12976309538, 12947780376, 12918852534, 12889519923,
  12859784969, 12829645812, 12799100571, 12768147347, 12736779831, 12705000475, 12672807319, 12640198380, 12607171657, 12573720605,
  12539838593, 12505532665, 12470809947, 12435649827, 12400045448, 12364013356, 12327546660, 12290647898, 12253338761, 12215583473,
  12177374890, 12138715504, 12099612742, 12060054399, 12020038045, 11979561212, 11938621422, 11897216155, 11855347965, 11813014304,
  11770207418, 11726924651, 11683168591, 11638936549, 11594236446, 11549054899, 11503372922, 11457198453, 11410528609, 11363454082,
  11315800569, 11267648354, 11218994421, 11169835714, 11120169136, 11069991545, 11019299756, 10968090540, 10916354718, 10864094874,
  10811307637, 10757989587, 10704137252, 10649747109, 10594809393, 10539326672, 10483295261, 10426711431, 10369571370, 10311864751,
  10253594130, 10194755539, 10135344917, 10075358152, 10014791064, 9953639406, 9891898857, 9829558097, 9766619596, 9703078809,
  9638931114, 9574171805, 9508796095, 9442886885, 9376512548, 9309491739, 9241834066, 9173519243, 9104541764, 9034911410,
  8964607087, 8893622995, 8822048244, 8749781635, 8676816980, 8603147996, 8528768238, 8453671143, 8377850025, 8301315175,
  8224042421, 8146024634, 8067254489, 7987742532, 7907463074, 7826408315, 7744588953, 7661978041, 7578624762, 7494482245,
  7409522225, 7323735684, 7237113333, 7149645664, 7061343774, 6972176738, 6882134262, 6791205792, 6699380432, 6606669479,
  6513038903, 6418476832, 6322971061, 6226543314, 6129164422, 6030768984, 5931397528, 5831023561, 5729609946, 5627182520,
  5523681098, 5419141080, 5313488044, 5206743164, 5098877620, 4989870557, 4879706034, 4768359743, 4655806171, 4542026382,
  4426996701, 4310692585, 4193090264, 4074157377, 3953889835, 3832232250, 3709152732, 3584617657, 3458591219, 3331035146,
  3201909573, 3071170852, 2938773455, 2804667930, 2668812705, 2531135777, 2391575188, 2250063732, 2106527681, 1960886111,
  1813050320, 1662921421, 1510393463, 1355334875, 1197604094, 1037038250, 873446735, 706605595, 536241022, 362017655,
  183507866, 0]

private def c172_out : List Nat :=
[0, 126331911, 252076437, 377233648, 501803609, 625786379, 749182012, 871990558, 994212060, 1115846556,
  1236894077, 1357354650, 1477228295, 1596515024, 1715214845, 1833327757, 1950853755, 2067792828, 2184144955, 2299910109,
  2415088254, 2529679346, 2643683333, 2757100155, 2869929742, 2982172015, 3093826886, 3204894257, 3315374020, 3425266057,
  3534570239, 3643286428, 3751414475, 3858954218, 3965905484, 4072268087, 4178041830, 4283226502, 4387821878, 4491827722,
  4595243782, 4698069793, 4800305473, 4901950527, 5003004642, 5103467491, 5203338728, 5302617991, 5401304899, 5499399052,
  5596900032, 5693807401, 5790120700, 5885839449, 5980963145, 6075491262, 6169423251, 6262758536, 6355496516, 6447636562,
  6539178017, 6630120194, 6720462374, 6810203807, 6899343706, 6987881250, 7075815578, 7163145788, 7249870935, 7335990028,
  7421502027, 7506405839, 7590700314, 7674384240, 7757456337, 7839915251, 7921759546, 8002987692, 8083598053, 8163588863,
  8242961491, 8321717285, 8399857578, 8477383683, 8554297254, 8630600093, 8706293444, 8781378533, 8855856543, 8929728664,
  9002996069, 9075659913, 9147721332, 9219181421, 9290041281, 9360301996, 9429964632, 9499030237, 9567499816, 9635374328,
  9702654768, 9769342167, 9835437430, 9900941416, 9965855077, 10030179317, 10093915052, 10157063317, 10219624934, 10281600679,
  10342991336, 10403797729, 10464020607, 10523660699, 10582718717, 10641195353, 10699091280, 10756407184, 10813143730, 10869301536,
  10924881200, 10979883331, 11034308519, 11088157398, 11141430519, 11194128320, 11246251283, 11297799870, 11348775067, 11399176842,
  11449005629, 11498261843, 11546945877, 11595058106, 11642598883, 11689568541, 11735967392, 11781795693, 11827053715, 11871741707,
  11915859897, 11959408491, 12002387674, 12044797573, 12086638330, 12127910063, 12168612869, 12208746821, 12248311933, 12287308233,
  12325735726, 12363594394, 12400884193, 12437605057, 12473756896, 12509339593, 12544352968, 12578796856, 12612671066, 12645975382,
  12678709561, 12710873334, 12742466916, 12773490918, 12803944892, 12833828450, 12863141088, 12891882272, 12920051529, 12947648266,
  12974671859, 13001122206, 13026998618, 13052300373, 13077026717, 13101176863, 13124749991, 13147745246, 13170161838, 13191998841,
  13213255294, 13233930197, 13254022619, 13273531484, 13292455677, 13310794153, 13328545714, 13345709457, 13362284210, 13378268645,
  13393661389, 13408461022, 13422666079, 13436275166, 13449286717, 13461699118, 13473510700, 13484719742, 13495324599, 13505323436,
  13514714361, 13523495422, 13531664805, 13539220536, 13546160272, 13552481920, 13558183245, 13563261809, 13567715339, 13571541224,
  13574737076, 13577300086, 13579227585, 13580516753, 13581164664, 13581168318, 13580524589, 13579230222, 13577281870, 13574676069,
  13571409232, 13567477654, 13562877464, 13557604790, 13551655460, 13545025141, 13537709330, 13529703341, 13521002294, 13511601105,
  13501494466, 13490676835, 13479142414, 13466885198, 13453898798, 13440176502, 13425711246, 13410495579, 13394521623, 13377781029,
  13360264922, 13341963863, 13322867702, 13302965526, 13282245539, 13260694904, 13238299557, 13215043925, 13190910574, 13165879686,
  13139927420, 13113590790, 13086868090, 13059757589, 13032257547, 13004427803, 12976295603, 12947766526, 12918838769, 12889506243,
  12859771373, 12829632300, 12799087144, 12768134004, 12736766573, 12704987302, 12672794230, 12640185376, 12607158738, 12573707770,
  12539825843, 12505519999, 12470797365, 12435637330, 12400033035, 12364001027, 12327534415, 12290635738, 12253326685, 12215571481,
  12177362982, 12138703680, 12099601002, 12060042743, 12020026473, 11979549724, 11938610018, 11897204835, 11855336730, 11813003153,
  11770196351, 11726913668, 11683157692, 11638925735, 11594225716, 11549044254, 11503362361, 11457187977, 11410518217, 11363443775,
  11315790347, 11267638216, 11218984367, 11169825745, 11120159251, 11069981744, 11019290039, 10968080907, 10916345169, 10864085410,
  10811298258, 10757980292, 10704128042, 10649737984, 10594800352, 10539317716, 10483286390, 10426702645, 10369562668, 10311856134,
  10253585598, 10194747091, 10135336554, 10075349874, 10014782871, 9953631297, 9891890832, 9829550157, 9766611740, 9703071038,
  9638923427, 9574164202, 9508788576, 9442879450, 9376505197, 9309484473, 9241826884, 9173512145, 9104534751, 9034904482,
  8964600244, 8893616236, 8822041570, 8749775045, 8676810474, 8603141574, 8528761900, 8453664889, 8377843856, 8301309090,
  8224036421, 8146018719, 8067248659, 7987736786, 7907457412, 7826402737, 7744583460, 7661972633, 7578619438, 7494477006,
  7409517070, 7323730614, 7237108348, 7149640763, 7061338957, 6972172006, 6882129615, 6791201229, 6699375954, 6606665086,
  6513034595, 6418472609, 6322966922, 6226539259, 6129160452, 6030765098, 5931393726, 5831019843, 5729606312, 5627178970,
  5523677633, 5419137700, 5313484749, 5206739954, 5098874494, 4989867516, 4879703077, 4768356871, 4655803383, 4542023678,
  4426994082, 4310690051, 4193087814, 4074155012, 3953887554, 3832230054, 3709150621, 3584615631, 3458589278, 3331033290,
  3201907801, 3071169164, 2938771851, 2804666411, 2668811271, 2531134427, 2391573923, 2250062551, 2106526585, 1960885099,
  1813049392, 1662920577, 1510392704, 1355334200, 1197603503, 1037037744, 873446313, 706605258, 536240769, 362017486,
  183507781, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 421 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 291 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 79480641 80096770 1000000 tailC_130_1024 291 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 173095341635 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    173095341635 * 616129 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 421, (runPrimalTours 421 130 1024 60 (gsInitList180 421)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 421) (b := 130) (epsP := 1024) (s_sub_b := 291) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 79480641) (bp := 80096770) (p := 616129) (q := 1000000)
    (D := 1000000000) (A := 173095341635) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 421 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 249) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 421 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 249) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 421 172 44000 22 u130 = c172_out := by
  have ha0 : runPrimalTours 421 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 421 172 44000 22 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 421 172 44000 t u130) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 421 172 44000 14 8 u130).trans
        ((congrArg (runPrimalTours 421 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 421 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 421 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 126331910 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 421 W14_D_FIN W14_EPS_172 (runCone 421 w14OuterCone c172_out) = 126331910 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 126331910 D24 (431631 * 431631) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 421 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 421 421 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 421 421 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 421, (gsSchedUQ24_180 421 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 421 w14OuterStages = (runPrimalTours 421 172 W14_EPS_172 22 (runPrimalTours 421 130 W14_EPS_PRE 60 (gsInitList180 421))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 421 w14OuterStages = (runPrimalTours 421 172 44000 22 (runPrimalTours 421 130 1024 60 (gsInitList180 421))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 421 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 421) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 421) (le_refl 421)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 421) (le_refl 421)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 126331910 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 421 W14_D_FIN W14_EPS_172
            (runCone 421 w14OuterCone (gsSchedUQ24_180 421 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 421 W14_D_FIN W14_EPS_172 (runCone 421 w14OuterCone c172_out) := hmono_n
      _ = 126331910 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((126331910 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((431631 * 431631 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
