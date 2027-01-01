import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 411` Hermite Multiplier (`gamma = 396343 / 10000 = 39.634300`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x18` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `123470048` (`gamma_exact = 39.634271 <= 39.634300`).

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
def W14_GAMMA_NUM : Nat := 396343
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 18 W14_EPS_172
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
[0, 1035614080, 2066176384, 3091686912, 4112145664, 5127552640, 6137907840, 7143211264, 8143462912, 9138662784,
  10128810880, 11113907200, 12093951744, 13068944512, 14038885504, 15003774720, 15963612160, 16918397824, 17868131712, 18812813824,
  19752444160, 20687022720, 21616549504, 22541024512, 23460447744, 24374819200, 25284138880, 26188406784, 27087622912, 27981787264,
  28870899840, 29754960640, 30633969664, 31507926912, 32376832384, 33240686080, 34099488000, 34953238144, 35801936512, 36645583104,
  37484177920, 38317720960, 39146212224, 39969651712, 40788039424, 41601375360, 42409659520, 43212891904, 44011072512, 44804201344,
  45592278400, 46375303680, 47153277184, 47926198912, 48694068864, 49456887040, 50214653440, 50967368064, 51715030912, 52457641984,
  53195201280, 53927708800, 54655164544, 55377568512, 56094920704, 56807221120, 57514469760, 58216666624, 58913811712, 59605905024,
  60292946560, 60974936320, 61651874304, 62323760512, 62990594944, 63652377600, 64309108480, 64960787584, 65607414912, 66248990464,
  66885514240, 67516986240, 68143406464, 68764774912, 69381091584, 69992356480, 70598569600, 71199730944, 71795840512, 72386898304,
  72972904320, 73553858560, 74129761024, 74700611712, 75266410624, 75827157760, 76382853120, 76933496704, 77479088512, 78019628544,
  78555116800, 79085553280, 79610937984, 80131270912, 80646552064, 81156781440, 81661959040, 82162084864, 82657158912, 83147181184,
  83632151680, 84112070400, 84586937344, 85056752512, 85521515904, 85981227520, 86435887360, 86885495424, 87330051712, 87769556224,
  88204008960, 88633409920, 89057759104, 89477056512, 89891302144, 90300496000, 90704638080, 91103728384, 91497766912, 91886753664,
  92270688640, 92649571840, 93023403264, 93392182912, 93755910784, 94114586880, 94468211200, 94816783744, 95160304512, 95498773504,
  95832190720, 96160556160, 96483869824, 96802131712, 97115341824, 97423500160, 97726606720, 98024661504, 98317664512, 98605615744,
  98888515200, 99166362880, 99439158784, 99706902912, 99969595264, 100227235840, 100479824640, 100727361664, 100969846912, 101207280384,
  101439662080, 101666992000, 101889270144, 102106496512, 102318671104, 102525793920, 102727864960, 102924884224, 103116851712, 103303767424,
  103485631360, 103662443520, 103834203904, 104000912512, 104162569344, 104319174400, 104470727680, 104617229184, 104758678912, 104895076864,
  105026423040, 105152717440, 105273960064, 105390150912, 105501289984, 105607377280, 105708412800, 105804396544, 105895328512, 105981208704,
  106062037120, 106137813760, 106208538624, 106274211712, 106334833024, 106390402560, 106440920320, 106486386304, 106526800512, 106562162944,
  106592473600, 106617732480, 106637939584, 106653094912, 106663198464, 106668250240, 106668250240, 106663198464, 106653094912, 106637939584,
  106617732480, 106592473600, 106562162944, 106526800512, 106486386304, 106440920320, 106390402560, 106334833024, 106274211712, 106208538624,
  106137813760, 106062037120, 105981208704, 105895328512, 105804396544, 105708412800, 105607377280, 105501289984, 105390150912, 105273960064,
  105152717440, 105026423040, 104895076864, 104758678912, 104617229184, 104470727680, 104319174400, 104162569344, 104000912512, 103834203904,
  103662443520, 103485631360, 103303767424, 103116851712, 102924884224, 102727864960, 102525793920, 102318671104, 102106496512, 101889270144,
  101666992000, 101439662080, 101207280384, 100969846912, 100727361664, 100479824640, 100227235840, 99969595264, 99706902912, 99439158784,
  99166362880, 98888515200, 98605615744, 98317664512, 98024661504, 97726606720, 97423500160, 97115341824, 96802131712, 96483869824,
  96160556160, 95832190720, 95498773504, 95160304512, 94816783744, 94468211200, 94114586880, 93755910784, 93392182912, 93023403264,
  92649571840, 92270688640, 91886753664, 91497766912, 91103728384, 90704638080, 90300496000, 89891302144, 89477056512, 89057759104,
  88633409920, 88204008960, 87769556224, 87330051712, 86885495424, 86435887360, 85981227520, 85521515904, 85056752512, 84586937344,
  84112070400, 83632151680, 83147181184, 82657158912, 82162084864, 81661959040, 81156781440, 80646552064, 80131270912, 79610937984,
  79085553280, 78555116800, 78019628544, 77479088512, 76933496704, 76382853120, 75827157760, 75266410624, 74700611712, 74129761024,
  73553858560, 72972904320, 72386898304, 71795840512, 71199730944, 70598569600, 69992356480, 69381091584, 68764774912, 68143406464,
  67516986240, 66885514240, 66248990464, 65607414912, 64960787584, 64309108480, 63652377600, 62990594944, 62323760512, 61651874304,
  60974936320, 60292946560, 59605905024, 58913811712, 58216666624, 57514469760, 56807221120, 56094920704, 55377568512, 54655164544,
  53927708800, 53195201280, 52457641984, 51715030912, 50967368064, 50214653440, 49456887040, 48694068864, 47926198912, 47153277184,
  46375303680, 45592278400, 44804201344, 44011072512, 43212891904, 42409659520, 41601375360, 40788039424, 39969651712, 39146212224,
  38317720960, 37484177920, 36645583104, 35801936512, 34953238144, 34099488000, 33240686080, 32376832384, 31507926912, 30633969664,
  29754960640, 28870899840, 27981787264, 27087622912, 26188406784, 25284138880, 24374819200, 23460447744, 22541024512, 21616549504,
  20687022720, 19752444160, 18812813824, 17868131712, 16918397824, 15963612160, 15003774720, 14038885504, 13068944512, 12093951744,
  11113907200, 10128810880, 9138662784, 8143462912, 7143211264, 6137907840, 5127552640, 4112145664, 3091686912, 2066176384,
  1035614080, 0]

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
[0, 148906985, 297095554, 444565680, 591317329, 737350462, 882665035, 1027260997, 1171138290, 1314296849,
  1456736601, 1598457467, 1739459359, 1879742179, 2019305822, 2158150171, 2296275100, 2433680472, 2570366138, 2706331936,
  2841577692, 2976103217, 3109908308, 3242992744, 3375356286, 3506998714, 3637919827, 3768119440, 3897597384, 4026353507,
  4154387672, 4281699763, 4408289675, 4534157317, 4659302613, 4783725501, 4907425932, 5030403871, 5152659296, 5274192197,
  5395002575, 5515090445, 5634455832, 5753098771, 5871019309, 5988217503, 6104693420, 6220447135, 6335478733, 6449788308,
  6563375963, 6676241806, 6788385956, 6899808537, 7010509681, 7120489526, 7229748217, 7338285905, 7446102745, 7553198898,
  7659574530, 7765229811, 7870164915, 7974380021, 8077875310, 8180650971, 8282707207, 8384044220, 8484662216, 8584561400,
  8683741978, 8782204156, 8879948140, 8976974136, 9073282353, 9168872999, 9263746280, 9357902399, 9451341557, 9544063952,
  9636069778, 9727359227, 9817932487, 9907789740, 9996931164, 10085356933, 10173067215, 10260062172, 10346341960, 10431906729,
  10516756625, 10600891787, 10684312347, 10767018427, 10849010140, 10930287590, 11010850873, 11090700073, 11169835265, 11248256512,
  11325963865, 11402957364, 11479237037, 11554802898, 11629654948, 11703793175, 11777217554, 11849928041, 11921924579, 11993207093,
  12063775492, 12133629667, 12202769491, 12271194819, 12338905484, 12405901300, 12472182060, 12537747535, 12602597474, 12666731601,
  12730149615, 12792851192, 12854835979, 12916103596, 12976653636, 13036485660, 13095599201, 13153993758, 13211668797, 13268623749,
  13324858008, 13380370930, 13435161829, 13489229979, 13542574608, 13595194900, 13647089989, 13698258958, 13748700836, 13798414595,
  13847399145, 13895653333, 13943175936, 13989965659, 14036021127, 14081340880, 14125923368, 14169766939, 14212869832, 14255230166,
  14296845924, 14337714936, 14377834858, 14417203135, 14455821891, 14493693293, 14530819389, 14567202065, 14602843255, 14637744854,
  14671909441, 14705338234, 14738033060, 14769995708, 14801227930, 14831731441, 14861507918, 14890559002, 14918886295, 14946491316,
  14973375594, 14999540619, 15024987843, 15049718681, 15073734510, 15097036621, 15119626315, 15141504854, 15162673462, 15183133325,
  15202885540, 15221931215, 15240271420, 15257907184, 15274839497, 15291069310, 15306597533, 15321425037, 15335552598, 15348981006,
  15361711010, 15373743317, 15385078593, 15395717462, 15405661180, 15414911521, 15423468850, 15431333602, 15438506054, 15444986437,
  15450775057, 15455872055, 15460277526, 15463992251, 15467016225, 15469349396, 15470991664, 15471942881, 15472202849, 15471771320,
  15470648128, 15468832921, 15466325297, 15463124799, 15459231056, 15454643501, 15449361512, 15443384555, 15436711891, 15429343167,
  15421277672, 15412514482, 15403052611, 15392891010, 15382028565, 15370464256, 15358196832, 15345224974, 15331547291, 15317162319,
  15302068693, 15286264797, 15269748936, 15252519333, 15234574393, 15215912310, 15196530787, 15176427858, 15155601368, 15134048892,
  15111768225, 15088756714, 15065012000, 15040531170, 15015311496, 14989350049, 14962643764, 14935189475, 14906983856, 14878023409,
  14848304517, 14817823411, 14786576161, 14754558686, 14721766686, 14688195865, 14653841533, 14618698792, 14582762523, 14546027372,
  14508487733, 14470137735, 14430971219, 14390981724, 14350162458, 14308506363, 14266005882, 14222653042, 14178439415, 14133356071,
  14087393531, 14040541706, 13992789827, 13944126397, 13894538998, 13844014224, 13792537524, 13740093001, 13686663170, 13632228588,
  13576767412, 13520254732, 13462660850, 13404591319, 13346054063, 13287035702, 13227517251, 13167506652, 13107001025, 13046091065,
  12984602471, 12922615529, 12860127228, 12797134514, 12733634293, 12669623426, 12605098732, 12540056984, 12474489008, 12408397390,
  12341778763, 12274629709, 12206946762, 12138726401, 12069958865, 12000646726, 11930786302, 11860373868, 11789405616, 11717871224,
  11645773251, 11573107733, 11499870614, 11426057786, 11351665074, 11276688234, 11201122951, 11124957910, 11048195584, 10970831436,
  10892860846, 10814279114, 10735081459, 10655350787, 10575155476, 10494314187, 10412836533, 10330702235, 10247905793, 10164456994,
  10080334750, 9995533267, 9910141663, 9824058744, 9737278330, 9649794145, 9561599752, 9472688595, 9383053996, 9292706253,
  9201621204, 9109791727, 9017210506, 8923888095, 8829798815, 8734934875, 8639306984, 8542888204, 8445727728, 8347778697,
  8249012856, 8149421199, 8048994448, 7947723107, 7845618286, 7742649073, 7638805188, 7534076089, 7428450897, 7321940923,
  7214512152, 7106152729, 6996850465, 6886627102, 6775453490, 6663264246, 6550099918, 6435934034, 6320729478, 6204512111,
  6087221772, 5968893885, 5849454054, 5728923481, 5607273374, 5484482910, 5360536180, 5235408910, 5109075622, 4981517420,
  4852710669, 4722630870, 4591254297, 4458548641, 4324509864, 4189082636, 4052235129, 3913933783, 3774142865, 3632824180,
  3489937949, 3345440616, 3199286756, 3051427030, 2901819992, 2750393778, 2597086589, 2441831397, 2284554681, 2125175751,
  1963606181, 1799747411, 1633493879, 1464714491, 1293268283, 1118993151, 941699511, 761164841, 577117481, 389225652,
  197068889, 0]

private def eVec130 : List Nat :=
[0, 12327904, 24589987, 36785801, 48914904, 60976863, 72971245, 84897628, 96755593, 108544727,
  120264623, 131914881, 143495103, 155004899, 166443886, 177811684, 189107919, 200332223, 211484233, 222563592,
  233569949, 244502955, 255362271, 266147560, 276858492, 287494745, 298056008, 308541977, 318952360, 329286872,
  339545236, 349727187, 359832465, 369860821, 379812014, 389685809, 399481982, 409200316, 418840602, 428402639,
  437886232, 447291196, 456617353, 465864531, 475032567, 484121304, 493130593, 502060290, 510910261, 519680377,
  528370516, 536980561, 545510405, 553959945, 562329083, 570617731, 578825804, 586953225, 594999922, 602965828,
  610850884, 618655035, 626378232, 634020432, 641581597, 649061695, 656460698, 663778584, 671015337, 678170945,
  685245400, 692238702, 699150852, 705981860, 712731736, 719400498, 725988168, 732494772, 738920339, 745264905,
  751528509, 757711194, 763813007, 769833999, 775774226, 781633748, 787412626, 793110929, 798728727, 804266095,
  809723109, 815099853, 820396410, 825612870, 830749325, 835805869, 840782601, 845679623, 850497039, 855234958,
  859893491, 864472751, 868972855, 873393924, 877736080, 881999449, 886184158, 890290339, 894318125, 898267652,
  902139059, 905932487, 909648079, 913285983, 916846346, 920329318, 923735053, 927063706, 930315435, 933490398,
  936588758, 939610678, 942556324, 945425863, 948219465, 950937302, 953579547, 956146375, 958637963, 961054489,
  963396135, 965663082, 967855513, 969973614, 972017573, 973987576, 975883815, 977706480, 979455764, 981131861,
  982734967, 984265279, 985722993, 987108311, 988421432, 989662559, 990831893, 991929640, 992956004, 993911192,
  994795410, 995608868, 996351775, 997024340, 997627106, 998160608, 998625380, 999021950, 999350844, 999612581,
  999807678, 999936648, 1000000000, 999998238, 999931863, 999801372, 999607258, 999350012, 999030117, 998648057,
  998204309, 997699349, 997133646, 996507668, 995821880, 995076740, 994272705, 993410229, 992489761, 991511747,
  990476630, 989384848, 988236839, 987033034, 985773863, 984459751, 983091121, 981668393, 980191982, 978662302,
  977079762, 975444770, 973757727, 972019036, 970229092, 968388291, 966497024, 964555678, 962564639, 960524290,
  958435009, 956297173, 954111156, 951877327, 949596056, 947267706, 944892640, 942471218, 940003795, 937490727,
  934932363, 932329052, 929681140, 926988971, 924252884, 921473217, 918650306, 915784484, 912876079, 909925421,
  906932834, 903898640, 900823159, 897706710, 894549607, 891352162, 888114688, 884837490, 881520875, 878165146,
  874770604, 871337548, 867866273, 864357074, 860810242, 857226067, 853604836, 849946835, 846252345, 842521648,
  838755023, 834952745, 831115089, 827242327, 823334729, 819392563, 815416094, 811405588, 807361305, 803283506,
  799172448, 795028387, 790851577, 786642270, 782400716, 778127162, 773821856, 769485041, 765116960, 760717853,
  756287958, 751827514, 747336754, 742815912, 738265219, 733684905, 729075198, 724436324, 719768507, 715071970,
  710346933, 705593617, 700812238, 696003012, 691166155, 686301877, 681410390, 676491904, 671546626, 666574762,
  661576517, 656552093, 651501693, 646451293, 641400893, 636350493, 631300093, 626249693, 621199293, 616148893,
  611098493, 606048093, 600997693, 595947293, 590896893, 585846493, 580796093, 575745693, 570695293, 565644893,
  560594493, 555544093, 550493693, 545443293, 540392893, 535342493, 530292093, 525241693, 520191293, 515140893,
  510090493, 505040093, 499989693, 494939293, 489888893, 484838493, 479788093, 474737693, 469687293, 464636892,
  459586491, 454536090, 449485689, 444435288, 439384887, 434334486, 429284085, 424233684, 419183283, 414132882,
  409082481, 404032080, 398981679, 393931278, 388880877, 383830476, 378780075, 373729674, 368679273, 363628872,
  358578471, 353528070, 348477669, 343427268, 338376867, 333326466, 328276065, 323225664, 318175263, 313124862,
  308074461, 303024060, 297973659, 292923258, 287872857, 282822456, 277772055, 272721654, 267671253, 262620852,
  257570451, 252520050, 247469649, 242419248, 237368847, 232318446, 227268045, 222217644, 217167243, 212116842,
  207066441, 202016040, 196965639, 191915238, 186864837, 181814436, 176764035, 171713634, 166663233, 161612832,
  156562431, 151512030, 146461629, 141411228, 136360827, 131310426, 126260025, 121209624, 116159223, 111108822,
  106058421, 101008020, 95957619, 90907218, 85856817, 80806416, 75756015, 70705614, 65655213, 60604812,
  55554411, 50504010, 45453609, 40403208, 35352807, 30302406, 25252005, 20201604, 15151203, 10100802,
  5050401, 0]

private def u130 : List Nat :=
[0, 148906986, 297095555, 444565681, 591317330, 737350463, 882665036, 1027260998, 1171138291, 1314296850,
  1456736602, 1598457468, 1739459360, 1879742180, 2019305823, 2158150172, 2296275101, 2433680473, 2570366139, 2706331937,
  2841577693, 2976103218, 3109908309, 3242992745, 3375356287, 3506998715, 3637919828, 3768119441, 3897597385, 4026353508,
  4154387673, 4281699764, 4408289676, 4534157318, 4659302614, 4783725502, 4907425933, 5030403872, 5152659297, 5274192198,
  5395002576, 5515090446, 5634455833, 5753098772, 5871019310, 5988217504, 6104693421, 6220447136, 6335478734, 6449788309,
  6563375964, 6676241807, 6788385957, 6899808538, 7010509682, 7120489527, 7229748218, 7338285906, 7446102746, 7553198899,
  7659574531, 7765229812, 7870164916, 7974380022, 8077875311, 8180650972, 8282707208, 8384044221, 8484662217, 8584561401,
  8683741979, 8782204157, 8879948141, 8976974137, 9073282354, 9168873000, 9263746281, 9357902400, 9451341558, 9544063953,
  9636069779, 9727359228, 9817932488, 9907789741, 9996931165, 10085356934, 10173067216, 10260062173, 10346341961, 10431906730,
  10516756626, 10600891788, 10684312348, 10767018428, 10849010141, 10930287591, 11010850874, 11090700074, 11169835266, 11248256513,
  11325963866, 11402957365, 11479237038, 11554802899, 11629654949, 11703793176, 11777217555, 11849928042, 11921924580, 11993207094,
  12063775493, 12133629668, 12202769492, 12271194820, 12338905485, 12405901301, 12472182061, 12537747536, 12602597475, 12666731602,
  12730149616, 12792851193, 12854835980, 12916103597, 12976653637, 13036485661, 13095599202, 13153993759, 13211668798, 13268623750,
  13324858009, 13380370931, 13435161830, 13489229980, 13542574609, 13595194901, 13647089990, 13698258959, 13748700837, 13798414596,
  13847399146, 13895653334, 13943175937, 13989965660, 14036021128, 14081340881, 14125923369, 14169766940, 14212869833, 14255230167,
  14296845925, 14337714937, 14377834859, 14417203136, 14455821892, 14493693294, 14530819390, 14567202066, 14602843256, 14637744855,
  14671909442, 14705338235, 14738033061, 14769995709, 14801227931, 14831731442, 14861507919, 14890559003, 14918886296, 14946491317,
  14973375595, 14999540620, 15024987844, 15049718682, 15073734511, 15097036622, 15119626316, 15141504855, 15162673463, 15183133326,
  15202885541, 15221931216, 15240271421, 15257907185, 15274839498, 15291069311, 15306597534, 15321425038, 15335552599, 15348981007,
  15361711011, 15373743318, 15385078594, 15395717463, 15405661181, 15414911522, 15423468851, 15431333603, 15438506055, 15444986438,
  15450775058, 15455872056, 15460277527, 15463992252, 15467016226, 15469349397, 15470991665, 15471942882, 15472202850, 15471771321,
  15470648129, 15468832922, 15466325298, 15463124800, 15459231057, 15454643502, 15449361513, 15443384556, 15436711892, 15429343168,
  15421277673, 15412514483, 15403052612, 15392891011, 15382028566, 15370464257, 15358196833, 15345224975, 15331547292, 15317162320,
  15302068694, 15286264798, 15269748937, 15252519334, 15234574394, 15215912311, 15196530788, 15176427859, 15155601369, 15134048893,
  15111768226, 15088756715, 15065012001, 15040531171, 15015311497, 14989350050, 14962643765, 14935189476, 14906983857, 14878023410,
  14848304518, 14817823412, 14786576162, 14754558687, 14721766687, 14688195866, 14653841534, 14618698793, 14582762524, 14546027373,
  14508487734, 14470137736, 14430971220, 14390981725, 14350162459, 14308506364, 14266005883, 14222653043, 14178439416, 14133356072,
  14087393532, 14040541707, 13992789828, 13944126398, 13894538999, 13844014225, 13792537525, 13740093002, 13686663171, 13632228589,
  13576767413, 13520254733, 13462660851, 13404591320, 13346054064, 13287035703, 13227517252, 13167506653, 13107001026, 13046091066,
  12984602472, 12922615530, 12860127229, 12797134515, 12733634294, 12669623427, 12605098733, 12540056985, 12474489009, 12408397391,
  12341778764, 12274629710, 12206946763, 12138726402, 12069958866, 12000646727, 11930786303, 11860373869, 11789405617, 11717871225,
  11645773252, 11573107734, 11499870615, 11426057787, 11351665075, 11276688235, 11201122952, 11124957911, 11048195585, 10970831437,
  10892860847, 10814279115, 10735081460, 10655350788, 10575155477, 10494314188, 10412836534, 10330702236, 10247905794, 10164456995,
  10080334751, 9995533268, 9910141664, 9824058745, 9737278331, 9649794146, 9561599753, 9472688596, 9383053997, 9292706254,
  9201621205, 9109791728, 9017210507, 8923888096, 8829798816, 8734934876, 8639306985, 8542888205, 8445727729, 8347778698,
  8249012857, 8149421200, 8048994449, 7947723108, 7845618287, 7742649074, 7638805189, 7534076090, 7428450898, 7321940924,
  7214512153, 7106152730, 6996850466, 6886627103, 6775453491, 6663264247, 6550099919, 6435934035, 6320729479, 6204512112,
  6087221773, 5968893886, 5849454055, 5728923482, 5607273375, 5484482911, 5360536181, 5235408911, 5109075623, 4981517421,
  4852710670, 4722630871, 4591254298, 4458548642, 4324509865, 4189082637, 4052235130, 3913933784, 3774142866, 3632824181,
  3489937950, 3345440617, 3199286757, 3051427031, 2901819993, 2750393779, 2597086590, 2441831398, 2284554682, 2125175752,
  1963606182, 1799747412, 1633493880, 1464714492, 1293268284, 1118993152, 941699512, 761164842, 577117482, 389225653,
  197068890, 0]

private def c172_m0 : List Nat :=
[0, 123470185, 246353441, 368649780, 490359210, 611481731, 732017337, 851966016, 971327748, 1090102506,
  1208290254, 1325890949, 1442904538, 1559330961, 1675170147, 1790422018, 1905086486, 2019163453, 2132652811, 2245554442,
  2357868218, 2469594000, 2580731638, 2691280971, 2801241826, 2910614018, 3019397348, 3127591606, 3235196567, 3342211995,
  3448637638, 3554473231, 3659718492, 3764373125, 3868436819, 3971909245, 4074790059, 4177078897, 4278775379, 4379879106,
  4480389659, 4580306600, 4679629469, 4778357787, 4876491051, 4974028736, 5070970291, 5167315142, 5263062687, 5358212297,
  5452763314, 5546715052, 5640066793, 5732817785, 5824967243, 5916514344, 6007458228, 6097797993, 6187532694, 6276661340,
  6365182891, 6453096254, 6540400279, 6627093754, 6713175399, 6798643860, 6883497700, 6967735390, 7051355294, 7134355647,
  7216737816, 7298503151, 7379652983, 7460188626, 7540111734, 7619424110, 7698126997, 7776221621, 7853709164, 7930590818,
  8006867754, 8082541128, 8157612077, 8232081694, 8305951081, 8379221323, 8451893485, 8523968615, 8595447718, 8666331753,
  8736621715, 8806318635, 8875423418, 8943936923, 9011860102, 9079193860, 9145939112, 9212096893, 9277668025, 9342653284,
  9407053454, 9470869360, 9534101749, 9596751352, 9658818879, 9720305023, 9781210458, 9841535869, 9901281922, 9960449234,
  10019038402, 10077050037, 10134484729, 10191343110, 10247625733, 10303333035, 10358465498, 10413023584, 10467008280, 10520419553,
  10573257837, 10625523547, 10677217077, 10728338801, 10778889072, 10828868223, 10878276566, 10927114359, 10975381872, 11023079354,
  11070207033, 11116765116, 11162753787, 11208173174, 11253023417, 11297304636, 11341016927, 11384160364, 11426734960, 11468740743,
  11510177719, 11551045868, 11591345148, 11631075493, 11670236811, 11708828987, 11746851841, 11784305207, 11821188894, 11857502686,
  11893246341, 11928419589, 11963022646, 11997056121, 12030519568, 12063412599, 12095734709, 12127485364, 12158664092, 12189270299,
  12219303361, 12248763177, 12277649057, 12305960280, 12333696091, 12360855704, 12387438298, 12413443018, 12438869075, 12463715543,
  12487981459, 12511665825, 12534767709, 12557286036, 12579219691, 12600567627, 12621328648, 12641501850, 12661086062, 12680079956,
  12698482158, 12716291249, 12733505763, 12750124306, 12766145313, 12781567169, 12796388206, 12810606702, 12824221012, 12837229302,
  12849629680, 12861420194, 12872599028, 12883164210, 12893113397, 12902444495, 12911155270, 12919243284, 12926706263, 12933541597,
  12939746896, 12945319353, 12950256299, 12954554913, 12958212270, 12961225369, 12963591085, 12965306162, 12966367254, 12966770896,
  12966513502, 12965591367, 12964000619, 12961737387, 12958797498, 12955176620, 12950870249, 12945873700, 12940182093, 12933790343,
  12926693143, 12918884950, 12910359967, 12901112188, 12891135225, 12880422366, 12868966547, 12856760316, 12843795795, 12830064636,
  12815557963, 12800266338, 12784179611, 12767286869, 12749576315, 12731035113, 12711649198, 12691402997, 12670279077, 12648257620,
  12625314785, 12601987585, 12578274316, 12554173246, 12529682635, 12504862322, 12479739553, 12454219906, 12428301579, 12401978484,
  12375253045, 12348123403, 12320587677, 12292643968, 12264285967, 12235516126, 12206332485, 12176733061, 12146715853, 12116274316,
  12085401819, 12054105406, 12022392203, 11990241599, 11957646735, 11924624158, 11891166977, 11857277730, 11822978108, 11788232335,
  11753033267, 11717383396, 11681290149, 11644741321, 11607734482, 11570267164, 11532336889, 11493941137, 11455082462, 11415758316,
  11375960945, 11335687693, 11294941148, 11253718621, 11212028033, 11169856001, 11127183539, 11084018585, 11040358256, 10996293244,
  10951649246, 10906506546, 10860862128, 10814712937, 10768055874, 10720887798, 10673205524, 10625005823, 10576279516, 10527029188,
  10477251466, 10426942931, 10376100111, 10324719483, 10272791282, 10220318076, 10167296180, 10113721865, 10059591319, 10004894215,
  9949633109, 9893804033, 9837402926, 9780425676, 9722868103, 9664725960, 9605994926, 9546663681, 9486734695, 9426203424,
  9365065244, 9303315450, 9240949255, 9178049560, 9114684738, 9050673444, 8986025286, 8920719978, 8854752014, 8788131175,
  8720836367, 8652861790, 8584296554, 8515039460, 8445084320, 8374424851, 8303054608, 8230967028, 8158155425, 8084630090,
  8010366851, 7935358579, 7859597949, 7783095507, 7705825564, 7627780320, 7548970473, 7469369076, 7389025312, 7307892310,
  7225941805, 7143164779, 7059551943, 6975093789, 6889801414, 6803643893, 6716610933, 6628691978, 6539876133, 6450174695,
  6359553634, 6268001078, 6175504822, 6082086590, 5987717213, 5892331290, 5795969349, 5698604897, 5600200797, 5500782886,
  5400290979, 5298760476, 5196116956, 5092381591, 4987525562, 4881528014, 4774373006, 4666036230, 4556492173, 4445721899,
  4333701733, 4220407132, 4105814326, 3989890954, 3872632927, 3753984857, 3633914855, 3512389295, 3389372373, 3264825815,
  3138709757, 3010980551, 2881592669, 2750496659, 2617650950, 2482983537, 2346432463, 2207930522, 2067403986, 1924771931,
  1779945655, 1632826271, 1483307828, 1331258755, 1176537489, 1018981160, 858399160, 694567535, 527212477, 355998625,
  180498351, 0]

private def c172_out : List Nat :=
[0, 123470051, 246353174, 368649381, 490358680, 611481070, 732016546, 851965096, 971326701, 1090101333,
  1208288956, 1325889526, 1442902991, 1559329291, 1675168356, 1790420107, 1905084455, 2019161303, 2132650543, 2245552058,
  2357865718, 2469591385, 2580728910, 2691278131, 2801238874, 2910610955, 3019394175, 3127588324, 3235193178, 3342208500,
  3448634038, 3554469526, 3659714683, 3764369214, 3868432806, 3971905132, 4074785846, 4177074586, 4278770971, 4379874601,
  4480385058, 4580301904, 4679624680, 4778352906, 4876486079, 4974023673, 5070965139, 5167309901, 5263057358, 5358206881,
  5452757813, 5546709467, 5640061124, 5732812034, 5824961410, 5916508431, 6007452235, 6097791921, 6187526544, 6276655114,
  6365176590, 6453089879, 6540393831, 6627087233, 6713168806, 6798637197, 6883490968, 6967728590, 7051348427, 7134348714,
  7216730818, 7298496089, 7379645858, 7460181439, 7540104486, 7619416801, 7698119629, 7776214194, 7853701680, 7930583277,
  8006860158, 8082533478, 8157604373, 8232073938, 8305943274, 8379213465, 8451885577, 8523960658, 8595439713, 8666323701,
  8736613617, 8806310492, 8875415230, 8943928692, 9011851828, 9079185544, 9145930755, 9212088496, 9277659589, 9342644809,
  9407044942, 9470860811, 9534093165, 9596742733, 9658810226, 9720296337, 9781201740, 9841527119, 9901273141, 9960440422,
  10019029561, 10077041167, 10134475831, 10191334185, 10247616782, 10303324059, 10358456497, 10413014559, 10466999231, 10520410481,
  10573248743, 10625514432, 10677207942, 10728329646, 10778879898, 10828859031, 10878267357, 10927105133, 10975372630, 11023070097,
  11070197762, 11116755831, 11162744489, 11208163863, 11253014095, 11297295303, 11341007584, 11384151011, 11426725598, 11468731373,
  11510168341, 11551036483, 11591335757, 11631066096, 11670227409, 11708819581, 11746842431, 11784295794, 11821179479, 11857493270,
  11893236924, 11928410172, 11963013229, 11997046705, 12030510154, 12063403187, 12095725299, 12127475958, 12158654690, 12189260901,
  12219293968, 12248753790, 12277639676, 12305950905, 12333686724, 12360846345, 12387428947, 12413433676, 12438859743, 12463706221,
  12487972148, 12511656526, 12534758422, 12557276761, 12579210429, 12600558379, 12621319414, 12641492631, 12661076858, 12680070767,
  12698472985, 12716282093, 12733496624, 12750115185, 12766136211, 12781558086, 12796379142, 12810597658, 12824211989, 12837220300,
  12849620700, 12861411235, 12872590092, 12883155297, 12893104507, 12902435629, 12911146428, 12919234466, 12926697470, 12933532829,
  12939738155, 12945310639, 12950247612, 12954546254, 12958203639, 12961216766, 12963582511, 12965297617, 12966358739, 12966762412,
  12966505049, 12965582945, 12963992229, 12961729029, 12958789173, 12955168328, 12950861991, 12945865476, 12940173903, 12933782188,
  12926685023, 12918876865, 12910351918, 12901104176, 12891127250, 12880414428, 12868958646, 12856752453, 12843787970, 12830056849,
  12815550215, 12800258629, 12784171942, 12767279240, 12749568726, 12731027565, 12711641692, 12691395533, 12670271655, 12648250240,
  12625307448, 12601980291, 12578267065, 12554166038, 12529675470, 12504855200, 12479732473, 12454212869, 12428294585, 12401971532,
  12375246136, 12348116537, 12320580854, 12292637188, 12264279230, 12235509432, 12206325834, 12176726453, 12146709288, 12116267794,
  12085395340, 12054098970, 12022385810, 11990235248, 11957640426, 11924617892, 11891160753, 11857271549, 11822971970, 11788226240,
  11753027215, 11717377387, 11681284183, 11644735398, 11607728602, 11570261326, 11532331094, 11493935385, 11455076753, 11415752650,
  11375955322, 11335682113, 11294935611, 11253713127, 11212022582, 11169850593, 11127178174, 11084013263, 11040352977, 10996288008,
  10951644053, 10906501396, 10860857021, 10814707872, 10768050852, 10720882819, 10673200588, 10625000930, 10576274666, 10527024380,
  10477246701, 10426938209, 10376095432, 10324714847, 10272786689, 10220313526, 10167291673, 10113717401, 10059586898, 10004889837,
  9949628774, 9893799741, 9837398677, 9780421470, 9722863940, 9664721840, 9605990849, 9546659647, 9486730703, 9426199474,
  9365061337, 9303311586, 9240945434, 9178045782, 9114681003, 9050669752, 8986021637, 8920716372, 8854748451, 8788127655,
  8720832890, 8652858356, 8584293163, 8515036112, 8445081015, 8374421589, 8303051389, 8230963852, 8158152292, 8084627000,
  8010363804, 7935355575, 7859594988, 7783092589, 7705822689, 7627777488, 7548967684, 7469366330, 7389022609, 7307889650,
  7225939188, 7143162205, 7059549412, 6975091301, 6889798969, 6803641491, 6716608573, 6628689661, 6539873859, 6450172464,
  6359551446, 6267998933, 6175502720, 6082084531, 5987715197, 5892329317, 5795967419, 5698603010, 5600198953, 5500781085,
  5400289221, 5298758761, 5196115283, 5092379961, 4987523975, 4881526470, 4774371505, 4666034772, 4556490758, 4445720527,
  4333700404, 4220405846, 4105813083, 3989889754, 3872631770, 3753983743, 3633913783, 3512388266, 3389371386, 3264824871,
  3138708856, 3010979693, 2881591854, 2750495887, 2617650220, 2482982850, 2346431819, 2207929921, 2067403428, 1924771416,
  1779945182, 1632825841, 1483307441, 1331258411, 1176537188, 1018980902, 858398945, 694567363, 527212348, 355998539,
  180498308, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 411 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 281 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 77549769 78150930 1000000 tailC_130_1024 281 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 166035368479 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    166035368479 * 601161 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 411, (runPrimalTours 411 130 1024 60 (gsInitList180 411)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 411) (b := 130) (epsP := 1024) (s_sub_b := 281) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 77549769) (bp := 78150930) (p := 601161) (q := 1000000)
    (D := 1000000000) (A := 166035368479) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 411 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 239) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 411 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 239) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 411 172 44000 18 u130 = c172_out := by
  have ha0 : runPrimalTours 411 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 411 172 44000 18 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 411 172 44000 t u130) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 411 172 44000 14 4 u130).trans
        ((congrArg (runPrimalTours 411 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 411 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 411 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 123470048 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 411 W14_D_FIN W14_EPS_172 (runCone 411 w14OuterCone c172_out) = 123470048 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 123470048 D24 (396343 * 396343) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 411 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 411 411 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 411 411 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 411, (gsSchedUQ24_180 411 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 411 w14OuterStages = (runPrimalTours 411 172 W14_EPS_172 18 (runPrimalTours 411 130 W14_EPS_PRE 60 (gsInitList180 411))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 411 w14OuterStages = (runPrimalTours 411 172 44000 18 (runPrimalTours 411 130 1024 60 (gsInitList180 411))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 411 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 411) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 411) (le_refl 411)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 411) (le_refl 411)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 123470048 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 411 W14_D_FIN W14_EPS_172
            (runCone 411 w14OuterCone (gsSchedUQ24_180 411 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 411 W14_D_FIN W14_EPS_172 (runCone 411 w14OuterCone c172_out) := hmono_n
      _ = 123470048 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((123470048 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((396343 * 396343 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
