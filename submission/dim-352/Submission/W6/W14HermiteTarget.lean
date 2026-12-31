import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 352` Hermite Multiplier (`gamma = 23797080 / 1000000 = 23.797080`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x13` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `106352880` (`gamma_exact = 23.797078 <= 23.797080`).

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
def W14_GAMMA_NUM : Nat := 23797080
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 13 W14_EPS_172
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
[0, 886586688, 1768121600, 2644604736, 3516036096, 4382415680, 5243743488, 6100019520, 6951243776, 7797416256,
  8638536960, 9474605888, 10305623040, 11131588416, 11952502016, 12768363840, 13579173888, 14384932160, 15185638656, 15981293376,
  16771896320, 17557447488, 18337946880, 19113394496, 19883790336, 20649134400, 21409426688, 22164667200, 22914855936, 23659992896,
  24400078080, 25135111488, 25865093120, 26590022976, 27309901056, 28024727360, 28734501888, 29439224640, 30138895616, 30833514816,
  31523082240, 32207597888, 32887061760, 33561473856, 34230834176, 34895142720, 35554399488, 36208604480, 36857757696, 37501859136,
  38140908800, 38774906688, 39403852800, 40027747136, 40646589696, 41260380480, 41869119488, 42472806720, 43071442176, 43665025856,
  44253557760, 44837037888, 45415466240, 45988842816, 46557167616, 47120440640, 47678661888, 48231831360, 48779949056, 49323014976,
  49861029120, 50393991488, 50921902080, 51444760896, 51962567936, 52475323200, 52983026688, 53485678400, 53983278336, 54475826496,
  54963322880, 55445767488, 55923160320, 56395501376, 56862790656, 57325028160, 57782213888, 58234347840, 58681430016, 59123460416,
  59560439040, 59992365888, 60419240960, 60841064256, 61257835776, 61669555520, 62076223488, 62477839680, 62874404096, 63265916736,
  63652377600, 64033786688, 64410144000, 64781449536, 65147703296, 65508905280, 65865055488, 66216153920, 66562200576, 66903195456,
  67239138560, 67570029888, 67895869440, 68216657216, 68532393216, 68843077440, 69148709888, 69449290560, 69744819456, 70035296576,
  70320721920, 70601095488, 70876417280, 71146687296, 71411905536, 71672072000, 71927186688, 72177249600, 72422260736, 72662220096,
  72897127680, 73126983488, 73351787520, 73571539776, 73786240256, 73995888960, 74200485888, 74400031040, 74594524416, 74783966016,
  74968355840, 75147693888, 75321980160, 75491214656, 75655397376, 75814528320, 75968607488, 76117634880, 76261610496, 76400534336,
  76534406400, 76663226688, 76786995200, 76905711936, 77019376896, 77127990080, 77231551488, 77330061120, 77423518976, 77511925056,
  77595279360, 77673581888, 77746832640, 77815031616, 77878178816, 77936274240, 77989317888, 78037309760, 78080249856, 78118138176,
  78150974720, 78178759488, 78201492480, 78219173696, 78231803136, 78239380800, 78241906688, 78239380800, 78231803136, 78219173696,
  78201492480, 78178759488, 78150974720, 78118138176, 78080249856, 78037309760, 77989317888, 77936274240, 77878178816, 77815031616,
  77746832640, 77673581888, 77595279360, 77511925056, 77423518976, 77330061120, 77231551488, 77127990080, 77019376896, 76905711936,
  76786995200, 76663226688, 76534406400, 76400534336, 76261610496, 76117634880, 75968607488, 75814528320, 75655397376, 75491214656,
  75321980160, 75147693888, 74968355840, 74783966016, 74594524416, 74400031040, 74200485888, 73995888960, 73786240256, 73571539776,
  73351787520, 73126983488, 72897127680, 72662220096, 72422260736, 72177249600, 71927186688, 71672072000, 71411905536, 71146687296,
  70876417280, 70601095488, 70320721920, 70035296576, 69744819456, 69449290560, 69148709888, 68843077440, 68532393216, 68216657216,
  67895869440, 67570029888, 67239138560, 66903195456, 66562200576, 66216153920, 65865055488, 65508905280, 65147703296, 64781449536,
  64410144000, 64033786688, 63652377600, 63265916736, 62874404096, 62477839680, 62076223488, 61669555520, 61257835776, 60841064256,
  60419240960, 59992365888, 59560439040, 59123460416, 58681430016, 58234347840, 57782213888, 57325028160, 56862790656, 56395501376,
  55923160320, 55445767488, 54963322880, 54475826496, 53983278336, 53485678400, 52983026688, 52475323200, 51962567936, 51444760896,
  50921902080, 50393991488, 49861029120, 49323014976, 48779949056, 48231831360, 47678661888, 47120440640, 46557167616, 45988842816,
  45415466240, 44837037888, 44253557760, 43665025856, 43071442176, 42472806720, 41869119488, 41260380480, 40646589696, 40027747136,
  39403852800, 38774906688, 38140908800, 37501859136, 36857757696, 36208604480, 35554399488, 34895142720, 34230834176, 33561473856,
  32887061760, 32207597888, 31523082240, 30833514816, 30138895616, 29439224640, 28734501888, 28024727360, 27309901056, 26590022976,
  25865093120, 25135111488, 24400078080, 23659992896, 22914855936, 22164667200, 21409426688, 20649134400, 19883790336, 19113394496,
  18337946880, 17557447488, 16771896320, 15981293376, 15185638656, 14384932160, 13579173888, 12768363840, 11952502016, 11131588416,
  10305623040, 9474605888, 8638536960, 7797416256, 6951243776, 6100019520, 5243743488, 4382415680, 3516036096, 2644604736,
  1768121600, 886586688, 0]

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
[0, 127833584, 254946817, 381339873, 507012930, 631966170, 756199782, 879713969, 1002508934, 1124584881,
  1245942016, 1366580545, 1486500674, 1605702610, 1724186557, 1841952725, 1959001322, 2075332554, 2190946624, 2305843734,
  2420024081, 2533487859, 2646235260, 2758266471, 2869581675, 2980181050, 3090064770, 3199233003, 3307685911, 3415423651,
  3522446372, 3628754220, 3734347334, 3839225845, 3943389876, 4046839540, 4149574941, 4251596175, 4352903327, 4453496471,
  4553375669, 4652540973, 4750992424, 4848730049, 4945753862, 5042063863, 5137660041, 5232542371, 5326710809, 5420165298,
  5512905764, 5604932114, 5696244241, 5786842016, 5876725295, 5965893911, 6054347678, 6142086390, 6229109817, 6315417707,
  6401009785, 6485885751, 6570045279, 6653488017, 6736213586, 6818221577, 6899511552, 6980083044, 7059935552, 7139068543,
  7217481447, 7295173658, 7372144531, 7448393381, 7523919482, 7598722063, 7672800306, 7746153346, 7818780266, 7890680096,
  7961851806, 8032294308, 8102006448, 8170987003, 8239234677, 8306748096, 8373525801, 8439566240, 8504867762, 8569428607,
  8633246892, 8696320601, 8758647564, 8820225438, 8881051667, 8941128374, 9000457727, 9059041774, 9116882402, 9173981543,
  9230341093, 9285963631, 9340850376, 9395003153, 9448423752, 9501113926, 9553075388, 9604309817, 9654818852, 9704604096,
  9753667069, 9802009299, 9849632275, 9896537451, 9942726241, 9988200022, 10032960084, 10077007729, 10120344219, 10162970779,
  10204888594, 10246098761, 10286602388, 10326400544, 10365494259, 10403884523, 10441572287, 10478558462, 10514843917, 10550429430,
  10585315790, 10619503745, 10652994003, 10685787230, 10717884050, 10749285720, 10779994013, 10810009293, 10839331996, 10867962399,
  10895900734, 10923147306, 10949702256, 10975565679, 11000738355, 11025220280, 11049011402, 11072111621, 11094520789, 11116238708,
  11137265130, 11157599889, 11177242634, 11196192961, 11214450415, 11232014623, 11248885019, 11265060982, 11280541976, 11295327264,
  11309416492, 11322808948, 11335503709, 11347499790, 11358796141, 11369391648, 11379285290, 11388475818, 11396961911, 11404742179,
  11411815159, 11418179485, 11423833541, 11428775631, 11433003979, 11436516991, 11439312859, 11441389287, 11442744309, 11443375770,
  11443281246, 11442458530, 11440904971, 11438618209, 11435595331, 11431833608, 11427330113, 11422081779, 11416085442, 11409337774,
  11401835278, 11393574338, 11384551183, 11374761885, 11364202361, 11352868313, 11340755443, 11327859062, 11314174272, 11299695955,
  11284418756, 11268337068, 11251445022, 11233736458, 11215204914, 11195843599, 11175645455, 11154602926, 11132708037, 11109952361,
  11086326969, 11061822380, 11036428506, 11010134579, 10982929101, 10954799654, 10925732831, 10895714082, 10864727511, 10832755631,
  10799779001, 10765775777, 10730721048, 10694585117, 10657973538, 10620894233, 10583333823, 10545273324, 10506720677, 10467673001,
  10428220992, 10388190349, 10347661359, 10306631009, 10265096247, 10223053977, 10180501062, 10137434319, 10093850523, 10049740498,
  10005106832, 9959946156, 9914255054, 9868030058, 9821267649, 9773958064, 9726103876, 9677701404, 9628746922, 9579236621,
  9529160180, 9478520158, 9427312591, 9375533424, 9323178548, 9270243788, 9216724900, 9162617568, 9107910479, 9052606105,
  8996699908, 8940187269, 8883063488, 8825323784, 8767051063, 8708313703, 8648930366, 8588910664, 8528234318, 8466895827,
  8404904979, 8342240686, 8278897155, 8214963502, 8150338535, 8085016073, 8018989840, 7952253398, 7884800192, 7816623545,
  7747733754, 7678106656, 7607735130, 7536611860, 7464747401, 7392116072, 7318710084, 7244540145, 7169579317, 7093876793,
  7017385714, 6940077824, 6861944118, 6782975318, 6703161928, 6622515058, 6541003797, 6458617863, 6375346716, 6291179475,
  6206127452, 6120156633, 6033255161, 5945410848, 5856645436, 5766929775, 5676198482, 5584492105, 5491784172, 5398037568,
  5303278152, 5207445764, 5110575828, 5012593949, 4913521327, 4813329172, 4711996660, 4609507881, 4505838562, 4400963226,
  4294862975, 4187514175, 4078892327, 3968973706, 3857726001, 3745145176, 3631175900, 3515786344, 3398942950, 3280609984,
  3160749251, 3039320971, 2916281589, 2791585680, 2665183905, 2537034818, 2407066555, 2275217318, 2141420078, 2005601313,
  1867680334, 1727568716, 1585167897, 1440372317, 1293050881, 1143062624, 990245444, 834409755, 675333036, 512743627,
  346309750, 175610938, 0]

private def eVec130 : List Nat :=
[0, 15497484, 30880205, 46147670, 61299396, 76334916, 91253778, 106055543, 120739785, 135306091,
  149754065, 164083319, 178293482, 192384193, 206355106, 220205885, 233936207, 247545763, 261034254, 274401392,
  287646903, 300770522, 313771997, 326651087, 339407560, 352041197, 364551788, 376939136, 389203051, 401343356,
  413359882, 425252472, 437020976, 448665256, 460185183, 471580636, 482851504, 493997687, 505019091, 515915632,
  526687234, 537333832, 547855366, 558251787, 568523053, 578669129, 588689990, 598585618, 608356003, 618001141,
  627521037, 636915703, 646185158, 655329429, 664348549, 673242557, 682011502, 690655436, 699174420, 707568520,
  715837810, 723982368, 732002282, 739897641, 747668543, 755315092, 762837398, 770235574, 777509741, 784660026,
  791686559, 798589478, 805368923, 812025043, 818557988, 824967916, 831254990, 837419375, 843461242, 849380769,
  855178135, 860853526, 866407130, 871839141, 877149758, 882339183, 887407620, 892355282, 897182381, 901889135,
  906475767, 910942502, 915289568, 919517198, 923625629, 927615777, 931488552, 935244858, 938885589, 942411635,
  945823879, 949123195, 952310452, 955386513, 958352232, 961208458, 963956035, 966595796, 969128573, 971555187,
  973876455, 976093188, 978206191, 980216259, 982124187, 983930758, 985636754, 987242947, 988750105, 990158991,
  991470359, 992684961, 993803540, 994826836, 995755580, 996590501, 997332320, 997981753, 998539512, 999006300,
  999382819, 999669762, 999867818, 999977671, 1000000000, 999935478, 999784772, 999548547, 999227459, 998822162,
  998333303, 997761526, 997107467, 996371760, 995555032, 994657908, 993681006, 992624939, 991490316, 990277741,
  988987815, 987621132, 986178282, 984659852, 983066423, 981398571, 979656870, 977841887, 975954186, 973994326,
  971962863, 969860347, 967687325, 965444339, 963131928, 960750625, 958300960, 955783459, 953198645, 950547034,
  947829141, 945045475, 942196543, 939282846, 936304883, 933263148, 930158132, 926990321, 923760198, 920468243,
  917114932, 913700735, 910226123, 906691559, 903097504, 899444416, 895732750, 891962956, 888135481, 884250768,
  880309259, 876311389, 872257593, 868148301, 863983939, 859764931, 855491698, 851164657, 846784221, 842350801,
  837864805, 833326638, 828736700, 824095390, 819403103, 814660231, 809867163, 805024286, 800131982, 795190632,
  790200613, 785162299, 780076062, 774942271, 769761291, 764533485, 759259214, 753938835, 748572702, 743161168,
  737704582, 732203290, 726657637, 721067963, 715478289, 709888615, 704298941, 698709267, 693119593, 687529919,
  681940245, 676350571, 670760897, 665171223, 659581549, 653991875, 648402201, 642812527, 637222853, 631633179,
  626043505, 620453831, 614864157, 609274483, 603684809, 598095135, 592505461, 586915787, 581326113, 575736439,
  570146765, 564557091, 558967417, 553377743, 547788069, 542198395, 536608721, 531019047, 525429373, 519839699,
  514250025, 508660351, 503070677, 497481003, 491891329, 486301655, 480711981, 475122307, 469532633, 463942959,
  458353285, 452763611, 447173937, 441584263, 435994589, 430404915, 424815241, 419225567, 413635893, 408046219,
  402456545, 396866871, 391277197, 385687523, 380097849, 374508175, 368918501, 363328827, 357739153, 352149479,
  346559805, 340970131, 335380457, 329790783, 324201109, 318611435, 313021761, 307432087, 301842413, 296252739,
  290663065, 285073391, 279483717, 273894043, 268304369, 262714695, 257125021, 251535347, 245945673, 240355999,
  234766325, 229176651, 223586977, 217997303, 212407629, 206817955, 201228281, 195638607, 190048933, 184459259,
  178869585, 173279911, 167690237, 162100563, 156510889, 150921215, 145331541, 139741867, 134152193, 128562519,
  122972845, 117383171, 111793497, 106203823, 100614149, 95024475, 89434800, 83845125, 78255450, 72665775,
  67076100, 61486425, 55896750, 50307075, 44717400, 39127725, 33538050, 27948375, 22358700, 16769025,
  11179350, 5589675, 0]

private def u130 : List Nat :=
[0, 127833585, 254946818, 381339874, 507012931, 631966171, 756199783, 879713970, 1002508935, 1124584882,
  1245942017, 1366580546, 1486500675, 1605702611, 1724186558, 1841952726, 1959001323, 2075332555, 2190946625, 2305843735,
  2420024082, 2533487860, 2646235261, 2758266472, 2869581676, 2980181051, 3090064771, 3199233004, 3307685912, 3415423652,
  3522446373, 3628754221, 3734347335, 3839225846, 3943389877, 4046839541, 4149574942, 4251596176, 4352903328, 4453496472,
  4553375670, 4652540974, 4750992425, 4848730050, 4945753863, 5042063864, 5137660042, 5232542372, 5326710810, 5420165299,
  5512905765, 5604932115, 5696244242, 5786842017, 5876725296, 5965893912, 6054347679, 6142086391, 6229109818, 6315417708,
  6401009786, 6485885752, 6570045280, 6653488018, 6736213587, 6818221578, 6899511553, 6980083045, 7059935553, 7139068544,
  7217481448, 7295173659, 7372144532, 7448393382, 7523919483, 7598722064, 7672800307, 7746153347, 7818780267, 7890680097,
  7961851807, 8032294309, 8102006449, 8170987004, 8239234678, 8306748097, 8373525802, 8439566241, 8504867763, 8569428608,
  8633246893, 8696320602, 8758647565, 8820225439, 8881051668, 8941128375, 9000457728, 9059041775, 9116882403, 9173981544,
  9230341094, 9285963632, 9340850377, 9395003154, 9448423753, 9501113927, 9553075389, 9604309818, 9654818853, 9704604097,
  9753667070, 9802009300, 9849632276, 9896537452, 9942726242, 9988200023, 10032960085, 10077007730, 10120344220, 10162970780,
  10204888595, 10246098762, 10286602389, 10326400545, 10365494260, 10403884524, 10441572288, 10478558463, 10514843918, 10550429431,
  10585315791, 10619503746, 10652994004, 10685787231, 10717884051, 10749285721, 10779994014, 10810009294, 10839331997, 10867962400,
  10895900735, 10923147307, 10949702257, 10975565680, 11000738356, 11025220281, 11049011403, 11072111622, 11094520790, 11116238709,
  11137265131, 11157599890, 11177242635, 11196192962, 11214450416, 11232014624, 11248885020, 11265060983, 11280541977, 11295327265,
  11309416493, 11322808949, 11335503710, 11347499791, 11358796142, 11369391649, 11379285291, 11388475819, 11396961912, 11404742180,
  11411815160, 11418179486, 11423833542, 11428775632, 11433003980, 11436516992, 11439312860, 11441389288, 11442744310, 11443375771,
  11443281247, 11442458531, 11440904972, 11438618210, 11435595332, 11431833609, 11427330114, 11422081780, 11416085443, 11409337775,
  11401835279, 11393574339, 11384551184, 11374761886, 11364202362, 11352868314, 11340755444, 11327859063, 11314174273, 11299695956,
  11284418757, 11268337069, 11251445023, 11233736459, 11215204915, 11195843600, 11175645456, 11154602927, 11132708038, 11109952362,
  11086326970, 11061822381, 11036428507, 11010134580, 10982929102, 10954799655, 10925732832, 10895714083, 10864727512, 10832755632,
  10799779002, 10765775778, 10730721049, 10694585118, 10657973539, 10620894234, 10583333824, 10545273325, 10506720678, 10467673002,
  10428220993, 10388190350, 10347661360, 10306631010, 10265096248, 10223053978, 10180501063, 10137434320, 10093850524, 10049740499,
  10005106833, 9959946157, 9914255055, 9868030059, 9821267650, 9773958065, 9726103877, 9677701405, 9628746923, 9579236622,
  9529160181, 9478520159, 9427312592, 9375533425, 9323178549, 9270243789, 9216724901, 9162617569, 9107910480, 9052606106,
  8996699909, 8940187270, 8883063489, 8825323785, 8767051064, 8708313704, 8648930367, 8588910665, 8528234319, 8466895828,
  8404904980, 8342240687, 8278897156, 8214963503, 8150338536, 8085016074, 8018989841, 7952253399, 7884800193, 7816623546,
  7747733755, 7678106657, 7607735131, 7536611861, 7464747402, 7392116073, 7318710085, 7244540146, 7169579318, 7093876794,
  7017385715, 6940077825, 6861944119, 6782975319, 6703161929, 6622515059, 6541003798, 6458617864, 6375346717, 6291179476,
  6206127453, 6120156634, 6033255162, 5945410849, 5856645437, 5766929776, 5676198483, 5584492106, 5491784173, 5398037569,
  5303278153, 5207445765, 5110575829, 5012593950, 4913521328, 4813329173, 4711996661, 4609507882, 4505838563, 4400963227,
  4294862976, 4187514176, 4078892328, 3968973707, 3857726002, 3745145177, 3631175901, 3515786345, 3398942951, 3280609985,
  3160749252, 3039320972, 2916281590, 2791585681, 2665183906, 2537034819, 2407066556, 2275217319, 2141420079, 2005601314,
  1867680335, 1727568717, 1585167898, 1440372318, 1293050882, 1143062625, 990245445, 834409756, 675333037, 512743628,
  346309751, 175610939, 0]

private def c172_out : List Nat :=
[0, 106352883, 212097579, 317232938, 421757748, 525670729, 628970527, 731655706, 833724736, 935175980,
  1036007674, 1136221185, 1235817863, 1334799039, 1433166027, 1530920481, 1628064204, 1724598439, 1820524412, 1915843306,
  2010556311, 2104664599, 2198169326, 2291071629, 2383372601, 2475073344, 2566174942, 2656678461, 2746584950, 2835895412,
  2924610807, 3012732130, 3100260412, 3187196558, 3273541427, 3359295971, 3444461094, 3529037712, 3613026860, 3696429360,
  3779245987, 3861477527, 3943124803, 4024188564, 4104669539, 4184568439, 4263885957, 4342622767, 4420779553, 4498356982,
  4575355671, 4651776217, 4727619230, 4802885301, 4877575063, 4951689067, 5025227751, 5098191597, 5170581066, 5242397146,
  5313639803, 5384309472, 5454406568, 5523931485, 5592884596, 5661266255, 5729076795, 5796316528, 5862985711, 5929084615,
  5994613489, 6059572560, 6123962036, 6187782101, 6251032882, 6313714521, 6375827136, 6437370824, 6498345658, 6558751652,
  6618588834, 6677857209, 6736556758, 6794687439, 6852249185, 6909241905, 6965665484, 7021519741, 7076804511, 7131519603,
  7185664801, 7239239862, 7292244517, 7344678981, 7396543864, 7447838720, 7498563159, 7548716678, 7598298743, 7647308881,
  7695746499, 7743610973, 7790902201, 7837619494, 7883762130, 7929329355, 7974320383, 8018734392, 8062570528, 8105828001,
  8148505885, 8190603219, 8232119003, 8273052306, 8313402052, 8353167126, 8392346482, 8430938924, 8468943547, 8506359181,
  8543184497, 8579418122, 8615058636, 8650104573, 8684554540, 8718406972, 8751660253, 8784312716, 8816362639, 8847808376,
  8878648094, 8908879900, 8938501842, 8967512105, 8995908716, 9023689332, 9050851861, 9077394067, 9103313512, 9128607923,
  9153274689, 9177311421, 9200715311, 9223483691, 9245613739, 9267102531, 9287947065, 9308144216, 9327690729, 9346583257,
  9364818336, 9382392379, 9399301681, 9415542371, 9431110577, 9446002127, 9460212688, 9473737757, 9486572648, 9498712481,
  9510152172, 9520886413, 9530909662, 9540216121, 9548799785, 9556654265, 9563772849, 9570148474, 9575773687, 9580640611,
  9584740897, 9588065670, 9590605491, 9592350210, 9593288914, 9593409807, 9592700052, 9591145585, 9588730832, 9585438360,
  9581248352, 9576136966, 9570641216, 9564759396, 9558489775, 9551830613, 9544841749, 9537550429, 9529862232, 9521775354,
  9513283708, 9504389718, 9495091525, 9485387248, 9475274988, 9464748437, 9453810046, 9442457854, 9430689880, 9418504122,
  9405894034, 9392852987, 9379388023, 9365506269, 9351187114, 9336423699, 9321232571, 9305606839, 9289549042, 9273080869,
  9256166545, 9238798926, 9220980504, 9202718706, 9184001327, 9164825937, 9145190068, 9125091242, 9104526939, 9083499714,
  9062007017, 9040041095, 9017599292, 8994684196, 8971293118, 8947433979, 8923093396, 8898252383, 8872918878, 8847089998,
  8820856436, 8794043888, 8766732637, 8738919668, 8710601926, 8681776312, 8652439685, 8622588860, 8592220608, 8561325750,
  8529906871, 8497960599, 8465483513, 8432472142, 8398922964, 8364826212, 8330184456, 8294994010, 8259251145, 8222952048,
  8186086394, 8148656738, 8110659111, 8072089453, 8032943652, 7993217529, 7952906835, 7912007250, 7870507455, 7828409918,
  7785710096, 7742403365, 7698485020, 7653950274, 7608882028, 7563348655, 7517168810, 7470352101, 7422878242, 7374741727,
  7325952338, 7276488979, 7226345851, 7175612064, 7124186419, 7072062728, 7019234708, 6965695914, 6911439783, 6856459630,
  6800765744, 6744333955, 6687157132, 6629227951, 6570556958, 6511118464, 6450904669, 6389926272, 6328156324, 6265644009,
  6202342457, 6138223401, 6073277824, 6007496437, 5940869732, 5873408806, 5805082735, 5735881224, 5665793718, 5594809323,
  5522939334, 5450149723, 5376428617, 5301763810, 5226177027, 5149639099, 5072084625, 4993554133, 4914021130, 4833448479,
  4751862017, 4669201560, 4585502507, 4500690436, 4414786521, 4327761941, 4239595843, 4150272284, 4059766957, 3968054349,
  3875115524, 3780926807, 3685463656, 3588702299, 3490610376, 3391183798, 3290367178, 3188128625, 3084434514, 2979249041,
  2872533932, 2764249323, 2654351566, 2542795133, 2429530573, 2314516313, 2197680349, 2078960725, 1958290233, 1835595147,
  1710794541, 1583799714, 1454511779, 1322824786, 1188607162, 1051717345, 911992465, 769241914, 623241739, 473718130,
  320335727, 162666902, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 352 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 222 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 63994062 64490140 1000000 tailC_130_1024 222 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 127194470162 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    127194470162 * 496078 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 352, (runPrimalTours 352 130 1024 40 (gsInitList180 352)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 352) (b := 130) (epsP := 1024) (s_sub_b := 222) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 63994062) (bp := 64490140) (p := 496078) (q := 1000000)
    (D := 1000000000) (A := 127194470162) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 352 172 44000 13 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 180) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 352 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 352 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 106352880 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 352 W14_D_FIN W14_EPS_172 (runCone 352 w14OuterCone c172_out) = 106352880 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 106352880 D24 (23797080 * 23797080) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 352 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 352 352 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 352 352 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 352, (gsSchedUQ24_180 352 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 352 w14OuterStages = (runPrimalTours 352 172 W14_EPS_172 13 (runPrimalTours 352 130 W14_EPS_PRE 40 (gsInitList180 352))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 352 w14OuterStages = (runPrimalTours 352 172 44000 13 (runPrimalTours 352 130 1024 40 (gsInitList180 352))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 13 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 352 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 352) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 352) (le_refl 352)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 352) (le_refl 352)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 106352880 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 352 W14_D_FIN W14_EPS_172
            (runCone 352 w14OuterCone (gsSchedUQ24_180 352 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 352 W14_D_FIN W14_EPS_172 (runCone 352 w14OuterCone c172_out) := hmono_n
      _ = 106352880 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((106352880 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((23797080 * 23797080 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
