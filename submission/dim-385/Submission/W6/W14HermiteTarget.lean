import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 385` Hermite Multiplier (`gamma = 31759210 / 1000000 = 31.759210`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x17` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `116036728` (`gamma_exact = 31.758613 <= 31.759210`).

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
def W14_GAMMA_NUM : Nat := 31759210
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 17 W14_EPS_172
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
[0, 969940992, 1934830208, 2894667648, 3849453312, 4799187200, 5743869312, 6683499648, 7618078208, 8547604992,
  9472080000, 10391503232, 11305874688, 12215194368, 13119462272, 14018678400, 14912842752, 15801955328, 16686016128, 17565025152,
  18438982400, 19307887872, 20171741568, 21030543488, 21884293632, 22732992000, 23576638592, 24415233408, 25248776448, 26077267712,
  26900707200, 27719094912, 28532430848, 29340715008, 30143947392, 30942128000, 31735256832, 32523333888, 33306359168, 34084332672,
  34857254400, 35625124352, 36387942528, 37145708928, 37898423552, 38646086400, 39388697472, 40126256768, 40858764288, 41586220032,
  42308624000, 43025976192, 43738276608, 44445525248, 45147722112, 45844867200, 46536960512, 47224002048, 47905991808, 48582929792,
  49254816000, 49921650432, 50583433088, 51240163968, 51891843072, 52538470400, 53180045952, 53816569728, 54448041728, 55074461952,
  55695830400, 56312147072, 56923411968, 57529625088, 58130786432, 58726896000, 59317953792, 59903959808, 60484914048, 61060816512,
  61631667200, 62197466112, 62758213248, 63313908608, 63864552192, 64410144000, 64950684032, 65486172288, 66016608768, 66541993472,
  67062326400, 67577607552, 68087836928, 68593014528, 69093140352, 69588214400, 70078236672, 70563207168, 71043125888, 71517992832,
  71987808000, 72452571392, 72912283008, 73366942848, 73816550912, 74261107200, 74700611712, 75135064448, 75564465408, 75988814592,
  76408112000, 76822357632, 77231551488, 77635693568, 78034783872, 78428822400, 78817809152, 79201744128, 79580627328, 79954458752,
  80323238400, 80686966272, 81045642368, 81399266688, 81747839232, 82091360000, 82429828992, 82763246208, 83091611648, 83414925312,
  83733187200, 84046397312, 84354555648, 84657662208, 84955716992, 85248720000, 85536671232, 85819570688, 86097418368, 86370214272,
  86637958400, 86900650752, 87158291328, 87410880128, 87658417152, 87900902400, 88138335872, 88370717568, 88598047488, 88820325632,
  89037552000, 89249726592, 89456849408, 89658920448, 89855939712, 90047907200, 90234822912, 90416686848, 90593499008, 90765259392,
  90931968000, 91093624832, 91250229888, 91401783168, 91548284672, 91689734400, 91826132352, 91957478528, 92083772928, 92205015552,
  92321206400, 92432345472, 92538432768, 92639468288, 92735452032, 92826384000, 92912264192, 92993092608, 93068869248, 93139594112,
  93205267200, 93265888512, 93321458048, 93371975808, 93417441792, 93457856000, 93493218432, 93523529088, 93548787968, 93568995072,
  93584150400, 93594253952, 93599305728, 93599305728, 93594253952, 93584150400, 93568995072, 93548787968, 93523529088, 93493218432,
  93457856000, 93417441792, 93371975808, 93321458048, 93265888512, 93205267200, 93139594112, 93068869248, 92993092608, 92912264192,
  92826384000, 92735452032, 92639468288, 92538432768, 92432345472, 92321206400, 92205015552, 92083772928, 91957478528, 91826132352,
  91689734400, 91548284672, 91401783168, 91250229888, 91093624832, 90931968000, 90765259392, 90593499008, 90416686848, 90234822912,
  90047907200, 89855939712, 89658920448, 89456849408, 89249726592, 89037552000, 88820325632, 88598047488, 88370717568, 88138335872,
  87900902400, 87658417152, 87410880128, 87158291328, 86900650752, 86637958400, 86370214272, 86097418368, 85819570688, 85536671232,
  85248720000, 84955716992, 84657662208, 84354555648, 84046397312, 83733187200, 83414925312, 83091611648, 82763246208, 82429828992,
  82091360000, 81747839232, 81399266688, 81045642368, 80686966272, 80323238400, 79954458752, 79580627328, 79201744128, 78817809152,
  78428822400, 78034783872, 77635693568, 77231551488, 76822357632, 76408112000, 75988814592, 75564465408, 75135064448, 74700611712,
  74261107200, 73816550912, 73366942848, 72912283008, 72452571392, 71987808000, 71517992832, 71043125888, 70563207168, 70078236672,
  69588214400, 69093140352, 68593014528, 68087836928, 67577607552, 67062326400, 66541993472, 66016608768, 65486172288, 64950684032,
  64410144000, 63864552192, 63313908608, 62758213248, 62197466112, 61631667200, 61060816512, 60484914048, 59903959808, 59317953792,
  58726896000, 58130786432, 57529625088, 56923411968, 56312147072, 55695830400, 55074461952, 54448041728, 53816569728, 53180045952,
  52538470400, 51891843072, 51240163968, 50583433088, 49921650432, 49254816000, 48582929792, 47905991808, 47224002048, 46536960512,
  45844867200, 45147722112, 44445525248, 43738276608, 43025976192, 42308624000, 41586220032, 40858764288, 40126256768, 39388697472,
  38646086400, 37898423552, 37145708928, 36387942528, 35625124352, 34857254400, 34084332672, 33306359168, 32523333888, 31735256832,
  30942128000, 30143947392, 29340715008, 28532430848, 27719094912, 26900707200, 26077267712, 25248776448, 24415233408, 23576638592,
  22732992000, 21884293632, 21030543488, 20171741568, 19307887872, 18438982400, 17565025152, 16686016128, 15801955328, 14912842752,
  14018678400, 13119462272, 12215194368, 11305874688, 10391503232, 9472080000, 8547604992, 7618078208, 6683499648, 5743869312,
  4799187200, 3849453312, 2894667648, 1934830208, 969940992, 0]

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
[0, 139648755, 278575841, 416781106, 554264413, 691025646, 827064700, 962381484, 1096975922, 1230847952,
  1363997525, 1496424606, 1628129173, 1759111216, 1889370737, 2018907749, 2147722278, 2275814360, 2403184041, 2529831378,
  2655756437, 2780959295, 2905440036, 3029198754, 3152235551, 3274550537, 3396143829, 3517015552, 3637165838, 3756594826,
  3875302660, 3993289490, 4110555472, 4227100768, 4342925543, 4458029967, 4572414214, 4686078462, 4799022893, 4911247696,
  5022753074, 5133539230, 5243606368, 5352954694, 5461584414, 5569495734, 5676688861, 5783163999, 5888921358, 5993961146,
  6098283569, 6201888830, 6304777131, 6406948669, 6508403638, 6609142230, 6709164632, 6808471027, 6907061593, 7004936504,
  7102095928, 7198540027, 7294268958, 7389282870, 7483581909, 7577166214, 7670035916, 7762191138, 7853631993, 7944358585,
  8034371010, 8123669353, 8212253688, 8300124077, 8387280572, 8473723214, 8559452030, 8644467034, 8728768226, 8812355595,
  8895229116, 8977388745, 9058834425, 9139566082, 9219583623, 9298886941, 9377475907, 9455350377, 9532510184, 9608955142,
  9684685045, 9759699663, 9833998744, 9907582013, 9980449170, 10052599889, 10124033818, 10194750578, 10264749760, 10334030926,
  10402593609, 10470437308, 10537561490, 10603965585, 10669648987, 10734611051, 10798851092, 10862368384, 10925162156, 10987231590,
  11048575821, 11109193932, 11169084953, 11228247854, 11286681547, 11344384878, 11401356624, 11457595489, 11513100099, 11567868995,
  11621900625, 11675193338, 11727745374, 11779554850, 11830619750, 11880937904, 11930506969, 11979324389, 12027392287, 12074712831,
  12121288069, 12167119888, 12212210220, 12256560961, 12300174690, 12343052626, 12385196594, 12426608384, 12467289749, 12507242402,
  12546468022, 12584968248, 12622744683, 12659798847, 12696132268, 12731746435, 12766642802, 12800822783, 12834287755, 12867039008,
  12899077844, 12930405525, 12961023276, 12990932282, 13020133640, 13048628458, 13076417805, 13103502711, 13129884166, 13155563121,
  13180540487, 13204817133, 13228393837, 13251271388, 13273450534, 13294931983, 13315716401, 13335804412, 13355197273, 13373896757,
  13391903228, 13409217122, 13425838716, 13441768242, 13457006005, 13471552146, 13485406760, 13498570627, 13511043743, 13522826056,
  13533917466, 13544317825, 13554026935, 13563044548, 13571370498, 13579004434, 13585945952, 13592194597, 13597749996, 13602611583,
  13606778737, 13610250922, 13613027401, 13615107820, 13616491467, 13617177419, 13617164691, 13616452233, 13615038931, 13612923764,
  13610105483, 13606582767, 13602354226, 13597418397, 13591773914, 13585419161, 13578352442, 13570571981, 13562076184, 13552863243,
  13542930862, 13532277075, 13520899727, 13508796394, 13495964869, 13482402501, 13468106930, 13453075243, 13437304711, 13420792407,
  13403535264, 13385530118, 13366773641, 13347262336, 13326992587, 13305960623, 13284162516, 13261594183, 13238251326, 13214129647,
  13189224457, 13163530858, 13137043732, 13109757724, 13081667227, 13052766372, 13023048999, 12992508646, 12961138522, 12928931569,
  12895880231, 12861976533, 12827212048, 12791577847, 12755064449, 12717661766, 12679359030, 12640144743, 12600006487, 12558930855,
  12516903297, 12473907917, 12429927228, 12384941789, 12338929756, 12291866218, 12243721478, 12195101090, 12146012976, 12096443757,
  12046374449, 11995812993, 11944756508, 11893295690, 11841256238, 11788718439, 11735679280, 11682135709, 11628084630, 11573522906,
  11518447354, 11462854749, 11406735915, 11350093440, 11292923955, 11235224044, 11176990239, 11118219021, 11058900627, 10999037630,
  10938626349, 10877663058, 10816143948, 10754058698, 10691409867, 10628193491, 10564405515, 10500041830, 10435098261, 10369570564,
  10303454423, 10236738525, 10169425342, 10101510336, 10032988888, 9963856298, 9894107785, 9823826255, 9753080086, 9681687940,
  9609659429, 9536974274, 9463626974, 9389627317, 9314954215, 9239601875, 9163659413, 9087025637, 9009694366, 8931659324,
  8852914073, 8773452058, 8693266602, 8612368002, 8530732095, 8448351760, 8365219681, 8281346413, 8196706275, 8111291478,
  8025112730, 7938143093, 7850431760, 7761931872, 7672615173, 7582472658, 7491495049, 7399672850, 7307017171, 7213497101,
  7119102358, 7023822402, 6927646352, 6830585520, 6732605892, 6633695611, 6533842489, 6433068268, 6331343798, 6228603696,
  6124888510, 6020171768, 5914416355, 5807648130, 5699806933, 5590928188, 5480937500, 5369856069, 5257655105, 5144313784,
  5029816196, 4914138068, 4797253923, 4679144863, 4559787254, 4439156597, 4317229167, 4193972653, 4069383019, 3943404934,
  3816006569, 3687154366, 3556812591, 3424943049, 3291505960, 3156457769, 3019753051, 2881342467, 2741184571, 2599207499,
  2455349453, 2309543404, 2161715830, 2011786042, 1859665615, 1705255987, 1548451598, 1389121353, 1227124287, 1062298298,
  894453800, 723368272, 548770054, 370327368, 187619747, 0]

private def eVec130 : List Nat :=
[0, 13569057, 27054424, 40455585, 53772037, 67003290, 80148866, 93208299, 106181137, 119066939,
  131865275, 144575729, 157197893, 169731375, 182175790, 194530768, 206795947, 218970977, 231055518, 243049243,
  254951832, 266762978, 278482382, 290109756, 301644823, 313087313, 324436969, 335693540, 346856787, 357926479,
  368902395, 379784320, 390572052, 401265394, 411864162, 422368175, 432777264, 443091268, 453310033, 463433413,
  473461270, 483393476, 493229906, 502970447, 512614992, 522163439, 531615697, 540971680, 550231309, 559394512,
  568461224, 577431388, 586304951, 595081868, 603762102, 612345618, 620832391, 629222402, 637515635, 645712083,
  653811744, 661814621, 669720723, 677530065, 685242668, 692858557, 700377763, 707800322, 715126276, 722355671,
  729488560, 736524997, 743465045, 750308770, 757056242, 763707536, 770262733, 776721917, 783085177, 789352605,
  795524299, 801600361, 807580895, 813466012, 819255825, 824950452, 830550013, 836054635, 841464445, 846779576,
  852000165, 857126349, 862158274, 867096084, 871939930, 876689964, 881346342, 885909225, 890378773, 894755153,
  899038533, 903229084, 907326981, 911332399, 915245520, 919066526, 922795601, 926432933, 929978713, 933433133,
  936796389, 940068678, 943250200, 946341157, 949341754, 952252198, 955072698, 957803464, 960444710, 962996650,
  965459503, 967833486, 970118822, 972315732, 974424442, 976445178, 978378167, 980223641, 981982271, 983654727,
  985241671, 986743760, 988161648, 989495982, 990747406, 991916555, 993004065, 994010562, 994936669, 995783006,
  996550186, 997238817, 997849504, 998382846, 998839439, 999219873, 999524733, 999754601, 999910054, 999991664,
  1000000000, 999935624, 999799097, 999590973, 999311803, 998962133, 998542506, 998053460, 997495529, 996869243,
  996175128, 995413704, 994585491, 993691002, 992730747, 991705231, 990614957, 989460422, 988242122, 986960546,
  985616181, 984209511, 982741014, 981211167, 979620440, 977969303, 976258220, 974487652, 972658057, 970769889,
  968823598, 966819632, 964758434, 962640444, 960466100, 958235834, 955950077, 953609256, 951213794, 948764112,
  946260627, 943703752, 941093899, 938431474, 935716883, 932950526, 930132802, 927264106, 924344829, 921375362,
  918356090, 915287396, 912169660, 909003260, 905788569, 902525961, 899215802, 895858459, 892454295, 889003669,
  885506940, 881964462, 878376587, 874743664, 871066039, 867344057, 863578059, 859768382, 855915364, 852019338,
  848080634, 844099581, 840076504, 836011728, 831905571, 827758354, 823570391, 819341996, 815073481, 810765153,
  806417319, 802030283, 797604347, 793139809, 788636967, 784096116, 779517546, 774901550, 770248414, 765558425,
  760831866, 756069018, 751270160, 746435569, 741565521, 736660287, 731720139, 726745346, 721736173, 716692885,
  711615744, 706505012, 701360946, 696183803, 690973837, 685731300, 680456444, 675181588, 669906732, 664631876,
  659357020, 654082164, 648807308, 643532452, 638257596, 632982740, 627707884, 622433028, 617158172, 611883316,
  606608460, 601333604, 596058748, 590783892, 585509036, 580234180, 574959324, 569684468, 564409612, 559134756,
  553859900, 548585044, 543310188, 538035332, 532760476, 527485620, 522210764, 516935908, 511661052, 506386196,
  501111340, 495836484, 490561628, 485286772, 480011916, 474737060, 469462204, 464187348, 458912492, 453637636,
  448362780, 443087924, 437813068, 432538212, 427263356, 421988500, 416713644, 411438788, 406163932, 400889076,
  395614220, 390339364, 385064508, 379789652, 374514796, 369239940, 363965084, 358690228, 353415372, 348140516,
  342865660, 337590804, 332315948, 327041092, 321766236, 316491380, 311216524, 305941668, 300666812, 295391956,
  290117100, 284842244, 279567388, 274292532, 269017676, 263742820, 258467964, 253193108, 247918252, 242643396,
  237368540, 232093684, 226818828, 221543972, 216269116, 210994260, 205719404, 200444548, 195169692, 189894836,
  184619980, 179345124, 174070268, 168795412, 163520556, 158245700, 152970844, 147695988, 142421132, 137146276,
  131871420, 126596564, 121321708, 116046852, 110771996, 105497140, 100222283, 94947426, 89672569, 84397712,
  79122855, 73847998, 68573141, 63298284, 58023427, 52748570, 47473713, 42198856, 36923999, 31649142,
  26374285, 21099428, 15824571, 10549714, 5274857, 0]

private def u130 : List Nat :=
[0, 139648756, 278575842, 416781107, 554264414, 691025647, 827064701, 962381486, 1096975924, 1230847954,
  1363997527, 1496424608, 1628129175, 1759111219, 1889370740, 2018907752, 2147722281, 2275814363, 2403184044, 2529831381,
  2655756441, 2780959299, 2905440040, 3029198758, 3152235555, 3274550541, 3396143833, 3517015557, 3637165843, 3756594831,
  3875302665, 3993289495, 4110555477, 4227100773, 4342925548, 4458029973, 4572414220, 4686078468, 4799022899, 4911247702,
  5022753080, 5133539236, 5243606374, 5352954701, 5461584421, 5569495741, 5676688868, 5783164006, 5888921365, 5993961153,
  6098283576, 6201888837, 6304777139, 6406948677, 6508403646, 6609142238, 6709164640, 6808471035, 6907061601, 7004936512,
  7102095936, 7198540035, 7294268967, 7389282879, 7483581918, 7577166223, 7670035925, 7762191147, 7853632002, 7944358594,
  8034371019, 8123669362, 8212253697, 8300124087, 8387280582, 8473723224, 8559452040, 8644467044, 8728768236, 8812355605,
  8895229126, 8977388755, 9058834435, 9139566092, 9219583633, 9298886951, 9377475917, 9455350388, 9532510195, 9608955153,
  9684685056, 9759699674, 9833998755, 9907582024, 9980449181, 10052599900, 10124033829, 10194750589, 10264749771, 10334030937,
  10402593620, 10470437319, 10537561501, 10603965596, 10669648998, 10734611063, 10798851104, 10862368396, 10925162168, 10987231602,
  11048575833, 11109193944, 11169084965, 11228247866, 11286681559, 11344384890, 11401356636, 11457595501, 11513100111, 11567869007,
  11621900637, 11675193350, 11727745386, 11779554862, 11830619762, 11880937916, 11930506981, 11979324401, 12027392299, 12074712843,
  12121288081, 12167119900, 12212210232, 12256560973, 12300174702, 12343052638, 12385196606, 12426608396, 12467289761, 12507242414,
  12546468034, 12584968260, 12622744695, 12659798859, 12696132280, 12731746447, 12766642814, 12800822795, 12834287767, 12867039020,
  12899077856, 12930405537, 12961023288, 12990932294, 13020133652, 13048628470, 13076417817, 13103502723, 13129884178, 13155563133,
  13180540499, 13204817145, 13228393849, 13251271400, 13273450546, 13294931995, 13315716413, 13335804424, 13355197285, 13373896769,
  13391903240, 13409217134, 13425838728, 13441768254, 13457006017, 13471552158, 13485406772, 13498570639, 13511043755, 13522826068,
  13533917478, 13544317837, 13554026947, 13563044560, 13571370510, 13579004446, 13585945964, 13592194609, 13597750008, 13602611595,
  13606778749, 13610250934, 13613027413, 13615107832, 13616491479, 13617177431, 13617164703, 13616452245, 13615038943, 13612923776,
  13610105495, 13606582778, 13602354237, 13597418408, 13591773925, 13585419172, 13578352453, 13570571992, 13562076195, 13552863254,
  13542930873, 13532277086, 13520899738, 13508796405, 13495964880, 13482402512, 13468106941, 13453075254, 13437304722, 13420792418,
  13403535275, 13385530129, 13366773652, 13347262347, 13326992597, 13305960633, 13284162526, 13261594193, 13238251336, 13214129657,
  13189224467, 13163530868, 13137043742, 13109757734, 13081667237, 13052766382, 13023049009, 12992508656, 12961138532, 12928931579,
  12895880241, 12861976543, 12827212058, 12791577856, 12755064458, 12717661775, 12679359039, 12640144752, 12600006496, 12558930864,
  12516903306, 12473907926, 12429927237, 12384941798, 12338929765, 12291866227, 12243721487, 12195101099, 12146012985, 12096443765,
  12046374457, 11995813001, 11944756516, 11893295698, 11841256246, 11788718447, 11735679288, 11682135717, 11628084638, 11573522914,
  11518447362, 11462854757, 11406735923, 11350093448, 11292923963, 11235224051, 11176990246, 11118219028, 11058900634, 10999037637,
  10938626356, 10877663065, 10816143955, 10754058705, 10691409874, 10628193498, 10564405522, 10500041837, 10435098268, 10369570571,
  10303454430, 10236738531, 10169425348, 10101510342, 10032988894, 9963856304, 9894107791, 9823826261, 9753080092, 9681687946,
  9609659435, 9536974280, 9463626980, 9389627323, 9314954221, 9239601881, 9163659419, 9087025642, 9009694371, 8931659329,
  8852914078, 8773452063, 8693266607, 8612368007, 8530732100, 8448351765, 8365219686, 8281346418, 8196706280, 8111291483,
  8025112735, 7938143098, 7850431764, 7761931876, 7672615177, 7582472662, 7491495053, 7399672854, 7307017175, 7213497105,
  7119102362, 7023822406, 6927646356, 6830585524, 6732605896, 6633695615, 6533842493, 6433068272, 6331343801, 6228603699,
  6124888513, 6020171771, 5914416358, 5807648133, 5699806936, 5590928191, 5480937503, 5369856072, 5257655108, 5144313787,
  5029816199, 4914138071, 4797253926, 4679144866, 4559787256, 4439156599, 4317229169, 4193972655, 4069383021, 3943404936,
  3816006571, 3687154368, 3556812593, 3424943051, 3291505962, 3156457771, 3019753053, 2881342469, 2741184573, 2599207501,
  2455349454, 2309543405, 2161715831, 2011786043, 1859665616, 1705255988, 1548451599, 1389121354, 1227124288, 1062298299,
  894453801, 723368273, 548770055, 370327369, 187619748, 0]

private def c172_m0 : List Nat :=
[0, 116036749, 231484203, 346342125, 460610263, 574288351, 687376108, 799873238, 911779430, 1023094355,
  1133817668, 1243949007, 1353487990, 1462434219, 1570787275, 1678546719, 1785712093, 1892282917, 1998258688, 2103638880,
  2208422943, 2312610302, 2416200356, 2519192476, 2621586005, 2723380255, 2824574509, 2925168015, 3025159987, 3124549604,
  3223336004, 3321518286, 3419095505, 3516066670, 3612430741, 3708186625, 3803333171, 3897869168, 3991793336, 4085104321,
  4177800686, 4269880902, 4361343333, 4452186214, 4542410912, 4632018776, 4721011138, 4809389312, 4897154952, 4984309860,
  5070855280, 5156792438, 5242122517, 5326846707, 5410966180, 5494482092, 5577395579, 5659707735, 5741419662, 5822532444,
  5903047147, 5982964819, 6062286465, 6141013044, 6219145551, 6296685016, 6373632345, 6449988397, 6525754124, 6600930430,
  6675518231, 6749518562, 6822932245, 6895760055, 6968002777, 7039661235, 7110736178, 7181228335, 7251138417, 7320467117,
  7389215108, 7457383076, 7524971686, 7591981556, 7658413283, 7724267477, 7789544729, 7854245671, 7918370855, 7981920719,
  8044895745, 8107296394, 8169123654, 8230377491, 8291058340, 8351166616, 8410702712, 8469667003, 8528059842, 8585881561,
  8643132473, 8699812835, 8755922918, 8811462971, 8866433221, 8920833876, 8974665120, 9027927080, 9080619897, 9132743690,
  9184298556, 9235284568, 9285701740, 9335550100, 9384829653, 9433540380, 9481682239, 9529255163, 9576259061, 9622693817,
  9668559251, 9713855198, 9758581467, 9802737842, 9846324080, 9889339912, 9931785552, 9973661612, 10014967644, 10055703260,
  10095867956, 10135461198, 10174482513, 10212931307, 10250806957, 10288109361, 10324837830, 10360991642, 10396570043, 10431572246,
  10465997431, 10499844743, 10533113392, 10565802452, 10597910961, 10629437920, 10660382398, 10690743319, 10720519568, 10749710099,
  10778313716, 10806329514, 10833756323, 10860592814, 10886837613, 10912489302, 10937546414, 10962007555, 10985871161, 11009135616,
  11031799253, 11053860350, 11075317261, 11096168153, 11116411133, 11136044249, 11155065686, 11173473471, 11191265261, 11208438963,
  11224992342, 11240922960, 11256228544, 11270906483, 11284954388, 11298369451, 11311149003, 11323290224, 11334790189, 11345645896,
  11355854220, 11365411905, 11374315606, 11382561858, 11390147073, 11397067548, 11403319411, 11408898789, 11413801511, 11418023244,
  11421559485, 11424405548, 11426556553, 11428007416, 11428752829, 11428787249, 11428104880, 11426699716, 11424565368, 11421695124,
  11418081920, 11413718305, 11408596400, 11402707857, 11396043801, 11388594793, 11380350683, 11371300558, 11361432622, 11350734038,
  11339190742, 11326787160, 11313505859, 11299327021, 11284226806, 11268742226, 11252871577, 11236613127, 11219965136, 11202987443,
  11185707293, 11168030266, 11149954559, 11131474083, 11112591264, 11093304242, 11073611136, 11053510046, 11032994665, 11012067444,
  10990726423, 10968969619, 10946795031, 10924196114, 10901166237, 10877712444, 10853841861, 10829533876, 10804781631, 10779601674,
  10753987112, 10727940485, 10701483483, 10674580330, 10647223882, 10619416630, 10591166003, 10562459795, 10533295576, 10503670877,
  10473583221, 10443030089, 10412014034, 10380532508, 10348577757, 10316147125, 10283243200, 10249863293, 10216015325, 10181685913,
  10146856070, 10111533736, 10075716027, 10039493635, 10002692257, 9965392176, 9927590378, 9889283806, 9850469363, 9811143907,
  9771304253, 9730947171, 9690063484, 9648655775, 9606720673, 9564254757, 9521254557, 9477716549, 9433630968, 9389000382,
  9343821106, 9298089411, 9251801485, 9204947001, 9157528515, 9109542058, 9060983571, 9011848941, 8962133988, 8911834465,
  8860946050, 8809457425, 8757371058, 8704682406, 8651386845, 8597479670, 8542956095, 8487899020, 8432376818, 8376208144,
  8319402605, 8261939917, 8203814573, 8145036354, 8085584166, 8025452209, 7964729593, 7903315119, 7841202599, 7778385750,
  7714858127, 7650613166, 7585644183, 7519961467, 7453540848, 7386375196, 7318457186, 7249797364, 7180370040, 7110167415,
  7039200188, 6967441411, 6894940266, 6821649884, 6747541998, 6672607592, 6596837376, 6520221842, 6442772087, 6364457186,
  6285266845, 6205190509, 6124217284, 6042358466, 5959580025, 5875870089, 5791216453, 5705640841, 5619114084, 5531570781,
  5443051460, 5353529627, 5262968147, 5171392855, 5078743568, 4985055685, 4890254784, 4794362039, 4697348629, 4599193701,
  4499881313, 4399387157, 4297685720, 4194758066, 4090580520, 3985128539, 3878378353, 3770297601, 3660882194, 3550076744,
  3437849361, 3324166421, 3208992118, 3092288180, 2974014742, 2854128156, 2732582894, 2609329504, 2484326414, 2357501621,
  2228793167, 2098133845, 1965449929, 1830660493, 1693676836, 1554400072, 1412724249, 1268517795, 1121639149, 971925440,
  819186060, 663197055, 503684617, 340313385, 172655731, 0]

private def c172_out : List Nat :=
[0, 116036729, 231484163, 346342065, 460610183, 574288251, 687375989, 799873100, 911779273, 1023094179,
  1133817473, 1243948793, 1353487758, 1462433969, 1570787007, 1678546433, 1785711789, 1892282595, 1998258348, 2103638523,
  2208422569, 2312609912, 2416199949, 2519192053, 2621585566, 2723379800, 2824574038, 2925167528, 3025159485, 3124549086,
  3223335471, 3321517738, 3419094942, 3516066092, 3612430148, 3708186017, 3803332549, 3897868532, 3991792686, 4085103657,
  4177800009, 4269880212, 4361342630, 4452185498, 4542410183, 4632018034, 4721010384, 4809388546, 4897154174, 4984309070,
  5070854479, 5156791625, 5242121692, 5326845870, 5410965332, 5494481233, 5577394709, 5659706855, 5741418772, 5822531544,
  5903046237, 5982963899, 6062285535, 6141012104, 6219144601, 6296684057, 6373631377, 6449987420, 6525753138, 6600929435,
  6675517227, 6749517549, 6822931223, 6895759025, 6968001739, 7039660190, 7110735125, 7181227274, 7251137349, 7320466042,
  7389214026, 7457381987, 7524970590, 7591980453, 7658412174, 7724266362, 7789543607, 7854244543, 7918369721, 7981919579,
  8044894599, 8107295243, 8169122497, 8230376329, 8291057173, 8351165444, 8410701535, 8469665821, 8528058655, 8585880370,
  8643131278, 8699811636, 8755921715, 8811461763, 8866432009, 8920832660, 8974663900, 9027925856, 9080618670, 9132742460,
  9184297323, 9235283332, 9285700501, 9335548858, 9384828408, 9433539132, 9481680988, 9529253909, 9576257804, 9622692558,
  9668557990, 9713853935, 9758580202, 9802736575, 9846322811, 9889338641, 9931784280, 9973660338, 10014966369, 10055701984,
  10095866679, 10135459920, 10174481234, 10212930027, 10250805677, 10288108081, 10324836550, 10360990362, 10396568763, 10431570966,
  10465996151, 10499843463, 10533112112, 10565801172, 10597909681, 10629436641, 10660381120, 10690742042, 10720518292, 10749708824,
  10778312442, 10806328241, 10833755051, 10860591543, 10886836344, 10912488034, 10937545147, 10962006290, 10985869898, 11009134355,
  11031797994, 11053859093, 11075316006, 11096166900, 11116409882, 11136043000, 11155064439, 11173472226, 11191264018, 11208437723,
  11224991105, 11240921726, 11256227313, 11270905255, 11284953163, 11298368229, 11311147785, 11323289010, 11334788978, 11345644688,
  11355853015, 11365410704, 11374314409, 11382560664, 11390145883, 11397066362, 11403318229, 11408897612, 11413800339, 11418022077,
  11421558322, 11424404390, 11426555400, 11428006268, 11428751685, 11428786110, 11428103745, 11426698586, 11424564243, 11421694004,
  11418080805, 11413717195, 11408595295, 11402706757, 11396042706, 11388593703, 11380349599, 11371299480, 11361431549, 11350732970,
  11339189680, 11326786104, 11313504809, 11299325977, 11284225768, 11268741194, 11252870551, 11236612107, 11219964122, 11202986435,
  11185706291, 11168029270, 11149953569, 11131473099, 11112590286, 11093303270, 11073610170, 11053509087, 11032993712, 11012066497,
  10990725482, 10968968684, 10946794102, 10924195191, 10901165320, 10877711533, 10853840956, 10829532977, 10804780738, 10779600787,
  10753986231, 10727939610, 10701482614, 10674579467, 10647223025, 10619415779, 10591165158, 10562458956, 10533294743, 10503670050,
  10473582400, 10443029274, 10412013225, 10380531705, 10348576960, 10316146334, 10283242415, 10249862514, 10216014552, 10181685146,
  10146855310, 10111532982, 10075715279, 10039492893, 10002691521, 9965391446, 9927589654, 9889283088, 9850468651, 9811143201,
  9771303553, 9730946478, 9690062797, 9648655094, 9606719998, 9564254088, 9521253894, 9477715892, 9433630317, 9388999737,
  9343820467, 9298088778, 9251800858, 9204946380, 9157527900, 9109541449, 9060982968, 9011848344, 8962133397, 8911833880,
  8860945472, 8809456853, 8757370492, 8704681846, 8651386291, 8597479122, 8542955553, 8487898484, 8432376288, 8376207620,
  8319402087, 8261939405, 8203814067, 8145035854, 8085583672, 8025451721, 7964729111, 7903314643, 7841202129, 7778385286,
  7714857669, 7650612715, 7585643738, 7519961029, 7453540416, 7386374770, 7318456766, 7249796950, 7180369632, 7110167013,
  7039199792, 6967441021, 6894939883, 6821649507, 6747541628, 6672607228, 6596837018, 6520221490, 6442771741, 6364456846,
  6285266511, 6205190182, 6124216963, 6042358151, 5959579716, 5875869786, 5791216156, 5705640550, 5619113799, 5531570502,
  5443051187, 5353529360, 5262967886, 5171392600, 5078743319, 4985055442, 4890254547, 4794361808, 4697348404, 4599193482,
  4499881100, 4399386950, 4297685519, 4194757871, 4090580331, 3985128356, 3878378176, 3770297430, 3660882029, 3550076585,
  3437849208, 3324166274, 3208991977, 3092288045, 2974014613, 2854128033, 2732582777, 2609329393, 2484326309, 2357501522,
  2228793074, 2098133759, 1965449849, 1830660420, 1693676769, 1554400011, 1412724194, 1268517747, 1121639107, 971925404,
  819186030, 663197031, 503684599, 340313373, 172655725, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 385 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 255 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 72054240 72612800 1000000 tailC_130_1024 255 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 148311365598 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    148311365598 * 558560 ^ 40 ≤ 12 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 12 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 385, (runPrimalTours 385 130 1024 40 (gsInitList180 385)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 385) (b := 130) (epsP := 1024) (s_sub_b := 255) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 72054240) (bp := 72612800) (p := 558560) (q := 1000000)
    (D := 1000000000) (A := 148311365598) (B := 12) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 385 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 213) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 385 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 213) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 385 172 44000 17 u130 = c172_out := by
  have ha0 : runPrimalTours 385 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 385 172 44000 17 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 385 172 44000 t u130) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 385 172 44000 14 3 u130).trans
        ((congrArg (runPrimalTours 385 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 385 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 385 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 116036728 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 385 W14_D_FIN W14_EPS_172 (runCone 385 w14OuterCone c172_out) = 116036728 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 116036728 D24 (31759210 * 31759210) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 385 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 385 385 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 385 385 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 385, (gsSchedUQ24_180 385 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 385 w14OuterStages = (runPrimalTours 385 172 W14_EPS_172 17 (runPrimalTours 385 130 W14_EPS_PRE 40 (gsInitList180 385))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 385 w14OuterStages = (runPrimalTours 385 172 44000 17 (runPrimalTours 385 130 1024 40 (gsInitList180 385))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 385 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 385) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 385) (le_refl 385)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 385) (le_refl 385)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 116036728 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 385 W14_D_FIN W14_EPS_172
            (runCone 385 w14OuterCone (gsSchedUQ24_180 385 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 385 W14_D_FIN W14_EPS_172 (runCone 385 w14OuterCone c172_out) := hmono_n
      _ = 116036728 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((116036728 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((31759210 * 31759210 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
