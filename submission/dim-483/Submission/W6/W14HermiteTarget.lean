import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 483` Hermite Multiplier (`gamma = 738667 / 10000 = 73.866700`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 171x4 -> 172x22` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `144359878` (`gamma_exact = 73.866516 <= 73.866700`).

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
def W14_GAMMA_NUM : Nat := 738667
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 171 4 W14_EPS_172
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
[0, 1217478016, 2429904256, 3637278720, 4839601408, 6036872320, 7229091456, 8416258816, 9598374400, 10775438208,
  11947450240, 13114410496, 14276318976, 15433175680, 16584980608, 17731733760, 18873435136, 20010084736, 21141682560, 22268228608,
  23389722880, 24506165376, 25617556096, 26723895040, 27825182208, 28921417600, 30012601216, 31098733056, 32179813120, 33255841408,
  34326817920, 35392742656, 36453615616, 37509436800, 38560206208, 39605923840, 40646589696, 41682203776, 42712766080, 43738276608,
  44758735360, 45774142336, 46784497536, 47789800960, 48790052608, 49785252480, 50775400576, 51760496896, 52740541440, 53715534208,
  54685475200, 55650364416, 56610201856, 57564987520, 58514721408, 59459403520, 60399033856, 61333612416, 62263139200, 63187614208,
  64107037440, 65021408896, 65930728576, 66834996480, 67734212608, 68628376960, 69517489536, 70401550336, 71280559360, 72154516608,
  73023422080, 73887275776, 74746077696, 75599827840, 76448526208, 77292172800, 78130767616, 78964310656, 79792801920, 80616241408,
  81434629120, 82247965056, 83056249216, 83859481600, 84657662208, 85450791040, 86238868096, 87021893376, 87799866880, 88572788608,
  89340658560, 90103476736, 90861243136, 91613957760, 92361620608, 93104231680, 93841790976, 94574298496, 95301754240, 96024158208,
  96741510400, 97453810816, 98161059456, 98863256320, 99560401408, 100252494720, 100939536256, 101621526016, 102298464000, 102970350208,
  103637184640, 104298967296, 104955698176, 105607377280, 106254004608, 106895580160, 107532103936, 108163575936, 108789996160, 109411364608,
  110027681280, 110638946176, 111245159296, 111846320640, 112442430208, 113033488000, 113619494016, 114200448256, 114776350720, 115347201408,
  115913000320, 116473747456, 117029442816, 117580086400, 118125678208, 118666218240, 119201706496, 119732142976, 120257527680, 120777860608,
  121293141760, 121803371136, 122308548736, 122808674560, 123303748608, 123793770880, 124278741376, 124758660096, 125233527040, 125703342208,
  126168105600, 126627817216, 127082477056, 127532085120, 127976641408, 128416145920, 128850598656, 129279999616, 129704348800, 130123646208,
  130537891840, 130947085696, 131351227776, 131750318080, 132144356608, 132533343360, 132917278336, 133296161536, 133669992960, 134038772608,
  134402500480, 134761176576, 135114800896, 135463373440, 135806894208, 136145363200, 136478780416, 136807145856, 137130459520, 137448721408,
  137761931520, 138070089856, 138373196416, 138671251200, 138964254208, 139252205440, 139535104896, 139812952576, 140085748480, 140353492608,
  140616184960, 140873825536, 141126414336, 141373951360, 141616436608, 141853870080, 142086251776, 142313581696, 142535859840, 142753086208,
  142965260800, 143172383616, 143374454656, 143571473920, 143763441408, 143950357120, 144132221056, 144309033216, 144480793600, 144647502208,
  144809159040, 144965764096, 145117317376, 145263818880, 145405268608, 145541666560, 145673012736, 145799307136, 145920549760, 146036740608,
  146147879680, 146253966976, 146355002496, 146450986240, 146541918208, 146627798400, 146708626816, 146784403456, 146855128320, 146920801408,
  146981422720, 147036992256, 147087510016, 147132976000, 147173390208, 147208752640, 147239063296, 147264322176, 147284529280, 147299684608,
  147309788160, 147314839936, 147314839936, 147309788160, 147299684608, 147284529280, 147264322176, 147239063296, 147208752640, 147173390208,
  147132976000, 147087510016, 147036992256, 146981422720, 146920801408, 146855128320, 146784403456, 146708626816, 146627798400, 146541918208,
  146450986240, 146355002496, 146253966976, 146147879680, 146036740608, 145920549760, 145799307136, 145673012736, 145541666560, 145405268608,
  145263818880, 145117317376, 144965764096, 144809159040, 144647502208, 144480793600, 144309033216, 144132221056, 143950357120, 143763441408,
  143571473920, 143374454656, 143172383616, 142965260800, 142753086208, 142535859840, 142313581696, 142086251776, 141853870080, 141616436608,
  141373951360, 141126414336, 140873825536, 140616184960, 140353492608, 140085748480, 139812952576, 139535104896, 139252205440, 138964254208,
  138671251200, 138373196416, 138070089856, 137761931520, 137448721408, 137130459520, 136807145856, 136478780416, 136145363200, 135806894208,
  135463373440, 135114800896, 134761176576, 134402500480, 134038772608, 133669992960, 133296161536, 132917278336, 132533343360, 132144356608,
  131750318080, 131351227776, 130947085696, 130537891840, 130123646208, 129704348800, 129279999616, 128850598656, 128416145920, 127976641408,
  127532085120, 127082477056, 126627817216, 126168105600, 125703342208, 125233527040, 124758660096, 124278741376, 123793770880, 123303748608,
  122808674560, 122308548736, 121803371136, 121293141760, 120777860608, 120257527680, 119732142976, 119201706496, 118666218240, 118125678208,
  117580086400, 117029442816, 116473747456, 115913000320, 115347201408, 114776350720, 114200448256, 113619494016, 113033488000, 112442430208,
  111846320640, 111245159296, 110638946176, 110027681280, 109411364608, 108789996160, 108163575936, 107532103936, 106895580160, 106254004608,
  105607377280, 104955698176, 104298967296, 103637184640, 102970350208, 102298464000, 101621526016, 100939536256, 100252494720, 99560401408,
  98863256320, 98161059456, 97453810816, 96741510400, 96024158208, 95301754240, 94574298496, 93841790976, 93104231680, 92361620608,
  91613957760, 90861243136, 90103476736, 89340658560, 88572788608, 87799866880, 87021893376, 86238868096, 85450791040, 84657662208,
  83859481600, 83056249216, 82247965056, 81434629120, 80616241408, 79792801920, 78964310656, 78130767616, 77292172800, 76448526208,
  75599827840, 74746077696, 73887275776, 73023422080, 72154516608, 71280559360, 70401550336, 69517489536, 68628376960, 67734212608,
  66834996480, 65930728576, 65021408896, 64107037440, 63187614208, 62263139200, 61333612416, 60399033856, 59459403520, 58514721408,
  57564987520, 56610201856, 55650364416, 54685475200, 53715534208, 52740541440, 51760496896, 50775400576, 49785252480, 48790052608,
  47789800960, 46784497536, 45774142336, 44758735360, 43738276608, 42712766080, 41682203776, 40646589696, 39605923840, 38560206208,
  37509436800, 36453615616, 35392742656, 34326817920, 33255841408, 32179813120, 31098733056, 30012601216, 28921417600, 27825182208,
  26723895040, 25617556096, 24506165376, 23389722880, 22268228608, 21141682560, 20010084736, 18873435136, 17731733760, 16584980608,
  15433175680, 14276318976, 13114410496, 11947450240, 10775438208, 9598374400, 8416258816, 7229091456, 6036872320, 4839601408,
  3637278720, 2429904256, 1217478016, 0]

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
[0, 174580836, 348441723, 521582657, 694003635, 865704655, 1036685717, 1206946822, 1376487972, 1545309171,
  1713410425, 1880791742, 2047453130, 2213394599, 2378616160, 2543117827, 2706899615, 2869961539, 3032303618, 3193925870,
  3354828316, 3515010978, 3674473879, 3833217044, 3991240498, 4148544269, 4305128384, 4460992874, 4616137768, 4770563099,
  4924268899, 5077255201, 5229522040, 5381069452, 5531897472, 5682006137, 5831395485, 5980065554, 6128016382, 6275248009,
  6421760474, 6567553816, 6712628075, 6856983292, 7000619506, 7143536757, 7285735084, 7427214527, 7567975125, 7708016916,
  7847339938, 7985944228, 8123829823, 8260996757, 8397445065, 8533174780, 8668185933, 8802478554, 8936052671, 9068908311,
  9201045499, 9332464257, 9463164605, 9593146561, 9722410139, 9850955352, 9978782210, 10105890718, 10232280879, 10357952691,
  10482906150, 10607141247, 10730657969, 10853456297, 10975536209, 11096897678, 11217540670, 11337465147, 11456671063, 11575158368,
  11692927004, 11809976906, 11926308002, 12041920211, 12156813446, 12270987610, 12384442596, 12497178288, 12609194560, 12720491275,
  12831068284, 12940925425, 13050062524, 13158479393, 13266175827, 13373151606, 13479406491, 13584940262, 13689752718, 13793843674,
  13897212961, 13999860427, 14101785935, 14202989369, 14303470624, 14403229609, 14502266248, 14600580479, 14698172253, 14795041535,
  14891188303, 14986612547, 15081314269, 15175293482, 15268550212, 15361084494, 15452896375, 15543985913, 15634353173, 15723998231,
  15812921173, 15901122092, 15988601090, 16075358277, 16161393770, 16246707694, 16331300181, 16415171369, 16498321403, 16580750434,
  16662458617, 16743446113, 16823713088, 16903259712, 16982086160, 17060192609, 17137579241, 17214246245, 17290193824, 17365422180,
  17439931519, 17513722046, 17586793967, 17659147488, 17730782816, 17801700155, 17871899715, 17941381704, 18010146328, 18078193790,
  18145524291, 18212138029, 18278035199, 18343215992, 18407680595, 18471429191, 18534461958, 18596779070, 18658380695, 18719266995,
  18779438126, 18838894238, 18897635477, 18955661983, 19012973886, 19069571309, 19125454365, 19180623158, 19235077784, 19288818327,
  19341844862, 19394157452, 19445756148, 19496640990, 19546812006, 19596269210, 19645012603, 19693042173, 19740357895, 19786959725,
  19832847606, 19878021463, 19922481205, 19966226724, 20009257891, 20051574562, 20093176570, 20134063729, 20174235832, 20213692650,
  20252433932, 20290459402, 20327768760, 20364361680, 20400237810, 20435396770, 20469838153, 20503561520, 20536566404, 20568852304,
  20600418686, 20631264981, 20661390583, 20690794848, 20719477090, 20747436583, 20774672556, 20801184191, 20826970623, 20852030935,
  20876364156, 20899969258, 20922845152, 20944990683, 20966404630, 20987085696, 21007032507, 21026243604, 21044717435, 21062452349,
  21079446585, 21095698262, 21111205363, 21125965718, 21139976983, 21153236604, 21165746703, 21177509448, 21188526887, 21198800907,
  21208333440, 21217126382, 21225182312, 21232502448, 21239088617, 21244942608, 21250066173, 21254461027, 21258128848, 21261071275,
  21263289911, 21264786276, 21265561897, 21265618265, 21264956832, 21263579014, 21261486186, 21258679640, 21255160677, 21250930559,
  21245990511, 21240341717, 21233985275, 21226922293, 21219153841, 21210680948, 21201504604, 21191625760, 21181045326, 21169764173,
  21157783077, 21145102828, 21131724175, 21117647825, 21102874444, 21087404656, 21071239718, 21054381402, 21036830074, 21018586169,
  20999649964, 20980021690, 20959701653, 20938689994, 20916986809, 20894592877, 20871508194, 20847732708, 20823266319, 20798108879,
  20772260190, 20745720004, 20718488155, 20690564292, 20661948011, 20632638856, 20602636456, 20571940244, 20540549598, 20508463984,
  20475682663, 20442205282, 20408031130, 20373159283, 20337588755, 20301318497, 20264347395, 20226674429, 20188298348, 20149217833,
  20109431493, 20068937864, 20027735582, 19985823029, 19943198511, 19899860251, 19855806654, 19811035914, 19765545734, 19719334148,
  19672399001, 19624737869, 19576348545, 19527228378, 19477375008, 19426785521, 19375457190, 19323387087, 19270572145, 19217009200,
  19162694924, 19107625820, 19051798271, 18995208508, 18937852601, 18879726469, 18820825812, 18761146334, 18700683345, 18639431947,
  18577387021, 18514543214, 18450894918, 18386436263, 18321161090, 18255062938, 18188135015, 18120370263, 18051761125, 17982299628,
  17911977344, 17840785344, 17768714147, 17695753665, 17621893130, 17547121043, 17471424987, 17394791556, 17317206199, 17238653020,
  17159114532, 17078571293, 16997001460, 16914380123, 16830677584, 16746499397, 16661853484, 16576726466, 16491099358, 16404980103,
  16318365819, 16231347202, 16143749951, 16055654352, 15967057394, 15877956024, 15788347146, 15698227622, 15607594271, 15516443866,
  15424767233, 15332566959, 15239839675, 15146581965, 15052790361, 14958461343, 14863585150, 14768164354, 14672195273, 14575674182,
  14478597273, 14380954224, 14282747594, 14183973419, 14084627643, 13984706158, 13884204789, 13783119293, 13681445353, 13579171655,
  13476300673, 13372827868, 13268748621, 13164058232, 13058751920, 12952912591, 12846608623, 12739658677, 12632072366, 12523829411,
  12414924312, 12305366856, 12195135955, 12084225815, 11972725554, 11860533978, 11747644908, 11634052066, 11519749016, 11404729202,
  11288985946, 11172529546, 11055335840, 10937397706, 10818707828, 10699276760, 10579078823, 10458106227, 10336369680, 10213842243,
  10090573110, 9966515422, 9841640924, 9715940610, 9589405202, 9462025204, 9333811726, 9204733857, 9074781315, 8943943560,
  8812209711, 8679591080, 8546053652, 8411585572, 8276174651, 8139842631, 8002560362, 7864262461, 7724989476, 7584714935,
  7443401723, 7301075699, 7157676703, 7013240159, 6867691671, 6721052441, 6573293677, 6424394557, 6274339170, 6123103243,
  5970661299, 5816994440, 5662079032, 5505890576, 5348405347, 5189591034, 5029443601, 4867907717, 4704951553, 4540541550,
  4374641975, 4207214633, 4038219745, 3867613755, 3695351238, 3521382855, 3345667160, 3168132289, 2988716443, 2807352595,
  2623967222, 2438479635, 2250801408, 2060833981, 1868471792, 1673583747, 1476028882, 1275645093, 1072242796, 865599469,
  655443452, 441442966, 223177546, 0]

private def eVec130 : List Nat :=
[0, 9803890, 19570197, 29298619, 38988859, 48640624, 58253621, 67827564, 77362166, 86857145,
  96312222, 105727120, 115101567, 124435291, 133728026, 142979506, 152189471, 161357662, 170483823, 179567702,
  188609049, 197607618, 206563164, 215475448, 224344230, 233169277, 241950357, 250687239, 259379699, 268027512,
  276630459, 285188323, 293700888, 302167942, 310589278, 318964689, 327293972, 335576927, 343813357, 352003066,
  360145864, 368241560, 376289970, 384290910, 392244198, 400149658, 408007114, 415816395, 423577329, 431289752,
  438953498, 446568406, 454134318, 461651077, 469118530, 476536527, 483904919, 491223561, 498492310, 505711027,
  512879573, 519997813, 527065616, 534082851, 541049391, 547965112, 554829890, 561643607, 568406146, 575117390,
  581777229, 588385552, 594942253, 601447225, 607900368, 614301580, 620650763, 626947824, 633192667, 639385204,
  645525346, 651613006, 657648101, 663630550, 669560273, 675437195, 681261239, 687032335, 692750411, 698415400,
  704027237, 709585856, 715091199, 720543204, 725941815, 731286977, 736578637, 741816747, 747001261, 752132137,
  757209340, 762232835, 767202593, 772118586, 776980794, 781789195, 786543776, 791244523, 795891428, 800484485,
  805023692, 809509050, 813940564, 818318239, 822642088, 826912122, 831128359, 835290818, 839399520, 843454492,
  847455760, 851403355, 855297311, 859137663, 862924451, 866657714, 870337498, 873963847, 877536811, 881056440,
  884522788, 887935912, 891295867, 894602716, 897856521, 901057346, 904205257, 907300325, 910342620, 913332215,
  916269185, 919153607, 921985561, 924765126, 927492385, 930167424, 932790328, 935361186, 937880087, 940347122,
  942762386, 945125972, 947437978, 949698500, 951907640, 954065497, 956172174, 958227776, 960232407, 962186175,
  964089187, 965941554, 967743385, 969494794, 971195894, 972846798, 974447624, 975998488, 977499508, 978950804,
  980352497, 981704706, 983007557, 984261171, 985465674, 986621191, 987727850, 988785777, 989795101, 990755951,
  991668459, 992532754, 993348969, 994117238, 994837693, 995510469, 996135701, 996713525, 997244077, 997727496,
  998163919, 998553485, 998896333, 999192602, 999442435, 999645972, 999803354, 999914724, 999980225, 1000000000,
  999974193, 999902949, 999786412, 999624727, 999418041, 999166500, 998870250, 998529438, 998144211, 997714718,
  997241106, 996723524, 996162121, 995557046, 994908448, 994216476, 993481282, 992703014, 991881824, 991017862,
  990111279, 989162226, 988170854, 987137316, 986061762, 984944345, 983785386, 982585205, 981344120, 980062444,
  978740490, 977378568, 975976986, 974536048, 973056057, 971537313, 969980116, 968384759, 966751538, 965080743,
  963372663, 961627585, 959845794, 958027572, 956173199, 954282954, 952357112, 950395947, 948399731, 946368734,
  944303223, 942203463, 940069718, 937902250, 935701317, 933467178, 931200087, 928900299, 926568064, 924203633,
  921807252, 919379168, 916919625, 914428864, 911907126, 909354649, 906771669, 904158422, 901515139, 898842052,
  896139391, 893407382, 890646252, 887856224, 885037521, 882190363, 879314969, 876411557, 873480342, 870521537,
  867535356, 864522008, 861481703, 858414648, 855321048, 852201109, 849055032, 845883018, 842685268, 839461979,
  836213347, 832939568, 829640834, 826317339, 822969272, 819596822, 816200177, 812779523, 809335045, 805866926,
  802375348, 798860491, 795322534, 791761655, 788178031, 784571836, 780943244, 777292428, 773619557, 769924803,
  766208332, 762470313, 758710911, 754930290, 751128614, 747306045, 743462743, 739598868, 735714578, 731810030,
  727885380, 723940783, 719976392, 715992359, 711988835, 707965971, 703923915, 699862815, 695782817, 691684066,
  687566707, 683430884, 679276737, 675104409, 670914038, 666705764, 662479724, 658236055, 653974893, 649696372,
  645400625, 641087786, 636757986, 632411354, 628048022, 623668116, 619271765, 614859095, 610430232, 605985299,
  601524422, 597047722, 592555321, 588047340, 583523899, 579000458, 574477017, 569953576, 565430135, 560906694,
  556383253, 551859812, 547336371, 542812930, 538289489, 533766048, 529242607, 524719166, 520195725, 515672284,
  511148843, 506625402, 502101961, 497578520, 493055079, 488531638, 484008197, 479484756, 474961315, 470437874,
  465914433, 461390992, 456867551, 452344110, 447820669, 443297228, 438773787, 434250346, 429726905, 425203464,
  420680023, 416156582, 411633141, 407109700, 402586259, 398062818, 393539377, 389015936, 384492495, 379969054,
  375445613, 370922172, 366398731, 361875290, 357351849, 352828408, 348304967, 343781526, 339258085, 334734644,
  330211203, 325687762, 321164321, 316640880, 312117439, 307593998, 303070557, 298547116, 294023675, 289500234,
  284976793, 280453352, 275929911, 271406470, 266883029, 262359588, 257836147, 253312706, 248789265, 244265824,
  239742383, 235218942, 230695501, 226172060, 221648619, 217125178, 212601737, 208078296, 203554855, 199031414,
  194507973, 189984532, 185461091, 180937650, 176414209, 171890768, 167367327, 162843886, 158320445, 153797004,
  149273563, 144750122, 140226681, 135703240, 131179799, 126656358, 122132917, 117609476, 113086035, 108562594,
  104039153, 99515712, 94992271, 90468830, 85945389, 81421948, 76898507, 72375066, 67851625, 63328184,
  58804743, 54281302, 49757861, 45234420, 40710978, 36187536, 31664094, 27140652, 22617210, 18093768,
  13570326, 9046884, 4523442, 0]

private def u130 : List Nat :=
[0, 174580837, 348441724, 521582658, 694003636, 865704656, 1036685718, 1206946823, 1376487973, 1545309172,
  1713410426, 1880791743, 2047453131, 2213394600, 2378616161, 2543117828, 2706899616, 2869961540, 3032303619, 3193925871,
  3354828317, 3515010979, 3674473880, 3833217045, 3991240499, 4148544270, 4305128385, 4460992875, 4616137769, 4770563100,
  4924268900, 5077255202, 5229522041, 5381069453, 5531897473, 5682006138, 5831395486, 5980065555, 6128016383, 6275248010,
  6421760475, 6567553817, 6712628076, 6856983293, 7000619507, 7143536758, 7285735085, 7427214528, 7567975126, 7708016917,
  7847339939, 7985944229, 8123829824, 8260996758, 8397445066, 8533174781, 8668185934, 8802478555, 8936052672, 9068908312,
  9201045500, 9332464258, 9463164606, 9593146562, 9722410140, 9850955353, 9978782211, 10105890719, 10232280880, 10357952692,
  10482906151, 10607141248, 10730657970, 10853456298, 10975536210, 11096897679, 11217540671, 11337465148, 11456671064, 11575158369,
  11692927005, 11809976907, 11926308003, 12041920212, 12156813447, 12270987611, 12384442597, 12497178289, 12609194561, 12720491276,
  12831068285, 12940925426, 13050062525, 13158479394, 13266175828, 13373151607, 13479406492, 13584940263, 13689752719, 13793843675,
  13897212962, 13999860428, 14101785936, 14202989370, 14303470625, 14403229610, 14502266249, 14600580480, 14698172254, 14795041536,
  14891188304, 14986612548, 15081314270, 15175293483, 15268550213, 15361084495, 15452896376, 15543985914, 15634353174, 15723998232,
  15812921174, 15901122093, 15988601091, 16075358278, 16161393771, 16246707695, 16331300182, 16415171370, 16498321404, 16580750435,
  16662458618, 16743446114, 16823713089, 16903259713, 16982086161, 17060192610, 17137579242, 17214246246, 17290193825, 17365422181,
  17439931520, 17513722047, 17586793968, 17659147489, 17730782817, 17801700156, 17871899716, 17941381705, 18010146329, 18078193791,
  18145524292, 18212138030, 18278035200, 18343215993, 18407680596, 18471429192, 18534461959, 18596779071, 18658380696, 18719266996,
  18779438127, 18838894239, 18897635478, 18955661984, 19012973887, 19069571310, 19125454366, 19180623159, 19235077785, 19288818328,
  19341844863, 19394157453, 19445756149, 19496640991, 19546812007, 19596269211, 19645012604, 19693042174, 19740357896, 19786959726,
  19832847607, 19878021464, 19922481206, 19966226725, 20009257892, 20051574563, 20093176571, 20134063730, 20174235833, 20213692651,
  20252433933, 20290459403, 20327768761, 20364361681, 20400237811, 20435396771, 20469838154, 20503561521, 20536566405, 20568852305,
  20600418687, 20631264982, 20661390584, 20690794849, 20719477091, 20747436584, 20774672557, 20801184192, 20826970624, 20852030936,
  20876364157, 20899969259, 20922845153, 20944990684, 20966404631, 20987085697, 21007032508, 21026243605, 21044717436, 21062452350,
  21079446586, 21095698263, 21111205364, 21125965719, 21139976984, 21153236605, 21165746704, 21177509449, 21188526888, 21198800908,
  21208333441, 21217126383, 21225182313, 21232502449, 21239088618, 21244942609, 21250066174, 21254461028, 21258128849, 21261071276,
  21263289912, 21264786277, 21265561898, 21265618266, 21264956833, 21263579015, 21261486187, 21258679641, 21255160678, 21250930560,
  21245990512, 21240341718, 21233985276, 21226922294, 21219153842, 21210680949, 21201504605, 21191625761, 21181045327, 21169764174,
  21157783078, 21145102829, 21131724176, 21117647826, 21102874445, 21087404657, 21071239719, 21054381403, 21036830075, 21018586170,
  20999649965, 20980021691, 20959701654, 20938689995, 20916986810, 20894592878, 20871508195, 20847732709, 20823266320, 20798108880,
  20772260191, 20745720005, 20718488156, 20690564293, 20661948012, 20632638857, 20602636457, 20571940245, 20540549599, 20508463985,
  20475682664, 20442205283, 20408031131, 20373159284, 20337588756, 20301318498, 20264347396, 20226674430, 20188298349, 20149217834,
  20109431494, 20068937865, 20027735583, 19985823030, 19943198512, 19899860252, 19855806655, 19811035915, 19765545735, 19719334149,
  19672399002, 19624737870, 19576348546, 19527228379, 19477375009, 19426785522, 19375457191, 19323387088, 19270572146, 19217009201,
  19162694925, 19107625821, 19051798272, 18995208509, 18937852602, 18879726470, 18820825813, 18761146335, 18700683346, 18639431948,
  18577387022, 18514543215, 18450894919, 18386436264, 18321161091, 18255062939, 18188135016, 18120370264, 18051761126, 17982299629,
  17911977345, 17840785345, 17768714148, 17695753666, 17621893131, 17547121044, 17471424988, 17394791557, 17317206200, 17238653021,
  17159114533, 17078571294, 16997001461, 16914380124, 16830677585, 16746499398, 16661853485, 16576726467, 16491099359, 16404980104,
  16318365820, 16231347203, 16143749952, 16055654353, 15967057395, 15877956025, 15788347147, 15698227623, 15607594272, 15516443867,
  15424767234, 15332566960, 15239839676, 15146581966, 15052790362, 14958461344, 14863585151, 14768164355, 14672195274, 14575674183,
  14478597274, 14380954225, 14282747595, 14183973420, 14084627644, 13984706159, 13884204790, 13783119294, 13681445354, 13579171656,
  13476300674, 13372827869, 13268748622, 13164058233, 13058751921, 12952912592, 12846608624, 12739658678, 12632072367, 12523829412,
  12414924313, 12305366857, 12195135956, 12084225816, 11972725555, 11860533979, 11747644909, 11634052067, 11519749017, 11404729203,
  11288985947, 11172529547, 11055335841, 10937397707, 10818707829, 10699276761, 10579078824, 10458106228, 10336369681, 10213842244,
  10090573111, 9966515423, 9841640925, 9715940611, 9589405203, 9462025205, 9333811727, 9204733858, 9074781316, 8943943561,
  8812209712, 8679591081, 8546053653, 8411585573, 8276174652, 8139842632, 8002560363, 7864262462, 7724989477, 7584714936,
  7443401724, 7301075700, 7157676704, 7013240160, 6867691672, 6721052442, 6573293678, 6424394558, 6274339171, 6123103244,
  5970661300, 5816994441, 5662079033, 5505890577, 5348405348, 5189591035, 5029443602, 4867907718, 4704951554, 4540541551,
  4374641976, 4207214634, 4038219746, 3867613756, 3695351239, 3521382856, 3345667161, 3168132290, 2988716444, 2807352596,
  2623967223, 2438479636, 2250801409, 2060833982, 1868471793, 1673583748, 1476028883, 1275645094, 1072242797, 865599470,
  655443453, 441442967, 223177547, 0]

private def c171_out : List Nat :=
[0, 148609429, 296603398, 443981882, 590744862, 736892325, 882424262, 1027340672, 1171641557, 1315326925,
  1458396789, 1600851168, 1742690084, 1883913564, 2024521640, 2164514348, 2303891729, 2442653828, 2580800693, 2718332377,
  2855248934, 2991550427, 3127236918, 3262308472, 3396765159, 3530607050, 3663834220, 3796446746, 3928444708, 4059828189,
  4190597272, 4320752044, 4450292593, 4579219010, 4707531386, 4835229815, 4962314391, 5088785210, 5214642369, 5339885966,
  5464516099, 5588532868, 5711936372, 5834726711, 5956903986, 6078468297, 6199419745, 6319758429, 6439484450, 6558597906,
  6677098896, 6794987517, 6912263866, 7028928039, 7144980130, 7260420235, 7375248453, 7489464883, 7603069619, 7716062754,
  7828444379, 7940214580, 8051373442, 8161921046, 8271857473, 8381182800, 8489897100, 8598000442, 8705492892, 8812374509,
  8918645350, 9024305466, 9129354904, 9233793706, 9337621909, 9440839543, 9543446635, 9645443204, 9746829264, 9847604824,
  9947769886, 10047324448, 10146268500, 10244602025, 10342324998, 10439437387, 10535939152, 10631830245, 10727110610, 10821780181,
  10915838885, 11009286638, 11102123349, 11194348915, 11285963223, 11376966153, 11467357572, 11557137336, 11646305290, 11734861267,
  11822805088, 11910136563, 11996855487, 12082961643, 12168454800, 12253334713, 12337601123, 12421253756, 12504292322, 12586716514,
  12668526011, 12749720472, 12830299540, 12910262840, 12989609976, 13068340534, 13146454080, 13223950158, 13300828290, 13377087975,
  13452728688, 13527749879, 13602150972, 13675931364, 13749090423, 13821627488, 13893541865, 13964832830, 14035499623, 14105541447,
  14174957467, 14243746807, 14311908548, 14379441724, 14446345320, 14512618269, 14578259445, 14643267660, 14707641658, 14771380110,
  14834481601, 14896944625, 14958767566, 15019948680, 15080489463, 15140391391, 15199655923, 15258284858, 15316280144, 15373643165,
  15430375288, 15486477835, 15541952135, 15596799498, 15651021215, 15704618560, 15757592761, 15809945054, 15861676655, 15912788763,
  15963282558, 16013159174, 16062419700, 16111065260, 16159097013, 16206515990, 16253323177, 16299519650, 16345106439, 16390084583,
  16434455242, 16478219358, 16521377828, 16563931558, 16605881491, 16647228494, 16687973415, 16728117081, 16767660301, 16806603865,
  16844948572, 16882695202, 16919844486, 16956397133, 16992353865, 17027715384, 17062482433, 17096655673, 17130235650, 17163222953,
  17195618151, 17227422340, 17258635591, 17289258443, 17319291415, 17348735004, 17377589687, 17405855919, 17433534135, 17460624748,
  17487128114, 17513044603, 17538374563, 17563118319, 17587276176, 17610848414, 17633835256, 17656236938, 17678053674, 17699285654,
  17719933044, 17739995950, 17759474492, 17778368765, 17796678842, 17814404769, 17831546569, 17848104239, 17864077751, 17879467011,
  17894271941, 17908492435, 17922128362, 17935179564, 17947645856, 17959527538, 17970825309, 17981538803, 17991667713, 18001211614,
  18010170052, 18018542633, 18026328842, 18033528132, 18040140482, 18046165278, 18051601874, 18056449591, 18060707716, 18064375502,
  18067452167, 18069936994, 18071829129, 18073127681, 18073831722, 18073940390, 18073452678, 18072367540, 18070683999, 18068400925,
  18065517483, 18062032568, 18057944917, 18053253221, 18047956125, 18042052226, 18035540194, 18028418526, 18020685668, 18012340012,
  18003379897, 17993803738, 17983609759, 17972796126, 17961360944, 17949302456, 17936618745, 17923307522, 17909366749, 17894794246,
  17879587626, 17863744670, 17847262818, 17830139732, 17812372654, 17793958964, 17774895891, 17755180556, 17734810005, 17713781158,
  17692090806, 17669735646, 17646712256, 17623017091, 17598646488, 17573596616, 17547863642, 17521443432, 17494331689, 17466523946,
  17438015551, 17408801656, 17378877209, 17348236931, 17316875309, 17284786572, 17251964740, 17218403447, 17184096001, 17149035358,
  17113214082, 17076624309, 17039257701, 17001105391, 16962157944, 16922405211, 16881836274, 16840439328, 16798201520, 16755108764,
  16711145455, 16666294118, 16620534879, 16573843819, 16526766690, 16479301760, 16431447289, 16383263116, 16334776486, 16285892979,
  16236610792, 16186923836, 16136834537, 16086341035, 16035441449, 15984133879, 15932412018, 15880278317, 15827730816, 15774767532,
  15721386464, 15667581067, 15613344710, 15558684437, 15503607374, 15448092909, 15392134184, 15335747747, 15278926705, 15221673598,
  15164010116, 15105900483, 15047337555, 14988323823, 14928866716, 14868954028, 14808583329, 14747752150, 14686458014, 14624698402,
  14562475867, 14499787861, 14436626630, 14372989518, 14308879113, 14244292726, 14179238278, 14113702386, 14047666063, 13981137249,
  13914113060, 13846684188, 13778676330, 13710169769, 13641161491, 13571648439, 13501627516, 13431095580, 13360049446, 13288485884,
  13216395717, 13143781528, 13070639946, 12996967550, 12922760870, 12848016382, 12772724321, 12696887255, 12620501499, 12543563324,
  12466068918, 12388007954, 12309382988, 12230190051, 12150425084, 12070083974, 11989162541, 11907656538, 11825561644, 11742866539,
  11659573692, 11575678560, 11491176519, 11406062864, 11320332809, 11234069254, 11147340572, 11059965418, 10971953399, 10883284231,
  10793952407, 10703967708, 10613309040, 10521970603, 10430041507, 10337420553, 10244101553, 10150078224, 10055344121, 9959892681,
  9863717218, 9766828023, 9669200924, 9570828792, 9471704302, 9371838000, 9271204196, 9169795091, 9067621384, 8964656127,
  8860948503, 8756451641, 8651137276, 8544996390, 8438019694, 8330197680, 8221541445, 8112020064, 8001623243, 7890340428,
  7778160723, 7665095425, 7551110504, 7436194088, 7320333972, 7203551880, 7085818643, 6967068860, 6847343059, 6726614746,
  6604846786, 6482065014, 6358209247, 6233314884, 6107307503, 5980208278, 5851988388, 5722626980, 5592108112, 5460407476,
  5327499559, 5193365425, 5057981399, 4921322938, 4783366272, 4644079040, 4503457153, 4361445223, 4218011360, 4073121940,
  3926741157, 3778830739, 3629350821, 3478257755, 3325506013, 3171046143, 3014836573, 2856805300, 2696890366, 2535024564,
  2371134168, 2205138252, 2036948115, 1866464871, 1693582568, 1518169635, 1340084509, 1159164320, 975218460, 788022975,
  597304057, 402726345, 203862211, 0]

private def c172_m0 : List Nat :=
[0, 144360382, 288126841, 431299439, 573878239, 715863310, 857254723, 998052554, 1138256881, 1277867787,
  1416885357, 1555309680, 1693140846, 1830378950, 1967024090, 2103076365, 2238535877, 2373402731, 2507677033, 2641358894,
  2774448425, 2906945738, 3038850947, 3170164168, 3300885519, 3431015118, 3560553085, 3689499541, 3817854608, 3945618409,
  4072791067, 4199372706, 4325363451, 4450763427, 4575572758, 4699791570, 4823419987, 4946458134, 5068906136, 5190764117,
  5312032200, 5432710507, 5552799160, 5672298281, 5791207988, 5909528401, 6027259636, 6144401809, 6260955034, 6376919423,
  6492295085, 6607082129, 6721280661, 6834890787, 6947912617, 7060346257, 7172191810, 7283449376, 7394119051, 7504200928,
  7613695096, 7722601639, 7830920641, 7938652181, 8045796334, 8152353169, 8258322750, 8363705138, 8468500386, 8572708544,
  8676329655, 8779363757, 8881810881, 8983671054, 9084944296, 9185630620, 9285730032, 9385242533, 9484168117, 9582506772,
  9680258479, 9777423210, 9874000929, 9969991592, 10065395148, 10160211535, 10254440685, 10348082518, 10441136945, 10533603869,
  10625483183, 10716774768, 10807478495, 10897594227, 10987121813, 11076061092, 11164411891, 11252174025, 11339347295, 11425931491,
  11511926389, 11597331752, 11682147329, 11766372853, 11850008044, 11933052605, 12015506225, 12097368576, 12178639312, 12259318071,
  12339404472, 12418898116, 12497798584, 12576105438, 12653818219, 12730936447, 12807459619, 12883387210, 12958718670, 13033453423,
  13107590868, 13181130377, 13254071292, 13326412925, 13398154559, 13469295443, 13539834791, 13609771780, 13679105550, 13747835200,
  13815959784, 13883478311, 13950389742, 14016692983, 14082386884, 14147470233, 14211941751, 14275800083, 14339043793, 14401671351,
  14463681121, 14525071338, 14585843370, 14645998566, 14705538257, 14764463758, 14822776722, 14880478952, 14937571692, 14994056167,
  15049933560, 15105205062, 15159871845, 15213935064, 15267395856, 15320255315, 15372514543, 15424174623, 15475236622, 15525701588,
  15575570525, 15624844393, 15673524186, 15721610936, 15769105547, 15816008879, 15862321883, 15908045465, 15953180539, 15997728141,
  16041689093, 16085064170, 16127854157, 16170059878, 16211682081, 16252721496, 16293178835, 16333054789, 16372350033, 16411065251,
  16449201110, 16486758226, 16523737198, 16560138635, 16595963127, 16631211308, 16665883729, 16699980828, 16733503086, 16766450966,
  16798825454, 16830626518, 16861854592, 16892510091, 16922593408, 16952104918, 16981044974, 17009413909, 17037212035, 17064439609,
  17091096902, 17117184163, 17142701620, 17167649480, 17192027927, 17215837088, 17239077105, 17261748096, 17283850158, 17305383365,
  17326347730, 17346743281, 17366570023, 17385827938, 17404516983, 17422637091, 17440188172, 17457170110, 17473582724, 17489425849,
  17504699294, 17519402843, 17533536254, 17547099257, 17560092067, 17572515295, 17584368494, 17595651275, 17606363134, 17616503538,
  17626072013, 17635067966, 17643490774, 17651340335, 17658615959, 17665316924, 17671442477, 17676991831, 17681964165, 17686358624,
  17690174419, 17693410624, 17696066276, 17698140377, 17699631996, 17700540056, 17700863443, 17700601111, 17699751863, 17698314795,
  17696288736, 17693672358, 17690464287, 17686663104, 17682267343, 17677275610, 17671686341, 17665497920, 17658708679, 17651316896,
  17643320927, 17634718937, 17625509034, 17615689265, 17605257816, 17594212714, 17582551616, 17570272429, 17557372917, 17543850643,
  17529703334, 17514928379, 17499523389, 17483485556, 17466812211, 17449500533, 17431547598, 17412950403, 17393705824, 17373810606,
  17353261402, 17332054748, 17310187057, 17287654624, 17264453578, 17240580046, 17216029857, 17190798678, 17164882006, 17138275155,
  17110973245, 17082971191, 17054263686, 17024845188, 16994709899, 16963851814, 16932264544, 16899941377, 16866875249, 16833058709,
  16798483878, 16763142408, 16727025424, 16690123487, 16652426447, 16613923392, 16574602524, 16534451007, 16493454777, 16451598261,
  16408864025, 16365232251, 16320679098, 16275741581, 16230417994, 16184706606, 16138605677, 16092175046, 16045441959, 15998311995,
  15950783351, 15902849938, 15854514181, 15805774221, 15756628178, 15707074151, 15657105833, 15606725675, 15555931716, 15504721975,
  15453094450, 15401042595, 15348559781, 15295653050, 15242329529, 15188568607, 15134363425, 15079730530, 15024663031, 14969163467,
  14913253527, 14856897436, 14800088050, 14742827861, 14685124296, 14626965150, 14568347993, 14509270357, 14449729764, 14389723694,
  14329254702, 14268320238, 14206912549, 14145028979, 14082672116, 14019839272, 13956538366, 13892756017, 13828473237, 13763697966,
  13698427319, 13632751990, 13566497675, 13499744657, 13432489921, 13364730412, 13296463031, 13227684637, 13158392045, 13088582026,
  13018245401, 12947384755, 12875996716, 12804077863, 12731624726, 12658633781, 12585095262, 12511011739, 12436379526, 12361194894,
  12285454030, 12209146609, 12132275186, 12054835792, 11976824368, 11898236801, 11819068911, 11739316450, 11658975098, 11578033536,
  11496494232, 11414352643, 11331604145, 11248244033, 11164267520, 11079757507, 10994782367, 10909160756, 10822902280, 10735986654,
  10648408373, 10560177217, 10471272092, 10381687197, 10291511644, 10200644232, 10109078774, 10016808987, 9923828426, 9830130528,
  9735708608, 9640572955, 9544699399, 9448080810, 9350709862, 9252597102, 9153716841, 9054061279, 8953641115, 8852429401,
  8750475319, 8647732000, 8544171177, 8439783834, 8334560681, 8228492209, 8121589516, 8013821678, 7905178400, 7795649127,
  7685222965, 7573911210, 7461679832, 7348516959, 7234410385, 7119381835, 7003402141, 6886405900, 6768433641, 6649458871,
  6529444453, 6408416224, 6286314000, 6163173180, 6038919342, 5913573660, 5787107313, 5659499448, 5530734122, 5400787029,
  5269632654, 5137252062, 5003621579, 4868716661, 4732513537, 4594979848, 4456111503, 4315853116, 4174172796, 4031036919,
  3886409679, 3740252804, 3592526428, 3443186904, 3292188704, 3139482377, 2985026350, 2828748619, 2670587228, 2510474969,
  2348338116, 2184095743, 2017659149, 1848929447, 1677800687, 1504141296, 1327809712, 1148643066, 966450748, 781008806,
  592043430, 399219260, 202108668, 0]

private def c172_out : List Nat :=
[0, 144359880, 288125841, 431297943, 573876250, 715860830, 857251755, 998049101, 1138252946, 1277863372,
  1416880465, 1555304313, 1693135007, 1830372642, 1967017315, 2103069126, 2238528177, 2373394572, 2507668418, 2641349826,
  2774438906, 2906935771, 3038840535, 3170153314, 3300874226, 3431003389, 3560540923, 3689486948, 3817841587, 3945604963,
  4072777199, 4199358419, 4325348747, 4450748309, 4575557229, 4699775633, 4823403645, 4946441390, 5068888993, 5190746577,
  5312014266, 5432692182, 5552780447, 5672279182, 5791188507, 5909508540, 6027239398, 6144381197, 6260934051, 6376898071,
  6492273368, 6607060050, 6721258223, 6834867993, 6947889469, 7060322758, 7172167963, 7283425184, 7394094517, 7504176055,
  7613669886, 7722576096, 7830894768, 7938625980, 8045769808, 8152326321, 8258295583, 8363677655, 8468472590, 8572680437,
  8676301240, 8779335037, 8881781860, 8983641735, 9084914681, 9185600712, 9285699834, 9385212048, 9484137348, 9582475722,
  9680227151, 9777391606, 9873969052, 9969959446, 10065362735, 10160178859, 10254407748, 10348049323, 10441103495, 10533570167,
  10625449231, 10716740569, 10807444053, 10897559544, 10987086893, 11076025937, 11164376504, 11252138409, 11339311453, 11425895426,
  11511890104, 11597295250, 11682110612, 11766335924, 11849970905, 11933015260, 12015468676, 12097330826, 12178601364, 12259279928,
  12339366137, 12418859591, 12497759872, 12576066542, 12653779142, 12730897192, 12807420189, 12883347607, 12958678897, 13033413483,
  13107550764, 13181090111, 13254030867, 13326372345, 13398113826, 13469254560, 13539793760, 13609730605, 13679064233, 13747793744,
  13815918192, 13883436586, 13950347886, 14016650999, 14082344775, 14147428002, 14211899400, 14275757615, 14339001210, 14401628656,
  14463638317, 14525028428, 14585800356, 14645955451, 14705495044, 14764420449, 14822733320, 14880435460, 14937528112, 14994012502,
  15049889813, 15105161235, 15159827940, 15213891084, 15267351804, 15320211193, 15372470353, 15424130368, 15475192304, 15525657210,
  15575526089, 15624799901, 15673479641, 15721566340, 15769060903, 15815964190, 15862277151, 15908000692, 15953135727, 15997683293,
  16041644211, 16085019256, 16127809213, 16170014907, 16211637085, 16252676478, 16293133796, 16333009732, 16372304960, 16411020164,
  16449156011, 16486713117, 16523692081, 16560093512, 16595918001, 16631166180, 16665838601, 16699935703, 16733457966, 16766405853,
  16798780350, 16830581425, 16861809512, 16892465026, 16922548360, 16952059889, 16980999966, 17009368924, 17037167075, 17064394676,
  17091051998, 17117139290, 17142656779, 17167604673, 17191983156, 17215792355, 17239032412, 17261703445, 17283805551, 17305338803,
  17326303215, 17346698815, 17366525608, 17385783576, 17404472675, 17422592839, 17440143978, 17457125975, 17473538650, 17489381838,
  17504655348, 17519358964, 17533492443, 17547055516, 17560048398, 17572471699, 17584324973, 17595607831, 17606319769, 17616460253,
  17626028810, 17635024846, 17643447739, 17651297386, 17658573098, 17665274153, 17671399797, 17676949243, 17681921671, 17686316226,
  17690132118, 17693368421, 17696024173, 17698098376, 17699590098, 17700498263, 17700821756, 17700559531, 17699710392, 17698273434,
  17696247487, 17693631222, 17690423266, 17686622199, 17682226555, 17677234941, 17671645792, 17665457492, 17658668374, 17651276716,
  17643280872, 17634679009, 17625469234, 17615649595, 17605218277, 17594173307, 17582512342, 17570233289, 17557333914, 17543811778,
  17529664607, 17514889792, 17499484943, 17483447252, 17466774051, 17449462518, 17431509729, 17412912682, 17393668252, 17373773184,
  17353224131, 17332017629, 17310150091, 17287617812, 17264416922, 17240543547, 17215993516, 17190762496, 17164845984, 17138239295,
  17110937547, 17082935657, 17054228317, 17024809985, 16994674863, 16963816946, 16932229845, 16899906848, 16866840892, 16833024525,
  16798449868, 16763108573, 16726991765, 16690090005, 16652393143, 16613890267, 16574569579, 16534418243, 16493422195, 16451565862,
  16408831810, 16365200221, 16320647255, 16275709924, 16230386523, 16184675321, 16138574578, 16092144133, 16045411232, 15998281454,
  15950752996, 15902819769, 15854484198, 15805744424, 15756598567, 15707044726, 15657076594, 15606696622, 15555902849, 15504693294,
  15453065955, 15401014286, 15348531658, 15295625113, 15242301778, 15188541042, 15134336046, 15079703338, 15024636025, 14969136647,
  14913226894, 14856870990, 14800061790, 14742801787, 14685098408, 14626939449, 14568322479, 14509245029, 14449704622, 14389698738,
  14329229932, 14268295655, 14206888153, 14145004770, 14082648093, 14019815435, 13956514715, 13892732552, 13828449958, 13763674873,
  13698404412, 13632729269, 13566475140, 13499722308, 13432467759, 13364708436, 13296441242, 13227663035, 13158370630, 13088560797,
  13018224359, 12947363899, 12875976046, 12804057379, 12731604428, 12658613669, 12585075337, 12510992000, 12436359973, 12361175527,
  12285434850, 12209127615, 12132256378, 12054817170, 11976805932, 11898218551, 11819050847, 11739298572, 11658957406, 11578016030,
  11496476912, 11414335509, 11331587197, 11248227271, 11164250944, 11079741118, 10994766164, 10909144739, 10822886449, 10735971010,
  10648392915, 10560161945, 10471257006, 10381672298, 10291496931, 10200629705, 10109064434, 10016794833, 9923814458, 9830116746,
  9735695012, 9640559545, 9544686175, 9448067772, 9350697011, 9252584438, 9153704363, 9054048987, 8953629009, 8852417481,
  8750463585, 8647720452, 8544159815, 8439772658, 8334549691, 8228481405, 8121578898, 8013811246, 7905168154, 7795639067,
  7685213091, 7573901522, 7461670330, 7348507643, 7234401256, 7119372893, 7003393385, 6886397331, 6768425259, 6649450675,
  6529436444, 6408408401, 6286306363, 6163165729, 6038912077, 5913566581, 5787100420, 5659492741, 5530727602, 5400780695,
  5269626506, 5137246101, 5003615804, 4868711072, 4732508134, 4594974631, 4456106473, 4315848272, 4174168138, 4031032447,
  3886405393, 3740248704, 3592522515, 3443183178, 3292185165, 3139479024, 2985023183, 2828745638, 2670584433, 2510472360,
  2348335693, 2184093506, 2017657098, 1848927583, 1677799009, 1504139804, 1327808407, 1148641947, 966449816, 781008060,
  592042870, 399218887, 202108482, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 483 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 353 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 89530902 90224940 1000000 tailC_130_1024 353 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 219810593350 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    219810593350 * 694038 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 483, (runPrimalTours 483 130 1024 80 (gsInitList180 483)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 483) (b := 130) (epsP := 1024) (s_sub_b := 353) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 89530902) (bp := 90224940) (p := 694038) (q := 1000000)
    (D := 1000000000) (A := 219810593350) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 483 171 44000 4 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 312) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 483 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 311) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 483 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 311) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 483 172 44000 22 c171_out = c172_out := by
  have ha0 : runPrimalTours 483 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 483 172 44000 22 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 483 172 44000 t c171_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 483 172 44000 14 8 c171_out).trans
        ((congrArg (runPrimalTours 483 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 483 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 483 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 144359878 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 483 W14_D_FIN W14_EPS_172 (runCone 483 w14OuterCone c172_out) = 144359878 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 144359878 D24 (738667 * 738667) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 483 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 483 483 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 483 483 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 483, (gsSchedUQ24_180 483 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 483 w14OuterStages = (runPrimalTours 483 172 W14_EPS_172 22 (runPrimalTours 483 171 W14_EPS_172 4 (runPrimalTours 483 130 W14_EPS_PRE 80 (gsInitList180 483)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 483 w14OuterStages = (runPrimalTours 483 172 44000 22 (runPrimalTours 483 171 44000 4 (runPrimalTours 483 130 1024 80 (gsInitList180 483)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 483, (runPrimalTours 483 171 44000 4 (runPrimalTours 483 130 1024 80 (gsInitList180 483))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 483 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 483) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 483) (le_refl 483)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 483) (le_refl 483)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 144359878 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 483 W14_D_FIN W14_EPS_172
            (runCone 483 w14OuterCone (gsSchedUQ24_180 483 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 483 W14_D_FIN W14_EPS_172 (runCone 483 w14OuterCone c172_out) := hmono_n
      _ = 144359878 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((144359878 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((738667 * 738667 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
