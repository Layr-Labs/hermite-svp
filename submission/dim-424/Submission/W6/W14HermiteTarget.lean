import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 424` Hermite Multiplier (`gamma = 442843 / 10000 = 44.284300`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x19` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `127192358` (`gamma_exact = 44.284187 <= 44.284300`).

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
def W14_GAMMA_NUM : Nat := 442843
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 19 W14_EPS_172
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
[0, 1068450624, 2131849472, 3190196544, 4243491840, 5291735360, 6334927104, 7373067072, 8406155264, 9434191680,
  10457176320, 11475109184, 12487990272, 13495819584, 14498597120, 15496322880, 16488996864, 17476619072, 18459189504, 19436708160,
  20409175040, 21376590144, 22338953472, 23296265024, 24248524800, 25195732800, 26137889024, 27074993472, 28007046144, 28934047040,
  29855996160, 30772893504, 31684739072, 32591532864, 33493274880, 34389965120, 35281603584, 36168190272, 37049725184, 37926208320,
  38797639680, 39664019264, 40525347072, 41381623104, 42232847360, 43079019840, 43920140544, 44756209472, 45587226624, 46413192000,
  47234105600, 48049967424, 48860777472, 49666535744, 50467242240, 51262896960, 52053499904, 52839051072, 53619550464, 54394998080,
  55165393920, 55930737984, 56691030272, 57446270784, 58196459520, 58941596480, 59681681664, 60416715072, 61146696704, 61871626560,
  62591504640, 63306330944, 64016105472, 64720828224, 65420499200, 66115118400, 66804685824, 67489201472, 68168665344, 68843077440,
  69512437760, 70176746304, 70836003072, 71490208064, 72139361280, 72783462720, 73422512384, 74056510272, 74685456384, 75309350720,
  75928193280, 76541984064, 77150723072, 77754410304, 78353045760, 78946629440, 79535161344, 80118641472, 80697069824, 81270446400,
  81838771200, 82402044224, 82960265472, 83513434944, 84061552640, 84604618560, 85142632704, 85675595072, 86203505664, 86726364480,
  87244171520, 87756926784, 88264630272, 88767281984, 89264881920, 89757430080, 90244926464, 90727371072, 91204763904, 91677104960,
  92144394240, 92606631744, 93063817472, 93515951424, 93963033600, 94405064000, 94842042624, 95273969472, 95700844544, 96122667840,
  96539439360, 96951159104, 97357827072, 97759443264, 98156007680, 98547520320, 98933981184, 99315390272, 99691747584, 100063053120,
  100429306880, 100790508864, 101146659072, 101497757504, 101843804160, 102184799040, 102520742144, 102851633472, 103177473024, 103498260800,
  103813996800, 104124681024, 104430313472, 104730894144, 105026423040, 105316900160, 105602325504, 105882699072, 106158020864, 106428290880,
  106693509120, 106953675584, 107208790272, 107458853184, 107703864320, 107943823680, 108178731264, 108408587072, 108633391104, 108853143360,
  109067843840, 109277492544, 109482089472, 109681634624, 109876128000, 110065569600, 110249959424, 110429297472, 110603583744, 110772818240,
  110937000960, 111096131904, 111250211072, 111399238464, 111543214080, 111682137920, 111816009984, 111944830272, 112068598784, 112187315520,
  112300980480, 112409593664, 112513155072, 112611664704, 112705122560, 112793528640, 112876882944, 112955185472, 113028436224, 113096635200,
  113159782400, 113217877824, 113270921472, 113318913344, 113361853440, 113399741760, 113432578304, 113460363072, 113483096064, 113500777280,
  113513406720, 113520984384, 113523510272, 113520984384, 113513406720, 113500777280, 113483096064, 113460363072, 113432578304, 113399741760,
  113361853440, 113318913344, 113270921472, 113217877824, 113159782400, 113096635200, 113028436224, 112955185472, 112876882944, 112793528640,
  112705122560, 112611664704, 112513155072, 112409593664, 112300980480, 112187315520, 112068598784, 111944830272, 111816009984, 111682137920,
  111543214080, 111399238464, 111250211072, 111096131904, 110937000960, 110772818240, 110603583744, 110429297472, 110249959424, 110065569600,
  109876128000, 109681634624, 109482089472, 109277492544, 109067843840, 108853143360, 108633391104, 108408587072, 108178731264, 107943823680,
  107703864320, 107458853184, 107208790272, 106953675584, 106693509120, 106428290880, 106158020864, 105882699072, 105602325504, 105316900160,
  105026423040, 104730894144, 104430313472, 104124681024, 103813996800, 103498260800, 103177473024, 102851633472, 102520742144, 102184799040,
  101843804160, 101497757504, 101146659072, 100790508864, 100429306880, 100063053120, 99691747584, 99315390272, 98933981184, 98547520320,
  98156007680, 97759443264, 97357827072, 96951159104, 96539439360, 96122667840, 95700844544, 95273969472, 94842042624, 94405064000,
  93963033600, 93515951424, 93063817472, 92606631744, 92144394240, 91677104960, 91204763904, 90727371072, 90244926464, 89757430080,
  89264881920, 88767281984, 88264630272, 87756926784, 87244171520, 86726364480, 86203505664, 85675595072, 85142632704, 84604618560,
  84061552640, 83513434944, 82960265472, 82402044224, 81838771200, 81270446400, 80697069824, 80118641472, 79535161344, 78946629440,
  78353045760, 77754410304, 77150723072, 76541984064, 75928193280, 75309350720, 74685456384, 74056510272, 73422512384, 72783462720,
  72139361280, 71490208064, 70836003072, 70176746304, 69512437760, 68843077440, 68168665344, 67489201472, 66804685824, 66115118400,
  65420499200, 64720828224, 64016105472, 63306330944, 62591504640, 61871626560, 61146696704, 60416715072, 59681681664, 58941596480,
  58196459520, 57446270784, 56691030272, 55930737984, 55165393920, 54394998080, 53619550464, 52839051072, 52053499904, 51262896960,
  50467242240, 49666535744, 48860777472, 48049967424, 47234105600, 46413192000, 45587226624, 44756209472, 43920140544, 43079019840,
  42232847360, 41381623104, 40525347072, 39664019264, 38797639680, 37926208320, 37049725184, 36168190272, 35281603584, 34389965120,
  33493274880, 32591532864, 31684739072, 30772893504, 29855996160, 28934047040, 28007046144, 27074993472, 26137889024, 25195732800,
  24248524800, 23296265024, 22338953472, 21376590144, 20409175040, 19436708160, 18459189504, 17476619072, 16488996864, 15496322880,
  14498597120, 13495819584, 12487990272, 11475109184, 10457176320, 9434191680, 8406155264, 7373067072, 6334927104, 5291735360,
  4243491840, 3190196544, 2131849472, 1068450624, 0]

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
[0, 153526122, 306333814, 458423097, 609793987, 760446500, 910380648, 1059596440, 1208093883, 1355872978,
  1502933725, 1649276119, 1794900151, 1939805807, 2083993070, 2227461917, 2370212321, 2512244248, 2653557659, 2794152510,
  2934028750, 3073186320, 3211625156, 3349345186, 3486346330, 3622628500, 3758191598, 3893035519, 4027160146, 4160565353,
  4293251003, 4425216947, 4556463023, 4686989057, 4816794860, 4945880229, 5074244942, 5201888762, 5328811468, 5455012859,
  5580492749, 5705250971, 5829287372, 5952601815, 6075194184, 6197064374, 6318212294, 6438637868, 6558341033, 6677321742,
  6795579959, 6913115662, 7029928840, 7146019496, 7261387644, 7376033308, 7489956525, 7603157341, 7715635813, 7827392008,
  7938426001, 8048737877, 8158327730, 8267195662, 8375341783, 8482766211, 8589469070, 8695450492, 8800710615, 8905249584,
  9009067549, 9112164667, 9214541098, 9316197008, 9417132567, 9517347949, 9616843333, 9715618899, 9813674838, 9911011351,
  10007628642, 10103526916, 10198706378, 10293167234, 10386909690, 10479933952, 10572240226, 10663828721, 10754699645, 10844853203,
  10934289600, 11023009036, 11111011709, 11198297813, 11284867540, 11370721078, 11455858609, 11540280311, 11623986358, 11706976918,
  11789252153, 11870812219, 11951657266, 12031787440, 12111202880, 12189903718, 12267890075, 12345162066, 12421719794, 12497563354,
  12572692832, 12647108302, 12720809827, 12793797458, 12866071235, 12937631186, 13008477325, 13078609653, 13148028158, 13216732814,
  13284723579, 13352000394, 13418563186, 13484411863, 13549546316, 13613966418, 13677672023, 13740662966, 13802939060, 13864500098,
  13925345851, 13985476067, 14044890471, 14103588763, 14161570618, 14218835683, 14275383578, 14331213896, 14386326198, 14440720016,
  14494394851, 14547350168, 14599585398, 14651099935, 14701893134, 14751964311, 14801312739, 14849937646, 14897838216, 14945013583,
  14991462830, 15037184986, 15082179023, 15126443851, 15169978317, 15212781198, 15254851199, 15296186945, 15336786976, 15376649742,
  15415773591, 15454156762, 15491797374, 15528693409, 15564842699, 15600242899, 15634891454, 15668790488, 15701942168, 15734348542,
  15766011496, 15796932964, 15827114841, 15856559706, 15885268777, 15913243881, 15940486807, 15966999307, 15992783096, 16017839851,
  16042171213, 16065778784, 16088664083, 16110828639, 16132273942, 16153001444, 16173012560, 16192308667, 16210891056, 16228761027,
  16245919844, 16262368730, 16278108871, 16293141364, 16307467317, 16321087799, 16334003840, 16346216431, 16357726522, 16368535023,
  16378642805, 16388050644, 16396759330, 16404769612, 16412082197, 16418697751, 16424616898, 16429840894, 16434371513, 16438209120,
  16441354150, 16443806879, 16445567540, 16446636438, 16447013714, 16446699463, 16445694465, 16443998716, 16441612164, 16438534710,
  16434766204, 16430306449, 16425155198, 16419312284, 16412777355, 16405550009, 16397629789, 16389016324, 16379709047, 16369707336,
  16359010656, 16347618270, 16335529824, 16322744606, 16309261694, 16295080101, 16280198778, 16264616611, 16248332580, 16231345434,
  16213653854, 16195256449, 16176151755, 16156338407, 16135814789, 16114579205, 16092629880, 16069965218, 16046583413, 16022482168,
  15997659517, 15972113304, 15945841106, 15918840717, 15891109484, 15862645048, 15833444496, 15803505100, 15772823931, 15741397924,
  15709223913, 15676298572, 15642618402, 15608179788, 15572978960, 15537011988, 15500274790, 15462763068, 15424472525, 15385398471,
  15345536008, 15304880017, 15263425144, 15221165782, 15178096062, 15134209824, 15089500607, 15043961618, 14997585800, 14950365597,
  14902293035, 14853359685, 14803556619, 14752874356, 14701302809, 14648831208, 14595448056, 14541140935, 14485896439, 14429700017,
  14372535772, 14314386218, 14255231914, 14195051016, 14133818613, 14071505009, 14008715756, 13945458778, 13881720694, 13817482521,
  13752752200, 13687526851, 13621897168, 13555688852, 13488982188, 13421774165, 13354061729, 13285841786, 13217111197, 13147866781,
  13078105311, 13007817612, 12937006272, 12865667923, 12793799147, 12721396478, 12648456395, 12574969136, 12500937274, 12426357128,
  12351224972, 12275536998, 12199282884, 12122465189, 12045079949, 11967123108, 11888590558, 11809478124, 11729781562, 11649496557,
  11568611794, 11487129746, 11405045875, 11322355563, 11239054109, 11155136731, 11070686337, 10985771304, 10900210293, 10814012917,
  10727158897, 10639642733, 10551474212, 10462632246, 10373111041, 10282999714, 10192197073, 10100696937, 10008493030, 9915578915,
  9821948036, 9727593715, 9632526250, 9536721479, 9440172280, 9342871336, 9244829203, 9146020201, 9046436539, 8946088926,
  8844950424, 8743070226, 8640401473, 8536915909, 8432604529, 8327458056, 8221466993, 8114642450, 8006953515, 7898389908,
  7788941087, 7678596173, 7567366476, 7455217983, 7342138838, 7228116852, 7113173767, 6997280432, 6880371465, 6762487415,
  6643601808, 6523677530, 6402740441, 6280730379, 6157682770, 6033523217, 5908272922, 5781903093, 5654392907, 5525726455,
  5395879463, 5264826453, 5132548529, 4999022056, 4864222534, 4728126239, 4590700861, 4451942362, 4311795412, 4170228182,
  4027207114, 3882696474, 3736658067, 3589052113, 3439835058, 3288961476, 3136382028, 2982055267, 2825909331, 2667882420,
  2507907506, 2345911068, 2181812416, 2015523124, 1846944631, 1675971377, 1502472267, 1326306337, 1147311483, 965298121,
  780043729, 591276647, 398665096, 201788611, 0]

private def eVec130 : List Nat :=
[0, 11782641, 23506340, 35170686, 46775274, 58319703, 69803577, 81226507, 92588105, 103887994,
  115125796, 126301142, 137413666, 148463009, 159448814, 170370732, 181228418, 192021529, 202749732, 213412694,
  224010090, 234541599, 245006904, 255405693, 265737660, 276002501, 286199920, 296329624, 306391324, 316384736,
  326309581, 336165585, 345952478, 355669994, 365317872, 374895855, 384403692, 393841134, 403207942, 412503884,
  421728735, 430882280, 439964309, 448974620, 457913020, 466779321, 475573344, 484294915, 492943869, 501520047,
  510023296, 518453471, 526810432, 535094047, 543304190, 551440741, 559503585, 567492616, 575407731, 583248835,
  591015838, 598708656, 606327210, 613871427, 621341240, 628736588, 636057413, 643303665, 650475297, 657572268,
  664594542, 671542089, 678414883, 685212902, 691936129, 698584553, 705158167, 711656969, 718080959, 724430144,
  730704535, 736904146, 743028997, 749079111, 755054514, 760955239, 766781319, 772532795, 778209709, 783812108,
  789340041, 794793564, 800172733, 805477610, 810708258, 815864746, 820947146, 825955531, 830889979, 835750572,
  840537393, 845250529, 849890072, 854456113, 858948750, 863368080, 867714206, 871987232, 876187266, 880314417,
  884368799, 888350525, 892259714, 896096487, 899860965, 903553273, 907173540, 910721894, 914198468, 917603396,
  920936814, 924198860, 927389676, 930509404, 933558189, 936536176, 939443516, 942280358, 945046855, 947743160,
  950369431, 952925824, 955412499, 957829617, 960177342, 962455837, 964665268, 966805803, 968877612, 970880863,
  972815730, 974682386, 976481005, 978211764, 979874840, 981470411, 982998658, 984459761, 985853904, 987181270,
  988442042, 989636408, 990764554, 991826668, 992822938, 993753555, 994618710, 995418595, 996153402, 996823325,
  997428558, 997969298, 998445739, 998858080, 999206518, 999491251, 999712480, 999870691, 999966371, 1000000000,
  999972055, 999883011, 999733336, 999523498, 999253959, 998925178, 998537612, 998091712, 997587927, 997026703,
  996408480, 995733699, 995002793, 994216195, 993374332, 992477630, 991526512, 990521394, 989462693, 988350822,
  987186188, 985969198, 984700255, 983379757, 982008103, 980585685, 979112894, 977590116, 976017738, 974396140,
  972725701, 971006797, 969239800, 967425080, 965563005, 963653938, 961698242, 959696275, 957648392, 955554948,
  953416292, 951232773, 949004734, 946732520, 944416469, 942056920, 939654205, 937208659, 934720609, 932190383,
  929618305, 927004698, 924349881, 921654170, 918917881, 916141325, 913324812, 910468650, 907573144, 904638596,
  901665306, 898653573, 895603692, 892515957, 889390659, 886228086, 883028526, 879792264, 876519580, 873210757,
  869866071, 866485798, 863070212, 859619586, 856134187, 852614285, 849060144, 845472027, 841850197, 838194912,
  834506429, 830785005, 827030892, 823244342, 819425604, 815574926, 811692554, 807778732, 803833700, 799857701,
  795850971, 791813747, 787746264, 783648754, 779521449, 775364577, 771178366, 766963042, 762718829, 758445949,
  754144622, 749815067, 745457501, 741072141, 736659199, 732218888, 727751418, 723256998, 718735836, 714188138,
  709614106, 705013945, 700387854, 695736034, 691058683, 686355996, 681628168, 676875394, 672097864, 667295770,
  662469300, 657618642, 652743982, 647845504, 642923392, 637977828, 633032264, 628086700, 623141136, 618195572,
  613250008, 608304444, 603358880, 598413316, 593467752, 588522188, 583576624, 578631060, 573685496, 568739932,
  563794368, 558848804, 553903240, 548957676, 544012112, 539066548, 534120984, 529175420, 524229856, 519284292,
  514338728, 509393164, 504447600, 499502036, 494556472, 489610908, 484665344, 479719780, 474774216, 469828652,
  464883088, 459937524, 454991960, 450046396, 445100832, 440155268, 435209704, 430264140, 425318576, 420373012,
  415427448, 410481884, 405536320, 400590756, 395645192, 390699628, 385754064, 380808500, 375862936, 370917372,
  365971808, 361026244, 356080680, 351135115, 346189550, 341243985, 336298420, 331352855, 326407290, 321461725,
  316516160, 311570595, 306625030, 301679465, 296733900, 291788335, 286842770, 281897205, 276951640, 272006075,
  267060510, 262114945, 257169380, 252223815, 247278250, 242332685, 237387120, 232441555, 227495990, 222550425,
  217604860, 212659295, 207713730, 202768165, 197822600, 192877035, 187931470, 182985905, 178040340, 173094775,
  168149210, 163203645, 158258080, 153312515, 148366950, 143421385, 138475820, 133530255, 128584690, 123639125,
  118693560, 113747995, 108802430, 103856865, 98911300, 93965735, 89020170, 84074605, 79129040, 74183475,
  69237910, 64292345, 59346780, 54401215, 49455650, 44510085, 39564520, 34618955, 29673390, 24727825,
  19782260, 14836695, 9891130, 4945565, 0]

private def u130 : List Nat :=
[0, 153526123, 306333815, 458423098, 609793988, 760446501, 910380649, 1059596441, 1208093884, 1355872979,
  1502933726, 1649276120, 1794900152, 1939805808, 2083993071, 2227461918, 2370212322, 2512244249, 2653557660, 2794152511,
  2934028751, 3073186321, 3211625157, 3349345187, 3486346331, 3622628501, 3758191599, 3893035520, 4027160147, 4160565354,
  4293251004, 4425216948, 4556463024, 4686989058, 4816794861, 4945880230, 5074244943, 5201888763, 5328811469, 5455012860,
  5580492750, 5705250972, 5829287373, 5952601816, 6075194185, 6197064375, 6318212295, 6438637869, 6558341034, 6677321743,
  6795579960, 6913115663, 7029928841, 7146019497, 7261387645, 7376033309, 7489956526, 7603157342, 7715635814, 7827392009,
  7938426002, 8048737878, 8158327731, 8267195663, 8375341784, 8482766212, 8589469071, 8695450493, 8800710616, 8905249585,
  9009067550, 9112164668, 9214541099, 9316197009, 9417132568, 9517347950, 9616843334, 9715618900, 9813674839, 9911011352,
  10007628643, 10103526917, 10198706379, 10293167235, 10386909691, 10479933953, 10572240227, 10663828722, 10754699646, 10844853204,
  10934289601, 11023009037, 11111011710, 11198297814, 11284867541, 11370721079, 11455858610, 11540280312, 11623986359, 11706976919,
  11789252154, 11870812220, 11951657267, 12031787441, 12111202881, 12189903719, 12267890076, 12345162067, 12421719795, 12497563355,
  12572692833, 12647108303, 12720809828, 12793797459, 12866071236, 12937631187, 13008477326, 13078609654, 13148028159, 13216732815,
  13284723580, 13352000395, 13418563187, 13484411864, 13549546317, 13613966419, 13677672024, 13740662967, 13802939061, 13864500099,
  13925345852, 13985476068, 14044890472, 14103588764, 14161570619, 14218835684, 14275383579, 14331213897, 14386326199, 14440720017,
  14494394852, 14547350169, 14599585399, 14651099936, 14701893135, 14751964312, 14801312740, 14849937647, 14897838217, 14945013584,
  14991462831, 15037184987, 15082179024, 15126443852, 15169978318, 15212781199, 15254851200, 15296186946, 15336786977, 15376649743,
  15415773592, 15454156763, 15491797375, 15528693410, 15564842700, 15600242900, 15634891455, 15668790489, 15701942169, 15734348543,
  15766011497, 15796932965, 15827114842, 15856559707, 15885268778, 15913243882, 15940486808, 15966999308, 15992783097, 16017839852,
  16042171214, 16065778785, 16088664084, 16110828640, 16132273943, 16153001445, 16173012561, 16192308668, 16210891057, 16228761028,
  16245919845, 16262368731, 16278108872, 16293141365, 16307467318, 16321087800, 16334003841, 16346216432, 16357726523, 16368535024,
  16378642806, 16388050645, 16396759331, 16404769613, 16412082198, 16418697752, 16424616899, 16429840895, 16434371514, 16438209121,
  16441354151, 16443806880, 16445567541, 16446636439, 16447013715, 16446699464, 16445694466, 16443998717, 16441612165, 16438534711,
  16434766205, 16430306450, 16425155199, 16419312285, 16412777356, 16405550010, 16397629790, 16389016325, 16379709048, 16369707337,
  16359010657, 16347618271, 16335529825, 16322744607, 16309261695, 16295080102, 16280198779, 16264616612, 16248332581, 16231345435,
  16213653855, 16195256450, 16176151756, 16156338408, 16135814790, 16114579206, 16092629881, 16069965219, 16046583414, 16022482169,
  15997659518, 15972113305, 15945841107, 15918840718, 15891109485, 15862645049, 15833444497, 15803505101, 15772823932, 15741397925,
  15709223914, 15676298573, 15642618403, 15608179789, 15572978961, 15537011989, 15500274791, 15462763069, 15424472526, 15385398472,
  15345536009, 15304880018, 15263425145, 15221165783, 15178096063, 15134209825, 15089500608, 15043961619, 14997585801, 14950365598,
  14902293036, 14853359686, 14803556620, 14752874357, 14701302810, 14648831209, 14595448057, 14541140936, 14485896440, 14429700018,
  14372535773, 14314386219, 14255231915, 14195051017, 14133818614, 14071505010, 14008715757, 13945458779, 13881720695, 13817482522,
  13752752201, 13687526852, 13621897169, 13555688853, 13488982189, 13421774166, 13354061730, 13285841787, 13217111198, 13147866782,
  13078105312, 13007817613, 12937006273, 12865667924, 12793799148, 12721396479, 12648456396, 12574969137, 12500937275, 12426357129,
  12351224973, 12275536999, 12199282885, 12122465190, 12045079950, 11967123109, 11888590559, 11809478125, 11729781563, 11649496558,
  11568611795, 11487129747, 11405045876, 11322355564, 11239054110, 11155136732, 11070686338, 10985771305, 10900210294, 10814012918,
  10727158898, 10639642734, 10551474213, 10462632247, 10373111042, 10282999715, 10192197074, 10100696938, 10008493031, 9915578916,
  9821948037, 9727593716, 9632526251, 9536721480, 9440172281, 9342871337, 9244829204, 9146020202, 9046436540, 8946088927,
  8844950425, 8743070227, 8640401474, 8536915910, 8432604530, 8327458057, 8221466994, 8114642451, 8006953516, 7898389909,
  7788941088, 7678596174, 7567366477, 7455217984, 7342138839, 7228116853, 7113173768, 6997280433, 6880371466, 6762487416,
  6643601809, 6523677531, 6402740442, 6280730380, 6157682771, 6033523218, 5908272923, 5781903094, 5654392908, 5525726456,
  5395879464, 5264826454, 5132548530, 4999022057, 4864222535, 4728126240, 4590700862, 4451942363, 4311795413, 4170228183,
  4027207115, 3882696475, 3736658068, 3589052114, 3439835059, 3288961477, 3136382029, 2982055268, 2825909332, 2667882421,
  2507907507, 2345911069, 2181812417, 2015523125, 1846944632, 1675971378, 1502472268, 1326306338, 1147311484, 965298122,
  780043730, 591276648, 398665097, 201788612, 0]

private def c172_m0 : List Nat :=
[0, 127192666, 253797708, 379815210, 505245251, 630087905, 754343242, 878011327, 1001092219, 1123585972,
  1245492635, 1366812253, 1487544862, 1607690495, 1727249177, 1846220929, 1964605763, 2082403687, 2199614700, 2316238797,
  2432275966, 2547726187, 2662589433, 2776865668, 2890554848, 3003656921, 3116171827, 3228099496, 3339439848, 3450192796,
  3560358242, 3669936078, 3778926186, 3887328437, 3995142693, 4102368804, 4209006609, 4315055935, 4420516596, 4525388394,
  4629671119, 4733364546, 4836468439, 4938982546, 5040906601, 5142240323, 5242983417, 5343135570, 5442696454, 5541665724,
  5640043018, 5737827955, 5835020135, 5931619140, 6027624531, 6123035850, 6217852617, 6312074329, 6405700460, 6498730460,
  6591163754, 6682999741, 6774237792, 6864877250, 6954917427, 7044357606, 7133197035, 7221434928, 7309070464, 7396102781,
  7482530978, 7568354110, 7653571186, 7738181166, 7822182957, 7905575408, 7988357308, 8070527377, 8152084261, 8233026523,
  8313352634, 8393060958, 8472149729, 8550620315, 8628474066, 8705712313, 8782336370, 8858347891, 8933748679, 9008539977,
  9082723010, 9156298962, 9229269023, 9301634366, 9373396146, 9444555499, 9515113520, 9585071310, 9654429953, 9723190515,
  9791354044, 9858921545, 9925893977, 9992272335, 10058057650, 10123250827, 10187852726, 10251864297, 10315286446, 10378120088,
  10440366258, 10502025779, 10563099425, 10623587982, 10683492273, 10742813047, 10801551034, 10859706944, 10917281470, 10974275286,
  11030689077, 11086523509, 11141779199, 11196456745, 11250556756, 11304079823, 11357026579, 11409397576, 11461193251, 11512414086,
  11563060543, 11613133609, 11662633251, 11711559904, 11759913982, 11807695879, 11854905969, 11901544605, 11947612121, 11993108828,
  12038034984, 12082390859, 12126176702, 12169392741, 12212039183, 12254116213, 12295623958, 12336562559, 12376932134, 12416732781,
  12455964573, 12494627523, 12532721660, 12570246988, 12607203489, 12643591121, 12679409816, 12714659484, 12749340009, 12783451211,
  12816992925, 12849964959, 12882367098, 12914199098, 12945460691, 12976152092, 13006273911, 13035825701, 13064807074, 13093217525,
  13121056521, 13148323589, 13175018135, 13201139536, 13226687690, 13251661907, 13276061466, 13299885613, 13323133561, 13345804490,
  13367897544, 13389411934, 13410346734, 13430700982, 13450473680, 13469663895, 13488270552, 13506292536, 13523728801, 13540578151,
  13556839681, 13572512220, 13587594440, 13602084968, 13615982384, 13629285222, 13641992089, 13654101420, 13665611599, 13676520958,
  13686827776, 13696530408, 13705627019, 13714115717, 13721994550, 13729261704, 13735915204, 13741952709, 13747372125, 13752171217,
  13756347547, 13759898842, 13762822491, 13765116105, 13766776876, 13767802136, 13768189064, 13767934734, 13767036145, 13765490172,
  13763293560, 13760442963, 13756934916, 13752765831, 13747932005, 13742429566, 13736254642, 13729403061, 13721870490, 13713652426,
  13704744184, 13695140882, 13684837437, 13673828541, 13662108652, 13649671973, 13636512498, 13622623838, 13607999281, 13592631764,
  13576513835, 13559637615, 13541994756, 13523576383, 13504373057, 13484374629, 13463570186, 13441947930, 13419495026, 13396197409,
  13372039505, 13347003882, 13321070721, 13294216182, 13266977278, 13239352305, 13211339531, 13182937216, 13154205199, 13125170726,
  13095739375, 13065909344, 13035674544, 13005037401, 12973996055, 12942548625, 12910693212, 12878423507, 12845741962, 12812646617,
  12779135489, 12745206577, 12710853336, 12676069135, 12640861018, 12605236111, 12569173802, 12532667233, 12495732952, 12458364066,
  12420563115, 12382351789, 12343694312, 12304583540, 12265021965, 12225017014, 12184556482, 12143637939, 12102258917, 12060416938,
  12018109482, 11975339103, 11932103253, 11888394178, 11844209222, 11799550973, 11754416742, 11708814450, 11662730714, 11616146548,
  11569069890, 11521497857, 11473521141, 11424965439, 11375911035, 11326354913, 11276294017, 11225725250, 11174645470, 11123051492,
  11070940087, 11018302076, 10965140043, 10911450617, 10857230378, 10802475854, 10747183522, 10691343617, 10634958707, 10578025107,
  10520539088, 10462496838, 10403888030, 10344715220, 10284974440, 10224661629, 10163772675, 10102303398, 10040249551, 9977606813,
  9914363864, 9850523173, 9786080197, 9721030313, 9655368815, 9589090916, 9522279517, 9455002991, 9387079993, 9318520131,
  9249303119, 9179423451, 9108890908, 9037684396, 8965798115, 8893321175, 8820152377, 8746285533, 8671714360, 8596432413,
  8520433129, 8443709822, 8366272783, 8288097840, 8209177864, 8129505530, 8049091384, 7967909737, 7885952789, 7803231238,
  7719718137, 7635462669, 7550417963, 7464555754, 7377867024, 7290342484, 7201972626, 7112768547, 7022699322, 6931754657,
  6839923998, 6747196449, 6653583307, 6559050542, 6463586282, 6367178322, 6269848386, 6171567305, 6072269678, 5971996033,
  5870719877, 5768404073, 5665074458, 5560670847, 5455228640, 5348673415, 5241026346, 5132258613, 5022349361, 4911282649,
  4799034169, 4685578408, 4570896430, 4454964560, 4337758255, 4219253745, 4099418669, 3978248938, 3855689164, 3731707457,
  3606270193, 3479341566, 3350883304, 3220855542, 3089214632, 2955915046, 2820907332, 2684149918, 2545570801, 2405108023,
  2262694378, 2118256138, 1971712379, 1822974399, 1671943311, 1518513164, 1362552387, 1203919417, 1042451384, 877957680,
  710214351, 538947589, 363822033, 184410055, 0]

private def c172_out : List Nat :=
[0, 127192362, 253797102, 379814304, 505244047, 630086405, 754341448, 878009241, 1001089843, 1123583308,
  1245489686, 1366809020, 1487541348, 1607686701, 1727245106, 1846216583, 1964601144, 2082398797, 2199609541, 2316233371,
  2432270275, 2547720234, 2662583220, 2776859197, 2890548121, 3003649940, 3116164594, 3228092013, 3339432118, 3450184820,
  3560350022, 3669927616, 3778917485, 3887319499, 3995133520, 4102359399, 4208996974, 4315046071, 4420506506, 4525378080,
  4629660583, 4733353791, 4836457467, 4938971359, 5040895201, 5142228712, 5242971597, 5343123543, 5442684223, 5541653291,
  5640030385, 5737815123, 5835007107, 5931605918, 6027611118, 6123022248, 6217838828, 6312060355, 6405686303, 6498716123,
  6591149239, 6682985050, 6774222927, 6864862213, 6954902220, 7044342231, 7133181494, 7221419224, 7309054598, 7396086756,
  7482514796, 7568337773, 7653554696, 7738164525, 7822166167, 7905558472, 7988340228, 8070510155, 8152066899, 8233009024,
  8313335000, 8393043191, 8472131831, 8550602289, 8628455913, 8705694036, 8782317971, 8858329371, 8933730040, 9008521221,
  9082704140, 9156279980, 9229249931, 9301615166, 9373376839, 9444536088, 9515094006, 9585051696, 9654410241, 9723170707,
  9791334142, 9858901550, 9925873891, 9992252161, 10058037389, 10123230481, 10187832297, 10251843787, 10315265857, 10378099421,
  10440345516, 10502004963, 10563078537, 10623567023, 10683471246, 10742791953, 10801529874, 10859685721, 10917260186, 10974253942,
  11030667675, 11086502050, 11141757685, 11196435178, 11250535138, 11304058155, 11357004863, 11409375813, 11461171443, 11512392235,
  11563038651, 11613111677, 11662611281, 11711537897, 11759891939, 11807673802, 11854883860, 11901522466, 11947589953, 11993086633,
  12038012763, 12082368613, 12126154433, 12169370451, 12212016873, 12254093885, 12295601613, 12336540198, 12376909759, 12416710393,
  12455942174, 12494605115, 12532699244, 12570224566, 12607181062, 12643568690, 12679387383, 12714637050, 12749317576, 12783428780,
  12816970496, 12849942535, 12882344679, 12914176686, 12945438288, 12976129698, 13006251528, 13035803330, 13064784716, 13093195182,
  13121034194, 13148301279, 13174995844, 13201117265, 13226665440, 13251639680, 13276039263, 13299863435, 13323111409, 13345782365,
  13367875448, 13389389868, 13410324699, 13430678980, 13450451711, 13469641961, 13488248654, 13506270675, 13523706978, 13540556367,
  13556817937, 13572490518, 13587572781, 13602063353, 13615960814, 13629263698, 13641970612, 13654079991, 13665590219, 13676499629,
  13686806499, 13696509183, 13705605848, 13714094601, 13721973490, 13729240700, 13735894258, 13741931821, 13747351296, 13752150449,
  13756326841, 13759878198, 13762801911, 13765095590, 13766756427, 13767781754, 13768168749, 13767914488, 13767015969, 13765470067,
  13763273527, 13760423002, 13756915028, 13752746018, 13747912267, 13742409904, 13736235057, 13729383554, 13721851062, 13713633078,
  13704724917, 13695121697, 13684818335, 13673809523, 13662089719, 13649653125, 13636493736, 13622605163, 13607980694, 13592613266,
  13576495426, 13559619297, 13541976530, 13523558250, 13504355018, 13484356684, 13463552335, 13441930175, 13419477367, 13396179847,
  13372022041, 13346986517, 13321053456, 13294199017, 13266960214, 13239335341, 13211322667, 13182920452, 13154188535, 13125154162,
  13095722912, 13065892982, 13035658283, 13005021240, 12973979994, 12942532665, 12910677352, 12878407748, 12845726304, 12812631059,
  12779120032, 12745191221, 12710838080, 12676053980, 12640845963, 12605221156, 12569158948, 12532652480, 12495718299, 12458349514,
  12420548664, 12382337438, 12343680061, 12304569389, 12265007914, 12225003063, 12184542631, 12143624188, 12102245266, 12060403387,
  12018096031, 11975325753, 11932090003, 11888381028, 11844196172, 11799538023, 11754403892, 11708801700, 11662718065, 11616133999,
  11569057442, 11521485509, 11473508894, 11424953293, 11375898989, 11326342967, 11276282172, 11225713505, 11174633825, 11123039947,
  11070928642, 11018290731, 10965128799, 10911439474, 10857219335, 10802464912, 10747172681, 10691332876, 10634948067, 10578014568,
  10520528650, 10462486500, 10403877793, 10344705084, 10284964404, 10224651693, 10163762839, 10102293663, 10040239916, 9977597278,
  9914354430, 9850513840, 9786070965, 9721021181, 9655359783, 9589081984, 9522270685, 9454994259, 9387071362, 9318511600,
  9249294688, 9179415120, 9108882678, 9037676266, 8965790085, 8893313245, 8820144547, 8746277803, 8671706730, 8596424883,
  8520425699, 8443702493, 8366265554, 8288090712, 8209170836, 8129498602, 8049084556, 7967903009, 7885946161, 7803224711,
  7719711711, 7635456343, 7550411738, 7464549629, 7377860999, 7290336560, 7201966802, 7112762823, 7022693699, 6931749135,
  6839918576, 6747191128, 6653578087, 6559045423, 6463581264, 6367173404, 6269843568, 6171562587, 6072265060, 5971991515,
  5870715459, 5768399755, 5665070240, 5560666730, 5455224624, 5348669500, 5241022532, 5132254899, 5022345748, 4911279136,
  4799030756, 4685575095, 4570893217, 4454961447, 4337755243, 4219250833, 4099415857, 3978246226, 3855686553, 3731704947,
  3606267784, 3479339258, 3350881097, 3220853435, 3089212625, 2955913139, 2820905526, 2684148213, 2545569196, 2405106519,
  2262692974, 2118254835, 1971711176, 1822973296, 1671942308, 1518512262, 1362551585, 1203918715, 1042450783, 877957179,
  710213951, 538947289, 363821833, 184409955, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 424 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 294 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 80041275 80661750 1000000 tailC_130_1024 294 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 175240243127 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    175240243127 * 620475 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 424, (runPrimalTours 424 130 1024 60 (gsInitList180 424)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 424) (b := 130) (epsP := 1024) (s_sub_b := 294) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 80041275) (bp := 80661750) (p := 620475) (q := 1000000)
    (D := 1000000000) (A := 175240243127) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 424 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 252) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 424 172 44000 5 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 252) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 424 172 44000 19 u130 = c172_out := by
  have ha0 : runPrimalTours 424 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 424 172 44000 19 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 424 172 44000 t u130) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 424 172 44000 14 5 u130).trans
        ((congrArg (runPrimalTours 424 172 44000 5) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 424 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 424 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 127192358 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 424 W14_D_FIN W14_EPS_172 (runCone 424 w14OuterCone c172_out) = 127192358 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 127192358 D24 (442843 * 442843) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 424 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 424 424 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 424 424 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 424, (gsSchedUQ24_180 424 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 424 w14OuterStages = (runPrimalTours 424 172 W14_EPS_172 19 (runPrimalTours 424 130 W14_EPS_PRE 60 (gsInitList180 424))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 424 w14OuterStages = (runPrimalTours 424 172 44000 19 (runPrimalTours 424 130 1024 60 (gsInitList180 424))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 424 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 424) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 424) (le_refl 424)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 424) (le_refl 424)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 127192358 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 424 W14_D_FIN W14_EPS_172
            (runCone 424 w14OuterCone (gsSchedUQ24_180 424 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 424 W14_D_FIN W14_EPS_172 (runCone 424 w14OuterCone c172_out) := hmono_n
      _ = 127192358 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((127192358 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((442843 * 442843 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
