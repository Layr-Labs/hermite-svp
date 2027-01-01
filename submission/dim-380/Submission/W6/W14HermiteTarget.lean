import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 380` Hermite Multiplier (`gamma = 30426911 / 1000000 = 30.426911`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x15` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `114599022` (`gamma_exact = 30.426593 <= 30.426911`).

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
def W14_GAMMA_NUM : Nat := 30426911
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 15 W14_EPS_172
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
[0, 957311552, 1909571328, 2856779328, 3798935552, 4736040000, 5668092672, 6595093568, 7517042688, 8433940032,
  9345785600, 10252579392, 11154321408, 12051011648, 12942650112, 13829236800, 14710771712, 15587254848, 16458686208, 17325065792,
  18186393600, 19042669632, 19893893888, 20740066368, 21581187072, 22417256000, 23248273152, 24074238528, 24895152128, 25711013952,
  26521824000, 27327582272, 28128288768, 28923943488, 29714546432, 30500097600, 31280596992, 32056044608, 32826440448, 33591784512,
  34352076800, 35107317312, 35857506048, 36602643008, 37342728192, 38077761600, 38807743232, 39532673088, 40252551168, 40967377472,
  41677152000, 42381874752, 43081545728, 43776164928, 44465732352, 45150248000, 45829711872, 46504123968, 47173484288, 47837792832,
  48497049600, 49151254592, 49800407808, 50444509248, 51083558912, 51717556800, 52346502912, 52970397248, 53589239808, 54203030592,
  54811769600, 55415456832, 56014092288, 56607675968, 57196207872, 57779688000, 58358116352, 58931492928, 59499817728, 60063090752,
  60621312000, 61174481472, 61722599168, 62265665088, 62803679232, 63336641600, 63864552192, 64387411008, 64905218048, 65417973312,
  65925676800, 66428328512, 66925928448, 67418476608, 67905972992, 68388417600, 68865810432, 69338151488, 69805440768, 70267678272,
  70724864000, 71176997952, 71624080128, 72066110528, 72503089152, 72935016000, 73361891072, 73783714368, 74200485888, 74612205632,
  75018873600, 75420489792, 75817054208, 76208566848, 76595027712, 76976436800, 77352794112, 77724099648, 78090353408, 78451555392,
  78807705600, 79158804032, 79504850688, 79845845568, 80181788672, 80512680000, 80838519552, 81159307328, 81475043328, 81785727552,
  82091360000, 82391940672, 82687469568, 82977946688, 83263372032, 83543745600, 83819067392, 84089337408, 84354555648, 84614722112,
  84869836800, 85119899712, 85364910848, 85604870208, 85839777792, 86069633600, 86294437632, 86514189888, 86728890368, 86938539072,
  87143136000, 87342681152, 87537174528, 87726616128, 87911005952, 88090344000, 88264630272, 88433864768, 88598047488, 88757178432,
  88911257600, 89060284992, 89204260608, 89343184448, 89477056512, 89605876800, 89729645312, 89848362048, 89962027008, 90070640192,
  90174201600, 90272711232, 90366169088, 90454575168, 90537929472, 90616232000, 90689482752, 90757681728, 90820828928, 90878924352,
  90931968000, 90979959872, 91022899968, 91060788288, 91093624832, 91121409600, 91144142592, 91161823808, 91174453248, 91182030912,
  91184556800, 91182030912, 91174453248, 91161823808, 91144142592, 91121409600, 91093624832, 91060788288, 91022899968, 90979959872,
  90931968000, 90878924352, 90820828928, 90757681728, 90689482752, 90616232000, 90537929472, 90454575168, 90366169088, 90272711232,
  90174201600, 90070640192, 89962027008, 89848362048, 89729645312, 89605876800, 89477056512, 89343184448, 89204260608, 89060284992,
  88911257600, 88757178432, 88598047488, 88433864768, 88264630272, 88090344000, 87911005952, 87726616128, 87537174528, 87342681152,
  87143136000, 86938539072, 86728890368, 86514189888, 86294437632, 86069633600, 85839777792, 85604870208, 85364910848, 85119899712,
  84869836800, 84614722112, 84354555648, 84089337408, 83819067392, 83543745600, 83263372032, 82977946688, 82687469568, 82391940672,
  82091360000, 81785727552, 81475043328, 81159307328, 80838519552, 80512680000, 80181788672, 79845845568, 79504850688, 79158804032,
  78807705600, 78451555392, 78090353408, 77724099648, 77352794112, 76976436800, 76595027712, 76208566848, 75817054208, 75420489792,
  75018873600, 74612205632, 74200485888, 73783714368, 73361891072, 72935016000, 72503089152, 72066110528, 71624080128, 71176997952,
  70724864000, 70267678272, 69805440768, 69338151488, 68865810432, 68388417600, 67905972992, 67418476608, 66925928448, 66428328512,
  65925676800, 65417973312, 64905218048, 64387411008, 63864552192, 63336641600, 62803679232, 62265665088, 61722599168, 61174481472,
  60621312000, 60063090752, 59499817728, 58931492928, 58358116352, 57779688000, 57196207872, 56607675968, 56014092288, 55415456832,
  54811769600, 54203030592, 53589239808, 52970397248, 52346502912, 51717556800, 51083558912, 50444509248, 49800407808, 49151254592,
  48497049600, 47837792832, 47173484288, 46504123968, 45829711872, 45150248000, 44465732352, 43776164928, 43081545728, 42381874752,
  41677152000, 40967377472, 40252551168, 39532673088, 38807743232, 38077761600, 37342728192, 36602643008, 35857506048, 35107317312,
  34352076800, 33591784512, 32826440448, 32056044608, 31280596992, 30500097600, 29714546432, 28923943488, 28128288768, 27327582272,
  26521824000, 25711013952, 24895152128, 24074238528, 23248273152, 22417256000, 21581187072, 20740066368, 19893893888, 19042669632,
  18186393600, 17325065792, 16458686208, 15587254848, 14710771712, 13829236800, 12942650112, 12051011648, 11154321408, 10252579392,
  9345785600, 8433940032, 7517042688, 6595093568, 5668092672, 4736040000, 3798935552, 2856779328, 1909571328, 957311552,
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
[0, 137857543, 274992816, 411405743, 547096262, 682064324, 816309894, 949832950, 1082633482, 1214711491,
  1346066992, 1476700010, 1606610580, 1735798749, 1864264574, 1992008122, 2119029468, 2245328697, 2370905903, 2495761189,
  2619894663, 2743306444, 2865996656, 2987965431, 3109212907, 3229739229, 3349544548, 3468629019, 3586992803, 3704636066,
  3821558978, 3937761713, 4053244450, 4168007370, 4282050662, 4395374529, 4507979173, 4619864800, 4731031615, 4841479824,
  4951209633, 5060221248, 5168514875, 5276090723, 5382949000, 5489089912, 5594513662, 5699220451, 5803210477, 5906483934,
  6009041014, 6110881905, 6212006789, 6312415844, 6412109244, 6511087157, 6609349745, 6706897164, 6803729564, 6899847091,
  6995249884, 7089938075, 7183911786, 7277171130, 7369716211, 7461547125, 7552663956, 7643066779, 7732755657, 7821730641,
  7909991771, 7997539075, 8084372567, 8170492248, 8255898106, 8340590116, 8424568234, 8507832403, 8590382548, 8672218578,
  8753340384, 8833747839, 8913440798, 8992419094, 9070682541, 9148230932, 9225064038, 9301181608, 9376583366, 9451269011,
  9525238219, 9598490637, 9671025885, 9742843556, 9813943211, 9884324383, 9953986571, 10022929241, 10091151824, 10158653714,
  10225434267, 10291492797, 10356828578, 10421440838, 10485328761, 10548491481, 10610928081, 10672637590, 10733618980, 10793871161,
  10853392980, 10912183214, 10970240568, 11027563667, 11084151051, 11140001170, 11195112372, 11249482896, 11303110861, 11355994250,
  11408130893, 11459518446, 11510154354, 11560040741, 11609179774, 11657573501, 11705223808, 11752132629, 11798301859, 11843734077,
  11888430501, 11932392958, 11975623237, 12018123090, 12059894232, 12100938340, 12141257055, 12180851979, 12219724631, 12257876540,
  12295309196, 12332024051, 12368022520, 12403305980, 12437875722, 12471733047, 12504879217, 12537315456, 12569042950, 12600062796,
  12630376102, 12659983938, 12688887333, 12717087277, 12744584721, 12771380575, 12797475710, 12822870902, 12847566941, 12871564576,
  12894864514, 12917467421, 12939373921, 12960585270, 12981103242, 13000928202, 13020060585, 13038500668, 13056248682, 13073304933,
  13089669562, 13105342664, 13120325020, 13134616625, 13148217427, 13161127326, 13173346174, 13184873773, 13195709875, 13205854314,
  13215306738, 13224066745, 13232133878, 13239507766, 13246187842, 13252173484, 13257464158, 13262059125, 13265958032, 13269160168,
  13271664609, 13273470369, 13274576399, 13274981585, 13274684907, 13273685114, 13271980887, 13269570835, 13266453494, 13262627499,
  13258091234, 13252843003, 13246881031, 13240203722, 13232809270, 13224695378, 13215860080, 13206301221, 13196016376, 13185003340,
  13173259460, 13160782377, 13147569178, 13133617135, 13118923319, 13103484665, 13087298007, 13070360019, 13052667203, 13034215942,
  13015002467, 12995022848, 12974273004, 12952748635, 12930445445, 12907358744, 12883483634, 12858814996, 12833347476, 12807075468,
  12779993101, 12752094216, 12723372352, 12693820717, 12663432253, 12632199403, 12600114194, 12567168197, 12533352484, 12498657575,
  12463073381, 12426589133, 12389193334, 12350873566, 12311616423, 12271407354, 12230230462, 12188068261, 12144901310, 12100707765,
  12055462716, 12009136465, 11962334565, 11915064940, 11867314210, 11819063390, 11770320422, 11721082426, 11671440096, 11621219133,
  11570499822, 11519279152, 11467554069, 11415321479, 11362578243, 11309321180, 11255547063, 11201246718, 11146422731, 11091071735,
  11035190312, 10978774996, 10921822266, 10864322361, 10806277852, 10747685059, 10688540256, 10628839635, 10568572874, 10507742532,
  10446344645, 10384375157, 10321829960, 10258704879, 10194995670, 10130698018, 10065800608, 10000305913, 9934209395, 9867506436,
  9800192335, 9732262311, 9663799270, 9594871590, 9525297932, 9455087909, 9384221242, 9312692431, 9240511263, 9167656650,
  9094122798, 9019998825, 8945183537, 8869670754, 8793454200, 8716527438, 8638883912, 8560516944, 8481436832, 8401619414,
  8321057568, 8239743978, 8157689198, 8074867549, 7991271240, 7906910980, 7821759831, 7735866986, 7649185586, 7561687375,
  7473363348, 7384204228, 7294200518, 7203363328, 7111661746, 7019085492, 6925624024, 6831266463, 6736024119, 6639862979,
  6542771187, 6444736554, 6345780822, 6245874840, 6144953226, 6043056529, 5940158275, 5836221350, 5731271614, 5625248906,
  5518188650, 5410016450, 5300753508, 5190371032, 5078848199, 4966169100, 4852309461, 4737243804, 4620953233, 4503414113,
  4384601944, 4264493002, 4143054977, 4020283831, 3896124234, 3770544357, 3643510642, 3514987355, 3384936301, 3253317700,
  3120087998, 2985201769, 2848609674, 2710270266, 2570111683, 2428072125, 2284084564, 2138075479, 1989964180, 1839662241,
  1687071101, 1532085200, 1374573443, 1214394866, 1051387365, 885361356, 716094317, 543314588, 366690390, 185801258,
  0]

private def eVec130 : List Nat :=
[0, 13832373, 27576964, 41233263, 54800773, 68279011, 81667505, 94965796, 108173438, 121289997,
  134315050, 147248189, 160089013, 172837136, 185492183, 198053790, 210521602, 222895279, 235174489, 247358910,
  259448233, 271442159, 283340397, 295142668, 306848702, 318458241, 329971033, 341386839, 352705427, 363926576,
  375050074, 386075716, 397003309, 407832666, 418563610, 429195972, 439729594, 450164321, 460500012, 470736529,
  480873746, 490911543, 500849807, 510688434, 520427327, 530066396, 539605558, 549044739, 558383871, 567622892,
  576761748, 585800391, 594738781, 603576883, 612314670, 620952119, 629489216, 637925951, 646262322, 654498331,
  662633987, 670669306, 678604307, 686439016, 694173466, 701807693, 709341739, 716775652, 724109484, 731343295,
  738477147, 745511107, 752445249, 759279650, 766014392, 772649563, 779185254, 785621561, 791958583, 798196427,
  804335201, 810375018, 816315996, 822158256, 827901922, 833547125, 839093998, 844542677, 849893303, 855146021,
  860300977, 865358324, 870318216, 875180811, 879946272, 884614762, 889186450, 893661506, 898040106, 902322426,
  906508647, 910598952, 914593527, 918492560, 922296244, 926004773, 929618344, 933137156, 936561411, 939891315,
  943127074, 946268898, 949316998, 952271589, 955132887, 957901110, 960576480, 963159220, 965649553, 968047707,
  970353912, 972568397, 974691396, 976723613, 978665745, 980518485, 982282522, 983958538, 985547209, 987049208,
  988465201, 989795849, 991041811, 992203736, 993282271, 994278058, 995191733, 996023928, 996775269, 997446379,
  998037875, 998550369, 998984469, 999340778, 999619893, 999822410, 999948918, 1000000000, 999976237, 999878206,
  999706476, 999461616, 999144187, 998754748, 998293853, 997762051, 997159889, 996487906, 995746641, 994936625,
  994058389, 993112457, 992099349, 991019582, 989873669, 988662119, 987385437, 986044124, 984638676, 983169588,
  981637348, 980042443, 978385355, 976666561, 974886537, 973045754, 971144679, 969183775, 967163504, 965084321,
  962946680, 960751030, 958497819, 956187487, 953820476, 951397220, 948918153, 946383704, 943794299, 941150360,
  938452307, 935700557, 932895522, 930037613, 927127235, 924164793, 921150688, 918085315, 914969071, 911802346,
  908585528, 905319004, 902003154, 898638359, 895224995, 891763436, 888254053, 884697213, 881093281, 877442620,
  873745589, 870002545, 866213842, 862379830, 858500859, 854577275, 850609420, 846597635, 842542258, 838443624,
  834302066, 830117915, 825891497, 821623139, 817313162, 812961887, 808569631, 804136711, 799663437, 795150122,
  790597072, 786004594, 781372991, 776702563, 771993610, 767246428, 762461311, 757638551, 752778436, 747881256,
  742947294, 737976834, 732970156, 727927539, 722849260, 717735592, 712586809, 707403179, 702184972, 696932453,
  691645886, 686325534, 681005182, 675684830, 670364478, 665044125, 659723772, 654403419, 649083066, 643762713,
  638442360, 633122007, 627801654, 622481301, 617160948, 611840595, 606520242, 601199889, 595879536, 590559183,
  585238830, 579918477, 574598124, 569277771, 563957418, 558637065, 553316712, 547996359, 542676006, 537355653,
  532035300, 526714947, 521394594, 516074241, 510753888, 505433535, 500113182, 494792829, 489472476, 484152123,
  478831770, 473511417, 468191064, 462870711, 457550358, 452230005, 446909652, 441589299, 436268946, 430948593,
  425628240, 420307887, 414987534, 409667181, 404346828, 399026475, 393706122, 388385769, 383065416, 377745063,
  372424710, 367104357, 361784004, 356463651, 351143298, 345822945, 340502592, 335182239, 329861886, 324541533,
  319221180, 313900827, 308580474, 303260121, 297939768, 292619415, 287299062, 281978709, 276658356, 271338003,
  266017650, 260697297, 255376944, 250056591, 244736238, 239415885, 234095532, 228775179, 223454826, 218134473,
  212814120, 207493767, 202173414, 196853061, 191532708, 186212355, 180892002, 175571649, 170251296, 164930943,
  159610590, 154290237, 148969884, 143649531, 138329178, 133008825, 127688472, 122368119, 117047766, 111727413,
  106407060, 101086707, 95766354, 90446001, 85125648, 79805295, 74484942, 69164589, 63844236, 58523883,
  53203530, 47883177, 42562824, 37242471, 31922118, 26601765, 21281412, 15961059, 10640706, 5320353,
  0]

private def u130 : List Nat :=
[0, 137857544, 274992817, 411405744, 547096263, 682064325, 816309895, 949832951, 1082633483, 1214711492,
  1346066993, 1476700011, 1606610581, 1735798751, 1864264576, 1992008124, 2119029470, 2245328699, 2370905905, 2495761191,
  2619894665, 2743306446, 2865996658, 2987965433, 3109212909, 3229739231, 3349544550, 3468629022, 3586992806, 3704636069,
  3821558981, 3937761716, 4053244453, 4168007373, 4282050665, 4395374532, 4507979176, 4619864803, 4731031618, 4841479827,
  4951209636, 5060221251, 5168514879, 5276090727, 5382949004, 5489089916, 5594513666, 5699220455, 5803210481, 5906483938,
  6009041018, 6110881909, 6212006793, 6312415848, 6412109248, 6511087161, 6609349749, 6706897168, 6803729568, 6899847095,
  6995249888, 7089938080, 7183911791, 7277171135, 7369716216, 7461547130, 7552663961, 7643066784, 7732755662, 7821730646,
  7909991776, 7997539080, 8084372572, 8170492253, 8255898111, 8340590121, 8424568239, 8507832408, 8590382553, 8672218583,
  8753340389, 8833747844, 8913440803, 8992419099, 9070682546, 9148230938, 9225064044, 9301181614, 9376583372, 9451269017,
  9525238225, 9598490643, 9671025891, 9742843562, 9813943217, 9884324389, 9953986577, 10022929247, 10091151830, 10158653720,
  10225434273, 10291492803, 10356828584, 10421440844, 10485328767, 10548491487, 10610928087, 10672637596, 10733618986, 10793871167,
  10853392986, 10912183220, 10970240574, 11027563673, 11084151057, 11140001176, 11195112378, 11249482902, 11303110867, 11355994256,
  11408130899, 11459518452, 11510154360, 11560040747, 11609179780, 11657573507, 11705223814, 11752132635, 11798301865, 11843734083,
  11888430507, 11932392964, 11975623243, 12018123096, 12059894238, 12100938346, 12141257061, 12180851985, 12219724637, 12257876546,
  12295309202, 12332024057, 12368022526, 12403305986, 12437875728, 12471733053, 12504879223, 12537315462, 12569042956, 12600062802,
  12630376108, 12659983944, 12688887339, 12717087283, 12744584727, 12771380581, 12797475716, 12822870908, 12847566947, 12871564582,
  12894864520, 12917467427, 12939373927, 12960585276, 12981103248, 13000928208, 13020060591, 13038500674, 13056248688, 13073304939,
  13089669568, 13105342670, 13120325026, 13134616631, 13148217433, 13161127332, 13173346180, 13184873779, 13195709881, 13205854320,
  13215306744, 13224066751, 13232133884, 13239507772, 13246187848, 13252173490, 13257464164, 13262059131, 13265958038, 13269160174,
  13271664615, 13273470375, 13274576405, 13274981591, 13274684913, 13273685120, 13271980893, 13269570841, 13266453500, 13262627505,
  13258091240, 13252843009, 13246881037, 13240203728, 13232809276, 13224695384, 13215860086, 13206301227, 13196016382, 13185003346,
  13173259466, 13160782383, 13147569184, 13133617141, 13118923325, 13103484671, 13087298013, 13070360025, 13052667209, 13034215948,
  13015002473, 12995022853, 12974273009, 12952748640, 12930445450, 12907358749, 12883483639, 12858815001, 12833347481, 12807075473,
  12779993106, 12752094221, 12723372357, 12693820722, 12663432258, 12632199408, 12600114199, 12567168202, 12533352489, 12498657580,
  12463073386, 12426589138, 12389193339, 12350873571, 12311616428, 12271407359, 12230230467, 12188068266, 12144901315, 12100707770,
  12055462721, 12009136470, 11962334570, 11915064945, 11867314215, 11819063394, 11770320426, 11721082430, 11671440100, 11621219137,
  11570499826, 11519279156, 11467554073, 11415321483, 11362578247, 11309321184, 11255547067, 11201246722, 11146422735, 11091071739,
  11035190316, 10978775000, 10921822270, 10864322365, 10806277856, 10747685063, 10688540260, 10628839639, 10568572878, 10507742536,
  10446344649, 10384375161, 10321829964, 10258704883, 10194995674, 10130698022, 10065800612, 10000305916, 9934209398, 9867506439,
  9800192338, 9732262314, 9663799273, 9594871593, 9525297935, 9455087912, 9384221245, 9312692434, 9240511266, 9167656653,
  9094122801, 9019998828, 8945183540, 8869670757, 8793454203, 8716527441, 8638883915, 8560516947, 8481436835, 8401619417,
  8321057571, 8239743981, 8157689201, 8074867552, 7991271243, 7906910983, 7821759834, 7735866989, 7649185588, 7561687377,
  7473363350, 7384204230, 7294200520, 7203363330, 7111661748, 7019085494, 6925624026, 6831266465, 6736024121, 6639862981,
  6542771189, 6444736556, 6345780824, 6245874842, 6144953228, 6043056531, 5940158277, 5836221352, 5731271616, 5625248908,
  5518188652, 5410016452, 5300753510, 5190371034, 5078848201, 4966169102, 4852309463, 4737243806, 4620953235, 4503414114,
  4384601945, 4264493003, 4143054978, 4020283832, 3896124235, 3770544358, 3643510643, 3514987356, 3384936302, 3253317701,
  3120087999, 2985201770, 2848609675, 2710270267, 2570111684, 2428072126, 2284084565, 2138075480, 1989964181, 1839662242,
  1687071102, 1532085201, 1374573444, 1214394867, 1051387366, 885361357, 716094318, 543314589, 366690391, 185801259,
  0]

private def c172_m0 : List Nat :=
[0, 114599036, 228607445, 342024915, 454851119, 567085711, 678728328, 789778590, 900236098, 1010100433,
  1119371156, 1228047809, 1336129912, 1443616962, 1550508433, 1656803776, 1762502415, 1867603749, 1972107149, 2076011957,
  2179317487, 2282023020, 2384127806, 2485631058, 2586531955, 2686829635, 2786523197, 2885611696, 2984094141, 3081969492,
  3179236656, 3275894483, 3371941761, 3467377210, 3562199476, 3656407122, 3749998619, 3842972331, 3935326492, 4027062470,
  4118181615, 4208685258, 4298574713, 4387851634, 4476517824, 4564574526, 4652022965, 4738864325, 4825099796, 4910730551,
  4995757744, 5080182513, 5164005951, 5247229160, 5329853224, 5411879209, 5493308163, 5574141090, 5654378950, 5734022739,
  5813073486, 5891532097, 5969399431, 6046676440, 6123364028, 6199463111, 6274974724, 6349899689, 6424238781, 6497992785,
  6571162526, 6643748751, 6715752190, 6787173555, 6858013537, 6928272811, 6997952062, 7067051955, 7135573108, 7203516118,
  7270881595, 7337670130, 7403882355, 7469518822, 7534579969, 7599066278, 7662978211, 7726316754, 7789081875, 7851274008,
  7912893567, 7973940947, 8034416521, 8094320643, 8153653646, 8212415842, 8270607488, 8328228854, 8385280190, 8441761724,
  8497673662, 8553016190, 8607789434, 8661993535, 8715628612, 8768694762, 8821192058, 8873120514, 8924480158, 8975270995,
  9025493006, 9075146149, 9124230357, 9172745539, 9220691580, 9268068299, 9314875530, 9361113083, 9406780742, 9451878264,
  9496405380, 9540362305, 9583749649, 9626566966, 9668813867, 9710489847, 9751594373, 9792126972, 9832087051, 9871473986,
  9910287675, 9948527429, 9986192526, 10023282212, 10059795700, 10095732170, 10131090767, 10165870701, 10200071046, 10233690840,
  10266729085, 10299184848, 10331057054, 10362344589, 10393046406, 10423161308, 10452688392, 10481626486, 10509974262, 10537730347,
  10564893321, 10591461718, 10617434145, 10642809037, 10667584778, 10691759700, 10715332083, 10738300280, 10760662457, 10782416723,
  10803561124, 10824093847, 10844012917, 10863315993, 10882000981, 10900065646, 10917507550, 10934324420, 10950513645, 10966072836,
  10980999185, 10995290024, 11008942531, 11021953782, 11034320775, 11046040385, 11057109357, 11067524344, 11077281882, 11086378384,
  11094810145, 11102573294, 11109663959, 11116077968, 11121810988, 11126858516, 11131215866, 11134878158, 11137840308, 11140097007,
  11141642714, 11142471631, 11142577753, 11141954691, 11140595733, 11138493816, 11135641487, 11132030869, 11127653613, 11122500844,
  11116563122, 11109830299, 11102291461, 11093934812, 11084747515, 11074715506, 11063823211, 11052053197, 11039385646, 11025796718,
  11011823425, 10997464063, 10982716900, 10967580196, 10952113790, 10936344927, 10920179187, 10903614767, 10886645578, 10869274046,
  10851498311, 10833316492, 10814726690, 10795722596, 10776306662, 10756476928, 10736231411, 10715568110, 10694480480, 10672961890,
  10651019384, 10628660088, 10605863390, 10582622432, 10558953762, 10534850487, 10510315147, 10485369432, 10459977566, 10434132405,
  10407836440, 10381097100, 10353902179, 10326249247, 10298135835, 10269559466, 10240517621, 10211012853, 10181042614, 10150599150,
  10119679805, 10088287167, 10056418547, 10024081866, 9991263741, 9957945186, 9924134139, 9889827717, 9855116612, 9819826521,
  9784037727, 9747747216, 9710951931, 9673648775, 9635834606, 9597506239, 9558660445, 9519288045, 9479391623, 9438967808,
  9398013179, 9356524266, 9314497545, 9271923251, 9228803952, 9185135963, 9140915555, 9096138916, 9050795719, 9004888520,
  8958413350, 8911366150, 8863742807, 8815539141, 8766750905, 8717373778, 8667396440, 8616821360, 8565643995, 8513859721,
  8461463833, 8408451545, 8354905757, 8300894842, 8246237455, 8190943203, 8134991802, 8078377745, 8021110813, 7963169912,
  7904549242, 7845337913, 7785434726, 7724833493, 7663527931, 7601511595, 7538777922, 7475320226, 7411148798, 7346239466,
  7280585101, 7214178378, 7147029843, 7079113806, 7010422468, 6940966528, 6870719038, 6799729181, 6727950086, 6655353488,
  6581930369, 6507671440, 6432567193, 6356628725, 6279825111, 6202146057, 6123581009, 6044119071, 5963771540, 5882504386,
  5800305737, 5717163388, 5633099063, 5548083593, 5462051577, 5375043543, 5287032997, 5197982804, 5107918799, 5016780799,
  4924604203, 4831314589, 4736933131, 4641431008, 4544787367, 4446986266, 4348003397, 4247813247, 4146396880, 4043730621,
  3939789927, 3834551028, 3727981563, 3620077443, 3510783280, 3400067184, 3287895531, 3174232515, 3059039864, 2942277713,
  2823902414, 2703868439, 2582126336, 2458634533, 2333321027, 2206123860, 2076975825, 1945803196, 1812525048, 1677052678,
  1539287201, 1399122665, 1256427499, 1111060140, 962857718, 811629625, 657151907, 499150756, 337290811, 171144444,
  0]

private def c172_out : List Nat :=
[0, 114599026, 228607426, 342024887, 454851082, 567085665, 678728274, 789778528, 900236027, 1010100353,
  1119371068, 1228047713, 1336129807, 1443616849, 1550508312, 1656803647, 1762502278, 1867603604, 1972106996, 2076011797,
  2179317319, 2282022845, 2384127623, 2485630868, 2586531757, 2686829430, 2786522985, 2885611477, 2984093915, 3081969259,
  3179236416, 3275894236, 3371941507, 3467376949, 3562199208, 3656406848, 3749998338, 3842972043, 3935326198, 4027062170,
  4118181309, 4208684946, 4298574395, 4387851310, 4476517494, 4564574190, 4652022624, 4738863978, 4825099443, 4910730192,
  4995757380, 5080182143, 5164005576, 5247228780, 5329852839, 5411878819, 5493307768, 5574140691, 5654378547, 5734022331,
  5813073074, 5891531680, 5969399010, 6046676014, 6123363598, 6199462677, 6274974286, 6349899247, 6424238335, 6497992336,
  6571162073, 6643748295, 6715751731, 6787173092, 6858013071, 6928272342, 6997951589, 7067051479, 7135572628, 7203515635,
  7270881109, 7337669641, 7403881863, 7469518327, 7534579472, 7599065778, 7662977708, 7726316248, 7789081366, 7851273496,
  7912893052, 7973940429, 8034416001, 8094320121, 8153653122, 8212415316, 8270606960, 8328228324, 8385279658, 8441761190,
  8497673126, 8553015652, 8607788894, 8661992993, 8715628068, 8768694216, 8821191511, 8873119966, 8924479609, 8975270445,
  9025492455, 9075145597, 9124229804, 9172744985, 9220691024, 9268067742, 9314874972, 9361112524, 9406780182, 9451877703,
  9496404818, 9540361742, 9583749086, 9626566402, 9668813302, 9710489282, 9751593808, 9792126407, 9832086486, 9871473421,
  9910287110, 9948526864, 9986191961, 10023281647, 10059795135, 10095731605, 10131090202, 10165870136, 10200070481, 10233690275,
  10266728520, 10299184283, 10331056490, 10362344025, 10393045842, 10423160744, 10452687828, 10481625923, 10509973700, 10537729785,
  10564892760, 10591461158, 10617433586, 10642808479, 10667584221, 10691759144, 10715331527, 10738299725, 10760661903, 10782416169,
  10803560571, 10824093295, 10844012366, 10863315443, 10882000432, 10900065098, 10917507003, 10934323874, 10950513100, 10966072292,
  10980998643, 10995289483, 11008941992, 11021953244, 11034320238, 11046039849, 11057108822, 11067523811, 11077281351, 11086377854,
  11094809617, 11102572768, 11109663435, 11116077446, 11121810468, 11126857997, 11131215349, 11134877643, 11137839795, 11140096496,
  11141642205, 11142471124, 11142577248, 11141954189, 11140595234, 11138493319, 11135640993, 11132030377, 11127653123, 11122500356,
  11116562637, 11109829816, 11102290981, 11093934334, 11084747039, 11074715032, 11063822740, 11052052729, 11039385181, 11025796256,
  11011822966, 10997463606, 10982716445, 10967579743, 10952113339, 10936344479, 10920178742, 10903614325, 10886645139, 10869273609,
  10851497876, 10833316060, 10814726260, 10795722169, 10776306238, 10756476506, 10736230992, 10715567694, 10694480066, 10672961479,
  10651018975, 10628659681, 10605862986, 10582622031, 10558953363, 10534850091, 10510314754, 10485369042, 10459977178, 10434132019,
  10407836057, 10381096719, 10353901800, 10326248871, 10298135462, 10269559096, 10240517253, 10211012488, 10181042252, 10150598791,
  10119679449, 10088286813, 10056418196, 10024081517, 9991263395, 9957944842, 9924133798, 9889827378, 9855116276, 9819826188,
  9784037397, 9747746889, 9710951607, 9673648453, 9635834286, 9597505922, 9558660130, 9519287733, 9479391314, 9438967502,
  9398012876, 9356523966, 9314497248, 9271922957, 9228803661, 9185135675, 9140915270, 9096138633, 9050795439, 9004888243,
  8958413076, 8911365879, 8863742539, 8815538876, 8766750642, 8717373517, 8667396182, 8616821105, 8565643743, 8513859472,
  8461463587, 8408451301, 8354905516, 8300894603, 8246237219, 8190942970, 8134991572, 8078377518, 8021110589, 7963169691,
  7904549024, 7845337698, 7785434513, 7724833283, 7663527723, 7601511389, 7538777718, 7475320025, 7411148599, 7346239270,
  7280584908, 7214178188, 7147029655, 7079113621, 7010422286, 6940966349, 6870718862, 6799729007, 6727949915, 6655353319,
  6581930203, 6507671277, 6432567032, 6356628566, 6279824955, 6202145904, 6123580858, 6044118923, 5963771395, 5882504244,
  5800305598, 5717163252, 5633098929, 5548083462, 5462051449, 5375043418, 5287032875, 5197982684, 5107918682, 5016780685,
  4924604092, 4831314481, 4736933026, 4641430906, 4544787268, 4446986170, 4348003304, 4247813156, 4146396792, 4043730536,
  3939789845, 3834550948, 3727981486, 3620077369, 3510783209, 3400067116, 3287895466, 3174232453, 3059039805, 2942277657,
  2823902361, 2703868388, 2582126288, 2458634488, 2333320984, 2206123820, 2076975788, 1945803162, 1812525016, 1677052649,
  1539287175, 1399122642, 1256427478, 1111060122, 962857703, 811629613, 657151898, 499150749, 337290806, 171144441,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 380 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 250 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 70913880 71463600 1000000 tailC_130_1024 250 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 145011109978 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    145011109978 * 549720 ^ 40 ≤ 6 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 6 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 380, (runPrimalTours 380 130 1024 40 (gsInitList180 380)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 380) (b := 130) (epsP := 1024) (s_sub_b := 250) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 70913880) (bp := 71463600) (p := 549720) (q := 1000000)
    (D := 1000000000) (A := 145011109978) (B := 6) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 380 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 208) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 380 172 44000 1 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 208) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 380 172 44000 15 u130 = c172_out := by
  have ha0 : runPrimalTours 380 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 380 172 44000 15 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 380 172 44000 t u130) (show (15 : Nat) = 14 + 1 from rfl)).trans
      ((runPrimalTours_add 380 172 44000 14 1 u130).trans
        ((congrArg (runPrimalTours 380 172 44000 1) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 380 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 380 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 114599022 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 380 W14_D_FIN W14_EPS_172 (runCone 380 w14OuterCone c172_out) = 114599022 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 114599022 D24 (30426911 * 30426911) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 380 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 380 380 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 380 380 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 380, (gsSchedUQ24_180 380 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 380 w14OuterStages = (runPrimalTours 380 172 W14_EPS_172 15 (runPrimalTours 380 130 W14_EPS_PRE 40 (gsInitList180 380))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 380 w14OuterStages = (runPrimalTours 380 172 44000 15 (runPrimalTours 380 130 1024 40 (gsInitList180 380))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 15 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 380 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 380) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 380) (le_refl 380)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 380) (le_refl 380)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 114599022 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 380 W14_D_FIN W14_EPS_172
            (runCone 380 w14OuterCone (gsSchedUQ24_180 380 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 380 W14_D_FIN W14_EPS_172 (runCone 380 w14OuterCone c172_out) := hmono_n
      _ = 114599022 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((114599022 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((30426911 * 30426911 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
