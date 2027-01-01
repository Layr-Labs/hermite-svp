import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 475` Hermite Multiplier (`gamma = 688639 / 10000 = 68.863900`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x28` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `142006745` (`gamma_exact = 68.863811 <= 68.863900`).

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
def W14_GAMMA_NUM : Nat := 688639
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 28 W14_EPS_172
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
[0, 1197270912, 2389490048, 3576657408, 4758772992, 5935836800, 7107848832, 8274809088, 9436717568, 10593574272,
  11745379200, 12892132352, 14033833728, 15170483328, 16302081152, 17428627200, 18550121472, 19666563968, 20777954688, 21884293632,
  22985580800, 24081816192, 25172999808, 26259131648, 27340211712, 28416240000, 29487216512, 30553141248, 31614014208, 32669835392,
  33720604800, 34766322432, 35806988288, 36842602368, 37873164672, 38898675200, 39919133952, 40934540928, 41944896128, 42950199552,
  43950451200, 44945651072, 45935799168, 46920895488, 47900940032, 48875932800, 49845873792, 50810763008, 51770600448, 52725386112,
  53675120000, 54619802112, 55559432448, 56494011008, 57423537792, 58348012800, 59267436032, 60181807488, 61091127168, 61995395072,
  62894611200, 63788775552, 64677888128, 65561948928, 66440957952, 67314915200, 68183820672, 69047674368, 69906476288, 70760226432,
  71608924800, 72452571392, 73291166208, 74124709248, 74953200512, 75776640000, 76595027712, 77408363648, 78216647808, 79019880192,
  79818060800, 80611189632, 81399266688, 82182291968, 82960265472, 83733187200, 84501057152, 85263875328, 86021641728, 86774356352,
  87522019200, 88264630272, 89002189568, 89734697088, 90462152832, 91184556800, 91901908992, 92614209408, 93321458048, 94023654912,
  94720800000, 95412893312, 96099934848, 96781924608, 97458862592, 98130748800, 98797583232, 99459365888, 100116096768, 100767775872,
  101414403200, 102055978752, 102692502528, 103323974528, 103950394752, 104571763200, 105188079872, 105799344768, 106405557888, 107006719232,
  107602828800, 108193886592, 108779892608, 109360846848, 109936749312, 110507600000, 111073398912, 111634146048, 112189841408, 112740484992,
  113286076800, 113826616832, 114362105088, 114892541568, 115417926272, 115938259200, 116453540352, 116963769728, 117468947328, 117969073152,
  118464147200, 118954169472, 119439139968, 119919058688, 120393925632, 120863740800, 121328504192, 121788215808, 122242875648, 122692483712,
  123137040000, 123576544512, 124010997248, 124440398208, 124864747392, 125284044800, 125698290432, 126107484288, 126511626368, 126910716672,
  127304755200, 127693741952, 128077676928, 128456560128, 128830391552, 129199171200, 129562899072, 129921575168, 130275199488, 130623772032,
  130967292800, 131305761792, 131639179008, 131967544448, 132290858112, 132609120000, 132922330112, 133230488448, 133533595008, 133831649792,
  134124652800, 134412604032, 134695503488, 134973351168, 135246147072, 135513891200, 135776583552, 136034224128, 136286812928, 136534349952,
  136776835200, 137014268672, 137246650368, 137473980288, 137696258432, 137913484800, 138125659392, 138332782208, 138534853248, 138731872512,
  138923840000, 139110755712, 139292619648, 139469431808, 139641192192, 139807900800, 139969557632, 140126162688, 140277715968, 140424217472,
  140565667200, 140702065152, 140833411328, 140959705728, 141080948352, 141197139200, 141308278272, 141414365568, 141515401088, 141611384832,
  141702316800, 141788196992, 141869025408, 141944802048, 142015526912, 142081200000, 142141821312, 142197390848, 142247908608, 142293374592,
  142333788800, 142369151232, 142399461888, 142424720768, 142444927872, 142460083200, 142470186752, 142475238528, 142475238528, 142470186752,
  142460083200, 142444927872, 142424720768, 142399461888, 142369151232, 142333788800, 142293374592, 142247908608, 142197390848, 142141821312,
  142081200000, 142015526912, 141944802048, 141869025408, 141788196992, 141702316800, 141611384832, 141515401088, 141414365568, 141308278272,
  141197139200, 141080948352, 140959705728, 140833411328, 140702065152, 140565667200, 140424217472, 140277715968, 140126162688, 139969557632,
  139807900800, 139641192192, 139469431808, 139292619648, 139110755712, 138923840000, 138731872512, 138534853248, 138332782208, 138125659392,
  137913484800, 137696258432, 137473980288, 137246650368, 137014268672, 136776835200, 136534349952, 136286812928, 136034224128, 135776583552,
  135513891200, 135246147072, 134973351168, 134695503488, 134412604032, 134124652800, 133831649792, 133533595008, 133230488448, 132922330112,
  132609120000, 132290858112, 131967544448, 131639179008, 131305761792, 130967292800, 130623772032, 130275199488, 129921575168, 129562899072,
  129199171200, 128830391552, 128456560128, 128077676928, 127693741952, 127304755200, 126910716672, 126511626368, 126107484288, 125698290432,
  125284044800, 124864747392, 124440398208, 124010997248, 123576544512, 123137040000, 122692483712, 122242875648, 121788215808, 121328504192,
  120863740800, 120393925632, 119919058688, 119439139968, 118954169472, 118464147200, 117969073152, 117468947328, 116963769728, 116453540352,
  115938259200, 115417926272, 114892541568, 114362105088, 113826616832, 113286076800, 112740484992, 112189841408, 111634146048, 111073398912,
  110507600000, 109936749312, 109360846848, 108779892608, 108193886592, 107602828800, 107006719232, 106405557888, 105799344768, 105188079872,
  104571763200, 103950394752, 103323974528, 102692502528, 102055978752, 101414403200, 100767775872, 100116096768, 99459365888, 98797583232,
  98130748800, 97458862592, 96781924608, 96099934848, 95412893312, 94720800000, 94023654912, 93321458048, 92614209408, 91901908992,
  91184556800, 90462152832, 89734697088, 89002189568, 88264630272, 87522019200, 86774356352, 86021641728, 85263875328, 84501057152,
  83733187200, 82960265472, 82182291968, 81399266688, 80611189632, 79818060800, 79019880192, 78216647808, 77408363648, 76595027712,
  75776640000, 74953200512, 74124709248, 73291166208, 72452571392, 71608924800, 70760226432, 69906476288, 69047674368, 68183820672,
  67314915200, 66440957952, 65561948928, 64677888128, 63788775552, 62894611200, 61995395072, 61091127168, 60181807488, 59267436032,
  58348012800, 57423537792, 56494011008, 55559432448, 54619802112, 53675120000, 52725386112, 51770600448, 50810763008, 49845873792,
  48875932800, 47900940032, 46920895488, 45935799168, 44945651072, 43950451200, 42950199552, 41944896128, 40934540928, 39919133952,
  38898675200, 37873164672, 36842602368, 35806988288, 34766322432, 33720604800, 32669835392, 31614014208, 30553141248, 29487216512,
  28416240000, 27340211712, 26259131648, 25172999808, 24081816192, 22985580800, 21884293632, 20777954688, 19666563968, 18550121472,
  17428627200, 16302081152, 15170483328, 14033833728, 12892132352, 11745379200, 10593574272, 9436717568, 8274809088, 7107848832,
  5935836800, 4758772992, 3576657408, 2389490048, 1197270912, 0]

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
[0, 171719069, 342718193, 512997379, 682556636, 851395974, 1019515405, 1186914942, 1353594599, 1519554393,
  1684794341, 1849314463, 2013114778, 2176195309, 2338556079, 2500197113, 2661118436, 2821320076, 2980802061, 3139564420,
  3297607184, 3454930384, 3611534053, 3767418225, 3922582934, 4077028215, 4230754104, 4383760639, 4536047856, 4687615794,
  4838464492, 4988593988, 5138004322, 5286695533, 5434667662, 5581920748, 5728454831, 5874269951, 6019366148, 6163743460,
  6307401927, 6450341588, 6592562480, 6734064640, 6874848104, 7014912908, 7154259085, 7292886669, 7430795691, 7567986181,
  7704458168, 7840211678, 7975246735, 8109563362, 8243161579, 8376041404, 8508202852, 8639645935, 8770370662, 8900377039,
  9029665069, 9158234751, 9286086080, 9413219046, 9539633637, 9665329835, 9790307617, 9914566955, 10038107817, 10160930163,
  10283033949, 10404419123, 10525085628, 10645033399, 10764262364, 10882772443, 11000563547, 11117635580, 11233988435, 11349621997,
  11464536139, 11578730723, 11692205601, 11804960612, 11916995581, 12028310319, 12138904622, 12248778270, 12357931025, 12466362666,
  12574072991, 12681061816, 12787328972, 12892874307, 12997697684, 13101798988, 13205178112, 13307834967, 13409769475, 13510981575,
  13611471218, 13711238370, 13810283007, 13908605120, 14006204711, 14103081794, 14199236393, 14294668545, 14389378296, 14483365703,
  14576630832, 14669173760, 14760994571, 14852093359, 14942470226, 15032125282, 15121058645, 15209270439, 15296760796, 15383529854,
  15469577758, 15554904658, 15639510711, 15723396077, 15806560922, 15889005416, 15970729733, 16051734051, 16132018552, 16211583426,
  16290428874, 16368555100, 16445962308, 16522650705, 16598620495, 16673871886, 16748405083, 16822220291, 16895317720, 16967697578,
  17039360071, 17110305403, 17180533774, 17250045382, 17318840421, 17386919083, 17454281555, 17520928021, 17586858658, 17652073640,
  17716573134, 17780357303, 17843426304, 17905780286, 17967419395, 18028343770, 18088553542, 18148048834, 18206829759, 18264896422,
  18322248917, 18378887330, 18434811735, 18490022194, 18544518760, 18598301472, 18651370358, 18703725432, 18755366695, 18806294135,
  18856507726, 18906007426, 18954793176, 19002864903, 19050222515, 19096865903, 19142794940, 19188009480, 19232509357, 19276294386,
  19319364359, 19361719047, 19403358198, 19444281537, 19484488764, 19523979553, 19562753552, 19600810382, 19638149634, 19674770871,
  19710673624, 19745857394, 19780321646, 19814065811, 19847089283, 19879391417, 19910971529, 19941828891, 19971962733, 20001372237,
  20030056538, 20058014720, 20085245811, 20111748782, 20137522545, 20162565946, 20186877762, 20210456697, 20233301377, 20255410343,
  20276782043, 20297414827, 20317306933, 20336456480, 20354861450, 20372519675, 20389428810, 20405586300, 20420994268, 20435654882,
  20449570191, 20462742080, 20475172482, 20486863293, 20497817092, 20508035098, 20517519136, 20526270997, 20534292432, 20541585156,
  20548150846, 20553991142, 20559107647, 20563501881, 20567175372, 20570129610, 20572366047, 20573886098, 20574691140, 20574782464,
  20574161370, 20572829121, 20570786942, 20568036018, 20564577446, 20560412334, 20555541751, 20549966727, 20543688252, 20536707277,
  20529024713, 20520641429, 20511558203, 20501775824, 20491295040, 20480116560, 20468241048, 20455669129, 20442402060, 20428441614,
  20413788155, 20398442120, 20382403784, 20365673380, 20348251213, 20330137424, 20311332108, 20291836045, 20271649231, 20250771614,
  20229203094, 20206943523, 20183992703, 20160350387, 20136016407, 20110990413, 20085272002, 20058860717, 20031756186, 20003957843,
  19975465067, 19946277322, 19916393871, 19885814360, 19854538077, 19822564099, 19789891441, 19756519053, 19722445821, 19687670724,
  19652192513, 19616009867, 19579121396, 19541525637, 19503221224, 19464206541, 19424479892, 19384039501, 19342883774, 19301010903,
  19258418593, 19215104876, 19171067598, 19126304335, 19080812881, 19034590583, 18987635082, 18939943465, 18891513004, 18842340770,
  18792423697, 18741758621, 18690342214, 18638170979, 18585241300, 18531549407, 18477091370, 18421863107, 18365860320, 18309078711,
  18251513592, 18193160064, 18134013008, 18074067070, 18013316643, 17951755858, 17889378555, 17826178272, 17762148218, 17697281335,
  17631570067, 17565006439, 17497582024, 17429287893, 17360114565, 17290051952, 17219089286, 17147215069, 17074416883, 17000681321,
  16925993834, 16850338524, 16773697905, 16696052536, 16617380573, 16537657105, 16456852436, 16375572118, 16293824074, 16211594925,
  16128865687, 16045644301, 15961927886, 15877807138, 15793107756, 15707910027, 15622210938, 15536007437, 15449296429, 15362074775,
  15274339293, 15186086758, 15097307994, 15008005589, 14918176175, 14827816334, 14736922599, 14645491451, 14553513127, 14460990200,
  14367918989, 14274295768, 14180116729, 14085371549, 13990062789, 13894186483, 13797738577, 13700714962, 13603111463, 13504923836,
  13406147766, 13306771938, 13206798825, 13106223889, 13005042511, 12903249991, 12800841548, 12697900088, 12594493989, 12490441913,
  12385753472, 12280408387, 12174401158, 12067741571, 11960408539, 11852396269, 11743793877, 11634500171, 11524508970, 11413813998,
  11302408817, 11190286872, 11077441486, 10963882956, 10849587119, 10734546854, 10618754845, 10502221647, 10384921579, 10266846852,
  10148008174, 10028378607, 9908007344, 9786847526, 9664870897, 9542068452, 9418430913, 9293948784, 9168633175, 9042453175,
  8915398502, 8787458616, 8658622636, 8528901874, 8398262316, 8266692105, 8134179053, 8000744902, 7866360502, 7730960470,
  7594585354, 7457208682, 7318793339, 7179365184, 7038864057, 6897325382, 6754674764, 6610933404, 6466072510, 6320071259,
  6172913741, 6024575683, 5875031608, 5724262619, 5572245081, 5418954494, 5264367134, 5108450690, 4951201126, 4792563111,
  4632504816, 4470992683, 4307990978, 4143461506, 3977364487, 3809656367, 3640291719, 3469221205, 3296403379, 3121766377,
  2945248401, 2766782422, 2586294919, 2403705201, 2218924844, 2031855286, 1842390967, 1650400792, 1455743796, 1258257877,
  1057753449, 854007991, 646749843, 435647227, 220279676, 0]

private def eVec130 : List Nat :=
[0, 10033471, 20027134, 29980676, 39893789, 49766168, 59597509, 69387513, 79135884, 88842330,
  98506561, 108128290, 117707234, 127243114, 136735652, 146184575, 155589613, 164950498, 174266966, 183538757,
  192765613, 201947279, 211083504, 220174040, 229218642, 238217068, 247169078, 256074439, 264932915, 273744280,
  282508305, 291224768, 299893448, 308514128, 317086595, 325610637, 334086045, 342512616, 350890147, 359218439,
  367497296, 375726525, 383905935, 392035341, 400114557, 408143402, 416121699, 424049271, 431925946, 439751555,
  447525930, 455248908, 462920327, 470540030, 478107861, 485623667, 493087299, 500498609, 507857453, 515163689,
  522417180, 529617787, 536765379, 543859825, 550900995, 557888766, 564823014, 571703619, 578530464, 585303434,
  592022416, 598687301, 605297982, 611854354, 618356315, 624803765, 631196608, 637534748, 643818094, 650046556,
  656220047, 662338481, 668401778, 674409855, 680362637, 686260047, 692102013, 697888464, 703619332, 709294553,
  714914067, 720477819, 725985757, 731437834, 736834007, 742174237, 747458489, 752686730, 757858934, 762975076,
  768035137, 773039099, 777986949, 782878678, 787714280, 792493753, 797217096, 801884315, 806495416, 811050410,
  815549310, 819992133, 824378900, 828709632, 832984356, 837203101, 841365898, 845472781, 849523788, 853518958,
  857458335, 861341964, 865169891, 868942169, 872658850, 876319989, 879925644, 883475875, 886970746, 890410321,
  893794667, 897123853, 900397953, 903617038, 906781186, 909890474, 912944982, 915944792, 918889990, 921780659,
  924616889, 927398770, 930126392, 932799850, 935419238, 937984653, 940496195, 942953964, 945358061, 947708590,
  950005657, 952249367, 954439830, 956577155, 958661453, 960692838, 962671422, 964597322, 966470653, 968291535,
  970060087, 971776429, 973440684, 975052973, 976613422, 978122157, 979579303, 980984988, 982339342, 983642494,
  984894574, 986095716, 987246051, 988345714, 989394840, 990393563, 991342022, 992240353, 993088695, 993887187,
  994635969, 995335182, 995984967, 996585467, 997136826, 997639186, 998092692, 998497490, 998853726, 999161545,
  999421095, 999632524, 999795980, 999911611, 999979568, 1000000000, 999973058, 999898892, 999777654, 999609495,
  999394570, 999133029, 998825026, 998470715, 998070249, 997623784, 997131474, 996593473, 996009938, 995381023,
  994706885, 993987681, 993223566, 992414698, 991561233, 990663329, 989721143, 988734834, 987704740, 986631198,
  985514542, 984355105, 983153215, 981909199, 980623380, 979296081, 977927620, 976518314, 975068478, 973578423,
  972048458, 970478890, 968870025, 967222163, 965535607, 963810652, 962047594, 960246727, 958408341, 956532725,
  954620165, 952670946, 950685349, 948663655, 946606140, 944513081, 942384751, 940221421, 938023360, 935790836,
  933524114, 931223457, 928889125, 926521378, 924120473, 921686665, 919220208, 916721351, 914190345, 911627436,
  909032871, 906406892, 903749741, 901061659, 898342882, 895593648, 892814190, 890004741, 887165532, 884296791,
  881398746, 878471622, 875515642, 872531030, 869518004, 866476784, 863407587, 860310627, 857186118, 854034273,
  850855301, 847649411, 844416810, 841157704, 837872296, 834560789, 831223384, 827860279, 824471673, 821057762,
  817618739, 814154800, 810666134, 807152933, 803615385, 800053677, 796467996, 792858525, 789225447, 785568945,
  781889199, 778186386, 774460685, 770712272, 766941321, 763148006, 759332499, 755494970, 751635589, 747754524,
  743851942, 739928008, 735982887, 732016742, 728029733, 724022023, 719993769, 715945130, 711876263, 707787324,
  703678466, 699549844, 695401608, 691233911, 687046901, 682840728, 678615538, 674371477, 670108692, 665827327,
  661527523, 657209423, 652873167, 648518896, 644146748, 639756860, 635349369, 630924410, 626482118, 622022625,
  617546065, 613052569, 608542266, 604015286, 599471758, 594911808, 590335564, 585759320, 581183076, 576606832,
  572030588, 567454344, 562878100, 558301856, 553725612, 549149368, 544573124, 539996880, 535420636, 530844392,
  526268148, 521691904, 517115660, 512539416, 507963172, 503386928, 498810684, 494234440, 489658196, 485081952,
  480505708, 475929464, 471353220, 466776976, 462200732, 457624488, 453048244, 448472000, 443895756, 439319512,
  434743268, 430167024, 425590780, 421014536, 416438292, 411862048, 407285804, 402709560, 398133315, 393557070,
  388980825, 384404580, 379828335, 375252090, 370675845, 366099600, 361523355, 356947110, 352370865, 347794620,
  343218375, 338642130, 334065885, 329489640, 324913395, 320337150, 315760905, 311184660, 306608415, 302032170,
  297455925, 292879680, 288303435, 283727190, 279150945, 274574700, 269998455, 265422210, 260845965, 256269720,
  251693475, 247117230, 242540985, 237964740, 233388495, 228812250, 224236005, 219659760, 215083515, 210507270,
  205931025, 201354780, 196778535, 192202290, 187626045, 183049800, 178473555, 173897310, 169321065, 164744820,
  160168575, 155592330, 151016085, 146439840, 141863595, 137287350, 132711105, 128134860, 123558615, 118982370,
  114406125, 109829880, 105253635, 100677390, 96101145, 91524900, 86948655, 82372410, 77796165, 73219920,
  68643675, 64067430, 59491185, 54914940, 50338695, 45762450, 41186205, 36609960, 32033715, 27457470,
  22881225, 18304980, 13728735, 9152490, 4576245, 0]

private def u130 : List Nat :=
[0, 171719070, 342718194, 512997380, 682556638, 851395976, 1019515407, 1186914945, 1353594602, 1519554396,
  1684794345, 1849314467, 2013114782, 2176195313, 2338556084, 2500197118, 2661118441, 2821320082, 2980802067, 3139564426,
  3297607190, 3454930391, 3611534060, 3767418232, 3922582942, 4077028223, 4230754112, 4383760647, 4536047865, 4687615803,
  4838464501, 4988593998, 5138004332, 5286695543, 5434667672, 5581920759, 5728454842, 5874269962, 6019366159, 6163743472,
  6307401939, 6450341600, 6592562492, 6734064653, 6874848117, 7014912921, 7154259098, 7292886683, 7430795705, 7567986195,
  7704458182, 7840211693, 7975246750, 8109563377, 8243161594, 8376041420, 8508202868, 8639645951, 8770370678, 8900377055,
  9029665086, 9158234768, 9286086097, 9413219063, 9539633655, 9665329853, 9790307635, 9914566973, 10038107835, 10160930182,
  10283033968, 10404419142, 10525085647, 10645033418, 10764262384, 10882772463, 11000563567, 11117635600, 11233988455, 11349622018,
  11464536160, 11578730744, 11692205622, 11804960633, 11916995603, 12028310341, 12138904644, 12248778292, 12357931047, 12466362688,
  12574073014, 12681061839, 12787328995, 12892874330, 12997697707, 13101799012, 13205178136, 13307834991, 13409769499, 13510981599,
  13611471242, 13711238394, 13810283032, 13908605145, 14006204736, 14103081819, 14199236418, 14294668570, 14389378322, 14483365729,
  14576630858, 14669173786, 14760994597, 14852093385, 14942470252, 15032125308, 15121058672, 15209270466, 15296760823, 15383529881,
  15469577785, 15554904685, 15639510738, 15723396104, 15806560950, 15889005444, 15970729761, 16051734079, 16132018580, 16211583454,
  16290428902, 16368555128, 16445962336, 16522650734, 16598620524, 16673871915, 16748405112, 16822220320, 16895317749, 16967697607,
  17039360100, 17110305432, 17180533803, 17250045411, 17318840450, 17386919113, 17454281585, 17520928051, 17586858688, 17652073670,
  17716573164, 17780357333, 17843426334, 17905780316, 17967419425, 18028343800, 18088553572, 18148048864, 18206829789, 18264896453,
  18322248948, 18378887361, 18434811766, 18490022225, 18544518791, 18598301503, 18651370389, 18703725463, 18755366726, 18806294166,
  18856507757, 18906007457, 18954793207, 19002864934, 19050222546, 19096865934, 19142794971, 19188009511, 19232509388, 19276294417,
  19319364390, 19361719078, 19403358229, 19444281568, 19484488795, 19523979584, 19562753583, 19600810413, 19638149665, 19674770902,
  19710673655, 19745857425, 19780321677, 19814065842, 19847089314, 19879391448, 19910971560, 19941828922, 19971962764, 20001372268,
  20030056569, 20058014751, 20085245842, 20111748813, 20137522576, 20162565977, 20186877793, 20210456728, 20233301408, 20255410374,
  20276782074, 20297414858, 20317306964, 20336456511, 20354861481, 20372519706, 20389428841, 20405586331, 20420994299, 20435654913,
  20449570222, 20462742111, 20475172513, 20486863324, 20497817123, 20508035129, 20517519167, 20526271028, 20534292463, 20541585187,
  20548150877, 20553991173, 20559107678, 20563501911, 20567175402, 20570129640, 20572366077, 20573886128, 20574691170, 20574782494,
  20574161400, 20572829151, 20570786972, 20568036048, 20564577476, 20560412364, 20555541781, 20549966757, 20543688282, 20536707307,
  20529024742, 20520641458, 20511558232, 20501775853, 20491295069, 20480116589, 20468241077, 20455669158, 20442402089, 20428441643,
  20413788184, 20398442149, 20382403813, 20365673408, 20348251241, 20330137452, 20311332136, 20291836073, 20271649259, 20250771642,
  20229203122, 20206943551, 20183992731, 20160350415, 20136016434, 20110990440, 20085272029, 20058860744, 20031756213, 20003957870,
  19975465094, 19946277349, 19916393898, 19885814387, 19854538103, 19822564125, 19789891467, 19756519079, 19722445847, 19687670750,
  19652192539, 19616009893, 19579121422, 19541525663, 19503221249, 19464206566, 19424479917, 19384039526, 19342883799, 19301010928,
  19258418618, 19215104901, 19171067623, 19126304359, 19080812905, 19034590607, 18987635106, 18939943489, 18891513028, 18842340794,
  18792423721, 18741758644, 18690342237, 18638171002, 18585241323, 18531549430, 18477091393, 18421863130, 18365860343, 18309078733,
  18251513614, 18193160086, 18134013030, 18074067092, 18013316665, 17951755880, 17889378577, 17826178293, 17762148239, 17697281356,
  17631570088, 17565006460, 17497582045, 17429287914, 17360114585, 17290051972, 17219089306, 17147215089, 17074416903, 17000681341,
  16925993854, 16850338544, 16773697924, 16696052555, 16617380592, 16537657124, 16456852455, 16375572137, 16293824093, 16211594943,
  16128865705, 16045644319, 15961927904, 15877807156, 15793107774, 15707910045, 15622210955, 15536007454, 15449296446, 15362074792,
  15274339310, 15186086775, 15097308011, 15008005605, 14918176191, 14827816350, 14736922615, 14645491467, 14553513143, 14460990216,
  14367919004, 14274295783, 14180116744, 14085371564, 13990062804, 13894186498, 13797738592, 13700714976, 13603111477, 13504923850,
  13406147780, 13306771952, 13206798839, 13106223903, 13005042524, 12903250004, 12800841561, 12697900101, 12594494002, 12490441926,
  12385753485, 12280408399, 12174401170, 12067741583, 11960408551, 11852396281, 11743793889, 11634500183, 11524508981, 11413814009,
  11302408828, 11190286883, 11077441497, 10963882967, 10849587130, 10734546864, 10618754855, 10502221657, 10384921589, 10266846862,
  10148008184, 10028378617, 9908007353, 9786847535, 9664870906, 9542068461, 9418430922, 9293948793, 9168633184, 9042453183,
  8915398510, 8787458624, 8658622644, 8528901882, 8398262324, 8266692113, 8134179060, 8000744909, 7866360509, 7730960477,
  7594585361, 7457208689, 7318793346, 7179365190, 7038864063, 6897325388, 6754674770, 6610933410, 6466072516, 6320071265,
  6172913746, 6024575688, 5875031613, 5724262624, 5572245086, 5418954499, 5264367139, 5108450694, 4951201130, 4792563115,
  4632504820, 4470992687, 4307990982, 4143461510, 3977364490, 3809656370, 3640291722, 3469221208, 3296403382, 3121766380,
  2945248404, 2766782424, 2586294921, 2403705203, 2218924846, 2031855288, 1842390969, 1650400794, 1455743797, 1258257878,
  1057753450, 854007992, 646749844, 435647228, 220279677, 0]

private def c172_m0 : List Nat :=
[0, 142010645, 283427935, 424251959, 564482809, 704120578, 843165364, 981617267, 1119476388, 1256742832,
  1393416705, 1529498119, 1664987184, 1799884012, 1934188717, 2067901415, 2201022224, 2333551262, 2465488649, 2596834506,
  2727588954, 2857752117, 2987324118, 3116305080, 3244695129, 3372494389, 3499702985, 3626321042, 3752348685, 3877786038,
  4002633227, 4126890374, 4250557604, 4373635038, 4496122799, 4618021007, 4739329782, 4860049243, 4980179506, 5099720687,
  5218672900, 5337036257, 5454810868, 5571996841, 5688594282, 5804603297, 5920023995, 6034856483, 6149100864, 6262757238,
  6375825701, 6488306346, 6600199262, 6711504533, 6822222243, 6932352471, 7041895291, 7150850773, 7259218981, 7366999975,
  7474193810, 7580800534, 7686820191, 7792252819, 7897098449, 8001357108, 8105028815, 8208113584, 8310611421, 8412522327,
  8513846296, 8614583316, 8714733367, 8814296422, 8913272445, 9011661392, 9109463211, 9206677842, 9303305215, 9399345251,
  9494797861, 9589662948, 9683940404, 9777630111, 9870731941, 9963245755, 10055171404, 10146508725, 10237257546, 10327417682,
  10416988934, 10505971092, 10594363932, 10682167217, 10769380695, 10856004101, 10942037153, 11027479556, 11112330998, 11196591151,
  11280259669, 11363336190, 11445820333, 11527711699, 11609009870, 11689714407, 11769824851, 11849340722, 11928261518, 12006586713,
  12084315757, 12161448075, 12237983065, 12313920099, 12389258519, 12463997639, 12538136740, 12611675071, 12684611846, 12756946244,
  12828677403, 12899804422, 12970326356, 13040242214, 13109550956, 13178251489, 13246342663, 13313823266, 13380692018, 13446947565,
  13512588471, 13577613206, 13642020134, 13705807490, 13768976641, 13831528938, 13893465711, 13954788275, 14015498284, 14075597541,
  14135087289, 14193968754, 14252243119, 14309911575, 14366975294, 14423435431, 14479293124, 14534549466, 14589205559, 14643262487,
  14696721317, 14749583097, 14801848830, 14853519477, 14904596033, 14955079529, 15004970869, 15054270914, 15102980615, 15151100877,
  15198632615, 15245576865, 15291934448, 15337706140, 15382892726, 15427495031, 15471513802, 15514949770, 15557803645, 15600076120,
  15641767870, 15682879579, 15723411913, 15763365489, 15802740906, 15841538773, 15879759681, 15917404262, 15954473069, 15990966539,
  16026885154, 16062229377, 16097000194, 16131197572, 16164821946, 16197873731, 16230353320, 16262261088, 16293597388, 16324362553,
  16354556896, 16384180673, 16413234156, 16441717593, 16469631213, 16496975222, 16523749805, 16549955089, 16575591216, 16600658304,
  16625156450, 16649085728, 16672446152, 16695237749, 16717460525, 16739114461, 16760199514, 16780715618, 16800662682, 16820040591,
  16838849164, 16857088236, 16874757616, 16891857088, 16908386410, 16924345313, 16939734011, 16954553115, 16968802178, 16982480812,
  16995588513, 17008124747, 17020089041, 17031480802, 17042299406, 17052544752, 17062216150, 17071312878, 17079834183, 17087779278,
  17095147342, 17101937521, 17108149024, 17113780927, 17118832267, 17123302045, 17127189330, 17130493046, 17133212079, 17135345382,
  17136891759, 17137850306, 17138219852, 17137999069, 17137186583, 17135780975, 17133780779, 17131184602, 17127990878, 17124197992,
  17119804277, 17114808011, 17109207549, 17103001056, 17096186641, 17088762351, 17080726372, 17072076730, 17062811083, 17052927338,
  17042423259, 17031296409, 17019544515, 17007164966, 16994155373, 16980512928, 16966234962, 16951318655, 16935761082, 16919559241,
  16902710007, 16885210125, 16867056249, 16848244914, 16828772534, 16808635403, 16787829651, 16766351406, 16744196495, 16721360586,
  16697839175, 16673627578, 16648720913, 16623114097, 16596801822, 16569778546, 16542038471, 16513575592, 16484383521, 16454455545,
  16423784600, 16392363236, 16360183573, 16327237264, 16293515433, 16259008642, 16223706741, 16187598817, 16150673073, 16112916673,
  16074315553, 16034854139, 15994514998, 15953278312, 15911120240, 15868577804, 15825649298, 15782332991, 15738627143, 15694591593,
  15650253587, 15605518704, 15560385141, 15514846809, 15468906133, 15422561254, 15375810292, 15328651346, 15281078109, 15233093032,
  15184694154, 15135879494, 15086647050, 15036990276, 14986902543, 14936390893, 14885462453, 14834096612, 14782286511, 14730048697,
  14677376279, 14624271796, 14570756937, 14516795927, 14462381622, 14407516514, 14352208030, 14296443965, 14240221889, 14183539334,
  14126393822, 14068782833, 14010708922, 13952169539, 13893156931, 13833668442, 13773706660, 13713268897, 13652363072, 13590975804,
  13529088105, 13466707915, 13403832349, 13340552101, 13276692867, 13212334930, 13147475275, 13082110847, 13016238547, 12949855234,
  12882957723, 12815542785, 12747601242, 12679135677, 12610142719, 12540618947, 12470560891, 12399965027, 12328821590, 12257133148,
  12184896016, 12112106465, 12038760682, 11964848342, 11890372000, 11815327687, 11739711344, 11663518858, 11586746049, 11509388669,
  11431442398, 11352895917, 11273751694, 11194005186, 11113651769, 11032686738, 10951105306, 10868990374, 10786410315, 10703183785,
  10619320390, 10534799845, 10449616645, 10363780570, 10277270526, 10190080712, 10102300240, 10013827909, 9924657532, 9834782826,
  9744197346, 9652894529, 9560867690, 9468127118, 9374648643, 9280425135, 9185449269, 9089731590, 8993246410, 8895985929,
  8797960846, 8699144213, 8599585212, 8499236974, 8398071232, 8296078970, 8193250898, 8089577507, 7985069895, 7879697138,
  7773448941, 7666314749, 7558283668, 7449366994, 7339530697, 7228762905, 7117051412, 7004417943, 6890833330, 6776232170,
  6660654992, 6544075303, 6426455966, 6307822818, 6188115675, 6067369936, 5945511179, 5822560578, 5698489312, 5573276528,
  5446906284, 5319354272, 5190594978, 5060609468, 4929374066, 4796864229, 4663056186, 4527917578, 4391444314, 4253581008,
  4114295769, 3973554973, 3831322814, 3687561020, 3542229725, 3395285283, 3246682164, 3096370918, 2944309972, 2790427322,
  2634661012, 2476943834, 2317202062, 2155354770, 1991313257, 1824978637, 1656244958, 1484980648, 1311044145, 1134272580,
  954475343, 771428482, 584858187, 394429098, 199713587, 0]

private def c172_out : List Nat :=
[0, 142006746, 283420158, 424240326, 564467340, 704101295, 843142288, 981590419, 1119445790, 1256708505,
  1393378671, 1529456399, 1664941799, 1799834984, 1934136068, 2067845167, 2200962398, 2333487880, 2465421733, 2596764078,
  2727515037, 2857674733, 2987243289, 3116220829, 3244607477, 3372403359, 3499608599, 3626223322, 3752247654, 3877681719,
  4002525642, 4126779546, 4250443555, 4373517791, 4496002376, 4617897431, 4739203076, 4859919429, 4980046608, 5099584727,
  5218533901, 5336894242, 5454665859, 5571848861, 5688443354, 5804449444, 5919867240, 6034696849, 6148938374, 6262591915,
  6375657568, 6488135426, 6600025578, 6711328108, 6822043100, 6932170633, 7041710781, 7150663614, 7259029197, 7366807589,
  7473998844, 7580603012, 7686620136, 7792050254, 7896893397, 8001149592, 8104818859, 8207901210, 8310396653, 8412305187,
  8513626807, 8614361502, 8714509251, 8814070027, 8913043794, 9011430508, 9109230118, 9206442562, 9303067771, 9399105666,
  9494556159, 9589419152, 9683694537, 9777382196, 9870482001, 9962993813, 10054917482, 10146252847, 10236999735, 10327157960,
  10416727325, 10505707619, 10594098617, 10681900083, 10769111765, 10855733398, 10941764700, 11027205376, 11112055113, 11196313584,
  11279980443, 11363055328, 11445537858, 11527427633, 11608724235, 11689427226, 11769536147, 11849050518, 11927969836, 12006293576,
  12084021187, 12161152094, 12237685696, 12313621364, 12388958441, 12463696240, 12537834042, 12611371097, 12684306619, 12756639785,
  12828369735, 12899495567, 12970016336, 13039931051, 13109238672, 13177938106, 13246028203, 13313507751, 13380375470, 13446630006,
  13512269923, 13577293691, 13641699674, 13705486106, 13768654356, 13831205772, 13893141687, 13954463414, 14015172607, 14075271068,
  14134760042, 14193640753, 14251914385, 14309582128, 14366645155, 14423104621, 14478961662, 14534217373, 14588872855, 14642929192,
  14696387450, 14749248677, 14801513878, 14853184012, 14904260074, 14954743095, 15004633980, 15053933588, 15102642871, 15150762734,
  15198294091, 15245237978, 15291595217, 15337366584, 15382552863, 15427154879, 15471173379, 15514609093, 15557462733, 15599734991,
  15641426540, 15682538066, 15723070235, 15763023663, 15802398949, 15841196702, 15879417513, 15917062014, 15954130757, 15990624181,
  16026542766, 16061886975, 16096657794, 16130855191, 16164479600, 16197531436, 16230011092, 16261918943, 16293255342, 16324020622,
  16354215095, 16383839018, 16412892662, 16441376276, 16469290088, 16496634304, 16523409109, 16549614630, 16575251009, 16600318364,
  16624816792, 16648746366, 16672107100, 16694899023, 16717122139, 16738776429, 16759861850, 16780378337, 16800325798, 16819704117,
  16838513115, 16856752625, 16874422457, 16891522395, 16908052196, 16924011591, 16939400795, 16954220419, 16968470015, 16982149195,
  16995257455, 17007794261, 17019759140, 17031151499, 17041970714, 17052216683, 17061888717, 17070986094, 17079508060, 17087453829,
  17094822579, 17101613456, 17107825670, 17113458296, 17118510371, 17122980896, 17126868940, 17130173427, 17132893242, 17135027340,
  17136574523, 17137533888, 17137904263, 17137684320, 17136872686, 17135467942, 17133468621, 17130873330, 17127680503, 17123888526,
  17119495730, 17114500394, 17108900873, 17102695332, 17095881880, 17088458563, 17080423568, 17071774921, 17062510279, 17052627549,
  17042124496, 17030998682, 17019247834, 17006869342, 16993860816, 16980219448, 16965942569, 16951027359, 16935470893, 16919270169,
  16902422062, 16884923317, 16866770587, 16847960408, 16828489193, 16808353237, 16787548669, 16766071617, 16743917909, 16721083212,
  16697563023, 16673352656, 16648447231, 16622841664, 16596530647, 16569508638, 16541769839, 16513308245, 16484117467, 16454190793,
  16423521160, 16392101115, 16359922781, 16326977809, 16293257324, 16258751887, 16223451348, 16187344795, 16150420430, 16112665417,
  16074065692, 16034605682, 15994267953, 15953032687, 15910876043, 15868335035, 15825407957, 15782093078, 15738388658, 15694354536,
  15650017958, 15605284503, 15560152368, 15514615464, 15468676216, 15422332765, 15375583231, 15328425713, 15280853904, 15232870255,
  15184472805, 15135659573, 15086428557, 15036773211, 14986686906, 14936176684, 14885249672, 14833885259, 14782076586, 14729840200,
  14677169210, 14624066155, 14570552725, 14516593143, 14462180266, 14407316586, 14352009530, 14296246893, 14240026246, 14183345119,
  14126201035, 14068591474, 14010518991, 13951981036, 13892969856, 13833482795, 13773522441, 13713086106, 13652181709, 13590795869,
  13528909598, 13466530836, 13403656698, 13340377878, 13276520072, 13212163563, 13147305336, 13081942336, 13016071464, 12949689579,
  12882793497, 12815379987, 12747439872, 12678975735, 12609984205, 12540461861, 12470405233, 12399810797, 12328668788, 12256981774,
  12184746070, 12111957947, 12038613592, 11964702680, 11890227766, 11815184881, 11739569966, 11663378908, 11586607527, 11509251575,
  11431306732, 11352761679, 11273618884, 11193873804, 11113521815, 11032558212, 10950978208, 10868864705, 10786286074, 10703060972,
  10619199005, 10534679888, 10449498116, 10363663469, 10277154853, 10189966468, 10102187424, 10013716521, 9924547572, 9834674294,
  9744090242, 9652788853, 9560763442, 9468024298, 9374547251, 9280325171, 9185350733, 9089634482, 8993150730, 8895891677,
  8797868022, 8699052817, 8599495244, 8499148434, 8397984120, 8295993286, 8193166642, 8089494679, 7984988495, 7879617166,
  7773370397, 7666237633, 7558207980, 7449292734, 7339457865, 7228691501, 7116981436, 7004349395, 6890766210, 6776166478,
  6660590729, 6544012468, 6426394559, 6307762839, 6188057124, 6067312813, 5945455484, 5822506311, 5698436473, 5573225117,
  5446856301, 5319305717, 5190547851, 5060563769, 4929329795, 4796821386, 4663014771, 4527877591, 4391405756, 4253543878,
  4114260067, 3973520699, 3831289968, 3687529602, 3542199736, 3395256722, 3246655031, 3096345213, 2944285695, 2790404473,
  2634639591, 2476923841, 2317183497, 2155337633, 1991297548, 1824964356, 1656232105, 1484969223, 1311034149, 1134264012,
  954468203, 771422770, 584853903, 394426242, 199712159, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 475 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 345 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 88399314 89084580 1000000 tailC_130_1024 345 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 213491899145 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    213491899145 * 685266 ^ 60 ≤ 31 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 31 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 475, (runPrimalTours 475 130 1024 60 (gsInitList180 475)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 475) (b := 130) (epsP := 1024) (s_sub_b := 345) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 88399314) (bp := 89084580) (p := 685266) (q := 1000000)
    (D := 1000000000) (A := 213491899145) (B := 31) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 475 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 303) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 475 172 44000 14 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 303) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 475 172 44000 28 u130 = c172_out := by
  have ha0 : runPrimalTours 475 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 475 172 44000 28 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 475 172 44000 t u130) (show (28 : Nat) = 14 + 14 from rfl)).trans
      ((runPrimalTours_add 475 172 44000 14 14 u130).trans
        ((congrArg (runPrimalTours 475 172 44000 14) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 475 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 475 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 142006745 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 475 W14_D_FIN W14_EPS_172 (runCone 475 w14OuterCone c172_out) = 142006745 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 142006745 D24 (688639 * 688639) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 475 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 475 475 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 475 475 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 475, (gsSchedUQ24_180 475 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 475 w14OuterStages = (runPrimalTours 475 172 W14_EPS_172 28 (runPrimalTours 475 130 W14_EPS_PRE 60 (gsInitList180 475))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 475 w14OuterStages = (runPrimalTours 475 172 44000 28 (runPrimalTours 475 130 1024 60 (gsInitList180 475))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 28 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 475 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 475) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 475) (le_refl 475)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 475) (le_refl 475)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 142006745 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 475 W14_D_FIN W14_EPS_172
            (runCone 475 w14OuterCone (gsSchedUQ24_180 475 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 475 W14_D_FIN W14_EPS_172 (runCone 475 w14OuterCone c172_out) := hmono_n
      _ = 142006745 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((142006745 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((688639 * 688639 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
