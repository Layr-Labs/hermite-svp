import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 459` Hermite Multiplier (`gamma = 598879 / 10000 = 59.887900`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x24` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `137320607` (`gamma_exact = 59.887811 <= 59.887900`).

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
def W14_GAMMA_NUM : Nat := 598879
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 24 W14_EPS_172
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
[0, 1156856704, 2308661632, 3455414784, 4597116160, 5733765760, 6865363584, 7991909632, 9113403904, 10229846400,
  11341237120, 12447576064, 13548863232, 14645098624, 15736282240, 16822414080, 17903494144, 18979522432, 20050498944, 21116423680,
  22177296640, 23233117824, 24283887232, 25329604864, 26370270720, 27405884800, 28436447104, 29461957632, 30482416384, 31497823360,
  32508178560, 33513481984, 34513733632, 35508933504, 36499081600, 37484177920, 38464222464, 39439215232, 40409156224, 41374045440,
  42333882880, 43288668544, 44238402432, 45183084544, 46122714880, 47057293440, 47986820224, 48911295232, 49830718464, 50745089920,
  51654409600, 52558677504, 53457893632, 54352057984, 55241170560, 56125231360, 57004240384, 57878197632, 58747103104, 59610956800,
  60469758720, 61323508864, 62172207232, 63015853824, 63854448640, 64687991680, 65516482944, 66339922432, 67158310144, 67971646080,
  68779930240, 69583162624, 70381343232, 71174472064, 71962549120, 72745574400, 73523547904, 74296469632, 75064339584, 75827157760,
  76584924160, 77337638784, 78085301632, 78827912704, 79565472000, 80297979520, 81025435264, 81747839232, 82465191424, 83177491840,
  83884740480, 84586937344, 85284082432, 85976175744, 86663217280, 87345207040, 88022145024, 88694031232, 89360865664, 90022648320,
  90679379200, 91331058304, 91977685632, 92619261184, 93255784960, 93887256960, 94513677184, 95135045632, 95751362304, 96362627200,
  96968840320, 97570001664, 98166111232, 98757169024, 99343175040, 99924129280, 100500031744, 101070882432, 101636681344, 102197428480,
  102753123840, 103303767424, 103849359232, 104389899264, 104925387520, 105455824000, 105981208704, 106501541632, 107016822784, 107527052160,
  108032229760, 108532355584, 109027429632, 109517451904, 110002422400, 110482341120, 110957208064, 111427023232, 111891786624, 112351498240,
  112806158080, 113255766144, 113700322432, 114139826944, 114574279680, 115003680640, 115428029824, 115847327232, 116261572864, 116670766720,
  117074908800, 117473999104, 117868037632, 118257024384, 118640959360, 119019842560, 119393673984, 119762453632, 120126181504, 120484857600,
  120838481920, 121187054464, 121530575232, 121869044224, 122202461440, 122530826880, 122854140544, 123172402432, 123485612544, 123793770880,
  124096877440, 124394932224, 124687935232, 124975886464, 125258785920, 125536633600, 125809429504, 126077173632, 126339865984, 126597506560,
  126850095360, 127097632384, 127340117632, 127577551104, 127809932800, 128037262720, 128259540864, 128476767232, 128688941824, 128896064640,
  129098135680, 129295154944, 129487122432, 129674038144, 129855902080, 130032714240, 130204474624, 130371183232, 130532840064, 130689445120,
  130840998400, 130987499904, 131128949632, 131265347584, 131396693760, 131522988160, 131644230784, 131760421632, 131871560704, 131977648000,
  132078683520, 132174667264, 132265599232, 132351479424, 132432307840, 132508084480, 132578809344, 132644482432, 132705103744, 132760673280,
  132811191040, 132856657024, 132897071232, 132932433664, 132962744320, 132988003200, 133008210304, 133023365632, 133033469184, 133038520960,
  133038520960, 133033469184, 133023365632, 133008210304, 132988003200, 132962744320, 132932433664, 132897071232, 132856657024, 132811191040,
  132760673280, 132705103744, 132644482432, 132578809344, 132508084480, 132432307840, 132351479424, 132265599232, 132174667264, 132078683520,
  131977648000, 131871560704, 131760421632, 131644230784, 131522988160, 131396693760, 131265347584, 131128949632, 130987499904, 130840998400,
  130689445120, 130532840064, 130371183232, 130204474624, 130032714240, 129855902080, 129674038144, 129487122432, 129295154944, 129098135680,
  128896064640, 128688941824, 128476767232, 128259540864, 128037262720, 127809932800, 127577551104, 127340117632, 127097632384, 126850095360,
  126597506560, 126339865984, 126077173632, 125809429504, 125536633600, 125258785920, 124975886464, 124687935232, 124394932224, 124096877440,
  123793770880, 123485612544, 123172402432, 122854140544, 122530826880, 122202461440, 121869044224, 121530575232, 121187054464, 120838481920,
  120484857600, 120126181504, 119762453632, 119393673984, 119019842560, 118640959360, 118257024384, 117868037632, 117473999104, 117074908800,
  116670766720, 116261572864, 115847327232, 115428029824, 115003680640, 114574279680, 114139826944, 113700322432, 113255766144, 112806158080,
  112351498240, 111891786624, 111427023232, 110957208064, 110482341120, 110002422400, 109517451904, 109027429632, 108532355584, 108032229760,
  107527052160, 107016822784, 106501541632, 105981208704, 105455824000, 104925387520, 104389899264, 103849359232, 103303767424, 102753123840,
  102197428480, 101636681344, 101070882432, 100500031744, 99924129280, 99343175040, 98757169024, 98166111232, 97570001664, 96968840320,
  96362627200, 95751362304, 95135045632, 94513677184, 93887256960, 93255784960, 92619261184, 91977685632, 91331058304, 90679379200,
  90022648320, 89360865664, 88694031232, 88022145024, 87345207040, 86663217280, 85976175744, 85284082432, 84586937344, 83884740480,
  83177491840, 82465191424, 81747839232, 81025435264, 80297979520, 79565472000, 78827912704, 78085301632, 77337638784, 76584924160,
  75827157760, 75064339584, 74296469632, 73523547904, 72745574400, 71962549120, 71174472064, 70381343232, 69583162624, 68779930240,
  67971646080, 67158310144, 66339922432, 65516482944, 64687991680, 63854448640, 63015853824, 62172207232, 61323508864, 60469758720,
  59610956800, 58747103104, 57878197632, 57004240384, 56125231360, 55241170560, 54352057984, 53457893632, 52558677504, 51654409600,
  50745089920, 49830718464, 48911295232, 47986820224, 47057293440, 46122714880, 45183084544, 44238402432, 43288668544, 42333882880,
  41374045440, 40409156224, 39439215232, 38464222464, 37484177920, 36499081600, 35508933504, 34513733632, 33513481984, 32508178560,
  31497823360, 30482416384, 29461957632, 28436447104, 27405884800, 26370270720, 25329604864, 24283887232, 23233117824, 22177296640,
  21116423680, 20050498944, 18979522432, 17903494144, 16822414080, 15736282240, 14645098624, 13548863232, 12447576064, 11341237120,
  10229846400, 9113403904, 7991909632, 6865363584, 5733765760, 4597116160, 3455414784, 2308661632, 1156856704, 0]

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
[0, 165999284, 331278912, 495838915, 659679322, 822800166, 985201479, 1146883294, 1307845646, 1468088571,
  1627612104, 1786416282, 1944501143, 2101866725, 2258513066, 2414440206, 2569648184, 2724137039, 2877906811, 3030957541,
  3183289268, 3334902032, 3485795872, 3635970828, 3785426939, 3934164243, 4082182778, 4229482581, 4376063689, 4521926136,
  4667069957, 4811495185, 4955201851, 5098189985, 5240459615, 5382010768, 5522843469, 5662957740, 5802353601, 5941031070,
  6078990161, 6216230887, 6352753258, 6488557279, 6623642953, 6758010278, 6891659250, 7024589860, 7156802095, 7288295936,
  7419071362, 7549128344, 7678466849, 7807086839, 7934988268, 8062171086, 8188635235, 8314380650, 8439407259, 8563714981,
  8687303729, 8810173406, 8932323905, 9053755110, 9174466895, 9294459123, 9413731645, 9532284299, 9650116911, 9767229293,
  9883621240, 9999292532, 10114242930, 10228472214, 10341980183, 10454766652, 10566831452, 10678174431, 10788795452, 10898694399,
  11007871167, 11116325665, 11224057817, 11331067561, 11437354848, 11542919643, 11647761924, 11751881681, 11855278916, 11957953642,
  12059905885, 12161135680, 12261643075, 12361428126, 12460490899, 12558831470, 12656449925, 12753346357, 12849520868, 12944973568,
  13039704574, 13133714011, 13227002011, 13319568713, 13411414260, 13502538804, 13592942500, 13682625509, 13771587997, 13859830134,
  13947352095, 14034154057, 14120236202, 14205598719, 14290241811, 14374165680, 14457370532, 14539856572, 14621624006, 14702673040,
  14783003881, 14862616733, 14941511806, 15019689308, 15097149445, 15173892420, 15249918434, 15325227685, 15399820368, 15473696674,
  15546856790, 15619300899, 15691029179, 15762041804, 15832338942, 15901920755, 15970787399, 16038939024, 16106375776, 16173097795,
  16239105211, 16304398147, 16368976716, 16432841022, 16495991161, 16558427217, 16620149265, 16681157368, 16741451577, 16801031932,
  16859898461, 16918051179, 16975490085, 17032215168, 17088226403, 17143523746, 17198107140, 17251976511, 17305131766, 17357572798,
  17409299478, 17460311662, 17510609183, 17560191855, 17609059471, 17657211802, 17704648597, 17751369580, 17797374451, 17842662884,
  17887234527, 17931089001, 17974225897, 18016644777, 18058345174, 18099326587, 18139588483, 18179130292, 18217951407, 18256051185,
  18293428940, 18330083946, 18366015432, 18401222580, 18435704525, 18469460350, 18502489084, 18534789699, 18566361106, 18597202150,
  18627311610, 18656688189, 18685330513, 18713237123, 18740406467, 18766836894, 18792526644, 18817473834, 18841676448, 18865132316,
  18887839094, 18909794228, 18930999840, 18951458098, 18971171050, 18990140583, 19008368629, 19025857084, 19042608527, 19058624176,
  19073905858, 19088455362, 19102274440, 19115364807, 19127728141, 19139366081, 19150280230, 19160472108, 19169943242, 19178695123,
  19186729204, 19194046899, 19200649584, 19206538551, 19211715101, 19216180496, 19219935961, 19222982681, 19225321752, 19226954284,
  19227881345, 19228103965, 19227623134, 19226439803, 19224554882, 19221969242, 19218683659, 19214698923, 19210015783, 19204634946,
  19198557078, 19191782803, 19184313378, 19176150576, 19167294761, 19157746369, 19147505677, 19136572916, 19124948392, 19112632246,
  19099624574, 19085926155, 19071536985, 19056457012, 19040686136, 19024224209, 19007071033, 18989226360, 18970690024, 18951461674,
  18931540906, 18910927264, 18889620377, 18867619678, 18844924545, 18821534444, 18797448637, 18772666770, 18747188131, 18721011797,
  18694136782, 18666562038, 18638286449, 18609308996, 18579628428, 18549243426, 18518152599, 18486354484, 18453847715, 18420630675,
  18386701670, 18352058923, 18316700840, 18280625613, 18243830946, 18206314873, 18168075239, 18129109620, 18089415809, 18048991155,
  18007833298, 17965939324, 17923306506, 17879931916, 17835812487, 17790945055, 17745326292, 17698952701, 17651820666, 17603926416,
  17555266022, 17505835403, 17455630259, 17404646294, 17352878818, 17300322933, 17246973521, 17192825227, 17137872444, 17082109302,
  17025529643, 16968127004, 16909894594, 16850825355, 16790911730, 16730145746, 16668518975, 16606022488, 16542646804, 16478381835,
  16413216813, 16347140239, 16280139697, 16212201779, 16143311935, 16073454269, 16002611294, 15930763569, 15857889249, 15783963425,
  15708956399, 15633473725, 15557523325, 15481091820, 15404160225, 15326736483, 15248817712, 15170494608, 15091592870, 15012192784,
  14932291339, 14851885482, 14770972117, 14689548107, 14607610269, 14525155377, 14442174257, 14358669496, 14274637725, 14190075528,
  14104979437, 14019345932, 13933165252, 13846439969, 13759166401, 13671340823, 13582959427, 13494011891, 13404500774, 13314422112,
  13223771849, 13132545877, 13040740021, 12948350038, 12855371611, 12761793426, 12667617957, 12572840665, 12477456931, 12381462055,
  12284851256, 12187707440, 12090098985, 11991844552, 11892953755, 11793406313, 11693196727, 11592334784, 11490799396, 11388584770,
  11285780022, 11182283960, 11078090403, 10973193075, 10867585538, 10761261237, 10654213494, 10546452607, 10437954414, 10328711793,
  10218717428, 10107981873, 9996479449, 9884202366, 9771161332, 9657329409, 9542755789, 9427393614, 9311214629, 9194209828,
  9076369933, 8957685448, 8838167483, 8717785127, 8596528098, 8474385856, 8351347520, 8227424402, 8102582487, 7976809920,
  7850094512, 7722458005, 7593871249, 7464268861, 7333691389, 7202112361, 7069494662, 6935864151, 6801160668, 6665419637,
  6528566663, 6390622946, 6251559695, 6111356088, 5969996214, 5827455800, 5683709369, 5538738023, 5392518128, 5245025185,
  5096235469, 4946116669, 4794664749, 4641824378, 4487563727, 4331849237, 4174645175, 4015913346, 3855613971, 3693703494,
  3530136490, 3364863620, 3197843438, 3029004080, 2858283747, 2685615412, 2510925552, 2334133478, 2155150764, 1973878850,
  1790212174, 1604019643, 1415160291, 1223472015, 1028765231, 830817417, 629356913, 424051940, 214482033, 0]

private def eVec130 : List Nat :=
[0, 10524967, 21005149, 31440210, 41829815, 52173632, 62471336, 72722603, 82927113, 93084552,
  103194606, 113256969, 123271334, 133237403, 143154876, 153023462, 162842869, 172612813, 182333010, 192003181,
  201623052, 211192350, 220710808, 230178161, 239594148, 248958511, 258270998, 267531358, 276739344, 285894712,
  294997224, 304046642, 313042735, 321985272, 330874029, 339708781, 348489312, 357215404, 365886845, 374503427,
  383064944, 391571194, 400021978, 408417100, 416756368, 425039594, 433266590, 441437176, 449551171, 457608399,
  465608687, 473551867, 481437770, 489266234, 497037099, 504750207, 512405403, 520002538, 527541463, 535022034,
  542444107, 549807545, 557112211, 564357972, 571544699, 578672265, 585740544, 592749417, 599698763, 606588469,
  613418421, 620188510, 626898628, 633548674, 640138550, 646668165, 653137433, 659546271, 665894603, 672182356,
  678409463, 684575861, 690681491, 696726300, 702710238, 708633260, 714495325, 720296396, 726036442, 731715434,
  737333348, 742890163, 748385864, 753820437, 759193874, 764506170, 769757324, 774947338, 780076219, 785143975,
  790150621, 795096171, 799980647, 804804071, 809566469, 814267871, 818908310, 823487822, 828006445, 832464222,
  836861196, 841197417, 845472934, 849687801, 853842074, 857935812, 861969077, 865941933, 869854447, 873706688,
  877498728, 881230641, 884902504, 888514397, 892066400, 895558598, 898991076, 902363923, 905677229, 908931086,
  912125590, 915260838, 918336926, 921353958, 924312034, 927211261, 930051743, 932833590, 935556912, 938221820,
  940828429, 943376853, 945867209, 948299617, 950674196, 952991069, 955250358, 957452189, 959596688, 961683983,
  963714203, 965687479, 967603943, 969463728, 971266969, 973013802, 974704364, 976338794, 977917232, 979439817,
  980906692, 982318001, 983673887, 984974496, 986219973, 987410467, 988546126, 989627098, 990653534, 991625586,
  992543405, 993407144, 994216958, 994973000, 995675426, 996324393, 996920057, 997462576, 997952109, 998388814,
  998772853, 999104384, 999383570, 999610572, 999785553, 999908675, 999980103, 1000000000, 999968531, 999885861,
  999752156, 999567582, 999332306, 999046495, 998710315, 998323936, 997887525, 997401252, 996865285, 996279793,
  995644946, 994960915, 994228078, 993446810, 992617484, 991740469, 990816132, 989844837, 988826946, 987762817,
  986652806, 985497265, 984296544, 983050992, 981760953, 980426770, 979048781, 977627325, 976162734, 974655342,
  973105476, 971513465, 969879632, 968204299, 966487786, 964730408, 962932480, 961094314, 959216221, 957298506,
  955341474, 953345429, 951310670, 949237495, 947126199, 944977076, 942790417, 940566510, 938305642, 936008097,
  933674158, 931304104, 928898213, 926456761, 923980021, 921468265, 918921763, 916340781, 913725584, 911076436,
  908393599, 905677330, 902927888, 900145528, 897330502, 894483062, 891603457, 888691936, 885748742, 882774121,
  879768313, 876731559, 873664096, 870566161, 867437989, 864279811, 861091859, 857874361, 854627546, 851351638,
  848046861, 844713437, 841351588, 837961530, 834543482, 831097659, 827624274, 824123539, 820595665, 817040860,
  813459332, 809851286, 806216926, 802556455, 798870074, 795157981, 791420374, 787657451, 783869405, 780056429,
  776218717, 772356457, 768469838, 764559049, 760624275, 756665700, 752683508, 748677880, 744648996, 740597036,
  736522177, 732424595, 728304464, 724161959, 719997251, 715810512, 711601910, 707371614, 703119790, 698846605,
  694552223, 690236806, 685900517, 681543515, 677165962, 672768013, 668349827, 663911559, 659453363, 654975394,
  650477802, 645960739, 641424354, 636868797, 632294214, 627700753, 623088558, 618457773, 613808541, 609141005,
  604455305, 599769605, 595083905, 590398205, 585712505, 581026805, 576341105, 571655405, 566969705, 562284005,
  557598305, 552912605, 548226905, 543541205, 538855505, 534169805, 529484105, 524798405, 520112705, 515427005,
  510741305, 506055605, 501369905, 496684205, 491998505, 487312805, 482627105, 477941405, 473255705, 468570005,
  463884305, 459198605, 454512905, 449827205, 445141505, 440455805, 435770105, 431084405, 426398705, 421713005,
  417027305, 412341605, 407655905, 402970205, 398284505, 393598805, 388913105, 384227405, 379541705, 374856005,
  370170305, 365484605, 360798905, 356113205, 351427505, 346741805, 342056105, 337370405, 332684705, 327999005,
  323313305, 318627605, 313941905, 309256205, 304570505, 299884805, 295199105, 290513405, 285827705, 281142005,
  276456305, 271770605, 267084905, 262399205, 257713505, 253027805, 248342105, 243656405, 238970705, 234285005,
  229599305, 224913605, 220227905, 215542205, 210856505, 206170805, 201485105, 196799405, 192113705, 187428005,
  182742305, 178056605, 173370905, 168685205, 163999505, 159313805, 154628105, 149942405, 145256705, 140571005,
  135885305, 131199605, 126513905, 121828205, 117142505, 112456805, 107771105, 103085405, 98399705, 93714005,
  89028305, 84342605, 79656905, 74971205, 70285505, 65599805, 60914105, 56228405, 51542705, 46857005,
  42171305, 37485605, 32799905, 28114205, 23428505, 18742804, 14057103, 9371402, 4685701, 0]

private def u130 : List Nat :=
[0, 165999285, 331278913, 495838916, 659679323, 822800167, 985201480, 1146883295, 1307845647, 1468088572,
  1627612105, 1786416283, 1944501144, 2101866726, 2258513067, 2414440207, 2569648185, 2724137041, 2877906813, 3030957543,
  3183289270, 3334902034, 3485795874, 3635970830, 3785426941, 3934164245, 4082182780, 4229482583, 4376063691, 4521926138,
  4667069959, 4811495187, 4955201853, 5098189987, 5240459617, 5382010771, 5522843472, 5662957743, 5802353604, 5941031073,
  6078990164, 6216230890, 6352753261, 6488557282, 6623642956, 6758010281, 6891659253, 7024589863, 7156802098, 7288295939,
  7419071365, 7549128347, 7678466852, 7807086842, 7934988271, 8062171090, 8188635239, 8314380654, 8439407263, 8563714985,
  8687303733, 8810173410, 8932323909, 9053755114, 9174466899, 9294459127, 9413731649, 9532284303, 9650116915, 9767229297,
  9883621244, 9999292536, 10114242934, 10228472218, 10341980187, 10454766656, 10566831456, 10678174435, 10788795456, 10898694404,
  11007871172, 11116325670, 11224057822, 11331067566, 11437354853, 11542919648, 11647761929, 11751881686, 11855278921, 11957953647,
  12059905890, 12161135685, 12261643080, 12361428131, 12460490904, 12558831475, 12656449930, 12753346362, 12849520873, 12944973573,
  13039704579, 13133714016, 13227002016, 13319568718, 13411414265, 13502538809, 13592942505, 13682625514, 13771588002, 13859830139,
  13947352101, 14034154063, 14120236208, 14205598725, 14290241817, 14374165686, 14457370538, 14539856578, 14621624012, 14702673046,
  14783003887, 14862616739, 14941511812, 15019689314, 15097149451, 15173892426, 15249918440, 15325227691, 15399820374, 15473696680,
  15546856796, 15619300905, 15691029185, 15762041810, 15832338948, 15901920761, 15970787405, 16038939030, 16106375782, 16173097801,
  16239105217, 16304398153, 16368976722, 16432841028, 16495991167, 16558427223, 16620149271, 16681157374, 16741451583, 16801031938,
  16859898467, 16918051185, 16975490091, 17032215174, 17088226409, 17143523752, 17198107146, 17251976517, 17305131772, 17357572804,
  17409299484, 17460311668, 17510609189, 17560191861, 17609059477, 17657211808, 17704648603, 17751369586, 17797374457, 17842662890,
  17887234533, 17931089007, 17974225903, 18016644783, 18058345180, 18099326593, 18139588489, 18179130298, 18217951413, 18256051191,
  18293428946, 18330083952, 18366015438, 18401222586, 18435704531, 18469460356, 18502489090, 18534789705, 18566361112, 18597202156,
  18627311616, 18656688195, 18685330519, 18713237129, 18740406473, 18766836900, 18792526650, 18817473840, 18841676454, 18865132322,
  18887839100, 18909794234, 18930999846, 18951458104, 18971171056, 18990140589, 19008368635, 19025857090, 19042608533, 19058624182,
  19073905864, 19088455368, 19102274446, 19115364813, 19127728147, 19139366087, 19150280236, 19160472114, 19169943248, 19178695129,
  19186729210, 19194046905, 19200649590, 19206538557, 19211715107, 19216180502, 19219935967, 19222982687, 19225321758, 19226954290,
  19227881351, 19228103971, 19227623140, 19226439809, 19224554888, 19221969248, 19218683665, 19214698929, 19210015789, 19204634952,
  19198557084, 19191782809, 19184313384, 19176150582, 19167294767, 19157746375, 19147505683, 19136572922, 19124948398, 19112632252,
  19099624580, 19085926161, 19071536991, 19056457018, 19040686142, 19024224215, 19007071039, 18989226366, 18970690030, 18951461680,
  18931540912, 18910927270, 18889620383, 18867619684, 18844924551, 18821534450, 18797448643, 18772666776, 18747188137, 18721011803,
  18694136788, 18666562044, 18638286455, 18609309002, 18579628434, 18549243431, 18518152604, 18486354489, 18453847720, 18420630680,
  18386701675, 18352058928, 18316700845, 18280625618, 18243830951, 18206314878, 18168075244, 18129109625, 18089415814, 18048991160,
  18007833303, 17965939329, 17923306511, 17879931921, 17835812492, 17790945060, 17745326297, 17698952706, 17651820671, 17603926421,
  17555266027, 17505835408, 17455630264, 17404646299, 17352878823, 17300322938, 17246973526, 17192825232, 17137872449, 17082109307,
  17025529648, 16968127009, 16909894599, 16850825360, 16790911735, 16730145751, 16668518980, 16606022492, 16542646808, 16478381839,
  16413216817, 16347140243, 16280139701, 16212201783, 16143311939, 16073454273, 16002611298, 15930763573, 15857889253, 15783963429,
  15708956403, 15633473729, 15557523329, 15481091824, 15404160229, 15326736487, 15248817716, 15170494612, 15091592874, 15012192788,
  14932291343, 14851885486, 14770972121, 14689548111, 14607610273, 14525155381, 14442174261, 14358669500, 14274637729, 14190075532,
  14104979441, 14019345936, 13933165256, 13846439972, 13759166404, 13671340826, 13582959430, 13494011894, 13404500777, 13314422115,
  13223771852, 13132545880, 13040740024, 12948350041, 12855371614, 12761793429, 12667617960, 12572840668, 12477456934, 12381462058,
  12284851259, 12187707443, 12090098988, 11991844555, 11892953758, 11793406316, 11693196730, 11592334787, 11490799399, 11388584773,
  11285780025, 11182283963, 11078090406, 10973193078, 10867585541, 10761261240, 10654213497, 10546452610, 10437954416, 10328711795,
  10218717430, 10107981875, 9996479451, 9884202368, 9771161334, 9657329411, 9542755791, 9427393616, 9311214631, 9194209830,
  9076369935, 8957685450, 8838167485, 8717785129, 8596528100, 8474385858, 8351347522, 8227424404, 8102582489, 7976809922,
  7850094514, 7722458007, 7593871251, 7464268863, 7333691391, 7202112363, 7069494664, 6935864153, 6801160670, 6665419639,
  6528566665, 6390622948, 6251559697, 6111356090, 5969996215, 5827455801, 5683709370, 5538738024, 5392518129, 5245025186,
  5096235470, 4946116670, 4794664750, 4641824379, 4487563728, 4331849238, 4174645176, 4015913347, 3855613972, 3693703495,
  3530136491, 3364863621, 3197843439, 3029004081, 2858283748, 2685615413, 2510925553, 2334133479, 2155150765, 1973878851,
  1790212175, 1604019644, 1415160292, 1223472016, 1028765232, 830817418, 629356914, 424051941, 214482034, 0]

private def c172_m0 : List Nat :=
[0, 137322535, 274053430, 410192806, 545740785, 680697489, 815063042, 948837568, 1082021191, 1214614036,
  1346616228, 1478027892, 1608849153, 1739080136, 1868720965, 1997771764, 2126232656, 2254103764, 2381385210, 2508077114,
  2634179596, 2759692775, 2884616767, 3008951689, 3132697653, 3255854772, 3378423156, 3500402913, 3621794149, 3742596971,
  3862811488, 3982437806, 4101476028, 4219926254, 4337788580, 4455063099, 4571749900, 4687849067, 4803360684, 4918284830,
  5032621580, 5146371003, 5259533163, 5372108120, 5484095929, 5595496638, 5706310291, 5816536926, 5926176575, 6035229264,
  6143695012, 6251573833, 6358865733, 6465570713, 6571688767, 6677219883, 6782164042, 6886521215, 6990291368, 7093474456,
  7196070427, 7298079221, 7399500768, 7500334989, 7600581795, 7700241089, 7799312763, 7897796699, 7995692769, 8093000834,
  8189720744, 8285852338, 8381395443, 8476349874, 8570715432, 8664491907, 8757679075, 8850276698, 8942284526, 9033702292,
  9124529715, 9214766500, 9304412334, 9393466890, 9481929822, 9569800768, 9657079347, 9743765160, 9829857788, 9915356793,
  10000261716, 10084572077, 10168287373, 10251407079, 10333930644, 10415857494, 10497187027, 10577918614, 10658051598, 10737585292,
  10816518978, 10894851905, 10972583286, 11049712300, 11126238086, 11202159742, 11277476324, 11352186840, 11426290251, 11499785463,
  11572671326, 11644946629, 11716610091, 11787660359, 11858095996, 11927915472, 11997117151, 12065699269, 12133663192, 12201010271,
  12267741837, 12333859203, 12399364024, 12464258103, 12528542683, 12592218989, 12655288205, 12717751522, 12779610112, 12840865129,
  12901517711, 12961568952, 13021019954, 13079871800, 13138125557, 13195782273, 13252842952, 13309308554, 13365180074, 13420458543,
  13475144865, 13529239901, 13582744601, 13635659871, 13687986626, 13739725901, 13790878519, 13841445254, 13891426892, 13940824257,
  13989638097, 14037869142, 14085518103, 14132585672, 14179072524, 14224979343, 14270306795, 14315055498, 14359226049, 14402819058,
  14445835116, 14488274856, 14530138829, 14571427473, 14612141270, 14652280682, 14691846696, 14730839279, 14769258866, 14807105871,
  14844380688, 14881083691, 14917215234, 14952775649, 14987765249, 15022184291, 15056033045, 15089311761, 15122020667, 15154159969,
  15185729853, 15216730445, 15247161886, 15277024296, 15306317771, 15335042385, 15363198151, 15390785097, 15417803229, 15444252527,
  15470132949, 15495444429, 15520186876, 15544360174, 15567964143, 15590998617, 15613463406, 15635358294, 15656683038, 15677437369,
  15697621501, 15717236046, 15736280556, 15754754643, 15772657803, 15789989502, 15806749267, 15822936505, 15838550592, 15853591427,
  15868058320, 15881950549, 15895267361, 15908007969, 15920171552, 15931757255, 15942764289, 15953191728, 15963038610, 15972303936,
  15980986774, 15989086049, 15996600646, 16003529519, 16009871471, 16015625599, 16020790731, 16025365539, 16029348650, 16032738644,
  16035534055, 16037733490, 16039335384, 16040338122, 16040740035, 16040539403, 16039734579, 16038323730, 16036304964, 16033676328,
  16030436008, 16026582030, 16022112052, 16017023980, 16011315580, 16004984414, 15998028208, 15990444352, 15982230457, 15973383714,
  15963901456, 15953780861, 15943019004, 15931612884, 15919559376, 15906855225, 15893497084, 15879481489, 15864804853, 15849463471,
  15833453472, 15816770984, 15799411835, 15781371692, 15762646052, 15743230230, 15723119345, 15702308313, 15680791826, 15658564342,
  15635620063, 15611952985, 15587556718, 15562424551, 15536549419, 15509923871, 15482540029, 15454389545, 15425463543, 15395752585,
  15365246521, 15333934438, 15301804539, 15268843987, 15235038719, 15200373161, 15164829880, 15128389058, 15091026854, 15053280285,
  15015147647, 14976627208, 14937717228, 14898477546, 14858935408, 14818996393, 14778658697, 14737916233, 14696771425, 14655222414,
  14613267319, 14570904241, 14528126872, 14484937663, 14441334653, 14397315861, 14352879284, 14308018378, 14262726513, 14217010731,
  14170878159, 14124308186, 14077293953, 14029852007, 13981975457, 13933666842, 13884947851, 13835782709, 13786164272, 13736095032,
  13685582416, 13634614219, 13583188011, 13531301324, 13478951680, 13426136559, 13372858516, 13319115001, 13264898261, 13210205640,
  13155039726, 13099397830, 13043287873, 12986696472, 12929604641, 12872020318, 12813940620, 12755456239, 12696392873, 12636830804,
  12576767017, 12516198457, 12455122025, 12393534580, 12331432937, 12268813867, 12205668191, 12141998494, 12077801404, 12013073500,
  11947811311, 11882011315, 11815663745, 11748771171, 11681329907, 11613336223, 11544786308, 11475669836, 11405989361, 11335740916,
  11264920440, 11193523821, 11121546880, 11048985368, 10975834965, 10902084352, 10827735997, 10752785357, 10677227808, 10601058645,
  10524273081, 10446954017, 10369169826, 10290739163, 10211671636, 10131946959, 10051559626, 9970519418, 9888805241, 9806411295,
  9723426690, 9639750227, 9555375718, 9470296880, 9384507268, 9298000319, 9210769348, 9122824644, 9034142037, 8944714396,
  8854534397, 8763612586, 8671923274, 8579458661, 8486229446, 8392208680, 8297445547, 8201893177, 8105523303, 8008326908,
  7910294703, 7811417180, 7711705436, 7611128547, 7509676218, 7407337894, 7304102681, 7199981874, 7094941445, 6988969521,
  6882053896, 6774216295, 6665427549, 6555622257, 6444840947, 6333057126, 6220233657, 6106396377, 5991485102, 5875535231,
  5758472342, 5640317609, 5521042211, 5400625294, 5279050917, 5156294772, 5032331346, 4907141703, 4780702168, 4652988199,
  4523976024, 4393633283, 4261955887, 4128888448, 3994399077, 3858454148, 3721017857, 3582051930, 3441516503, 3299367928,
  3155560677, 3010045299, 2862780221, 2713693439, 2562722997, 2409801687, 2254855783, 2097804359, 1938558714, 1777019961,
  1613082149, 1446613707, 1277473072, 1105497374, 930496005, 752245011, 570470584, 384837363, 194917720, 0]

private def c172_out : List Nat :=
[0, 137320609, 274049588, 410187059, 545733144, 680687966, 815051648, 948824314, 1082006088, 1214597096,
  1346597462, 1478007312, 1608826770, 1739055961, 1868695010, 1997744040, 2126203175, 2254072537, 2381352248, 2508042429,
  2634143200, 2759654679, 2884576984, 3008910229, 3132654529, 3255809996, 3378376739, 3500354867, 3621744486, 3742545702,
  3862758624, 3982383359, 4101420010, 4219868677, 4337729456, 4455002440, 4571687718, 4687785374, 4803295492, 4918218151,
  5032553425, 5146301384, 5259462093, 5372035611, 5484021992, 5595421286, 5706233536, 5816458780, 5926097049, 6035148370,
  6143612762, 6251490239, 6358780808, 6465484468, 6571601214, 6677131034, 6782073909, 6886429811, 6990198704, 7093380544,
  7195975279, 7297982849, 7399403184, 7500236205, 7600481823, 7700139941, 7799210452, 7897693237, 7995588167, 8092895104,
  8189613899, 8285744390, 8381286404, 8476239755, 8570604245, 8664379664, 8757565788, 8850162380, 8942169188, 9033585946,
  9124412374, 9214648175, 9304293038, 9393346634, 9481808619, 9569678629, 9656956284, 9743641185, 9829732913, 9915231030,
  10000135077, 10084444573, 10168159017, 10251277882, 10333800619, 10415726652, 10497055380, 10577786174, 10657918377, 10737451301,
  10816384229, 10894716409, 10972447056, 11049575348, 11126100423, 11202021380, 11277337274, 11352047115, 11426149862, 11499644422,
  11572529645, 11644804318, 11716467162, 11787516824, 11857951866, 11927770759, 11996971867, 12065553425, 12133516800, 12200863342,
  12267594382, 12333711234, 12399215552, 12464109139, 12528393238, 12592069075, 12655137832, 12717600701, 12779458853, 12840713444,
  12901365611, 12961416447, 13020867054, 13079718516, 13137971899, 13195628252, 13252688578, 13309153837, 13365025024, 13420303170,
  13474989180, 13529083913, 13582588321, 13635503309, 13687829791, 13739568804, 13790721169, 13841287661, 13891269065, 13940666206,
  13989479831, 14037710671, 14085359436, 14132426819, 14178913494, 14224820145, 14270147439, 14314895992, 14359066403, 14402659281,
  14445675217, 14488114843, 14529978712, 14571267261, 14611980971, 14652120305, 14691686249, 14730678771, 14769098305, 14806945266,
  14844220048, 14880923024, 14917054548, 14952614953, 14987604551, 15022023599, 15055872368, 15089151107, 15121860044, 15153999385,
  15185569315, 15216569961, 15247001465, 15276863945, 15306157498, 15334882197, 15363038056, 15390625104, 15417643344, 15444092759,
  15469973305, 15495284917, 15520027503, 15544200947, 15567805069, 15590839704, 15613304661, 15635199724, 15656524650, 15677279170,
  15697463499, 15717078248, 15736122969, 15754597274, 15772500659, 15789832590, 15806592594, 15822780078, 15838394418, 15853435512,
  15867902671, 15881795173, 15895112264, 15907853157, 15920017032, 15931603034, 15942610373, 15953038123, 15962885323, 15972150973,
  15980834142, 15988933754, 15996448694, 16003377916, 16009720224, 16015474714, 16020640214, 16025215396, 16029198887, 16032589267,
  16035385071, 16037584904, 16039187202, 16040190349, 16040592678, 16040392467, 16039588071, 16038177655, 16036159327, 16033531135,
  16030291265, 16026437742, 16021968225, 16016880620, 16011172692, 16004842003, 15997886280, 15990302912, 15982089510, 15973243267,
  15963761513, 15953641428, 15942880086, 15931474486, 15919421503, 15906717882, 15893360277, 15879345223, 15864669133, 15849328302,
  15833318859, 15816636932, 15799278349, 15781238777, 15762513713, 15743098471, 15722988171, 15702177729, 15680661837, 15658434952,
  15635491278, 15611824809, 15587429156, 15562297607, 15536423098, 15509798178, 15482414968, 15454265120, 15425339759, 15395629446,
  15365124032, 15333812603, 15301683363, 15268723475, 15234918875, 15200253989, 15164711384, 15128271242, 15090909723, 15053163839,
  15015031886, 14976512132, 14937602837, 14898363840, 14858822387, 14818884056, 14778547045, 14737805266, 14696661143, 14655112817,
  14613158407, 14570796014, 14528019330, 14484830806, 14441228481, 14397210373, 14352774481, 14307914260, 14262623080, 14216907983,
  14170776096, 14124206808, 14077193260, 14029751999, 13981876134, 13933568204, 13884849898, 13835685441, 13786067689, 13735999134,
  13685487203, 13634519691, 13583094168, 13531208166, 13478859207, 13426044771, 13372767413, 13319024583, 13264808528, 13210116592,
  13154951363, 13099310152, 13043200880, 12986610164, 12929519018, 12871935380, 12813856367, 12755372671, 12696309989, 12636748605,
  12576685503, 12516117628, 12455041881, 12393455121, 12331354163, 12268735778, 12205590787, 12141921775, 12077725370, 12012998151,
  11947736647, 11881937336, 11815590451, 11748698562, 11681257983, 11613264984, 11544715754, 11475599967, 11405920177, 11335672417,
  11264852626, 11193456692, 11121480436, 11048919609, 10975769891, 10902019963, 10827672293, 10752722338, 10677165474, 10600996996,
  10524212117, 10446893738, 10369110232, 10290680254, 10211613412, 10131889420, 10051502772, 9970463249, 9888749757, 9806356496,
  9723372576, 9639696798, 9555322974, 9470244821, 9384455894, 9297949630, 9210719344, 9122775325, 9034093403, 8944666447,
  8854487133, 8763566007, 8671877380, 8579413452, 8486184922, 8392164841, 8297402393, 8201850708, 8105481519, 8008285809,
  7910254289, 7811377451, 7711666392, 7611090188, 7509638544, 7407300905, 7304066377, 7199946255, 7094906511, 6988935272,
  6882020332, 6774183416, 6665395355, 6555590748, 6444810123, 6333026987, 6220204203, 6106367608, 5991457018, 5875507831,
  5758445627, 5640291579, 5521016866, 5400600634, 5279026942, 5156271482, 5032308741, 4907119783, 4780680933, 4652967649,
  4523956159, 4393614103, 4261937392, 4128870638, 3994381952, 3858437708, 3721002102, 3582036860, 3441502118, 3299354228,
  3155547662, 3010032969, 2862768576, 2713682479, 2562712722, 2409792097, 2254846878, 2097796139, 1938551179, 1777013111,
  1613075984, 1446608227, 1277468277, 1105493264, 930492580, 752242271, 570468529, 384835993, 194917035, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 459 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 329 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 85999656 86666320 1000000 tailC_130_1024 329 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 201117115881 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    201117115881 * 666664 ^ 60 ≤ 6 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 6 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 459, (runPrimalTours 459 130 1024 60 (gsInitList180 459)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 459) (b := 130) (epsP := 1024) (s_sub_b := 329) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 85999656) (bp := 86666320) (p := 666664) (q := 1000000)
    (D := 1000000000) (A := 201117115881) (B := 6) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 459 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 287) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 459 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 287) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 459 172 44000 24 u130 = c172_out := by
  have ha0 : runPrimalTours 459 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 459 172 44000 24 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 459 172 44000 t u130) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 459 172 44000 14 10 u130).trans
        ((congrArg (runPrimalTours 459 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 459 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 459 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 137320607 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 459 W14_D_FIN W14_EPS_172 (runCone 459 w14OuterCone c172_out) = 137320607 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 137320607 D24 (598879 * 598879) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 459 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 459 459 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 459 459 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 459, (gsSchedUQ24_180 459 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 459 w14OuterStages = (runPrimalTours 459 172 W14_EPS_172 24 (runPrimalTours 459 130 W14_EPS_PRE 60 (gsInitList180 459))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 459 w14OuterStages = (runPrimalTours 459 172 44000 24 (runPrimalTours 459 130 1024 60 (gsInitList180 459))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 459 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 459) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 459) (le_refl 459)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 459) (le_refl 459)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 137320607 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 459 W14_D_FIN W14_EPS_172
            (runCone 459 w14OuterCone (gsSchedUQ24_180 459 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 459 W14_D_FIN W14_EPS_172 (runCone 459 w14OuterCone c172_out) := hmono_n
      _ = 137320607 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((137320607 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((598879 * 598879 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
