import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 456` Hermite Multiplier (`gamma = 583464 / 10000 = 58.346400`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x23` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `136445617` (`gamma_exact = 58.346319 <= 58.346400`).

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
def W14_GAMMA_NUM : Nat := 583464
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 23 W14_EPS_172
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
[0, 1149279040, 2293506304, 3432681792, 4566805504, 5695877440, 6819897600, 7938865984, 9052782592, 10161647424,
  11265460480, 12364221760, 13457931264, 14546588992, 15630194944, 16708749120, 17782251520, 18850702144, 19914100992, 20972448064,
  22025743360, 23073986880, 24117178624, 25155318592, 26188406784, 27216443200, 28239427840, 29257360704, 30270241792, 31278071104,
  32280848640, 33278574400, 34271248384, 35258870592, 36241441024, 37218959680, 38191426560, 39158841664, 40121204992, 41078516544,
  42030776320, 42977984320, 43920140544, 44857244992, 45789297664, 46716298560, 47638247680, 48555145024, 49466990592, 50373784384,
  51275526400, 52172216640, 53063855104, 53950441792, 54831976704, 55708459840, 56579891200, 57446270784, 58307598592, 59163874624,
  60015098880, 60861271360, 61702392064, 62538460992, 63369478144, 64195443520, 65016357120, 65832218944, 66643028992, 67448787264,
  68249493760, 69045148480, 69835751424, 70621302592, 71401801984, 72177249600, 72947645440, 73712989504, 74473281792, 75228522304,
  75978711040, 76723848000, 77463933184, 78198966592, 78928948224, 79653878080, 80373756160, 81088582464, 81798356992, 82503079744,
  83202750720, 83897369920, 84586937344, 85271452992, 85950916864, 86625328960, 87294689280, 87958997824, 88618254592, 89272459584,
  89921612800, 90565714240, 91204763904, 91838761792, 92467707904, 93091602240, 93710444800, 94324235584, 94932974592, 95536661824,
  96135297280, 96728880960, 97317412864, 97900892992, 98479321344, 99052697920, 99621022720, 100184295744, 100742516992, 101295686464,
  101843804160, 102386870080, 102924884224, 103457846592, 103985757184, 104508616000, 105026423040, 105539178304, 106046881792, 106549533504,
  107047133440, 107539681600, 108027177984, 108509622592, 108987015424, 109459356480, 109926645760, 110388883264, 110846068992, 111298202944,
  111745285120, 112187315520, 112624294144, 113056220992, 113483096064, 113904919360, 114321690880, 114733410624, 115140078592, 115541694784,
  115938259200, 116329771840, 116716232704, 117097641792, 117473999104, 117845304640, 118211558400, 118572760384, 118928910592, 119280009024,
  119626055680, 119967050560, 120302993664, 120633884992, 120959724544, 121280512320, 121596248320, 121906932544, 122212564992, 122513145664,
  122808674560, 123099151680, 123384577024, 123664950592, 123940272384, 124210542400, 124475760640, 124735927104, 124991041792, 125241104704,
  125486115840, 125726075200, 125960982784, 126190838592, 126415642624, 126635394880, 126850095360, 127059744064, 127264340992, 127463886144,
  127658379520, 127847821120, 128032210944, 128211548992, 128385835264, 128555069760, 128719252480, 128878383424, 129032462592, 129181489984,
  129325465600, 129464389440, 129598261504, 129727081792, 129850850304, 129969567040, 130083232000, 130191845184, 130295406592, 130393916224,
  130487374080, 130575780160, 130659134464, 130737436992, 130810687744, 130878886720, 130942033920, 131000129344, 131053172992, 131101164864,
  131144104960, 131181993280, 131214829824, 131242614592, 131265347584, 131283028800, 131295658240, 131303235904, 131305761792, 131303235904,
  131295658240, 131283028800, 131265347584, 131242614592, 131214829824, 131181993280, 131144104960, 131101164864, 131053172992, 131000129344,
  130942033920, 130878886720, 130810687744, 130737436992, 130659134464, 130575780160, 130487374080, 130393916224, 130295406592, 130191845184,
  130083232000, 129969567040, 129850850304, 129727081792, 129598261504, 129464389440, 129325465600, 129181489984, 129032462592, 128878383424,
  128719252480, 128555069760, 128385835264, 128211548992, 128032210944, 127847821120, 127658379520, 127463886144, 127264340992, 127059744064,
  126850095360, 126635394880, 126415642624, 126190838592, 125960982784, 125726075200, 125486115840, 125241104704, 124991041792, 124735927104,
  124475760640, 124210542400, 123940272384, 123664950592, 123384577024, 123099151680, 122808674560, 122513145664, 122212564992, 121906932544,
  121596248320, 121280512320, 120959724544, 120633884992, 120302993664, 119967050560, 119626055680, 119280009024, 118928910592, 118572760384,
  118211558400, 117845304640, 117473999104, 117097641792, 116716232704, 116329771840, 115938259200, 115541694784, 115140078592, 114733410624,
  114321690880, 113904919360, 113483096064, 113056220992, 112624294144, 112187315520, 111745285120, 111298202944, 110846068992, 110388883264,
  109926645760, 109459356480, 108987015424, 108509622592, 108027177984, 107539681600, 107047133440, 106549533504, 106046881792, 105539178304,
  105026423040, 104508616000, 103985757184, 103457846592, 102924884224, 102386870080, 101843804160, 101295686464, 100742516992, 100184295744,
  99621022720, 99052697920, 98479321344, 97900892992, 97317412864, 96728880960, 96135297280, 95536661824, 94932974592, 94324235584,
  93710444800, 93091602240, 92467707904, 91838761792, 91204763904, 90565714240, 89921612800, 89272459584, 88618254592, 87958997824,
  87294689280, 86625328960, 85950916864, 85271452992, 84586937344, 83897369920, 83202750720, 82503079744, 81798356992, 81088582464,
  80373756160, 79653878080, 78928948224, 78198966592, 77463933184, 76723848000, 75978711040, 75228522304, 74473281792, 73712989504,
  72947645440, 72177249600, 71401801984, 70621302592, 69835751424, 69045148480, 68249493760, 67448787264, 66643028992, 65832218944,
  65016357120, 64195443520, 63369478144, 62538460992, 61702392064, 60861271360, 60015098880, 59163874624, 58307598592, 57446270784,
  56579891200, 55708459840, 54831976704, 53950441792, 53063855104, 52172216640, 51275526400, 50373784384, 49466990592, 48555145024,
  47638247680, 46716298560, 45789297664, 44857244992, 43920140544, 42977984320, 42030776320, 41078516544, 40121204992, 39158841664,
  38191426560, 37218959680, 36241441024, 35258870592, 34271248384, 33278574400, 32280848640, 31278071104, 30270241792, 29257360704,
  28239427840, 27216443200, 26188406784, 25155318592, 24117178624, 23073986880, 22025743360, 20972448064, 19914100992, 18850702144,
  17782251520, 16708749120, 15630194944, 14546588992, 13457931264, 12364221760, 11265460480, 10161647424, 9052782592, 7938865984,
  6819897600, 5695877440, 4566805504, 3432681792, 2293506304, 1149279040, 0]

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
[0, 164927773, 329135983, 492624662, 655393843, 817443561, 978773852, 1139384751, 1299276295, 1458448522,
  1616901470, 1774635177, 1931649683, 2087945027, 2243521248, 2398378386, 2552516482, 2705935575, 2858635705, 3010616911,
  3161879233, 3312422710, 3462247380, 3611353281, 3759740450, 3907408924, 4054358737, 4200589924, 4346102518, 4490896550,
  4634972050, 4778329046, 4920967565, 5062887632, 5204089269, 5344572496, 5484337331, 5623383788, 5761711881, 5899321618,
  6036213005, 6172386045, 6307840736, 6442577074, 6576595050, 6709894651, 6842475858, 6974338650, 7105482998, 7235908869,
  7365616225, 7494605020, 7622875204, 7750426719, 7877259500, 8003373475, 8128768564, 8253444678, 8377401721, 8500639586,
  8623158157, 8744957308, 8866036902, 8986396790, 9106036810, 9224956788, 9343156536, 9460635849, 9577394507, 9693432271,
  9808748922, 9923344257, 10037218092, 10150370258, 10262800603, 10374508990, 10485495303, 10595759437, 10705301301, 10814120819,
  10922217929, 11029592582, 11136244743, 11242174390, 11347381513, 11451866114, 11555628206, 11658667815, 11760984976, 11862579737,
  11963452154, 12063602293, 12163030230, 12261736051, 12359719849, 12456981726, 12553521792, 12649340164, 12744436967, 12838812333,
  12932466401, 13025399314, 13117611224, 13209102286, 13299872662, 13389922516, 13479252019, 13567861346, 13655750674, 13742920185,
  13829370068, 13915100526, 14000111761, 14084403979, 14167977385, 14250832185, 14332968585, 14414386792, 14495087010, 14575069449,
  14654334317, 14732881820, 14810712161, 14887825541, 14964222158, 15039902207, 15114865879, 15189113361, 15262644836, 15335460482,
  15407560473, 15478944977, 15549614156, 15619568166, 15688807158, 15757331276, 15825140661, 15892235443, 15958615745, 16024281680,
  16089233352, 16153470857, 16216994279, 16279803693, 16341899162, 16403280737, 16463948459, 16523902354, 16583142438, 16641668710,
  16699481159, 16756579760, 16812964469, 16868635229, 16923591966, 16977834587, 17031362985, 17084177031, 17136276581, 17187661468,
  17238331506, 17288286488, 17337526185, 17386050346, 17433858695, 17480950932, 17527326731, 17572985740, 17617927580, 17662151842,
  17705658088, 17748445851, 17790514630, 17831863892, 17872493067, 17912401548, 17951588692, 17990053813, 18027796185, 18064815037,
  18101109551, 18136678862, 18171522053, 18205638153, 18239026134, 18271684907, 18303613317, 18334810143, 18365274088, 18395003778,
  18423997754, 18452254464, 18479772257, 18506549373, 18532583929, 18557873909, 18582417143, 18606211287, 18629253787, 18651546765,
  18673092389, 18693892707, 18713949606, 18733265018, 18751840839, 18769679648, 18786782663, 18803151711, 18818788581, 18833695025,
  18847872758, 18861323458, 18874048764, 18886050279, 18897329523, 18907888023, 18917727270, 18926848717, 18935253778, 18942943830,
  18949920163, 18956184079, 18961736840, 18966579671, 18970713757, 18974140194, 18976860092, 18978874519, 18980184505, 18980791040,
  18980695075, 18979897520, 18978399246, 18976201029, 18973303659, 18969707885, 18965414414, 18960423912, 18954737003, 18948354944,
  18941279508, 18933511059, 18925050033, 18915896707, 18906051312, 18895514155, 18884285376, 18872365070, 18859754017, 18846452213,
  18832459606, 18817776096, 18802401535, 18786335725, 18769578418, 18752129448, 18733988464, 18715155062, 18695628786, 18675409265,
  18654495932, 18632888165, 18610585430, 18587586989, 18563892488, 18539501215, 18514412247, 18488624598, 18462137220, 18434948997,
  18407058910, 18378465708, 18349168072, 18319164611, 18288453862, 18257034459, 18224904785, 18192063146, 18158507765, 18124237048,
  18089249187, 18053541886, 18017113179, 17979960911, 17942082658, 17903476213, 17864138925, 17824068434, 17783261827, 17741716375,
  17699429151, 17656397088, 17612617022, 17568085625, 17522799400, 17476754731, 17429947847, 17382374820, 17334031567, 17284913790,
  17235017191, 17184337081, 17132868562, 17080606516, 17027545588, 16973680171, 16919004396, 16863512103, 16807196830, 16750051786,
  16692069913, 16633243654, 16573565036, 16513025631, 16451616510, 16389328192, 16326150589, 16262072933, 16197083725, 16131170549,
  16064319997, 15996517519, 15927747219, 15857991610, 15787231251, 15715444297, 15642605839, 15568686179, 15494290871, 15419427837,
  15344083698, 15268239469, 15191903093, 15115071688, 15037835950, 14960021578, 14881708859, 14802894780, 14723576289, 14643750290,
  14563413646, 14482563174, 14401195649, 14319301895, 14236884500, 14153940095, 14070465264, 13986456539, 13901910400, 13816817086,
  13731179169, 13644992967, 13558254756, 13470960726, 13383100556, 13294676805, 13205685509, 13116122612, 13025984006, 12935265516,
  12843962899, 12752071838, 12659581019, 12566492916, 12472802990, 12378506622, 12283599112, 12188075679, 12092019229, 11995498140,
  11898331074, 11800527643, 11702067568, 11602945348, 11503170771, 11402722749, 11301595489, 11199878107, 11097469411, 10994363220,
  10890553258, 10786033087, 10680796152, 10574835775, 10468162254, 10360751427, 10252596172, 10143689173, 10034040984, 9923625926,
  9812436209, 9700482541, 9587737984, 9474251730, 9359976921, 9244885302, 9128967867, 9012215338, 8894618219, 8776187620,
  8656892630, 8536722967, 8415668091, 8293717121, 8170881369, 8047126820, 7922441619, 7796813577, 7670264436, 7542765046,
  7414250024, 7284759918, 7154268256, 7022737923, 6890194778, 6756578661, 6621924996, 6486159388, 6349303037, 6211327152,
  6072210911, 5931938403, 5790485355, 5647826290, 5503942310, 5358809781, 5212404204, 5064701854, 4915670420, 4765305866,
  4613552861, 4460379576, 4305752452, 4149635756, 3991991294, 3832779285, 3671956174, 3509476536, 3345291032, 3179358216,
  3011606224, 2841973257, 2670392288, 2496789794, 2321085086, 2143189738, 1963005190, 1780425880, 1595320715, 1407548729,
  1216947819, 1023328401, 826467953, 626094815, 421877208, 213394667, 0]

private def eVec130 : List Nat :=
[0, 10622381, 21198958, 31729386, 42213326, 52650442, 63040403, 73382881, 83677551, 93924094,
  104122193, 114271534, 124371811, 134422716, 144423949, 154375213, 164276213, 174126660, 183926267, 193674752,
  203371836, 213017244, 222610704, 232151949, 241640714, 251076738, 260459766, 269789544, 279065821, 288288353,
  297456896, 306571212, 315631066, 324636225, 333586461, 342481549, 351321269, 360105402, 368833733, 377506053,
  386122153, 394681829, 403184880, 411631110, 420020324, 428352331, 436626945, 444843980, 453003257, 461104598,
  469147829, 477132779, 485059279, 492927166, 500736279, 508486458, 516177549, 523809400, 531381862, 538894790,
  546348041, 553741476, 561074957, 568348352, 575561529, 582714362, 589806726, 596838500, 603809564, 610719803,
  617569107, 624357371, 631084494, 637750382, 644354946, 650898101, 657379767, 663799869, 670158338, 676455108,
  682690119, 688863313, 694974641, 701024054, 707011510, 712936971, 718800402, 724601774, 730341060, 736018239,
  741633294, 747186210, 752676977, 758105590, 763472046, 768776346, 774018496, 779198505, 784316383, 789372148,
  794365819, 799297417, 804166969, 808974503, 813720053, 818403654, 823025344, 827585164, 832083161, 836519381,
  840893875, 845206696, 849457902, 853647550, 857775704, 861842427, 865847786, 869791852, 873674696, 877496394,
  881257023, 884956663, 888595396, 892173306, 895690480, 899147007, 902542978, 905878488, 909153631, 912368506,
  915523211, 918617849, 921652524, 924627342, 927542409, 930397836, 933193735, 935930218, 938607400, 941225398,
  943784331, 946284319, 948725483, 951107948, 953431837, 955697278, 957904399, 960053329, 962144199, 964177142,
  966152291, 968069782, 969929752, 971732337, 973477678, 975165914, 976797188, 978371642, 979889419, 981350667,
  982755529, 984104155, 985396692, 986633289, 987814098, 988939270, 990008957, 991023313, 991982491, 992886648,
  993735939, 994530522, 995270553, 995956192, 996587598, 997164931, 997688353, 998158024, 998574107, 998936765,
  999246162, 999502462, 999705830, 999856431, 999954433, 1000000000, 999993301, 999934504, 999823776, 999661286,
  999447204, 999181700, 998864943, 998497105, 998078355, 997608866, 997088810, 996518357, 995897682, 995227170,
  994507204, 993738165, 992920431, 992054375, 991140371, 990178786, 989169986, 988114335, 987012194, 985863919,
  984669866, 983430387, 982145830, 980816544, 979442872, 978025155, 976563733, 975058941, 973511113, 971920580,
  970287671, 968612712, 966896025, 965137933, 963338753, 961498801, 959618392, 957697837, 955737443, 953737519,
  951698367, 949620289, 947503586, 945348554, 943155488, 940924680, 938656421, 936350999, 934008699, 931629806,
  929214601, 926763364, 924276370, 921753896, 919196215, 916603597, 913976311, 911314623, 908618799, 905889100,
  903125788, 900329121, 897499356, 894636747, 891741546, 888814006, 885854373, 882862896, 879839818, 876785384,
  873699835, 870583409, 867436344, 864258876, 861051240, 857813666, 854546385, 851249626, 847923615, 844568578,
  841184737, 837772315, 834331531, 830862603, 827365748, 823841181, 820289114, 816709760, 813103329, 809470027,
  805810063, 802123641, 798410965, 794672237, 790907657, 787117425, 783301736, 779460788, 775594774, 771703888,
  767788320, 763848261, 759883898, 755895420, 751883011, 747846855, 743787135, 739704033, 735597728, 731468399,
  727316223, 723141375, 718944030, 714724361, 710482540, 706218737, 701933121, 697625861, 693297121, 688947069,
  684575867, 680183679, 675770665, 671336987, 666882802, 662408270, 657913545, 653398784, 648864141, 644309768,
  639735818, 635142441, 630529786, 625898002, 621247235, 616577633, 611889339, 607182498, 602475657, 597768816,
  593061975, 588355134, 583648293, 578941452, 574234611, 569527770, 564820929, 560114088, 555407247, 550700406,
  545993565, 541286724, 536579883, 531873042, 527166201, 522459360, 517752519, 513045678, 508338837, 503631996,
  498925155, 494218314, 489511473, 484804632, 480097791, 475390950, 470684109, 465977268, 461270427, 456563586,
  451856745, 447149904, 442443063, 437736222, 433029381, 428322540, 423615699, 418908858, 414202017, 409495176,
  404788335, 400081494, 395374653, 390667812, 385960971, 381254130, 376547289, 371840448, 367133607, 362426766,
  357719925, 353013084, 348306243, 343599402, 338892561, 334185720, 329478879, 324772038, 320065197, 315358356,
  310651515, 305944674, 301237833, 296530992, 291824151, 287117310, 282410469, 277703628, 272996787, 268289946,
  263583105, 258876264, 254169423, 249462582, 244755741, 240048900, 235342059, 230635218, 225928377, 221221536,
  216514695, 211807854, 207101013, 202394172, 197687331, 192980490, 188273649, 183566808, 178859967, 174153126,
  169446285, 164739444, 160032603, 155325762, 150618921, 145912080, 141205239, 136498398, 131791557, 127084716,
  122377875, 117671034, 112964193, 108257352, 103550511, 98843670, 94136829, 89429988, 84723147, 80016306,
  75309465, 70602624, 65895783, 61188942, 56482101, 51775260, 47068419, 42361578, 37654736, 32947894,
  28241052, 23534210, 18827368, 14120526, 9413684, 4706842, 0]

private def u130 : List Nat :=
[0, 164927774, 329135984, 492624663, 655393844, 817443562, 978773853, 1139384752, 1299276296, 1458448523,
  1616901471, 1774635178, 1931649684, 2087945028, 2243521249, 2398378387, 2552516483, 2705935576, 2858635706, 3010616912,
  3161879234, 3312422711, 3462247381, 3611353282, 3759740451, 3907408926, 4054358739, 4200589926, 4346102520, 4490896552,
  4634972052, 4778329048, 4920967567, 5062887634, 5204089271, 5344572498, 5484337333, 5623383790, 5761711883, 5899321620,
  6036213007, 6172386047, 6307840738, 6442577076, 6576595052, 6709894653, 6842475860, 6974338652, 7105483000, 7235908871,
  7365616227, 7494605022, 7622875206, 7750426721, 7877259503, 8003373478, 8128768567, 8253444681, 8377401724, 8500639589,
  8623158160, 8744957311, 8866036905, 8986396793, 9106036813, 9224956791, 9343156539, 9460635852, 9577394510, 9693432274,
  9808748925, 9923344260, 10037218095, 10150370261, 10262800606, 10374508993, 10485495306, 10595759440, 10705301304, 10814120822,
  10922217932, 11029592585, 11136244746, 11242174393, 11347381516, 11451866117, 11555628209, 11658667818, 11760984979, 11862579740,
  11963452157, 12063602296, 12163030234, 12261736055, 12359719853, 12456981730, 12553521796, 12649340168, 12744436971, 12838812337,
  12932466405, 13025399318, 13117611228, 13209102290, 13299872666, 13389922520, 13479252023, 13567861350, 13655750678, 13742920189,
  13829370072, 13915100530, 14000111765, 14084403983, 14167977389, 14250832189, 14332968589, 14414386796, 14495087014, 14575069453,
  14654334321, 14732881824, 14810712165, 14887825545, 14964222162, 15039902211, 15114865883, 15189113365, 15262644840, 15335460486,
  15407560477, 15478944981, 15549614160, 15619568170, 15688807162, 15757331280, 15825140665, 15892235447, 15958615749, 16024281684,
  16089233356, 16153470861, 16216994283, 16279803697, 16341899166, 16403280741, 16463948463, 16523902358, 16583142442, 16641668714,
  16699481163, 16756579764, 16812964473, 16868635233, 16923591970, 16977834591, 17031362989, 17084177035, 17136276585, 17187661472,
  17238331510, 17288286492, 17337526189, 17386050350, 17433858699, 17480950936, 17527326735, 17572985744, 17617927584, 17662151846,
  17705658092, 17748445855, 17790514634, 17831863896, 17872493071, 17912401552, 17951588696, 17990053817, 18027796189, 18064815041,
  18101109555, 18136678866, 18171522057, 18205638157, 18239026138, 18271684911, 18303613321, 18334810147, 18365274092, 18395003782,
  18423997758, 18452254468, 18479772261, 18506549377, 18532583933, 18557873913, 18582417147, 18606211291, 18629253791, 18651546769,
  18673092393, 18693892711, 18713949610, 18733265022, 18751840843, 18769679652, 18786782667, 18803151715, 18818788585, 18833695029,
  18847872762, 18861323462, 18874048768, 18886050283, 18897329527, 18907888027, 18917727274, 18926848721, 18935253782, 18942943834,
  18949920167, 18956184083, 18961736844, 18966579675, 18970713761, 18974140198, 18976860096, 18978874523, 18980184509, 18980791044,
  18980695079, 18979897524, 18978399250, 18976201033, 18973303663, 18969707889, 18965414418, 18960423916, 18954737007, 18948354948,
  18941279512, 18933511063, 18925050037, 18915896711, 18906051316, 18895514159, 18884285380, 18872365074, 18859754021, 18846452217,
  18832459610, 18817776100, 18802401539, 18786335729, 18769578422, 18752129452, 18733988468, 18715155066, 18695628790, 18675409269,
  18654495936, 18632888169, 18610585434, 18587586993, 18563892492, 18539501219, 18514412251, 18488624602, 18462137224, 18434949001,
  18407058914, 18378465712, 18349168076, 18319164615, 18288453866, 18257034463, 18224904789, 18192063150, 18158507769, 18124237052,
  18089249191, 18053541890, 18017113183, 17979960915, 17942082662, 17903476217, 17864138929, 17824068438, 17783261831, 17741716379,
  17699429155, 17656397092, 17612617026, 17568085629, 17522799404, 17476754734, 17429947850, 17382374823, 17334031570, 17284913793,
  17235017194, 17184337084, 17132868565, 17080606519, 17027545591, 16973680174, 16919004399, 16863512106, 16807196833, 16750051789,
  16692069916, 16633243657, 16573565039, 16513025634, 16451616513, 16389328195, 16326150592, 16262072936, 16197083728, 16131170552,
  16064320000, 15996517522, 15927747222, 15857991613, 15787231254, 15715444300, 15642605842, 15568686182, 15494290874, 15419427840,
  15344083701, 15268239472, 15191903096, 15115071691, 15037835953, 14960021581, 14881708862, 14802894783, 14723576292, 14643750293,
  14563413649, 14482563177, 14401195652, 14319301898, 14236884503, 14153940098, 14070465267, 13986456542, 13901910403, 13816817089,
  13731179171, 13644992969, 13558254758, 13470960728, 13383100558, 13294676807, 13205685511, 13116122614, 13025984008, 12935265518,
  12843962901, 12752071840, 12659581021, 12566492918, 12472802992, 12378506624, 12283599114, 12188075681, 12092019231, 11995498142,
  11898331076, 11800527645, 11702067570, 11602945350, 11503170773, 11402722751, 11301595491, 11199878109, 11097469413, 10994363222,
  10890553260, 10786033089, 10680796154, 10574835777, 10468162256, 10360751429, 10252596174, 10143689175, 10034040986, 9923625928,
  9812436211, 9700482543, 9587737986, 9474251732, 9359976923, 9244885304, 9128967869, 9012215340, 8894618221, 8776187622,
  8656892632, 8536722969, 8415668093, 8293717122, 8170881370, 8047126821, 7922441620, 7796813578, 7670264437, 7542765047,
  7414250025, 7284759919, 7154268257, 7022737924, 6890194779, 6756578662, 6621924997, 6486159389, 6349303038, 6211327153,
  6072210912, 5931938404, 5790485356, 5647826291, 5503942311, 5358809782, 5212404205, 5064701855, 4915670421, 4765305867,
  4613552862, 4460379577, 4305752453, 4149635757, 3991991295, 3832779286, 3671956175, 3509476537, 3345291033, 3179358217,
  3011606225, 2841973258, 2670392289, 2496789795, 2321085087, 2143189739, 1963005191, 1780425881, 1595320716, 1407548730,
  1216947820, 1023328402, 826467954, 626094816, 421877209, 213394668, 0]

private def c172_m0 : List Nat :=
[0, 136447292, 272303311, 407568180, 542242024, 676324966, 809817132, 942718646, 1075029634, 1206750220,
  1337880529, 1468420686, 1598370814, 1727731037, 1856501477, 1984682257, 2112273496, 2239275315, 2365687832, 2491511164,
  2616745427, 2741390734, 2865447198, 2988914928, 3111794033, 3234084618, 3355786790, 3476900658, 3597426329, 3717363905,
  3836713487, 3955475171, 4073649049, 4191235210, 4308233739, 4424644719, 4540468230, 4655704346, 4770353136, 4884414666,
  4997888994, 5110776175, 5223076258, 5334789287, 5445915299, 5556454326, 5666406395, 5775771524, 5884549727, 5992741012,
  6100345377, 6207362818, 6313793323, 6419636872, 6524893437, 6629562983, 6733645465, 6837140832, 6940049023, 7042369968,
  7144103589, 7245249797, 7345808494, 7445779573, 7545162915, 7643958392, 7742165866, 7839785187, 7936816193, 8033258712,
  8129112558, 8224377532, 8319053425, 8413140012, 8506637056, 8599544306, 8691861496, 8783588344, 8874724555, 8965269818,
  9055223803, 9144586166, 9233356544, 9321534557, 9409119805, 9496111870, 9582510313, 9668314675, 9753524477, 9838139216,
  9922158366, 10005581377, 10088407674, 10170636655, 10252267692, 10333300127, 10413733274, 10493566414, 10572798796, 10651429634,
  10729458106, 10806883352, 10883704469, 10959920513, 11035530493, 11110533369, 11184928048, 11258713379, 11331888151, 11404451084,
  11476400824, 11547735934, 11618454885, 11688556040, 11758037635, 11826901037, 11895147596, 11962778643, 12029795492, 12096199797,
  12161993361, 12227177428, 12291753223, 12355721929, 12419084737, 12481842819, 12543997330, 12605549407, 12666500144, 12726850643,
  12786601988, 12845755245, 12904311462, 12962271643, 13019636748, 13076407773, 13132585747, 13188171576, 13243166120, 13297570330,
  13351385111, 13404611378, 13457250166, 13509302298, 13560768548, 13611649703, 13661946586, 13711659945, 13760790510, 13809338992,
  13857306083, 13904692458, 13951498801, 13997725779, 14043374008, 14088444087, 14132936625, 14176852213, 14220191484, 14262954989,
  14305143166, 14346756497, 14387795444, 14428260994, 14468153114, 14507472239, 14546218783, 14584393140, 14621995684, 14659026769,
  14695486728, 14731375872, 14766694459, 14801442760, 14835621023, 14869229477, 14902268329, 14934737763, 14966637906, 14997968899,
  15028730862, 15058923891, 15088548059, 15117603381, 15146089884, 15174007573, 15201356430, 15228136412, 15254347452, 15279989460,
  15305062320, 15329565852, 15353499890, 15376864244, 15399658697, 15421883007, 15443536905, 15464620605, 15485134718, 15505078798,
  15524452456, 15543255187, 15561486458, 15579145796, 15596232608, 15612746270, 15628686680, 15644053149, 15658844956, 15673061346,
  15686701532, 15699764694, 15712249977, 15724156592, 15735483612, 15746230076, 15756394985, 15765977407, 15774976267, 15783390449,
  15791218908, 15798460447, 15805114162, 15811178883, 15816653280, 15821535981, 15825825566, 15829520569, 15832619596, 15835121083,
  15837023414, 15838324921, 15839023884, 15839118656, 15838607403, 15837488234, 15835759196, 15833418474, 15830464095, 15826893716,
  15822705244, 15817896445, 15812464880, 15806408276, 15799724023, 15792409731, 15784462593, 15775879939, 15766658950, 15756796699,
  15746290186, 15735136285, 15723331742, 15710873210, 15697757224, 15683980197, 15669538425, 15654428037, 15638645161, 15622185624,
  15605045094, 15587219067, 15568702858, 15549491587, 15529580170, 15508963298, 15487635430, 15465590768, 15442823307, 15419326658,
  15395094109, 15370118596, 15344392668, 15317908446, 15290657582, 15262631201, 15233819864, 15204213422, 15173800961, 15142570685,
  15110509757, 15077604113, 15043838180, 15009194524, 14973653328, 14937190750, 14900343808, 14863110796, 14825489983, 14787479629,
  14749139573, 14710497061, 14671457672, 14632019603, 14592176765, 14551931583, 14511282198, 14470226730, 14428763278, 14386885535,
  14344595952, 14301892568, 14258773402, 14215236452, 14171275172, 14126882933, 14082066777, 14036833831, 13991163484, 13945048877,
  13898506557, 13851529633, 13804120644, 13756301280, 13708035764, 13659316953, 13610147339, 13560534349, 13510465778, 13459939197,
  13408952136, 13357502118, 13305586623, 13253208206, 13200364317, 13147047204, 13093254210, 13038987922, 12984245653, 12929035322,
  12873343548, 12817151343, 12760466647, 12703286575, 12645701821, 12587538081, 12528875638, 12469711478, 12410042544, 12349865738,
  12289177919, 12227975903, 12166256459, 12104010410, 12041240339, 11977942875, 11914114597, 11849752035, 11784851665, 11719403722,
  11653410774, 11586869136, 11519775079, 11452124790, 11383907944, 11315127096, 11245778277, 11175857428, 11105360436, 11034283121,
  10962621235, 10890370458, 10817519471, 10744070742, 10670019728, 10595361805, 10520092268, 10444206330, 10367786893, 10290902328,
  10213371292, 10135203391, 10056378341, 9976890635, 9896750054, 9815935504, 9734441185, 9652356207, 9569579370, 9486104487,
  9401925275, 9317035289, 9231427966, 9145096621, 9058051543, 8970268562, 8881740548, 8792460176, 8702437991, 8611648305,
  8520083318, 8427753729, 8334632590, 8240769083, 8146116339, 8050646091, 7954349323, 7857216745, 7759238848, 7660426730,
  7560749467, 7460196764, 7358758066, 7256422479, 7153201299, 7049060496, 6943988198, 6837972200, 6731034225, 6623145106,
  6514239441, 6404357758, 6293473563, 6181549720, 6068612066, 5954600417, 5839550172, 5723386909, 5606131802, 5487756030,
  5368238740, 5247563990, 5125707472, 5002643672, 4878353656, 4752813748, 4625999405, 4497886856, 4368443742, 4237665973,
  4105498161, 3971908416, 3836863114, 3700326449, 3562260149, 3422624349, 3281375401, 3138467776, 2993852024, 2847486572,
  2699299416, 2549228600, 2397206916, 2243160638, 2087008840, 1928662821, 1768023695, 1604985510, 1439416694, 1271175686,
  1100099615, 925997873, 748646506, 567771705, 383038110, 194018093, 0]

private def c172_out : List Nat :=
[0, 136445619, 272299975, 407563191, 542235391, 676316699, 809807241, 942707141, 1075016524, 1206735516,
  1337864241, 1468402823, 1598351387, 1727710056, 1856478952, 1984658197, 2112247912, 2239248217, 2365659230, 2491481068,
  2616713847, 2741357681, 2865412681, 2988878958, 3111756620, 3234045773, 3355746523, 3476858979, 3597383248, 3717319433,
  3836667634, 3955427947, 4073600465, 4191185276, 4308182466, 4424592117, 4540414309, 4655649117, 4770296610, 4884356852,
  4997829903, 5110715818, 5223014645, 5334726428, 5445851205, 5556389008, 5666339863, 5775703789, 5884480800, 5992670902,
  6100274096, 6207290376, 6313719730, 6419562139, 6524817574, 6629486000, 6733567374, 6837061643, 6939968747, 7042288616,
  7144021171, 7245166323, 7345723975, 7445694019, 7545076337, 7643870801, 7742077272, 7839695601, 7936725625, 8033167172,
  8129020057, 8224284081, 8318959034, 8413044692, 8506540818, 8599447160, 8691763452, 8783489413, 8874624748, 8965169144,
  9055122274, 9144483792, 9233253336, 9321430525, 9409014959, 9496006220, 9582403870, 9668207450, 9753416480, 9838030457,
  9922048856, 10005471126, 10088296692, 10170524953, 10252155280, 10333187016, 10413619474, 10493451935, 10572683649, 10651313829,
  10729341654, 10806766263, 10883586754, 10959802182, 11035411556, 11110413836, 11184807929, 11258592685, 11331766892, 11404329270,
  11476278465, 11547613041, 11618331467, 11688432108, 11757913199, 11826776107, 11895022182, 11962652755, 12029669140, 12096072991,
  12161866111, 12227049743, 12291625113, 12355593404, 12418955806, 12481713492, 12543867616, 12605419316, 12666369685, 12726719825,
  12786470820, 12845623737, 12904179623, 12962139482, 13019504274, 13076274995, 13132452674, 13188038217, 13243032484, 13297436425,
  13351250946, 13404476962, 13457115508, 13509167406, 13560633431, 13611514368, 13661811042, 13711524200, 13760654573, 13809202871,
  13857169787, 13904555995, 13951362179, 13997589006, 14043237092, 14088307036, 14132799447, 14176714916, 14220054075, 14262817477,
  14305005559, 14346618802, 14387657669, 14428123146, 14468015201, 14507334268, 14546080762, 14584255077, 14621857586, 14658888643,
  14695348581, 14731237712, 14766556293, 14801304595, 14835482867, 14869091337, 14902130211, 14934599674, 14966499854, 14997830891,
  15028592904, 15058785990, 15088410222, 15117465614, 15145952195, 15173869968, 15201218916, 15227998995, 15254210140, 15279852259,
  15304925236, 15329428891, 15353363059, 15376727549, 15399522145, 15421746604, 15443400657, 15464484519, 15484998801, 15504943055,
  15524316893, 15543119811, 15561351275, 15579010812, 15596097829, 15612611702, 15628552329, 15643919021, 15658711056, 15672927680,
  15686568106, 15699631514, 15712117049, 15724023921, 15735351204, 15746097937, 15756263120, 15765845822, 15774844967, 15783259440,
  15791088195, 15798330036, 15804984058, 15811049091, 15816523806, 15821406830, 15825696743, 15829392079, 15832491445, 15834993276,
  15836895956, 15838197818, 15838897140, 15838992276, 15838481393, 15837362598, 15835633939, 15833293601, 15830339611, 15826769627,
  15822581555, 15817773160, 15812342004, 15806285814, 15799601979, 15792288110, 15784341399, 15775759178, 15766538626, 15756676817,
  15746170750, 15735017300, 15723213212, 15710755140, 15697639619, 15683863061, 15669421763, 15654311853, 15638529459, 15622070409,
  15604930370, 15587104838, 15568589129, 15549378362, 15529467453, 15508851093, 15487523741, 15465479599, 15442712663, 15419216543,
  15394984527, 15370009551, 15344284164, 15317800487, 15290550172, 15262524344, 15233713564, 15204107683, 15173695787, 15142466079,
  15110405723, 15077500656, 15043735303, 15009092231, 14973551622, 14937089636, 14900243285, 14863010865, 14825390644, 14787380882,
  14749041418, 14710399497, 14671360699, 14631923221, 14592080974, 14551836384, 14511187591, 14470132714, 14428669854, 14386792702,
  14344503710, 14301800918, 14258682343, 14215145984, 14171185296, 14126793648, 14081978084, 14036745730, 13991075974, 13944961958,
  13898420230, 13851443897, 13804035499, 13756216726, 13707951802, 13659233583, 13610064560, 13560452162, 13510384183, 13459858193,
  13408871723, 13357422296, 13305507393, 13253129567, 13200286270, 13146969748, 13093177345, 13038911649, 12984169971, 12928960232,
  12873269049, 12817077436, 12760393331, 12703213851, 12645629688, 12587466539, 12528804687, 12469641118, 12409972775, 12349796561,
  12289109334, 12227907909, 12166189057, 12103943599, 12041174119, 11977877246, 11914049559, 11849687588, 11784787809, 11719340457,
  11653348100, 11586807053, 11519713587, 11452063890, 11383847635, 11315067378, 11245719150, 11175798892, 11105302491, 11034225767,
  10962564473, 10890314288, 10817463892, 10744015754, 10669965331, 10595307999, 10520039053, 10444153707, 10367734861, 10290850888,
  10213320443, 10135153133, 10056328674, 9976841559, 9896701569, 9815887610, 9734393882, 9652309495, 9569533250, 9486058959,
  9401880339, 9316990945, 9231384214, 9145053460, 9058008974, 8970226584, 8881699161, 8792419380, 8702397787, 8611608692,
  8520044296, 8427715298, 8334594750, 8240731835, 8146079682, 8050610026, 7954313849, 7857181862, 7759204557, 7660393031,
  7560716359, 7460164247, 7358726141, 7256391145, 7153170556, 7049030344, 6943958637, 6837943230, 6731005847, 6623117319,
  6514212245, 6404331153, 6293447549, 6181524298, 6068587235, 5954576177, 5839526523, 5723363851, 5606109335, 5487734154,
  5368217455, 5247543296, 5125687369, 5002624161, 4878334736, 4752795419, 4625981667, 4497869710, 4368427187, 4237650009,
  4105482788, 3971893634, 3836848923, 3700312849, 3562247140, 3422611931, 3281363574, 3138456541, 2993841380, 2847476519,
  2699289955, 2549219730, 2397198637, 2243152950, 2087001744, 1928656316, 1768017781, 1604980187, 1439411963, 1271171546,
  1100096066, 925994915, 748644139, 567769930, 383036927, 194017502, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 456 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 326 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 85528419 86191430 1000000 tailC_130_1024 326 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 198834881860 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    198834881860 * 663011 ^ 60 ≤ 4 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 4 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 456, (runPrimalTours 456 130 1024 60 (gsInitList180 456)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 456) (b := 130) (epsP := 1024) (s_sub_b := 326) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 85528419) (bp := 86191430) (p := 663011) (q := 1000000)
    (D := 1000000000) (A := 198834881860) (B := 4) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 456 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 284) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 456 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 284) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 456 172 44000 23 u130 = c172_out := by
  have ha0 : runPrimalTours 456 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 456 172 44000 23 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 456 172 44000 t u130) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 456 172 44000 14 9 u130).trans
        ((congrArg (runPrimalTours 456 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 456 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 456 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 136445617 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 456 W14_D_FIN W14_EPS_172 (runCone 456 w14OuterCone c172_out) = 136445617 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 136445617 D24 (583464 * 583464) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 456 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 456 456 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 456 456 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 456, (gsSchedUQ24_180 456 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 456 w14OuterStages = (runPrimalTours 456 172 W14_EPS_172 23 (runPrimalTours 456 130 W14_EPS_PRE 60 (gsInitList180 456))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 456 w14OuterStages = (runPrimalTours 456 172 44000 23 (runPrimalTours 456 130 1024 60 (gsInitList180 456))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 456 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 456) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 456) (le_refl 456)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 456) (le_refl 456)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 136445617 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 456 W14_D_FIN W14_EPS_172
            (runCone 456 w14OuterCone (gsSchedUQ24_180 456 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 456 W14_D_FIN W14_EPS_172 (runCone 456 w14OuterCone c172_out) := hmono_n
      _ = 136445617 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((136445617 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((583464 * 583464 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
