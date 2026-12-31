import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 384` Hermite Multiplier (`gamma = 31488552 / 1000000 = 31.488552`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x16` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `115749612` (`gamma_exact = 31.488023 <= 31.488552`).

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
def W14_GAMMA_NUM : Nat := 31488552
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 16 W14_EPS_172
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
[0, 967415104, 1929778432, 2887089984, 3839349760, 4786557760, 5728713984, 6665818432, 7597871104, 8524872000,
  9446821120, 10363718464, 11275564032, 12182357824, 13084099840, 13980790080, 14872428544, 15759015232, 16640550144, 17517033280,
  18388464640, 19254844224, 20116172032, 20972448064, 21823672320, 22669844800, 23510965504, 24347034432, 25178051584, 26004016960,
  26824930560, 27640792384, 28451602432, 29257360704, 30058067200, 30853721920, 31644324864, 32429876032, 33210375424, 33985823040,
  34756218880, 35521562944, 36281855232, 37037095744, 37787284480, 38532421440, 39272506624, 40007540032, 40737521664, 41462451520,
  42182329600, 42897155904, 43606930432, 44311653184, 45011324160, 45705943360, 46395510784, 47080026432, 47759490304, 48433902400,
  49103262720, 49767571264, 50426828032, 51081033024, 51730186240, 52374287680, 53013337344, 53647335232, 54276281344, 54900175680,
  55519018240, 56132809024, 56741548032, 57345235264, 57943870720, 58537454400, 59125986304, 59709466432, 60287894784, 60861271360,
  61429596160, 61992869184, 62551090432, 63104259904, 63652377600, 64195443520, 64733457664, 65266420032, 65794330624, 66317189440,
  66834996480, 67347751744, 67855455232, 68358106944, 68855706880, 69348255040, 69835751424, 70318196032, 70795588864, 71267929920,
  71735219200, 72197456704, 72654642432, 73106776384, 73553858560, 73995888960, 74432867584, 74864794432, 75291669504, 75713492800,
  76130264320, 76541984064, 76948652032, 77350268224, 77746832640, 78138345280, 78524806144, 78906215232, 79282572544, 79653878080,
  80020131840, 80381333824, 80737484032, 81088582464, 81434629120, 81775624000, 82111567104, 82442458432, 82768297984, 83089085760,
  83404821760, 83715505984, 84021138432, 84321719104, 84617248000, 84907725120, 85193150464, 85473524032, 85748845824, 86019115840,
  86284334080, 86544500544, 86799615232, 87049678144, 87294689280, 87534648640, 87769556224, 87999412032, 88224216064, 88443968320,
  88658668800, 88868317504, 89072914432, 89272459584, 89466952960, 89656394560, 89840784384, 90020122432, 90194408704, 90363643200,
  90527825920, 90686956864, 90841036032, 90990063424, 91134039040, 91272962880, 91406834944, 91535655232, 91659423744, 91778140480,
  91891805440, 92000418624, 92103980032, 92202489664, 92295947520, 92384353600, 92467707904, 92546010432, 92619261184, 92687460160,
  92750607360, 92808702784, 92861746432, 92909738304, 92952678400, 92990566720, 93023403264, 93051188032, 93073921024, 93091602240,
  93104231680, 93111809344, 93114335232, 93111809344, 93104231680, 93091602240, 93073921024, 93051188032, 93023403264, 92990566720,
  92952678400, 92909738304, 92861746432, 92808702784, 92750607360, 92687460160, 92619261184, 92546010432, 92467707904, 92384353600,
  92295947520, 92202489664, 92103980032, 92000418624, 91891805440, 91778140480, 91659423744, 91535655232, 91406834944, 91272962880,
  91134039040, 90990063424, 90841036032, 90686956864, 90527825920, 90363643200, 90194408704, 90020122432, 89840784384, 89656394560,
  89466952960, 89272459584, 89072914432, 88868317504, 88658668800, 88443968320, 88224216064, 87999412032, 87769556224, 87534648640,
  87294689280, 87049678144, 86799615232, 86544500544, 86284334080, 86019115840, 85748845824, 85473524032, 85193150464, 84907725120,
  84617248000, 84321719104, 84021138432, 83715505984, 83404821760, 83089085760, 82768297984, 82442458432, 82111567104, 81775624000,
  81434629120, 81088582464, 80737484032, 80381333824, 80020131840, 79653878080, 79282572544, 78906215232, 78524806144, 78138345280,
  77746832640, 77350268224, 76948652032, 76541984064, 76130264320, 75713492800, 75291669504, 74864794432, 74432867584, 73995888960,
  73553858560, 73106776384, 72654642432, 72197456704, 71735219200, 71267929920, 70795588864, 70318196032, 69835751424, 69348255040,
  68855706880, 68358106944, 67855455232, 67347751744, 66834996480, 66317189440, 65794330624, 65266420032, 64733457664, 64195443520,
  63652377600, 63104259904, 62551090432, 61992869184, 61429596160, 60861271360, 60287894784, 59709466432, 59125986304, 58537454400,
  57943870720, 57345235264, 56741548032, 56132809024, 55519018240, 54900175680, 54276281344, 53647335232, 53013337344, 52374287680,
  51730186240, 51081033024, 50426828032, 49767571264, 49103262720, 48433902400, 47759490304, 47080026432, 46395510784, 45705943360,
  45011324160, 44311653184, 43606930432, 42897155904, 42182329600, 41462451520, 40737521664, 40007540032, 39272506624, 38532421440,
  37787284480, 37037095744, 36281855232, 35521562944, 34756218880, 33985823040, 33210375424, 32429876032, 31644324864, 30853721920,
  30058067200, 29257360704, 28451602432, 27640792384, 26824930560, 26004016960, 25178051584, 24347034432, 23510965504, 22669844800,
  21823672320, 20972448064, 20116172032, 19254844224, 18388464640, 17517033280, 16640550144, 15759015232, 14872428544, 13980790080,
  13084099840, 12182357824, 11275564032, 10363718464, 9446821120, 8524872000, 7597871104, 6665818432, 5728713984, 4786557760,
  3839349760, 2887089984, 1929778432, 967415104, 0]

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
[0, 139290755, 277859689, 415706665, 552831567, 689234290, 824914743, 959872850, 1094108549, 1227621791,
  1360412541, 1492480777, 1623826489, 1754449678, 1884350359, 2013528557, 2141984307, 2269717656, 2396728661, 2523017389,
  2648583915, 2773428324, 2897550710, 3020951176, 3143629830, 3265586791, 3386822183, 3507336138, 3627128794, 3746200296,
  3864550795, 3982180446, 4099089410, 4215277853, 4330745945, 4445493860, 4559521777, 4672829877, 4785418349, 4897287396,
  5008437220, 5118868027, 5228580022, 5337573411, 5445848400, 5553405195, 5660244002, 5766365030, 5871768487, 5976454579,
  6080423509, 6183675478, 6286210684, 6388029322, 6489131582, 6589517653, 6689187717, 6788141952, 6886380532, 6983903625,
  7080711393, 7176803992, 7272181572, 7366844279, 7460792252, 7554025623, 7646544514, 7738349038, 7829439299, 7919815393,
  8009477404, 8098425407, 8186659465, 8274179629, 8360985939, 8447078423, 8532457095, 8617121956, 8701072994, 8784310184,
  8866833482, 8948642831, 9029738156, 9110119366, 9189786352, 9268738987, 9346977126, 9424500602, 9501309229, 9577402800,
  9652781086, 9727443836, 9801390774, 9874621600, 9947135988, 10018933586, 10090014014, 10160376865, 10230021700, 10298948052,
  10367155420, 10434643270, 10501411033, 10567458103, 10632783836, 10697387546, 10761268507, 10824425947, 10886859050, 10948566950,
  11009548730, 11069803419, 11129329989, 11188127350, 11246194349, 11303529763, 11360132297, 11416000576, 11471133140, 11525528439,
  11579184821, 11632100525, 11684273670, 11735702239, 11786384062, 11836316795, 11885497883, 11933929450, 11981613663, 12028552570,
  12074748057, 12120202058, 12164916468, 12208893866, 12252135470, 12294643107, 12336418566, 12377463599, 12417779921, 12457369209,
  12496233104, 12534373208, 12571791041, 12608488130, 12644465966, 12679726001, 12714269650, 12748098290, 12781213212, 12813615717,
  12845307067, 12876288486, 12906561160, 12936126186, 12964984672, 12993137688, 13020586263, 13047331387, 13073374011, 13098715045,
  13123355360, 13147295732, 13170536951, 13193079766, 13214924884, 13236072971, 13256524651, 13276281181, 13295344333, 13313714473,
  13331392036, 13348377299, 13364670493, 13380271924, 13395181733, 13409400015, 13422927551, 13435764336, 13447910318, 13459365397,
  13470129425, 13480202204, 13489583486, 13498273105, 13506270710, 13513575897, 13520188210, 13526107278, 13531332534, 13535863356,
  13539699210, 13542839357, 13545283444, 13547030760, 13548080381, 13548431321, 13548082531, 13547032897, 13545281399, 13542826786,
  13539667739, 13535802867, 13531230706, 13525949892, 13519958807, 13513255757, 13505838965, 13497706836, 13488857564, 13479288852,
  13468998734, 13457985055, 13446245391, 13433777535, 13420578835, 13406646933, 13391978914, 13376572051, 13360423416, 13343529942,
  13325888464, 13307495656, 13288348020, 13268441939, 13247773644, 13226339205, 13204134541, 13181155352, 13157397342, 13132855821,
  13107525891, 13081402433, 13054480093, 13026753265, 12998216078, 12968862373, 12938685689, 12907679234, 12875835950, 12843148280,
  12809608251, 12775207435, 12739936903, 12703787174, 12666748160, 12628809092, 12589958473, 12550183885, 12509471922, 12467808033,
  12425176321, 12381559301, 12336937530, 12291289165, 12244589296, 12196808225, 12148551506, 12099827061, 12050621511, 12000915871,
  11950718084, 11900025268, 11848928119, 11797252336, 11745078205, 11692402715, 11639222812, 11585535402, 11531337346, 11476625463,
  11421396526, 11365641361, 11309362554, 11252556738, 11195220495, 11137350359, 11078942809, 11019988084, 10960488756, 10900441143,
  10839841520, 10778686079, 10716964498, 10654679336, 10591826629, 10528402321, 10464402304, 10399822403, 10334658375, 10268905903,
  10202553673, 10135604158, 10068052821, 9999895042, 9931126121, 9861741277, 9791823416, 9721440916, 9650412438, 9578747595,
  9506426108, 9433442477, 9359806489, 9285497056, 9210508384, 9134929591, 9058659483, 8981691880, 8904020506, 8825638924,
  8746540578, 8666718790, 8586183858, 8504911620, 8422894954, 8340126544, 8256616944, 8172340475, 8087289347, 8001474267,
  7914868298, 7827520633, 7739384413, 7650431383, 7560652537, 7470038597, 7378580067, 7286288057, 7193131655, 7099100581,
  7004184293, 6908371912, 6811674749, 6714058789, 6615512177, 6516022724, 6415612172, 6314251371, 6211874938, 6108523421,
  6004170348, 5898778603, 5792374047, 5684896519, 5576381443, 5466754423, 5356036661, 5244199365, 5131221712, 5017087793,
  4901773334, 4785252858, 4667507467, 4548513527, 4428246539, 4306682777, 4183789932, 4059563966, 3933949549, 3806914853,
  3678426318, 3548448211, 3416942337, 3283868917, 3149184395, 3012843346, 2874796431, 2735002204, 2593388801, 2449894423,
  2304452043, 2156988138, 2007422019, 1855665260, 1701619301, 1545178580, 1386212003, 1224578606, 1060116285, 892635456,
  721913597, 547679048, 369600030, 187256078, 0]

private def eVec130 : List Nat :=
[0, 13620976, 27157457, 40608929, 53974890, 67254851, 80448337, 93554882, 106574035, 119505357,
  132348420, 145102809, 157768118, 170343955, 182829939, 195225699, 207530876, 219745122, 231868098, 243899479,
  255838946, 267686194, 279440926, 291102857, 302671709, 314147216, 325529122, 336817178, 348011146, 359110798,
  370115914, 381026282, 391841700, 402561976, 413186924, 423716368, 434150141, 444488082, 454730040, 464875871,
  474925440, 484878618, 494735286, 504495330, 514158646, 523725136, 533194708, 542567279, 551842774, 561021121,
  570102258, 579086130, 587972686, 596761884, 605453688, 614048066, 622544994, 630944456, 639246440, 647450938,
  655557952, 663567487, 671479554, 679294171, 687011360, 694631149, 702153572, 709578666, 716906475, 724137049,
  731270442, 738306711, 745245920, 752088138, 758833438, 765481897, 772033598, 778488627, 784847075, 791109039,
  797274616, 803343911, 809317033, 815194092, 820975205, 826660492, 832250075, 837744084, 843142648, 848445903,
  853653986, 858767040, 863785210, 868708645, 873537496, 878271919, 882912072, 887458117, 891910219, 896268545,
  900533267, 904704557, 908782592, 912767552, 916659618, 920458976, 924165813, 927780319, 931302687, 934733111,
  938071789, 941318922, 944474711, 947539361, 950513079, 953396074, 956188557, 958890742, 961502844, 964025080,
  966457670, 968800836, 971054800, 973219788, 975296027, 977283745, 979183173, 980994990, 982719870, 984358482,
  985911489, 987379550, 988763319, 990063442, 991280565, 992415326, 993468358, 994440289, 995331744, 996143342,
  996875697, 997529418, 998105111, 998603375, 999024806, 999369996, 999639531, 999833992, 999953957, 1000000000,
  999972688, 999872587, 999700256, 999456250, 999141121, 998755417, 998299679, 997774447, 997180256, 996517635,
  995787111, 994989207, 994124441, 993193326, 992196374, 991134091, 990006979, 988815538, 987560261, 986241641,
  984860164, 983416313, 981910569, 980343408, 978715302, 977026720, 975278127, 973469985, 971602751, 969676881,
  967692825, 965651032, 963551944, 961396004, 959183647, 956915309, 954591419, 952212406, 949778693, 947290700,
  944748847, 942153545, 939505208, 936804243, 934051054, 931246044, 928389611, 925482150, 922524054, 919515713,
  916457514, 913349839, 910193069, 906987582, 903733752, 900431952, 897082551, 893685914, 890242405, 886752385,
  883216211, 879634239, 876006820, 872334305, 868617039, 864855368, 861049633, 857200173, 853307324, 849371421,
  845392793, 841371770, 837308678, 833203841, 829057580, 824870213, 820642056, 816373424, 812064627, 807715976,
  803327775, 798900330, 794433942, 789928910, 785385533, 780804106, 776184919, 771528266, 766834432, 762103705,
  757336368, 752532704, 747692990, 742817505, 737906524, 732960319, 727979163, 722963323, 717913066, 712828658,
  707710360, 702558434, 697373138, 692154730, 686903462, 681619590, 676335718, 671051846, 665767974, 660484102,
  655200230, 649916358, 644632486, 639348614, 634064742, 628780870, 623496998, 618213126, 612929254, 607645382,
  602361510, 597077638, 591793766, 586509894, 581226022, 575942150, 570658278, 565374406, 560090534, 554806662,
  549522790, 544238918, 538955046, 533671173, 528387300, 523103427, 517819554, 512535681, 507251808, 501967935,
  496684062, 491400189, 486116316, 480832443, 475548570, 470264697, 464980824, 459696951, 454413078, 449129205,
  443845332, 438561459, 433277586, 427993713, 422709840, 417425967, 412142094, 406858221, 401574348, 396290475,
  391006602, 385722729, 380438856, 375154983, 369871110, 364587237, 359303364, 354019491, 348735618, 343451745,
  338167872, 332883999, 327600126, 322316253, 317032380, 311748507, 306464634, 301180761, 295896888, 290613015,
  285329142, 280045269, 274761396, 269477523, 264193650, 258909777, 253625904, 248342031, 243058158, 237774285,
  232490412, 227206539, 221922666, 216638793, 211354920, 206071047, 200787174, 195503301, 190219428, 184935555,
  179651682, 174367809, 169083936, 163800063, 158516190, 153232317, 147948444, 142664571, 137380698, 132096825,
  126812952, 121529079, 116245206, 110961333, 105677460, 100393587, 95109714, 89825841, 84541968, 79258095,
  73974222, 68690349, 63406476, 58122603, 52838730, 47554857, 42270984, 36987111, 31703238, 26419365,
  21135492, 15851619, 10567746, 5283873, 0]

private def u130 : List Nat :=
[0, 139290756, 277859690, 415706666, 552831568, 689234291, 824914744, 959872851, 1094108551, 1227621793,
  1360412543, 1492480779, 1623826491, 1754449680, 1884350361, 2013528559, 2141984310, 2269717659, 2396728664, 2523017392,
  2648583918, 2773428327, 2897550713, 3020951179, 3143629834, 3265586795, 3386822187, 3507336142, 3627128798, 3746200300,
  3864550799, 3982180450, 4099089414, 4215277858, 4330745950, 4445493865, 4559521782, 4672829882, 4785418354, 4897287401,
  5008437225, 5118868032, 5228580027, 5337573417, 5445848406, 5553405201, 5660244008, 5766365036, 5871768493, 5976454585,
  6080423515, 6183675484, 6286210690, 6388029328, 6489131589, 6589517660, 6689187724, 6788141959, 6886380539, 6983903632,
  7080711400, 7176803999, 7272181579, 7366844286, 7460792259, 7554025630, 7646544522, 7738349046, 7829439307, 7919815401,
  8009477412, 8098425415, 8186659473, 8274179637, 8360985947, 8447078431, 8532457103, 8617121964, 8701073002, 8784310192,
  8866833490, 8948642840, 9029738165, 9110119375, 9189786361, 9268738996, 9346977135, 9424500611, 9501309238, 9577402809,
  9652781095, 9727443845, 9801390783, 9874621609, 9947135997, 10018933595, 10090014023, 10160376874, 10230021709, 10298948061,
  10367155430, 10434643280, 10501411043, 10567458113, 10632783846, 10697387556, 10761268517, 10824425957, 10886859060, 10948566960,
  11009548740, 11069803429, 11129329999, 11188127360, 11246194359, 11303529773, 11360132307, 11416000586, 11471133150, 11525528449,
  11579184831, 11632100535, 11684273680, 11735702249, 11786384072, 11836316805, 11885497893, 11933929460, 11981613673, 12028552580,
  12074748067, 12120202068, 12164916478, 12208893876, 12252135480, 12294643117, 12336418576, 12377463609, 12417779931, 12457369219,
  12496233114, 12534373218, 12571791051, 12608488140, 12644465976, 12679726011, 12714269660, 12748098300, 12781213222, 12813615727,
  12845307077, 12876288496, 12906561170, 12936126196, 12964984682, 12993137698, 13020586273, 13047331397, 13073374021, 13098715055,
  13123355370, 13147295742, 13170536961, 13193079776, 13214924894, 13236072981, 13256524661, 13276281191, 13295344343, 13313714483,
  13331392046, 13348377309, 13364670503, 13380271934, 13395181743, 13409400025, 13422927561, 13435764346, 13447910328, 13459365407,
  13470129435, 13480202214, 13489583496, 13498273115, 13506270720, 13513575907, 13520188220, 13526107288, 13531332544, 13535863366,
  13539699220, 13542839367, 13545283454, 13547030770, 13548080391, 13548431331, 13548082541, 13547032907, 13545281409, 13542826796,
  13539667749, 13535802877, 13531230716, 13525949902, 13519958817, 13513255767, 13505838974, 13497706845, 13488857573, 13479288861,
  13468998743, 13457985064, 13446245400, 13433777544, 13420578844, 13406646942, 13391978923, 13376572060, 13360423425, 13343529951,
  13325888473, 13307495665, 13288348029, 13268441948, 13247773653, 13226339214, 13204134550, 13181155361, 13157397351, 13132855830,
  13107525900, 13081402441, 13054480101, 13026753273, 12998216086, 12968862381, 12938685697, 12907679242, 12875835958, 12843148288,
  12809608259, 12775207443, 12739936911, 12703787182, 12666748168, 12628809100, 12589958481, 12550183893, 12509471930, 12467808041,
  12425176329, 12381559309, 12336937537, 12291289172, 12244589303, 12196808232, 12148551513, 12099827068, 12050621518, 12000915878,
  11950718091, 11900025275, 11848928126, 11797252343, 11745078212, 11692402722, 11639222819, 11585535409, 11531337353, 11476625470,
  11421396533, 11365641367, 11309362560, 11252556744, 11195220501, 11137350365, 11078942815, 11019988090, 10960488762, 10900441149,
  10839841526, 10778686085, 10716964504, 10654679342, 10591826635, 10528402327, 10464402310, 10399822409, 10334658381, 10268905909,
  10202553678, 10135604163, 10068052826, 9999895047, 9931126126, 9861741282, 9791823421, 9721440921, 9650412443, 9578747600,
  9506426113, 9433442482, 9359806494, 9285497061, 9210508389, 9134929596, 9058659488, 8981691885, 8904020511, 8825638928,
  8746540582, 8666718794, 8586183862, 8504911624, 8422894958, 8340126548, 8256616948, 8172340479, 8087289351, 8001474271,
  7914868302, 7827520637, 7739384417, 7650431387, 7560652541, 7470038601, 7378580071, 7286288061, 7193131658, 7099100584,
  7004184296, 6908371915, 6811674752, 6714058792, 6615512180, 6516022727, 6415612175, 6314251374, 6211874941, 6108523424,
  6004170351, 5898778606, 5792374050, 5684896522, 5576381446, 5466754426, 5356036664, 5244199367, 5131221714, 5017087795,
  4901773336, 4785252860, 4667507469, 4548513529, 4428246541, 4306682779, 4183789934, 4059563968, 3933949551, 3806914855,
  3678426320, 3548448213, 3416942339, 3283868919, 3149184397, 3012843348, 2874796432, 2735002205, 2593388802, 2449894424,
  2304452044, 2156988139, 2007422020, 1855665261, 1701619302, 1545178581, 1386212004, 1224578607, 1060116286, 892635457,
  721913598, 547679049, 369600031, 187256079, 0]

private def c172_m0 : List Nat :=
[0, 115749631, 230909730, 345480045, 459460310, 572850245, 685649553, 797857922, 909475025, 1020500516,
  1130934032, 1240775193, 1350023599, 1458678832, 1566740454, 1674208006, 1781081007, 1887358955, 1993041325, 2098127566,
  2202617103, 2306509335, 2409803633, 2512499340, 2614595768, 2716092199, 2816987883, 2917282033, 3016973828, 3116062406,
  3214546866, 3312426263, 3409699606, 3506365855, 3602423917, 3697872641, 3792710816, 3886937162, 3980550325, 4073548868,
  4165931262, 4257695871, 4348840930, 4439367806, 4529277848, 4618572388, 4707252740, 4795320558, 4882777645, 4969625243,
  5055864579, 5141496836, 5226523204, 5310944855, 5394762945, 5477978610, 5560592945, 5642607051, 5724022012, 5804838893,
  5885058744, 5964682568, 6043711325, 6122146010, 6199987654, 6277237161, 6353895392, 6429963297, 6505441782, 6580331761,
  6654634270, 6728350131, 6801480119, 6874025019, 6945985656, 7017362777, 7088157112, 7158369372, 7228000250, 7297050420,
  7365520566, 7433411355, 7500723403, 7567457309, 7633613682, 7699193112, 7764196233, 7828623596, 7892475639, 7955752843,
  8018455671, 8080585109, 8142141125, 8203124153, 8263534607, 8323372882, 8382639351, 8441334368, 8499458266, 8557011357,
  8613993898, 8670406159, 8726248390, 8781520819, 8836223652, 8890357074, 8943921213, 8996916209, 9049342181, 9101199226,
  9152487417, 9203206768, 9253357307, 9302939039, 9351951945, 9400395983, 9448271085, 9495577162, 9542314097, 9588481710,
  9634079836, 9679108284, 9723566837, 9767455254, 9810773265, 9853521084, 9895699323, 9937307534, 9978345329, 10018812203,
  10058707624, 10098031118, 10136782091, 10174959920, 10212564503, 10249595151, 10286051142, 10321931722, 10357236104, 10391963468,
  10426112959, 10459683787, 10492675026, 10525085714, 10556914852, 10588161509, 10618824609, 10648903037, 10678395747, 10707301543,
  10735619520, 10763348508, 10790487178, 10817034156, 10842988024, 10868347315, 10893110636, 10917276421, 10940843056, 10963808872,
  10986172148, 11007931238, 11029084309, 11049629468, 11069564763, 11088888379, 11107598343, 11125692312, 11143168193, 11160023751,
  11176256548, 11191864311, 11206844429, 11221194513, 11234911755, 11247993487, 11260436888, 11272239032, 11283396918, 11293907421,
  11303767286, 11312973166, 11321521597, 11329408992, 11336631646, 11343185688, 11349067246, 11354272148, 11358796061, 11362634481,
  11365782724, 11368235909, 11369988951, 11371036543, 11371373143, 11370992953, 11369889968, 11368057799, 11365489734, 11362178709,
  11358117273, 11353297547, 11347711183, 11341349306, 11334202477, 11326260547, 11317512602, 11307946845, 11297550440, 11286309323,
  11274207921, 11261228800, 11247352142, 11232554106, 11217371706, 11201803236, 11185846965, 11169501153, 11152825639, 11135847669,
  11118472822, 11100699295, 11082520999, 11063940359, 11044955516, 11025564590, 11005765680, 10985552479, 10964927438, 10943888596,
  10922433972, 10900561564, 10878264826, 10855537129, 10832385515, 10808817111, 10784811306, 10760361241, 10735483463, 10710171081,
  10684426634, 10658271811, 10631670837, 10604616568, 10577111496, 10549163048, 10520759019, 10491896979, 10462574460, 10432788984,
  10402538031, 10371824156, 10340644809, 10308992237, 10276863784, 10244262038, 10211184310, 10177638521, 10143611289, 10109083626,
  10074063471, 10038547941, 10002627729, 9966128531, 9929130630, 9891631011, 9853626619, 9815114355, 9776091078, 9736553603,
  9696498701, 9655917193, 9614811664, 9573178742, 9531015006, 9488316986, 9445081158, 9401297756, 9356969350, 9312092254,
  9266662739, 9220676992, 9174124688, 9127008382, 9079324105, 9031067797, 8982235346, 8932822573, 8882825229, 8832238994,
  8781052549, 8729268362, 8676881890, 8623888509, 8570283514, 8516062118, 8461307222, 8406087199, 8350220705, 8293717346,
  8236556837, 8178733672, 8120257633, 8061107624, 8001277846, 7940857409, 7879745114, 7817934773, 7755420103, 7692194659,
  7628251878, 7563585075, 7498204539, 7432086100, 7365222627, 7297606796, 7229249153, 7160124009, 7090223564, 7019558517,
  6948101920, 6875902955, 6802914753, 6729109047, 6654476820, 6579008783, 6502695428, 6425547852, 6347535131, 6268646970,
  6188872814, 6108201769, 6026645131, 5944168870, 5860761114, 5776409657, 5691136224, 5604911646, 5517670522, 5429453380,
  5340233727, 5249974426, 5158701314, 5066354207, 4972968504, 4878469783, 4782879218, 4686167988, 4588315240, 4489305031,
  4389113054, 4287713796, 4185088321, 4081212954, 3976063153, 3869615146, 3761836573, 3652723345, 3542220075, 3430294872,
  3316914112, 3202041989, 3085640231, 2967668972, 2848084565, 2726841482, 2603890272, 2479189362, 2352666748, 2224260474,
  2093903332, 1961521596, 1827034340, 1690352863, 1551378278, 1410004635, 1266100361, 1119523894, 970112365, 817675164,
  661988339, 502778080, 339709027, 172353552, 0]

private def c172_out : List Nat :=
[0, 115749614, 230909696, 345479994, 459460242, 572850160, 685649451, 797857804, 909474890, 1020500365,
  1130933865, 1240775010, 1350023401, 1458678619, 1566740226, 1674207763, 1781080749, 1887358683, 1993041038, 2098127265,
  2202616788, 2306509006, 2409803290, 2512498983, 2614595397, 2716091815, 2816987485, 2917281622, 3016973403, 3116061968,
  3214546415, 3312425799, 3409699129, 3506365365, 3602423414, 3697872126, 3792710289, 3886936623, 3980549774, 4073548306,
  4165930689, 4257695287, 4348840335, 4439367200, 4529277231, 4618571761, 4707252103, 4795319911, 4882776987, 4969624575,
  5055863901, 5141496148, 5226522506, 5310944148, 5394762228, 5477977884, 5560592210, 5642606307, 5724021259, 5804838132,
  5885057974, 5964681790, 6043710539, 6122145216, 6199986852, 6277236351, 6353894574, 6429962471, 6505440948, 6580330920,
  6654633422, 6728349276, 6801479257, 6874024151, 6945984781, 7017361896, 7088156225, 7158368479, 7227999351, 7297049515,
  7365519655, 7433410438, 7500722480, 7567456380, 7633612747, 7699192172, 7764195288, 7828622646, 7892474684, 7955751884,
  8018454707, 8080584140, 8142140151, 8203123174, 8263533624, 8323371895, 8382638360, 8441333373, 8499457267, 8557010354,
  8613992891, 8670405149, 8726247377, 8781519803, 8836222633, 8890356052, 8943920187, 8996915180, 9049341149, 9101198191,
  9152486379, 9203205727, 9253356263, 9302937992, 9351950896, 9400394931, 9448270031, 9495576106, 9542313039, 9588480650,
  9634078774, 9679107220, 9723565772, 9767454187, 9810772196, 9853520014, 9895698252, 9937306462, 9978344256, 10018811130,
  10058706550, 10098030043, 10136781016, 10174958845, 10212563428, 10249594076, 10286050067, 10321930647, 10357235029, 10391962393,
  10426111884, 10459682712, 10492673951, 10525084639, 10556913778, 10588160436, 10618823537, 10648901966, 10678394677, 10707300474,
  10735618452, 10763347441, 10790486112, 10817033092, 10842986961, 10868346253, 10893109575, 10917275362, 10940841998, 10963807816,
  10986171094, 11007930186, 11029083259, 11049628420, 11069563717, 11088887335, 11107597301, 11125691272, 11143167155, 11160022715,
  11176255515, 11191863280, 11206843401, 11221193488, 11234910733, 11247992468, 11260435871, 11272238018, 11283395907, 11293906413,
  11303766281, 11312972164, 11321520598, 11329407996, 11336630653, 11343184698, 11349066259, 11354271164, 11358795080, 11362633504,
  11365781750, 11368234938, 11369987984, 11371035580, 11371372184, 11370991998, 11369889017, 11368056852, 11365488791, 11362177771,
  11358116339, 11353296618, 11347710259, 11341348387, 11334201563, 11326259637, 11317511696, 11307945944, 11297549544, 11286308432,
  11274207035, 11261227919, 11247351266, 11232553235, 11217370840, 11201802375, 11185846109, 11169500302, 11152824793, 11135846828,
  11118471986, 11100698464, 11082520173, 11063939538, 11044954700, 11025563779, 11005764874, 10985551678, 10964926642, 10943887805,
  10922433186, 10900560783, 10878264050, 10855536358, 10832384749, 10808816350, 10784810550, 10760360490, 10735482717, 10710170340,
  10684425898, 10658271080, 10631670111, 10604615847, 10577110780, 10549162337, 10520758313, 10491896278, 10462573764, 10432788293,
  10402537345, 10371823475, 10340644133, 10308991566, 10276863118, 10244261377, 10211183655, 10177637871, 10143610644, 10109082986,
  10074062837, 10038547312, 10002627105, 9966127912, 9929130016, 9891630402, 9853626015, 9815113756, 9776090484, 9736553014,
  9696498117, 9655916614, 9614811090, 9573178173, 9531014442, 9488316427, 9445080604, 9401297207, 9356968806, 9312091715,
  9266662205, 9220676463, 9174124164, 9127007863, 9079323591, 9031067289, 8982234844, 8932822076, 8882824737, 8832238507,
  8781052067, 8729267885, 8676881418, 8623888042, 8570283052, 8516061661, 8461306770, 8406086752, 8350220263, 8293716909,
  8236556405, 8178733246, 8120257212, 8061107209, 8001277436, 7940857005, 7879744715, 7817934379, 7755419714, 7692194275,
  7628251499, 7563584701, 7498204170, 7432085736, 7365222269, 7297606444, 7229248806, 7160123667, 7090223227, 7019558185,
  6948101593, 6875902633, 6802914436, 6729108735, 6654476514, 6579008483, 6502695133, 6425547562, 6347534846, 6268646690,
  6188872539, 6108201499, 6026644866, 5944168610, 5860760859, 5776409407, 5691135979, 5604911407, 5517670288, 5429453151,
  5340233503, 5249974207, 5158701100, 5066353998, 4972968300, 4878469584, 4782879024, 4686167799, 4588315056, 4489304852,
  4389112881, 4287713628, 4185088158, 4081212797, 3976063001, 3869614999, 3761836432, 3652723209, 3542219944, 3430294746,
  3316913991, 3202041873, 3085640120, 2967668866, 2848084464, 2726841386, 2603890181, 2479189276, 2352666667, 2224260398,
  2093903261, 1961521530, 1827034279, 1690352807, 1551378227, 1410004589, 1266100320, 1119523858, 970112334, 817675138,
  661988318, 502778064, 339709016, 172353546, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 384 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 254 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 71828361 72385170 1000000 tailC_130_1024 254 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 147649087327 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    147649087327 * 556809 ^ 40 ≤ 10 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 10 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 384, (runPrimalTours 384 130 1024 40 (gsInitList180 384)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 384) (b := 130) (epsP := 1024) (s_sub_b := 254) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 71828361) (bp := 72385170) (p := 556809) (q := 1000000)
    (D := 1000000000) (A := 147649087327) (B := 10) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 384 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 212) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 384 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 212) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 384 172 44000 16 u130 = c172_out := by
  have ha0 : runPrimalTours 384 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 384 172 44000 16 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 384 172 44000 t u130) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 384 172 44000 14 2 u130).trans
        ((congrArg (runPrimalTours 384 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 384 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 384 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 115749612 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 384 W14_D_FIN W14_EPS_172 (runCone 384 w14OuterCone c172_out) = 115749612 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 115749612 D24 (31488552 * 31488552) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 384 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 384 384 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 384 384 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 384, (gsSchedUQ24_180 384 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 384 w14OuterStages = (runPrimalTours 384 172 W14_EPS_172 16 (runPrimalTours 384 130 W14_EPS_PRE 40 (gsInitList180 384))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 384 w14OuterStages = (runPrimalTours 384 172 44000 16 (runPrimalTours 384 130 1024 40 (gsInitList180 384))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 384 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 384) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 384) (le_refl 384)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 384) (le_refl 384)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 115749612 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 384 W14_D_FIN W14_EPS_172
            (runCone 384 w14OuterCone (gsSchedUQ24_180 384 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 384 W14_D_FIN W14_EPS_172 (runCone 384 w14OuterCone c172_out) := hmono_n
      _ = 115749612 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((115749612 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((31488552 * 31488552 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
