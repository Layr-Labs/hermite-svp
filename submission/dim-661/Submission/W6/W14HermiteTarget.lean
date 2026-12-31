import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 661` Hermite Multiplier (`gamma = 3503196 / 10000 = 350.319600`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x8 -> 171x3 -> 172x16` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `196590095` (`gamma_exact = 350.318027 <= 350.319600`).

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
def W14_GAMMA_NUM : Nat := 3503196
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 8 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 16 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨343, 172, W14_EPS_172⟩
  , ⟨172, 172, W14_EPS_172⟩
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
[0, 1667086080, 3329120384, 4986102912, 6638033664, 8284912640, 9926739840, 11563515264, 13195238912, 14821910784,
  16443530880, 18060099200, 19671615744, 21278080512, 22879493504, 24475854720, 26067164160, 27653421824, 29234627712, 30810781824,
  32381884160, 33947934720, 35508933504, 37064880512, 38615775744, 40161619200, 41702410880, 43238150784, 44768838912, 46294475264,
  47815059840, 49330592640, 50841073664, 52346502912, 53846880384, 55342206080, 56832480000, 58317702144, 59797872512, 61272991104,
  62743057920, 64208072960, 65668036224, 67122947712, 68572807424, 70017615360, 71457371520, 72892075904, 74321728512, 75746329344,
  77165878400, 78580375680, 79989821184, 81394214912, 82793556864, 84187847040, 85577085440, 86961272064, 88340406912, 89714489984,
  91083521280, 92447500800, 93806428544, 95160304512, 96509128704, 97852901120, 99191621760, 100525290624, 101853907712, 103177473024,
  104495986560, 105809448320, 107117858304, 108421216512, 109719522944, 111012777600, 112300980480, 113584131584, 114862230912, 116135278464,
  117403274240, 118666218240, 119924110464, 121176950912, 122424739584, 123667476480, 124905161600, 126137794944, 127365376512, 128587906304,
  129805384320, 131017810560, 132225185024, 133427507712, 134624778624, 135816997760, 137004165120, 138186280704, 139363344512, 140535356544,
  141702316800, 142864225280, 144021081984, 145172886912, 146319640064, 147461341440, 148597991040, 149729588864, 150856134912, 151977629184,
  153094071680, 154205462400, 155311801344, 156413088512, 157509323904, 158600507520, 159686639360, 160767719424, 161843747712, 162914724224,
  163980648960, 165041521920, 166097343104, 167148112512, 168193830144, 169234496000, 170270110080, 171300672384, 172326182912, 173346641664,
  174362048640, 175372403840, 176377707264, 177377958912, 178373158784, 179363306880, 180348403200, 181328447744, 182303440512, 183273381504,
  184238270720, 185198108160, 186152893824, 187102627712, 188047309824, 188986940160, 189921518720, 190851045504, 191775520512, 192694943744,
  193609315200, 194518634880, 195422902784, 196322118912, 197216283264, 198105395840, 198989456640, 199868465664, 200742422912, 201611328384,
  202475182080, 203333984000, 204187734144, 205036432512, 205880079104, 206718673920, 207552216960, 208380708224, 209204147712, 210022535424,
  210835871360, 211644155520, 212447387904, 213245568512, 214038697344, 214826774400, 215609799680, 216387773184, 217160694912, 217928564864,
  218691383040, 219449149440, 220201864064, 220949526912, 221692137984, 222429697280, 223162204800, 223889660544, 224612064512, 225329416704,
  226041717120, 226748965760, 227451162624, 228148307712, 228840401024, 229527442560, 230209432320, 230886370304, 231558256512, 232225090944,
  232886873600, 233543604480, 234195283584, 234841910912, 235483486464, 236120010240, 236751482240, 237377902464, 237999270912, 238615587584,
  239226852480, 239833065600, 240434226944, 241030336512, 241621394304, 242207400320, 242788354560, 243364257024, 243935107712, 244500906624,
  245061653760, 245617349120, 246167992704, 246713584512, 247254124544, 247789612800, 248320049280, 248845433984, 249365766912, 249881048064,
  250391277440, 250896455040, 251396580864, 251891654912, 252381677184, 252866647680, 253346566400, 253821433344, 254291248512, 254756011904,
  255215723520, 255670383360, 256119991424, 256564547712, 257004052224, 257438504960, 257867905920, 258292255104, 258711552512, 259125798144,
  259534992000, 259939134080, 260338224384, 260732262912, 261121249664, 261505184640, 261884067840, 262257899264, 262626678912, 262990406784,
  263349082880, 263702707200, 264051279744, 264394800512, 264733269504, 265066686720, 265395052160, 265718365824, 266036627712, 266349837824,
  266657996160, 266961102720, 267259157504, 267552160512, 267840111744, 268123011200, 268400858880, 268673654784, 268941398912, 269204091264,
  269461731840, 269714320640, 269961857664, 270204342912, 270441776384, 270674158080, 270901488000, 271123766144, 271340992512, 271553167104,
  271760289920, 271962360960, 272159380224, 272351347712, 272538263424, 272720127360, 272896939520, 273068699904, 273235408512, 273397065344,
  273553670400, 273705223680, 273851725184, 273993174912, 274129572864, 274260919040, 274387213440, 274508456064, 274624646912, 274735785984,
  274841873280, 274942908800, 275038892544, 275129824512, 275215704704, 275296533120, 275372309760, 275443034624, 275508707712, 275569329024,
  275624898560, 275675416320, 275720882304, 275761296512, 275796658944, 275826969600, 275852228480, 275872435584, 275887590912, 275897694464,
  275902746240, 275902746240, 275897694464, 275887590912, 275872435584, 275852228480, 275826969600, 275796658944, 275761296512, 275720882304,
  275675416320, 275624898560, 275569329024, 275508707712, 275443034624, 275372309760, 275296533120, 275215704704, 275129824512, 275038892544,
  274942908800, 274841873280, 274735785984, 274624646912, 274508456064, 274387213440, 274260919040, 274129572864, 273993174912, 273851725184,
  273705223680, 273553670400, 273397065344, 273235408512, 273068699904, 272896939520, 272720127360, 272538263424, 272351347712, 272159380224,
  271962360960, 271760289920, 271553167104, 271340992512, 271123766144, 270901488000, 270674158080, 270441776384, 270204342912, 269961857664,
  269714320640, 269461731840, 269204091264, 268941398912, 268673654784, 268400858880, 268123011200, 267840111744, 267552160512, 267259157504,
  266961102720, 266657996160, 266349837824, 266036627712, 265718365824, 265395052160, 265066686720, 264733269504, 264394800512, 264051279744,
  263702707200, 263349082880, 262990406784, 262626678912, 262257899264, 261884067840, 261505184640, 261121249664, 260732262912, 260338224384,
  259939134080, 259534992000, 259125798144, 258711552512, 258292255104, 257867905920, 257438504960, 257004052224, 256564547712, 256119991424,
  255670383360, 255215723520, 254756011904, 254291248512, 253821433344, 253346566400, 252866647680, 252381677184, 251891654912, 251396580864,
  250896455040, 250391277440, 249881048064, 249365766912, 248845433984, 248320049280, 247789612800, 247254124544, 246713584512, 246167992704,
  245617349120, 245061653760, 244500906624, 243935107712, 243364257024, 242788354560, 242207400320, 241621394304, 241030336512, 240434226944,
  239833065600, 239226852480, 238615587584, 237999270912, 237377902464, 236751482240, 236120010240, 235483486464, 234841910912, 234195283584,
  233543604480, 232886873600, 232225090944, 231558256512, 230886370304, 230209432320, 229527442560, 228840401024, 228148307712, 227451162624,
  226748965760, 226041717120, 225329416704, 224612064512, 223889660544, 223162204800, 222429697280, 221692137984, 220949526912, 220201864064,
  219449149440, 218691383040, 217928564864, 217160694912, 216387773184, 215609799680, 214826774400, 214038697344, 213245568512, 212447387904,
  211644155520, 210835871360, 210022535424, 209204147712, 208380708224, 207552216960, 206718673920, 205880079104, 205036432512, 204187734144,
  203333984000, 202475182080, 201611328384, 200742422912, 199868465664, 198989456640, 198105395840, 197216283264, 196322118912, 195422902784,
  194518634880, 193609315200, 192694943744, 191775520512, 190851045504, 189921518720, 188986940160, 188047309824, 187102627712, 186152893824,
  185198108160, 184238270720, 183273381504, 182303440512, 181328447744, 180348403200, 179363306880, 178373158784, 177377958912, 176377707264,
  175372403840, 174362048640, 173346641664, 172326182912, 171300672384, 170270110080, 169234496000, 168193830144, 167148112512, 166097343104,
  165041521920, 163980648960, 162914724224, 161843747712, 160767719424, 159686639360, 158600507520, 157509323904, 156413088512, 155311801344,
  154205462400, 153094071680, 151977629184, 150856134912, 149729588864, 148597991040, 147461341440, 146319640064, 145172886912, 144021081984,
  142864225280, 141702316800, 140535356544, 139363344512, 138186280704, 137004165120, 135816997760, 134624778624, 133427507712, 132225185024,
  131017810560, 129805384320, 128587906304, 127365376512, 126137794944, 124905161600, 123667476480, 122424739584, 121176950912, 119924110464,
  118666218240, 117403274240, 116135278464, 114862230912, 113584131584, 112300980480, 111012777600, 109719522944, 108421216512, 107117858304,
  105809448320, 104495986560, 103177473024, 101853907712, 100525290624, 99191621760, 97852901120, 96509128704, 95160304512, 93806428544,
  92447500800, 91083521280, 89714489984, 88340406912, 86961272064, 85577085440, 84187847040, 82793556864, 81394214912, 79989821184,
  78580375680, 77165878400, 75746329344, 74321728512, 72892075904, 71457371520, 70017615360, 68572807424, 67122947712, 65668036224,
  64208072960, 62743057920, 61272991104, 59797872512, 58317702144, 56832480000, 55342206080, 53846880384, 52346502912, 50841073664,
  49330592640, 47815059840, 46294475264, 44768838912, 43238150784, 41702410880, 40161619200, 38615775744, 37064880512, 35508933504,
  33947934720, 32381884160, 30810781824, 29234627712, 27653421824, 26067164160, 24475854720, 22879493504, 21278080512, 19671615744,
  18060099200, 16443530880, 14821910784, 13195238912, 11563515264, 9926739840, 8284912640, 6638033664, 4986102912, 3329120384,
  1667086080, 0]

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

private def tailC_170_44000 : List Nat :=
[50416069, 50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283,
  49640045, 49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834, 48739360,
  48647499, 48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652, 47704974,
  47602348, 47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646, 46566144,
  46451052, 46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553, 45366797,
  45243136, 45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610, 44081117,
  43947570, 43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092, 42682142,
  42536933, 42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552, 41163010,
  41003976, 40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523, 39690069,
  39595536, 39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290, 37813796,
  37601635, 37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725, 35681036,
  35439910, 35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760, 33144574,
  32863765, 32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114, 30183911,
  29825491, 29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643, 26502229,
  26087431, 25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115, 21733163,
  21161145, 20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384, 14693857,
  13764184, 12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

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
[0, 238299559, 475879627, 712740206, 948881296, 1184302900, 1419005019, 1652987654, 1886250807, 2118794480,
  2350618674, 2581723390, 2812108630, 3041774395, 3270720686, 3498947505, 3726454852, 3953242728, 4179311134, 4404660071,
  4629289539, 4853199538, 5076390069, 5298861132, 5520612727, 5741644853, 5961957510, 6181550697, 6400424414, 6618578660,
  6836013433, 7052728733, 7268724557, 7484000905, 7698557774, 7912395163, 8125513069, 8337911491, 8549590426, 8760549872,
  8970789826, 9180310285, 9389111247, 9597192709, 9804554668, 10011197121, 10217120064, 10422323495, 10626807411, 10830571808,
  11033616683, 11235942032, 11437547853, 11638434142, 11838600896, 12038048111, 12236775785, 12434783914, 12632072495, 12828641525,
  13024491001, 13219620920, 13414031279, 13607722076, 13800693308, 13992944973, 14184477068, 14375289592, 14565382542, 14754755916,
  14943409713, 15131343932, 15318558571, 15505053630, 15690829107, 15875885002, 16060221315, 16243838045, 16426735193, 16608912759,
  16790370744, 16971109148, 17151127973, 17330427220, 17509006891, 17686866988, 17864007513, 18040428469, 18216129859, 18391111685,
  18565373952, 18738916662, 18911739820, 19083843430, 19255227496, 19425892024, 19595837018, 19765062483, 19933568425, 20101354850,
  20268421764, 20434769173, 20600397084, 20765305504, 20929494439, 21092963896, 21255713883, 21417744407, 21579055476, 21739647097,
  21899519278, 22058672028, 22217105354, 22374819264, 22531813766, 22688088869, 22843644580, 22998480908, 23152597860, 23305995444,
  23458673669, 23610632541, 23761872068, 23912392257, 24062193115, 24211274649, 24359636865, 24507279769, 24654203366, 24800407661,
  24945892658, 25090658361, 25234704773, 25378031897, 25520639734, 25662528285, 25803697551, 25944147530, 26083878220, 26222889617,
  26361181718, 26498754517, 26635608006, 26771742177, 26907157019, 27041852521, 27175828669, 27309085448, 27441622841, 27573440831,
  27704539399, 27834918526, 27964578191, 28093518374, 28221739053, 28349240206, 28476021811, 28602083846, 28727426288, 28852049115,
  28975952305, 29099135835, 29221599683, 29343343828, 29464368249, 29584672925, 29704257836, 29823122962, 29941268286, 30058693789,
  30175399454, 30291385266, 30406651209, 30521197269, 30635023434, 30748129691, 30860516030, 30972182441, 31083128916, 31193355448,
  31302862031, 31411648661, 31519715335, 31627062051, 31733688809, 31839595609, 31944782455, 32049249350, 32152996300, 32256023312,
  32358330395, 32459917559, 32560784816, 32660932179, 32760359663, 32859067283, 32957055058, 33054323006, 33150871148, 33246699506,
  33341808103, 33436196963, 33529866113, 33622815579, 33715045390, 33806555575, 33897346165, 33987417192, 34076768688, 34165400686,
  34253313221, 34340506328, 34426980044, 34512734405, 34597769449, 34682085214, 34765681738, 34848559061, 34930717221, 35012156259,
  35092876214, 35172877126, 35252159035, 35330721981, 35408566004, 35485691143, 35562097437, 35637784924, 35712753642, 35787003628,
  35860534919, 35933347549, 36005441553, 36076816963, 36147473812, 36217412129, 36286631942, 36355133278, 36422916162, 36489980616,
  36556326660, 36621954311, 36686863585, 36751054494, 36814527047, 36877281251, 36939317107, 37000634615, 37061233770, 37121114563,
  37180276980, 37238721004, 37296446612, 37353453777, 37409742465, 37465312637, 37520164249, 37574297250, 37627711582, 37680407180,
  37732383971, 37783641876, 37834180807, 37884000666, 37933101348, 37981482736, 38029144704, 38076087115, 38122309820, 38167812657,
  38212595452, 38256658016, 38300000146, 38342621621, 38384522202, 38425701669, 38466159821, 38505896473, 38544911456, 38583204618,
  38620775822, 38657624952, 38693751903, 38729156584, 38763838919, 38797798846, 38831036316, 38863551294, 38895343758, 38926413698,
  38956761115, 38986386024, 39015288450, 39043468428, 39070926005, 39097661238, 39123674194, 39148964948, 39173533585, 39197380199,
  39220504893, 39242907775, 39264588964, 39285548584, 39305786767, 39325303651, 39344099381, 39362174108, 39379527987, 39396161179,
  39412073850, 39427266170, 39441738313, 39455490458, 39468522786, 39480835486, 39492428761, 39503302813, 39513457848, 39522894071,
  39531611688, 39539610905, 39546891928, 39553454963, 39559300219, 39564427904, 39568838224, 39572531382, 39575507579, 39577767013,
  39579309878, 39580136366, 39580246665, 39579640957, 39578319420, 39576282228, 39573529549, 39570061545, 39565878372, 39560980180,
  39555367115, 39549039316, 39541996915, 39534240034, 39525768786, 39516583275, 39506683597, 39496069836, 39484742067, 39472700353,
  39459944745, 39446475283, 39432291995, 39417394895, 39401783984, 39385459250, 39368420668, 39350668194, 39332201771, 39313021324,
  39293126762, 39272517976, 39251194839, 39229157206, 39206404910, 39182937765, 39158755564, 39133858078, 39108245056, 39081916222,
  39054871275, 39027109891, 38998631717, 38969436373, 38939523452, 38908892515, 38877543095, 38845474691, 38812686769, 38779178760,
  38744950058, 38710000019, 38674327957, 38637933146, 38600814814, 38562972145, 38524404273, 38485110281, 38445089198, 38404339996,
  38362861585, 38320652812, 38277712454, 38234039216, 38189631723, 38144488515, 38098608042, 38051988652, 38004628584, 37956525957,
  37907678754, 37858084805, 37807741766, 37756647082, 37704802877, 37652211318, 37598874453, 37544794168, 37489972397, 37434411035,
  37378112661, 37321078493, 37263310358, 37204810045, 37145579306, 37085619856, 37024933372, 36963521495, 36901385827, 36838527887,
  36774949204, 36710651268, 36645635531, 36579903408, 36513456276, 36446295426, 36378422159, 36309837737, 36240543384, 36170540286,
  36099829540, 36028412254, 35956289498, 35883462301, 35809931653, 35735698505, 35660763767, 35585128310, 35508792910, 35431758357,
  35354025400, 35275594746, 35196467061, 35116642969, 35036123726, 34954911106, 34873005474, 34790407265, 34707116756, 34623134178,
  34538459837, 34453093874, 34367036384, 34280288148, 34192849161, 34104719371, 34015898678, 33926386934, 33836183941, 33745289451,
  33653703298, 33561425130, 33468454545, 33374791086, 33280434382, 33185383866, 33089638916, 32993198998, 32896063373, 32798231688,
  32699703232, 32600477081, 32500552249, 32399927687, 32298602281, 32196575011, 32093844626, 31990409807, 31886269163, 31781421230,
  31675864643, 31569597786, 31462618963, 31354926399, 31246518498, 31137393454, 31027548970, 30916983080, 30805693629, 30693678192,
  30580934564, 30467460092, 30353252417, 30238308626, 30122625991, 30006201583, 29889032337, 29771115087, 29652446507, 29533023099,
  29412841246, 29291897179, 29170186968, 29047706532, 28924451571, 28800417789, 28675600496, 28549994794, 28423595564, 28296397452,
  28168394852, 28039581893, 27909952416, 27779499960, 27648217733, 27516098677, 27383135235, 27249319434, 27114642845, 26979096540,
  26842671039, 26705356253, 26567141413, 26428015022, 26287964662, 26146976927, 26005037266, 25862129782, 25718236990, 25573339447,
  25427415310, 25280439669, 25132382826, 24983850334, 24834850117, 24685368795, 24535387383, 24384913823, 24233945235, 24082572313,
  23930620758, 23778170855, 23625219593, 23471763918, 23317800736, 23163326908, 23008339253, 22852834544, 22696803607, 22540249028,
  22383167440, 22225555425, 22067409517, 21908726195, 21749495698, 21589720598, 21429397213, 21268521818, 21107090605, 20945093252,
  20782532318, 20619403839, 20455703759, 20291427970, 20126572297, 19961132496, 19795104252, 19628476250, 19461250963, 19293423853,
  19124990302, 18955945609, 18786284993, 18616091360, 18445433088, 18274128838, 18102188223, 17929590964, 17756331561, 17582419801,
  17407834596, 17232570152, 17056715587, 16880169707, 16702926332, 16524979186, 16346321832, 16166947714, 15986850154, 15806039450,
  15624491440, 15442199002, 15259154820, 15075369448, 14890817207, 14705490306, 14519399454, 14332517713, 14144894276, 13956482284,
  13767253482, 13577198863, 13386309151, 13194574849, 13002007067, 12808574893, 12614268047, 12419075987, 12222987834, 12026014899,
  11828123167, 11629300783, 11429535558, 11228849234, 11027212660, 10824560455, 10620933166, 10416304320, 10210636803, 10003956475,
  9796203175, 9587412327, 9377509535, 9166516001, 8954402933, 8741149508, 8526739817, 8311149586, 8094353337, 7876332174,
  7657062462, 7436519702, 7214680168, 6991511551, 6767009813, 6541119624, 6313809155, 6085044848, 5854790969, 5623009323,
  5389660131, 5154699837, 4918083016, 4679760329, 4439690329, 4197801154, 3954031004, 3708312851, 3460573174, 3210731283,
  2958698752, 2704377021, 2447660528, 2188418179, 1926509010, 1661770917, 1394014316, 1123016685, 848506364, 570151574,
  287531850, 0]

private def eVec130 : List Nat :=
[0, 6446485, 12879991, 19300390, 25707560, 32101377, 38481716, 44848455, 51201472, 57540645,
  63865853, 70176975, 76473892, 82756483, 89024631, 95278217, 101517123, 107741232, 113950427, 120144593,
  126323614, 132487375, 138635763, 144768663, 150885962, 156987548, 163073309, 169143133, 175196911, 181234532,
  187255885, 193260864, 199249358, 205221261, 211176465, 217114864, 223036351, 228940823, 234828172, 240698297,
  246551093, 252386457, 258204287, 264004482, 269786940, 275551561, 281298245, 287026893, 292737407, 298429688,
  304103639, 309759163, 315396166, 321014550, 326614221, 332195085, 337757049, 343300019, 348823904, 354328611,
  359814049, 365280129, 370726761, 376153855, 381561323, 386949077, 392317030, 397665096, 402993188, 408301221,
  413589111, 418856774, 424104127, 429331086, 434537570, 439723498, 444888788, 450033361, 455157137, 460260038,
  465341986, 470402902, 475442711, 480461336, 485458701, 490434732, 495389355, 500322495, 505234081, 510124040,
  514992301, 519838792, 524663443, 529466185, 534246949, 539005666, 543742269, 548456691, 553148866, 557818728,
  562466212, 567091253, 571693789, 576273755, 580831090, 585365732, 589877620, 594366693, 598832892, 603276158,
  607696432, 612093656, 616467773, 620818728, 625146463, 629450924, 633732056, 637989806, 642224120, 646434945,
  650622231, 654785924, 658925976, 663042335, 667134952, 671203779, 675248768, 679269872, 683267042, 687240234,
  691189402, 695114501, 699015487, 702892316, 706744945, 710573332, 714377436, 718157214, 721912628, 725643636,
  729350201, 733032283, 736689844, 740322847, 743931256, 747515034, 751074146, 754608558, 758118234, 761603142,
  765063249, 768498522, 771908930, 775294442, 778655027, 781990657, 785301301, 788586931, 791847520, 795083041,
  798293467, 801478772, 804638932, 807773922, 810883718, 813968297, 817027637, 820061715, 823070511, 826054004,
  829012175, 831945003, 834852472, 837734562, 840591256, 843422539, 846228394, 849008806, 851763760, 854493243,
  857197241, 859875742, 862528734, 865156205, 867758145, 870334544, 872885392, 875410681, 877910403, 880384550,
  882833116, 885256095, 887653480, 890025267, 892371452, 894692032, 896987003, 899256362, 901500110, 903718243,
  905910762, 908077666, 910218958, 912334637, 914424706, 916489168, 918528025, 920541282, 922528943, 924491013,
  926427497, 928338402, 930223734, 932083501, 933917710, 935726371, 937509491, 939267082, 940999153, 942705714,
  944386778, 946042355, 947672460, 949277103, 950856300, 952410064, 953938410, 955441353, 956918908, 958371092,
  959797922, 961199415, 962575589, 963926462, 965252054, 966552382, 967827468, 969077331, 970301993, 971501475,
  972675798, 973824985, 974949060, 976048044, 977121963, 978170840, 979194699, 980193567, 981167469, 982116431,
  983040479, 983939641, 984813944, 985663416, 986488085, 987287981, 988063131, 988813567, 989539318, 990240414,
  990916887, 991568767, 992196087, 992798879, 993377175, 993931009, 994460412, 994965420, 995446067, 995902386,
  996334413, 996742183, 997125732, 997485095, 997820309, 998131412, 998418440, 998681434, 998920433, 999135478,
  999326609, 999493869, 999637301, 999756949, 999852857, 999925069, 999973633, 999998594, 1000000000, 999977898,
  999932338, 999863367, 999771037, 999655397, 999516499, 999354394, 999169134, 998960773, 998729362, 998474958,
  998197613, 997897383, 997574323, 997228490, 996859939, 996468727, 996054913, 995618553, 995159707, 994678432,
  994174788, 993648835, 993100633, 992530242, 991937722, 991323135, 990686543, 990028007, 989347590, 988645353,
  987921361, 987175676, 986408362, 985619482, 984809102, 983977284, 983124095, 982249598, 981353860, 980436945,
  979498920, 978539850, 977559802, 976558842, 975537037, 974494453, 973431159, 972347220, 971242705, 970117682,
  968972217, 967806380, 966620237, 965413859, 964187313, 962940667, 961673991, 960387353, 959080823, 957754469,
  956408361, 955042568, 953657160, 952252206, 950827776, 949383939, 947920766, 946438326, 944936689, 943415926,
  941876106, 940317299, 938739576, 937143007, 935527662, 933893611, 932240925, 930569675, 928879929, 927171760,
  925445237, 923700431, 921937412, 920156250, 918357016, 916539780, 914704614, 912851586, 910980768, 909092229,
  907186040, 905262272, 903320994, 901362276, 899386190, 897392804, 895382189, 893354416, 891309553, 889247670,
  887168838, 885073126, 882960605, 880831342, 878685409, 876522874, 874343807, 872148277, 869936353, 867708104,
  865463600, 863202909, 860926100, 858633241, 856324457, 853999870, 851659601, 849303770, 846932499, 844545905,
  842144105, 839727219, 837295360, 834848645, 832387187, 829911101, 827420498, 824915491, 822396190, 819862704,
  817315144, 814753618, 812178232, 809589094, 806986309, 804369982, 801740218, 799097119, 796440789, 793771329,
  791088840, 788393422, 785685175, 782964198, 780230588, 777484443, 774725858, 771954931, 769171755, 766376425,
  763569034, 760749675, 757918441, 755075422, 752220709, 749354393, 746476562, 743587304, 740686709, 737774863,
  734851853, 731917764, 728972681, 726016690, 723049875, 720072317, 717084101, 714085308, 711076019, 708056316,
  705026278, 701985985, 698935515, 695874947, 692804359, 689723828, 686633430, 683533241, 680423336, 677303791,
  674174679, 671036074, 667888049, 664730676, 661564028, 658388175, 655203188, 652009139, 648806096, 645594128,
  642373305, 639143694, 635905363, 632658379, 629402808, 626138718, 622866172, 619585237, 616295977, 612998455,
  609692736, 606378882, 603056957, 599727021, 596389137, 593043366, 589689768, 586328404, 582959334, 579582616,
  576198310, 572806474, 569407166, 566000443, 562586363, 559164981, 555736355, 552300539, 548857590, 545407561,
  541950508, 538486485, 535015545, 531537741, 528053127, 524561754, 521063674, 517558940, 514047602, 510529711,
  507005317, 503474471, 499937222, 496393620, 492843713, 489287550, 485725178, 482156647, 478582002, 475001292,
  471414562, 467821859, 464223230, 460624601, 457025972, 453427343, 449828714, 446230085, 442631456, 439032827,
  435434198, 431835569, 428236940, 424638311, 421039682, 417441053, 413842424, 410243795, 406645166, 403046537,
  399447908, 395849279, 392250650, 388652021, 385053392, 381454763, 377856134, 374257505, 370658876, 367060247,
  363461618, 359862989, 356264360, 352665731, 349067102, 345468473, 341869844, 338271215, 334672586, 331073957,
  327475328, 323876699, 320278070, 316679440, 313080810, 309482180, 305883550, 302284920, 298686290, 295087660,
  291489030, 287890400, 284291770, 280693140, 277094510, 273495880, 269897250, 266298620, 262699990, 259101360,
  255502730, 251904100, 248305470, 244706840, 241108210, 237509580, 233910950, 230312320, 226713690, 223115060,
  219516430, 215917800, 212319170, 208720540, 205121910, 201523280, 197924650, 194326020, 190727390, 187128760,
  183530130, 179931500, 176332870, 172734240, 169135610, 165536980, 161938350, 158339720, 154741090, 151142460,
  147543830, 143945200, 140346570, 136747940, 133149310, 129550680, 125952050, 122353420, 118754790, 115156160,
  111557530, 107958900, 104360270, 100761640, 97163010, 93564380, 89965750, 86367120, 82768490, 79169860,
  75571230, 71972600, 68373970, 64775340, 61176710, 57578080, 53979450, 50380820, 46782190, 43183560,
  39584930, 35986300, 32387670, 28789040, 25190410, 21591780, 17993150, 14394520, 10795890, 7197260,
  3598630, 0]

private def u130 : List Nat :=
[0, 238299560, 475879628, 712740207, 948881297, 1184302902, 1419005021, 1652987656, 1886250809, 2118794483,
  2350618677, 2581723393, 2812108633, 3041774398, 3270720690, 3498947509, 3726454856, 3953242732, 4179311139, 4404660076,
  4629289544, 4853199543, 5076390074, 5298861138, 5520612733, 5741644859, 5961957516, 6181550704, 6400424421, 6618578667,
  6836013440, 7052728740, 7268724565, 7484000913, 7698557782, 7912395171, 8125513078, 8337911500, 8549590435, 8760549881,
  8970789835, 9180310295, 9389111257, 9597192719, 9804554678, 10011197131, 10217120075, 10422323506, 10626807422, 10830571819,
  11033616694, 11235942044, 11437547865, 11638434154, 11838600908, 12038048123, 12236775798, 12434783927, 12632072508, 12828641538,
  13024491014, 13219620934, 13414031293, 13607722090, 13800693322, 13992944987, 14184477083, 14375289607, 14565382557, 14754755931,
  14943409728, 15131343948, 15318558587, 15505053646, 15690829123, 15875885018, 16060221332, 16243838062, 16426735210, 16608912776,
  16790370761, 16971109165, 17151127991, 17330427238, 17509006909, 17686867006, 17864007531, 18040428488, 18216129878, 18391111704,
  18565373971, 18738916681, 18911739839, 19083843450, 19255227516, 19425892044, 19595837038, 19765062503, 19933568445, 20101354871,
  20268421785, 20434769194, 20600397105, 20765305525, 20929494460, 21092963918, 21255713905, 21417744429, 21579055498, 21739647119,
  21899519300, 22058672051, 22217105377, 22374819287, 22531813789, 22688088892, 22843644603, 22998480931, 23152597884, 23305995468,
  23458673693, 23610632565, 23761872092, 23912392281, 24062193140, 24211274674, 24359636890, 24507279794, 24654203391, 24800407686,
  24945892683, 25090658387, 25234704799, 25378031923, 25520639760, 25662528311, 25803697577, 25944147556, 26083878246, 26222889644,
  26361181745, 26498754544, 26635608033, 26771742204, 26907157046, 27041852548, 27175828697, 27309085476, 27441622869, 27573440859,
  27704539427, 27834918554, 27964578219, 28093518402, 28221739082, 28349240235, 28476021840, 28602083875, 28727426317, 28852049144,
  28975952334, 29099135864, 29221599712, 29343343858, 29464368279, 29584672955, 29704257866, 29823122992, 29941268316, 30058693819,
  30175399484, 30291385296, 30406651240, 30521197300, 30635023465, 30748129722, 30860516061, 30972182472, 31083128947, 31193355479,
  31302862062, 31411648692, 31519715367, 31627062083, 31733688841, 31839595641, 31944782487, 32049249382, 32152996332, 32256023344,
  32358330427, 32459917591, 32560784848, 32660932212, 32760359696, 32859067316, 32957055091, 33054323039, 33150871181, 33246699539,
  33341808136, 33436196996, 33529866146, 33622815612, 33715045423, 33806555608, 33897346199, 33987417226, 34076768722, 34165400720,
  34253313255, 34340506362, 34426980078, 34512734439, 34597769483, 34682085248, 34765681772, 34848559095, 34930717255, 35012156293,
  35092876248, 35172877161, 35252159070, 35330722016, 35408566039, 35485691178, 35562097472, 35637784959, 35712753677, 35787003663,
  35860534954, 35933347584, 36005441588, 36076816998, 36147473847, 36217412164, 36286631977, 36355133313, 36422916197, 36489980651,
  36556326696, 36621954347, 36686863621, 36751054530, 36814527083, 36877281287, 36939317143, 37000634651, 37061233806, 37121114599,
  37180277016, 37238721040, 37296446648, 37353453813, 37409742501, 37465312673, 37520164285, 37574297286, 37627711618, 37680407216,
  37732384007, 37783641912, 37834180843, 37884000702, 37933101384, 37981482772, 38029144740, 38076087151, 38122309856, 38167812693,
  38212595488, 38256658052, 38300000182, 38342621657, 38384522238, 38425701705, 38466159857, 38505896509, 38544911492, 38583204654,
  38620775858, 38657624988, 38693751939, 38729156620, 38763838955, 38797798882, 38831036352, 38863551330, 38895343794, 38926413734,
  38956761151, 38986386060, 39015288486, 39043468464, 39070926041, 39097661274, 39123674230, 39148964984, 39173533621, 39197380235,
  39220504929, 39242907811, 39264589000, 39285548620, 39305786803, 39325303687, 39344099417, 39362174144, 39379528023, 39396161215,
  39412073886, 39427266206, 39441738349, 39455490494, 39468522822, 39480835522, 39492428797, 39503302849, 39513457884, 39522894107,
  39531611724, 39539610941, 39546891964, 39553454999, 39559300255, 39564427940, 39568838260, 39572531418, 39575507615, 39577767049,
  39579309914, 39580136402, 39580246701, 39579640993, 39578319456, 39576282264, 39573529585, 39570061581, 39565878407, 39560980215,
  39555367150, 39549039351, 39541996950, 39534240069, 39525768821, 39516583310, 39506683632, 39496069871, 39484742102, 39472700388,
  39459944780, 39446475318, 39432292030, 39417394930, 39401784019, 39385459285, 39368420703, 39350668229, 39332201806, 39313021358,
  39293126796, 39272518010, 39251194873, 39229157240, 39206404944, 39182937799, 39158755598, 39133858112, 39108245090, 39081916256,
  39054871309, 39027109925, 38998631751, 38969436407, 38939523486, 38908892548, 38877543128, 38845474724, 38812686802, 38779178793,
  38744950091, 38710000052, 38674327990, 38637933179, 38600814847, 38562972178, 38524404306, 38485110314, 38445089231, 38404340029,
  38362861617, 38320652844, 38277712486, 38234039248, 38189631755, 38144488547, 38098608074, 38051988684, 38004628616, 37956525989,
  37907678786, 37858084837, 37807741797, 37756647113, 37704802908, 37652211349, 37598874484, 37544794199, 37489972428, 37434411066,
  37378112692, 37321078524, 37263310389, 37204810076, 37145579336, 37085619886, 37024933402, 36963521525, 36901385857, 36838527917,
  36774949234, 36710651298, 36645635561, 36579903438, 36513456306, 36446295455, 36378422188, 36309837766, 36240543413, 36170540315,
  36099829569, 36028412283, 35956289527, 35883462330, 35809931682, 35735698533, 35660763795, 35585128338, 35508792938, 35431758385,
  35354025428, 35275594774, 35196467089, 35116642997, 35036123754, 34954911133, 34873005501, 34790407292, 34707116783, 34623134205,
  34538459864, 34453093901, 34367036411, 34280288175, 34192849188, 34104719397, 34015898704, 33926386960, 33836183967, 33745289477,
  33653703324, 33561425156, 33468454571, 33374791112, 33280434407, 33185383891, 33089638941, 32993199023, 32896063398, 32798231713,
  32699703257, 32600477106, 32500552274, 32399927711, 32298602305, 32196575035, 32093844650, 31990409831, 31886269187, 31781421254,
  31675864667, 31569597810, 31462618986, 31354926422, 31246518521, 31137393477, 31027548993, 30916983103, 30805693652, 30693678215,
  30580934586, 30467460114, 30353252439, 30238308648, 30122626013, 30006201605, 29889032359, 29771115109, 29652446528, 29533023120,
  29412841267, 29291897200, 29170186989, 29047706553, 28924451592, 28800417810, 28675600517, 28549994814, 28423595584, 28296397472,
  28168394872, 28039581913, 27909952436, 27779499980, 27648217753, 27516098696, 27383135254, 27249319453, 27114642864, 26979096559,
  26842671058, 26705356272, 26567141431, 26428015040, 26287964680, 26146976945, 26005037284, 25862129800, 25718237008, 25573339465,
  25427415327, 25280439686, 25132382843, 24983850351, 24834850134, 24685368812, 24535387400, 24384913840, 24233945251, 24082572329,
  23930620774, 23778170871, 23625219609, 23471763934, 23317800752, 23163326924, 23008339268, 22852834559, 22696803622, 22540249043,
  22383167455, 22225555440, 22067409532, 21908726209, 21749495712, 21589720612, 21429397227, 21268521832, 21107090619, 20945093266,
  20782532332, 20619403852, 20455703772, 20291427983, 20126572310, 19961132509, 19795104265, 19628476263, 19461250976, 19293423865,
  19124990314, 18955945621, 18786285005, 18616091372, 18445433100, 18274128850, 18102188235, 17929590975, 17756331572, 17582419812,
  17407834607, 17232570163, 17056715598, 16880169718, 16702926342, 16524979196, 16346321842, 16166947724, 15986850164, 15806039460,
  15624491450, 15442199012, 15259154829, 15075369457, 14890817216, 14705490315, 14519399463, 14332517722, 14144894285, 13956482293,
  13767253490, 13577198871, 13386309159, 13194574857, 13002007075, 12808574901, 12614268055, 12419075994, 12222987841, 12026014906,
  11828123174, 11629300790, 11429535565, 11228849241, 11027212667, 10824560461, 10620933172, 10416304326, 10210636809, 10003956481,
  9796203181, 9587412333, 9377509541, 9166516006, 8954402938, 8741149513, 8526739822, 8311149591, 8094353342, 7876332179,
  7657062467, 7436519706, 7214680172, 6991511555, 6767009817, 6541119628, 6313809159, 6085044852, 5854790972, 5623009326,
  5389660134, 5154699840, 4918083019, 4679760332, 4439690332, 4197801157, 3954031006, 3708312853, 3460573176, 3210731285,
  2958698754, 2704377023, 2447660530, 2188418181, 1926509011, 1661770918, 1394014317, 1123016686, 848506365, 570151575,
  287531851, 0]

private def c170_out : List Nat :=
[0, 201869583, 403132647, 603789115, 803838909, 1003281953, 1202118171, 1400347487, 1597969826, 1794985114,
  1991393277, 2187194242, 2382387937, 2576974290, 2770953230, 2964324687, 3157088592, 3349244876, 3540793472, 3731734313,
  3922067333, 4111792468, 4300909653, 4489418826, 4677319924, 4864612887, 5051297654, 5237374167, 5422842368, 5607702199,
  5791953605, 5975596531, 6158630924, 6341056731, 6522873900, 6704082381, 6884682125, 7064673084, 7244055210, 7422828458,
  7600992783, 7778548142, 7955494492, 8131831791, 8307560000, 8482679079, 8657188991, 8831089698, 9004381165, 9177063358,
  9349136243, 9520599787, 9691453960, 9861698731, 10031334072, 10200359954, 10368776351, 10536583237, 10703780587, 10870368377,
  11036346585, 11201715189, 11366474169, 11530623505, 11694163178, 11857093170, 12019413465, 12181124047, 12342224901, 12502716013,
  12662597370, 12821868960, 12980530772, 13138582795, 13296025019, 13452857436, 13609080037, 13764692815, 13919695764, 14074088877,
  14227872149, 14381045575, 14533609151, 14685562873, 14836906738, 14987640743, 15137764886, 15287279165, 15436183578, 15584478124,
  15732162802, 15879237612, 16025702552, 16171557623, 16316802823, 16461438153, 16605463612, 16748879200, 16891684917, 17033880762,
  17175466734, 17316442832, 17456809055, 17596565401, 17735711868, 17874248453, 18012175153, 18149491965, 18286198884, 18422295905,
  18557783022, 18692660228, 18826927516, 18960584877, 19093632301, 19226069777, 19357897293, 19489114835, 19619722388, 19749719936,
  19879107461, 20007884943, 20136052360, 20263609689, 20390556905, 20516893981, 20642620887, 20767737591, 20892244059, 21016140255,
  21139426139, 21262101668, 21384166798, 21505621481, 21626465665, 21746699296, 21866322316, 21985334663, 22103736271, 22221527071,
  22338706989, 22455275947, 22571233862, 22686580646, 22801316206, 22915440443, 23028953254, 23141854529, 23254144152, 23365821999,
  23476887941, 23587341840, 23697183550, 23806412917, 23915029777, 24023033976, 24130425370, 24237203826, 24343369223, 24448921449,
  24553860402, 24658185986, 24761898115, 24864996712, 24967481706, 25069353036, 25170610647, 25271254493, 25371284534, 25470700739,
  25569503082, 25667691546, 25765266119, 25862226797, 25958573582, 26054306482, 26149425512, 26243930691, 26337822046, 26431099609,
  26523763419, 26615813521, 26707249964, 26798072802, 26888282095, 26977877907, 27066860307, 27155229369, 27242985170, 27330127793,
  27416657324, 27502573853, 27587877474, 27672568286, 27756646389, 27840111889, 27922964894, 28005205517, 28086833872, 28167850076,
  28248254250, 28328046519, 28407227009, 28485795848, 28563753166, 28641099095, 28717833770, 28793957327, 28869469905, 28944371643,
  29018662682, 29092343164, 29165413233, 29237873033, 29309722710, 29380962410, 29451592280, 29521612467, 29591023119, 29659824384,
  29728016410, 29795599344, 29862573335, 29928938529, 29994695073, 30059843114, 30124382797, 30188314267, 30251637667, 30314353139,
  30376460824, 30437960862, 30498853390, 30559138544, 30618816459, 30677887269, 30736351113, 30794208127, 30851458443, 30908102190,
  30964139495, 31019570481, 31074395267, 31128613968, 31182226698, 31235233567, 31287634681, 31339430142, 31390620045, 31441204481,
  31491183536, 31540557292, 31589325824, 31637489202, 31685047490, 31732000747, 31778349025, 31824092369, 31869230820, 31913764410,
  31957693167, 32001017111, 32043736256, 32085850607, 32127360162, 32168264910, 32208564832, 32248259901, 32287350080, 32325835323,
  32363715575, 32400990772, 32437660839, 32473725691, 32509185232, 32544039357, 32578287949, 32611930880, 32644968009, 32677399183,
  32709224237, 32740442993, 32771055258, 32801060829, 32830459485, 32859250992, 32887435102, 32915011549, 32941980053, 32968340318,
  32994092028, 33019234852, 33043768440, 33067692422, 33091006410, 33113709994, 33135802746, 33157284214, 33178153924, 33198411378,
  33218056054, 33237087405, 33255504855, 33273307803, 33290495617, 33307067635, 33323023164, 33338361477, 33353081812, 33367183370,
  33380665312, 33393526758, 33405766784, 33417384418, 33428378639, 33438748372, 33448492483, 33457609775, 33466098982, 33473958763,
  33481187692, 33487784248, 33493746801, 33499073589, 33503766072, 33507825689, 33511254223, 33514053608, 33516225209, 33517770375,
  33518690409, 33518986622, 33518660306, 33517712734, 33516145161, 33513958796, 33511154857, 33507734543, 33503699033, 33499049489,
  33493787027, 33487912717, 33481427665, 33474333011, 33466629768, 33458318904, 33449401476, 33439878496, 33429750984, 33419020083,
  33407686717, 33395751764, 33383216111, 33370080683, 33356346328, 33342013876, 33327084136, 33311557898, 33295435933, 33278719022,
  33261407926, 33243503357, 33225006007, 33205916579, 33186235756, 33165964263, 33145102742, 33123651721, 33101611770, 33078983440,
  33055767811, 33031964932, 33007575324, 32982599487, 32957037901, 32930891023, 32904159290, 32876843118, 32848942901, 32820458977,
  32791391697, 32761741390, 32731508364, 32700692903, 32669295270, 32637315668, 32604754315, 32571611405, 32537887110, 32503581577,
  32468694893, 32433227159, 32397178452, 32360548824, 32323338303, 32285546893, 32247174572, 32208221294, 32168686945, 32128571426,
  32087874614, 32046596358, 32004736481, 31962294778, 31919271533, 31875667431, 31831482086, 31786715171, 31741366241, 31695434822,
  31648920500, 31601822739, 31554140973, 31505875162, 31457024672, 31407588837, 31357566956, 31306958296, 31255762089, 31203977531,
  31151603886, 31098640278, 31045085795, 30990939487, 30936200471, 30880867720, 30824940165, 30768416808, 30711296497, 30653578377,
  30595261322, 30536344046, 30476825218, 30416703460, 30355977346, 30294645524, 30232706467, 30170158599, 30107000288, 30043229850,
  29978845676, 29913845967, 29848228864, 29781992447, 29715134937, 29647654392, 29579548497, 29510815189, 29441452262, 29371457304,
  29300828069, 29229561971, 29157656646, 29085109307, 29011917309, 28938077851, 28863588027, 28788444854, 28712645224, 28636185897,
  28559063540, 28481274701, 28402815804, 28323683154, 28243872888, 28163381140, 28082203742, 28000336364, 27917774502, 27834513468,
  27750548377, 27665874139, 27580485436, 27494376713, 27407542159, 27319975750, 27231671076, 27142621399, 27052819625, 26962258270,
  26870929416, 26778824671, 26685935109, 26592251236, 26497762837, 26402458927, 26306327625, 26209356001, 26111529882, 26012833569,
  25913249481, 25812757627, 25711333946, 25609522464, 25507321441, 25404790716, 25301957535, 25198727476, 25095098737, 24991065230,
  24886629379, 24781789325, 24676543187, 24570889066, 24464820653, 24358340400, 24251446347, 24144136511, 24036408891, 23928256942,
  23819674033, 23710667208, 23601243593, 23491382576, 23381077300, 23270344311, 23159176718, 23047577059, 22935567025, 22823110840,
  22710201360, 22596841077, 22483037418, 22368778178, 22254060927, 22138883197, 22023242510, 21907136346, 21790567259, 21673532701,
  21556024918, 21438041254, 21319584297, 21200651358, 21081250358, 20961367914, 20840985040, 20720109674, 20598738933, 20476963509,
  20354609099, 20231755987, 20108401157, 19984541554, 19860174079, 19735295591, 19609902905, 19483992792, 19357556073, 19230595333,
  19103107199, 18975088252, 18846535020, 18717443980, 18587805367, 18457621749, 18326889441, 18195604714, 18063763756, 17931356240,
  17798384722, 17664845234, 17530733715, 17396046053, 17260778068, 17124925513, 16988484067, 16851442410, 16713803012, 16575561329,
  16436712737, 16297252531, 16157175924, 16016565817, 15875490583, 15733768877, 15591410307, 15448394587, 15304716211, 15160384960,
  15015379740, 14869694751, 14723419103, 14576451597, 14428786045, 14280416164, 14131335509, 13981537517, 13831015502, 13679779755,
  13527806104, 13375087420, 13221616378, 13067403524, 12912423169, 12756667513, 12600147254, 12442835445, 12284781269, 12125937855,
  11966276938, 11805789500, 11644466252, 11482297686, 11319294899, 11155426966, 10990683594, 10825054227, 10658527970, 10491116120,
  10322784647, 10153521679, 9983315011, 9812186367, 9640106578, 9467010243, 9292937890, 9117863026, 8941748514, 8764620191,
  8586417872, 8407176957, 8226823025, 8045377248, 7862810807, 7679102847, 7494237427, 7308190239, 7120935770, 6932455084,
  6742724506, 6551719493, 6359416275, 6165782491, 5970814052, 5774455570, 5576675155, 5377439183, 5176711849, 4974454879,
  4770628409, 4565188791, 4358090497, 4149284075, 3938727954, 3726350129, 3512088643, 3295876290, 3077639342, 2857296875,
  2634760187, 2409930391, 2182701536, 1952942051, 1720510373, 1485243632, 1246951220, 1005409183, 760343713, 511419449,
  258208763, 0]

private def c171_out : List Nat :=
[0, 199080193, 397561748, 595444623, 792728775, 989414162, 1185500743, 1380988476, 1575877321, 1770167236,
  1963858182, 2156950120, 2349443010, 2541336815, 2732631496, 2923327016, 3113423339, 3302920428, 3491818248, 3680116765,
  3867815945, 4054915754, 4241416160, 4427317132, 4612618638, 4797320648, 4981423132, 5164926062, 5347829410, 5530133149,
  5711837252, 5892941695, 6073446452, 6253351500, 6432656817, 6611362380, 6789468168, 6966974160, 7143880338, 7320186682,
  7495893175, 7670999800, 7845506542, 8019413385, 8192720315, 8365427318, 8537534382, 8709041496, 8879948648, 9050255829,
  9219963029, 9389070240, 9557577455, 9725484667, 9892791870, 10059499059, 10225606230, 10391113379, 10556020504, 10720327602,
  10884034672, 11047141714, 11209648728, 11371555714, 11532862674, 11693569610, 11853676525, 12013183423, 12172090307, 12330397183,
  12488104056, 12645210931, 12801717815, 12957624715, 13112931639, 13267638594, 13421745588, 13575252631, 13728159731, 13880466897,
  14032174140, 14183281469, 14333788894, 14483696426, 14633004075, 14781711851, 14929819766, 15077327830, 15224236053, 15370544447,
  15516253022, 15661361788, 15805870756, 15949779936, 16093089337, 16235798970, 16377908843, 16519418965, 16660329344, 16800639989,
  16940350906, 17079462102, 17217973583, 17355885353, 17493197418, 17629909780, 17766022443, 17901535408, 18036448675, 18170762244,
  18304476113, 18437590278, 18570104736, 18702019480, 18833334503, 18964049796, 19094165348, 19223681147, 19352597179, 19480913428,
  19608629875, 19735746500, 19862263281, 19988180193, 20113497208, 20238214296, 20362331425, 20485848560, 20608765662, 20731082690,
  20852799600, 20973916344, 21094432870, 21214349124, 21333665047, 21452380577, 21570495646, 21688010184, 21804924115, 21921237358,
  22036949828, 22152061435, 22266572082, 22380481668, 22493790084, 22606497217, 22718602945, 22830107140, 22941009666, 23051310380,
  23161009129, 23270105751, 23378600093, 23486492011, 23593781371, 23700468049, 23806551933, 23912032920, 24016910914, 24121185827,
  24224857580, 24327926100, 24430391324, 24532253194, 24633511660, 24734166680, 24834218218, 24933666245, 25032510739, 25130751684,
  25228389071, 25325422896, 25421853162, 25517679877, 25612903056, 25707522718, 25801538889, 25894951599, 25987760886, 26079966792,
  26171569363, 26262568652, 26352964714, 26442757610, 26531947405, 26620534168, 26708517972, 26795898894, 26882677014, 26968852418,
  27054425193, 27139395430, 27223763225, 27307528675, 27390691881, 27473252948, 27555211982, 27636569092, 27717324389, 27797477991,
  27877030014, 27955980576, 28034329797, 28112077800, 28189224709, 28265770650, 28341715750, 28417060138, 28491803943, 28565947296,
  28639490329, 28712433174, 28784775965, 28856518836, 28927661920, 28998205352, 29068149267, 29137493799, 29206239083, 29274385252,
  29341932441, 29408880783, 29475230410, 29540981454, 29606134046, 29670688316, 29734644392, 29798002402, 29860762471, 29922924723,
  29984489280, 30045456263, 30105825790, 30165597980, 30224772955, 30283350834, 30341331734, 30398715768, 30455503045, 30511693671,
  30567287748, 30622285375, 30676686649, 30730491663, 30783700506, 30836313261, 30888330006, 30939750816, 30990575759, 31040804898,
  31090438291, 31139475991, 31187918044, 31235764490, 31283015364, 31329670694, 31375730501, 31421194801, 31466063602, 31510336908,
  31554014713, 31597097005, 31639583764, 31681474960, 31722770556, 31763470507, 31803574758, 31843083245, 31881995895, 31920312625,
  31958033342, 31995157944, 32031686316, 32067618335, 32102953867, 32137692764, 32171834869, 32205380010, 32238328005, 32270678658,
  32302431759, 32333587086, 32364144401, 32394103454, 32423463977, 32452225689, 32480388293, 32507951474, 32534914901, 32561278226,
  32587041081, 32612203081, 32636763820, 32660722874, 32684079797, 32706834121, 32728985358, 32750532994, 32771476491, 32791815287,
  32811548792, 32830676389, 32849197433, 32867111247, 32884417125, 32901114326, 32917202075, 32932679560, 32947545930, 32961800293,
  32975441713, 32988469207, 33000881743, 33012678236, 33023857542, 33034418456, 33044359704, 33053679937, 33062377722, 33070451532,
  33077899734, 33084720563, 33090915430, 33096485728, 33101432832, 33105758458, 33109464471, 33112552174, 33115022852, 33116877745,
  33118118102, 33118745153, 33118760109, 33118164165, 33116958470, 33115144181, 33112722438, 33109694361, 33106061053, 33101823572,
  33096982931, 33091540178, 33085496397, 33078852545, 33071609533, 33063768364, 33055329994, 33046295388, 33036665634, 33026441603,
  33015624119, 33004214017, 32992212169, 32979619372, 32966436403, 32952664021, 32938302965, 32923353955, 32907817723, 32891694981,
  32874986391, 32857692596, 32839814251, 32821351990, 32802306491, 32782678350, 32762468047, 32741676106, 32720303032, 32698349857,
  32675816588, 32652703700, 32629011649, 32604740870, 32579891777, 32554464764, 32528460204, 32501878448, 32474719792, 32446984545,
  32418672995, 32389785408, 32360322028, 32330283077, 32299668719, 32268479132, 32236714471, 32204374868, 32171460433, 32137971214,
  32103907275, 32069268654, 32034055368, 31998267407, 31961904739, 31924967306, 31887455025, 31849367748, 31810705342, 31771467648,
  31731654481, 31691265630, 31650300857, 31608760410, 31566644935, 31523954015, 31480687290, 31436844285, 31392424494, 31347427473,
  31301852656, 31255699446, 31208967772, 31161656971, 31113766347, 31065295172, 31016242685, 30966608090, 30916390557, 30865589321,
  30814203481, 30762232098, 30709674197, 30656528870, 30602795064, 30548471686, 30493557712, 30438051968, 30381953572, 30325261375,
  30267974069, 30210090301, 30151608671, 30092527731, 30032846108, 29972562256, 29911674577, 29850181420, 29788081082, 29725371934,
  29662052159, 29598119880, 29533573160, 29468410201, 29402629045, 29336227362, 29269203073, 29201553956, 29133277586, 29064371702,
  28994833705, 28924661217, 28853851440, 28782401716, 28710309234, 28637571077, 28564184252, 28490145642, 28415451998, 28340099980,
  28264086128, 28187406861, 28110058477, 28032037109, 27953338887, 27873959640, 27793895036, 27713140571, 27631691557, 27549543111,
  27466690145, 27383127345, 27298849162, 27213849791, 27128123217, 27041663039, 26954462532, 26866514617, 26777811825, 26688346258,
  26598109544, 26507092783, 26415286507, 26322680535, 26229263916, 26135024811, 26039950336, 25944026373, 25847237284, 25749565563,
  25650991304, 25551490557, 25451603741, 25351329124, 25250664966, 25149671106, 25048374790, 24946681596, 24844589722, 24742093080,
  24639194094, 24535890905, 24432181632, 24328064376, 24223532829, 24118589441, 24013232253, 23907459282, 23801268527, 23694653443,
  23587607400, 23480137440, 23372250690, 23263926539, 23155158128, 23045962004, 22936331276, 22826268482, 22715795313, 22604875993,
  22493503378, 22381679960, 22269413166, 22156690791, 22043510405, 21929869540, 21815765718, 21701196419, 21586164197, 21470666504,
  21354695586, 21238248787, 21121328695, 21003932621, 20886068486, 20767722907, 20648876898, 20529538397, 20409704521, 20289465962,
  20168648417, 20047332170, 19925514205, 19803191467, 19680360857, 19557019234, 19433163413, 19308790165, 19183890311, 19058466436,
  18932515168, 18806033086, 18679016719, 18551462545, 18423360797, 18294714044, 18165518602, 18035770740, 17905466647, 17774595996,
  17643161343, 17511158720, 17378584066, 17245433269, 17111702150, 16977386460, 16842481879, 16706977088, 16570874555, 16434169737,
  16296858010, 16158934669, 16020394927, 15881321685, 15741783316, 15601598475, 15460776770, 15319297915, 15177156404, 15034362018,
  14890893663, 14746745539, 14602006756, 14456576115, 14310447428, 14163614412, 14016070622, 13867809495, 13718824345, 13569125463,
  13418688678, 13267506859, 13115572682, 12962896693, 12809453203, 12655234412, 12500251019, 12344476075, 12187958764, 12030652216,
  11872528164, 11713577591, 11553791208, 11393159507, 11231693585, 11069362518, 10906156011, 10742063509, 10577074117, 10411199132,
  10244404525, 10076678423, 9908008620, 9738416841, 9567873917, 9396314447, 9223778959, 9050240960, 8875663313, 8700071855,
  8523406402, 8345702352, 8166885285, 7986976373, 7805946797, 7623775702, 7440447147, 7255936824, 7070219220, 6883275399,
  6695081686, 6505613539, 6314847186, 6122750267, 5929318693, 5734497076, 5538253527, 5340554420, 5141363951, 4940643846,
  4738354241, 4534451488, 4328890059, 4121620503, 3912601247, 3701760287, 3489035667, 3274360179, 3057660097, 2838854495,
  2617854672, 2394561741, 2168869751, 1940647131, 1709752318, 1476022442, 1239266895, 999261723, 755733118, 508345719,
  256671898, 0]

private def c172_m0 : List Nat :=
[0, 196609204, 392626431, 588051666, 782884897, 977126110, 1170775293, 1363832433, 1556297518, 1748170537,
  1939451479, 2130140332, 2320237087, 2509741733, 2698654262, 2886974664, 3074702932, 3261839057, 3448383032, 3634334851,
  3819694508, 4004461997, 4188637314, 4372220455, 4555211415, 4737610192, 4919416784, 5100631189, 5281253407, 5461283437,
  5640721279, 5819566935, 5997820406, 6175481695, 6352550805, 6529027740, 6704912505, 6880205104, 7054905544, 7229013831,
  7402529973, 7575453978, 7747785854, 7919525611, 8090673259, 8261228808, 8431192270, 8600563657, 8769342981, 8937530256,
  9105125496, 9272128715, 9438539929, 9604359153, 9769586403, 9934221697, 10098265051, 10261716484, 10424576014, 10586843661,
  10748519443, 10909603381, 11070095496, 11229995808, 11389304339, 11548021111, 11706146146, 11863679467, 12020621097, 12176971060,
  12332729379, 12487896078, 12642471182, 12796454715, 12949846702, 13102647168, 13254856138, 13406473637, 13557499691, 13707934324,
  13857777563, 14007029432, 14155689956, 14303759161, 14451237072, 14598123713, 14744419109, 14890123285, 15035236264, 15179758070,
  15323688726, 15467028255, 15609776680, 15751934022, 15893500303, 16034475543, 16174859762, 16314652980, 16453855214, 16592466482,
  16730486801, 16867916187, 17004754654, 17141002216, 17276658885, 17411724672, 17546199587, 17680083639, 17813376835, 17946079180,
  18078190678, 18209711332, 18340641142, 18470980107, 18600728224, 18729885488, 18858451892, 18986427427, 19113812081, 19240605840,
  19366808687, 19492420604, 19617441569, 19741871557, 19865710541, 19988958491, 20111615373, 20233681150, 20355155782, 20476039225,
  20596331431, 20716032349, 20835141923, 20953660093, 21071586796, 21188921962, 21305665517, 21421817383, 21537377475, 21652345704,
  21766721974, 21880506184, 21993698226, 22106297984, 22218305337, 22329720155, 22440542300, 22550771625, 22660407975, 22769451202,
  22877901168, 22985757743, 23093020805, 23199690244, 23305765959, 23411247858, 23516135857, 23620429878, 23724129852, 23827235716,
  23929747414, 24031664898, 24132988126, 24233717063, 24333851680, 24433391955, 24532337872, 24630689420, 24728446595, 24825609398,
  24922177836, 25018151921, 25113531671, 25208317109, 25302508263, 25396105166, 25489107857, 25581516379, 25673330780, 25764551112,
  25855177432, 25945209800, 26034648281, 26123492942, 26211743856, 26299401098, 26386464747, 26472934885, 26558811598, 26644094974,
  26728785104, 26812882083, 26896386008, 26979296979, 27061615099, 27143340472, 27224473204, 27305013406, 27384961189, 27464316666,
  27543079951, 27621251160, 27698830411, 27775817822, 27852213513, 27928017605, 28003230221, 28077851483, 28151881515, 28225320441,
  28298168385, 28370425473, 28442091830, 28513167580, 28583652849, 28653547762, 28722852443, 28791567017, 28859691607, 28927226335,
  28994171324, 29060526694, 29126292565, 29191469056, 29256056284, 29320054365, 29383463413, 29446283540, 29508514856, 29570157469,
  29631211486, 29691677013, 29751554159, 29810843031, 29869543733, 29927656364, 29985181021, 30042117796, 30098466779, 30154228054,
  30209401706, 30263987813, 30317986450, 30371397687, 30424221588, 30476458213, 30528107617, 30579169849, 30629644953, 30679532966,
  30728833921, 30777547844, 30825674754, 30873214665, 30920167585, 30966533513, 31012312444, 31057504366, 31102109260, 31146127098,
  31189557845, 31232401457, 31274657883, 31316327061, 31357408923, 31397903389, 31437810372, 31477129773, 31515861486, 31554005392,
  31591561363, 31628529261, 31664908937, 31700700228, 31735902962, 31770516954, 31804542006, 31837977908, 31870824436, 31903081353,
  31934748407, 31965825333, 31996311850, 32026207662, 32055512458, 32084225910, 32112347673, 32139877384, 32166814663, 32193159111,
  32218910309, 32244067819, 32268631183, 32292599920, 32315973529, 32338751483, 32360933233, 32382518204, 32403505795, 32423895377,
  32443686293, 32462877856, 32481469348, 32499460019, 32516849082, 32533635716, 32549819060, 32565398213, 32580372230, 32594740120,
  32608500843, 32621653307, 32634196361, 32646128794, 32657449326, 32668156603, 32678249189, 32687725554, 32696584063, 32704822951,
  32712443586, 32719447317, 32725835477, 32731609379, 32736770678, 32741321177, 32745262120, 32748594733, 32751320200, 32753439711,
  32754954439, 32755865539, 32756174149, 32755881363, 32754988283, 32753495994, 32751405562, 32748718035, 32745434418, 32741555671,
  32737082789, 32732016803, 32726358619, 32720109097, 32713269188, 32705839798, 32697821842, 32689216356, 32680024162, 32670246035,
  32659882762, 32648935166, 32637403996, 32625289982, 32612593835, 32599316249, 32585457897, 32571019465, 32556001619, 32540404976,
  32524230135, 32507477706, 32490148279, 32472242488, 32453760884, 32434703906, 32415072036, 32394865736, 32374085993, 32352732774,
  32330806515, 32308307630, 32285236514, 32261593540, 32237379063, 32212593416, 32187236911, 32161309805, 32134812369, 32107744853,
  32080107485, 32051900472, 32023123999, 31993778194, 31963863197, 31933379128, 31902326084, 31870704139, 31838513306, 31805753614,
  31772425068, 31738527650, 31704061317, 31669026003, 31633421617, 31597248045, 31560505105, 31523192633, 31485310438, 31446858305,
  31407835990, 31368243226, 31328080226, 31287347603, 31246044909, 31204171756, 31161727640, 31118712027, 31075124445, 31030964301,
  30986230971, 30940924354, 30895043760, 30848588468, 30801557725, 30753950743, 30705766703, 30657004750, 30607664094, 30557743809,
  30507242934, 30456160471, 30404495488, 30352246909, 30299413620, 30245994574, 30191988576, 30137394722, 30082211841, 30026438604,
  29970073639, 29913115526, 29855562800, 29797414067, 29738667763, 29679322272, 29619375926, 29558827005, 29497673863, 29435914666,
  29373547522, 29310570479, 29246981723, 29182779280, 29117960808, 29052524214, 28986467264, 28919787519, 28852482706, 28784550216,
  28715987659, 28646792227, 28576961252, 28506491913, 28435381285, 28363626367, 28291224034, 28218171031, 28144464012, 28070099513,
  27995073946, 27919383608, 27843024627, 27765993131, 27688284949, 27609895747, 27530821023, 27451056091, 27370596072, 27289435881,
  27207570210, 27124993518, 27041700007, 26957683672, 26872938124, 26787456652, 26701232192, 26614257292, 26526524075, 26438024192,
  26348748768, 26258688364, 26167832831, 26076171256, 25983691843, 25890381755, 25796226928, 25701211789, 25605318904, 25508528456,
  25410816604, 25312720388, 25214238102, 25115368015, 25016108387, 24916519057, 24816627271, 24716338608, 24615651265, 24514559153,
  24413064697, 24311166038, 24208861296, 24106148570, 24003021553, 23899482696, 23795530038, 23691161598, 23586375374, 23481164820,
  23375523307, 23269457877, 23162975657, 23056056036, 22948692155, 22840900561, 22732674363, 22624016100, 22514947462, 22405432672,
  22295464587, 22185045699, 22074183435, 21962865590, 21851089735, 21738853400, 21626154108, 21512989339, 21399361648, 21285268485,
  21170702098, 21055659830, 20940144268, 20824152725, 20707693120, 20590752072, 20473310593, 20355376623, 20236947277, 20118113249,
  19998700235, 19878788518, 19758375084, 19637456876, 19516030796, 19394093703, 19271642413, 19148673695, 19025178372, 18901159027,
  18776612289, 18651534737, 18525922901, 18399773257, 18273076040, 18145833818, 18018042906, 17889699575, 17760800012, 17631333892,
  17501303770, 17370705677, 17239535554, 17107789288, 16975462699, 16842551539, 16709051488, 16574951227, 16440253224, 16304952936,
  16169045739, 16032526928, 15895391716, 15757723005, 15619589166, 15480808856, 15341391681, 15201317357, 15060580377, 14919190522,
  14777126698, 14634383105, 14491048853, 14347022742, 14202298585, 14056870099, 13910730839, 13763874242, 13616293623, 13467999271,
  13318967016, 13169189728, 13018660082, 12867388623, 12715349663, 12562535402, 12408956539, 12254586126, 12099473345, 11943571327,
  11786851805, 11629305763, 11470923911, 11311696740, 11151635348, 10990708811, 10828906834, 10666218862, 10502634001, 10338163547,
  10172773470, 10006451898, 9839186626, 9670999377, 9501860984, 9331706045, 9160575088, 8988441619, 8815268502, 8641081574,
  8465820651, 8289521132, 8112108595, 7933604214, 7753979168, 7573212604, 7391288580, 7208182788, 7023869714, 6838330424,
  6651541242, 6463477625, 6274115802, 6083423414, 5891396371, 5697979285, 5503140266, 5306845690, 5109059751, 4909744177,
  4708859103, 4506360881, 4302203982, 4096338956, 3888724230, 3679287800, 3467967710, 3254696752, 3039401200, 2822000128,
  2602404835, 2380516435, 2156228976, 1929410886, 1699920604, 1467595259, 1232244243, 993643602, 751519527, 505536658,
  255267367, 0]

private def c172_out : List Nat :=
[0, 196597652, 392603358, 588017104, 782838877, 977068664, 1170706453, 1363752231, 1556205987, 1748067709,
  1939337386, 2130015008, 2320100564, 2509594045, 2698495442, 2886804746, 3074521949, 3261647044, 3448180023, 3634120880,
  3819469609, 4004226206, 4188390665, 4371962982, 4554943154, 4737331179, 4919127054, 5100330778, 5280942350, 5460961770,
  5640389039, 5819224158, 5997467128, 6175117953, 6352176636, 6528643181, 6704517592, 6879799875, 7054490036, 7228588082,
  7402094020, 7575007859, 7747329607, 7919059274, 8090196870, 8260742406, 8430695893, 8600057343, 8768826770, 8937004186,
  9104589606, 9271583045, 9437984517, 9603794039, 9769011627, 9933637298, 10097671070, 10261112960, 10423962988, 10586221172,
  10747887532, 10908962088, 11069444861, 11229335872, 11388635143, 11547342696, 11705458553, 11862982737, 12019915271, 12176256179,
  12332005485, 12487163213, 12641729387, 12795704032, 12949087173, 13101878834, 13254079041, 13405687820, 13556705195, 13707131192,
  13856965837, 14006209155, 14154861171, 14302921910, 14450391398, 14597269659, 14743556718, 14889252599, 15034357327, 15178870925,
  15322793417, 15466124825, 15608865172, 15751014480, 15892572770, 16033540063, 16173916379, 16313701737, 16452896156, 16591499653,
  16729512245, 16866933947, 17003764775, 17140004741, 17275653859, 17410712139, 17545179592, 17679056226, 17812342048, 17945037064,
  18077141278, 18208654693, 18339577309, 18469909125, 18599650138, 18728800343, 18857359732, 18985328297, 19112706026, 19239492905,
  19365688918, 19491294046, 19616308267, 19740731556, 19864563887, 19987805229, 20110455548, 20232514808, 20353982968, 20474859985,
  20595145811, 20714840394, 20833943679, 20952455606, 21070376111, 21187705125, 21304442574, 21420588380, 21536142458, 21651104719,
  21765475067, 21879253401, 21992439612, 22105033586, 22217035200, 22328444325, 22439260823, 22549484548, 22659115343, 22768153062,
  22876597566, 22984448725, 23091706418, 23198370533, 23304440971, 23409917639, 23514800453, 23619089335, 23722784216, 23825885033,
  23928391731, 24030304261, 24131622582, 24232346658, 24332476460, 24432011966, 24530953159, 24629300030, 24727052574, 24824210792,
  24920774691, 25016744284, 25112119588, 25206900626, 25301087426, 25394680021, 25487678449, 25580082755, 25671892986, 25763109194,
  25853731435, 25943759770, 26033194264, 26122034984, 26210282003, 26297935395, 26384995240, 26471461620, 26557334620, 26642614329,
  26727300838, 26811394241, 26894894635, 26977802121, 27060116801, 27141838779, 27222968161, 27303505059, 27383449584, 27462801847,
  27541561964, 27619730050, 27697306222, 27774290599, 27850683301, 27926484449, 28001694166, 28076312573, 28150339795, 28223775955,
  28296621179, 28368875591, 28440539316, 28511612479, 28582095205, 28651987619, 28721289845, 28790002008, 28858124231, 28925656636,
  28992599346, 29058952481, 29124716161, 29189890505, 29254475629, 29318471650, 29381878681, 29444696834, 29506926220, 29568566946,
  29629619119, 29690082845, 29749958234, 29809245392, 29867944422, 29926055424, 29983578495, 30040513727, 30096861209, 30152621026,
  30207793262, 30262377995, 30316375301, 30369785248, 30422607902, 30474843322, 30526491563, 30577552674, 30628026698, 30677913674,
  30727213633, 30775926601, 30824052598, 30871591638, 30918543727, 30964908865, 31010687048, 31055878263, 31100482491, 31144499704,
  31187929866, 31230772934, 31273028856, 31314697571, 31355779010, 31396273094, 31436179735, 31475498834, 31514230285, 31552373969,
  31589929758, 31626897514, 31663277087, 31699068315, 31734271026, 31768885034, 31802910141, 31836346137, 31869192798, 31901449887,
  31933117152, 31964194328, 31994681134, 32024577274, 32053882436, 32082596293, 32110718499, 32138248691, 32165186489, 32191531494,
  32217283287, 32242441430, 32267005465, 32290974911, 32314349266, 32337128004, 32359310576, 32380896406, 32401884893, 32422275408,
  32442067294, 32461259864, 32479852400, 32497844151, 32515234331, 32532022119, 32548206653, 32563787032, 32578762311, 32593131500,
  32606893558, 32620047392, 32632591852, 32644525727, 32655847737, 32666556528, 32676650663, 32686128613, 32694988742, 32703229285,
  32710851609, 32717857064, 32724246982, 32730022677, 32735185804, 32739738165, 32743681003, 32747015545, 32749742974, 32751864480,
  32753381236, 32754294397, 32754605101, 32754314441, 32753423519, 32751933420, 32749845209, 32747159935, 32743878603, 32740002172,
  32735531637, 32730468030, 32724812255, 32718565172, 32711727733, 32704300843, 32696285417, 32687682491, 32678492886, 32668717378,
  32658356753, 32647411835, 32635883372, 32623772094, 32611078712, 32597803918, 32583948387, 32569512804, 32554497835, 32538904097,
  32522732189, 32505982720, 32488656281, 32470753504, 32452274942, 32433221033, 32413592258, 32393389080, 32372612485, 32351262441,
  32329339383, 32306843725, 32283775861, 32260136165, 32235924991, 32211142673, 32185789522, 32159865795, 32133371764, 32106307677,
  32078673763, 32050470228, 32021697258, 31992354979, 31962443533, 31931963039, 31900913593, 31869295270, 31837108083, 31804352060,
  31771027206, 31737133503, 31702670908, 31667639355, 31632038753, 31595868987, 31559129876, 31521821255, 31483942934, 31445494696,
  31406476299, 31366887473, 31326728434, 31285999793, 31244701102, 31202831974, 31160391904, 31117380358, 31073796864, 31029640829,
  30984911629, 30939609162, 30893732739, 30847281638, 30800255106, 30752652355, 30704472566, 30655714883, 30606378517, 30556462543,
  30505965998, 30454887884, 30403227269, 30350983077, 30298154194, 30244739574, 30190738020, 30136148629, 30080970229, 30025201493,
  29968841047, 29911887471, 29854339300, 29796195140, 29737453427, 29678112545, 29618170826, 29557626549, 29496478069, 29434723552,
  29372361105, 29309388776, 29245804751, 29181607057, 29116793351, 29051361540, 28985309389, 28918634460, 28851334480, 28783406838,
  28714849146, 28645658595, 28575832517, 28505368092, 28434262394, 28362512422, 28290115050, 28217067024, 28143364998, 28069005507,
  27993984964, 27918299665, 27841945738, 27764919312, 27687216214, 27608832112, 27529762502, 27450002700, 27369547825, 27288392792,
  27206532294, 27123960789, 27040672480, 26956661361, 26871921044, 26786444817, 26700225616, 26613255989, 26525528058, 26437033475,
  26347763365, 26257708289, 26166858098, 26075201878, 25982727833, 25889423127, 25795273695, 25700263964, 25604376501, 25507591488,
  25409885084, 25311794315, 25213317477, 25114452838, 25015198658, 24915614776, 24815728438, 24715445222, 24614763326, 24513676662,
  24412187654, 24310294443, 24207995148, 24105287870, 24002166300, 23898632890, 23794685680, 23690322687, 23585541910, 23480336804,
  23374700738, 23268640756, 23162163984, 23055249811, 22947891378, 22840105232, 22731884482, 22623231666, 22514168475, 22404659133,
  22294696496, 22184283056, 22073426240, 21962113843, 21850343435, 21738112548, 21625418704, 21512259383, 21398637139, 21284549424,
  21169988484, 21054951663, 20939441549, 20823455453, 20707001296, 20590065695, 20472629664, 20354701141, 20236277243, 20117448662,
  19998041095, 19878134826, 19757726839, 19636814079, 19515393447, 19393461802, 19271015959, 19148052689, 19024562813, 18900548916,
  18776007625, 18650935521, 18525329132, 18399184935, 18272493165, 18145256390, 18017470925, 17889133041, 17760238926, 17630778253,
  17500753578, 17370160933, 17238996257, 17107255438, 16974934296, 16842028584, 16708533981, 16574439167, 16439746612, 16304451772,
  16168550023, 16032036660, 15894906896, 15757243632, 15619115241, 15480340378, 15340928651, 15200859774, 15060128241, 14918743833,
  14776685456, 14633947310, 14490618505, 14346597842, 14201879133, 14056456095, 13910322283, 13763471134, 13615895962, 13467607058,
  13318580250, 13168808409, 13018284210, 12867018199, 12714984687, 12562175874, 12408602458, 12254237492, 12099130159, 11943233588,
  11786519514, 11628978919, 11470602514, 11311380791, 11151324847, 10990403757, 10828607228, 10665924704, 10502345290, 10337880283,
  10172495653, 10006179528, 9838919703, 9670737902, 9501604956, 9331455464, 9160329954, 8988201933, 8815034264, 8640852784,
  8465597308, 8289303236, 8111896147, 7933397213, 7753777615, 7573016498, 7391097921, 7207997576, 7023689950, 6838156107,
  6651372372, 6463314202, 6273957827, 6083270886, 5891249290, 5697837651, 5503004080, 5306714951, 5108934460, 4909624333,
  4708744706, 4506251931, 4302100480, 4096240901, 3888631623, 3679200641, 3467885998, 3254620488, 3039330383, 2821934759,
  2602344914, 2380461961, 2156179949, 1929367307, 1699882472, 1467562574, 1232217005, 993621811, 751503184, 505525763,
  255261920, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 661 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 531 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 106398039 107222830 1000000 tailC_130_1024 531 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 383355396360 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    383355396360 * 824791 ^ 120 ≤ 36 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 36 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 661, (runPrimalTours 661 130 1024 120 (gsInitList180 661)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 661) (b := 130) (epsP := 1024) (s_sub_b := 531) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 106398039) (bp := 107222830) (p := 824791) (q := 1000000)
    (D := 1000000000) (A := 383355396360) (B := 36) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 661 170 44000 8 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 491) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 661 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 490) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 661 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 489) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 661 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 489) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 661 172 44000 16 c171_out = c172_out := by
  have ha0 : runPrimalTours 661 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 661 172 44000 16 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 661 172 44000 t c171_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 661 172 44000 14 2 c171_out).trans
        ((congrArg (runPrimalTours 661 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 661 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 661 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 196590095 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 661 W14_D_FIN W14_EPS_172 (runCone 661 w14OuterCone c172_out) = 196590095 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 196590095 D24 (3503196 * 3503196) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 661 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 661 661 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 661 661 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 661, (gsSchedUQ24_180 661 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 661 w14OuterStages = (runPrimalTours 661 172 W14_EPS_172 16 (runPrimalTours 661 171 W14_EPS_172 3 (runPrimalTours 661 170 W14_EPS_172 8 (runPrimalTours 661 130 W14_EPS_PRE 120 (gsInitList180 661))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 661 w14OuterStages = (runPrimalTours 661 172 44000 16 (runPrimalTours 661 171 44000 3 (runPrimalTours 661 170 44000 8 (runPrimalTours 661 130 1024 120 (gsInitList180 661))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 661, (runPrimalTours 661 170 44000 8 (runPrimalTours 661 130 1024 120 (gsInitList180 661))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h_stage0_le r hr
  have h2 : ∀ r ≤ 661, (runPrimalTours 661 171 44000 3 (runPrimalTours 661 170 44000 8 (runPrimalTours 661 130 1024 120 (gsInitList180 661)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 661 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 661) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 661) (le_refl 661)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 661) (le_refl 661)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 196590095 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 661 W14_D_FIN W14_EPS_172
            (runCone 661 w14OuterCone (gsSchedUQ24_180 661 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 661 W14_D_FIN W14_EPS_172 (runCone 661 w14OuterCone c172_out) := hmono_n
      _ = 196590095 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((196590095 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((3503196 * 3503196 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
