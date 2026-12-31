import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 589` Hermite Multiplier (`gamma = 1864467 / 10000 = 186.446700`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x8 -> 171x2 -> 172x20` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `175427429` (`gamma_exact = 186.446586 <= 186.446700`).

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
def W14_GAMMA_NUM : Nat := 1864467
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 170 8 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 20 W14_EPS_172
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
[0, 1485222144, 2965392512, 4440511104, 5910577920, 7375592960, 8835556224, 10290467712, 11740327424, 13185135360,
  14624891520, 16059595904, 17489248512, 18913849344, 20333398400, 21747895680, 23157341184, 24561734912, 25961076864, 27355367040,
  28744605440, 30128792064, 31507926912, 32882009984, 34251041280, 35615020800, 36973948544, 38327824512, 39676648704, 41020421120,
  42359141760, 43692810624, 45021427712, 46344993024, 47663506560, 48976968320, 50285378304, 51588736512, 52887042944, 54180297600,
  55468500480, 56751651584, 58029750912, 59302798464, 60570794240, 61833738240, 63091630464, 64344470912, 65592259584, 66834996480,
  68072681600, 69305314944, 70532896512, 71755426304, 72972904320, 74185330560, 75392705024, 76595027712, 77792298624, 78984517760,
  80171685120, 81353800704, 82530864512, 83702876544, 84869836800, 86031745280, 87188601984, 88340406912, 89487160064, 90628861440,
  91765511040, 92897108864, 94023654912, 95145149184, 96261591680, 97372982400, 98479321344, 99580608512, 100676843904, 101768027520,
  102854159360, 103935239424, 105011267712, 106082244224, 107148168960, 108209041920, 109264863104, 110315632512, 111361350144, 112402016000,
  113437630080, 114468192384, 115493702912, 116514161664, 117529568640, 118539923840, 119545227264, 120545478912, 121540678784, 122530826880,
  123515923200, 124495967744, 125470960512, 126440901504, 127405790720, 128365628160, 129320413824, 130270147712, 131214829824, 132154460160,
  133089038720, 134018565504, 134943040512, 135862463744, 136776835200, 137686154880, 138590422784, 139489638912, 140383803264, 141272915840,
  142156976640, 143035985664, 143909942912, 144778848384, 145642702080, 146501504000, 147355254144, 148203952512, 149047599104, 149886193920,
  150719736960, 151548228224, 152371667712, 153190055424, 154003391360, 154811675520, 155614907904, 156413088512, 157206217344, 157994294400,
  158777319680, 159555293184, 160328214912, 161096084864, 161858903040, 162616669440, 163369384064, 164117046912, 164859657984, 165597217280,
  166329724800, 167057180544, 167779584512, 168496936704, 169209237120, 169916485760, 170618682624, 171315827712, 172007921024, 172694962560,
  173376952320, 174053890304, 174725776512, 175392610944, 176054393600, 176711124480, 177362803584, 178009430912, 178651006464, 179287530240,
  179919002240, 180545422464, 181166790912, 181783107584, 182394372480, 183000585600, 183601746944, 184197856512, 184788914304, 185374920320,
  185955874560, 186531777024, 187102627712, 187668426624, 188229173760, 188784869120, 189335512704, 189881104512, 190421644544, 190957132800,
  191487569280, 192012953984, 192533286912, 193048568064, 193558797440, 194063975040, 194564100864, 195059174912, 195549197184, 196034167680,
  196514086400, 196988953344, 197458768512, 197923531904, 198383243520, 198837903360, 199287511424, 199732067712, 200171572224, 200606024960,
  201035425920, 201459775104, 201879072512, 202293318144, 202702512000, 203106654080, 203505744384, 203899782912, 204288769664, 204672704640,
  205051587840, 205425419264, 205794198912, 206157926784, 206516602880, 206870227200, 207218799744, 207562320512, 207900789504, 208234206720,
  208562572160, 208885885824, 209204147712, 209517357824, 209825516160, 210128622720, 210426677504, 210719680512, 211007631744, 211290531200,
  211568378880, 211841174784, 212108918912, 212371611264, 212629251840, 212881840640, 213129377664, 213371862912, 213609296384, 213841678080,
  214069008000, 214291286144, 214508512512, 214720687104, 214927809920, 215129880960, 215326900224, 215518867712, 215705783424, 215887647360,
  216064459520, 216236219904, 216402928512, 216564585344, 216721190400, 216872743680, 217019245184, 217160694912, 217297092864, 217428439040,
  217554733440, 217675976064, 217792166912, 217903305984, 218009393280, 218110428800, 218206412544, 218297344512, 218383224704, 218464053120,
  218539829760, 218610554624, 218676227712, 218736849024, 218792418560, 218842936320, 218888402304, 218928816512, 218964178944, 218994489600,
  219019748480, 219039955584, 219055110912, 219065214464, 219070266240, 219070266240, 219065214464, 219055110912, 219039955584, 219019748480,
  218994489600, 218964178944, 218928816512, 218888402304, 218842936320, 218792418560, 218736849024, 218676227712, 218610554624, 218539829760,
  218464053120, 218383224704, 218297344512, 218206412544, 218110428800, 218009393280, 217903305984, 217792166912, 217675976064, 217554733440,
  217428439040, 217297092864, 217160694912, 217019245184, 216872743680, 216721190400, 216564585344, 216402928512, 216236219904, 216064459520,
  215887647360, 215705783424, 215518867712, 215326900224, 215129880960, 214927809920, 214720687104, 214508512512, 214291286144, 214069008000,
  213841678080, 213609296384, 213371862912, 213129377664, 212881840640, 212629251840, 212371611264, 212108918912, 211841174784, 211568378880,
  211290531200, 211007631744, 210719680512, 210426677504, 210128622720, 209825516160, 209517357824, 209204147712, 208885885824, 208562572160,
  208234206720, 207900789504, 207562320512, 207218799744, 206870227200, 206516602880, 206157926784, 205794198912, 205425419264, 205051587840,
  204672704640, 204288769664, 203899782912, 203505744384, 203106654080, 202702512000, 202293318144, 201879072512, 201459775104, 201035425920,
  200606024960, 200171572224, 199732067712, 199287511424, 198837903360, 198383243520, 197923531904, 197458768512, 196988953344, 196514086400,
  196034167680, 195549197184, 195059174912, 194564100864, 194063975040, 193558797440, 193048568064, 192533286912, 192012953984, 191487569280,
  190957132800, 190421644544, 189881104512, 189335512704, 188784869120, 188229173760, 187668426624, 187102627712, 186531777024, 185955874560,
  185374920320, 184788914304, 184197856512, 183601746944, 183000585600, 182394372480, 181783107584, 181166790912, 180545422464, 179919002240,
  179287530240, 178651006464, 178009430912, 177362803584, 176711124480, 176054393600, 175392610944, 174725776512, 174053890304, 173376952320,
  172694962560, 172007921024, 171315827712, 170618682624, 169916485760, 169209237120, 168496936704, 167779584512, 167057180544, 166329724800,
  165597217280, 164859657984, 164117046912, 163369384064, 162616669440, 161858903040, 161096084864, 160328214912, 159555293184, 158777319680,
  157994294400, 157206217344, 156413088512, 155614907904, 154811675520, 154003391360, 153190055424, 152371667712, 151548228224, 150719736960,
  149886193920, 149047599104, 148203952512, 147355254144, 146501504000, 145642702080, 144778848384, 143909942912, 143035985664, 142156976640,
  141272915840, 140383803264, 139489638912, 138590422784, 137686154880, 136776835200, 135862463744, 134943040512, 134018565504, 133089038720,
  132154460160, 131214829824, 130270147712, 129320413824, 128365628160, 127405790720, 126440901504, 125470960512, 124495967744, 123515923200,
  122530826880, 121540678784, 120545478912, 119545227264, 118539923840, 117529568640, 116514161664, 115493702912, 114468192384, 113437630080,
  112402016000, 111361350144, 110315632512, 109264863104, 108209041920, 107148168960, 106082244224, 105011267712, 103935239424, 102854159360,
  101768027520, 100676843904, 99580608512, 98479321344, 97372982400, 96261591680, 95145149184, 94023654912, 92897108864, 91765511040,
  90628861440, 89487160064, 88340406912, 87188601984, 86031745280, 84869836800, 83702876544, 82530864512, 81353800704, 80171685120,
  78984517760, 77792298624, 76595027712, 75392705024, 74185330560, 72972904320, 71755426304, 70532896512, 69305314944, 68072681600,
  66834996480, 65592259584, 64344470912, 63091630464, 61833738240, 60570794240, 59302798464, 58029750912, 56751651584, 55468500480,
  54180297600, 52887042944, 51588736512, 50285378304, 48976968320, 47663506560, 46344993024, 45021427712, 43692810624, 42359141760,
  41020421120, 39676648704, 38327824512, 36973948544, 35615020800, 34251041280, 32882009984, 31507926912, 30128792064, 28744605440,
  27355367040, 25961076864, 24561734912, 23157341184, 21747895680, 20333398400, 18913849344, 17489248512, 16059595904, 14624891520,
  13185135360, 11740327424, 10290467712, 8835556224, 7375592960, 5910577920, 4440511104, 2965392512, 1485222144, 0]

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
[0, 212502798, 424286015, 635349650, 845693702, 1055318172, 1264223059, 1472408364, 1679874088, 1886620232,
  2092646797, 2297953784, 2502541195, 2706409032, 2909557297, 3111985993, 3313695122, 3514684688, 3714954694, 3914505144,
  4113336041, 4311447390, 4508839196, 4705511463, 4901464196, 5096697401, 5291211083, 5485005248, 5678079902, 5870435051,
  6062070702, 6252986861, 6443183535, 6632660732, 6821418458, 7009456722, 7196775530, 7383374891, 7569254812, 7754415301,
  7938856366, 8122578015, 8305580257, 8487863099, 8669426550, 8850270617, 9030395309, 9209800633, 9388486597, 9566453209,
  9743700476, 9920228405, 10096037003, 10271126276, 10445496231, 10619146874, 10792078210, 10964290244, 11135782980, 11306556422,
  11476610574, 11645945437, 11814561014, 11982457305, 12149634310, 12316092028, 12481830457, 12646849594, 12811149434, 12974729972,
  13137591201, 13299733111, 13461155693, 13621858934, 13781842821, 13941107339, 14099652472, 14257478201, 14414584509, 14570971375,
  14726638780, 14881586702, 15035815121, 15189324014, 15342113359, 15494183134, 15645533316, 15796163883, 15946074812, 16095266081,
  16243737669, 16391489553, 16538521713, 16684834128, 16830426778, 16975299644, 17119452707, 17262885949, 17405599354, 17547592905,
  17688866587, 17829420387, 17969254291, 18108368287, 18246762365, 18384436515, 18521390729, 18657625000, 18793139323, 18927933692,
  19062008105, 19195362560, 19327997057, 19459911597, 19591106182, 19721580817, 19851335507, 19980370259, 20108685082, 20236279986,
  20363154983, 20489310085, 20614745308, 20739460668, 20863456182, 20986731869, 21109287750, 21231123847, 21352240183, 21472636783,
  21592313672, 21711270878, 21829508429, 21947026354, 22063824684, 22179903450, 22295262685, 22409902423, 22523822698, 22637023545,
  22749505000, 22861267101, 22972309884, 23082633388, 23192237652, 23301122714, 23409288614, 23516735391, 23623463086, 23729471738,
  23834761387, 23939332073, 24043183835, 24146316713, 24248730746, 24350425972, 24451402430, 24551660156, 24651199186, 24750019556,
  24848121299, 24945504449, 25042169037, 25138115093, 25233342646, 25327851722, 25421642345, 25514714538, 25607068321, 25698703712,
  25789620726, 25879819375, 25969299668, 26058061611, 26146105207, 26233430455, 26320037349, 26405925881, 26491096038, 26575547802,
  26659281150, 26742296054, 26824592482, 26906170394, 26987029746, 27067170486, 27146592557, 27225295894, 27303280425, 27380546070,
  27457092740, 27532920339, 27608028760, 27682417888, 27756087596, 27829037746, 27901268190, 27972778767, 28043569302, 28113639606,
  28182989475, 28251618689, 28319527010, 28386714217, 28453180108, 28518924499, 28583947221, 28648248122, 28711827065, 28774683935,
  28836818625, 28898231045, 28958921119, 29018888785, 29078133994, 29136656711, 29194456914, 29251534593, 29307889750, 29363522398,
  29418432563, 29472620281, 29526085598, 29578828571, 29630849266, 29682147760, 29732724137, 29782578491, 29831710924, 29880121546,
  29927810474, 29974777834, 30021023757, 30066548381, 30111351851, 30155434317, 30198795936, 30241436868, 30283357279, 30324557339,
  30365037222, 30404797106, 30443837173, 30482157613, 30519758627, 30556640419, 30592803193, 30628247155, 30662972511, 30696979468,
  30730268231, 30762839005, 30794692000, 30825827424, 30856245483, 30885946380, 30914930317, 30943197491, 30970748096, 30997582324,
  31023700362, 31049102393, 31073788596, 31097759143, 31121014203, 31143553938, 31165378505, 31186488053, 31206882728, 31226562669,
  31245528007, 31263778865, 31281315356, 31298137584, 31314245645, 31329639624, 31344319595, 31358285620, 31371537751, 31384076029,
  31395900481, 31407011121, 31417407950, 31427090956, 31436060113, 31444315378, 31451856694, 31458683987, 31464797165, 31470196119,
  31474880721, 31478850827, 31482106270, 31484646865, 31486472404, 31487582658, 31487977375, 31487656280, 31486619073, 31484865428,
  31482394993, 31479207389, 31475302207, 31470679010, 31465337329, 31459276664, 31452496482, 31444996213, 31436775251, 31427832951,
  31418168629, 31407781557, 31396670965, 31384836035, 31372275902, 31358989649, 31344976306, 31330234843, 31314764172, 31298563139,
  31281630521, 31263965022, 31245565268, 31226429800, 31206557066, 31185945416, 31164593088, 31142498200, 31119658736, 31096072527,
  31071737228, 31046650284, 31020813818, 30994229998, 30966900873, 30938828328, 30910014296, 30880460673, 30850170038, 30819143610,
  30787383214, 30754890641, 30721667642, 30687715932, 30653037188, 30617633050, 30581505121, 30544654921, 30507083978, 30468793781,
  30429785784, 30390061401, 30349622009, 30308468898, 30266603370, 30224026687, 30180740074, 30136744716, 30092041710, 30046632164,
  30000517147, 29953697689, 29906174780, 29857949371, 29809022373, 29759394655, 29709066995, 29658040182, 29606314964, 29553892050,
  29500772104, 29446955751, 29392444248, 29337239368, 29281341475, 29224751005, 29167468235, 29109493397, 29050826796, 28991468573,
  28931418823, 28870678326, 28809247078, 28747125027, 28684312073, 28620808068, 28556612814, 28491726063, 28426147649, 28359877221,
  28292914376, 28225258657, 28156909692, 28087866915, 28018129705, 27947697526, 27876569641, 27804745696, 27732224979, 27659006567,
  27585089475, 27510472653, 27435154987, 27359135456, 27282412811, 27204985731, 27126852826, 27048012633, 26968463786, 26888204669,
  26807233586, 26725548761, 26643148600, 26560031295, 26476194550, 26391636399, 26306354687, 26220346990, 26133611102, 26046144370,
  25957944435, 25869008384, 25779333489, 25688916821, 25597755314, 25505845804, 25413184963, 25319769294, 25225595181, 25130658854,
  25034956383, 24938483686, 24841236465, 24743210422, 24644400869, 24544802906, 24444411416, 24343221044, 24241226183, 24138420964,
  24034799227, 23930354510, 23825080022, 23718968705, 23612013003, 23504204941, 23395536092, 23285997527, 23175579765, 23064272718,
  22952065618, 22838946967, 22724904347, 22609924351, 22493992429, 22377092685, 22259207632, 22140317829, 22020401432, 21899433530,
  21777384426, 21654859674, 21531867196, 21408393613, 21284419941, 21159954121, 21034993272, 20909628090, 20783684274, 20657242111,
  20530298588, 20402850653, 20274895210, 20146429122, 20017449206, 19887952237, 19757929039, 19627382200, 19496308352, 19364704077,
  19232565908, 19099890326, 18966667568, 18832900207, 18698584562, 18563716907, 18428293434, 18292303820, 18155750626, 18018629886,
  17880937546, 17742669497, 17603821564, 17464389503, 17324368998, 17183748736, 17042531189, 16900711819, 16758286007, 16615249053,
  16471596176, 16327410282, 16182759749, 16037463239, 15891530364, 15744940845, 15597689182, 15449785161, 15301207695, 15151950991,
  15002104165, 14851566025, 14700330390, 14548390984, 14395741369, 14242374990, 14088285170, 13933482206, 13777941935, 13621657236,
  13464620793, 13306843161, 13148298659, 12988979498, 12828896386, 12668022385, 12506406688, 12344002436, 12180781373, 12016734494,
  11851852521, 11686125958, 11519565915, 11352141481, 11183842374, 11014658054, 10844577640, 10673612444, 10501728452, 10328913807,
  10155156321, 9980477736, 9804848902, 9628204436, 9450584886, 9271963780, 9092304003, 8911631414, 8729885853, 8547102744,
  8363207692, 8178221898, 7992116570, 7804870885, 7616468933, 7426886441, 7236097932, 7044084509, 6850822537, 6656287516,
  6460455722, 6263294844, 6064800846, 5864918397, 5663615668, 5460859101, 5256612962, 5050839056, 4843497603, 4634545048,
  4423935966, 4211621018, 3997558758, 3781677322, 3563914912, 3344204499, 3122472561, 2898638409, 2672613618, 2444299626,
  2213590873, 1980356264, 1744454834, 1505724481, 1263975619, 1018985727, 770483145, 518136095, 261524110, 0]

private def eVec130 : List Nat :=
[0, 7495267, 14971433, 22428322, 29865761, 37283576, 44681598, 52059654, 59417574, 66755192,
  74072338, 81368846, 88644551, 95899288, 103132894, 110345206, 117536064, 124705307, 131852776, 138978312,
  146081759, 153162960, 160221761, 167258008, 174271548, 181262229, 188229901, 195174414, 202095619, 208993369,
  215867517, 222717919, 229544430, 236346907, 243125208, 249879192, 256608718, 263313649, 269993846, 276649172,
  283279493, 289884673, 296464579, 303019079, 309548042, 316051336, 322528834, 328980408, 335405929, 341805273,
  348178314, 354524930, 360844996, 367138393, 373404999, 379644695, 385857363, 392042886, 398201146, 404332031,
  410435425, 416511215, 422559290, 428579539, 434571853, 440536123, 446472240, 452380100, 458259597, 464110625,
  469933083, 475726867, 481491877, 487228013, 492935176, 498613268, 504262192, 509881852, 515472154, 521033005,
  526564311, 532065982, 537537928, 542980058, 548392286, 553774525, 559126689, 564448692, 569740453, 575001888,
  580232917, 585433459, 590603435, 595742768, 600851382, 605929200, 610976148, 615992153, 620977144, 625931049,
  630853799, 635745325, 640605559, 645434436, 650231890, 654997858, 659732276, 664435083, 669106218, 673745622,
  678353237, 682929006, 687472872, 691984781, 696464680, 700912515, 705328235, 709711791, 714063132, 718382211,
  722668981, 726923396, 731145412, 735334985, 739492072, 743616633, 747708626, 751768013, 755794757, 759788819,
  763750164, 767678758, 771574567, 775437557, 779267699, 783064960, 786829312, 790560727, 794259177, 797924637,
  801557080, 805156483, 808722823, 812256078, 815756226, 819223249, 822657126, 826057840, 829425375, 832759713,
  836060841, 839328744, 842563410, 845764826, 848932981, 852067867, 855169472, 858237791, 861272814, 864274537,
  867242954, 870178061, 873079855, 875948332, 878783493, 881585335, 884353860, 887089069, 889790964, 892459548,
  895094825, 897696800, 900265479, 902800868, 905302974, 907771807, 910207375, 912609688, 914978758, 917314595,
  919617213, 921886624, 924122844, 926325886, 928495767, 930632503, 932736112, 934806612, 936844022, 938848361,
  940819651, 942757911, 944663165, 946535436, 948374745, 950181119, 951954581, 953695158, 955402876, 957077762,
  958719844, 960329151, 961905711, 963449556, 964960717, 966439228, 967885125, 969298444, 970679222, 972027498,
  973343314, 974626711, 975877732, 977096421, 978282824, 979436988, 980558961, 981648791, 982706529, 983732226,
  984725935, 985687710, 986617605, 987515676, 988381979, 989216572, 990019515, 990790867, 991530688, 992239040,
  992915985, 993561588, 994175911, 994759022, 995310985, 995831867, 996321736, 996780661, 997208710, 997605954,
  997972464, 998308310, 998613566, 998888304, 999132598, 999346521, 999530150, 999683559, 999806824, 999900024,
  999963234, 999996533, 1000000000, 999973714, 999917754, 999832200, 999717134, 999572637, 999398790, 999195676,
  998963377, 998701977, 998411559, 998092207, 997744006, 997367041, 996961396, 996527158, 996064413, 995573247,
  995053746, 994505999, 993930092, 993326113, 992694151, 992034294, 991346630, 990631249, 989888239, 989117691,
  988319693, 987494337, 986641713, 985761910, 984855020, 983921134, 982960343, 981972737, 980958410, 979917452,
  978849955, 977756011, 976635713, 975489152, 974316423, 973117616, 971892824, 970642142, 969365660, 968063474,
  966735675, 965382357, 964003613, 962599538, 961170223, 959715763, 958236251, 956731782, 955202447, 953648343,
  952069561, 950466196, 948838342, 947186092, 945509541, 943808781, 942083907, 940335013, 938562192, 936765539,
  934945146, 933101107, 931233517, 929342469, 927428056, 925490372, 923529510, 921545564, 919538627, 917508792,
  915456153, 913380802, 911282915, 909162664, 907020222, 904855759, 902669445, 900461448, 898231935, 895981071,
  893709020, 891415946, 889102010, 886767372, 884412192, 882036628, 879640837, 877224974, 874789194, 872333649,
  869858492, 867363874, 864849945, 862316852, 859764744, 857193766, 854604065, 851995783, 849369064, 846724049,
  844060880, 841379696, 838680636, 835963836, 833229434, 830477565, 827708364, 824921962, 822118494, 819298090,
  816460881, 813606995, 810736562, 807849707, 804946559, 802027241, 799091878, 796140595, 793173513, 790190753,
  787192437, 784178684, 781149612, 778105341, 775045986, 771971663, 768882488, 765778575, 762660038, 759526988,
  756379538, 753217797, 750041878, 746851887, 743647934, 740430125, 737198568, 733953368, 730694631, 727422460,
  724136958, 720838228, 717526373, 714201492, 710863686, 707513055, 704149697, 700773710, 697385192, 693984237,
  690570944, 687145405, 683707716, 680257969, 676796258, 673322675, 669837310, 666340256, 662831600, 659311434,
  655779845, 652236920, 648682749, 645117416, 641541007, 637953609, 634355305, 630746180, 627126316, 623495796,
  619854702, 616203116, 612541118, 608868788, 605186206, 601493451, 597790601, 594077733, 590354924, 586622252,
  582879792, 579127619, 575365808, 571594433, 567813567, 564023285, 560223657, 556414756, 552596654, 548769421,
  544933127, 541087842, 537233635, 533370575, 529498730, 525618167, 521728955, 517831158, 513924843, 510010076,
  506086922, 502163768, 498240614, 494317460, 490394306, 486471152, 482547998, 478624844, 474701690, 470778536,
  466855382, 462932228, 459009074, 455085920, 451162766, 447239612, 443316458, 439393304, 435470150, 431546996,
  427623842, 423700688, 419777534, 415854380, 411931226, 408008072, 404084918, 400161764, 396238610, 392315456,
  388392302, 384469148, 380545994, 376622840, 372699686, 368776532, 364853378, 360930224, 357007070, 353083916,
  349160762, 345237608, 341314454, 337391300, 333468146, 329544992, 325621838, 321698684, 317775530, 313852376,
  309929222, 306006068, 302082914, 298159760, 294236606, 290313452, 286390298, 282467144, 278543990, 274620836,
  270697682, 266774528, 262851374, 258928220, 255005066, 251081912, 247158758, 243235604, 239312450, 235389296,
  231466142, 227542988, 223619834, 219696680, 215773525, 211850370, 207927215, 204004060, 200080905, 196157750,
  192234595, 188311440, 184388285, 180465130, 176541975, 172618820, 168695665, 164772510, 160849355, 156926200,
  153003045, 149079890, 145156735, 141233580, 137310425, 133387270, 129464115, 125540960, 121617805, 117694650,
  113771495, 109848340, 105925185, 102002030, 98078875, 94155720, 90232565, 86309410, 82386255, 78463100,
  74539945, 70616790, 66693635, 62770480, 58847325, 54924170, 51001015, 47077860, 43154705, 39231550,
  35308395, 31385240, 27462085, 23538930, 19615775, 15692620, 11769465, 7846310, 3923155, 0]

private def u130 : List Nat :=
[0, 212502799, 424286016, 635349651, 845693703, 1055318173, 1264223060, 1472408365, 1679874089, 1886620233,
  2092646798, 2297953785, 2502541196, 2706409033, 2909557298, 3111985994, 3313695124, 3514684690, 3714954696, 3914505146,
  4113336043, 4311447392, 4508839198, 4705511465, 4901464198, 5096697403, 5291211085, 5485005250, 5678079904, 5870435053,
  6062070704, 6252986864, 6443183538, 6632660735, 6821418461, 7009456725, 7196775533, 7383374894, 7569254815, 7754415304,
  7938856369, 8122578018, 8305580260, 8487863102, 8669426553, 8850270620, 9030395312, 9209800636, 9388486601, 9566453213,
  9743700480, 9920228409, 10096037007, 10271126280, 10445496235, 10619146878, 10792078214, 10964290248, 11135782984, 11306556426,
  11476610578, 11645945441, 11814561018, 11982457309, 12149634314, 12316092032, 12481830462, 12646849599, 12811149439, 12974729977,
  13137591206, 13299733116, 13461155698, 13621858939, 13781842826, 13941107344, 14099652477, 14257478206, 14414584514, 14570971380,
  14726638785, 14881586707, 15035815126, 15189324019, 15342113364, 15494183139, 15645533322, 15796163889, 15946074818, 16095266087,
  16243737675, 16391489559, 16538521719, 16684834134, 16830426784, 16975299650, 17119452713, 17262885955, 17405599360, 17547592911,
  17688866593, 17829420393, 17969254297, 18108368293, 18246762371, 18384436521, 18521390735, 18657625006, 18793139330, 18927933699,
  19062008112, 19195362567, 19327997064, 19459911604, 19591106189, 19721580824, 19851335514, 19980370266, 20108685089, 20236279993,
  20363154990, 20489310092, 20614745315, 20739460675, 20863456189, 20986731876, 21109287757, 21231123854, 21352240190, 21472636790,
  21592313679, 21711270885, 21829508436, 21947026361, 22063824692, 22179903458, 22295262693, 22409902431, 22523822706, 22637023553,
  22749505008, 22861267109, 22972309892, 23082633396, 23192237660, 23301122722, 23409288622, 23516735399, 23623463094, 23729471746,
  23834761395, 23939332081, 24043183843, 24146316721, 24248730754, 24350425980, 24451402438, 24551660164, 24651199194, 24750019564,
  24848121307, 24945504457, 25042169045, 25138115101, 25233342654, 25327851730, 25421642353, 25514714546, 25607068330, 25698703721,
  25789620735, 25879819384, 25969299677, 26058061620, 26146105216, 26233430464, 26320037358, 26405925890, 26491096047, 26575547811,
  26659281159, 26742296063, 26824592491, 26906170403, 26987029755, 27067170495, 27146592566, 27225295903, 27303280434, 27380546079,
  27457092749, 27532920348, 27608028769, 27682417897, 27756087605, 27829037755, 27901268199, 27972778776, 28043569311, 28113639615,
  28182989484, 28251618698, 28319527019, 28386714226, 28453180117, 28518924508, 28583947230, 28648248131, 28711827074, 28774683944,
  28836818634, 28898231054, 28958921128, 29018888794, 29078134003, 29136656720, 29194456923, 29251534602, 29307889759, 29363522407,
  29418432572, 29472620290, 29526085607, 29578828580, 29630849275, 29682147769, 29732724146, 29782578500, 29831710933, 29880121555,
  29927810483, 29974777843, 30021023766, 30066548390, 30111351860, 30155434326, 30198795945, 30241436877, 30283357288, 30324557348,
  30365037231, 30404797115, 30443837182, 30482157622, 30519758636, 30556640428, 30592803202, 30628247164, 30662972520, 30696979477,
  30730268240, 30762839014, 30794692009, 30825827433, 30856245492, 30885946389, 30914930326, 30943197500, 30970748105, 30997582333,
  31023700371, 31049102402, 31073788605, 31097759152, 31121014212, 31143553947, 31165378514, 31186488062, 31206882737, 31226562678,
  31245528016, 31263778874, 31281315365, 31298137593, 31314245654, 31329639633, 31344319604, 31358285629, 31371537760, 31384076038,
  31395900490, 31407011130, 31417407959, 31427090965, 31436060122, 31444315387, 31451856703, 31458683996, 31464797174, 31470196128,
  31474880730, 31478850836, 31482106279, 31484646874, 31486472413, 31487582667, 31487977384, 31487656289, 31486619082, 31484865437,
  31482395002, 31479207398, 31475302216, 31470679019, 31465337338, 31459276673, 31452496491, 31444996222, 31436775260, 31427832960,
  31418168638, 31407781566, 31396670974, 31384836044, 31372275911, 31358989658, 31344976315, 31330234852, 31314764181, 31298563148,
  31281630530, 31263965031, 31245565277, 31226429809, 31206557075, 31185945425, 31164593097, 31142498209, 31119658745, 31096072536,
  31071737237, 31046650293, 31020813827, 30994230007, 30966900882, 30938828337, 30910014305, 30880460682, 30850170047, 30819143619,
  30787383223, 30754890650, 30721667651, 30687715940, 30653037196, 30617633058, 30581505129, 30544654929, 30507083986, 30468793789,
  30429785792, 30390061409, 30349622017, 30308468906, 30266603378, 30224026695, 30180740082, 30136744724, 30092041718, 30046632172,
  30000517155, 29953697697, 29906174788, 29857949379, 29809022381, 29759394663, 29709067003, 29658040190, 29606314972, 29553892058,
  29500772112, 29446955759, 29392444256, 29337239376, 29281341483, 29224751013, 29167468243, 29109493405, 29050826804, 28991468581,
  28931418831, 28870678334, 28809247086, 28747125035, 28684312080, 28620808075, 28556612821, 28491726070, 28426147656, 28359877228,
  28292914383, 28225258664, 28156909699, 28087866922, 28018129712, 27947697533, 27876569648, 27804745703, 27732224986, 27659006574,
  27585089482, 27510472660, 27435154994, 27359135463, 27282412818, 27204985738, 27126852833, 27048012640, 26968463793, 26888204676,
  26807233593, 26725548768, 26643148607, 26560031302, 26476194557, 26391636406, 26306354694, 26220346996, 26133611108, 26046144376,
  25957944441, 25869008390, 25779333495, 25688916827, 25597755320, 25505845810, 25413184969, 25319769300, 25225595187, 25130658860,
  25034956389, 24938483692, 24841236471, 24743210428, 24644400875, 24544802912, 24444411422, 24343221050, 24241226189, 24138420970,
  24034799233, 23930354516, 23825080028, 23718968711, 23612013009, 23504204947, 23395536098, 23285997533, 23175579770, 23064272723,
  22952065623, 22838946972, 22724904352, 22609924356, 22493992434, 22377092690, 22259207637, 22140317834, 22020401437, 21899433535,
  21777384431, 21654859679, 21531867201, 21408393618, 21284419946, 21159954126, 21034993277, 20909628095, 20783684279, 20657242116,
  20530298593, 20402850658, 20274895215, 20146429127, 20017449211, 19887952242, 19757929043, 19627382204, 19496308356, 19364704081,
  19232565912, 19099890330, 18966667572, 18832900211, 18698584566, 18563716911, 18428293438, 18292303824, 18155750630, 18018629890,
  17880937550, 17742669501, 17603821568, 17464389507, 17324369002, 17183748740, 17042531193, 16900711823, 16758286011, 16615249057,
  16471596180, 16327410286, 16182759753, 16037463243, 15891530368, 15744940848, 15597689185, 15449785164, 15301207698, 15151950994,
  15002104168, 14851566028, 14700330393, 14548390987, 14395741372, 14242374993, 14088285173, 13933482209, 13777941938, 13621657239,
  13464620796, 13306843164, 13148298662, 12988979501, 12828896389, 12668022388, 12506406691, 12344002439, 12180781376, 12016734497,
  11851852524, 11686125961, 11519565918, 11352141483, 11183842376, 11014658056, 10844577642, 10673612446, 10501728454, 10328913809,
  10155156323, 9980477738, 9804848904, 9628204438, 9450584888, 9271963782, 9092304005, 8911631416, 8729885855, 8547102746,
  8363207694, 8178221900, 7992116572, 7804870887, 7616468935, 7426886443, 7236097934, 7044084511, 6850822539, 6656287518,
  6460455724, 6263294845, 6064800847, 5864918398, 5663615669, 5460859102, 5256612963, 5050839057, 4843497604, 4634545049,
  4423935967, 4211621019, 3997558759, 3781677323, 3563914913, 3344204500, 3122472562, 2898638410, 2672613619, 2444299627,
  2213590874, 1980356265, 1744454835, 1505724482, 1263975620, 1018985728, 770483146, 518136096, 261524111, 0]

private def c170_out : List Nat :=
[0, 178562810, 356523284, 533881413, 710637189, 886790604, 1062341650, 1237290321, 1411636610, 1585380512,
  1758522021, 1931061132, 2102997841, 2274332144, 2445064037, 2615193516, 2784720578, 2953645220, 3121967439, 3289687232,
  3456804596, 3623319528, 3789232026, 3954542087, 4119249708, 4283354886, 4446857618, 4609757901, 4772055730, 4933751102,
  5094844012, 5255334455, 5415222425, 5574507917, 5733190923, 5891271437, 6048749450, 6205624953, 6361897936, 6517568388,
  6672636298, 6827101652, 6980964436, 7134224635, 7286882232, 7438937209, 7590389546, 7741239221, 7891486212, 8041130494,
  8190172041, 8338610824, 8486446813, 8633679975, 8780310275, 8926337675, 9071762136, 9216583615, 9360802068, 9504417446,
  9647429698, 9789838770, 9931644605, 10072847142, 10213446317, 10353442061, 10492834303, 10631622966, 10769807970, 10907389230,
  11044366657, 11180740156, 11316509627, 11451674965, 11586236058, 11720192790, 11853545037, 11986292669, 12118435549, 12249973532,
  12380906464, 12511234184, 12640956520, 12770073311, 12898584404, 13026489658, 13153788945, 13280482144, 13406569143, 13532049839,
  13656924137, 13781191950, 13904853200, 14027907815, 14150355731, 14272196892, 14393431250, 14514058762, 14634079394, 14753493118,
  14872299913, 14990499764, 15108092662, 15225078606, 15341457598, 15457229649, 15572394774, 15686952994, 15800904337, 15914248836,
  16026986529, 16139117460, 16250641676, 16361559230, 16471870180, 16581574587, 16690672517, 16799164041, 16907049232, 17014328169,
  17121000934, 17227067612, 17332528292, 17437383066, 17541632031, 17645275286, 17748312933, 17850745077, 17952571825, 18053793289,
  18154409582, 18254420819, 18353827116, 18452628593, 18550825371, 18648417573, 18745405323, 18841788747, 18937567973, 19032743129,
  19127314345, 19221281752, 19314645482, 19407405667, 19499562439, 19591115932, 19682066279, 19772413614, 19862158071, 19951299784,
  20039838885, 20127775508, 20215109784, 20301841846, 20387971824, 20473499849, 20558426049, 20642750552, 20726473484, 20809594970,
  20892115132, 20974034092, 21055351969, 21136068883, 21216184958, 21295700314, 21374615069, 21452929337, 21530643229, 21607756853,
  21684270313, 21760183709, 21835497140, 21910210701, 21984324482, 22057838569, 22130753043, 22203067979, 22274783448, 22345899516,
  22416416243, 22486333684, 22555651887, 22624370895, 22692490745, 22760011467, 22826933085, 22893255617, 22958979074, 23024103462,
  23088628778, 23152555012, 23215882146, 23278610154, 23340739001, 23402268643, 23463199029, 23523530097, 23583261776, 23642393986,
  23700926636, 23758859626, 23816192844, 23872926169, 23929059469, 23984592599, 24039525403, 24093857712, 24147589345, 24200720109,
  24253249795, 24305178183, 24356505038, 24407230109, 24457353132, 24506873827, 24555791897, 24604107029, 24651818893, 24698927141,
  24745431408, 24791331308, 24836626437, 24881316370, 24925400662, 24968878845, 25011750430, 25054014904, 25095671729, 25136720341,
  25177160150, 25216990538, 25256210857, 25294820430, 25332818549, 25370204470, 25406977416, 25443136572, 25478681084, 25513610056,
  25547922547, 25581617571, 25614694091, 25647151016, 25678987197, 25710201421, 25740792408, 25770758799, 25800099154, 25828811936,
  25856895499, 25884348067, 25911171071, 25937365922, 25962934376, 25987878338, 26012199148, 26035898125, 26058976547, 26081435697,
  26103276841, 26124501225, 26145110077, 26165104580, 26184485926, 26203255288, 26221413820, 26238962657, 26255902890, 26272235564,
  26287961759, 26303082591, 26317599047, 26331512070, 26344822694, 26357531905, 26369640699, 26381150195, 26392061293, 26402374847,
  26412091720, 26421212814, 26429738953, 26437670943, 26445009571, 26451755603, 26457909787, 26463472882, 26468445626, 26472828709,
  26476622800, 26479828579, 26482446707, 26484477888, 26485922742, 26486781774, 26487055534, 26486744550, 26485849882, 26484371557,
  26482310075, 26479665914, 26476439534, 26472631371, 26468241842, 26463271342, 26457720244, 26451588867, 26444877541, 26437586575,
  26429716257, 26421266852, 26412238602, 26402631691, 26392446318, 26381682657, 26370340861, 26358421059, 26345923318, 26332847720,
  26319194323, 26304963161, 26290154243, 26274767555, 26258803056, 26242260681, 26225140299, 26207441794, 26189165023, 26170309819,
  26150875986, 26130863301, 26110272032, 26089102846, 26067355340, 26045029169, 26022123872, 25998638957, 25974573993, 25949928428,
  25924701679, 25898893690, 25872503810, 25845531356, 25817975611, 25789835826, 25761111217, 25731800964, 25701904315, 25671420378,
  25640348225, 25608686891, 25576435478, 25543592942, 25510158200, 25476130238, 25441507889, 25406290282, 25370476277, 25334064573,
  25297053824, 25259442637, 25221229572, 25182413262, 25142992166, 25102964692, 25062329196, 25021083978, 24979227415, 24936757695,
  24893672944, 24849971229, 24805650756, 24760709570, 24715145342, 24668955996, 24622139313, 24574692866, 24526614397, 24477901306,
  24428551216, 24378561327, 24327928981, 24276651364, 24224725557, 24172148564, 24118917265, 24065028406, 24010478643, 23955264511,
  23899382421, 23842828666, 23785599370, 23727690656, 23669098344, 23609818090, 23549845380, 23489175514, 23427803594, 23365724519,
  23302932958, 23239423346, 23175189860, 23110226464, 23044526737, 22978083929, 22910890936, 22842940261, 22774223976, 22704733678,
  22634460430, 22563394726, 22491526341, 22418844278, 22345336647, 22270990506, 22195791672, 22119724435, 22042771204, 21964911976,
  21886122681, 21806945585, 21727378948, 21647482609, 21567283814, 21486688142, 21405693789, 21324294668, 21242493203, 21160287535,
  21077675783, 20994656048, 20911222022, 20827376156, 20743116489, 20658441040, 20573347806, 20487830243, 20401881721, 20315509282,
  20228720053, 20141493423, 20053822533, 19965723930, 19877190723, 19788225451, 19698849803, 19609028004, 19518752910, 19428027013,
  19336857740, 19245232886, 19153150021, 19060606677, 18967600376, 18874128598, 18780193898, 18685793726, 18590920329, 18495571051,
  18399748480, 18303449927, 18206683313, 18109435255, 18011686767, 17913445787, 17814709432, 17715568394, 17615848370, 17515629644,
  17414909200, 17313683983, 17211950894, 17109706792, 17006948492, 16903672765, 16799870432, 16695544078, 16590690331, 16485305770,
  16379386924, 16272930271, 16165926044, 16058376813, 15950278892, 15841628551, 15732421979, 15622648850, 15512311718, 15401406616,
  15289929483, 15177876207, 15065242609, 14952024440, 14838217380, 14723810110, 14608805098, 14493197801, 14376983595, 14260157775,
  14142715554, 14024739833, 13906298985, 13787211665, 13667487481, 13547106147, 13426062157, 13304365292, 13181994458, 13058943855,
  12935302593, 12810969473, 12685938307, 12560202812, 12433756543, 12306592937, 12178705309, 12050103948, 11920764684, 11790680386,
  11659843730, 11528265262, 11395919293, 11262798023, 11128912151, 10994234728, 10858814938, 10722605911, 10585579380, 10447726328,
  10309037466, 10169503286, 10029134885, 9887901339, 9745792353, 9602797372, 9458905502, 9314128038, 9168430952, 9021802371,
  8874230089, 8725735831, 8576290428, 8425828479, 8274390512, 8121950034, 7968469908, 7813975971, 7658408039, 7501801511,
  7344081965, 7185270575, 7025338520, 6864264946, 6702033912, 6538621110, 6374001027, 6208154727, 6041058535, 5872687909,
  5703019077, 5532019679, 5359685626, 5185961530, 5010815502, 4834213916, 4656120968, 4476498384, 4295306300, 4112501068,
  3928037160, 3741865125, 3553943390, 3364199951, 3172572852, 2978994885, 2783392324, 2585684243, 2385781941, 2183586531,
  1978992062, 1771866963, 1562069671, 1349437316, 1133779290, 914871639, 692440555, 466150677, 235574377, 0]

private def c171_out : List Nat :=
[0, 177235205, 353872988, 529913353, 705356304, 880201846, 1054449984, 1228100723, 1401154069, 1573610028,
  1745468606, 1916729809, 2087393644, 2257460118, 2426929238, 2595801010, 2764075441, 2931752538, 3098832308, 3265314758,
  3431199895, 3596487724, 3761178252, 3925271485, 4088767428, 4251666087, 4413967466, 4575671570, 4736778403, 4897287967,
  5057200266, 5216515301, 5375233073, 5533353582, 5690876828, 5847802809, 6004131523, 6159862966, 6314997133, 6469534018,
  6623473614, 6776815912, 6929560902, 7081708572, 7233258909, 7384211898, 7534567523, 7684325765, 7833486603, 7982050015,
  8130015976, 8277384459, 8424155435, 8570328872, 8715904735, 8860882988, 9005263590, 9149046499, 9292231669, 9434819051,
  9576808592, 9718200237, 9858993926, 9999189595, 10138787177, 10277786601, 10416187790, 10553990665, 10691195139, 10827801123,
  10963808521, 11099217232, 11234027149, 11368238159, 11501850143, 11634862974, 11767276519, 11899090637, 12030305179, 12160919987,
  12290934893, 12420349740, 12549164378, 12677378669, 12804992487, 12932005713, 13058418238, 13184229961, 13309440788, 13434050633,
  13558059417, 13681467070, 13804273529, 13926478737, 14048082645, 14169085211, 14289486399, 14409286181, 14528484533, 14647081439,
  14765076889, 14882470878, 14999263408, 15115454486, 15231044124, 15346032341, 15460419161, 15574204614, 15687388735, 15799971563,
  15911953141, 16023333519, 16134112749, 16244290888, 16353867997, 16462844142, 16571219391, 16678993817, 16786167497, 16892740510,
  16998712940, 17104084873, 17208856398, 17313027609, 17416598602, 17519569474, 17621940325, 17723711262, 17824882389, 17925453814,
  18025425647, 18124798000, 18223570986, 18321744720, 18419319319, 18516294901, 18612671585, 18708449491, 18803628742, 18898209459,
  18992191766, 19085575786, 19178361643, 19270549462, 19362139367, 19453131484, 19543525937, 19633322850, 19722522347, 19811124552,
  19899129588, 19986537578, 20073348642, 20159562901, 20245180475, 20330201481, 20414626036, 20498454254, 20581686249, 20664322132,
  20746362012, 20827806000, 20908654209, 20988906749, 21068563727, 21147625248, 21226091413, 21303962319, 21381238060, 21457918726,
  21534004406, 21609495184, 21684391140, 21758692350, 21832398884, 21905510807, 21978028180, 22049951058, 22121279491, 22192013524,
  22262153194, 22331698535, 22400649573, 22469006328, 22536768814, 22603937038, 22670511002, 22736490701, 22801876123, 22866667247,
  22930864046, 22994466483, 23057474513, 23119888084, 23181707134, 23242931591, 23303561375, 23363596396, 23423036554, 23481881740,
  23540131832, 23597786700, 23654846202, 23711310185, 23767178484, 23822450921, 23877127306, 23931207437, 23984691097, 24037578058,
  24089868075, 24141560891, 24192656232, 24243153811, 24293053323, 24342354448, 24391056848, 24439160169, 24486664037, 24533568059,
  24579871825, 24625574904, 24670676843, 24715177170, 24759075389, 24802370980, 24845063400, 24887152081, 24928636427, 24969515815,
  25009789594, 25049457082, 25088517566, 25126970300, 25164814503, 25202049357, 25238674006, 25274687552, 25310089053, 25344877521,
  25379051919, 25412611156, 25445554083, 25477879489, 25509586095, 25540672547, 25571137406, 25600979141, 25630196113, 25658786551,
  25686751862, 25714093434, 25740812637, 25766911182, 25792390930, 25817253178, 25841499207, 25865130252, 25888147558, 25910552349,
  25932345833, 25953529199, 25974103592, 25994070165, 26013430053, 26032184372, 26050334220, 26067880650, 26084824671, 26101167327,
  26116909698, 26132052735, 26146597346, 26160544529, 26173895236, 26186650429, 26198811190, 26210378387, 26221352840, 26231735378,
  26241526871, 26250728111, 26259339871, 26267362905, 26274797949, 26281645719, 26287906943, 26293582328, 26298672533, 26303178198,
  26307099973, 26310438489, 26313194419, 26315368355, 26316960774, 26317972197, 26318403124, 26318254584, 26317526579, 26316219582,
  26314334044, 26311870397, 26308829052, 26305210399, 26301014806, 26296242622, 26290894139, 26284969663, 26278469478, 26271393846,
  26263743009, 26255517185, 26246716534, 26237341230, 26227391426, 26216867250, 26205768809, 26194096148, 26181849326, 26169028380,
  26155633322, 26141664140, 26127120798, 26112003235, 26096311365, 26080045037, 26063204114, 26045788435, 26027797811, 26009232029,
  25990090846, 25970374508, 25950083659, 25929217877, 25907776801, 25885759952, 25863166821, 25839996961, 25816249803, 25791924748,
  25767021721, 25741540056, 25715479055, 25688837987, 25661616088, 25633812559, 25605426567, 25576457345, 25546903989, 25516765557,
  25486041071, 25454729621, 25422830150, 25390341564, 25357262836, 25323592788, 25289330537, 25254474931, 25219024659, 25182978365,
  25146334647, 25109092055, 25071249213, 25032804571, 24993756530, 24954103437, 24913843585, 24872975343, 24831496892, 24789406353,
  24746701786, 24703381391, 24659443206, 24614884900, 24569704391, 24523899456, 24477467666, 24430406759, 24382714132, 24334387407,
  24285423782, 24235820597, 24185575039, 24134684189, 24083145051, 24030954506, 23978109303, 23924606100, 23870441435, 23815611723,
  23760113262, 23703942182, 23647094611, 23589566376, 23531353143, 23472450405, 23412853473, 23352557461, 23291557279, 23229847612,
  23167422908, 23104277360, 23040404952, 22975799281, 22910453619, 22844360885, 22777513609, 22709903889, 22641523353, 22572363099,
  22502413657, 22431664843, 22360105704, 22287724400, 22214508046, 22140442520, 22065512184, 21989699529, 21912984649, 21835343590,
  21757316462, 21678901533, 21600097063, 21520962891, 21441526263, 21361692757, 21281460571, 21200823617, 21119784319, 21038340818,
  20956491233, 20874233665, 20791561806, 20708478107, 20624980607, 20541067324, 20456736257, 20371980861, 20286794506, 20201184234,
  20115157172, 20028692709, 19941783986, 19854447550, 19766676510, 19678473405, 19589859924, 19500800292, 19411287365, 19321323635,
  19230916529, 19140053842, 19048733144, 18956951967, 18864707833, 18771998222, 18678825689, 18585187684, 18491076454, 18396489343,
  18301428939, 18205892553, 18109888106, 18013402215, 17916415894, 17818937081, 17720962893, 17622584022, 17523626165, 17424169606,
  17324211329, 17223748279, 17122777357, 17021295422, 16919299289, 16816785729, 16713745563, 16610181376, 16506089796, 16401467402,
  16296310723, 16190616237, 16084374177, 15977587113, 15870251359, 15762363185, 15653918780, 15544907818, 15435332853, 15325189918,
  15214474952, 15103183843, 14991312412, 14878856410, 14765811517, 14652166414, 14537923569, 14423078439, 14307626400, 14191562747,
  14074882693, 13957669139, 13839990458, 13721665305, 13602703288, 13483084121, 13362802298, 13241867600, 13120258933, 12997970497,
  12875091402, 12751520449, 12627251450, 12502278122, 12376594020, 12250192581, 12123067120, 11995227926, 11866650829, 11737328698,
  11607254209, 11476437908, 11344854106, 11212495003, 11079371298, 10945456042, 10810798419, 10675351559, 10539087195, 10401996310,
  10264069615, 10125297602, 9985691368, 9845219989, 9703873170, 9561640356, 9418510652, 9274495355, 9129560436, 8983694022,
  8836883907, 8689151816, 8540468580, 8390768798, 8240092998, 8088414687, 7935696728, 7781964958, 7627159193, 7471314831,
  7314357452, 7156308229, 6997138341, 6836826934, 6675358067, 6512707432, 6348849516, 6183765383, 6017431358, 5849822899,
  5680916234, 5510679003, 5339107117, 5166145188, 4991761327, 4815921908, 4638591127, 4459730710, 4279300793, 4097257728,
  3913555987, 3728146119, 3540986551, 3352005279, 3161140347, 2968324547, 2773484153, 2576538239, 2377398104, 2175964861,
  1972132559, 1765769627, 1556734502, 1344864314, 1129968455, 911822971, 690154054, 464626343, 234812210, 0]

private def c172_m0 : List Nat :=
[0, 175432378, 350273277, 524522722, 698180739, 871247353, 1043722589, 1215606472, 1386899028, 1557600282,
  1727710260, 1897228987, 2066156488, 2234492787, 2402237910, 2569391881, 2735954724, 2901926462, 3067307119, 3232096718,
  3396295282, 3559902832, 3722919390, 3885344976, 4047179610, 4208423312, 4369076100, 4529137992, 4688609004, 4847489152,
  5005778451, 5163476914, 5320584554, 5477101382, 5633027408, 5788362640, 5943107086, 6097260751, 6250823640, 6403795754,
  6556177095, 6707967661, 6859167449, 7009776455, 7159794671, 7309222088, 7458058694, 7606304475, 7753959415, 7901023496,
  8047496695, 8193378988, 8338670348, 8483370744, 8627480143, 8770998507, 8913925797, 9056261969, 9198006975, 9339160763,
  9479723278, 9619694461, 9759074246, 9897862565, 10036059345, 10173664506, 10310677965, 10447099631, 10582929409, 10718167198,
  10852812890, 10986866369, 11120327514, 11253196195, 11385472274, 11517155604, 11648246029, 11778743402, 11908647585, 12037958448,
  12166675870, 12294799739, 12422329955, 12549266426, 12675609068, 12801357803, 12926512561, 13051073280, 13175039904, 13298412385,
  13421190681, 13543374756, 13664964582, 13785960136, 13906361402, 14026168370, 14145381035, 14263999399, 14382023468, 14499453255,
  14616288778, 14732530059, 14848177126, 14963230012, 15077688755, 15191553400, 15304823994, 15417500589, 15529583241, 15641072011,
  15751966963, 15862268166, 15971975691, 16081089613, 16189610012, 16297536969, 16404870570, 16511610903, 16617758060, 16723312134,
  16828273223, 16932641428, 17036416850, 17139599593, 17242189764, 17344187474, 17445592833, 17546405954, 17646626952, 17746255942,
  17845293041, 17943738368, 18041592043, 18138854188, 18235524924, 18331604373, 18427092660, 18521989908, 18616296242, 18710011786,
  18803136666, 18895671007, 18987614933, 19078968570, 19169732042, 19259905472, 19349488985, 19438482702, 19526886746, 19614701237,
  19701926296, 19788562040, 19874608587, 19960066053, 20044934551, 20129214193, 20212905089, 20296007348, 20378521075, 20460446377,
  20541783363, 20622532140, 20702692810, 20782265474, 20861250228, 20939647165, 21017456373, 21094677937, 21171311941, 21247358464,
  21322817580, 21397689359, 21471973866, 21545671160, 21618781296, 21691304322, 21763240283, 21834589216, 21905351153, 21975526120,
  22045114136, 22114115215, 22182529364, 22250356583, 22317596867, 22384250204, 22450316573, 22515795948, 22580688293, 22644993563,
  22708711707, 22771842665, 22834386367, 22896342733, 22957711676, 23018493098, 23078686891, 23138292937, 23197311107, 23255741263,
  23313583256, 23370836924, 23427502094, 23483578581, 23539066186, 23593964699, 23648273897, 23701993542, 23755123382, 23807663152,
  23859612571, 23910971343, 23961739156, 24011915682, 24061500576, 24110493475, 24158893999, 24206701749, 24253916305, 24300537230,
  24346564065, 24391996330, 24436833522, 24481075115, 24524720560, 24567769281, 24610220677, 24652074120, 24693328952, 24733984486,
  24774040004, 24813494755, 24852347953, 24890598776, 24928246363, 24965289813, 25001728180, 25037560474, 25072785655, 25107402630,
  25141410249, 25174807299, 25207592501, 25239764502, 25271321864, 25302263058, 25332586448, 25362290269, 25391375889, 25419844657,
  25447697904, 25474936945, 25501563434, 25527579173, 25552985406, 25577783359, 25601974215, 25625559164, 25648539379, 25670916015,
  25692690210, 25713863057, 25734435658, 25754409097, 25773784440, 25792562735, 25810744986, 25828332154, 25845325233, 25861725255,
  25877533124, 25892749700, 25907375934, 25921412732, 25934861008, 25947721799, 25959995926, 25971684164, 25982787299, 25993306155,
  26003241480, 26012594003, 26021364436, 26029553472, 26037161785, 26044190059, 26050638961, 26056509107, 26061801096, 26066515538,
  26070653022, 26074214183, 26077199571, 26079609625, 26081444826, 26082705637, 26083393044, 26083507015, 26083047984, 26082016365,
  26080412553, 26078236922, 26075489826, 26072171597, 26068282547, 26063822934, 26058793028, 26053193079, 26047023315, 26040283942,
  26032975145, 26025097051, 26016649802, 26007633516, 25998048290, 25987894198, 25977171254, 25965879485, 25954018897, 25941589471,
  25928591164, 25915023910, 25900887618, 25886182172, 25870907392, 25855063113, 25838649145, 25821665270, 25804111247, 25785986806,
  25767292162, 25748027926, 25728193651, 25707788949, 25686813315, 25665266216, 25643147179, 25620455611, 25597190888, 25573352908,
  25548940982, 25523954388, 25498392372, 25472254148, 25445538895, 25418245758, 25390373948, 25361922538, 25332890567, 25303277036,
  25273081014, 25242301424, 25210937153, 25178987153, 25146450229, 25113325476, 25079611724, 25045307644, 25010411863, 24974922962,
  24938839474, 24902160006, 24864882994, 24827006821, 24788529820, 24749450270, 24709766525, 24669476751, 24628579056, 24587071488,
  24544952232, 24502219314, 24458870393, 24414903375, 24370316025, 24325105905, 24279270742, 24232807926, 24185715067, 24137989357,
  24089628128, 24040628559, 23990987725, 23940702625, 23889770133, 23838186995, 23785949864, 23733055276, 23679499643, 23625279261,
  23570390259, 23514828765, 23458590607, 23401671452, 23344066797, 23285771956, 23226782049, 23167091992, 23106696477, 23045589962,
  22983766650, 22921220535, 22857945228, 22793934018, 22729179841, 22663675245, 22597412352, 22530382813, 22462577754, 22393987736,
  22324602609, 22254411460, 22183402492, 22111562869, 22038878527, 21965333893, 21890911533, 21815591629, 21739350340, 21662724687,
  21585712964, 21508313440, 21430524375, 21352405608, 21273984385, 21195166285, 21115949505, 21036327956, 20956304063, 20875875967,
  20795041788, 20713799625, 20632143171, 20550074877, 20467592782, 20384694905, 20301379244, 20217639253, 20133468303, 20048873436,
  19963861779, 19878412721, 19792519403, 19706198372, 19619442737, 19532255037, 19444656962, 19356612735, 19268115213, 19179166888,
  19089775187, 18999927905, 18909622613, 18818856841, 18727628112, 18635933906, 18543776778, 18451154178, 18358058353, 18264486647,
  18170441648, 18075920668, 17980931626, 17885461141, 17789490225, 17693026818, 17596068035, 17498704570, 17400762119, 17302320965,
  17203378093, 17103930448, 17003974931, 16903508401, 16802527673, 16701029518, 16599004758, 16496455976, 16393379801, 16289772812,
  16185631539, 16080952458, 15975725804, 15869954145, 15763633796, 15656761028, 15549332028, 15441336471, 15332776912, 15223649382,
  15113949822, 15003674119, 14892818093, 14781377496, 14669348008, 14556718310, 14443490870, 14329661145, 14215224511, 14100176263,
  13984511614, 13868313466, 13751650190, 13634340443, 13516393831, 13397790069, 13278523652, 13158604360, 13038011099, 12916738069,
  12794874380, 12672318832, 12549065238, 12425107315, 12300438618, 12175052584, 12048942528, 11922118739, 11794557047, 11666250322,
  11537191239, 11407390343, 11276821946, 11145478248, 11013369948, 10880470098, 10746827880, 10612396425, 10477147466, 10341071987,
  10204160698, 10066404090, 9927813261, 9788357287, 9648025873, 9506808464, 9364694166, 9221694275, 9077774761, 8932923752,
  8787129042, 8640412356, 8492744526, 8344060149, 8194399755, 8043736849, 7892034295, 7739317930, 7585527570, 7430698614,
  7274756640, 7117722822, 6959568339, 6800272338, 6639818877, 6478183648, 6315341137, 6151272410, 5985953791, 5819360737,
  5651469477, 5482247652, 5311691171, 5139744648, 4966376192, 4791552179, 4615236803, 4437391792, 4257977281, 4076949622,
  3894263286, 3709868823, 3523724660, 3335758793, 3145909266, 2954108871, 2760283882, 2564353373, 2366228643, 2165810806,
  1962993910, 1757646383, 1549626664, 1338771882, 1124891428, 907761350, 687107838, 462595532, 233796804, 0]

private def c172_out : List Nat :=
[0, 175427703, 350263943, 524508746, 698162136, 871224139, 1043694781, 1215574087, 1386862082, 1557558792,
  1727664242, 1897178458, 2066101465, 2234433287, 2402173950, 2569323478, 2735881895, 2901849225, 3067225491, 3232010716,
  3396204923, 3559808134, 3722820370, 3885241652, 4047072000, 4208311434, 4368959972, 4529017631, 4688484428, 4847360380,
  5005645500, 5163339803, 5320443301, 5476956006, 5632877927, 5788209073, 5942949451, 6097099067, 6250657925, 6403626028,
  6556003376, 6707789968, 6858985801, 7009590871, 7159605170, 7309028689, 7457861416, 7606103338, 7753754438, 7900814698,
  8047284095, 8193162606, 8338450203, 8483146856, 8627252531, 8770767191, 8913690797, 9056023304, 9197764665, 9338914828,
  9479473738, 9619441335, 9758817555, 9897602329, 10035795584, 10173397240, 10310407214, 10446825416, 10582651750, 10717886115,
  10852528403, 10986578499, 11120036281, 11252901619, 11385174375, 11516854403, 11647941547, 11778435660, 11908336603, 12037644247,
  12166358470, 12294479161, 12422006220, 12548939555, 12675279081, 12801024721, 12926176405, 13050734071, 13174697663, 13298067133,
  13420842439, 13543023545, 13664610423, 13785603050, 13906001410, 14025805493, 14145015294, 14263630815, 14381652063, 14499079050,
  14615911793, 14732150315, 14847794644, 14962844813, 15077300862, 15191162833, 15304430774, 15417104737, 15529184779, 15640670960,
  15751563345, 15861862001, 15971567001, 16080678419, 16189196335, 16297120830, 16404451990, 16511189904, 16617334663, 16722886361,
  16827845095, 16932210965, 17035984074, 17139164525, 17241752425, 17343747885, 17445151016, 17545961930, 17646180742, 17745807567,
  17844842523, 17943285728, 18041137302, 18138397366, 18235066042, 18331143453, 18426629723, 18521524975, 18615829334, 18709542925,
  18802665872, 18895198301, 18987140337, 19078492104, 19169253727, 19259425330, 19349007036, 19437998967, 19526401246, 19614213993,
  19701437328, 19788071370, 19874116235, 19959572040, 20044438898, 20128716920, 20212406218, 20295506899, 20378019069, 20459942834,
  20541278304, 20622025585, 20702184781, 20781755991, 20860739311, 20939134834, 21016942649, 21094162841, 21170795493, 21246840685,
  21322298490, 21397168979, 21471452216, 21545148260, 21618257166, 21690778983, 21762713754, 21834061517, 21904822304, 21974996142,
  22044583049, 22113583039, 22181996119, 22249822289, 22317061544, 22383713871, 22449779251, 22515257657, 22580149052, 22644453393,
  22708170627, 22771300694, 22833843525, 22895799040, 22957167151, 23017947761, 23078140761, 23137746034, 23196763451, 23255192873,
  23313034151, 23370287124, 23426951618, 23483027448, 23538514416, 23593412311, 23647720909, 23701439974, 23754569253, 23807108481,
  23859057377, 23910415645, 23961182973, 24011359033, 24060943480, 24109935951, 24158336065, 24206143423, 24253357607, 24299978178,
  24346004678, 24391436626, 24436273520, 24480514834, 24524160018, 24567208496, 24609659668, 24651512905, 24692767549, 24733422913,
  24773478279, 24812932896, 24851785978, 24890036703, 24927684211, 24964727599, 25001165923, 25036998192, 25072223365, 25106840350,
  25140847996, 25174245092, 25207030358, 25239202439, 25270759899, 25301701209, 25332024732, 25361728704, 25390814492, 25419283445,
  25447136895, 25474376156, 25501002881, 25527018874, 25552425377, 25577223617, 25601414776, 25625000045, 25647980596, 25670357585,
  25692132148, 25713305379, 25733878380, 25753852235, 25773228010, 25792006753, 25810189468, 25827777115, 25844770689, 25861171220,
  25876979614, 25892196730, 25906823519, 25920860887, 25934309749, 25947171140, 25959445881, 25971134748, 25982238527, 25992758041,
  26002694038, 26012047249, 26020818384, 26029008136, 26036617178, 26043646196, 26050095855, 26055966773, 26061259547, 26065974787,
  26070113084, 26073675070, 26076661297, 26079072203, 26080908270, 26082169960, 26082858259, 26082973135, 26082515022, 26081484334,
  26079881466, 26077706792, 26074960665, 26071643418, 26067755363, 26063296757, 26058267870, 26052668952, 26046500231, 26039761914,
  26032454185, 26024577171, 26016131013, 26007115831, 25997531721, 25987378756, 25976656950, 25965366331, 25953506904, 25941078651,
  25928081529, 25914515471, 25900380386, 25885676159, 25870402609, 25854559571, 25838146854, 25821164242, 25803611492, 25785488336,
  25766794987, 25747532057, 25727699099, 25707295724, 25686321428, 25664775677, 25642657998, 25619967798, 25596704453, 25572867862,
  25548457335, 25523472150, 25497911554, 25471774759, 25445060945, 25417769257, 25389898905, 25361448964, 25332418471, 25302806428,
  25272611903, 25241833820, 25210471065, 25178522591, 25145987202, 25112863994, 25079151796, 25044849279, 25009955070, 24974467750,
  24938385852, 24901707983, 24864432579, 24826558023, 24788082648, 24749004732, 24709322630, 24669034508, 24628138473, 24586632574,
  24544514995, 24501783763, 24458436536, 24414471220, 24369885581, 24324677181, 24278843745, 24232382664, 24185291549, 24137567591,
  24089208122, 24040210321, 23990571263, 23940287947, 23889357247, 23837775908, 23785540584, 23732647810, 23679094000, 23624875448,
  23569988284, 23514428635, 23458192330, 23401275035, 23343672247, 23285379281, 23226391256, 23166703089, 23106309471, 23045204860,
  22983383459, 22920839262, 22857565881, 22793556603, 22728804365, 22663301715, 22597040775, 22530013196, 22462210104, 22393622059,
  22324238912, 22254049750, 22183042776, 22111205153, 22038522818, 21964980197, 21890559857, 21815241979, 21739002723, 21662379103,
  21585369413, 21507971922, 21430184890, 21352068156, 21273648966, 21194832899, 21115618152, 21035998636, 20955976776, 20875550713,
  20794718567, 20713478437, 20631824016, 20549757755, 20467277693, 20384381849, 20301068221, 20217330263, 20133161346, 20048568512,
  19963558888, 19878111863, 19792220578, 19705901580, 19619147978, 19531962311, 19444366268, 19356324074, 19267828585, 19178882293,
  19089492625, 18999647376, 18909344116, 18818580377, 18727353681, 18635661508, 18543506413, 18450885846, 18357792054, 18264222381,
  18170179415, 18075660468, 17980673459, 17885205007, 17789236124, 17692774750, 17595818000, 17498456568, 17400516150, 17302077029,
  17203136190, 17103690578, 17003737094, 16903272597, 16802293902, 16700797780, 16598775052, 16496228303, 16393154161, 16289549205,
  16185409965, 16080732917, 15975508295, 15869738669, 15763420353, 15656549618, 15549122651, 15441129127, 15332571601, 15223446104,
  15113748576, 15003474905, 14892620912, 14781182348, 14669154893, 14556527228, 14443301821, 14329474129, 14215039528, 14099993313,
  13984330697, 13868134581, 13751473338, 13634165624, 13516221045, 13397619316, 13278354931, 13158437672, 13037846443, 12916575445,
  12794713788, 12672160273, 12548908712, 12424952822, 12300286158, 12174902157, 12048794134, 11921972378, 11794412719, 11666108026,
  11537050975, 11407252112, 11276685748, 11145344083, 11013237816, 10880339999, 10746699814, 10612270392, 10477023466, 10340950019,
  10204040763, 10066286188, 9927697392, 9788243451, 9647914070, 9506698694, 9364586429, 9221588571, 9077671090, 8932822114,
  8787029437, 8640314784, 8492648986, 8343966642, 8194308280, 8043647407, 7891946886, 7739232554, 7585444227, 7430617304,
  7274677363, 7117645578, 6959493128, 6800199160, 6639747731, 6478114534, 6315274056, 6151207361, 5985890774, 5819299753,
  5651410526, 5482190733, 5311636285, 5139691795, 4966325372, 4791503392, 4615190049, 4437347071, 4257934592, 4076908965,
  3894224662, 3709832232, 3523690102, 3335726268, 3145878774, 2954080412, 2760257456, 2564328980, 2366206283, 2165790478,
  1962975615, 1757630121, 1549612434, 1338759685, 1124881264, 907753219, 687101740, 462591467, 233794772, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 589 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 459 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 101117166 101901020 1000000 tailC_130_1024 459 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 311916820519 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    311916820519 * 783854 ^ 100 ≤ 9 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 9 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 589, (runPrimalTours 589 130 1024 100 (gsInitList180 589)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 589) (b := 130) (epsP := 1024) (s_sub_b := 459) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 101117166) (bp := 101901020) (p := 783854) (q := 1000000)
    (D := 1000000000) (A := 311916820519) (B := 9) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 589 170 44000 8 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 419) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 589 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 418) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 589 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 417) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 589 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 417) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 589 172 44000 20 c171_out = c172_out := by
  have ha0 : runPrimalTours 589 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 589 172 44000 20 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 589 172 44000 t c171_out) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 589 172 44000 14 6 c171_out).trans
        ((congrArg (runPrimalTours 589 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 589 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 589 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 175427429 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 589 W14_D_FIN W14_EPS_172 (runCone 589 w14OuterCone c172_out) = 175427429 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 175427429 D24 (1864467 * 1864467) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 589 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 589 589 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 589 589 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 589, (gsSchedUQ24_180 589 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 589 w14OuterStages = (runPrimalTours 589 172 W14_EPS_172 20 (runPrimalTours 589 171 W14_EPS_172 2 (runPrimalTours 589 170 W14_EPS_172 8 (runPrimalTours 589 130 W14_EPS_PRE 100 (gsInitList180 589))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 589 w14OuterStages = (runPrimalTours 589 172 44000 20 (runPrimalTours 589 171 44000 2 (runPrimalTours 589 170 44000 8 (runPrimalTours 589 130 1024 100 (gsInitList180 589))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 589, (runPrimalTours 589 170 44000 8 (runPrimalTours 589 130 1024 100 (gsInitList180 589))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h_stage0_le r hr
  have h2 : ∀ r ≤ 589, (runPrimalTours 589 171 44000 2 (runPrimalTours 589 170 44000 8 (runPrimalTours 589 130 1024 100 (gsInitList180 589)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 589 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 589) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 589) (le_refl 589)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 589) (le_refl 589)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 175427429 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 589 W14_D_FIN W14_EPS_172
            (runCone 589 w14OuterCone (gsSchedUQ24_180 589 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 589 W14_D_FIN W14_EPS_172 (runCone 589 w14OuterCone c172_out) := hmono_n
      _ = 175427429 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((175427429 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1864467 * 1864467 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
