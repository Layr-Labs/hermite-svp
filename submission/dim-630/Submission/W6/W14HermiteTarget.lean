import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 630` Hermite Multiplier (`gamma = 2669417 / 10000 = 266.941700`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x9 -> 171x3 -> 172x17` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `187469623` (`gamma_exact = 266.941663 <= 266.941700`).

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
def W14_GAMMA_NUM : Nat := 2669417
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 9 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 17 W14_EPS_172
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
[0, 1588783552, 3172515328, 4751195328, 6324823552, 7893400000, 9456924672, 11015397568, 12568818688, 14117188032,
  15660505600, 17198771392, 18731985408, 20260147648, 21783258112, 23301316800, 24814323712, 26322278848, 27825182208, 29323033792,
  30815833600, 32303581632, 33786277888, 35263922368, 36736515072, 38204056000, 39666545152, 41123982528, 42576368128, 44023701952,
  45465984000, 46903214272, 48335392768, 49762519488, 51184594432, 52601617600, 54013588992, 55420508608, 56822376448, 58219192512,
  59610956800, 60997669312, 62379330048, 63755939008, 65127496192, 66494001600, 67855455232, 69211857088, 70563207168, 71909505472,
  73250752000, 74586946752, 75918089728, 77244180928, 78565220352, 79881208000, 81192143872, 82498027968, 83798860288, 85094640832,
  86385369600, 87671046592, 88951671808, 90227245248, 91497766912, 92763236800, 94023654912, 95279021248, 96529335808, 97774598592,
  99014809600, 100249968832, 101480076288, 102705131968, 103925135872, 105140088000, 106349988352, 107554836928, 108754633728, 109949378752,
  111139072000, 112323713472, 113503303168, 114677841088, 115847327232, 117011761600, 118171144192, 119325475008, 120474754048, 121618981312,
  122758156800, 123892280512, 125021352448, 126145372608, 127264340992, 128378257600, 129487122432, 130590935488, 131689696768, 132783406272,
  133872064000, 134955669952, 136034224128, 137107726528, 138176177152, 139239576000, 140297923072, 141351218368, 142399461888, 143442653632,
  144480793600, 145513881792, 146541918208, 147564902848, 148582835712, 149595716800, 150603546112, 151606323648, 152604049408, 153596723392,
  154584345600, 155566916032, 156544434688, 157516901568, 158484316672, 159446680000, 160403991552, 161356251328, 162303459328, 163245615552,
  164182720000, 165114772672, 166041773568, 166963722688, 167880620032, 168792465600, 169699259392, 170601001408, 171497691648, 172389330112,
  173275916800, 174157451712, 175033934848, 175905366208, 176771745792, 177633073600, 178489349632, 179340573888, 180186746368, 181027867072,
  181863936000, 182694953152, 183520918528, 184341832128, 185157693952, 185968504000, 186774262272, 187574968768, 188370623488, 189161226432,
  189946777600, 190727276992, 191502724608, 192273120448, 193038464512, 193798756800, 194553997312, 195304186048, 196049323008, 196789408192,
  197524441600, 198254423232, 198979353088, 199699231168, 200414057472, 201123832000, 201828554752, 202528225728, 203222844928, 203912412352,
  204596928000, 205276391872, 205950803968, 206620164288, 207284472832, 207943729600, 208597934592, 209247087808, 209891189248, 210530238912,
  211164236800, 211793182912, 212417077248, 213035919808, 213649710592, 214258449600, 214862136832, 215460772288, 216054355968, 216642887872,
  217226368000, 217804796352, 218378172928, 218946497728, 219509770752, 220067992000, 220621161472, 221169279168, 221712345088, 222250359232,
  222783321600, 223311232192, 223834091008, 224351898048, 224864653312, 225372356800, 225875008512, 226372608448, 226865156608, 227352652992,
  227835097600, 228312490432, 228784831488, 229252120768, 229714358272, 230171544000, 230623677952, 231070760128, 231512790528, 231949769152,
  232381696000, 232808571072, 233230394368, 233647165888, 234058885632, 234465553600, 234867169792, 235263734208, 235655246848, 236041707712,
  236423116800, 236799474112, 237170779648, 237537033408, 237898235392, 238254385600, 238605484032, 238951530688, 239292525568, 239628468672,
  239959360000, 240285199552, 240605987328, 240921723328, 241232407552, 241538040000, 241838620672, 242134149568, 242424626688, 242710052032,
  242990425600, 243265747392, 243536017408, 243801235648, 244061402112, 244316516800, 244566579712, 244811590848, 245051550208, 245286457792,
  245516313600, 245741117632, 245960869888, 246175570368, 246385219072, 246589816000, 246789361152, 246983854528, 247173296128, 247357685952,
  247537024000, 247711310272, 247880544768, 248044727488, 248203858432, 248357937600, 248506964992, 248650940608, 248789864448, 248923736512,
  249052556800, 249176325312, 249295042048, 249408707008, 249517320192, 249620881600, 249719391232, 249812849088, 249901255168, 249984609472,
  250062912000, 250136162752, 250204361728, 250267508928, 250325604352, 250378648000, 250426639872, 250469579968, 250507468288, 250540304832,
  250568089600, 250590822592, 250608503808, 250621133248, 250628710912, 250631236800, 250628710912, 250621133248, 250608503808, 250590822592,
  250568089600, 250540304832, 250507468288, 250469579968, 250426639872, 250378648000, 250325604352, 250267508928, 250204361728, 250136162752,
  250062912000, 249984609472, 249901255168, 249812849088, 249719391232, 249620881600, 249517320192, 249408707008, 249295042048, 249176325312,
  249052556800, 248923736512, 248789864448, 248650940608, 248506964992, 248357937600, 248203858432, 248044727488, 247880544768, 247711310272,
  247537024000, 247357685952, 247173296128, 246983854528, 246789361152, 246589816000, 246385219072, 246175570368, 245960869888, 245741117632,
  245516313600, 245286457792, 245051550208, 244811590848, 244566579712, 244316516800, 244061402112, 243801235648, 243536017408, 243265747392,
  242990425600, 242710052032, 242424626688, 242134149568, 241838620672, 241538040000, 241232407552, 240921723328, 240605987328, 240285199552,
  239959360000, 239628468672, 239292525568, 238951530688, 238605484032, 238254385600, 237898235392, 237537033408, 237170779648, 236799474112,
  236423116800, 236041707712, 235655246848, 235263734208, 234867169792, 234465553600, 234058885632, 233647165888, 233230394368, 232808571072,
  232381696000, 231949769152, 231512790528, 231070760128, 230623677952, 230171544000, 229714358272, 229252120768, 228784831488, 228312490432,
  227835097600, 227352652992, 226865156608, 226372608448, 225875008512, 225372356800, 224864653312, 224351898048, 223834091008, 223311232192,
  222783321600, 222250359232, 221712345088, 221169279168, 220621161472, 220067992000, 219509770752, 218946497728, 218378172928, 217804796352,
  217226368000, 216642887872, 216054355968, 215460772288, 214862136832, 214258449600, 213649710592, 213035919808, 212417077248, 211793182912,
  211164236800, 210530238912, 209891189248, 209247087808, 208597934592, 207943729600, 207284472832, 206620164288, 205950803968, 205276391872,
  204596928000, 203912412352, 203222844928, 202528225728, 201828554752, 201123832000, 200414057472, 199699231168, 198979353088, 198254423232,
  197524441600, 196789408192, 196049323008, 195304186048, 194553997312, 193798756800, 193038464512, 192273120448, 191502724608, 190727276992,
  189946777600, 189161226432, 188370623488, 187574968768, 186774262272, 185968504000, 185157693952, 184341832128, 183520918528, 182694953152,
  181863936000, 181027867072, 180186746368, 179340573888, 178489349632, 177633073600, 176771745792, 175905366208, 175033934848, 174157451712,
  173275916800, 172389330112, 171497691648, 170601001408, 169699259392, 168792465600, 167880620032, 166963722688, 166041773568, 165114772672,
  164182720000, 163245615552, 162303459328, 161356251328, 160403991552, 159446680000, 158484316672, 157516901568, 156544434688, 155566916032,
  154584345600, 153596723392, 152604049408, 151606323648, 150603546112, 149595716800, 148582835712, 147564902848, 146541918208, 145513881792,
  144480793600, 143442653632, 142399461888, 141351218368, 140297923072, 139239576000, 138176177152, 137107726528, 136034224128, 134955669952,
  133872064000, 132783406272, 131689696768, 130590935488, 129487122432, 128378257600, 127264340992, 126145372608, 125021352448, 123892280512,
  122758156800, 121618981312, 120474754048, 119325475008, 118171144192, 117011761600, 115847327232, 114677841088, 113503303168, 112323713472,
  111139072000, 109949378752, 108754633728, 107554836928, 106349988352, 105140088000, 103925135872, 102705131968, 101480076288, 100249968832,
  99014809600, 97774598592, 96529335808, 95279021248, 94023654912, 92763236800, 91497766912, 90227245248, 88951671808, 87671046592,
  86385369600, 85094640832, 83798860288, 82498027968, 81192143872, 79881208000, 78565220352, 77244180928, 75918089728, 74586946752,
  73250752000, 71909505472, 70563207168, 69211857088, 67855455232, 66494001600, 65127496192, 63755939008, 62379330048, 60997669312,
  59610956800, 58219192512, 56822376448, 55420508608, 54013588992, 52601617600, 51184594432, 49762519488, 48335392768, 46903214272,
  45465984000, 44023701952, 42576368128, 41123982528, 39666545152, 38204056000, 36736515072, 35263922368, 33786277888, 32303581632,
  30815833600, 29323033792, 27825182208, 26322278848, 24814323712, 23301316800, 21783258112, 20260147648, 18731985408, 17198771392,
  15660505600, 14117188032, 12568818688, 11015397568, 9456924672, 7893400000, 6324823552, 4751195328, 3172515328, 1588783552,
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
[0, 227190632, 453661787, 679413464, 904445660, 1128758374, 1352351603, 1575225345, 1797379598, 2018814359,
  2239529626, 2459525395, 2678801664, 2897358430, 3115195690, 3332313441, 3548711680, 3764390403, 3979349607, 4193589289,
  4407109446, 4619910074, 4831991170, 5043352731, 5253994754, 5463917235, 5673120171, 5881603559, 6089367396, 6296411679,
  6502736405, 6708341572, 6913227177, 7117393217, 7320839689, 7523566592, 7725573923, 7926861680, 8127429862, 8327278467,
  8526407493, 8724816940, 8922506806, 9119477091, 9315727794, 9511258914, 9706070452, 9900162407, 10093534780, 10286187572,
  10478120784, 10669334417, 10859828472, 11049602951, 11238657856, 11426993189, 11614608953, 11801505150, 11987681784, 12173138858,
  12357876376, 12541894341, 12725192758, 12907771632, 13089630967, 13270770768, 13451191041, 13630891791, 13809873024, 13988134746,
  14165676963, 14342499682, 14518602909, 14693986651, 14868650916, 15042595710, 15215821042, 15388326918, 15560113347, 15731180336,
  15901527893, 16071156026, 16240064744, 16408254054, 16575723964, 16742474483, 16908505618, 17073817378, 17238409770, 17402282802,
  17565436482, 17727870817, 17889585814, 18050581480, 18210857822, 18370414845, 18529252556, 18687370960, 18844770062, 19001449866,
  19157410376, 19312651596, 19467173527, 19620976172, 19774059531, 19926423604, 20078068390, 20228993887, 20379200092, 20528687000,
  20677454606, 20825502903, 20972831881, 21119441531, 21265331840, 21410502795, 21554954381, 21698686582, 21841699379, 21983992755,
  22125566689, 22266421162, 22406556152, 22545971639, 22684667600, 22822644013, 22959900856, 23096438106, 23232255741, 23367353738,
  23501732075, 23635390731, 23768329683, 23900548911, 24032048394, 24162828112, 24292888046, 24422228177, 24550848487, 24678748960,
  24805929579, 24932390329, 25058131197, 25183152169, 25307453233, 25431034379, 25553895597, 25676036879, 25797458218, 25918159609,
  26038141046, 26157402527, 26275944050, 26393765615, 26510867223, 26627248876, 26742910579, 26857852337, 26972074157, 27085576048,
  27198358020, 27310420085, 27421762255, 27532384546, 27642286974, 27751469556, 27859932312, 27967675261, 28074698426, 28181001830,
  28286585498, 28391449455, 28495593729, 28599018348, 28701723341, 28803708739, 28904974573, 29005520876, 29105347682, 29204455025,
  29302842940, 29400511463, 29497460632, 29593690483, 29689201055, 29783992387, 29878064517, 29971417485, 30064051330, 30155966093,
  30247161813, 30337638530, 30427396284, 30516435114, 30604755060, 30692356161, 30779238455, 30865401981, 30950846775, 31035572873,
  31119580311, 31202869122, 31285439340, 31367290996, 31448424120, 31528838741, 31608534885, 31687512576, 31765771837, 31843312688,
  31920135147, 31996239229, 32071624946, 32146292307, 32220241318, 32293471982, 32365984298, 32437778261, 32508853861, 32579211086,
  32648849918, 32717770334, 32785972306, 32853455802, 32920220782, 32986267202, 33051595010, 33116204149, 33180094554, 33243266153,
  33305718866, 33367452604, 33428467271, 33488762760, 33548338956, 33607195732, 33665332950, 33722750462, 33779448107, 33835425710,
  33890683082, 33945220019, 33999036301, 34052131690, 34104505965, 34156158924, 34207090383, 34257300173, 34306788142, 34355554153,
  34403598091, 34450919849, 34497519338, 34543396480, 34588551214, 34632983491, 34676693276, 34719680547, 34761945294, 34803487519,
  34844307235, 34884404468, 34923779254, 34962431639, 35000361680, 35037569443, 35074055005, 35109818450, 35144859872, 35179179373,
  35212777063, 35245653059, 35277807487, 35309240478, 35339952170, 35369942708, 35399212242, 35427760929, 35455588929, 35482696408,
  35509083536, 35534750487, 35559697439, 35583924574, 35607432082, 35630220164, 35652289024, 35673638866, 35694269896, 35714182320,
  35733376345, 35751852176, 35769610018, 35786650081, 35802972573, 35818577700, 35833465665, 35847636670, 35861090912, 35873828585,
  35885849881, 35897154987, 35907744086, 35917617357, 35926774972, 35935217100, 35942943903, 35949955538, 35956252154, 35961833897,
  35966700906, 35970853312, 35974291238, 35977014797, 35979024094, 35980319223, 35980900270, 35980767309, 35979920402, 35978359601,
  35976084947, 35973096467, 35969394175, 35964978072, 35959848146, 35954004371, 35947446704, 35940175088, 35932189449, 35923489695,
  35914075717, 35903947388, 35893104562, 35881547073, 35869274736, 35856287343, 35842584665, 35828166450, 35813032423, 35797182284,
  35780615707, 35763332340, 35745331804, 35726613690, 35707177561, 35687022948, 35666149351, 35644556237, 35622243036, 35599209142,
  35575453910, 35550976656, 35525776652, 35499853128, 35473205266, 35445832201, 35417733017, 35388906742, 35359352347, 35329068744,
  35298054779, 35266309229, 35233830798, 35200618112, 35166669712, 35131984046, 35096559464, 35060394204, 35023486384, 34985833988,
  34947434847, 34908286616, 34868386740, 34827737342, 34786340590, 34744198533, 34701313056, 34657686092, 34613319537, 34568215970,
  34522376610, 34475803282, 34428497777, 34380461846, 34331697204, 34282205528, 34231988458, 34181047597, 34129384465, 34077000590,
  34023897461, 33970076532, 33915539217, 33860286893, 33804320850, 33747642390, 33690252775, 33632153230, 33573344940, 33513829002,
  33453606524, 33392678575, 33331046185, 33268710344, 33205672003, 33141932073, 33077491423, 33012350831, 32946511086, 32879972936,
  32812737090, 32744804212, 32676174927, 32606850492, 32536832680, 32466121855, 32394718453, 32322622751, 32249834981, 32176355448,
  32102184293, 32027321611, 31951768182, 31875524002, 31798589019, 31720963133, 31642646196, 31563638010, 31483938327, 31403546981,
  31322463621, 31240687844, 31158219193, 31075057296, 30991201587, 30906651445, 30821406334, 30735465517, 30648828640, 30561494991,
  30473463647, 30384733623, 30295303869, 30205173271, 30114340808, 30022805231, 29930565219, 29837619382, 29743966257, 29649604478,
  29554532429, 29458748414, 29362250657, 29265037564, 29167107327, 29068457650, 28969086567, 28868991923, 28768171294, 28666622474,
  28564342810, 28461329943, 28357580960, 28253093133, 28147863533, 28041889094, 27935166652, 27827692879, 27719464278, 27610477233,
  27500727974, 27390212571, 27278926942, 27166866789, 27054027814, 26940405329, 26825994434, 26710790012, 26594786708, 26477978915,
  26360360764, 26241926095, 26122668446, 26002581026, 25881656777, 25759888143, 25637267149, 25513785368, 25389433871, 25264203177,
  25138083198, 25011063166, 24883131583, 24754276031, 24624483103, 24493738249, 24362025573, 24229327588, 24095624853, 23960895524,
  23825114690, 23688252654, 23550914970, 23413109560, 23274823045, 23136036441, 22996757689, 22856983908, 22716805794, 22576049046,
  22434793951, 22293037496, 22150776629, 22008008254, 21864729234, 21720936386, 21576626485, 21431790355, 21286430584, 21140543804,
  20994126597, 20847175496, 20699686982, 20551651292, 20403070999, 20253942422, 20104261835, 19954025430, 19803222884, 19651856758,
  19499923086, 19347417814, 19194336833, 19040675968, 18886430975, 18731597538, 18576164344, 18420133865, 18263501563, 18106262819,
  17948412933, 17789947124, 17630948298, 17471484833, 17311375391, 17150629584, 16989227133, 16827162538, 16664445585, 16501055187,
  16336985551, 16172325793, 16006974721, 15840926154, 15674173816, 15506711269, 15338531958, 15169629206, 15000013310, 14829660107,
  14658562476, 14486713101, 14314122537, 14140765103, 13966633010, 13791736966, 13616050033, 13439621404, 13262404220, 13084370225,
  12905510414, 12725815509, 12545276014, 12363903039, 12181665673, 11998553634, 11814556382, 11629663036, 11443884908, 11257187984,
  11069560407, 10880989989, 10691498472, 10501056706, 10309599308, 10117166826, 9923732788, 9729260079, 9533774558, 9337216065,
  9139620024, 8940912040, 8741113314, 8540195054, 8338136437, 8134921553, 7930526129, 7724924688, 7518098333, 7310023429,
  7100675476, 6890030750, 6678056940, 6464750010, 6250054629, 6033938968, 5816369469, 5597310398, 5376723560, 5154569175,
  4930803688, 4705381674, 4478253794, 4249378602, 4018684234, 3786108892, 3551585547, 3315040677, 3076393593, 2835555870,
  2592428946, 2346907261, 2098859720, 1848145358, 1594602073, 1338040279, 1078237455, 814921941, 547761959, 276337042,
  0]

private def eVec130 : List Nat :=
[0, 6861064, 13706891, 20537337, 27352259, 34151515, 40934961, 47702458, 54453865, 61189042,
  67907849, 74610149, 81295805, 87964678, 94616634, 101251536, 107869250, 114469643, 121052581, 127617931,
  134165563, 140695344, 147207146, 153700838, 160176292, 166633381, 173071976, 179491952, 185893184, 192275545,
  198638913, 204983163, 211308174, 217613824, 223899991, 230166556, 236413398, 242640401, 248847445, 255034413,
  261201190, 267347659, 273473707, 279579218, 285664081, 291728182, 297771410, 303793655, 309794806, 315774754,
  321733391, 327670610, 333586302, 339480364, 345352688, 351203172, 357031711, 362838202, 368622544, 374384636,
  380124376, 385841667, 391536408, 397208501, 402857851, 408484360, 414087933, 419668475, 425225892, 430760091,
  436270981, 441758468, 447222464, 452662877, 458079619, 463472601, 468841737, 474186939, 479508122, 484805201,
  490078091, 495326709, 500550973, 505750801, 510926111, 516076824, 521202860, 526304141, 531380589, 536432127,
  541458679, 546460170, 551436525, 556387670, 561313532, 566214040, 571089122, 575938707, 580762726, 585561110,
  590333791, 595080701, 599801773, 604496943, 609166145, 613809315, 618426390, 623017307, 627582004, 632120420,
  636632495, 641118169, 645577385, 650010083, 654416208, 658795702, 663148510, 667474577, 671773850, 676046275,
  680291800, 684510373, 688701943, 692866462, 697003878, 701114146, 705197215, 709253041, 713281578, 717282779,
  721256602, 725203003, 729121938, 733013367, 736877249, 740713543, 744522211, 748303214, 752056514, 755782075,
  759479860, 763149836, 766791967, 770406220, 773992562, 777550963, 781081390, 784583815, 788058207, 791504538,
  794922781, 798312909, 801674895, 805008716, 808314346, 811591762, 814840941, 818061862, 821254503, 824418844,
  827554867, 830662551, 833741880, 836792836, 839815403, 842809566, 845775310, 848712622, 851621488, 854501895,
  857353834, 860177292, 862972260, 865738729, 868476690, 871186136, 873867061, 876519457, 879143320, 881738645,
  884305428, 886843666, 889353357, 891834500, 894287093, 896711136, 899106631, 901473578, 903811979, 906121837,
  908403156, 910655940, 912880194, 915075923, 917243134, 919381833, 921492029, 923573730, 925626945, 927651684,
  929647956, 931615774, 933555148, 935466092, 937348618, 939202740, 941028472, 942825830, 944594829, 946335485,
  948047815, 949731837, 951387569, 953015029, 954614238, 956185214, 957727979, 959242553, 960728959, 962187219,
  963617355, 965019391, 966393352, 967739262, 969057146, 970347030, 971608940, 972842904, 974048948, 975227100,
  976377390, 977499846, 978594497, 979661374, 980700508, 981711929, 982695670, 983651761, 984580237, 985481130,
  986354473, 987200301, 988018649, 988809550, 989573043, 990309163, 991017950, 991699442, 992353679, 992980704,
  993580558, 994153284, 994698927, 995217532, 995709145, 996173813, 996611583, 997022505, 997406627, 997764000,
  998094675, 998398705, 998676141, 998927037, 999151448, 999349429, 999521034, 999666321, 999785347, 999878169,
  999944845, 999985436, 1000000000, 999988598, 999951291, 999888140, 999799208, 999684558, 999544251, 999378353,
  999186928, 998970041, 998727756, 998460140, 998167260, 997849181, 997505972, 997137701, 996744435, 996326242,
  995883194, 995415357, 994922804, 994405603, 993863826, 993297543, 992706826, 992091748, 991452378, 990788792,
  990101060, 989389256, 988653454, 987893726, 987110148, 986302793, 985471736, 984617051, 983738814, 982837100,
  981911984, 980963542, 979991850, 978996984, 977979020, 976938036, 975874107, 974787311, 973677724, 972545425,
  971390490, 970212997, 969013024, 967790648, 966545949, 965279002, 963989888, 962678684, 961345469, 959990321,
  958613319, 957214541, 955794068, 954351976, 952888346, 951403257, 949896787, 948369015, 946820022, 945249885,
  943658685, 942046500, 940413411, 938759496, 937084834, 935389506, 933673589, 931937165, 930180312, 928403109,
  926605637, 924787973, 922950199, 921092392, 919214632, 917316999, 915399571, 913462428, 911505649, 909529313,
  907533498, 905518285, 903483751, 901429975, 899357037, 897265015, 895153988, 893024033, 890875230, 888707657,
  886521392, 884316513, 882093099, 879851291, 877591232, 875313062, 873016920, 870702944, 868371271, 866022039,
  863655381, 861271431, 858870324, 856452190, 854017161, 851565367, 849096937, 846611998, 844110678, 841593102,
  839059396, 836509684, 833944089, 831362733, 828765737, 826153222, 823525306, 820882109, 818223749, 815550340,
  812862001, 810158844, 807440985, 804708536, 801961610, 799200317, 796424769, 793635075, 790831344, 788013684,
  785182202, 782337004, 779478196, 776605883, 773720168, 770821154, 767908945, 764983640, 762045342, 759094150,
  756130163, 753153480, 750164197, 747162414, 744148224, 741121724, 738083009, 735032172, 731969307, 728894506,
  725807861, 722709464, 719599403, 716477770, 713344654, 710200142, 707044322, 703877282, 700699107, 697509883,
  694309695, 691098629, 687876766, 684644190, 681400985, 678147230, 674883009, 671608400, 668323484, 665028341,
  661723049, 658407686, 655082329, 651747056, 648401942, 645047064, 641682496, 638308313, 634924589, 631531398,
  628128811, 624716902, 621295743, 617865403, 614425955, 610977468, 607520011, 604053654, 600578464, 597094511,
  593601861, 590100581, 586590738, 583072398, 579545625, 576010485, 572467042, 568915360, 565355503, 561787532,
  558211512, 554627503, 551035566, 547435764, 543828157, 540212804, 536589765, 532959099, 529320866, 525675122,
  522021926, 518361336, 514693407, 511018198, 507335762, 503646157, 499949437, 496245658, 492534872, 488817135,
  485092500, 481361020, 477629540, 473898060, 470166580, 466435100, 462703620, 458972140, 455240660, 451509180,
  447777700, 444046220, 440314740, 436583260, 432851780, 429120300, 425388820, 421657340, 417925860, 414194380,
  410462900, 406731420, 402999940, 399268460, 395536980, 391805500, 388074020, 384342540, 380611060, 376879580,
  373148100, 369416619, 365685138, 361953657, 358222176, 354490695, 350759214, 347027733, 343296252, 339564771,
  335833290, 332101809, 328370328, 324638847, 320907366, 317175885, 313444404, 309712923, 305981442, 302249961,
  298518480, 294786999, 291055518, 287324037, 283592556, 279861075, 276129594, 272398113, 268666632, 264935151,
  261203670, 257472189, 253740708, 250009227, 246277746, 242546265, 238814784, 235083303, 231351822, 227620341,
  223888860, 220157379, 216425898, 212694417, 208962936, 205231455, 201499974, 197768493, 194037012, 190305531,
  186574050, 182842569, 179111088, 175379607, 171648126, 167916645, 164185164, 160453683, 156722202, 152990721,
  149259240, 145527759, 141796278, 138064797, 134333316, 130601835, 126870354, 123138873, 119407392, 115675911,
  111944430, 108212949, 104481468, 100749987, 97018506, 93287025, 89555544, 85824063, 82092582, 78361101,
  74629620, 70898139, 67166658, 63435177, 59703696, 55972215, 52240734, 48509253, 44777772, 41046291,
  37314810, 33583329, 29851848, 26120367, 22388886, 18657405, 14925924, 11194443, 7462962, 3731481,
  0]

private def u130 : List Nat :=
[0, 227190633, 453661788, 679413465, 904445661, 1128758375, 1352351604, 1575225346, 1797379599, 2018814360,
  2239529627, 2459525396, 2678801665, 2897358431, 3115195691, 3332313442, 3548711681, 3764390404, 3979349608, 4193589290,
  4407109447, 4619910075, 4831991171, 5043352732, 5253994755, 5463917236, 5673120172, 5881603560, 6089367397, 6296411680,
  6502736406, 6708341573, 6913227178, 7117393218, 7320839690, 7523566593, 7725573924, 7926861681, 8127429863, 8327278469,
  8526407495, 8724816942, 8922506808, 9119477093, 9315727796, 9511258916, 9706070454, 9900162409, 10093534782, 10286187574,
  10478120786, 10669334419, 10859828474, 11049602953, 11238657858, 11426993191, 11614608955, 11801505152, 11987681786, 12173138860,
  12357876378, 12541894343, 12725192760, 12907771634, 13089630969, 13270770770, 13451191043, 13630891793, 13809873026, 13988134748,
  14165676965, 14342499684, 14518602911, 14693986653, 14868650918, 15042595712, 15215821044, 15388326920, 15560113349, 15731180338,
  15901527895, 16071156028, 16240064747, 16408254057, 16575723967, 16742474486, 16908505621, 17073817381, 17238409773, 17402282805,
  17565436485, 17727870820, 17889585817, 18050581483, 18210857825, 18370414848, 18529252559, 18687370963, 18844770065, 19001449869,
  19157410379, 19312651599, 19467173530, 19620976175, 19774059534, 19926423607, 20078068393, 20228993890, 20379200095, 20528687003,
  20677454609, 20825502906, 20972831884, 21119441534, 21265331843, 21410502798, 21554954384, 21698686585, 21841699382, 21983992758,
  22125566692, 22266421165, 22406556155, 22545971642, 22684667603, 22822644016, 22959900859, 23096438109, 23232255744, 23367353741,
  23501732078, 23635390734, 23768329686, 23900548914, 24032048397, 24162828115, 24292888049, 24422228180, 24550848491, 24678748964,
  24805929583, 24932390333, 25058131201, 25183152173, 25307453237, 25431034383, 25553895601, 25676036883, 25797458222, 25918159613,
  26038141050, 26157402531, 26275944054, 26393765619, 26510867227, 26627248880, 26742910583, 26857852341, 26972074161, 27085576052,
  27198358024, 27310420089, 27421762259, 27532384550, 27642286978, 27751469560, 27859932316, 27967675265, 28074698430, 28181001834,
  28286585502, 28391449459, 28495593733, 28599018352, 28701723345, 28803708743, 28904974577, 29005520880, 29105347686, 29204455029,
  29302842944, 29400511467, 29497460636, 29593690487, 29689201059, 29783992391, 29878064521, 29971417489, 30064051334, 30155966097,
  30247161817, 30337638534, 30427396288, 30516435118, 30604755064, 30692356165, 30779238459, 30865401985, 30950846779, 31035572877,
  31119580315, 31202869126, 31285439344, 31367291000, 31448424124, 31528838745, 31608534889, 31687512580, 31765771841, 31843312692,
  31920135151, 31996239233, 32071624950, 32146292311, 32220241322, 32293471986, 32365984302, 32437778265, 32508853865, 32579211090,
  32648849922, 32717770338, 32785972310, 32853455806, 32920220786, 32986267206, 33051595014, 33116204153, 33180094558, 33243266157,
  33305718870, 33367452608, 33428467275, 33488762764, 33548338960, 33607195736, 33665332954, 33722750466, 33779448111, 33835425714,
  33890683086, 33945220023, 33999036305, 34052131694, 34104505969, 34156158928, 34207090387, 34257300177, 34306788146, 34355554157,
  34403598095, 34450919853, 34497519342, 34543396484, 34588551218, 34632983495, 34676693280, 34719680551, 34761945298, 34803487523,
  34844307239, 34884404472, 34923779258, 34962431643, 35000361684, 35037569447, 35074055009, 35109818454, 35144859876, 35179179377,
  35212777067, 35245653063, 35277807491, 35309240482, 35339952174, 35369942712, 35399212246, 35427760933, 35455588933, 35482696412,
  35509083540, 35534750491, 35559697443, 35583924578, 35607432086, 35630220168, 35652289028, 35673638870, 35694269900, 35714182324,
  35733376349, 35751852180, 35769610022, 35786650085, 35802972577, 35818577704, 35833465669, 35847636674, 35861090916, 35873828589,
  35885849885, 35897154991, 35907744090, 35917617361, 35926774976, 35935217104, 35942943907, 35949955542, 35956252158, 35961833901,
  35966700910, 35970853316, 35974291242, 35977014801, 35979024098, 35980319227, 35980900274, 35980767313, 35979920406, 35978359605,
  35976084951, 35973096471, 35969394179, 35964978076, 35959848150, 35954004375, 35947446708, 35940175092, 35932189453, 35923489699,
  35914075721, 35903947392, 35893104566, 35881547077, 35869274740, 35856287347, 35842584669, 35828166454, 35813032427, 35797182288,
  35780615711, 35763332344, 35745331808, 35726613694, 35707177565, 35687022952, 35666149355, 35644556241, 35622243040, 35599209146,
  35575453914, 35550976660, 35525776656, 35499853132, 35473205270, 35445832205, 35417733021, 35388906746, 35359352351, 35329068748,
  35298054783, 35266309233, 35233830802, 35200618116, 35166669716, 35131984050, 35096559468, 35060394208, 35023486388, 34985833992,
  34947434851, 34908286620, 34868386744, 34827737346, 34786340594, 34744198537, 34701313060, 34657686096, 34613319541, 34568215974,
  34522376614, 34475803286, 34428497781, 34380461850, 34331697208, 34282205532, 34231988462, 34181047601, 34129384469, 34077000594,
  34023897465, 33970076536, 33915539221, 33860286897, 33804320854, 33747642394, 33690252779, 33632153234, 33573344944, 33513829006,
  33453606528, 33392678579, 33331046189, 33268710348, 33205672007, 33141932077, 33077491427, 33012350835, 32946511090, 32879972940,
  32812737094, 32744804216, 32676174931, 32606850496, 32536832684, 32466121859, 32394718457, 32322622755, 32249834985, 32176355452,
  32102184297, 32027321615, 31951768186, 31875524005, 31798589022, 31720963136, 31642646199, 31563638013, 31483938330, 31403546984,
  31322463624, 31240687847, 31158219196, 31075057299, 30991201590, 30906651448, 30821406337, 30735465520, 30648828643, 30561494994,
  30473463650, 30384733626, 30295303872, 30205173274, 30114340811, 30022805234, 29930565222, 29837619385, 29743966260, 29649604481,
  29554532432, 29458748417, 29362250660, 29265037567, 29167107330, 29068457653, 28969086570, 28868991926, 28768171297, 28666622477,
  28564342813, 28461329946, 28357580963, 28253093136, 28147863536, 28041889097, 27935166655, 27827692882, 27719464281, 27610477236,
  27500727977, 27390212574, 27278926945, 27166866792, 27054027817, 26940405332, 26825994437, 26710790015, 26594786711, 26477978918,
  26360360767, 26241926098, 26122668449, 26002581029, 25881656780, 25759888146, 25637267152, 25513785371, 25389433874, 25264203180,
  25138083201, 25011063169, 24883131586, 24754276034, 24624483106, 24493738252, 24362025575, 24229327590, 24095624855, 23960895526,
  23825114692, 23688252656, 23550914972, 23413109562, 23274823047, 23136036443, 22996757691, 22856983910, 22716805796, 22576049048,
  22434793953, 22293037498, 22150776631, 22008008256, 21864729236, 21720936388, 21576626487, 21431790357, 21286430586, 21140543806,
  20994126599, 20847175498, 20699686984, 20551651294, 20403071001, 20253942424, 20104261837, 19954025432, 19803222886, 19651856760,
  19499923088, 19347417816, 19194336835, 19040675970, 18886430977, 18731597540, 18576164346, 18420133867, 18263501565, 18106262821,
  17948412935, 17789947126, 17630948300, 17471484835, 17311375393, 17150629586, 16989227135, 16827162540, 16664445587, 16501055189,
  16336985553, 16172325795, 16006974723, 15840926156, 15674173818, 15506711271, 15338531960, 15169629208, 15000013312, 14829660109,
  14658562478, 14486713103, 14314122539, 14140765105, 13966633011, 13791736967, 13616050034, 13439621405, 13262404221, 13084370226,
  12905510415, 12725815510, 12545276015, 12363903040, 12181665674, 11998553635, 11814556383, 11629663037, 11443884909, 11257187985,
  11069560408, 10880989990, 10691498473, 10501056707, 10309599309, 10117166827, 9923732789, 9729260080, 9533774559, 9337216066,
  9139620025, 8940912041, 8741113315, 8540195055, 8338136438, 8134921554, 7930526130, 7724924689, 7518098334, 7310023430,
  7100675477, 6890030751, 6678056941, 6464750011, 6250054630, 6033938969, 5816369470, 5597310399, 5376723561, 5154569176,
  4930803689, 4705381675, 4478253795, 4249378603, 4018684235, 3786108893, 3551585548, 3315040678, 3076393594, 2835555871,
  2592428947, 2346907262, 2098859721, 1848145359, 1594602074, 1338040280, 1078237456, 814921942, 547761960, 276337043,
  0]

private def c170_out : List Nat :=
[0, 190885300, 381168008, 570848088, 759925505, 948400225, 1136272216, 1323541446, 1510207884, 1696271500,
  1881732265, 2066590151, 2250845131, 2434497180, 2617546272, 2799992382, 2981835488, 3163075568, 3343712600, 3523746564,
  3703177441, 3882005212, 4060229860, 4237851369, 4414869723, 4591284907, 4767096907, 4942305711, 5116911307, 5290913683,
  5464312829, 5637108736, 5809301395, 5980890798, 6151876938, 6322259809, 6492039406, 6661215724, 6829788759, 6997758508,
  7165124968, 7331888138, 7498048017, 7663604604, 7828557900, 7992907905, 8156654621, 8319798050, 8482338194, 8644275057,
  8805608641, 8966338951, 9126465990, 9285989764, 9444910277, 9603227534, 9760941540, 9918052301, 10074559823, 10230464111,
  10385765172, 10540463011, 10694557635, 10848049049, 11000937259, 11153222270, 11304904089, 11455982720, 11606458168, 11756330438,
  11905599534, 12054265460, 12202328220, 12349787815, 12496644248, 12642897521, 12788547634, 12933594587, 13078038379, 13221879008,
  13365116471, 13507750764, 13649781882, 13791209818, 13932034565, 14072256113, 14211874453, 14350889572, 14489301456, 14627110090,
  14764315457, 14900917538, 15036916312, 15172311755, 15307103843, 15441292547, 15574877838, 15707859683, 15840238046, 15972012890,
  16103184174, 16233751854, 16363715883, 16493076210, 16621832782, 16749985541, 16877534426, 17004479372, 17130820310, 17256557165,
  17381689860, 17506218312, 17630142432, 17753462128, 17876177300, 17998287845, 18119793651, 18240694602, 18360990574, 18480681436,
  18599767049, 18718247266, 18836121932, 18953390881, 19070053958, 19186111017, 19301561922, 19416406551, 19530644789, 19644276531,
  19757301679, 19869720144, 19981531844, 20092736706, 20203334665, 20313325662, 20422709647, 20531486576, 20639656413, 20747219128,
  20854174699, 20960523110, 21066264350, 21171398417, 21275925313, 21379845047, 21483157634, 21585863093, 21687961451, 21789452741,
  21890337000, 21990614271, 22090284602, 22189348045, 22287804658, 22385654502, 22482897644, 22579534154, 22675564107, 22770987581,
  22865804658, 22960015424, 23053619970, 23146618388, 23239010775, 23330797231, 23421977859, 23512552765, 23602522058, 23691885849,
  23780644254, 23868797389, 23956345373, 24043288327, 24129626373, 24215359636, 24300488243, 24385012321, 24468932001, 24552247413,
  24634958689, 24717065962, 24798569366, 24879469036, 24959765108, 25039457718, 25118547002, 25197033097, 25274916140, 25352196267,
  25428873616, 25504948322, 25580420521, 25655290349, 25729557940, 25803223428, 25876286946, 25948748626, 26020608598, 26091866991,
  26162523932, 26232579547, 26302033959, 26370887291, 26439139665, 26506791207, 26573842041, 26640292286, 26706142059, 26771391474,
  26836040641, 26900089667, 26963538653, 27026387702, 27088636910, 27150286370, 27211336170, 27271786393, 27331637117, 27390888414,
  27449540353, 27507592996, 27565046399, 27621900613, 27678155683, 27733811648, 27788868540, 27843326385, 27897185202, 27950445005,
  28003105802, 28055167592, 28106630366, 28157494108, 28207758793, 28257424389, 28306490854, 28354958138, 28402826181, 28450094913,
  28496764256, 28542834121, 28588304410, 28633175012, 28677445807, 28721116665, 28764187443, 28806657986, 28848528127, 28889797686,
  28930466470, 28970534274, 29010000878, 29048866048, 29087129536, 29124791078, 29161850395, 29198307192, 29234161158, 29269411963,
  29304059261, 29338102688, 29371541859, 29404376371, 29436605801, 29468229704, 29499247615, 29529659045, 29559463482, 29588660389,
  29617249203, 29645229335, 29672600168, 29699361056, 29725511323, 29751050260, 29775977126, 29800291144, 29823991500, 29847077341,
  29869547772, 29891401854, 29912638600, 29933256975, 29953255888, 29972634192, 29991390674, 30009524054, 30027032976, 30043915999,
  30060171587, 30075798096, 30090793749, 30105159977, 30118898190, 30132010143, 30144497741, 30156362322, 30167605206, 30178227668,
  30188230992, 30197616442, 30206385264, 30214538685, 30222077888, 30229004063, 30235318382, 30241021999, 30246116049, 30250601621,
  30254479759, 30257751543, 30260418088, 30262480382, 30263939365, 30264796070, 30265051484, 30264706602, 30263762541, 30262220202,
  30260080437, 30257344109, 30254012119, 30250085291, 30245564430, 30240450321, 30234743731, 30228445407, 30221556106, 30214076567,
  30206007478, 30197349508, 30188103337, 30178269625, 30167849074, 30156842305, 30145249822, 30133072174, 30120309889, 30106964025,
  30093034609, 30078522141, 30063427099, 30047749941, 30031491103, 30014651001, 29997230029, 29979228561, 29960646914, 29941485418,
  29921744382, 29901424092, 29880524813, 29859046787, 29836990197, 29814355241, 29791142093, 29767350905, 29742981805, 29718034860,
  29692510152, 29666407738, 29639727651, 29612469901, 29584634472, 29556221323, 29527230388, 29497661536, 29467514650, 29436789588,
  29405486180, 29373604231, 29341143518, 29308104307, 29274487265, 29240291988, 29205518132, 29170165234, 29134232802, 29097720405,
  29060627491, 29022953475, 28984698301, 28945861318, 28906441842, 28866439156, 28825852510, 28784681120, 28742924166, 28700580894,
  28657650413, 28614131794, 28570024071, 28525326346, 28480037575, 28434156673, 28387682627, 28340614269, 28292950729, 28244690864,
  28195833374, 28146376913, 28096320087, 28045661455, 27994399650, 27942533131, 27890060306, 27836979530, 27783289102, 27728987400,
  27674072610, 27618542858, 27562396211, 27505630875, 27448244894, 27390235939, 27331601933, 27272340656, 27212449682, 27151926752,
  27090769265, 27028974845, 26966540691, 26903464144, 26839742390, 26775372510, 26710351508, 26644676263, 26578343521, 26511349937,
  26443692045, 26375366257, 26306368865, 26236695993, 26166343764, 26095307997, 26023584348, 25951168302, 25878055158, 25804240020,
  25729717785, 25654483122, 25578530466, 25501853993, 25424447667, 25346305066, 25267419441, 25187783687, 25107390307, 25026231372,
  24944298479, 24861582691, 24778074501, 24693763684, 24608639243, 24522689288, 24435900876, 24348259823, 24259750419, 24170355074,
  24080053784, 23988822478, 23897203371, 23805194723, 23712856373, 23620215567, 23527177884, 23433741521, 23339900389, 23245656913,
  23151009234, 23055955472, 22960493726, 22864617689, 22768329812, 22671628134, 22574510674, 22476975430, 22379015856, 22280625323,
  22181810873, 22082579633, 21982910992, 21882798091, 21782257477, 21681282259, 21579874976, 21478057318, 21375793508, 21273076403,
  21169908495, 21066297211, 20962230346, 20857705471, 20752720116, 20647271804, 20541358015, 20434981304, 20328139122, 20220823715,
  20113032427, 20004767845, 19896027282, 19786818657, 19677128589, 19566938090, 19456255100, 19345076734, 19233493686, 19121331652,
  19008670915, 18895508461, 18781841233, 18667666133, 18552980021, 18437779711, 18322061973, 18205817630, 18089049265, 17971753507,
  17853926935, 17735566079, 17616667415, 17497221178, 17377229936, 17256690004, 17135597653, 17013949070, 16891733930, 16768954788,
  16645607675, 16521688532, 16397193246, 16272117637, 16146457457, 16020208386, 15893359105, 15765912082, 15637862774, 15509206557,
  15379938726, 15250054494, 15119636763, 14988753904, 14857224574, 14725058379, 14592235035, 14458749035, 14324610160, 14189797316,
  14054304703, 13918221431, 13781446300, 13643973124, 13505795618, 13366907338, 13227301721, 13086972082, 12945928710, 12804147435,
  12661621127, 12518342461, 12374321982, 12229534002, 12083970721, 11937642838, 11790523405, 11642661604, 11494010566, 11344542024,
  11194246962, 11043116090, 10891139899, 10738329487, 10584653930, 10430102933, 10274665941, 10118332060, 9961112586, 9802973489,
  9643902897, 9483888605, 9322952336, 9161064923, 8998160964, 8834280987, 8669398498, 8503476361, 8336540413, 8168530470,
  7999481931, 7829320374, 7658066973, 7485692907, 7312177323, 7137504279, 6961649467, 6784587373, 6606299063, 6426760861,
  6245948224, 6063837381, 5880395973, 5695619910, 5509453804, 5321865765, 5132822169, 4942287210, 4750222616, 4556588522,
  4361341280, 4164435361, 3965821315, 3765457569, 3563272119, 3359203009, 3153183031, 2945138459, 2734988367, 2522644054,
  2308006634, 2090970155, 1871403045, 1649163743, 1424089378, 1195989342, 964639681, 729766586, 491034698, 248016387,
  0]

private def c171_out : List Nat :=
[0, 189165374, 377733604, 565704675, 753078570, 939855275, 1126034776, 1311617059, 1496602112, 1680989924,
  1864780483, 2047973780, 2230569805, 2412568550, 2593970008, 2774774171, 2954981034, 3134590591, 3313602837, 3492017769,
  3669835384, 3847055680, 4023678655, 4199704308, 4375132639, 4549963649, 4724197340, 4897833713, 5070872771, 5243314518,
  5415158957, 5586406093, 5757055932, 5927108479, 6096563741, 6265421725, 6433682439, 6601345891, 6768412090, 6934881045,
  7100752766, 7266027263, 7430704547, 7594784630, 7758267522, 7921153236, 8083441784, 8245133178, 8406227432, 8566724558,
  8726624569, 8885927479, 9044633302, 9202742051, 9360253739, 9517168380, 9673485988, 9829206577, 9984330159, 10138856749,
  10292786359, 10446119002, 10598854691, 10750993438, 10902535256, 11053480155, 11203828147, 11353579242, 11502733450, 11651290781,
  11799251243, 11946614844, 12093381592, 12239551492, 12385124550, 12530100770, 12674480155, 12818262707, 12961448428, 13104037317,
  13246029373, 13387424592, 13528222970, 13668424501, 13808029177, 13947036989, 14085447926, 14223261974, 14360479119, 14497099343,
  14633122627, 14768548949, 14903378285, 15037610608, 15171245889, 15304284097, 15436725197, 15568569151, 15699815918, 15830465455,
  15960517714, 16089972644, 16218830190, 16347090294, 16474752894, 16601817923, 16728285310, 16854154980, 16979426852, 17104100840,
  17228176854, 17351654798, 17474534570, 17596816062, 17718499159, 17839583739, 17960069675, 18079956830, 18199245059, 18317934210,
  18436024120, 18553514635, 18670405611, 18786696913, 18902388416, 19017480007, 19131971582, 19245863043, 19359154302, 19471845278,
  19583935897, 19695426093, 19806315808, 19916604991, 20026293596, 20135381587, 20243868932, 20351755608, 20459041596, 20565726885,
  20671811469, 20777295349, 20882178531, 20986461026, 21090142852, 21193224032, 21295704594, 21397584572, 21498864006, 21599542939,
  21699621421, 21799099504, 21897977247, 21996254711, 22093931962, 22191009070, 22287486108, 22383363154, 22478640290, 22573317599,
  22667395170, 22760873094, 22853751465, 22946030380, 23037709941, 23128790250, 23219271412, 23309153535, 23398436732, 23487121115,
  23575206798, 23662693898, 23749582533, 23835872824, 23921564891, 24006658858, 24091154849, 24175052990, 24258353407, 24341056227,
  24423161578, 24504669589, 24585580390, 24665894110, 24745610878, 24824730825, 24903254081, 24981180775, 25058511037, 25135244996,
  25211382780, 25286924517, 25361870333, 25436220355, 25509974707, 25583133513, 25655696896, 25727664975, 25799037870, 25869815698,
  25939998574, 26009586611, 26078579922, 26146978625, 26214782834, 26281992660, 26348608210, 26414629589, 26480056897, 26544890231,
  26609129684, 26672775348, 26735827310, 26798285653, 26860150456, 26921421791, 26982099727, 27042184326, 27101675646, 27160573740,
  27218878654, 27276590429, 27333709100, 27390234696, 27446167238, 27501506743, 27556253219, 27610406670, 27663967094, 27716934479,
  27769308807, 27821090052, 27872278179, 27922873145, 27972874898, 28022283378, 28071098515, 28119320229, 28166948432, 28213983025,
  28260423900, 28306270936, 28351524004, 28396182964, 28440247662, 28483717935, 28526593605, 28568874484, 28610560369, 28651651045,
  28692146284, 28732045842, 28771349461, 28810056870, 28848167780, 28885681887, 28922598872, 28958918396, 28994640105, 29029763626,
  29064288567, 29098214517, 29131541044, 29164267697, 29196394003, 29227919465, 29258843565, 29289165758, 29318885476, 29348002123,
  29376515075, 29404423681, 29431727259, 29458425095, 29484516443, 29510000522, 29534876513, 29559143559, 29582800761, 29605847177,
  29628281819, 29650103648, 29671311572, 29691904443, 29711881048, 29731240107, 29749980264, 29768100081, 29785598025, 29802472456,
  29818721603, 29834346865, 29849349623, 29863731239, 29877493417, 29890638011, 29903166312, 29915079592, 29926379081, 29937066015,
  29947141613, 29956607075, 29965463583, 29973712276, 29981354300, 29988390782, 29994822833, 30000651543, 30005877960, 30010503086,
  30014527958, 30017953648, 30020781103, 30023011224, 30024645002, 30025683383, 30026127322, 30025977896, 30025235965, 30023902344,
  30021977857, 30019463366, 30016359657, 30012667497, 30008387635, 30003520800, 29998067703, 29992029065, 29985405589, 29978197927,
  29970406712, 29962032589, 29953076183, 29943538163, 29933419114, 29922719508, 29911439859, 29899580663, 29887142942, 29874126694,
  29860532385, 29846360462, 29831611351, 29816285457, 29800383165, 29783904838, 29766850819, 29749221396, 29731016868, 29712237515,
  29692883594, 29672955341, 29652452970, 29631376635, 29609726506, 29587502730, 29564705431, 29541334710, 29517390607, 29492873177,
  29467782451, 29442118437, 29415881118, 29389070453, 29361686376, 29333728797, 29305197560, 29276092524, 29246413522, 29216160361,
  29185332823, 29153930662, 29121954118, 29089403830, 29056279373, 29022580380, 28988306368, 28953456825, 28918031298, 28882029215,
  28845449971, 28808293488, 28770559096, 28732246092, 28693353740, 28653881272, 28613827886, 28573192745, 28531975077, 28490173973,
  28447788489, 28404817642, 28361260517, 28317116055, 28272383156, 28227060790, 28181147775, 28134643224, 28087545981, 28039854731,
  27991568114, 27942684724, 27893203108, 27843121886, 27792439505, 27741154361, 27689264797, 27636769104, 27583665646, 27529952601,
  27475628085, 27420690156, 27365137009, 27308966680, 27252176834, 27194765385, 27136730106, 27078068566, 27018778498, 26958857297,
  26898302580, 26837111543, 26775281522, 26712809700, 26649693155, 26585928889, 26521513778, 26456444569, 26390717915, 26324330352,
  26257278293, 26189558031, 26121165693, 26052097404, 25982348988, 25911916107, 25840794252, 25768978730, 25696464653, 25623246927,
  25549320234, 25474679020, 25399317475, 25323229578, 25246408924, 25168848783, 25090542071, 25011481313, 24931658607, 24851065576,
  24769693316, 24687532353, 24604572501, 24520802805, 24436211422, 24350785463, 24264510804, 24177371804, 24089350952, 24000428338,
  23910580006, 23820345605, 23729723403, 23638711660, 23547370215, 23455726314, 23363685535, 23271246076, 23178401849, 23085155278,
  22991504504, 22897447646, 22802982805, 22708103673, 22612812700, 22517107927, 22420987371, 22324449031, 22227486362, 22130092734,
  22032275189, 21934040854, 21835369118, 21736253122, 21636709413, 21536731100, 21436320721, 21335499967, 21234233062, 21132512862,
  21030341859, 20927727480, 20824657520, 20721129549, 20617141099, 20512689692, 20407772808, 20302393001, 20196547723, 20090229220,
  19983434836, 19876167159, 19768423500, 19660211780, 19551518616, 19442325022, 19332638936, 19222457475, 19111871331, 19000706201,
  18889042369, 18776876819, 18664206496, 18551028301, 18437339093, 18323135687, 18208414854, 18093167415, 17977395955, 17861097102,
  17744267435, 17626903483, 17509001724, 17390552391, 17271558053, 17152015026, 17031919579, 16911267901, 16790049665, 16668267427,
  16545917219, 16422994980, 16299496598, 16175417894, 16050754619, 15925502453, 15799650077, 15673199959, 15546147556, 15418488244,
  15290217318, 15161329991, 15031909164, 14902023210, 14771490784, 14640321494, 14508495054, 14376005958, 14242863987, 14109048047,
  13974552338, 13839465970, 13703687744, 13567211472, 13430030871, 13292139496, 13153530784, 13014198049, 12874151582, 12733367212,
  12591837808, 12449556046, 12306532472, 12162741397, 12018175021, 11872844043, 11726721514, 11579856618, 11432202485, 11283730848,
  11134432690, 10984298722, 10833319436, 10681505929, 10528827277, 10375273185, 10220833098, 10065496121, 9909273551, 9752131359,
  9594057672, 9435040284, 9275100920, 9114210411, 8952303356, 8789420283, 8625534699, 8460609467, 8294670424, 8127657386,
  7959605751, 7790441099, 7620184603, 7448807442, 7276288762, 7102612622, 6927754714, 6751689525, 6574398119, 6395856821,
  6216041089, 6034927151, 5852482647, 5668703488, 5483534286, 5296943152, 5108896460, 4919358406, 4728290716, 4535653526,
  4341403188, 4145494174, 3947877033, 3748510192, 3547321647, 3344249442, 3139226369, 2932178702, 2723025515, 2511678107,
  2298037591, 2081998016, 1863427811, 1642185413, 1418107952, 1191004820, 960652063, 726775873, 489040889, 247019483,
  0]

private def c172_m0 : List Nat :=
[0, 187478733, 374365327, 560659786, 746362114, 931472315, 1115990395, 1299916360, 1483250217, 1665991973,
  1848141637, 2029699217, 2210664722, 2391038163, 2570819551, 2750008897, 2928606213, 3106611512, 3284024807, 3460846113,
  3637075444, 3812712815, 3987758242, 4162211742, 4336073331, 4509343028, 4682020850, 4854106815, 5025600943, 5196503254,
  5366813768, 5536532505, 5705659486, 5874194733, 6042138268, 6209490114, 6376250293, 6542418829, 6707995745, 6872981064,
  7037374811, 7201177011, 7364387688, 7527006867, 7689034573, 7850470831, 8011315666, 8171569104, 8331231170, 8490301889,
  8648781287, 8806669389, 8963966220, 9120671806, 9276786171, 9432309340, 9587241337, 9741582186, 9895331911, 10048490535,
  10201058082, 10353034573, 10504420031, 10655214477, 10805417931, 10955030414, 11104051944, 11252482541, 11400322221, 11547571002,
  11694228899, 11840295927, 11985772099, 12130657428, 12274951925, 12418655600, 12561768461, 12704290516, 12846221770, 12987562228,
  13128311891, 13268470761, 13408038836, 13547016113, 13685402587, 13823198251, 13960403096, 14097017110, 14233040279, 14368472587,
  14503314015, 14637564541, 14771224141, 14904292788, 15036770451, 15168657096, 15299952687, 15430657183, 15560770541, 15690292713,
  15819223647, 15947563288, 16075311576, 16202468446, 16329033830, 16455007654, 16580389839, 16705180301, 16829378951, 16952985693,
  17076000425, 17198423039, 17320253421, 17441491448, 17562136991, 17682189911, 17801650062, 17920517289, 18038791443, 18156472387,
  18273559991, 18390054133, 18505954702, 18621261598, 18735974729, 18850094010, 18963619364, 19076550721, 19188888019, 19300631202,
  19411780221, 19522335035, 19632295608, 19741661912, 19850433924, 19958611628, 20066195014, 20173184077, 20279578818, 20385379245,
  20490585369, 20595197209, 20699214787, 20802638131, 20905467274, 21007702255, 21109343117, 21210389908, 21310842680, 21410701490,
  21509966398, 21608637468, 21706714769, 21804198372, 21901088353, 21997384790, 22093087766, 22188197366, 22282713678, 22376636794,
  22469966808, 22562703818, 22654847923, 22746399226, 22837357831, 22927723844, 23017497376, 23106678538, 23195267443, 23283264205,
  23370668939, 23457481763, 23543702796, 23629332158, 23714369970, 23798816354, 23882671432, 23965935328, 24048608166, 24130690071,
  24212181168, 24293081581, 24373391436, 24453110857, 24532239970, 24610778899, 24688727768, 24766086700, 24842855818, 24919035244,
  24994625098, 25069625501, 25144036571, 25217858425, 25291091178, 25363734945, 25435789838, 25507255966, 25578133438, 25648422360,
  25718122839, 25787234983, 25855758900, 25923694692, 25991042460, 26057802299, 26123974302, 26189558559, 26254555154, 26318964170,
  26382785687, 26446019780, 26508666518, 26570725965, 26632198182, 26693083222, 26753381135, 26813091965, 26872215749, 26930752519,
  26988702301, 27046065116, 27102840976, 27159029888, 27214631853, 27269646865, 27324074912, 27377915975, 27431170026, 27483837029,
  27535916941, 27587409709, 27638315273, 27688633564, 27738364503, 27787508001, 27836063961, 27884032275, 27931412825, 27978205483,
  28024410110, 28070026557, 28115054662, 28159494252, 28203345142, 28246607134, 28289280018, 28331363569, 28372857551, 28413761712,
  28454075786, 28493799492, 28532932535, 28571474603, 28609425368, 28646784484, 28683551589, 28719726303, 28755308226, 28790296940,
  28824692007, 28858492967, 28891699341, 28924310627, 28956326298, 28987745805, 29018568573, 29048794000, 29078421458, 29107450289,
  29135879807, 29163709293, 29190937996, 29217565131, 29243589876, 29269011369, 29293828710, 29318040953, 29341647108, 29364646134,
  29387036939, 29408818373, 29429989223, 29450548210, 29470493980, 29489825097, 29508540031, 29526637146, 29544114677, 29560973992,
  29577216441, 29592843355, 29607856048, 29622256174, 29636045536, 29649225378, 29661796926, 29673761363, 29685119879, 29695873647,
  29706023823, 29715571543, 29724517901, 29732864000, 29740610923, 29747759737, 29754311490, 29760267186, 29765627785, 29770394283,
  29774567710, 29778148971, 29781138926, 29783538527, 29785348679, 29786570297, 29787204416, 29787251859, 29786713401, 29785589827,
  29783881962, 29781590553, 29778716331, 29775260007, 29771222274, 29766603805, 29761405286, 29755627382, 29749270711, 29742335872,
  29734823473, 29726734106, 29718068403, 29708826917, 29699010085, 29688618389, 29677652292, 29666112780, 29653999820, 29641313847,
  29628055276, 29614224501, 29599821896, 29584847815, 29569302590, 29553186534, 29536499904, 29519242971, 29501415984, 29483019171,
  29464052739, 29444516873, 29424411700, 29403737362, 29382493977, 29360681642, 29338300431, 29315350357, 29291831449, 29267743712,
  29243087127, 29217861652, 29192067220, 29165703740, 29138771098, 29111269112, 29083197618, 29054556424, 29025345315, 28995564048,
  28965212354, 28934290448, 28902798941, 28870737386, 28838105395, 28804902463, 28771128058, 28736781705, 28701862812, 28666370756,
  28630305434, 28593666157, 28556452204, 28518662821, 28480297221, 28441354583, 28401834053, 28361734841, 28321056022, 28279796634,
  28237955678, 28195532222, 28152525191, 28108933470, 28064756013, 28019991623, 27974639397, 27928698163, 27882166594, 27835043316,
  27787326910, 27739015910, 27690108922, 27640604382, 27590500674, 27539796130, 27488489030, 27436577727, 27384060388, 27330935121,
  27277199973, 27222853130, 27167892618, 27112316095, 27056121468, 26999306503, 26941868761, 26883805969, 26825115516, 26765795014,
  26705841654, 26645252768, 26584025536, 26522157032, 26459644255, 26396484080, 26332673251, 26268208423, 26203086131, 26137302788,
  26070854690, 26003737965, 25935948741, 25867482847, 25798335950, 25728503546, 25657980950, 25586763282, 25514845458, 25442222170,
  25368887876, 25294836778, 25220062872, 25144559768, 25068320755, 24991338768, 24913606357, 24835115643, 24755858278, 24675825386,
  24595007529, 24513394558, 24430975559, 24347738736, 24263671252, 24178759044, 24092986537, 24006336299, 23918788511, 23830319334,
  23741465792, 23652226180, 23562598767, 23472581813, 23382235157, 23291586045, 23200540056, 23109095387, 23017245949, 22924994167,
  22832338182, 22739276114, 22645806062, 22551921719, 22457625536, 22362915552, 22267789786, 22172246236, 22076278356, 21979879517,
  21883056761, 21785817215, 21688140268, 21590019061, 21491470142, 21392486618, 21293071029, 21193245065, 21092972950, 20992247539,
  20891071325, 20789451735, 20687376565, 20584843384, 20481849723, 20378393105, 20274471010, 20170085993, 20065235505, 19959911792,
  19854112198, 19747839311, 19641090442, 19533873511, 19426175137, 19317976332, 19209285036, 19100098364, 18990507010, 18880336670,
  18769667627, 18658496867, 18546821333, 18434637928, 18321943510, 18208734894, 18095008850, 17980756201, 17865979530, 17750675466,
  17634840588, 17518471426, 17401564456, 17284109913, 17166110365, 17047562127, 16928461470, 16808804582, 16688581136, 16567793688,
  16446438269, 16324510820, 16202007228, 16078923313, 15955254827, 15830997450, 15706139863, 15580684534, 15454626920, 15327962397,
  15200686260, 15072793722, 14944367685, 14815476520, 14685938884, 14555764383, 14424932733, 14293438427, 14161291246, 14028470096,
  13894969177, 13760877599, 13626094162, 13490612680, 13354426868, 13217530282, 13079916359, 12941578414, 12802526736, 12662737155,
  12522202541, 12380915569, 12238886785, 12096090499, 11952518912, 11808182723, 11663054984, 11517184877, 11370525533, 11223048685,
  11074745317, 10925606139, 10775621642, 10624802924, 10473119061, 10320559758, 10167114460, 10012772273, 9857544493, 9701397090,
  9544318192, 9386295594, 9227351020, 9067455301, 8906543036, 8744654753, 8581763958, 8417833516, 8252889262, 8086871013,
  7919814168, 7751644305, 7582382598, 7412000226, 7240476336, 7067794986, 6893931868, 6718861468, 6542564852, 6365018344,
  6186197401, 6006078252, 5824628538, 5641844169, 5457669757, 5272073412, 5085021510, 4896478245, 4706405345, 4514762945,
  4321507397, 4126593173, 3929970821, 3731598769, 3531405014, 3329327598, 3125299314, 2919246436, 2711088038, 2500735419,
  2288089693, 2073044908, 1855469492, 1635221884, 1412139213, 1186030871, 956672904, 723791503, 487051309, 246024693,
  0]

private def c172_out : List Nat :=
[0, 187471846, 374351574, 560639188, 746334691, 931438089, 1115949387, 1299868591, 1483195708, 1665930745,
  1848073711, 2029624615, 2210583466, 2390950275, 2570725052, 2749907809, 2928498559, 3106497314, 3283904088, 3460718894,
  3636941748, 3812572665, 3987611661, 4162058753, 4335913957, 4509177291, 4681848774, 4853928424, 5025416260, 5196312302,
  5366616570, 5536329085, 5705449869, 5873978942, 6041916327, 6209262047, 6376016124, 6542178582, 6707749444, 6872728735,
  7037116478, 7200912698, 7364117420, 7526730669, 7688752469, 7850182846, 8011021826, 8171269433, 8330925694, 8489990633,
  8648464277, 8806346650, 8963637778, 9120337686, 9276446399, 9431963941, 9586890337, 9741225611, 9894969787, 10048122888,
  10200684938, 10352655958, 10504035971, 10654824998, 10805023060, 10954630177, 11103646368, 11252071652, 11399906046, 11547149567,
  11693802231, 11839864053, 11985335046, 12130215223, 12274504595, 12418203172, 12561310962, 12703827973, 12845754211, 12987089679,
  13127834380, 13267988315, 13407551483, 13546523880, 13684905502, 13822696342, 13959896390, 14096505635, 14232524063, 14367951657,
  14502788399, 14637034267, 14770689237, 14903753281, 15036226369, 15168108468, 15299399540, 15430099546, 15560208441, 15689726178,
  15818652706, 15946987969, 16074731907, 16201884456, 16328445547, 16454415107, 16579793056, 16704579311, 16828773782, 16952376373,
  17075386983, 17197805504, 17319631821, 17440865812, 17561507347, 17681556289, 17801012490, 17919875795, 18038146057, 18155823137,
  18272906906, 18389397242, 18505294034, 18620597182, 18735306593, 18849422183, 18962943875, 19075871600, 19188205294, 19299944902,
  19411090376, 19521641673, 19631598759, 19740961604, 19849730186, 19957904489, 20065484503, 20172470223, 20278861650, 20384658792,
  20489861661, 20594470274, 20698484654, 20801904829, 20904730832, 21006962702, 21108600483, 21209644222, 21310093971, 21409949786,
  21509211728, 21607879862, 21705954255, 21803434979, 21900322110, 21996615726, 22092315910, 22187422747, 22281936325, 22375856736,
  22469184074, 22561918436, 22654059923, 22745608636, 22836564679, 22926928159, 23016699188, 23105877875, 23194464334, 23282458678,
  23369861023, 23456671487, 23542890188, 23628517247, 23713552784, 23797996921, 23881849781, 23965111488, 24047782165, 24129861937,
  24211350929, 24292249266, 24372557073, 24452274475, 24531401597, 24609938563, 24687885497, 24765242522, 24842009761, 24918187336,
  24993775368, 25068773976, 25143183279, 25217003394, 25290234436, 25362876520, 25434929757, 25506394258, 25577270130, 25647557480,
  25717256414, 25786367041, 25854889468, 25922823798, 25990170131, 26056928563, 26123099186, 26188682090, 26253677359, 26318085077,
  26381905323, 26445138172, 26507783693, 26569841950, 26631313004, 26692196908, 26752493712, 26812203459, 26871326187, 26929861928,
  26987810708, 27045172547, 27101947458, 27158135448, 27213736517, 27268750659, 27323177863, 27377018109, 27430271369, 27482937608,
  27535016781, 27586508837, 27637413716, 27687731347, 27737461652, 27786604542, 27835159920, 27883127677, 27930507696, 27977299849,
  28023503996, 28069119989, 28114147666, 28158586853, 28202437366, 28245699006, 28288371563, 28330454813, 28371948518, 28412852427,
  28453166275, 28492889780, 28532022647, 28570564564, 28608515202, 28645874217, 28682641246, 28718815908, 28754397804, 28789386515,
  28823781603, 28857582609, 28890789054, 28923400434, 28955416224, 28986835874, 29017658809, 29047884427, 29077512100, 29106541171,
  29134970952, 29162800725, 29190029739, 29216657208, 29242682311, 29268104186, 29292921932, 29317134604, 29340741211, 29363740713,
  29386132017, 29407913973, 29429085368, 29449644923, 29469591285, 29488923016, 29507638587, 29525736362, 29543214576, 29560074597,
  29576317774, 29591945438, 29606958904, 29621359825, 29635150004, 29648330685, 29660903093, 29672868412, 29684227832, 29694982525,
  29705133647, 29714682334, 29723629681, 29731976789, 29739724742, 29746874606, 29753427430, 29759384218, 29764745929, 29769513559,
  29773688138, 29777270571, 29780261718, 29782662530, 29784473913, 29785696781, 29786332170, 29786380902, 29785843752, 29784721506,
  29783014987, 29780724944, 29777852106, 29774397184, 29770360871, 29765743841, 29760546779, 29754770351, 29748415174, 29741481846,
  29733970977, 29725883157, 29717219019, 29707979115, 29698163883, 29687773804, 29676809341, 29665271480, 29653160189, 29640475902,
  29627219033, 29613389977, 29598989108, 29584016779, 29568473323, 29552359052, 29535674224, 29518419108, 29500593955, 29482198992,
  29463234426, 29443700442, 29423597166, 29402924740, 29381683283, 29359872892, 29337493640, 29314545541, 29291028622, 29266942889,
  29242288323, 29217064882, 29191272499, 29164911083, 29137980519, 29110480626, 29082411239, 29053772167, 29024563194, 28994784077,
  28964434548, 28933514821, 28902025507, 28869966159, 28837336388, 28804135690, 28770363532, 28736019440, 28701102822, 28665613053,
  28629550032, 28592913070, 28555701445, 28517914403, 28479551157, 28440610886, 28401092736, 28360995917, 28320319503, 28279062532,
  28237224006, 28194802993, 28151798417, 28108209163, 28064034185, 28019272287, 27973922565, 27927983848, 27881454807, 27834334069,
  27786620215, 27738311779, 27689407367, 27639905414, 27589804305, 27539102372, 27487797893, 27435889223, 27383374529, 27330251917,
  27276519436, 27222175271, 27167217449, 27111643627, 27055451712, 26998639469, 26941204460, 26883144411, 26824456713, 26765138976,
  26705188392, 26644602292, 26583377856, 26521512158, 26459002198, 26395844850, 26332036859, 26267574879, 26202455445, 26136674970,
  26070229749, 26003115912, 25935329586, 25866866599, 25797722619, 25727893142, 25657373483, 25586158761, 25514243892, 25441623569,
  25368292249, 25294244135, 25219473221, 25143973119, 25067737117, 24990758151, 24913028769, 24834541093, 24755286775, 24675256940,
  24594442148, 24512832251, 24430416335, 24347182603, 24263118219, 24178209119, 24092439730, 24005792618, 23918247965, 23829781930,
  23740931531, 23651695062, 23562070792, 23472056981, 23381713468, 23291067499, 23200024653, 23108583127, 23016736832, 22924488193,
  22831835351, 22738776426, 22645309517, 22551428317, 22457135277, 22362428436, 22267305813, 22171765406, 22075800669, 21979404973,
  21882585360, 21785348957, 21687675153, 21589557089, 21491011312, 21392030931, 21292618485, 21192795663, 21092526690, 20991804422,
  20890631351, 20789014904, 20686942876, 20584412837, 20481422319, 20377968844, 20274049892, 20169668018, 20064820672, 19959500101,
  19853703649, 19747433904, 19640688178, 19533474390, 19425779159, 19317583497, 19208895344, 19099711815, 18990123604, 18879956407,
  18769290507, 18658122889, 18546450498, 18434270235, 18321578959, 18208373485, 18094650584, 17980401077, 17865627549, 17750326628,
  17634494893, 17518128874, 17401225047, 17283773646, 17165777241, 17047232146, 16928134632, 16808480886, 16688260583, 16567476278,
  16446124002, 16324199695, 16201699245, 16078618473, 15954953130, 15830698896, 15705844452, 15580392266, 15454337795, 15327676415,
  15200403421, 15072514026, 14944091131, 14815203109, 14685668616, 14555497258, 14424668750, 14293177586, 14161033548, 14028215540,
  13894717763, 13760629327, 13625849033, 13490370693, 13354188024, 13217294581, 13079683801, 12941348999, 12802300464, 12662514026,
  12521982555, 12380698725, 12238673083, 12095879940, 11952311496, 11807978450, 11662853854, 11516986890, 11370330689, 11222856984,
  11074556758, 10925420723, 10775439369, 10624623794, 10472943074, 10320386914, 10166944759, 10012605715, 9857381078, 9701236818,
  9544161063, 9386141607, 9227200175, 9067307599, 8906398476, 8744513335, 8581625683, 8417698383, 8252757272, 8086742166,
  7919688464, 7751521744, 7582263180, 7411883951, 7240363204, 7067684996, 6893825020, 6718757763, 6542464289, 6364920923,
  6186103123, 6005987117, 5824540545, 5641759318, 5457588049, 5271994847, 5084946088, 4896405966, 4706336209, 4514696951,
  4321444545, 4126533463, 3929914254, 3731545345, 3531354732, 3329280459, 3125255318, 2919205583, 2711050328, 2500700852,
  2288058268, 2073016626, 1855444353, 1635199887, 1412120359, 1186015159, 956660335, 723782077, 487045025, 246021551,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 630 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 500 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 104317785 105126450 1000000 tailC_130_1024 500 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 351722683300 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    351722683300 * 808665 ^ 120 ≤ 4 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 4 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 630, (runPrimalTours 630 130 1024 120 (gsInitList180 630)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 630) (b := 130) (epsP := 1024) (s_sub_b := 500) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 104317785) (bp := 105126450) (p := 808665) (q := 1000000)
    (D := 1000000000) (A := 351722683300) (B := 4) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 630 170 44000 9 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 460) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 630 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 459) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 630 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 458) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 630 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 458) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 630 172 44000 17 c171_out = c172_out := by
  have ha0 : runPrimalTours 630 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 630 172 44000 17 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 630 172 44000 t c171_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 630 172 44000 14 3 c171_out).trans
        ((congrArg (runPrimalTours 630 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 630 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 630 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 187469623 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 630 W14_D_FIN W14_EPS_172 (runCone 630 w14OuterCone c172_out) = 187469623 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 187469623 D24 (2669417 * 2669417) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 630 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 630 630 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 630 630 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 630, (gsSchedUQ24_180 630 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 630 w14OuterStages = (runPrimalTours 630 172 W14_EPS_172 17 (runPrimalTours 630 171 W14_EPS_172 3 (runPrimalTours 630 170 W14_EPS_172 9 (runPrimalTours 630 130 W14_EPS_PRE 120 (gsInitList180 630))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 630 w14OuterStages = (runPrimalTours 630 172 44000 17 (runPrimalTours 630 171 44000 3 (runPrimalTours 630 170 44000 9 (runPrimalTours 630 130 1024 120 (gsInitList180 630))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 630, (runPrimalTours 630 170 44000 9 (runPrimalTours 630 130 1024 120 (gsInitList180 630))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h_stage0_le r hr
  have h2 : ∀ r ≤ 630, (runPrimalTours 630 171 44000 3 (runPrimalTours 630 170 44000 9 (runPrimalTours 630 130 1024 120 (gsInitList180 630)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 630 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 630) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 630) (le_refl 630)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 630) (le_refl 630)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 187469623 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 630 W14_D_FIN W14_EPS_172
            (runCone 630 w14OuterCone (gsSchedUQ24_180 630 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 630 W14_D_FIN W14_EPS_172 (runCone 630 w14OuterCone c172_out) := hmono_n
      _ = 187469623 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((187469623 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2669417 * 2669417 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
