import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 552` Hermite Multiplier (`gamma = 1350426 / 10000 = 135.042600`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x3 -> 170x3 -> 171x2 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `164603985` (`gamma_exact = 135.041350 <= 135.042600`).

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
def W14_GAMMA_NUM : Nat := 1350426
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 3 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 23 W14_EPS_172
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
[0, 1391764288, 2778476800, 4160137536, 5536746496, 6908303680, 8274809088, 9636262720, 10992664576, 12344014656,
  13690312960, 15031559488, 16367754240, 17698897216, 19024988416, 20346027840, 21662015488, 22972951360, 24278835456, 25579667776,
  26875448320, 28166177088, 29451854080, 30732479296, 32008052736, 33278574400, 34544044288, 35804462400, 37059828736, 38310143296,
  39555406080, 40795617088, 42030776320, 43260883776, 44485939456, 45705943360, 46920895488, 48130795840, 49335644416, 50535441216,
  51730186240, 52919879488, 54104520960, 55284110656, 56458648576, 57628134720, 58792569088, 59951951680, 61106282496, 62255561536,
  63399788800, 64538964288, 65673088000, 66802159936, 67926180096, 69045148480, 70159065088, 71267929920, 72371742976, 73470504256,
  74564213760, 75652871488, 76736477440, 77815031616, 78888534016, 79956984640, 81020383488, 82078730560, 83132025856, 84180269376,
  85223461120, 86261601088, 87294689280, 88322725696, 89345710336, 90363643200, 91376524288, 92384353600, 93387131136, 94384856896,
  95377530880, 96365153088, 97347723520, 98325242176, 99297709056, 100265124160, 101227487488, 102184799040, 103137058816, 104084266816,
  105026423040, 105963527488, 106895580160, 107822581056, 108744530176, 109661427520, 110573273088, 111480066880, 112381808896, 113278499136,
  114170137600, 115056724288, 115938259200, 116814742336, 117686173696, 118552553280, 119413881088, 120270157120, 121121381376, 121967553856,
  122808674560, 123644743488, 124475760640, 125301726016, 126122639616, 126938501440, 127749311488, 128555069760, 129355776256, 130151430976,
  130942033920, 131727585088, 132508084480, 133283532096, 134053927936, 134819272000, 135579564288, 136334804800, 137084993536, 137830130496,
  138570215680, 139305249088, 140035230720, 140760160576, 141480038656, 142194864960, 142904639488, 143609362240, 144309033216, 145003652416,
  145693219840, 146377735488, 147057199360, 147731611456, 148400971776, 149065280320, 149724537088, 150378742080, 151027895296, 151671996736,
  152311046400, 152945044288, 153573990400, 154197884736, 154816727296, 155430518080, 156039257088, 156642944320, 157241579776, 157835163456,
  158423695360, 159007175488, 159585603840, 160158980416, 160727305216, 161290578240, 161848799488, 162401968960, 162950086656, 163493152576,
  164031166720, 164564129088, 165092039680, 165614898496, 166132705536, 166645460800, 167153164288, 167655816000, 168153415936, 168645964096,
  169133460480, 169615905088, 170093297920, 170565638976, 171032928256, 171495165760, 171952351488, 172404485440, 172851567616, 173293598016,
  173730576640, 174162503488, 174589378560, 175011201856, 175427973376, 175839693120, 176246361088, 176647977280, 177044541696, 177436054336,
  177822515200, 178203924288, 178580281600, 178951587136, 179317840896, 179679042880, 180035193088, 180386291520, 180732338176, 181073333056,
  181409276160, 181740167488, 182066007040, 182386794816, 182702530816, 183013215040, 183318847488, 183619428160, 183914957056, 184205434176,
  184490859520, 184771233088, 185046554880, 185316824896, 185582043136, 185842209600, 186097324288, 186347387200, 186592398336, 186832357696,
  187067265280, 187297121088, 187521925120, 187741677376, 187956377856, 188166026560, 188370623488, 188570168640, 188764662016, 188954103616,
  189138493440, 189317831488, 189492117760, 189661352256, 189825534976, 189984665920, 190138745088, 190287772480, 190431748096, 190570671936,
  190704544000, 190833364288, 190957132800, 191075849536, 191189514496, 191298127680, 191401689088, 191500198720, 191593656576, 191682062656,
  191765416960, 191843719488, 191916970240, 191985169216, 192048316416, 192106411840, 192159455488, 192207447360, 192250387456, 192288275776,
  192321112320, 192348897088, 192371630080, 192389311296, 192401940736, 192409518400, 192412044288, 192409518400, 192401940736, 192389311296,
  192371630080, 192348897088, 192321112320, 192288275776, 192250387456, 192207447360, 192159455488, 192106411840, 192048316416, 191985169216,
  191916970240, 191843719488, 191765416960, 191682062656, 191593656576, 191500198720, 191401689088, 191298127680, 191189514496, 191075849536,
  190957132800, 190833364288, 190704544000, 190570671936, 190431748096, 190287772480, 190138745088, 189984665920, 189825534976, 189661352256,
  189492117760, 189317831488, 189138493440, 188954103616, 188764662016, 188570168640, 188370623488, 188166026560, 187956377856, 187741677376,
  187521925120, 187297121088, 187067265280, 186832357696, 186592398336, 186347387200, 186097324288, 185842209600, 185582043136, 185316824896,
  185046554880, 184771233088, 184490859520, 184205434176, 183914957056, 183619428160, 183318847488, 183013215040, 182702530816, 182386794816,
  182066007040, 181740167488, 181409276160, 181073333056, 180732338176, 180386291520, 180035193088, 179679042880, 179317840896, 178951587136,
  178580281600, 178203924288, 177822515200, 177436054336, 177044541696, 176647977280, 176246361088, 175839693120, 175427973376, 175011201856,
  174589378560, 174162503488, 173730576640, 173293598016, 172851567616, 172404485440, 171952351488, 171495165760, 171032928256, 170565638976,
  170093297920, 169615905088, 169133460480, 168645964096, 168153415936, 167655816000, 167153164288, 166645460800, 166132705536, 165614898496,
  165092039680, 164564129088, 164031166720, 163493152576, 162950086656, 162401968960, 161848799488, 161290578240, 160727305216, 160158980416,
  159585603840, 159007175488, 158423695360, 157835163456, 157241579776, 156642944320, 156039257088, 155430518080, 154816727296, 154197884736,
  153573990400, 152945044288, 152311046400, 151671996736, 151027895296, 150378742080, 149724537088, 149065280320, 148400971776, 147731611456,
  147057199360, 146377735488, 145693219840, 145003652416, 144309033216, 143609362240, 142904639488, 142194864960, 141480038656, 140760160576,
  140035230720, 139305249088, 138570215680, 137830130496, 137084993536, 136334804800, 135579564288, 134819272000, 134053927936, 133283532096,
  132508084480, 131727585088, 130942033920, 130151430976, 129355776256, 128555069760, 127749311488, 126938501440, 126122639616, 125301726016,
  124475760640, 123644743488, 122808674560, 121967553856, 121121381376, 120270157120, 119413881088, 118552553280, 117686173696, 116814742336,
  115938259200, 115056724288, 114170137600, 113278499136, 112381808896, 111480066880, 110573273088, 109661427520, 108744530176, 107822581056,
  106895580160, 105963527488, 105026423040, 104084266816, 103137058816, 102184799040, 101227487488, 100265124160, 99297709056, 98325242176,
  97347723520, 96365153088, 95377530880, 94384856896, 93387131136, 92384353600, 91376524288, 90363643200, 89345710336, 88322725696,
  87294689280, 86261601088, 85223461120, 84180269376, 83132025856, 82078730560, 81020383488, 79956984640, 78888534016, 77815031616,
  76736477440, 75652871488, 74564213760, 73470504256, 72371742976, 71267929920, 70159065088, 69045148480, 67926180096, 66802159936,
  65673088000, 64538964288, 63399788800, 62255561536, 61106282496, 59951951680, 58792569088, 57628134720, 56458648576, 55284110656,
  54104520960, 52919879488, 51730186240, 50535441216, 49335644416, 48130795840, 46920895488, 45705943360, 44485939456, 43260883776,
  42030776320, 40795617088, 39555406080, 38310143296, 37059828736, 35804462400, 34544044288, 33278574400, 32008052736, 30732479296,
  29451854080, 28166177088, 26875448320, 25579667776, 24278835456, 22972951360, 21662015488, 20346027840, 19024988416, 17698897216,
  16367754240, 15031559488, 13690312960, 12344014656, 10992664576, 9636262720, 8274809088, 6908303680, 5536746496, 4160137536,
  2778476800, 1391764288, 0]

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

private def tailC_169_44000 : List Nat :=
[50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283, 49640045,
  49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834, 48739360, 48647499,
  48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652, 47704974, 47602348,
  47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646, 46566144, 46451052,
  46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553, 45366797, 45243136,
  45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610, 44081117, 43947570,
  43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092, 42682142, 42536933,
  42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552, 41163010, 41003976,
  40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523, 39690069, 39595536,
  39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290, 37813796, 37601635,
  37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725, 35681036, 35439910,
  35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760, 33144574, 32863765,
  32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114, 30183911, 29825491,
  29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643, 26502229, 26087431,
  25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115, 21733163, 21161145,
  20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384, 14693857, 13764184,
  12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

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
[0, 199255600, 397791768, 595608512, 792705841, 989083762, 1184742283, 1379681413, 1573901159, 1767401530,
  1960182533, 2152244176, 2343586467, 2534209413, 2724113021, 2913297298, 3101762251, 3289507885, 3476534207, 3662841222,
  3848428935, 4033297351, 4217446473, 4400876304, 4583586847, 4765578103, 4946850073, 5127402757, 5307236154, 5486350262,
  5664745078, 5842420598, 6019376815, 6195613723, 6371131313, 6545929574, 6720008495, 6893368061, 7066008258, 7237929070,
  7409130479, 7579612466, 7749375012, 7918418096, 8086741698, 8254345796, 8421230368, 8587395392, 8752840846, 8917566707,
  9081572953, 9244859561, 9407426509, 9569273776, 9730401340, 9890809179, 10050497273, 10209465602, 10367714147, 10525242889,
  10682051810, 10838140894, 10993510124, 11148159486, 11302088965, 11455298548, 11607788224, 11759557981, 11910607811, 12060937705,
  12210547656, 12359437658, 12507607707, 12655057799, 12801787933, 12947798109, 13093088328, 13237658592, 13381508906, 13524639275,
  13667049706, 13808740208, 13949710791, 14089961467, 14229492249, 14368303151, 14506394190, 14643765383, 14780416750, 14916348311,
  15051560087, 15186052102, 15319824381, 15452876949, 15585209834, 15716823064, 15847716668, 15977890677, 16107345122, 16236080036,
  16364095453, 16491391407, 16617967933, 16743825067, 16868962847, 16993381309, 17117080492, 17240060435, 17362321176, 17483862755,
  17604685211, 17724788585, 17844172916, 17962838244, 18080784609, 18198012051, 18314520609, 18430310321, 18545381227, 18659733364,
  18773366769, 18886281478, 18998477527, 19109954949, 19220713778, 19330754045, 19440075780, 19548679012, 19656563767, 19763730069,
  19870177941, 19975907403, 20080918473, 20185211166, 20288785494, 20391641466, 20493779088, 20595198363, 20695899290, 20795881864,
  20895146075, 20993691911, 21091519354, 21188628381, 21285018964, 21380691071, 21475644662, 21569879693, 21663396112, 21756193862,
  21848272878, 21939633088, 22030274412, 22120196761, 22209400039, 22297884139, 22385648946, 22472694333, 22559020162, 22644626285,
  22729512541, 22813678755, 22897124738, 22979850286, 23061855179, 23143139179, 23223702065, 23303543635, 23382663705, 23461062106,
  23538738686, 23615693308, 23691925857, 23767436227, 23842224327, 23916290081, 23989633426, 24062254315, 24134152712, 24205328594,
  24275781952, 24345512788, 24414521116, 24482806960, 24550370357, 24617211353, 24683330005, 24748726380, 24813400553, 24877352609,
  24940582642, 25003090754, 25064877055, 25125941663, 25186284702, 25245906304, 25304806607, 25362985756, 25420443901, 25477181199,
  25533197810, 25588493900, 25643069639, 25696925201, 25750060764, 25802476510, 25854172629, 25905149322, 25955406793, 26004945246,
  26053764888, 26101865923, 26149248559, 26195913001, 26241859454, 26287088128, 26331599231, 26375392969, 26418469546, 26460829162,
  26502472015, 26543398299, 26583608206, 26623101923, 26661879634, 26699941516, 26737287743, 26773918482, 26809833896, 26845034142,
  26879519369, 26913289723, 26946345343, 26978686360, 27010312897, 27041225067, 27071422975, 27100906715, 27129676373, 27157732023,
  27185073728, 27211701539, 27237615496, 27262815627, 27287301946, 27311074454, 27334133139, 27356477975, 27378108920, 27399025915,
  27419228887, 27438717744, 27457492377, 27475552659, 27492898444, 27509529566, 27525445840, 27540647058, 27555132991, 27568903387,
  27581957971, 27594296443, 27605918477, 27616823721, 27627011796, 27636482293, 27645234775, 27653268773, 27660583788, 27667179285,
  27673054695, 27678209412, 27682642791, 27686354148, 27689342755, 27691607842, 27693148591, 27693964137, 27694053564, 27693415900,
  27692050116, 27689955124, 27687129770, 27683572831, 27679283011, 27674258936, 27668499147, 27662002092, 27654766121, 27646789472,
  27638070264, 27628606479, 27618395949, 27607436329, 27595725064, 27583264277, 27570056137, 27556102691, 27541405825, 27525967472,
  27509789528, 27492874572, 27475223823, 27456839107, 27437722213, 27417874893, 27397298862, 27375995797, 27353967338, 27331215088,
  27307740567, 27283545303, 27258630786, 27232998468, 27206649764, 27179586051, 27151808620, 27123318771, 27094117768, 27064206834,
  27033587155, 27002259828, 26970225961, 26937486623, 26904042844, 26869895614, 26835045884, 26799494565, 26763242526, 26726290545,
  26688639411, 26650289872, 26611242637, 26571498371, 26531057697, 26489921873, 26448092672, 26405570458, 26362355668, 26318448577,
  26273849418, 26228558496, 26182575952, 26135901881, 26088537063, 26040481494, 25991735122, 25942297848, 25892169522, 25841349947,
  25789838876, 25737636141, 25684741392, 25631154226, 25576874186, 25521900900, 25466233803, 25409872272, 25352815772, 25295063566,
  25236615300, 25177470262, 25117627529, 25057086116, 24995844973, 24933902986, 24871259134, 24807912168, 24743860767, 24679103541,
  24613639027, 24547465859, 24480582421, 24412987017, 24344677872, 24275653390, 24205911764, 24135450699, 24064268227, 23992362194,
  23919730176, 23846369967, 23772278914, 23697454658, 23621894286, 23545595070, 23468554081, 23390768253, 23312234422, 23232949260,
  23152909270, 23072110836, 22990550188, 22908223396, 22825126378, 22741254836, 22656604472, 22571170598, 22484948315, 22397932504,
  22310117811, 22221498629, 22132069089, 22041823031, 21950753993, 21858855184, 21766119546, 21672539523, 21578107140, 21482813970,
  21386651084, 21289609001, 21191677633, 21092846212, 20993103240, 20892436299, 20790831982, 20688275740, 20584751675, 20480242301,
  20374728177, 20268187459, 20160595236, 20051921812, 19942772739, 19833155940, 19723058036, 19612460043, 19501369902, 19389784732,
  19277795229, 19165227092, 19052160608, 18938592764, 18824520508, 18709940745, 18594850336, 18479246100, 18363124810, 18246477291,
  18129306131, 18011607962, 17893379366, 17774616876, 17655316973, 17535469894, 17415078212, 17294138246, 17172646270, 17050598476,
  16927984541, 16804807026, 16681061966, 16556745305, 16431852935, 16306380681, 16180324299, 16053679474, 15926434891, 15798593023,
  15670149332, 15541099199, 15411437925, 15281160727, 15150350512, 15019075658, 14887154827, 14754597631, 14621383791, 14487507807,
  14352979466, 14217777680, 14081896655, 13945425508, 13808263047, 13670403091, 13531839364, 13392565429, 13252574729, 13111860588,
  12970433303, 12828268711, 12685359691, 12541698927, 12397296974, 12252128152, 12106184670, 11959477237, 11811978915, 11663738897,
  11514710324, 11364864940, 11214193740, 11062687446, 10910336562, 10757152198, 10603103443, 10448180016, 10292371375, 10135666641,
  9978077124, 9819568811, 9660129846, 9499748040, 9338445134, 9176191979, 9012923192, 8848679322, 8683433895, 8517149797,
  8349852887, 8181483005, 8012075575, 7841556202, 7669946087, 7497216438, 7323346432, 7148320160, 6972113348, 6794700518,
  6616062774, 6436176481, 6255017139, 6072561024, 5888775825, 5703657506, 5517150736, 5329223686, 5139842798, 4948972338,
  4756574111, 4562608337, 4367031462, 4169798059, 3970858791, 3770172210, 3567666454, 3363279723, 3156944989, 2948588731,
  2738130259, 2525481147, 2310542834, 2093209760, 1873350830, 1650825080, 1425470406, 1197097223, 965483011, 730356108,
  491384737, 248148431, 0]

private def eVec130 : List Nat :=
[0, 8172327, 16320876, 24445438, 32545805, 40621769, 48673125, 56699670, 64701200, 72677514,
  80628414, 88553700, 96453175, 104326644, 112173913, 119994790, 127789083, 135556603, 143297160, 151010569,
  158696644, 166355201, 173986057, 181589032, 189163945, 196710618, 204228875, 211718539, 219179438, 226611398,
  234014248, 241387820, 248731944, 256046453, 263331183, 270585969, 277810649, 285005062, 292169048, 299302449,
  306405109, 313476871, 320517583, 327527092, 334505247, 341451899, 348366900, 355250105, 362101367, 368920545,
  375707496, 382462081, 389184160, 395873597, 402530256, 409154004, 415744707, 422302235, 428826459, 435317250,
  441774484, 448198035, 454587780, 460943597, 467265368, 473552973, 479806296, 486025221, 492209635, 498359427,
  504474485, 510554700, 516599965, 522610176, 528585226, 534525014, 540429438, 546298400, 552131800, 557929544,
  563691535, 569417681, 575107889, 580762071, 586380136, 591961998, 597507571, 603016772, 608489517, 613925726,
  619325320, 624688220, 630014349, 635303634, 640556000, 645771376, 650949691, 656090876, 661194864, 666261589,
  671290986, 676282992, 681237546, 686154588, 691034059, 695875901, 700680059, 705446479, 710175108, 714865893,
  719518786, 724133738, 728710700, 733249628, 737750477, 742213203, 746637766, 751024124, 755372239, 759682073,
  763953590, 768186755, 772381534, 776537895, 780655807, 784735241, 788776168, 792778560, 796742393, 800667642,
  804554284, 808402296, 812211659, 815982352, 819714358, 823407659, 827062240, 830678087, 834255186, 837793525,
  841293094, 844753882, 848175882, 851559085, 854903486, 858209081, 861475864, 864703833, 867892988, 871043326,
  874154850, 877227561, 880261462, 883256557, 886212850, 889130349, 892009060, 894848992, 897650154, 900412557,
  903136211, 905821130, 908467327, 911074817, 913643615, 916173737, 918665202, 921118031, 923532246, 925907871,
  928244934, 930543462, 932803485, 935025036, 937208147, 939352855, 941459197, 943527212, 945556939, 947548422,
  949501704, 951416830, 953293848, 955132807, 956933755, 958696745, 960421829, 962109062, 963758501, 965370201,
  966944221, 968480622, 969979464, 971440810, 972864724, 974251270, 975600516, 976912527, 978187373, 979425124,
  980625850, 981789623, 982916516, 984006603, 985059960, 986076662, 987056786, 988000412, 988907617, 989778482,
  990613088, 991411516, 992173850, 992900172, 993590568, 994245123, 994863923, 995447054, 995994605, 996506663,
  996983319, 997424661, 997830781, 998201770, 998537720, 998838723, 999104873, 999336263, 999532989, 999695146,
  999822829, 999916134, 999975158, 1000000000, 999990756, 999947526, 999870408, 999759501, 999614906, 999436723,
  999225053, 998979997, 998701657, 998390135, 998045533, 997667955, 997257503, 996814281, 996338394, 995829946,
  995289040, 994715783, 994110279, 993472634, 992802954, 992101345, 991367914, 990602767, 989806010, 988977752,
  988118099, 987227158, 986305039, 985351848, 984367694, 983352685, 982306930, 981230537, 980123615, 978986272,
  977818619, 976620763, 975392816, 974134884, 972847080, 971529511, 970182287, 968805519, 967399315, 965963787,
  964499044, 963005195, 961482351, 959930622, 958350117, 956740948, 955103223, 953437054, 951742549, 950019820,
  948268976, 946490127, 944683383, 942848855, 940986652, 939096986, 937180070, 935236113, 933265322, 931267905,
  929244066, 927194008, 925117933, 923016042, 920888532, 918735601, 916557444, 914354255, 912126228, 909873553,
  907596419, 905295015, 902969527, 900620141, 898247040, 895850408, 893430424, 890987270, 888521121, 886032157,
  883520552, 880986480, 878430114, 875851626, 873251186, 870628963, 867985124, 865319835, 862633262, 859925569,
  857196917, 854447468, 851677382, 848886817, 846075932, 843244883, 840393824, 837522909, 834632292, 831722124,
  828792555, 825843734, 822875810, 819888929, 816883238, 813858881, 810816002, 807754742, 804675244, 801577648,
  798462093, 795328717, 792177657, 789009050, 785823029, 782619730, 779399285, 776161826, 772907484, 769636389,
  766348669, 763044452, 759723866, 756387037, 753034088, 749665145, 746280330, 742879766, 739463573, 736031871,
  732584781, 729122420, 725644906, 722152356, 718644885, 715122607, 711585637, 708034088, 704468072, 700887701,
  697293083, 693684331, 690061551, 686424852, 682774340, 679110124, 675432306, 671740993, 668036288, 664318294,
  660587113, 656842847, 653085597, 649315462, 645532541, 641736932, 637928734, 634108044, 630274956, 626429567,
  622571972, 618702263, 614820535, 610926880, 607021389, 603104154, 599175264, 595234810, 591282881, 587319565,
  583344949, 579359120, 575362164, 571354168, 567335216, 563305393, 559264781, 555213464, 551151525, 547079044,
  542996104, 538902784, 534799165, 530685326, 526571487, 522457648, 518343809, 514229970, 510116131, 506002292,
  501888453, 497774614, 493660775, 489546936, 485433097, 481319258, 477205419, 473091580, 468977741, 464863902,
  460750063, 456636224, 452522385, 448408546, 444294707, 440180868, 436067029, 431953190, 427839351, 423725512,
  419611673, 415497834, 411383995, 407270156, 403156317, 399042478, 394928639, 390814800, 386700960, 382587120,
  378473280, 374359440, 370245600, 366131760, 362017920, 357904080, 353790240, 349676400, 345562560, 341448720,
  337334880, 333221040, 329107200, 324993360, 320879520, 316765680, 312651840, 308538000, 304424160, 300310320,
  296196480, 292082640, 287968800, 283854960, 279741120, 275627280, 271513440, 267399600, 263285760, 259171920,
  255058080, 250944240, 246830400, 242716560, 238602720, 234488880, 230375040, 226261200, 222147360, 218033520,
  213919680, 209805840, 205692000, 201578160, 197464320, 193350480, 189236640, 185122800, 181008960, 176895120,
  172781280, 168667440, 164553600, 160439760, 156325920, 152212080, 148098240, 143984400, 139870560, 135756720,
  131642880, 127529040, 123415200, 119301360, 115187520, 111073680, 106959840, 102846000, 98732160, 94618320,
  90504480, 86390640, 82276800, 78162960, 74049120, 69935280, 65821440, 61707600, 57593760, 53479920,
  49366080, 45252240, 41138400, 37024560, 32910720, 28796880, 24683040, 20569200, 16455360, 12341520,
  8227680, 4113840, 0]

private def u130 : List Nat :=
[0, 199255601, 397791769, 595608513, 792705842, 989083763, 1184742284, 1379681414, 1573901160, 1767401531,
  1960182534, 2152244177, 2343586468, 2534209414, 2724113022, 2913297299, 3101762252, 3289507886, 3476534208, 3662841223,
  3848428936, 4033297352, 4217446474, 4400876305, 4583586848, 4765578104, 4946850074, 5127402758, 5307236155, 5486350263,
  5664745079, 5842420599, 6019376816, 6195613724, 6371131314, 6545929575, 6720008496, 6893368062, 7066008259, 7237929071,
  7409130480, 7579612467, 7749375013, 7918418097, 8086741699, 8254345797, 8421230369, 8587395393, 8752840847, 8917566708,
  9081572954, 9244859562, 9407426510, 9569273777, 9730401341, 9890809180, 10050497274, 10209465603, 10367714148, 10525242890,
  10682051811, 10838140895, 10993510125, 11148159487, 11302088966, 11455298549, 11607788225, 11759557982, 11910607812, 12060937706,
  12210547657, 12359437659, 12507607708, 12655057800, 12801787934, 12947798110, 13093088329, 13237658593, 13381508907, 13524639276,
  13667049707, 13808740209, 13949710792, 14089961468, 14229492250, 14368303152, 14506394191, 14643765384, 14780416751, 14916348312,
  15051560088, 15186052103, 15319824382, 15452876950, 15585209835, 15716823065, 15847716669, 15977890678, 16107345123, 16236080037,
  16364095454, 16491391408, 16617967934, 16743825068, 16868962848, 16993381310, 17117080493, 17240060436, 17362321177, 17483862756,
  17604685212, 17724788586, 17844172917, 17962838245, 18080784610, 18198012052, 18314520610, 18430310322, 18545381228, 18659733365,
  18773366770, 18886281479, 18998477528, 19109954950, 19220713779, 19330754046, 19440075781, 19548679013, 19656563768, 19763730070,
  19870177942, 19975907404, 20080918474, 20185211167, 20288785495, 20391641467, 20493779089, 20595198364, 20695899291, 20795881865,
  20895146076, 20993691912, 21091519355, 21188628382, 21285018965, 21380691072, 21475644663, 21569879694, 21663396113, 21756193863,
  21848272879, 21939633089, 22030274413, 22120196762, 22209400040, 22297884140, 22385648947, 22472694334, 22559020163, 22644626286,
  22729512542, 22813678756, 22897124739, 22979850287, 23061855180, 23143139180, 23223702066, 23303543636, 23382663706, 23461062107,
  23538738687, 23615693309, 23691925858, 23767436228, 23842224328, 23916290082, 23989633427, 24062254316, 24134152713, 24205328595,
  24275781953, 24345512789, 24414521117, 24482806961, 24550370358, 24617211354, 24683330006, 24748726381, 24813400554, 24877352610,
  24940582643, 25003090755, 25064877056, 25125941664, 25186284703, 25245906305, 25304806608, 25362985757, 25420443902, 25477181200,
  25533197811, 25588493901, 25643069640, 25696925202, 25750060765, 25802476511, 25854172630, 25905149323, 25955406794, 26004945247,
  26053764889, 26101865924, 26149248560, 26195913002, 26241859455, 26287088129, 26331599232, 26375392970, 26418469547, 26460829163,
  26502472016, 26543398300, 26583608207, 26623101924, 26661879635, 26699941517, 26737287744, 26773918483, 26809833897, 26845034143,
  26879519370, 26913289724, 26946345344, 26978686361, 27010312898, 27041225068, 27071422976, 27100906716, 27129676374, 27157732024,
  27185073729, 27211701540, 27237615497, 27262815628, 27287301947, 27311074455, 27334133140, 27356477976, 27378108921, 27399025916,
  27419228888, 27438717745, 27457492378, 27475552660, 27492898445, 27509529567, 27525445841, 27540647059, 27555132992, 27568903388,
  27581957972, 27594296444, 27605918478, 27616823722, 27627011797, 27636482294, 27645234776, 27653268774, 27660583789, 27667179286,
  27673054696, 27678209413, 27682642792, 27686354149, 27689342756, 27691607843, 27693148592, 27693964138, 27694053565, 27693415901,
  27692050117, 27689955125, 27687129771, 27683572832, 27679283012, 27674258937, 27668499148, 27662002093, 27654766122, 27646789473,
  27638070265, 27628606480, 27618395950, 27607436330, 27595725065, 27583264278, 27570056138, 27556102692, 27541405826, 27525967473,
  27509789529, 27492874573, 27475223824, 27456839108, 27437722214, 27417874894, 27397298863, 27375995798, 27353967339, 27331215089,
  27307740568, 27283545304, 27258630787, 27232998469, 27206649765, 27179586052, 27151808621, 27123318772, 27094117769, 27064206835,
  27033587156, 27002259829, 26970225962, 26937486624, 26904042845, 26869895615, 26835045885, 26799494566, 26763242527, 26726290546,
  26688639412, 26650289873, 26611242638, 26571498372, 26531057698, 26489921874, 26448092673, 26405570459, 26362355669, 26318448578,
  26273849419, 26228558497, 26182575953, 26135901882, 26088537064, 26040481495, 25991735123, 25942297849, 25892169523, 25841349948,
  25789838877, 25737636142, 25684741393, 25631154227, 25576874187, 25521900901, 25466233804, 25409872273, 25352815773, 25295063567,
  25236615301, 25177470263, 25117627530, 25057086117, 24995844974, 24933902987, 24871259135, 24807912169, 24743860768, 24679103542,
  24613639028, 24547465860, 24480582422, 24412987018, 24344677873, 24275653391, 24205911765, 24135450700, 24064268228, 23992362195,
  23919730177, 23846369968, 23772278915, 23697454659, 23621894287, 23545595071, 23468554082, 23390768254, 23312234423, 23232949261,
  23152909271, 23072110837, 22990550189, 22908223397, 22825126379, 22741254837, 22656604473, 22571170599, 22484948316, 22397932505,
  22310117812, 22221498630, 22132069090, 22041823032, 21950753994, 21858855185, 21766119547, 21672539524, 21578107141, 21482813971,
  21386651085, 21289609002, 21191677634, 21092846213, 20993103241, 20892436300, 20790831983, 20688275741, 20584751676, 20480242302,
  20374728178, 20268187460, 20160595237, 20051921813, 19942772740, 19833155941, 19723058037, 19612460044, 19501369903, 19389784733,
  19277795230, 19165227093, 19052160609, 18938592765, 18824520509, 18709940746, 18594850337, 18479246101, 18363124811, 18246477292,
  18129306132, 18011607963, 17893379367, 17774616877, 17655316974, 17535469895, 17415078213, 17294138247, 17172646271, 17050598477,
  16927984542, 16804807027, 16681061967, 16556745306, 16431852936, 16306380682, 16180324300, 16053679475, 15926434892, 15798593024,
  15670149333, 15541099200, 15411437926, 15281160728, 15150350513, 15019075659, 14887154828, 14754597632, 14621383792, 14487507808,
  14352979467, 14217777681, 14081896656, 13945425509, 13808263048, 13670403092, 13531839365, 13392565430, 13252574730, 13111860589,
  12970433304, 12828268712, 12685359692, 12541698928, 12397296975, 12252128153, 12106184671, 11959477238, 11811978916, 11663738898,
  11514710325, 11364864941, 11214193741, 11062687447, 10910336563, 10757152199, 10603103444, 10448180017, 10292371376, 10135666642,
  9978077125, 9819568812, 9660129847, 9499748041, 9338445135, 9176191980, 9012923193, 8848679323, 8683433896, 8517149798,
  8349852888, 8181483006, 8012075576, 7841556203, 7669946088, 7497216439, 7323346433, 7148320161, 6972113349, 6794700519,
  6616062775, 6436176482, 6255017140, 6072561025, 5888775826, 5703657507, 5517150737, 5329223687, 5139842799, 4948972339,
  4756574112, 4562608338, 4367031463, 4169798060, 3970858792, 3770172211, 3567666455, 3363279724, 3156944990, 2948588732,
  2738130260, 2525481148, 2310542835, 2093209761, 1873350831, 1650825081, 1425470407, 1197097224, 965483012, 730356109,
  491384738, 248148432, 0]

private def c169_out : List Nat :=
[0, 177704724, 354773846, 531207102, 707004229, 882164964, 1056689045, 1230576210, 1403826197, 1576438743,
  1748413586, 1919750465, 2090449117, 2260509279, 2429930689, 2598713083, 2766856198, 2934359769, 3101223532, 3267447221,
  3433030569, 3597973309, 3762275172, 3925935889, 4088955189, 4251332799, 4413068445, 4574161851, 4734612740, 4894420832,
  5053585846, 5212107498, 5369985501, 5527219566, 5683809401, 5839754711, 5995055198, 6149710560, 6303720492, 6457084684,
  6609802822, 6761874587, 6913299657, 7064077702, 7214208388, 7363691375, 7512526315, 7660712854, 7808250628, 7955139289,
  8101378503, 8246967951, 8391907329, 8536196343, 8679834713, 8822822170, 8965158456, 9106843327, 9247876548, 9388257897,
  9527987161, 9667064140, 9805488643, 9943260491, 10080379513, 10216845549, 10352658450, 10487818075, 10622324293, 10756176983,
  10889376032, 11021921336, 11153812800, 11285050339, 11415633877, 11545563345, 11674838682, 11803459835, 11931426759, 12058739416,
  12185397776, 12311401815, 12436751516, 12561446870, 12685487873, 12808874529, 12931606848, 13053684845, 13175108543, 13295877969,
  13415993157, 13535454147, 13654260982, 13772413711, 13889912391, 14006757082, 14122947847, 14238484756, 14353367881, 14467597299,
  14581173091, 14694095343, 14806364143, 14917979584, 15028941761, 15139250774, 15248906725, 15357909718, 15466259862, 15573957267,
  15681002046, 15787394314, 15893134188, 15998221787, 16102657232, 16206440646, 16309572153, 16412051878, 16513879947, 16615056488,
  16715581629, 16815455499, 16914678228, 17013249945, 17111170780, 17208440862, 17305060321, 17401029287, 17496347891, 17591016271,
  17685034561, 17778402896, 17871121408, 17963190227, 18054609482, 18145379300, 18235499804, 18324971118, 18413793364, 18501966661,
  18589491123, 18676366861, 18762593983, 18848172593, 18933102791, 19017384673, 19101018331, 19184003851, 19266341315, 19348030801,
  19429072381, 19509466122, 19589212084, 19668310325, 19746760896, 19824563842, 19901719202, 19978227006, 20054087278, 20129300035,
  20203865286, 20277783033, 20351053267, 20423675973, 20495651127, 20566978696, 20637658636, 20707690895, 20777075411, 20845812113,
  20913900917, 20981341728, 21048134441, 21114278938, 21179775090, 21244622754, 21308821775, 21372371984, 21435273199, 21497525222,
  21559127842, 21620080831, 21680383946, 21740036927, 21799039498, 21857391363, 21915092210, 21972141706, 22028539500, 22084285220,
  22139378474, 22193818845, 22247605896, 22300739163, 22353218158, 22405042368, 22456211250, 22506724234, 22556580720, 22605780076,
  22654321636, 22702204701, 22749428533, 22795992357, 22841895354, 22887136663, 22931715375, 22975630531, 23018881119, 23061466067,
  23103384241, 23144634437, 23185215375, 23225125691, 23264363924, 23302928505, 23340817731, 23378033294, 23414577228, 23450451719,
  23485658379, 23520198800, 23554074530, 23587287121, 23619838106, 23651728996, 23682961283, 23713536413, 23743455837, 23772720987,
  23801333274, 23829294089, 23856604776, 23883266631, 23909280986, 23934649206, 23959372526, 23983452133, 24006889305, 24029685272,
  24051841272, 24073358663, 24094238583, 24114482123, 24134090381, 24153064492, 24171405513, 24189114480, 24206192408, 24222640292,
  24238459105, 24253649831, 24268213431, 24282150817, 24295462878, 24308150513, 24320214601, 24331656062, 24342475732, 24352674328,
  24362252611, 24371211321, 24379551729, 24387274068, 24394379044, 24400867341, 24406739622, 24411996526, 24416638671, 24420666652,
  24424081042, 24426882355, 24429071118, 24430647835, 24431612987, 24431967031, 24431710400, 24430843468, 24429366622, 24427280223,
  24424584610, 24421280096, 24417366932, 24412845382, 24407715685, 24401978055, 24395632680, 24388679722, 24381119318, 24372951577,
  24364176541, 24354794267, 24344804784, 24334208094, 24323004171, 24311192961, 24298774900, 24285750827, 24272120503, 24257883746,
  24243040256, 24227589702, 24211531814, 24194866196, 24177592423, 24159710598, 24141220226, 24122120776, 24102411685, 24082092355,
  24061162152, 24039620407, 24017466514, 23994699730, 23971319273, 23947324322, 23922714124, 23897487777, 23871644341, 23845182942,
  23818102553, 23790402444, 23762081612, 23733138893, 23703573076, 23673382902, 23642567063, 23611124326, 23579053281, 23546352465,
  23513020363, 23479055403, 23444456089, 23409220733, 23373347587, 23336834841, 23299680824, 23261883703, 23223441268, 23184351562,
  23144612483, 23104221722, 23063177135, 23021476237, 22979116766, 22936096032, 22892411488, 22848060431, 22803040050, 22757347456,
  22710979634, 22663933436, 22616205621, 22567792826, 22518691563, 22468898224, 22418409031, 22367220204, 22315327658, 22262727143,
  22209414235, 22155384326, 22100632606, 22045154060, 21988943443, 21931995273, 21874303806, 21815863087, 21756666771, 21696708182,
  21635980288, 21574475660, 21512186437, 21449104277, 21385220303, 21320525064, 21255008386, 21188659319, 21121466012, 21053415557,
  20984493797, 20914685040, 20843971701, 20772333768, 20699747139, 20626770969, 20553465097, 20479856769, 20405851563, 20331447677,
  20256639023, 20181428025, 20105812824, 20029791539, 19953362271, 19876518712, 19799263312, 19721594112, 19643509129, 19565006362,
  19486079266, 19406721211, 19326939239, 19246740477, 19166104314, 19085023891, 19003515755, 18921573015, 18839198209, 18756413028,
  18673181696, 18589497069, 18505361639, 18420782833, 18335748446, 18250256048, 18164303171, 18077887337, 17991006026, 17903661792,
  17815852087, 17727569157, 17638810346, 17549578242, 17459870156, 17369694009, 17279036418, 17187878397, 17096227884, 17004081996,
  16911531425, 16818401868, 16724773609, 16630643632, 16536008882, 16440866260, 16345212625, 16249044792, 16152359532, 16055147666,
  15957411779, 15859148499, 15760354405, 15661026026, 15561159840, 15460746080, 15359787315, 15258279861, 15156219987, 15053603882,
  14950421219, 14846674554, 14742359919, 14637473253, 14532010444, 14425967313, 14319339611, 14212123018, 14104306215, 13995891670,
  13886874840, 13777251101, 13667015748, 13556163994, 13444778740, 13332928359, 13220431506, 13107297789, 12993506922, 12879053399,
  12763947001, 12648166634, 12531706498, 12414655703, 12296913050, 12178472351, 12059327323, 11939471521, 11818898382, 11697601220,
  11575590326, 11452841529, 11329347698, 11205101509, 11080113508, 10954358006, 10827827203, 10700531798, 10572444842, 10443615519,
  10313996959, 10183560895, 10052298310, 9920199915, 9787256202, 9653478268, 9518835189, 9383316670, 9246912156, 9109610752,
  8971423755, 8832317136, 8692279022, 8551297207, 8409393416, 8266538480, 8122666998, 7977819498, 7831969487, 7685079828,
  7537176358, 7388198893, 7238182831, 7087053752, 6934832829, 6781491241, 6627008134, 6471367567, 6314545232, 6156515616,
  5997259783, 5836754058, 5674973899, 5511895534, 5347486603, 5181743017, 5014609388, 4846053827, 4676042708, 4504540227,
  4331508110, 4156906493, 3980691728, 3802818287, 3623236719, 3441905451, 3258752479, 3073715847, 2886728347, 2697716253,
  2506598639, 2313286804, 2117681861, 1919677859, 1719143227, 1515936402, 1309894514, 1100826955, 888509771, 672669154,
  452969743, 228983910, 0]

private def c170_out : List Nat :=
[0, 168853658, 337100420, 504740236, 671773055, 838198824, 1004017490, 1169228999, 1333833295, 1497830323,
  1661220024, 1824002340, 1986177209, 2147744570, 2308704359, 2469056510, 2628800956, 2787937628, 2946466455, 3104387362,
  3261700274, 3418405113, 3574501798, 3729990245, 3884870367, 4039142076, 4192805279, 4345859880, 4498305780, 4650142876,
  4801371061, 4951990225, 5102000253, 5251401026, 5400192419, 5548374304, 5695946546, 5842909006, 5989261539, 6135003993,
  6280136211, 6424658027, 6568569269, 6711869758, 6854559305, 6996637712, 7138104792, 7278960367, 7419204271, 7558836351,
  7697856463, 7836264472, 7974060251, 8111243684, 8247814661, 8383773082, 8519118855, 8653851896, 8787972129, 8921479484,
  9054373902, 9186655328, 9318323717, 9449379029, 9579821231, 9709650298, 9838866212, 9967468960, 10095458535, 10222834938,
  10349598174, 10475748257, 10601285206, 10726209045, 10850519804, 10974217517, 11097302225, 11219773973, 11341632810, 11462878790,
  11583511973, 11703532421, 11822940203, 11941735390, 12059918057, 12177488284, 12294446154, 12410791755, 12526525177, 12641646514,
  12756155862, 12870053322, 12983338998, 13096012996, 13208075424, 13319526393, 13430366016, 13540594408, 13650211686, 13759217970,
  13867613381, 13975398042, 14082572077, 14189135612, 14295088773, 14400431689, 14505164489, 14609287303, 14712800261, 14815703494,
  14917997134, 15019681313, 15120756162, 15221221813, 15321078398, 15420326048, 15518964895, 15616995068, 15714416698, 15811229913,
  15907434841, 16003031609, 16098020342, 16192401164, 16286174197, 16379339561, 16471897378, 16563847774, 16655190871, 16745926788,
  16836055643, 16925577549, 17014492616, 17102800951, 17190502658, 17277597839, 17364086592, 17449969012, 17535245188, 17619915204,
  17703979141, 17787437074, 17870289073, 17952535203, 18034175524, 18115210089, 18195638947, 18275462139, 18354679702, 18433291665,
  18511298052, 18588698880, 18665494161, 18741683899, 18817268091, 18892246724, 18966619779, 19040387229, 19113549038, 19186105160,
  19258055541, 19329400118, 19400138819, 19470271560, 19539798249, 19608718782, 19677033047, 19744740919, 19811842262, 19878336929,
  19944224759, 20009505580, 20074179207, 20138245442, 20201704073, 20264554873, 20326797603, 20388432006, 20449457812, 20509874735,
  20569682471, 20628880700, 20687469084, 20745447267, 20802814874, 20859571511, 20915716763, 20971250196, 21026171353, 21080479756,
  21134174901, 21187256261, 21239723284, 21291575390, 21342811972, 21393432395, 21443435992, 21492822065, 21541589883, 21589738680,
  21637267652, 21684175957, 21730462710, 21776126983, 21821167801, 21865584139, 21909374918, 21952539001, 21995075188, 22036982209,
  22078258719, 22118903289, 22158914395, 22198290404, 22237029552, 22275133303, 22312603104, 22349440745, 22385648165, 22421226737,
  22456177814, 22490502707, 22524202732, 22557279188, 22589733354, 22621566490, 22652779812, 22683374544, 22713351891, 22742713038,
  22771459153, 22799591357, 22827110727, 22854018374, 22880315444, 22906002956, 22931081883, 22955553288, 22979418189, 23002677612,
  23025332704, 23047384396, 23068833571, 23089681121, 23109927977, 23129574993, 23148623003, 23167072822, 23184925245, 23202181049,
  23218841020, 23234905924, 23250376479, 23265253381, 23279537338, 23293229039, 23306329213, 23318838509, 23330757458, 23342086636,
  23352826599, 23362978431, 23372542187, 23381518392, 23389907552, 23397710150, 23404926649, 23411557491, 23417603096, 23423063863,
  23427940134, 23432232266, 23435940592, 23439065423, 23441607050, 23443565739, 23444941698, 23445735149, 23445946292, 23445575302,
  23444622331, 23443087470, 23440970824, 23438272475, 23434992479, 23431130869, 23426687653, 23421662813, 23416056306, 23409868023,
  23403097870, 23395745727, 23387811448, 23379294859, 23370195760, 23360514439, 23350251584, 23339406814, 23327979806, 23315970118,
  23303377281, 23290200884, 23276440395, 23262095252, 23247165419, 23231650266, 23215549130, 23198861315, 23181586090, 23163722692,
  23145270321, 23126228244, 23106595588, 23086371445, 23065554869, 23044144981, 23022140757, 22999541132, 22976345110, 22952551544,
  22928159582, 22903168101, 22877575819, 22851381408, 22824583494, 22797180654, 22769171539, 22740554627, 22711328343, 22681491060,
  22651041096, 22619976846, 22588296514, 22555998245, 22523080122, 22489540368, 22455377044, 22420587840, 22385170695, 22349123406,
  22312443564, 22275128927, 22237176911, 22198585156, 22159350878, 22119471434, 22078944026, 22037765752, 21995933632, 21953444560,
  21910295299, 21866482519, 21822002771, 21776852482, 21731027960, 21684525343, 21637340770, 21589470076, 21540908932, 21491652837,
  21441697107, 21391036860, 21339667007, 21287582233, 21234776987, 21181245459, 21126981629, 21071979089, 21016231104, 20959730583,
  20902470043, 20844441570, 20785636774, 20726046732, 20665661951, 20604472221, 20542466557, 20479633083, 20415958869, 20351429746,
  20286030017, 20219742104, 20152546017, 20084417698, 20015901578, 19946995917, 19877760554, 19808222735, 19738288039, 19667954663,
  19597216518, 19526076029, 19454531337, 19382580562, 19310221803, 19237448753, 19164263863, 19090665172, 19016650699, 18942218442,
  18867361855, 18792074309, 18716362846, 18640234593, 18563668939, 18486659025, 18409221398, 18331349167, 18253044871, 18174330199,
  18095169376, 18015555258, 17935490337, 17854982040, 17774018162, 17692596273, 17610713905, 17528368580, 17445557778, 17362284054,
  17278544858, 17194332437, 17109644135, 17024482540, 16938844964, 16852739326, 16766152245, 16679064733, 16591484730, 16503409351,
  16414929290, 16325870243, 16236312493, 16146253025, 16055688784, 15964616671, 15873033545, 15780936221, 15688321470, 15595180113,
  15501514735, 15407321964, 15312598379, 15217340510, 15121544833, 15025201582, 14928313327, 14830876382, 14732887018, 14634341422,
  14535229269, 14435553114, 14335308988, 14234492832, 14133100533, 14031127911, 13928570718, 13825424634, 13721678340, 13617334304,
  13512387983, 13406834753, 13300669909, 13193888664, 13086573919, 12978794047, 12870367704, 12761304496, 12651584138, 12541201125,
  12430165237, 12318455380, 12206065753, 12093085468, 11979413324, 11865043134, 11749968615, 11634183322, 11517680692, 11400454040,
  11282513655, 11163835367, 11044412046, 10924236367, 10803318875, 10681633882, 10559173588, 10435948692, 10311932246, 10187173432,
  10061625381, 9935259826, 9808067751, 9680039866, 9551166662, 9421459237, 9290886667, 9159438657, 9027104652, 8893873758,
  8759757271, 8624721161, 8488753556, 8351842250, 8214008968, 8075224542, 7935423569, 7794646578, 7652867076, 7510047926,
  7366214965, 7221308009, 7075362457, 6928303887, 6780153473, 6630882394, 6480469797, 6328899740, 6176147915, 6022188808,
  5867003485, 5710568270, 5552858620, 5393850764, 5233512343, 5071839266, 4908776147, 4744291095, 4578350486, 4410918514,
  4241956907, 4071425799, 3899281543, 3725478611, 3549967552, 3372706793, 3193624330, 3012658207, 2829741216, 2644799631,
  2457752526, 2268511200, 2076976767, 1883043275, 1686579152, 1487442836, 1285471458, 1080474408, 872227734, 660457626,
  444828724, 224913400, 0]

private def c171_out : List Nat :=
[0, 166691908, 332785384, 498280408, 663176957, 827475007, 991174533, 1154275509, 1316777906, 1478681694,
  1639986841, 1800693314, 1960801077, 2120310093, 2279220322, 2437531722, 2595244249, 2752357856, 2908872494, 3064788110,
  3220104650, 3374822056, 3528940267, 3682459219, 3835378844, 3987699071, 4139419825, 4290541027, 4441062595, 4590984441,
  4740306474, 4889028597, 5037150710, 5184672706, 5331594473, 5477915894, 5623636846, 5768757199, 5913276816, 6057195554,
  6200513262, 6343229780, 6485344941, 6626858567, 6767770491, 6908080554, 7047788609, 7186894520, 7325398160, 7463299411,
  7600598163, 7737294314, 7873387769, 8008878442, 8143766254, 8278051134, 8411733018, 8544811850, 8677287579, 8809160163,
  8940429566, 9071095758, 9201158716, 9330618423, 9459474868, 9587728045, 9715377956, 9842424607, 9968868011, 10094708186,
  10219945156, 10344578950, 10468609602, 10592037150, 10714861638, 10837083113, 10958701628, 11079717239, 11200130006, 11319939994,
  11439147271, 11557751909, 11675753983, 11793153572, 11909950759, 12026145630, 12141738274, 12256728783, 12371117251, 12484903775,
  12598088457, 12710671400, 12822652707, 12934032486, 13044810845, 13154987894, 13264563746, 13373538516, 13481912318, 13589685270,
  13696857489, 13803429095, 13909400208, 14014770948, 14119541438, 14223711800, 14327282156, 14430252629, 14532623343, 14634394421,
  14735565985, 14836138158, 14936111063, 15035484821, 15134259553, 15232435380, 15330012421, 15426990795, 15523370618, 15619152007,
  15714335075, 15808919935, 15902906698, 15996295473, 16089086369, 16181279500, 16272874975, 16363872902, 16454273385, 16544076525,
  16633282420, 16721891163, 16809902845, 16897317554, 16984135375, 17070356389, 17155980672, 17241008294, 17325439322, 17409273816,
  17492511833, 17575153423, 17657198631, 17738647497, 17819500054, 17899756330, 17979416345, 18058480115, 18136947648, 18214818947,
  18292094009, 18368772822, 18444855368, 18520341620, 18595231543, 18669525094, 18743222222, 18816322866, 18888826957, 18960734416,
  19032045155, 19102759076, 19172876070, 19242396019, 19311318794, 19379644256, 19447372253, 19514502622, 19581035187, 19646969761,
  19712306144, 19777044121, 19841183466, 19904723937, 19967665279, 20030007221, 20091749477, 20152891745, 20213433708, 20273375031,
  20332715361, 20391454327, 20449591540, 20507126592, 20564059054, 20620388477, 20676114390, 20731236301, 20785753693, 20839666026,
  20892972734, 20945673224, 20997766877, 21049253044, 21100131046, 21150400174, 21200059684, 21249108799, 21297546704, 21345372546,
  21392585430, 21439184418, 21485168525, 21530536716, 21575287904, 21619420944, 21662934628, 21705827680, 21748098749, 21789746401,
  21830769107, 21871165232, 21910933009, 21950073855, 21988589168, 22026480329, 22063749059, 22100397230, 22136426150, 22171837109,
  22206631353, 22240810136, 22274374694, 22307326243, 22339665983, 22371395069, 22402514663, 22433025910, 22462929936, 22492227848,
  22520920710, 22549009540, 22576495391, 22603379352, 22629662385, 22655345406, 22680429423, 22704915397, 22728804299, 22752097220,
  22774795037, 22796898579, 22818408685, 22839326232, 22859652022, 22879386837, 22898531440, 22917086575, 22935052967, 22952431352,
  22969222446, 22985426917, 23001045412, 23016078590, 23030527091, 23044391596, 23057672705, 23070370904, 23082486721, 23094020665,
  23104973772, 23115346053, 23125137988, 23134350038, 23142982641, 23151036216, 23158511160, 23165407851, 23171726644, 23177467839,
  23182631749, 23187218667, 23191228862, 23194662582, 23197520054, 23199801445, 23201506937, 23202636689, 23203190838, 23203169496,
  23202572716, 23201400565, 23199653086, 23197330299, 23194432198, 23190958754, 23186909914, 23182285598, 23177085662, 23171309976,
  23164958385, 23158030708, 23150526737, 23142446238, 23133789462, 23124557059, 23114748615, 23104363774, 23093402064, 23081862983,
  23069746090, 23057050823, 23043776588, 23029923317, 23015490350, 23000476996, 22984882529, 22968706191, 22951947190, 22934604699,
  22916677957, 22898166065, 22879068088, 22859383054, 22839110058, 22818248049, 22796795939, 22774752707, 22752117181, 22728888483,
  22705065466, 22680646826, 22655631212, 22630017227, 22603803428, 22576988443, 22549570729, 22521548691, 22492920682, 22463685001,
  22433840022, 22403383931, 22372314854, 22340630857, 22308330144, 22275410760, 22241870378, 22207706921, 22172918171, 22137501705,
  22101455265, 22064776254, 22027462298, 21989510601, 21950918507, 21911683208, 21871801790, 21831271262, 21790088510, 21748250287,
  21705753256, 21662593960, 21618768820, 21574274137, 21529106046, 21483260679, 21436733869, 21389521285, 21341618425, 21293020605,
  21243722944, 21193720356, 21143007529, 21091578918, 21039428719, 20986550919, 20932939121, 20878586601, 20823486282, 20767630698,
  20711011953, 20653621677, 20595450973, 20536490375, 20476729703, 20416158009, 20354763457, 20292533165, 20229453016, 20165507376,
  20100678740, 20034947204, 19968288821, 19901244368, 19833812114, 19765990319, 19697838822, 19629384869, 19560534039, 19491284528,
  19421630249, 19351573626, 19281112800, 19210245890, 19138970997, 19067281813, 18995180789, 18922665964, 18849735357, 18776386966,
  18702614245, 18628410565, 18553782968, 18478738581, 18403256793, 18327330745, 18250976984, 18174188619, 18096968189, 18019337383,
  17941260426, 17862730174, 17783749119, 17704324688, 17624444676, 17544106653, 17463308151, 17382046692, 17300319756, 17218129898,
  17135474568, 17052346013, 16968741577, 16884663848, 16800110137, 16715088365, 16629585149, 16543581503, 16457085365, 16370093852,
  16282697657, 16194722476, 16106248592, 16017272990, 15927792615, 15837804368, 15747305108, 15656291650, 15564760765, 15472703274,
  15380121762, 15287012857, 15193373138, 15099199135, 15004487324, 14909227939, 14813423550, 14717070471, 14620164973, 14522703243,
  14424674956, 14326082667, 14226922407, 14127190116, 14026881682, 13925992926, 13824519599, 13722457381, 13619794953, 13516534783,
  13412672328, 13308202964, 13203121986, 13097424607, 12991193728, 12884497722, 12777155245, 12669175903, 12560539411, 12451240263,
  12341288241, 12230662249, 12119356488, 12007460068, 11894871790, 11781585466, 11667594813, 11552893386, 11437474622, 11321331836,
  11204475317, 11086880895, 10968541439, 10849449625, 10729615999, 10609014872, 10487638444, 10365497414, 10242564834, 10118889886,
  9994425701, 9869144012, 9743035802, 9616091782, 9488302444, 9359678885, 9230190181, 9099826037, 8968575898, 8836428870,
  8703396248, 8569444004, 8434560265, 8298732825, 8161983409, 8024282848, 7885565741, 7745872616, 7605176980, 7463441696,
  7320692601, 7176869511, 7032007825, 6886033121, 6738966573, 6590779360, 6441450629, 6290964437, 6139296477, 5986421236,
  5832319778, 5676968428, 5520342644, 5362418654, 5203164098, 5042574887, 4880595634, 4717194448, 4552337705, 4385989599,
  4218111858, 4048664616, 3877604226, 3704885160, 3530457967, 3354281074, 3176282477, 2996400220, 2814567095, 2630709376,
  2444746137, 2256588677, 2066138109, 1873288483, 1677908226, 1479855776, 1278968263, 1075055079, 867892271, 657206029,
  442660993, 223829535, 0]

private def c172_m0 : List Nat :=
[0, 164606395, 328622026, 492046895, 654881000, 817124338, 978776904, 1139838691, 1300309690, 1460189889,
  1619479275, 1778177830, 1936285537, 2093802373, 2250728314, 2407063333, 2562807399, 2717960479, 2872522536, 3026493529,
  3179873415, 3332662146, 3484859671, 3636465934, 3787480875, 3937904430, 4087736530, 4236977102, 4385626066, 4533683339,
  4681148831, 4828022446, 4974304083, 5119993634, 5265090984, 5409596010, 5553508583, 5696828566, 5839555811, 5981690163,
  6123231474, 6264179606, 6404534430, 6544295823, 6683463675, 6822037885, 6960018362, 7097405020, 7234197783, 7370396581,
  7506001351, 7641012037, 7775428591, 7909250971, 8042479142, 8175113075, 8307152748, 8438598144, 8569449253, 8699706071,
  8829368599, 8958436843, 9086910817, 9214790537, 9342076027, 9468767314, 9594864431, 9720367417, 9845276316, 9969591175,
  10093312046, 10216438986, 10338972055, 10460911318, 10582256842, 10703008700, 10823166966, 10942731720, 11061703044, 11180081023,
  11297865745, 11415057302, 11531655788, 11647661300, 11763073938, 11877893804, 11992121003, 12105755641, 12218797829, 12331247678,
  12443105300, 12554370809, 12665044321, 12775125954, 12884615826, 12993514057, 13101820768, 13209536081, 13316660119, 13423193005,
  13529134863, 13634485818, 13739245995, 13843415518, 13946994513, 14049983104, 14152381417, 14254189576, 14355407704, 14456035925,
  14556074362, 14655523136, 14754382368, 14852652178, 14950332685, 15047424006, 15143926256, 15239839548, 15335163995, 15429899707,
  15524046792, 15617605356, 15710575506, 15802957351, 15894750997, 15985956547, 16076574102, 16166603757, 16256045605, 16344899735,
  16433166232, 16520845179, 16607936655, 16694440735, 16780357489, 16865686981, 16950429270, 17034584411, 17118152453, 17201133440,
  17283527409, 17365334392, 17446554416, 17527187500, 17607233657, 17686692894, 17765565211, 17843850603, 17921549058, 17998660556,
  18075185069, 18151122562, 18226472991, 18301236304, 18375412440, 18449001330, 18522002895, 18594417046, 18666243686, 18737482707,
  18808133991, 18878197409, 18947672823, 19016560084, 19084859029, 19152569486, 19219691269, 19286224181, 19352168011, 19417522534,
  19482287514, 19546462699, 19610047824, 19673042607, 19735446753, 19797259949, 19858481868, 19919112164, 19979150475, 20038596420,
  20097449600, 20155709597, 20213375971, 20270448265, 20326925998, 20382808667, 20438095747, 20492786688, 20546880915, 20600377826,
  20653276793, 20705577158, 20757278234, 20808379303, 20858879614, 20908778381, 20958074782, 21006767956, 21054857002, 21102340975,
  21149218884, 21195489688, 21241152295, 21286205555, 21330648255, 21374479116, 21417696784, 21460299822, 21502286701, 21543655785,
  21584405309, 21624536640, 21664051127, 21702950103, 21741234881, 21778907115, 21815968608, 21852420603, 21888264326, 21923500961,
  21958131697, 21992157707, 22025580147, 22058400153, 22090618819, 22122237247, 22153256521, 22183677707, 22213501853, 22242729963,
  22271362997, 22299401950, 22326847853, 22353701611, 22379964084, 22405636223, 22430718933, 22455213129, 22479119846, 22502439907,
  22525174087, 22547323171, 22568887983, 22589869271, 22610267765, 22630084176, 22649319197, 22667973501, 22686047774, 22703542681,
  22720458840, 22736796848, 22752557316, 22767740833, 22782348033, 22796379468, 22809835575, 22822716836, 22835023713, 22846757193,
  22857917243, 22868504297, 22878518771, 22887961058, 22896831532, 22905130547, 22912858435, 22920015509, 22926602026, 22932618256,
  22938064449, 22942940833, 22947247614, 22950984978, 22954153051, 22956751974, 22958781867, 22960242825, 22961134923, 22961458174,
  22961212607, 22960398226, 22959015013, 22957062925, 22954541895, 22951451833, 22947792623, 22943564085, 22938766053, 22933398337,
  22927460720, 22920952960, 22913874788, 22906226418, 22898008462, 22889220472, 22879862060, 22869932721, 22859431923, 22848359192,
  22836713934, 22824495526, 22811703867, 22798338267, 22784398004, 22769882324, 22754790441, 22739121534, 22722874748, 22706049293,
  22688644244, 22670658639, 22652091479, 22632941832, 22613208622, 22592890735, 22571987125, 22550496595, 22528418241, 22505750892,
  22482493220, 22458643851, 22434201367, 22409164300, 22383531258, 22357300676, 22330470938, 22303040376, 22275007269, 22246369972,
  22217126650, 22187275411, 22156814303, 22125741512, 22094055064, 22061752616, 22028832075, 21995291207, 21961127573, 21926338900,
  21890922578, 21854876217, 21818197009, 21780882286, 21742929228, 21704334908, 21665096326, 21625210356, 21584673744, 21543483143,
  21501635088, 21459125992, 21415952151, 21372109694, 21327594749, 21282403143, 21236530544, 21189972448, 21142724171, 21094780831,
  21046137345, 20996788404, 20946728467, 20895951736, 20844452206, 20792223488, 20739258870, 20685551288, 20631093291, 20575877001,
  20519894068, 20463135619, 20405592214, 20347253703, 20288109174, 20228146829, 20167353832, 20105716120, 20043218118, 19979842394,
  19915569129, 19850374483, 19784795472, 19718830392, 19652477511, 19585735089, 19518662965, 19451288384, 19383516926, 19315346788,
  19246771881, 19177794631, 19108413178, 19038625641, 18968430121, 18897820309, 18826798657, 18755363205, 18683511970, 18611242951,
  18538549603, 18465425295, 18391877071, 18317912057, 18243509641, 18168662965, 18093388577, 18017679584, 17941538526, 17864987093,
  17787989509, 17710538630, 17632636948, 17554291890, 17475491251, 17396232601, 17316513471, 17236331385, 17155683822, 17074573336,
  16992997379, 16910948197, 16828423134, 16745424778, 16661950440, 16578008041, 16493584198, 16408659925, 16323243160, 16237331020,
  16151014197, 16064118388, 15976723877, 15888827648, 15800426645, 15711517771, 15622097884, 15532163799, 15441712287, 15350734169,
  15259232029, 15167202496, 15074642150, 14981547519, 14887915080, 14793735068, 14699010051, 14603736344, 14507910218, 14411527861,
  14314578946, 14217066029, 14118985142, 14020332224, 13921103163, 13821293779, 13720899825, 13619916980, 13518333924, 13416153126,
  13313370043, 13209980052, 13105978447, 13001360441, 12896208935, 12790592302, 12684329197, 12577429228, 12469872109, 12361652334,
  12252779684, 12143233065, 12033006677, 11922189630, 11810680725, 11698473774, 11585562494, 11471940440, 11357601049, 11242537635,
  11126760489, 11010245439, 10892985356, 10774972915, 10656218662, 10536696908, 10416399853, 10295338195, 10173484987, 10050889412,
  9927504599, 9803302283, 9678273446, 9552408799, 9425698834, 9298154648, 9169745316, 9040460544, 8910289778, 8779222122,
  8647268873, 8514396001, 8380591634, 8245843567, 8110173524, 7973552336, 7835914602, 7697300850, 7557684586, 7417028675,
  7275358953, 7132615235, 6988832921, 6843937589, 6697950413, 6550842573, 6402593214, 6253186395, 6102597808, 5950801940,
  5797779855, 5643507878, 5487961466, 5331116849, 5172941666, 5013431828, 4852531947, 4690210133, 4526432762, 4361164028,
  4194365659, 4025997790, 3856016773, 3684377080, 3511029259, 3335931738, 3159012514, 2980209629, 2799455877, 2616677530,
  2431793664, 2244715576, 2055344381, 1863574127, 1669273243, 1472300166, 1272492026, 1069658215, 863574779, 653967910,
  440502247, 222750162, 0]

private def c172_out : List Nat :=
[0, 164604007, 328617260, 492039760, 654871506, 817112494, 978762720, 1139822176, 1300290854, 1460168742,
  1619455826, 1778152089, 1936257513, 2093772077, 2250695755, 2407028521, 2562770344, 2717921191, 2872481025, 3026449806,
  3179827490, 3332614029, 3484809372, 3636413463, 3787426243, 3937847647, 4087677607, 4236916048, 4385562892, 4533618055,
  4681081448, 4827952975, 4974232534, 5119920018, 5265015311, 5409518292, 5553428830, 5696746788, 5839472020, 5981604369,
  6123143688, 6264089839, 6404442693, 6544202127, 6683368031, 6821940304, 6959918854, 7097303597, 7234094456, 7370291361,
  7505894249, 7640903065, 7775317760, 7909138292, 8042364626, 8174996733, 8307034591, 8438478184, 8569327501, 8699582538,
  8829243296, 8958309783, 9086782010, 9214659995, 9341943761, 9468633336, 9594728752, 9720230049, 9845137270, 9969450463,
  10093169679, 10216294976, 10338826413, 10460764055, 10582107971, 10702858232, 10823014913, 10942578093, 11061547854, 11179924282,
  11297707465, 11414897494, 11531494464, 11647498471, 11762909616, 11877728001, 11991953731, 12105586911, 12218627653, 12331076067,
  12442932266, 12554196364, 12664868477, 12774948722, 12884437218, 12993334084, 13101639442, 13209353414, 13316476122, 13423007690,
  13528948242, 13634297903, 13739056797, 13843225049, 13946802784, 14049790128, 14152187205, 14253994139, 14355211054, 14455838074,
  14555875321, 14655322917, 14754180983, 14852449639, 14950129003, 15047219192, 15143720322, 15239632506, 15334955857, 15429690484,
  15523836496, 15617393998, 15710363097, 15802743903, 15894536522, 15985741057, 16076357607, 16166386269, 16255827136, 16344680296,
  16432945834, 16520623834, 16607714375, 16694217531, 16780133372, 16865461963, 16950203363, 17034357626, 17117924801, 17200904932,
  17283298057, 17365104207, 17446323409, 17526955682, 17607001040, 17686459489, 17765331030, 17843615657, 17921313358, 17998424113,
  18074947895, 18150884668, 18226234388, 18300997003, 18375172452, 18448760666, 18521761566, 18594175064, 18666001061, 18737239450,
  18807890114, 18877952923, 18947427739, 19016314412, 19084612781, 19152322673, 19219443902, 19285976270, 19351919567, 19417273569,
  19482038039, 19546212725, 19609797361, 19672791666, 19735195344, 19797008084, 19858229557, 19918859418, 19978897305, 20038342837,
  20097195614, 20155455218, 20213121211, 20270193134, 20326670506, 20382552825, 20437839566, 20492530178, 20546624086, 20600120689,
  20653019358, 20705319436, 20757020235, 20808121038, 20858621093, 20908519615, 20957815781, 21006508731, 21054597563, 21102081332,
  21148959047, 21195229668, 21240892102, 21285945198, 21330387745, 21374218463, 21417435998, 21460038913, 21502025679, 21543394660,
  21584144091, 21624275339, 21663789753, 21702688666, 21740973391, 21778645581, 21815707040, 21852159011, 21888002720, 21923239349,
  21957870089, 21991896113, 22025318576, 22058138614, 22090357322, 22121975801, 22152995135, 22183416390, 22213240614, 22242468811,
  22271101941, 22299140999, 22326587016, 22353440897, 22379703501, 22405375779, 22430458637, 22454952990, 22478859873, 22502180108,
  22524914470, 22547063744, 22568628755, 22589610250, 22610008959, 22629825593, 22649060845, 22667715389, 22685789909, 22703285072,
  22720201494, 22736539774, 22752300521, 22767484325, 22782091820, 22796123557, 22809579974, 22822461553, 22834768755, 22846502568,
  22857662958, 22868250360, 22878265189, 22887707839, 22896578683, 22904878075, 22912606348, 22919763814, 22926350730, 22932367366,
  22937813972, 22942690776, 22946997984, 22950735781, 22953904295, 22956503666, 22958534013, 22959995433, 22960887999, 22961211725,
  22960966639, 22960152746, 22958770027, 22956818440, 22954297918, 22951208370, 22947549681, 22943321670, 22938524171, 22933156994,
  22927219923, 22920712715, 22913635101, 22905987296, 22897769910, 22888982497, 22879624668, 22869695918, 22859195715, 22848123584,
  22836478933, 22824261138, 22811470097, 22798105121, 22784165488, 22769650444, 22754559202, 22738890942, 22722644809, 22705820013,
  22688415628, 22670430692, 22651864207, 22632715240, 22612982716, 22592665521, 22571762608, 22550272780, 22528195134, 22505528498,
  22482271544, 22458422899, 22433981143, 22408944810, 22383312507, 22357082669, 22330253680, 22302823873, 22274791526, 22246154993,
  22216912441, 22187061977, 22156601649, 22125529642, 22093843983, 22061542329, 22028622587, 21995082522, 21960919696, 21926131836,
  21890716331, 21854670792, 21817992411, 21780678520, 21742726298, 21704132819, 21664895082, 21625009962, 21584474204, 21543284461,
  21501437269, 21458929041, 21415756072, 21371914491, 21327400426, 21282209705, 21236337995, 21189780793, 21142533413, 21094590975,
  21045948395, 20996600365, 20946541342, 20895765530, 20844266923, 20792039132, 20739075445, 20685368798, 20630911740, 20575696392,
  20519714406, 20462956907, 20405414456, 20347076903, 20287933336, 20227971957, 20167179930, 20105543191, 20043046166, 19979671422,
  19915399142, 19850205484, 19784627461, 19718663369, 19652311476, 19585570042, 19518498906, 19451125314, 19383354845, 19315185695,
  19246611777, 19177635515, 19108255050, 19038468501, 18968273969, 18897665146, 18826644483, 18755210019, 18683359773, 18611091742,
  18538399382, 18465276063, 18391728827, 18317764801, 18243363374, 18168517687, 18093244287, 18017536283, 17941396214, 17864845769,
  17787849173, 17710399282, 17632498588, 17554154518, 17475354867, 17396097205, 17316379064, 17236197966, 17155551391, 17074441894,
  16992866925, 16910818731, 16828294656, 16745297288, 16661823938, 16577882527, 16493459672, 16408536387, 16323120610, 16237209458,
  16150893624, 16063998804, 15976605281, 15888710040, 15800310026, 15711402140, 15621983241, 15532050144, 15441599620, 15350622490,
  15259121339, 15167092795, 15074533437, 14981439794, 14887808344, 14793629320, 14698905292, 14603632574, 14507807437, 14411426068,
  14314478142, 14216966213, 14118886314, 14020234384, 13921006311, 13821197916, 13720804950, 13619823093, 13518241026, 13416061217,
  13313279123, 13209890120, 13105889503, 13001272485, 12896121967, 12790506322, 12684244205, 12577345224, 12469789093, 12361570306,
  12252698644, 12143153013, 12032927613, 11922111554, 11810603637, 11698397674, 11585487382, 11471866316, 11357527913, 11242465488,
  11126689330, 11010175269, 10892916174, 10774904721, 10656151456, 10536630690, 10416334623, 10295273954, 10173421734, 10050827147,
  9927443323, 9803241995, 9678214146, 9552350487, 9425641510, 9298098312, 9169689969, 9040406186, 8910236408, 8779169741,
  8647217480, 8514345597, 8380542219, 8245795140, 8110126085, 7973505885, 7835869139, 7697256375, 7557641100, 7416986177,
  7275317443, 7132574714, 6988793389, 6843899046, 6697912859, 6550806007, 6402557636, 6253151805, 6102564206, 5950769326,
  5797748229, 5643477240, 5487931817, 5331088188, 5172913993, 5013405143, 4852506251, 4690185426, 4526409043, 4361141298,
  4194343917, 4025977036, 3855997007, 3684358302, 3511011470, 3335914938, 3158996702, 2980194806, 2799442042, 2616664684,
  2431781806, 2244704707, 2055334500, 1863565234, 1669265338, 1472293249, 1272486097, 1069653274, 863570827, 653964946,
  440500271, 222749174, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 552 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 422 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 97694667 98451990 1000000 tailC_130_1024 422 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 277992303299 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    277992303299 * 757323 ^ 100 ≤ 1 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 552, (runPrimalTours 552 130 1024 100 (gsInitList180 552)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 552) (b := 130) (epsP := 1024) (s_sub_b := 422) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 97694667) (bp := 98451990) (p := 757323) (q := 1000000)
    (D := 1000000000) (A := 277992303299) (B := 1) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 552 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 383) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 552 170 44000 3 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 382) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 552 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 381) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 552 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 380) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 552 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 380) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 552 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 552 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 552 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 552 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 552 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 552 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 552 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 552 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 164603985 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 552 W14_D_FIN W14_EPS_172 (runCone 552 w14OuterCone c172_out) = 164603985 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 164603985 D24 (1350426 * 1350426) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 552 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 552 552 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 552 552 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 552, (gsSchedUQ24_180 552 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 552 w14OuterStages = (runPrimalTours 552 172 W14_EPS_172 23 (runPrimalTours 552 171 W14_EPS_172 2 (runPrimalTours 552 170 W14_EPS_172 3 (runPrimalTours 552 169 W14_EPS_172 3 (runPrimalTours 552 130 W14_EPS_PRE 100 (gsInitList180 552)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 552 w14OuterStages = (runPrimalTours 552 172 44000 23 (runPrimalTours 552 171 44000 2 (runPrimalTours 552 170 44000 3 (runPrimalTours 552 169 44000 3 (runPrimalTours 552 130 1024 100 (gsInitList180 552)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 552, (runPrimalTours 552 169 44000 3 (runPrimalTours 552 130 1024 100 (gsInitList180 552))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 552, (runPrimalTours 552 170 44000 3 (runPrimalTours 552 169 44000 3 (runPrimalTours 552 130 1024 100 (gsInitList180 552)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  have h3 : ∀ r ≤ 552, (runPrimalTours 552 171 44000 2 (runPrimalTours 552 170 44000 3 (runPrimalTours 552 169 44000 3 (runPrimalTours 552 130 1024 100 (gsInitList180 552))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 552 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 552) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 552) (le_refl 552)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 552) (le_refl 552)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 164603985 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 552 W14_D_FIN W14_EPS_172
            (runCone 552 w14OuterCone (gsSchedUQ24_180 552 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 552 W14_D_FIN W14_EPS_172 (runCone 552 w14OuterCone c172_out) := hmono_n
      _ = 164603985 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((164603985 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1350426 * 1350426 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
