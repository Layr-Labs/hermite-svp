import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 539` Hermite Multiplier (`gamma = 1205976 / 10000 = 120.597600`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 169x2 -> 170x3 -> 171x4 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `160808202` (`gamma_exact = 120.597418 <= 120.597600`).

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
def W14_GAMMA_NUM : Nat := 1205976
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 169 2 W14_EPS_172
  , .primal 170 3 W14_EPS_172
  , .primal 171 4 W14_EPS_172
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
[0, 1358927744, 2712803712, 4061627904, 5405400320, 6744120960, 8077789824, 9406406912, 10729972224, 12048485760,
  13361947520, 14670357504, 15973715712, 17272022144, 18565276800, 19853479680, 21136630784, 22414730112, 23687777664, 24955773440,
  26218717440, 27476609664, 28729450112, 29977238784, 31219975680, 32457660800, 33690294144, 34917875712, 36140405504, 37357883520,
  38570309760, 39777684224, 40980006912, 42177277824, 43369496960, 44556664320, 45738779904, 46915843712, 48087855744, 49254816000,
  50416724480, 51573581184, 52725386112, 53872139264, 55013840640, 56150490240, 57282088064, 58408634112, 59530128384, 60646570880,
  61757961600, 62864300544, 63965587712, 65061823104, 66153006720, 67239138560, 68320218624, 69396246912, 70467223424, 71533148160,
  72594021120, 73649842304, 74700611712, 75746329344, 76786995200, 77822609280, 78853171584, 79878682112, 80899140864, 81914547840,
  82924903040, 83930206464, 84930458112, 85925657984, 86915806080, 87900902400, 88880946944, 89855939712, 90825880704, 91790769920,
  92750607360, 93705393024, 94655126912, 95599809024, 96539439360, 97474017920, 98403544704, 99328019712, 100247442944, 101161814400,
  102071134080, 102975401984, 103874618112, 104768782464, 105657895040, 106541955840, 107420964864, 108294922112, 109163827584, 110027681280,
  110886483200, 111740233344, 112588931712, 113432578304, 114271173120, 115104716160, 115933207424, 116756646912, 117575034624, 118388370560,
  119196654720, 119999887104, 120798067712, 121591196544, 122379273600, 123162298880, 123940272384, 124713194112, 125481064064, 126243882240,
  127001648640, 127754363264, 128502026112, 129244637184, 129982196480, 130714704000, 131442159744, 132164563712, 132881915904, 133594216320,
  134301464960, 135003661824, 135700806912, 136392900224, 137079941760, 137761931520, 138438869504, 139110755712, 139777590144, 140439372800,
  141096103680, 141747782784, 142394410112, 143035985664, 143672509440, 144303981440, 144930401664, 145551770112, 146168086784, 146779351680,
  147385564800, 147986726144, 148582835712, 149173893504, 149759899520, 150340853760, 150916756224, 151487606912, 152053405824, 152614152960,
  153169848320, 153720491904, 154266083712, 154806623744, 155342112000, 155872548480, 156397933184, 156918266112, 157433547264, 157943776640,
  158448954240, 158949080064, 159444154112, 159934176384, 160419146880, 160899065600, 161373932544, 161843747712, 162308511104, 162768222720,
  163222882560, 163672490624, 164117046912, 164556551424, 164991004160, 165420405120, 165844754304, 166264051712, 166678297344, 167087491200,
  167491633280, 167890723584, 168284762112, 168673748864, 169057683840, 169436567040, 169810398464, 170179178112, 170542905984, 170901582080,
  171255206400, 171603778944, 171947299712, 172285768704, 172619185920, 172947551360, 173270865024, 173589126912, 173902337024, 174210495360,
  174513601920, 174811656704, 175104659712, 175392610944, 175675510400, 175953358080, 176226153984, 176493898112, 176756590464, 177014231040,
  177266819840, 177514356864, 177756842112, 177994275584, 178226657280, 178453987200, 178676265344, 178893491712, 179105666304, 179312789120,
  179514860160, 179711879424, 179903846912, 180090762624, 180272626560, 180449438720, 180621199104, 180787907712, 180949564544, 181106169600,
  181257722880, 181404224384, 181545674112, 181682072064, 181813418240, 181939712640, 182060955264, 182177146112, 182288285184, 182394372480,
  182495408000, 182591391744, 182682323712, 182768203904, 182849032320, 182924808960, 182995533824, 183061206912, 183121828224, 183177397760,
  183227915520, 183273381504, 183313795712, 183349158144, 183379468800, 183404727680, 183424934784, 183440090112, 183450193664, 183455245440,
  183455245440, 183450193664, 183440090112, 183424934784, 183404727680, 183379468800, 183349158144, 183313795712, 183273381504, 183227915520,
  183177397760, 183121828224, 183061206912, 182995533824, 182924808960, 182849032320, 182768203904, 182682323712, 182591391744, 182495408000,
  182394372480, 182288285184, 182177146112, 182060955264, 181939712640, 181813418240, 181682072064, 181545674112, 181404224384, 181257722880,
  181106169600, 180949564544, 180787907712, 180621199104, 180449438720, 180272626560, 180090762624, 179903846912, 179711879424, 179514860160,
  179312789120, 179105666304, 178893491712, 178676265344, 178453987200, 178226657280, 177994275584, 177756842112, 177514356864, 177266819840,
  177014231040, 176756590464, 176493898112, 176226153984, 175953358080, 175675510400, 175392610944, 175104659712, 174811656704, 174513601920,
  174210495360, 173902337024, 173589126912, 173270865024, 172947551360, 172619185920, 172285768704, 171947299712, 171603778944, 171255206400,
  170901582080, 170542905984, 170179178112, 169810398464, 169436567040, 169057683840, 168673748864, 168284762112, 167890723584, 167491633280,
  167087491200, 166678297344, 166264051712, 165844754304, 165420405120, 164991004160, 164556551424, 164117046912, 163672490624, 163222882560,
  162768222720, 162308511104, 161843747712, 161373932544, 160899065600, 160419146880, 159934176384, 159444154112, 158949080064, 158448954240,
  157943776640, 157433547264, 156918266112, 156397933184, 155872548480, 155342112000, 154806623744, 154266083712, 153720491904, 153169848320,
  152614152960, 152053405824, 151487606912, 150916756224, 150340853760, 149759899520, 149173893504, 148582835712, 147986726144, 147385564800,
  146779351680, 146168086784, 145551770112, 144930401664, 144303981440, 143672509440, 143035985664, 142394410112, 141747782784, 141096103680,
  140439372800, 139777590144, 139110755712, 138438869504, 137761931520, 137079941760, 136392900224, 135700806912, 135003661824, 134301464960,
  133594216320, 132881915904, 132164563712, 131442159744, 130714704000, 129982196480, 129244637184, 128502026112, 127754363264, 127001648640,
  126243882240, 125481064064, 124713194112, 123940272384, 123162298880, 122379273600, 121591196544, 120798067712, 119999887104, 119196654720,
  118388370560, 117575034624, 116756646912, 115933207424, 115104716160, 114271173120, 113432578304, 112588931712, 111740233344, 110886483200,
  110027681280, 109163827584, 108294922112, 107420964864, 106541955840, 105657895040, 104768782464, 103874618112, 102975401984, 102071134080,
  101161814400, 100247442944, 99328019712, 98403544704, 97474017920, 96539439360, 95599809024, 94655126912, 93705393024, 92750607360,
  91790769920, 90825880704, 89855939712, 88880946944, 87900902400, 86915806080, 85925657984, 84930458112, 83930206464, 82924903040,
  81914547840, 80899140864, 79878682112, 78853171584, 77822609280, 76786995200, 75746329344, 74700611712, 73649842304, 72594021120,
  71533148160, 70467223424, 69396246912, 68320218624, 67239138560, 66153006720, 65061823104, 63965587712, 62864300544, 61757961600,
  60646570880, 59530128384, 58408634112, 57282088064, 56150490240, 55013840640, 53872139264, 52725386112, 51573581184, 50416724480,
  49254816000, 48087855744, 46915843712, 45738779904, 44556664320, 43369496960, 42177277824, 40980006912, 39777684224, 38570309760,
  37357883520, 36140405504, 34917875712, 33690294144, 32457660800, 31219975680, 29977238784, 28729450112, 27476609664, 26218717440,
  24955773440, 23687777664, 22414730112, 21136630784, 19853479680, 18565276800, 17272022144, 15973715712, 14670357504, 13361947520,
  12048485760, 10729972224, 9406406912, 8077789824, 6744120960, 5405400320, 4061627904, 2712803712, 1358927744, 0]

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
[0, 194605295, 388491259, 581657899, 774105221, 965833230, 1156841932, 1347131332, 1536701435, 1725552244,
  1913683762, 2101095992, 2287788935, 2473762592, 2659016963, 2843552048, 3027367844, 3210464347, 3392841554, 3574499458,
  3755438053, 3935657330, 4115157278, 4293937886, 4471999140, 4649341025, 4825963524, 5001866620, 5177050294, 5351514527,
  5525259298, 5698284587, 5870590372, 6042176631, 6213043342, 6383190483, 6552618031, 6721325964, 6889314260, 7056582896,
  7223131850, 7388961101, 7554070627, 7718460408, 7882130425, 8045080657, 8207311086, 8368821695, 8529612466, 8689683383,
  8849034432, 9007665598, 9165576868, 9322768231, 9479239676, 9634991193, 9790022774, 9944334412, 10097926101, 10250797837,
  10402949617, 10554381439, 10705093302, 10855085208, 11004357160, 11152909161, 11300741217, 11447853335, 11594245524, 11739917794,
  11884870157, 12029102626, 12172615215, 12315407941, 12457480821, 12598833875, 12739467123, 12879380587, 13018574290, 13157048256,
  13294802512, 13431837084, 13568152001, 13703747292, 13838622988, 13972779120, 14106215721, 14238932825, 14370930466, 14502208679,
  14632767501, 14762606968, 14891727118, 15020127989, 15147809619, 15274772047, 15401015313, 15526539457, 15651344518, 15775430536,
  15898797551, 16021445603, 16143374732, 16264584977, 16385076377, 16504848970, 16623902794, 16742237886, 16859854282, 16976752018,
  17092931128, 17208391644, 17323133598, 17437157021, 17550461940, 17663048382, 17774916372, 17886065931, 17996497081, 18106209838,
  18215204218, 18323480233, 18431037892, 18537877202, 18643998164, 18749400778, 18854085039, 18958050938, 19061298461, 19163827591,
  19265638305, 19366730576, 19467104370, 19566759648, 19665696366, 19763914473, 19861413910, 19958194613, 20054256510, 20149599521,
  20244223558, 20338128523, 20431314311, 20523780805, 20615527879, 20706555396, 20796863207, 20886451150, 20975319051, 21063466721,
  21150893957, 21237600537, 21323586224, 21408850797, 21493394055, 21577215812, 21660315901, 21742694169, 21824350479, 21905284715,
  21985496772, 22064986559, 22143754000, 22221799033, 22299121609, 22375721693, 22451599263, 22526754308, 22601186831, 22674896846,
  22747884377, 22820149461, 22891692144, 22962512483, 23032610545, 23101986405, 23170640148, 23238571868, 23305781667, 23372269655,
  23438035950, 23503080676, 23567403965, 23631005955, 23693886791, 23756046624, 23817485609, 23878203907, 23938201684, 23997479110,
  24056036359, 24113873610, 24170991043, 24227388849, 24283067229, 24338026387, 24392266528, 24445787857, 24498590580, 24550674903,
  24602041032, 24652689173, 24702619535, 24751832326, 24800327751, 24848106015, 24895167318, 24941511858, 24987139829, 25032051423,
  25076246828, 25119726226, 25162489795, 25204537709, 25245870136, 25286487238, 25326389171, 25365576085, 25404048126, 25441805433,
  25478848138, 25515176362, 25550790220, 25585689815, 25619875243, 25653346588, 25686103925, 25718147317, 25749476815, 25780092459,
  25809994277, 25839182283, 25867656478, 25895416850, 25922463373, 25948796005, 25974414688, 25999319347, 26023509891, 26046986211,
  26069748180, 26091795652, 26113128462, 26133746423, 26153649328, 26172836948, 26191309031, 26209065302, 26226105461, 26242429183,
  26258036115, 26272925877, 26287098062, 26300552231, 26313287917, 26325304619, 26336601803, 26347178900, 26357035304, 26366170370,
  26374583414, 26382273709, 26389240483, 26395482920, 26401000154, 26405791268, 26409855291, 26413191195, 26415797890, 26417674223,
  26418818971, 26419230839, 26418908452, 26417850350, 26416054983, 26413520699, 26410245737, 26406228216, 26401466119, 26395957276,
  26389699343, 26382689765, 26374930666, 26366424213, 26357172454, 26347177275, 26336440610, 26324964354, 26312751086, 26299802024,
  26286118995, 26271703788, 26256558155, 26240683811, 26224082433, 26206755662, 26188705100, 26169932266, 26150438689, 26130225859,
  26109295228, 26087648211, 26065286185, 26042210441, 26018422279, 25993922963, 25968713716, 25942795724, 25916170084, 25888837904,
  25860800253, 25832058161, 25802612619, 25772464577, 25741614945, 25710064594, 25677814300, 25644864853, 25611217002, 25576871454,
  25541828875, 25506089889, 25469655752, 25432528238, 25394707712, 25356194609, 25316989205, 25277091733, 25236502498, 25195221641,
  25153249257, 25110586127, 25067232245, 25023187560, 24978451973, 24933025334, 24886907446, 24840098062, 24792597015, 24744403953,
  24695518474, 24645940121, 24595668523, 24544703113, 24493043269, 24440688457, 24387637938, 24333891359, 24279448008, 24224306963,
  24168467237, 24111927781, 24054687481, 23996745317, 23938100038, 23878750325, 23818694787, 23757931960, 23696460479, 23634278728,
  23571385011, 23507777553, 23443454758, 23378414820, 23312655442, 23246174658, 23178970312, 23111039981, 23042381459, 22972992093,
  22902869524, 22832010839, 22760413310, 22688074008, 22614989868, 22541157724, 22466574250, 22391235947, 22315139200, 22238280239,
  22160655134, 22082259804, 22003089949, 21923141273, 21842409086, 21760888490, 21678574366, 21595461360, 21511543865, 21426816012,
  21341271641, 21254904291, 21167707169, 21079673218, 20990794882, 20901064187, 20810472704, 20719011505, 20626671109, 20533441429,
  20439311695, 20344270410, 20248305156, 20151402527, 20053547972, 19954725594, 19854917907, 19754105470, 19652266439, 19549375903,
  19445404166, 19340956780, 19236041669, 19130645452, 19024749146, 18918360692, 18811477210, 18704189394, 18596322945, 18487958148,
  18379091992, 18269721423, 18159843347, 18049454625, 17938552076, 17827132473, 17715186641, 17602717168, 17489720686, 17376193777,
  17262132975, 17147534759, 17032389367, 16916699372, 16800461093, 16683670804, 16566324697, 16448412450, 16329936622, 16210893249,
  16091278275, 15971087592, 15850317025, 15728962330, 15607019192, 15484476296, 15361336115, 15237594111, 15113245666, 14988286079,
  14862710568, 14736602041, 14610028875, 14482809731, 14354954222, 14226442069, 14097267772, 13967441118, 13836941019, 13705761681,
  13573992221, 13441531447, 13308373178, 13174511138, 13039938890, 12904649878, 12768637424, 12631911826, 12494448922, 12356241590,
  12217282513, 12077582247, 11937115112, 11795873317, 11653867571, 11511070936, 11367532605, 11223205719, 11078062022, 10932092509,
  10785287903, 10637638707, 10489156031, 10339808963, 10189587223, 10038480269, 9886477222, 9733589392, 9579782766, 9425045488,
  9269365369, 9112764151, 8955212683, 8796645583, 8637103400, 8476559660, 8314977249, 8152382027, 7988713832, 7824008090,
  7658190404, 7491281976, 7323254014, 7154085695, 6983761110, 6812255985, 6639544842, 6465608785, 6290424179, 6113966524,
  5936212096, 5757128585, 5576711953, 5394906870, 5211681507, 5027002306, 4840833533, 4653136993, 4463872906, 4272997718,
  4080466003, 3886228422, 3690243528, 3492439459, 3292754415, 3091121368, 2887466797, 2681710012, 2473762587, 2263525961,
  2050894574, 1835737331, 1617913268, 1397260281, 1173588786, 946676261, 716251046, 481981362, 243446744, 0]

private def eVec130 : List Nat :=
[0, 8438879, 16851980, 25239076, 33599947, 41934371, 50242129, 58523001, 66776774, 75003230,
  83202159, 91373347, 99516585, 107631665, 115718379, 123776524, 131805894, 139806288, 147777506, 155719349,
  163631620, 171514123, 179366663, 187189049, 194981090, 202742596, 210473380, 218173255, 225842038, 233479545,
  241085596, 248660012, 256202614, 263713226, 271191675, 278637787, 286051391, 293432319, 300780403, 308095477,
  315377377, 322625941, 329841007, 337022418, 344170016, 351283645, 358363152, 365408386, 372419195, 379395432,
  386336950, 393243604, 400115251, 406951750, 413752961, 420518746, 427248969, 433943495, 440602193, 447224932,
  453811582, 460362016, 466876109, 473353736, 479794777, 486199110, 492566617, 498897182, 505190688, 511447024,
  517666078, 523847739, 529991899, 536098453, 542167296, 548198324, 554191437, 560146535, 566063521, 571942297,
  577782771, 583584849, 589348440, 595073456, 600759807, 606407410, 612016178, 617586030, 623116885, 628608663,
  634061286, 639474680, 644848768, 650183480, 655478742, 660734487, 665950646, 671127152, 676263941, 681360950,
  686418117, 691435383, 696412688, 701349977, 706247193, 711104283, 715921194, 720697877, 725434281, 730130359,
  734786065, 739401355, 743976184, 748510512, 753004298, 757457503, 761870090, 766242023, 770573268, 774863791,
  779113561, 783322548, 787490724, 791618060, 795704531, 799750112, 803754780, 807718513, 811641290, 815523093,
  819363904, 823163705, 826922482, 830640221, 834316910, 837952537, 841547092, 845100566, 848612952, 852084244,
  855514436, 858903525, 862251509, 865558387, 868824157, 872048822, 875232383, 878374844, 881476211, 884536488,
  887555682, 890533803, 893470859, 896366861, 899221824, 902035764, 904808699, 907540649, 910231637, 912881687,
  915490826, 918059083, 920586488, 923073074, 925518875, 927923927, 930288270, 932611943, 934894987, 937137446,
  939339367, 941500795, 943621779, 945702370, 947742620, 949742582, 951702312, 953621865, 955501301, 957340679,
  959140060, 960899507, 962619083, 964298854, 965938886, 967539248, 969100009, 970621239, 972103011, 973545397,
  974948472, 976312310, 977636990, 978922588, 980169184, 981376857, 982545689, 983675762, 984767159, 985819963,
  986834262, 987810139, 988747683, 989646982, 990508124, 991331200, 992116300, 992863515, 993572939, 994244664,
  994878785, 995475396, 996034593, 996556472, 997041130, 997488665, 997899176, 998272762, 998609522, 998909557,
  999172969, 999399858, 999590327, 999744480, 999862419, 999944249, 999990074, 1000000000, 999974132, 999912575,
  999815438, 999682827, 999514848, 999311612, 999073225, 998799797, 998491436, 998148254, 997770358, 997357861,
  996910873, 996429504, 995913867, 995364072, 994780232, 994162460, 993510868, 992825568, 992106675, 991354301,
  990568560, 989749566, 988897434, 988012277, 987094209, 986143347, 985159804, 984143696, 983095138, 982014246,
  980901134, 979755919, 978578716, 977369641, 976128811, 974856342, 973552349, 972216949, 970850258, 969452394,
  968023472, 966563608, 965072921, 963551525, 961999539, 960417077, 958804259, 957161199, 955488015, 953784823,
  952051741, 950288884, 948496483, 946674763, 944823951, 942944271, 941035944, 939099191, 937134230, 935141279,
  933120553, 931072265, 928996628, 926893852, 924764145, 922607715, 920424767, 918215506, 915980134, 913718851,
  911431857, 909119349, 906781525, 904418578, 902030703, 899618090, 897180930, 894719411, 892233722, 889724049,
  887190574, 884633483, 882052956, 879449173, 876822314, 874172556, 871500075, 868805046, 866087643, 863348037,
  860586399, 857802900, 854997706, 852170985, 849322902, 846453623, 843563309, 840652122, 837720224, 834767773,
  831794928, 828801846, 825788681, 822755590, 819702724, 816630236, 813538277, 810426996, 807296544, 804147066,
  800978709, 797791618, 794585938, 791361812, 788119381, 784858786, 781580167, 778283663, 774969411, 771637547,
  768288208, 764921527, 761537638, 758136674, 754718765, 751284043, 747832635, 744364672, 740880279, 737379584,
  733862712, 730329787, 726780933, 723216272, 719635926, 716040016, 712428661, 708801980, 705160091, 701503111,
  697831155, 694144341, 690442780, 686726588, 682995876, 679250757, 675491340, 671717737, 667930056, 664128405,
  660312892, 656483623, 652640705, 648784242, 644914339, 641031099, 637134624, 633225017, 629302377, 625366807,
  621418404, 617457269, 613483498, 609497188, 605498438, 601487341, 597463993, 593428489, 589380921, 585321383,
  581249966, 577166763, 573071863, 568965357, 564847334, 560717882, 556577090, 552425044, 548261832, 544087539,
  539902251, 535716963, 531531675, 527346387, 523161099, 518975811, 514790523, 510605235, 506419947, 502234659,
  498049371, 493864083, 489678795, 485493507, 481308219, 477122931, 472937643, 468752355, 464567067, 460381779,
  456196491, 452011203, 447825915, 443640627, 439455339, 435270051, 431084763, 426899475, 422714187, 418528899,
  414343611, 410158322, 405973033, 401787744, 397602455, 393417166, 389231877, 385046588, 380861299, 376676010,
  372490721, 368305432, 364120143, 359934854, 355749565, 351564276, 347378987, 343193698, 339008409, 334823120,
  330637831, 326452542, 322267253, 318081964, 313896675, 309711386, 305526097, 301340808, 297155519, 292970230,
  288784941, 284599652, 280414363, 276229074, 272043785, 267858496, 263673207, 259487918, 255302629, 251117340,
  246932051, 242746762, 238561473, 234376184, 230190895, 226005606, 221820317, 217635028, 213449739, 209264450,
  205079161, 200893872, 196708583, 192523294, 188338005, 184152716, 179967427, 175782138, 171596849, 167411560,
  163226271, 159040982, 154855693, 150670404, 146485115, 142299826, 138114537, 133929248, 129743959, 125558670,
  121373381, 117188092, 113002803, 108817514, 104632225, 100446936, 96261647, 92076358, 87891069, 83705780,
  79520491, 75335202, 71149913, 66964624, 62779335, 58594046, 54408757, 50223468, 46038179, 41852890,
  37667601, 33482312, 29297023, 25111734, 20926445, 16741156, 12555867, 8370578, 4185289, 0]

private def u130 : List Nat :=
[0, 194605296, 388491260, 581657900, 774105222, 965833231, 1156841934, 1347131334, 1536701437, 1725552246,
  1913683764, 2101095994, 2287788937, 2473762595, 2659016966, 2843552051, 3027367847, 3210464350, 3392841557, 3574499462,
  3755438057, 3935657334, 4115157282, 4293937890, 4471999144, 4649341030, 4825963529, 5001866625, 5177050299, 5351514532,
  5525259303, 5698284592, 5870590378, 6042176637, 6213043348, 6383190489, 6552618037, 6721325970, 6889314267, 7056582903,
  7223131857, 7388961108, 7554070634, 7718460415, 7882130432, 8045080665, 8207311094, 8368821703, 8529612474, 8689683391,
  8849034440, 9007665606, 9165576877, 9322768240, 9479239685, 9634991202, 9790022783, 9944334421, 10097926110, 10250797846,
  10402949627, 10554381449, 10705093312, 10855085218, 11004357170, 11152909171, 11300741227, 11447853345, 11594245535, 11739917805,
  11884870168, 12029102637, 12172615226, 12315407952, 12457480832, 12598833886, 12739467135, 12879380599, 13018574302, 13157048268,
  13294802524, 13431837096, 13568152013, 13703747304, 13838623001, 13972779133, 14106215734, 14238932838, 14370930479, 14502208692,
  14632767514, 14762606981, 14891727131, 15020128003, 15147809633, 15274772061, 15401015327, 15526539471, 15651344532, 15775430550,
  15898797565, 16021445617, 16143374746, 16264584992, 16385076392, 16504848985, 16623902809, 16742237901, 16859854297, 16976752033,
  17092931143, 17208391659, 17323133613, 17437157036, 17550461956, 17663048398, 17774916388, 17886065947, 17996497097, 18106209854,
  18215204234, 18323480249, 18431037908, 18537877218, 18643998180, 18749400794, 18854085056, 18958050955, 19061298478, 19163827608,
  19265638322, 19366730593, 19467104387, 19566759665, 19665696383, 19763914490, 19861413927, 19958194630, 20054256527, 20149599539,
  20244223576, 20338128541, 20431314329, 20523780823, 20615527897, 20706555414, 20796863225, 20886451168, 20975319069, 21063466739,
  21150893975, 21237600555, 21323586242, 21408850815, 21493394073, 21577215831, 21660315920, 21742694188, 21824350498, 21905284734,
  21985496791, 22064986578, 22143754019, 22221799052, 22299121628, 22375721712, 22451599282, 22526754327, 22601186850, 22674896865,
  22747884396, 22820149480, 22891692163, 22962512502, 23032610564, 23101986424, 23170640168, 23238571888, 23305781687, 23372269675,
  23438035970, 23503080696, 23567403985, 23631005975, 23693886811, 23756046644, 23817485629, 23878203927, 23938201704, 23997479130,
  24056036379, 24113873630, 24170991063, 24227388869, 24283067249, 24338026407, 24392266548, 24445787877, 24498590600, 24550674923,
  24602041052, 24652689193, 24702619555, 24751832346, 24800327771, 24848106035, 24895167338, 24941511878, 24987139849, 25032051443,
  25076246848, 25119726246, 25162489815, 25204537729, 25245870156, 25286487258, 25326389191, 25365576105, 25404048146, 25441805453,
  25478848158, 25515176382, 25550790240, 25585689835, 25619875263, 25653346608, 25686103945, 25718147337, 25749476835, 25780092479,
  25809994297, 25839182303, 25867656498, 25895416870, 25922463393, 25948796025, 25974414708, 25999319367, 26023509911, 26046986231,
  26069748200, 26091795672, 26113128482, 26133746443, 26153649348, 26172836968, 26191309051, 26209065322, 26226105481, 26242429203,
  26258036135, 26272925897, 26287098082, 26300552251, 26313287937, 26325304639, 26336601823, 26347178920, 26357035324, 26366170390,
  26374583434, 26382273729, 26389240503, 26395482940, 26401000174, 26405791288, 26409855311, 26413191215, 26415797910, 26417674243,
  26418818991, 26419230859, 26418908472, 26417850370, 26416055003, 26413520719, 26410245757, 26406228236, 26401466139, 26395957296,
  26389699363, 26382689785, 26374930685, 26366424232, 26357172473, 26347177294, 26336440629, 26324964373, 26312751105, 26299802043,
  26286119014, 26271703807, 26256558174, 26240683830, 26224082452, 26206755681, 26188705119, 26169932285, 26150438708, 26130225878,
  26109295247, 26087648230, 26065286204, 26042210460, 26018422298, 25993922981, 25968713734, 25942795742, 25916170102, 25888837922,
  25860800271, 25832058179, 25802612637, 25772464595, 25741614963, 25710064612, 25677814318, 25644864871, 25611217020, 25576871472,
  25541828893, 25506089907, 25469655770, 25432528256, 25394707729, 25356194626, 25316989222, 25277091750, 25236502515, 25195221658,
  25153249274, 25110586144, 25067232262, 25023187577, 24978451990, 24933025351, 24886907463, 24840098079, 24792597032, 24744403970,
  24695518491, 24645940137, 24595668539, 24544703129, 24493043285, 24440688473, 24387637954, 24333891375, 24279448024, 24224306979,
  24168467253, 24111927797, 24054687497, 23996745333, 23938100054, 23878750341, 23818694802, 23757931975, 23696460494, 23634278743,
  23571385026, 23507777568, 23443454773, 23378414835, 23312655457, 23246174673, 23178970327, 23111039996, 23042381474, 22972992108,
  22902869538, 22832010853, 22760413324, 22688074022, 22614989882, 22541157738, 22466574264, 22391235961, 22315139214, 22238280253,
  22160655148, 22082259818, 22003089963, 21923141286, 21842409099, 21760888503, 21678574379, 21595461373, 21511543878, 21426816025,
  21341271654, 21254904304, 21167707182, 21079673231, 20990794895, 20901064200, 20810472716, 20719011517, 20626671121, 20533441441,
  20439311707, 20344270422, 20248305168, 20151402539, 20053547984, 19954725606, 19854917919, 19754105482, 19652266450, 19549375914,
  19445404177, 19340956791, 19236041680, 19130645463, 19024749157, 18918360703, 18811477221, 18704189405, 18596322956, 18487958159,
  18379092002, 18269721433, 18159843357, 18049454635, 17938552086, 17827132483, 17715186651, 17602717178, 17489720696, 17376193787,
  17262132985, 17147534769, 17032389376, 16916699381, 16800461102, 16683670813, 16566324706, 16448412459, 16329936631, 16210893258,
  16091278284, 15971087601, 15850317034, 15728962339, 15607019200, 15484476304, 15361336123, 15237594119, 15113245674, 14988286087,
  14862710576, 14736602049, 14610028883, 14482809739, 14354954230, 14226442077, 14097267779, 13967441125, 13836941026, 13705761688,
  13573992228, 13441531454, 13308373185, 13174511145, 13039938897, 12904649885, 12768637431, 12631911833, 12494448928, 12356241596,
  12217282519, 12077582253, 11937115118, 11795873323, 11653867577, 11511070942, 11367532611, 11223205725, 11078062028, 10932092515,
  10785287908, 10637638712, 10489156036, 10339808968, 10189587228, 10038480274, 9886477227, 9733589397, 9579782771, 9425045493,
  9269365374, 9112764156, 8955212687, 8796645587, 8637103404, 8476559664, 8314977253, 8152382031, 7988713836, 7824008094,
  7658190408, 7491281980, 7323254018, 7154085699, 6983761113, 6812255988, 6639544845, 6465608788, 6290424182, 6113966527,
  5936212099, 5757128588, 5576711956, 5394906873, 5211681510, 5027002309, 4840833535, 4653136995, 4463872908, 4272997720,
  4080466005, 3886228424, 3690243530, 3492439461, 3292754417, 3091121370, 2887466799, 2681710014, 2473762588, 2263525962,
  2050894575, 1835737332, 1617913269, 1397260282, 1173588787, 946676262, 716251047, 481981363, 243446745, 0]

private def c169_out : List Nat :=
[0, 178084624, 355525376, 532321954, 708474057, 883981385, 1058843641, 1233060530, 1406631758, 1579557033,
  1751836065, 1923468565, 2094454247, 2264792825, 2434484015, 2603527535, 2771923105, 2939670445, 3106769277, 3273219324,
  3439020311, 3604171964, 3768674009, 3932526175, 4095728191, 4258279787, 4420180694, 4581430644, 4742029370, 4901976605,
  5061272083, 5219915538, 5377906705, 5535245320, 5691931118, 5847963835, 6003343207, 6158068970, 6312140859, 6465558611,
  6618321961, 6770430643, 6921884393, 7072682944, 7222826029, 7372313381, 7521144731, 7669319809, 7816838344, 7963700064,
  8109904694, 8255451958, 8400341579, 8544573277, 8688146770, 8831061773, 8973318000, 9114915160, 9255852960, 9396131104,
  9535749292, 9674707220, 9813004580, 9950641061, 10087616345, 10223930110, 10359582030, 10494571771, 10628898994, 10762563353,
  10895564494, 11027902057, 11159575673, 11290584962, 11420929536, 11550609018, 11679623041, 11807971250, 11935653300, 12062668855,
  12189017590, 12314699193, 12439713358, 12564059789, 12687738200, 12810748313, 12933089860, 13054762580, 13175766222, 13296100544,
  13415765309, 13534760291, 13653085270, 13770740033, 13887724376, 14004038101, 14119681016, 14234652937, 14348953686, 14462583092,
  14575540988, 14687827215, 14799441618, 14910384048, 15020654362, 15130252421, 15239178091, 15347431243, 15455011753, 15561919500,
  15668154368, 15773716244, 15878605019, 15982820587, 16086362847, 16189231702, 16291427064, 16392948848, 16493796970, 16593971349,
  16693471904, 16792298557, 16890451229, 16987929844, 17084734328, 17180864609, 17276320613, 17371102268, 17465209500, 17558642235,
  17651400398, 17743483913, 17834892704, 17925626693, 18015685800, 18105069943, 18193779039, 18281813002, 18369171743, 18455855171,
  18541863194, 18627195716, 18711852639, 18795833858, 18879139267, 18961768753, 19043722199, 19124999484, 19205600481, 19285525057,
  19364773072, 19443344382, 19521238835, 19598456273, 19674996529, 19750859431, 19826044799, 19900552443, 19974382164, 20047533756,
  20120007001, 20191801673, 20262917535, 20333354339, 20403111826, 20472189725, 20540587753, 20608305614, 20675342999, 20741699585,
  20807375034, 20872368994, 20936681097, 21000310958, 21063258176, 21125522331, 21187102986, 21247999685, 21308211950, 21367739282,
  21426581161, 21484737043, 21542206359, 21598988514, 21655082888, 21710488831, 21765205665, 21819232679, 21872569129, 21925214236,
  21977167184, 22028427116, 22078993134, 22128864295, 22178039606, 22226518023, 22274298444, 22321379707, 22367760582, 22413439764,
  22458415865, 22502687404, 22546252793, 22589110315, 22631261853, 22672709633, 22713456031, 22753502848, 22792851864, 22831504814,
  22869463435, 22906729444, 22943304537, 22979190388, 23014388623, 23048900875, 23082728754, 23115873849, 23148337728, 23180121912,
  23211227872, 23241657113, 23271411173, 23300491459, 23328899329, 23356636231, 23383703564, 23410102733, 23435835263, 23460902459,
  23485305576, 23509045876, 23532124657, 23554543138, 23576302515, 23597403964, 23617848639, 23637637671, 23656772201, 23675253348,
  23693082177, 23710259733, 23726787069, 23742665215, 23757895244, 23772478141, 23786414775, 23799706056, 23812352871, 23824356638,
  23835717737, 23846437020, 23856515316, 23865953431, 23874752147, 23882912225, 23890434401, 23897319387, 23903567838, 23909180420,
  23914157774, 23918500519, 23922209248, 23925284530, 23927726873, 23929536798, 23930714800, 23931261350, 23931176892, 23930461808,
  23929116493, 23927141314, 23924536614, 23921302709, 23917439888, 23912948413, 23907828520, 23902080376, 23895704161, 23888700028,
  23881068101, 23872808475, 23863921218, 23854406886, 23844266438, 23833499754, 23822106770, 23810087304, 23797441142, 23784168129,
  23770267986, 23755740402, 23740585595, 23724803181, 23708392745, 23691353834, 23673685962, 23655388606, 23636461206, 23616903267,
  23596714154, 23575893193, 23554439671, 23532352941, 23509632209, 23486276639, 23462285463, 23437657758, 23412392898, 23386489983,
  23359947952, 23332765695, 23304942055, 23276475825, 23247365872, 23217610885, 23187209501, 23156160302, 23124461815, 23092112641,
  23059111188, 23025455805, 22991144777, 22956176528, 22920549319, 22884261034, 22847309809, 22809693635, 22771410295, 22732457738,
  22692833569, 22652535616, 22611561280, 22569908103, 22527573470, 22484554659, 22440848870, 22396453175, 22351364512, 22305579727,
  22259095542, 22211908555, 22164015243, 22115411912, 22066094866, 22016060103, 21965303456, 21913820584, 21861606959, 21808657855,
  21754968336, 21700533238, 21645347158, 21589404433, 21532699186, 21475225151, 21416975730, 21357943968, 21298122514, 21237503582,
  21176078908, 21113839690, 21050776553, 20986879398, 20922137348, 20856538627, 20790070400, 20722718584, 20654467559, 20585299812,
  20515195405, 20444130305, 20372675664, 20300891321, 20228804521, 20156320844, 20083438487, 20010151361, 19936461892, 19862368220,
  19787868464, 19712960725, 19637638694, 19561904823, 19485757152, 19409193698, 19332212460, 19254806893, 19176970366, 19098709923,
  19020032690, 18940918055, 18861359160, 18781372553, 18700951341, 18620098064, 18538834412, 18457124609, 18374961511, 18292347610,
  18209290333, 18125777475, 18041806606, 17957375257, 17872480952, 17787121170, 17701298465, 17615010289, 17528248888, 17441011606,
  17353301031, 17265114474, 17176459856, 17087323794, 16997687302, 16907558318, 16816933959, 16725904917, 16634296889, 16542190158,
  16449581710, 16356468488, 16262847395, 16168715289, 16074068985, 15978905254, 15883214917, 15787000558, 15690258806, 15592986241,
  15495179391, 15396834733, 15297942502, 15198505266, 15098519340, 14997980995, 14896886419, 14795225285, 14693000149, 14590207042,
  14486841905, 14382900625, 14278379022, 14173272849, 14067577785, 13961282510, 13854389493, 13746894191, 13638791981, 13530078157,
  13420747932, 13310884207, 13200555355, 13089580031, 12977967843, 12865698505, 12752766511, 12639181642, 12524922804, 12409984197,
  12294454931, 12178233807, 12061314637, 11943691138, 11825356865, 11706305255, 11586529622, 11466040257, 11344812988, 11222840686,
  11100116026, 10976649554, 10852415581, 10727406307, 10601632430, 10475067003, 10347759209, 10219662177, 10090747642, 9961006586,
  9830429720, 9699007536, 9566751131, 9433629580, 9299632589, 9164749604, 9028969729, 8892304261, 8754719170, 8616202584,
  8476742298, 8336360036, 8195026629, 8052676676, 7909350705, 7765022222, 7619654092, 7473272151, 7325816214, 7177321681,
  7027714130, 6877014735, 6725194676, 6572233098, 6418114060, 6262813254, 6106305167, 5948570863, 5789586667, 5629328036,
  5467771200, 5304883798, 5140661741, 4975049641, 4808015608, 4639526018, 4469545065, 4298034477, 4124954389, 3950261153,
  3773909241, 3595849201, 3416039461, 3234408018, 3050892914, 2865426943, 2677936377, 2488340292, 2296549985, 2102466571,
  1905984098, 1706970995, 1505285699, 1300765340, 1093219310, 882423655, 668104567, 449926685, 227462381, 0]

private def c170_out : List Nat :=
[0, 166131753, 331651575, 496559366, 660855024, 824538445, 987609523, 1150068150, 1311914217, 1473147612,
  1633768220, 1793775924, 1953170604, 2111952138, 2270120400, 2427675261, 2584616589, 2740944248, 2896658099, 3051757999,
  3206243800, 3360115350, 3513372492, 3666015065, 3818042902, 3969455831, 4120253674, 4270436247, 4420003359, 4568954812,
  4717290400, 4865009910, 5012113119, 5158599815, 5304469796, 5449722872, 5594358867, 5738377615, 5881778958, 6024562748,
  6166728847, 6308277124, 6449207459, 6589519739, 6729213861, 6868289729, 7006747256, 7144586362, 7281806976, 7418409034,
  7554392480, 7689757264, 7824503344, 7958630686, 8092139261, 8225029048, 8357300032, 8488952204, 8619985564, 8750400117,
  8880195873, 9009372849, 9137931067, 9265870554, 9393191344, 9519893475, 9645976989, 9771441934, 9896288363, 10020516333,
  10144125906, 10267117147, 10389490126, 10511244918, 10632381601, 10752900257, 10872800972, 10992083834, 11110748935, 11228796374,
  11346226249, 11463038661, 11579233714, 11694811515, 11809772174, 11924115802, 12037842514, 12150952425, 12263445654, 12375322320,
  12486582544, 12597226450, 12707254161, 12816665804, 12925461504, 13033641389, 13141205588, 13248154229, 13354487442, 13460205357,
  13565308103, 13669795810, 13773668609, 13876926629, 13979570000, 14081598851, 14183013310, 14283813504, 14383999560, 14483571603,
  14582529758, 14680874147, 14778604891, 14875722113, 14972225939, 15068116493, 15163393897, 15258058268, 15352109722, 15445548372,
  15538374327, 15630587692, 15722188572, 15813177069, 15903553279, 15993317295, 16082469206, 16171009094, 16258937039, 16346253114,
  16432957388, 16519049925, 16604530783, 16689400014, 16773657666, 16857303778, 16940338386, 17022761517, 17104573195, 17185773436,
  17266362250, 17346339639, 17425705597, 17504460110, 17582603157, 17660134707, 17737054722, 17813363154, 17889059946, 17964145032,
  18038618337, 18112479774, 18185729247, 18258366650, 18330391866, 18401804766, 18472605210, 18542793046, 18612368109, 18681330222,
  18749679194, 18817414821, 18884536886, 18951045156, 19016939384, 19082219307, 19146884648, 19210935112, 19274370387, 19337190144,
  19399394037, 19460981699, 19521952745, 19582306770, 19642043349, 19701162034, 19759662355, 19817543820, 19874805911, 19931448084,
  19987469771, 20042870374, 20097649267, 20151805793, 20205339265, 20258248962, 20310534128, 20362193970, 20413227655, 20463634309,
  20513413015, 20562562809, 20611082675, 20658971546, 20706228294, 20752851731, 20798840598, 20844193561, 20888909202, 20932986007,
  20976422355, 21019216493, 21061369917, 21102884105, 21143760877, 21184002204, 21223609489, 21262584116, 21300927426, 21338640766,
  21375725464, 21412182830, 21448014153, 21483220679, 21517803661, 21551764333, 21585103909, 21617823585, 21649924512, 21681407795,
  21712274573, 21742526020, 21772163184, 21801187064, 21829598753, 21857399294, 21884589742, 21911171271, 21937144838, 21962511354,
  21987271737, 22011426945, 22034977858, 22057925336, 22080270220, 22102013332, 22123155473, 22143697455, 22163640071, 22182984063,
  22201730152, 22219879072, 22237431535, 22254388297, 22270750030, 22286517291, 22301690679, 22316270773, 22330258684, 22343654488,
  22356458736, 22368671955, 22380294653, 22391327316, 22401770410, 22411624377, 22420889639, 22429566562, 22437655523, 22445156879,
  22452070965, 22458398091, 22464138547, 22469292563, 22473860383, 22477842227, 22481238293, 22484048755, 22486273724, 22487913327,
  22488967666, 22489436820, 22489320841, 22488619757, 22487333572, 22485462264, 22483005743, 22479963936, 22476336743, 22472124038,
  22467325667, 22461941449, 22455971692, 22449417104, 22442277323, 22434552045, 22426240848, 22417343281, 22407858952, 22397787349,
  22387127928, 22375880672, 22364044969, 22351620174, 22338605609, 22325000563, 22310804290, 22296016008, 22280635001, 22264660415,
  22248091360, 22230926906, 22213166193, 22194808213, 22175851919, 22156296332, 22136140322, 22115383054, 22094023422, 22072060160,
  22049491957, 22026317456, 22002535250, 21978144007, 21953142220, 21927528331, 21901300729, 21874457748, 21846997799, 21818919101,
  21790219815, 21760898040, 21730952014, 21700379815, 21669179146, 21637347963, 21604884077, 21571785095, 21538048789, 21503672590,
  21468654153, 21432990709, 21396679629, 21359718131, 21322103326, 21283832248, 21244901807, 21205308779, 21165049848, 21124121580,
  21082520415, 21040242675, 20997284512, 20953642079, 20909311223, 20864287630, 20818566813, 20772144100, 20725014623, 20677173306,
  20628614848, 20579333710, 20529324095, 20478579996, 20427095018, 20374862439, 20321875180, 20268125772, 20213606312, 20158308423,
  20102223195, 20045341147, 19987652080, 19929145023, 19869808110, 19809628425, 19748591810, 19686682580, 19623883169, 19560173599,
  19495529824, 19430498248, 19365077131, 19299326312, 19233273037, 19166822884, 19099974051, 19032720450, 18965064505, 18897004357,
  18828538125, 18759663910, 18690375403, 18620675056, 18550560909, 18480030979, 18409083265, 18337711222, 18265908220, 18193681301,
  18121037592, 18047956482, 17974431112, 17900478029, 17826090342, 17751270589, 17676040461, 17600364182, 17524234608, 17447654231,
  17370630478, 17293151144, 17215213799, 17136815975, 17057955194, 16978628936, 16898839755, 16818585103, 16737857226, 16656653468,
  16574976417, 16492823384, 16410202290, 16327099752, 16243496784, 16159401324, 16074810489, 15989814971, 15904240467, 15818167261,
  15731592337, 15644512640, 15556925071, 15468826489, 15380213709, 15291083502, 15201426689, 15111245855, 15020537628, 14929298587,
  14837525261, 14745214128, 14652355421, 14558951709, 14464999307, 14370494486, 14275433434, 14179805824, 14083614212, 13986854630,
  13889523017, 13791615261, 13693127183, 13594054534, 13494392994, 13394131243, 13293271751, 13191809974, 13089741288, 12987060988,
  12883764287, 12779934086, 12675638758, 12570696958, 12465118294, 12358882480, 12251984010, 12144432665, 12036207351, 11927302268,
  11817806526, 11707618926, 11596733280, 11485143305, 11372842556, 11259824470, 11146082361, 11031626520, 10916432775, 10800493997,
  10683802861, 10566369913, 10448169464, 10329193714, 10209453361, 10088921458, 9967647188, 9845583680, 9722702669, 9598995137,
  9474451795, 9349063135, 9222840254, 9095752228, 8967788762, 8838939301, 8709192950, 8578561006, 8447009439, 8314526377,
  8181099615, 8046750877, 7911450994, 7775134565, 7637842118, 7499547160, 7360212554, 7219864137, 7078441724, 6935980715,
  6792406689, 6647740818, 6501954283, 6355026229, 6206940715, 6057673433, 5907198870, 5755498090, 5602547418, 5448322311,
  5292798999, 5135945121, 4977756588, 4818178012, 4657177504, 4494721438, 4330774010, 4165296946, 3998250382, 3829590670,
  3659272282, 3487245766, 3313469551, 3137871632, 2960390052, 2780957605, 2599500564, 2415938003, 2230181221, 2042131331,
  1851682382, 1658702803, 1463051031, 1264564196, 1063051690, 858289559, 650003995, 437859637, 221428857, 0]

private def c171_out : List Nat :=
[0, 162093308, 323590717, 484492193, 644797697, 804507189, 963620626, 1122137961, 1280059144, 1437384122,
  1594112838, 1750245232, 1905781240, 2060720794, 2215063821, 2368810245, 2521959985, 2674512955, 2826469064, 2977828216,
  3128590309, 3278755236, 3428322883, 3577293131, 3725665852, 3873440913, 4020618172, 4167197480, 4313178678, 4458561599,
  4603346084, 4747531984, 4891119158, 5034107476, 5176496820, 5318287080, 5459478155, 5600069951, 5740062382, 5879455369,
  6018248842, 6156442737, 6294036998, 6431031576, 6567426428, 6703221519, 6838416820, 6973012308, 7107007967, 7240403786,
  7373199762, 7505395896, 7636992195, 7767988672, 7898385345, 8028182238, 8157379380, 8285976807, 8413974558, 8541372678,
  8668171215, 8794370222, 8919969757, 9044969882, 9169370662, 9293172167, 9416374470, 9538977647, 9660981779, 9782386950,
  9903193247, 10023400759, 10143009581, 10262019808, 10380431540, 10498244877, 10615459923, 10732076787, 10848095578, 10963516406,
  11078339383, 11192564624, 11306192244, 11419222362, 11531655096, 11643490567, 11754728897, 11865370208, 11975414623, 12084862267,
  12193713265, 12301967743, 12409625826, 12516687641, 12623153314, 12729022971, 12834296738, 12938974741, 13043057105, 13146543956,
  13249435417, 13351731611, 13453432661, 13554538689, 13655049814, 13754966156, 13854287831, 13953014955, 14051147641, 14148686001,
  14245630145, 14341980184, 14437736231, 14532898397, 14627466789, 14721441512, 14814822666, 14907610349, 14999804655, 15091405674,
  15182413494, 15272828199, 15362649869, 15451878579, 15540514399, 15628557394, 15716007624, 15802865144, 15889130003, 15974802244,
  16059881905, 16144369018, 16228263609, 16311565697, 16394275295, 16476392409, 16557917039, 16638849180, 16719188818, 16798935932,
  16878090492, 16956652461, 17034621793, 17111998434, 17188782320, 17264973379, 17340571528, 17415576676, 17489988722, 17563807554,
  17637033049, 17709665075, 17781703490, 17853148137, 17923998850, 17994255449, 18063917742, 18132985525, 18201458580, 18269336675,
  18336619565, 18403306990, 18469398674, 18534894327, 18599793643, 18664096299, 18727801955, 18790910254, 18853420821, 18915333260,
  18976647159, 19037362083, 19097477579, 19156993170, 19215908359, 19274222624, 19331935418, 19389046171, 19445554284, 19501459132,
  19556760060, 19611456385, 19665547390, 19719032327, 19771910412, 19824180825, 19875842706, 19926895154, 19977337225, 20027167928,
  20076386222, 20124991014, 20172981152, 20220355422, 20267112542, 20313251154, 20358769817, 20403666996, 20447941049, 20491590203,
  20534615855, 20577019384, 20618802149, 20659965852, 20700512345, 20740442917, 20779758838, 20818461335, 20856551643, 20894030978,
  20930900538, 20967161503, 21002815009, 21037862201, 21072304204, 21106142126, 21139377056, 21172010039, 21204042076, 21235474201,
  21266307485, 21296542872, 21326181261, 21355223642, 21383670959, 21411524165, 21438784334, 21465452325, 21491528951, 21517015033,
  21541911432, 21566218933, 21589938300, 21613070281, 21635615603, 21657574974, 21678949114, 21699738724, 21719944454, 21739566936,
  21758606813, 21777064708, 21794941288, 21812237137, 21828952724, 21845088562, 21860645145, 21875623494, 21890023605, 21903845942,
  21917090951, 21929759055, 21941850659, 21953366145, 21964305875, 21974670191, 21984459378, 21993673735, 22002313539, 22010379046,
  22017870490, 22024788083, 22031131979, 22036902345, 22042099327, 22046723047, 22050773605, 22054251040, 22057155405, 22059486730,
  22061245020, 22062430258, 22063042401, 22063081382, 22062547108, 22061439423, 22059758184, 22057503223, 22054674345, 22051271331,
  22047293933, 22042742390, 22037617340, 22031918356, 22025645071, 22018796999, 22011373627, 22003374501, 21994799047, 21985646660,
  21975917259, 21965610173, 21954724699, 21943260099, 21931215604, 21918590410, 21905383679, 21891594638, 21877222376, 21862265948,
  21846724370, 21830596726, 21813881955, 21796578956, 21778686698, 21760203998, 21741129968, 21721463450, 21701203128, 21680347642,
  21658895584, 21636845499, 21614196006, 21590945552, 21567092531, 21542635285, 21517572103, 21491901350, 21465621201, 21438729772,
  21411225119, 21383105437, 21354368760, 21325012751, 21295035325, 21264434253, 21233207102, 21201351605, 21168865156, 21135745370,
  21101989443, 21067594710, 21032558352, 20996877447, 20960548995, 20923569872, 20885936823, 20847646501, 20808695440, 20769080052,
  20728796629, 20687841298, 20646210182, 20603899105, 20560903728, 20517219540, 20472841848, 20427765762, 20381986188, 20335497807,
  20288295064, 20240372147, 20191723036, 20142341324, 20092220280, 20041352818, 19989731465, 19937348315, 19884194992, 19830262590,
  19775541636, 19720021942, 19663692552, 19606541622, 19548556262, 19489722348, 19430024237, 19369444418, 19307962979, 19245555965,
  19182762882, 19119581998, 19056011573, 18992111446, 18927908863, 18863309402, 18798311261, 18732908352, 18667103099, 18600893643,
  18534278103, 18467254580, 18399816765, 18331967110, 18263703655, 18195024417, 18125927395, 18056406044, 17986453733, 17916077506,
  17845284489, 17774054071, 17702379393, 17630277002, 17557740007, 17484770946, 17411391510, 17337565923, 17263287041, 17188557356,
  17113384295, 17037755653, 16961669000, 16885121868, 16808111779, 16730636213, 16652697724, 16574293764, 16495416579, 16416063513,
  16336237154, 16255934813, 16175164411, 16093912565, 16012160289, 15929915521, 15847175378, 15764030552, 15680306740, 15596084226,
  15511359994, 15426130989, 15340394112, 15254146222, 15167384134, 15080104619, 14992298498, 14903968356, 14815110820, 14725722471,
  14635799837, 14545339395, 14454331380, 14362778360, 14270676650, 14178022521, 14084812161, 13991035243, 13896694323, 13801785433,
  13706304512, 13610247448, 13513610061, 13416388104, 13318577256, 13220166197, 13121157397, 13021546312, 12921328318, 12820498710,
  12719052701, 12617073192, 12514628556, 12411537448, 12307809476, 12203424354, 12098376576, 11992675923, 11886301301, 11779246910,
  11671601860, 11563264952, 11454229998, 11344490715, 11234040658, 11122873264, 11010981847, 10898376698, 10785033645, 10670945559,
  10556105115, 10440522859, 10324173102, 10207048044, 10089158383, 9970477172, 9851053594, 9730840778, 9609810459, 9487953619,
  9365260969, 9241723001, 9117350812, 8992113477, 8866000703, 8739001934, 8611106275, 8482325023, 8352624148, 8221991778,
  8090415708, 7957917662, 7824468471, 7690002734, 7554560979, 7418116713, 7280632799, 7142135074, 7002563353, 6861953036,
  6720229702, 6577414523, 6433478680, 6288401318, 6142166496, 5994749906, 5846126035, 5696275947, 5545175967, 5392801552,
  5239128932, 5084125746, 4927787905, 4770060021, 4610910205, 4450304831, 4288208095, 4124581723, 3959385851, 3792576831,
  3624109135, 3453933311, 3282007788, 3108260561, 2932629673, 2755047918, 2575441568, 2393729699, 2209823609, 2023624411,
  1835026154, 1643897267, 1450096187, 1253460044, 1053798230, 850886791, 644451919, 434158253, 219578165, 0]

private def c172_m0 : List Nat :=
[0, 160809318, 321027719, 480655173, 639691647, 798137103, 955991501, 1113254797, 1269926944, 1426007890,
  1581497580, 1736395954, 1890702948, 2044418492, 2197542513, 2350074933, 2502015667, 2653364626, 2804121714, 2954286829,
  3103859864, 3252840703, 3401229225, 3549025300, 3696228790, 3842839548, 3988857419, 4134282255, 4279113918, 4423352278,
  4566997214, 4710048614, 4852506379, 4994370416, 5135640641, 5276316976, 5416399352, 5555887706, 5694781983, 5833082134,
  5970788117, 6107899897, 6244417445, 6380340738, 6515669761, 6650404503, 6784544959, 6918091131, 7051043026, 7183400657,
  7315164040, 7446333199, 7576908161, 7706888960, 7836275634, 7965068226, 8093266785, 8220871362, 8347882014, 8474298801,
  8600121788, 8725351043, 8849986637, 8974028646, 9097477149, 9220332228, 9342593968, 9464262458, 9585337788, 9705820054,
  9825709352, 9945005783, 10063709448, 10181820452, 10299338901, 10416264906, 10532598578, 10648340029, 10763489374, 10878046728,
  10992012209, 11105385935, 11218168027, 11330358605, 11441957791, 11552965708, 11663382479, 11773208229, 11882443082, 11991087163,
  12099140596, 12206603507, 12313476021, 12419758262, 12525450355, 12630552424, 12735064592, 12838986982, 12942319716, 13045062914,
  13147216696, 13248781181, 13349756485, 13450142725, 13549940014, 13649148464, 13747768185, 13845799285, 13943241870, 14040096047,
  14136361925, 14232039610, 14327129205, 14421630811, 14515544523, 14608870434, 14701608633, 14793759205, 14885322233, 14976297797,
  15066685971, 15156486824, 15245700421, 15334326822, 15422366081, 15509818247, 15596683363, 15682961468, 15768652593, 15853756764,
  15938274001, 16022204317, 16105547719, 16188304207, 16270473776, 16352056414, 16433052101, 16513460809, 16593282503, 16672517138,
  16751164663, 16829225018, 16906698132, 16983583927, 17059882314, 17135593195, 17210716463, 17285252000, 17359199677, 17432559356,
  17505330887, 17577514109, 17649108848, 17720114919, 17790532124, 17860360253, 17929599081, 17998248372, 18066307874, 18133777321,
  18200656432, 18266944911, 18332642447, 18397748711, 18462263358, 18526186025, 18589516332, 18652253879, 18714398248, 18775949001,
  18836905679, 18897267801, 18957034865, 19016206346, 19074781693, 19132760331, 19190141659, 19246925048, 19303109841, 19358695350,
  19413680858, 19468065613, 19521848830, 19575029686, 19627607321, 19679580833, 19730949277, 19781711662, 19831866948, 19881414042,
  19930351794, 19978678992, 20026394356, 20073496533, 20119984085, 20165855483, 20211109091, 20255743144, 20299759009, 20343158036,
  20385941557, 20428110885, 20469667674, 20510613727, 20550950288, 20590678582, 20629799792, 20668315108, 20706225704, 20743532734,
  20780237335, 20816340601, 20851843633, 20886747516, 20921053316, 20954762081, 20987874815, 21020392477, 21052316063, 21083646604,
  21114385004, 21144532123, 21174088913, 21203056278, 21231435134, 21259226516, 21286431246, 21313050099, 21339083860, 21364533354,
  21389399328, 21413682512, 21437383618, 21460503338, 21483042345, 21505001325, 21526380944, 21547181818, 21567404546, 21587049738,
  21606117983, 21624609915, 21642526086, 21659866933, 21676632938, 21692824563, 21708442795, 21723487601, 21737959415, 21751858652,
  21765185706, 21777940951, 21790124741, 21801737408, 21812779265, 21823250568, 21833151588, 21842482575, 21851243756, 21859435338,
  21867057506, 21874110387, 21880594122, 21886508830, 21891854608, 21896631529, 21900839607, 21904478869, 21907549321, 21910050944,
  21911983696, 21913347510, 21914142295, 21914367935, 21914024250, 21913111075, 21911628219, 21909575465, 21906952572, 21903759270,
  21899995773, 21895662693, 21890759582, 21885286052, 21879241599, 21872625690, 21865437851, 21857677488, 21849343979, 21840437221,
  21830956525, 21820901169, 21810270400, 21799063430, 21787279439, 21774917572, 21761977039, 21748456915, 21734356238, 21719674008,
  21704409294, 21688561021, 21672128073, 21655109405, 21637503820, 21619310414, 21600528016, 21581155297, 21561190884, 21540633358,
  21519481253, 21497733175, 21475387560, 21452442791, 21428897201, 21404749069, 21379996749, 21354638407, 21328672151, 21302096029,
  21274908226, 21247106768, 21218689313, 21189653768, 21159997897, 21129719263, 21098815593, 21067284276, 21035122923, 21002328726,
  20968899016, 20934830972, 20900121670, 20864768107, 20828767159, 20792115571, 20754809996, 20716846970, 20678222906, 20638934099,
  20598976678, 20558346771, 20517040206, 20475052650, 20432379599, 20389016369, 20344958078, 20300199643, 20254735756, 20208560875,
  20161669202, 20114054732, 20065711076, 20016631522, 19966809007, 19916236079, 19864904859, 19812806999, 19759933624, 19706275295,
  19651821863, 19596562414, 19540485152, 19483577240, 19425824614, 19367211701, 19307721067, 19247332894, 19186023342, 19124329426,
  19062249440, 18999781653, 18936924325, 18873737295, 18810247809, 18746361446, 18682076403, 18617386591, 18552294435, 18486798076,
  18420895634, 18354585208, 18287860491, 18220723934, 18153173576, 18085207436, 18016823512, 17948015258, 17878776045, 17809112915,
  17739032995, 17668515674, 17597554093, 17526164799, 17454340901, 17382084938, 17309418599, 17236306109, 17162740324, 17088723736,
  17014263772, 16939348227, 16863974671, 16788140636, 16711843644, 16635081175, 16557855784, 16480164921, 16402000833, 16323360864,
  16244247602, 16164658358, 16084601053, 16004062305, 15923023126, 15841491455, 15759464409, 15677032681, 15594021967, 15510512550,
  15426501415, 15341985507, 15256961727, 15171426934, 15085377943, 14998811525, 14911718501, 14824101456, 14735957018, 14647281766,
  14558072230, 14468324886, 14378029968, 14287190046, 14195801434, 14103860403, 14011363140, 13918299320, 13824671498, 13730475705,
  13635707881, 13540363914, 13444439625, 13347930765, 13250833014, 13153135053, 13054839350, 12955941362, 12856436465, 12756319954,
  12655587042, 12554320630, 12452589091, 12350211081, 12247196206, 12143524181, 12039189500, 11934201945, 11828540420, 11722199126,
  11615267173, 11507643362, 11399321505, 11290295319, 11180558359, 11070104062, 10958925743, 10847033691, 10734403736, 10621028747,
  10506901400, 10392032241, 10276395581, 10159983620, 10042807057, 9924838944, 9806128463, 9686628745, 9566311523, 9445167780,
  9323188227, 9200363356, 9076704264, 8952180027, 8826780350, 8700494678, 8573312117, 8445243963, 8316256186, 8186336914,
  8055473941, 7923688992, 7790952898, 7657200258, 7522471600, 7386740431, 7249969614, 7112184986, 6973326363, 6833429144,
  6692418907, 6550316826, 6407094080, 6262729816, 6117208091, 5970504598, 5822593824, 5673456833, 5523069950, 5371408633,
  5218449110, 5064159021, 4908534277, 4751519491, 4593082772, 4433190496, 4271806857, 4108893583, 3944410808, 3778314885,
  3610560286, 3441097560, 3269885134, 3096851004, 2921933214, 2745064556, 2566171304, 2385172532, 2201979539, 2016493438,
  1828608279, 1638192489, 1445104506, 1249181461, 1050232744, 848034403, 642312628, 432732059, 218865068, 0]

private def c172_out : List Nat :=
[0, 160808211, 321025509, 480651865, 639687245, 798131612, 955984925, 1113247141, 1269918213, 1425998089,
  1581486713, 1736384026, 1890689963, 2044404456, 2197527431, 2350058809, 2501998506, 2653346432, 2804102493, 2954266586,
  3103838603, 3252818430, 3401205945, 3549001017, 3696203509, 3842813275, 3988830158, 4134254012, 4279084698, 4423322086,
  4566966055, 4710016493, 4852473301, 4994336386, 5135605664, 5276281058, 5416362498, 5555849921, 5694743272, 5833042502,
  5970747570, 6107858440, 6244375083, 6380297477, 6515625606, 6650359459, 6784499032, 6918044326, 7050995349, 7183352112,
  7315114633, 7446282935, 7576857046, 7706836999, 7836222833, 7965014591, 8093212321, 8220816074, 8347825908, 8474241882,
  8600064062, 8725292515, 8849927313, 8973968531, 9097416248, 9220270547, 9342531512, 9464199232, 9585273799, 9705755306,
  9825643851, 9944939535, 10063642459, 10181752727, 10299270445, 10416195725, 10532528678, 10648269415, 10763418052, 10877974703,
  10991939487, 11105312522, 11218093927, 11330283824, 11441882335, 11552889583, 11663305691, 11773130783, 11882364983, 11991008417,
  12099061209, 12206523484, 12313395367, 12419676984, 12525368458, 12630469913, 12734981473, 12838903260, 12942235397, 13044978004,
  13147131200, 13248695104, 13349669834, 13450055504, 13549852229, 13649060121, 13747679289, 13845709842, 13943151886, 14040005527,
  14136270874, 14231948034, 14327037110, 14421538202, 14515451406, 14608776815, 14701514517, 14793664597, 14885227139, 14976202222,
  15066589920, 15156390303, 15245603436, 15334229378, 15422268183, 15509719901, 15596584575, 15682862243, 15768552936, 15853656681,
  15938173497, 16022103398, 16105446390, 16188202474, 16270371644, 16351953888, 16432949187, 16513357512, 16593178828, 16672413092,
  16751060251, 16829120244, 16906593002, 16983478446, 17059776488, 17135487030, 17210609964, 17285145172, 17359092525, 17432451885,
  17505223103, 17577406017, 17649000454, 17720006228, 17790423141, 17860250983, 17929489530, 17998138545, 18066197776, 18133666957,
  18200545808, 18266834032, 18332531317, 18397637336, 18462151743, 18526074176, 18589404254, 18652141577, 18714285727, 18775836266,
  18836792735, 18897154654, 18956921520, 19016092807, 19074667966, 19132646421, 19190027571, 19246810787, 19302995412, 19358580758,
  19413566108, 19467950710, 19521733779, 19574914492, 19627491989, 19679465368, 19730833684, 19781595946, 19831751114, 19881298095,
  19930235739, 19978562834, 20026278100, 20073380183, 20119867647, 20165738961, 20210992490, 20255626469, 20299642265, 20343041228,
  20385824689, 20427993962, 20469550701, 20510496709, 20550833229, 20590561487, 20629682665, 20668197954, 20706108527, 20743415539,
  20780120126, 20816223383, 20851726411, 20886630294, 20920936098, 20954644871, 20987757618, 21020275298, 21052198906, 21083529473,
  21114267903, 21144415057, 21173971885, 21202939293, 21231318196, 21259109629, 21286314414, 21312933326, 21338967151, 21364416712,
  21389282757, 21413566017, 21437267202, 21460387005, 21482926100, 21504885171, 21526264885, 21547065858, 21567288689, 21586933987,
  21606002342, 21624494388, 21642410676, 21659751644, 21676517774, 21692709528, 21708327892, 21723372834, 21737844788, 21751744168,
  21765071369, 21777826765, 21790010709, 21801623534, 21812665552, 21823137020, 21833038208, 21842369366, 21851130722, 21859322482,
  21866944832, 21873997898, 21880481821, 21886396720, 21891742692, 21896519811, 21900728090, 21904367557, 21907438217, 21909940051,
  21911873016, 21913237046, 21914032051, 21914257914, 21913914455, 21913001509, 21911518885, 21909466367, 21906843712, 21903650651,
  21899887399, 21895554566, 21890651706, 21885178430, 21879134233, 21872518583, 21865331006, 21857570908, 21849237666, 21840331179,
  21830850756, 21820795676, 21810165186, 21798958498, 21787174791, 21774813211, 21761872968, 21748353137, 21734252755, 21719570824,
  21704306411, 21688458441, 21672025800, 21655007441, 21637402167, 21619209075, 21600426993, 21581054593, 21561090502, 21540533301,
  21519381523, 21497633774, 21475288490, 21452344056, 21428798803, 21404651010, 21379899032, 21354541034, 21328575124, 21301999350,
  21274811898, 21247010793, 21218593694, 21189558507, 21159902997, 21129624726, 21098721421, 21067190471, 21035029487, 21002235661,
  20968806325, 20934738658, 20900029734, 20864676552, 20828675987, 20792024784, 20754719596, 20716756959, 20678133286, 20638844872,
  20598887847, 20558258337, 20516952171, 20474965016, 20432292369, 20388929545, 20344871662, 20300113637, 20254650162, 20208475695,
  20161584438, 20113970386, 20065627150, 20016548018, 19966725927, 19916153424, 19864822632, 19812725202, 19759852259, 19706194364,
  19651741367, 19596482355, 19540405532, 19483498061, 19425745878, 19367133409, 19307643222, 19247255498, 19185946396, 19124252930,
  19062173394, 18999706057, 18936849179, 18873662599, 18810173563, 18746287650, 18682003056, 18617313694, 18552221988, 18486726079,
  18420824087, 18354514111, 18287789844, 18220653737, 18153103829, 18085138139, 18016754665, 17947946861, 17878708098, 17809045418,
  17738965948, 17668449077, 17597487946, 17526099102, 17454275654, 17382020141, 17309354252, 17236242212, 17162676877, 17088660739,
  17014201225, 16939286130, 16863913024, 16788079439, 16711782897, 16635020878, 16557795937, 16480105524, 16401941886, 16323302367,
  16244189555, 16164600761, 16084543906, 16004005607, 15922966878, 15841435657, 15759409061, 15676977783, 15593967519, 15510458552,
  15426447867, 15341932409, 15256909079, 15171374736, 15085326195, 14998760227, 14911667653, 14824051058, 14735907070, 14647232268,
  14558023182, 14468276288, 14377981820, 14287142348, 14195754186, 14103813605, 14011316792, 13918253422, 13824626050, 13730430707,
  13635663333, 13540319816, 13444395977, 13347887567, 13250790266, 13153092755, 13054797502, 12955899964, 12856395517, 12756279456,
  12655546994, 12554281032, 12452549943, 12350172383, 12247157958, 12143486383, 12039152152, 11934165047, 11828503972, 11722163128,
  11615231625, 11507608264, 11399286857, 11290261121, 11180524611, 11070070764, 10958892895, 10847001293, 10734371788, 10620997249,
  10506870352, 10392001643, 10276365433, 10159953922, 10042777809, 9924810146, 9806100115, 9686600847, 9566284075, 9445140782,
  9323161679, 9200337258, 9076678616, 8952154829, 8826755602, 8700470380, 8573288269, 8445220564, 8316233237, 8186314415,
  8055451892, 7923667393, 7790931749, 7657179559, 7522451351, 7386720632, 7249950265, 7112166087, 6973307914, 6833411145,
  6692401358, 6550299727, 6407077431, 6262713617, 6117192342, 5970489299, 5822578975, 5673442434, 5523056001, 5371395134,
  5218436061, 5064146422, 4908522128, 4751507792, 4593071523, 4433179697, 4271796508, 4108883684, 3944401359, 3778305886,
  3610551737, 3441089461, 3269877485, 3096843805, 2921926465, 2745058257, 2566165455, 2385167133, 2201974590, 2016488939,
  1828604230, 1638188890, 1445101357, 1249178761, 1050230494, 848032603, 642311278, 432731159, 218864618, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 539 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 409 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 96350358 97097260 1000000 tailC_130_1024 409 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 266524247191 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    266524247191 * 746902 ^ 80 ≤ 20 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 20 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 539, (runPrimalTours 539 130 1024 80 (gsInitList180 539)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 539) (b := 130) (epsP := 1024) (s_sub_b := 409) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 96350358) (bp := 97097260) (p := 746902) (q := 1000000)
    (D := 1000000000) (A := 266524247191) (B := 20) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 539 169 44000 2 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 370) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 539 170 44000 3 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 369) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 539 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 368) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 539 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 367) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 539 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 367) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 539 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 539 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 539 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 539 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 539 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 539 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 539 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 539 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 160808202 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 539 W14_D_FIN W14_EPS_172 (runCone 539 w14OuterCone c172_out) = 160808202 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 160808202 D24 (1205976 * 1205976) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 539 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 539 539 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 539 539 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 539, (gsSchedUQ24_180 539 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 539 w14OuterStages = (runPrimalTours 539 172 W14_EPS_172 23 (runPrimalTours 539 171 W14_EPS_172 4 (runPrimalTours 539 170 W14_EPS_172 3 (runPrimalTours 539 169 W14_EPS_172 2 (runPrimalTours 539 130 W14_EPS_PRE 80 (gsInitList180 539)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 539 w14OuterStages = (runPrimalTours 539 172 44000 23 (runPrimalTours 539 171 44000 4 (runPrimalTours 539 170 44000 3 (runPrimalTours 539 169 44000 2 (runPrimalTours 539 130 1024 80 (gsInitList180 539)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 539, (runPrimalTours 539 169 44000 2 (runPrimalTours 539 130 1024 80 (gsInitList180 539))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h_stage0_le r hr
  have h2 : ∀ r ≤ 539, (runPrimalTours 539 170 44000 3 (runPrimalTours 539 169 44000 2 (runPrimalTours 539 130 1024 80 (gsInitList180 539)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  have h3 : ∀ r ≤ 539, (runPrimalTours 539 171 44000 4 (runPrimalTours 539 170 44000 3 (runPrimalTours 539 169 44000 2 (runPrimalTours 539 130 1024 80 (gsInitList180 539))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 539 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 539) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 539) (le_refl 539)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 539) (le_refl 539)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 160808202 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 539 W14_D_FIN W14_EPS_172
            (runCone 539 w14OuterCone (gsSchedUQ24_180 539 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 539 W14_D_FIN W14_EPS_172 (runCone 539 w14OuterCone c172_out) := hmono_n
      _ = 160808202 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((160808202 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1205976 * 1205976 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
