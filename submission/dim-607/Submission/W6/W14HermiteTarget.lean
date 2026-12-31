import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 607` Hermite Multiplier (`gamma = 2182319 / 10000 = 218.231900`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x8 -> 171x2 -> 172x19` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `180709123` (`gamma_exact = 218.230434 <= 218.231900`).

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
def W14_GAMMA_NUM : Nat := 2182319
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 170 8 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 19 W14_EPS_172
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
[0, 1530688128, 3056324480, 4576909056, 6092441856, 7602922880, 9108352128, 10608729600, 12104055296, 13594329216,
  15079551360, 16559721728, 18034840320, 19504907136, 20969922176, 22429885440, 23884796928, 25334656640, 26779464576, 28219220736,
  29653925120, 31083577728, 32508178560, 33927727616, 35342224896, 36751670400, 38156064128, 39555406080, 40949696256, 42338934656,
  43723121280, 45102256128, 46476339200, 47845370496, 49209350016, 50568277760, 51922153728, 53270977920, 54614750336, 55953470976,
  57287139840, 58615756928, 59939322240, 61257835776, 62571297536, 63879707520, 65183065728, 66481372160, 67774626816, 69062829696,
  70345980800, 71624080128, 72897127680, 74165123456, 75428067456, 76685959680, 77938800128, 79186588800, 80429325696, 81667010816,
  82899644160, 84127225728, 85349755520, 86567233536, 87779659776, 88987034240, 90189356928, 91386627840, 92578846976, 93766014336,
  94948129920, 96125193728, 97297205760, 98464166016, 99626074496, 100782931200, 101934736128, 103081489280, 104223190656, 105359840256,
  106491438080, 107617984128, 108739478400, 109855920896, 110967311616, 112073650560, 113174937728, 114271173120, 115362356736, 116448488576,
  117529568640, 118605596928, 119676573440, 120742498176, 121803371136, 122859192320, 123909961728, 124955679360, 125996345216, 127031959296,
  128062521600, 129088032128, 130108490880, 131123897856, 132134253056, 133139556480, 134139808128, 135135008000, 136125156096, 137110252416,
  138090296960, 139065289728, 140035230720, 141000119936, 141959957376, 142914743040, 143864476928, 144809159040, 145748789376, 146683367936,
  147612894720, 148537369728, 149456792960, 150371164416, 151280484096, 152184752000, 153083968128, 153978132480, 154867245056, 155751305856,
  156630314880, 157504272128, 158373177600, 159237031296, 160095833216, 160949583360, 161798281728, 162641928320, 163480523136, 164314066176,
  165142557440, 165965996928, 166784384640, 167597720576, 168406004736, 169209237120, 170007417728, 170800546560, 171588623616, 172371648896,
  173149622400, 173922544128, 174690414080, 175453232256, 176210998656, 176963713280, 177711376128, 178453987200, 179191546496, 179924054016,
  180651509760, 181373913728, 182091265920, 182803566336, 183510814976, 184213011840, 184910156928, 185602250240, 186289291776, 186971281536,
  187648219520, 188320105728, 188986940160, 189648722816, 190305453696, 190957132800, 191603760128, 192245335680, 192881859456, 193513331456,
  194139751680, 194761120128, 195377436800, 195988701696, 196594914816, 197196076160, 197792185728, 198383243520, 198969249536, 199550203776,
  200126106240, 200696956928, 201262755840, 201823502976, 202379198336, 202929841920, 203475433728, 204015973760, 204551462016, 205081898496,
  205607283200, 206127616128, 206642897280, 207153126656, 207658304256, 208158430080, 208653504128, 209143526400, 209628496896, 210108415616,
  210583282560, 211053097728, 211517861120, 211977572736, 212432232576, 212881840640, 213326396928, 213765901440, 214200354176, 214629755136,
  215054104320, 215473401728, 215887647360, 216296841216, 216700983296, 217100073600, 217494112128, 217883098880, 218267033856, 218645917056,
  219019748480, 219388528128, 219752256000, 220110932096, 220464556416, 220813128960, 221156649728, 221495118720, 221828535936, 222156901376,
  222480215040, 222798476928, 223111687040, 223419845376, 223722951936, 224021006720, 224314009728, 224601960960, 224884860416, 225162708096,
  225435504000, 225703248128, 225965940480, 226223581056, 226476169856, 226723706880, 226966192128, 227203625600, 227436007296, 227663337216,
  227885615360, 228102841728, 228315016320, 228522139136, 228724210176, 228921229440, 229113196928, 229300112640, 229481976576, 229658788736,
  229830549120, 229997257728, 230158914560, 230315519616, 230467072896, 230613574400, 230755024128, 230891422080, 231022768256, 231149062656,
  231270305280, 231386496128, 231497635200, 231603722496, 231704758016, 231800741760, 231891673728, 231977553920, 232058382336, 232134158976,
  232204883840, 232270556928, 232331178240, 232386747776, 232437265536, 232482731520, 232523145728, 232558508160, 232588818816, 232614077696,
  232634284800, 232649440128, 232659543680, 232664595456, 232664595456, 232659543680, 232649440128, 232634284800, 232614077696, 232588818816,
  232558508160, 232523145728, 232482731520, 232437265536, 232386747776, 232331178240, 232270556928, 232204883840, 232134158976, 232058382336,
  231977553920, 231891673728, 231800741760, 231704758016, 231603722496, 231497635200, 231386496128, 231270305280, 231149062656, 231022768256,
  230891422080, 230755024128, 230613574400, 230467072896, 230315519616, 230158914560, 229997257728, 229830549120, 229658788736, 229481976576,
  229300112640, 229113196928, 228921229440, 228724210176, 228522139136, 228315016320, 228102841728, 227885615360, 227663337216, 227436007296,
  227203625600, 226966192128, 226723706880, 226476169856, 226223581056, 225965940480, 225703248128, 225435504000, 225162708096, 224884860416,
  224601960960, 224314009728, 224021006720, 223722951936, 223419845376, 223111687040, 222798476928, 222480215040, 222156901376, 221828535936,
  221495118720, 221156649728, 220813128960, 220464556416, 220110932096, 219752256000, 219388528128, 219019748480, 218645917056, 218267033856,
  217883098880, 217494112128, 217100073600, 216700983296, 216296841216, 215887647360, 215473401728, 215054104320, 214629755136, 214200354176,
  213765901440, 213326396928, 212881840640, 212432232576, 211977572736, 211517861120, 211053097728, 210583282560, 210108415616, 209628496896,
  209143526400, 208653504128, 208158430080, 207658304256, 207153126656, 206642897280, 206127616128, 205607283200, 205081898496, 204551462016,
  204015973760, 203475433728, 202929841920, 202379198336, 201823502976, 201262755840, 200696956928, 200126106240, 199550203776, 198969249536,
  198383243520, 197792185728, 197196076160, 196594914816, 195988701696, 195377436800, 194761120128, 194139751680, 193513331456, 192881859456,
  192245335680, 191603760128, 190957132800, 190305453696, 189648722816, 188986940160, 188320105728, 187648219520, 186971281536, 186289291776,
  185602250240, 184910156928, 184213011840, 183510814976, 182803566336, 182091265920, 181373913728, 180651509760, 179924054016, 179191546496,
  178453987200, 177711376128, 176963713280, 176210998656, 175453232256, 174690414080, 173922544128, 173149622400, 172371648896, 171588623616,
  170800546560, 170007417728, 169209237120, 168406004736, 167597720576, 166784384640, 165965996928, 165142557440, 164314066176, 163480523136,
  162641928320, 161798281728, 160949583360, 160095833216, 159237031296, 158373177600, 157504272128, 156630314880, 155751305856, 154867245056,
  153978132480, 153083968128, 152184752000, 151280484096, 150371164416, 149456792960, 148537369728, 147612894720, 146683367936, 145748789376,
  144809159040, 143864476928, 142914743040, 141959957376, 141000119936, 140035230720, 139065289728, 138090296960, 137110252416, 136125156096,
  135135008000, 134139808128, 133139556480, 132134253056, 131123897856, 130108490880, 129088032128, 128062521600, 127031959296, 125996345216,
  124955679360, 123909961728, 122859192320, 121803371136, 120742498176, 119676573440, 118605596928, 117529568640, 116448488576, 115362356736,
  114271173120, 113174937728, 112073650560, 110967311616, 109855920896, 108739478400, 107617984128, 106491438080, 105359840256, 104223190656,
  103081489280, 101934736128, 100782931200, 99626074496, 98464166016, 97297205760, 96125193728, 94948129920, 93766014336, 92578846976,
  91386627840, 90189356928, 88987034240, 87779659776, 86567233536, 85349755520, 84127225728, 82899644160, 81667010816, 80429325696,
  79186588800, 77938800128, 76685959680, 75428067456, 74165123456, 72897127680, 71624080128, 70345980800, 69062829696, 67774626816,
  66481372160, 65183065728, 63879707520, 62571297536, 61257835776, 59939322240, 58615756928, 57287139840, 55953470976, 54614750336,
  53270977920, 51922153728, 50568277760, 49209350016, 47845370496, 46476339200, 45102256128, 43723121280, 42338934656, 40949696256,
  39555406080, 38156064128, 36751670400, 35342224896, 33927727616, 32508178560, 31083577728, 29653925120, 28219220736, 26779464576,
  25334656640, 23884796928, 22429885440, 20969922176, 19504907136, 18034840320, 16559721728, 15079551360, 13594329216, 12104055296,
  10608729600, 9108352128, 7602922880, 6092441856, 4576909056, 3056324480, 1530688128, 0]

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
[0, 218950676, 437181811, 654693401, 871485443, 1087557934, 1302910871, 1517544251, 1731458071, 1944652329,
  2157127022, 2368882148, 2579917704, 2790233689, 2999830100, 3208706936, 3416864195, 3624301875, 3831019975, 4037018495,
  4242297433, 4446856789, 4650696563, 4853816754, 5056217363, 5257898390, 5458859836, 5659101701, 5858623987, 6057426695,
  6255509827, 6452873385, 6649517372, 6845441789, 7040646640, 7235131928, 7428897656, 7621943827, 7814270446, 8005877517,
  8196765044, 8386933033, 8576381488, 8765110414, 8953119818, 9140409704, 9326980079, 9512830950, 9697962322, 9882374203,
  10066066599, 10249039517, 10431292965, 10612826950, 10793641480, 10973736562, 11153112205, 11331768416, 11509705203, 11686922574,
  11863420537, 12039199101, 12214258273, 12388598062, 12562218475, 12735119521, 12907301207, 13078763540, 13249506528, 13419530179,
  13588834499, 13757419494, 13925285171, 14092431536, 14258858594, 14424566350, 14589554808, 14753823972, 14917373845, 15080204430,
  15242315728, 15403707741, 15564380468, 15724333908, 15883568059, 16042082918, 16199878480, 16356954740, 16513311690, 16668949322,
  16823867626, 16978066589, 17131546198, 17284306438, 17436347292, 17587668743, 17738270772, 17888153360, 18037316487, 18185760131,
  18333484271, 18480488886, 18626773953, 18772339449, 18917185353, 19061311641, 19204718292, 19347405283, 19489372592, 19630620198,
  19771148080, 19910956217, 20050044589, 20188413177, 20326061962, 20462990926, 20599200052, 20734689325, 20869458729, 21003508250,
  21136837876, 21269447594, 21401337394, 21532507266, 21662957202, 21792687195, 21921697239, 22049987330, 22177557465, 22304407642,
  22430537861, 22555948123, 22680638430, 22804608786, 22927859197, 23050389671, 23172200215, 23293290840, 23413661558, 23533312382,
  23652243327, 23770454408, 23887945644, 24004717053, 24120768656, 24236100475, 24350712533, 24464604854, 24577777465, 24690230392,
  24801963664, 24912977311, 25023271362, 25132845850, 25241700807, 25349836266, 25457252262, 25563948831, 25669926008, 25775183830,
  25879722335, 25983541561, 26086641546, 26189022330, 26290683951, 26391626450, 26491849866, 26591354239, 26690139610, 26788206018,
  26885553502, 26982182102, 27078091857, 27173282805, 27267754984, 27361508431, 27454543183, 27546859274, 27638456739, 27729335611,
  27819495921, 27908937699, 27997660973, 28085665770, 28172952115, 28259520030, 28345369535, 28430500648, 28514913383, 28598607753,
  28681583768, 28763841433, 28845380751, 28926201720, 29006304336, 29085688590, 29164354469, 29242301954, 29319531023, 29396041649,
  29471833798, 29546907432, 29621262505, 29694898967, 29767816760, 29840015819, 29911496072, 29982257438, 30052299830, 30121623150,
  30190227293, 30258112142, 30325277571, 30391723443, 30457449609, 30522455907, 30586742163, 30650308188, 30713153779, 30775278715,
  30836682757, 30897365685, 30957327298, 31016567411, 31075085855, 31132882478, 31189957143, 31246309734, 31301940146, 31356848288,
  31411034084, 31464497472, 31517238403, 31569256842, 31620552767, 31671126168, 31720977046, 31770105416, 31818511303, 31866194742,
  31913155780, 31959394475, 32004910892, 32049705107, 32093777205, 32137127280, 32179755435, 32221661779, 32262846429, 32303309510,
  32343051154, 32382071499, 32420370690, 32457948878, 32494806218, 32530942871, 32566359003, 32601054784, 32635030389, 32668285995,
  32700821784, 32732637945, 32763734681, 32794112194, 32823770690, 32852710374, 32880931452, 32908434130, 32935218614, 32961285110,
  32986633827, 33011264973, 33035178754, 33058375373, 33080855031, 33102617926, 33123664253, 33143994202, 33163607962, 33182505715,
  33200687639, 33218153908, 33234904690, 33250940147, 33266260435, 33280865704, 33294756100, 33307931763, 33320392823, 33332139403,
  33343171616, 33353489566, 33363093349, 33371983049, 33380158741, 33387620488, 33394368341, 33400402340, 33405722513, 33410328874,
  33414221424, 33417400151, 33419865030, 33421616017, 33422653055, 33422976069, 33422584968, 33421479644, 33419659968, 33417125796,
  33413876961, 33409913277, 33405234537, 33399840512, 33393730951, 33386905578, 33379364093, 33371106170, 33362131457, 33352439574,
  33342030114, 33330902638, 33319056679, 33306491736, 33293207275, 33279202727, 33264477486, 33249030908, 33232862307, 33215970957,
  33198356086, 33180016878, 33160952467, 33141161936, 33120644314, 33099398573, 33077423623, 33054718311, 33031281415, 33007111638,
  32982207606, 32956567860, 32930190848, 32903074919, 32875218312, 32846619146, 32817275404, 32787184916, 32756345338, 32724754116,
  32692413372, 32659325274, 32625491870, 32590915047, 32555596737, 32519538836, 32482743923, 32445213216, 32406948542, 32367951690,
  32328224412, 32287768423, 32246585400, 32204676984, 32162044777, 32118690299, 32074615077, 32029820602, 31984308326, 31938079664,
  31891135993, 31843478604, 31795108798, 31746027837, 31696236945, 31645737308, 31594530023, 31542616198, 31489996903, 31436673167,
  31382645980, 31327916293, 31272485016, 31216353020, 31159521081, 31101989989, 31043760493, 30984833300, 30925209076, 30864888445,
  30803872664, 30742163505, 30679761334, 30616666586, 30552879538, 30488400421, 30423229541, 30357367039, 30290813011, 30223568236,
  30155632710, 30087006381, 30017689149, 29947680866, 29876981334, 29805590305, 29733507613, 29660732907, 29587265783, 29513105785,
  29438252542, 29362705487, 29286463998, 29209527541, 29131895377, 29053567153, 28974542158, 28894819468, 28814398097, 28733276996,
  28651455051, 28568931242, 28485704318, 28401772960, 28317135777, 28231791305, 28145738180, 28058974784, 27971499423, 27883310320,
  27794405880, 27704784297, 27614443274, 27523380845, 27431594855, 27339082880, 27245842713, 27151871702, 27057167489, 26961727159,
  26865547985, 26768627039, 26670961254, 26572547466, 26473382347, 26373462400, 26272784008, 26171343402, 26069136652, 25966159677,
  25862408177, 25757877856, 25652564024, 25546461783, 25439566014, 25331871363, 25223372224, 25114062726, 25003936710, 24892987715,
  24781208949, 24668593354, 24555133373, 24440821033, 24325647906, 24209605063, 24092683023, 23974871698, 23856160319, 23736537389,
  23615990490, 23494506216, 23372070016, 23248665993, 23124276662, 22998882580, 22872461904, 22744989724, 22616436342, 22487407312,
  22357910556, 22227932695, 22097454744, 21966484646, 21835019519, 21703150059, 21570701965, 21437755523, 21304307722, 21170355509,
  21035895788, 20900925421, 20765441227, 20629439979, 20492912503, 20355861385, 20218283258, 20080174704, 19941532257, 19802352396,
  19662625360, 19522353721, 19381533797, 19240161863, 19098234111, 18955740219, 18812682746, 18669057728, 18524861109, 18380088781,
  18234736569, 18088800230, 17942275447, 17795150906, 17647429080, 17499105432, 17350175342, 17200634110, 17050476955, 16899786783,
  16748631972, 16596831183, 16444394029, 16291300231, 16137544289, 15983135990, 15828054246, 15672293263, 15515942159, 15358899740,
  15201159826, 15042716141, 14883562248, 14723691591, 14563097492, 14401790249, 14239745700, 14076956723, 13913416002, 13749134091,
  13584085311, 13418261872, 13251674481, 13084296201, 12916176225, 12747267694, 12577542353, 12406991196, 12235604945, 12063374104,
  11890309783, 11716381070, 11541577685, 11365889086, 11189304394, 11011834920, 10833446649, 10654127726, 10473865962, 10292683099,
  10110549987, 9927401243, 9743277415, 9558152031, 9371987975, 9184811108, 8996561269, 8807273882, 8616874551, 8425384478,
  8232774871, 8039024908, 7844118678, 7648031908, 7450739121, 7252221419, 7052455168, 6851415869, 6649079796, 6445414640,
  6240416363, 6034029635, 5826222628, 5616961782, 5406211364, 5193933179, 4980087448, 4764630615, 4547517255, 4328698029,
  4108131491, 3885745777, 3661479088, 3435264397, 3207028181, 2976689751, 2744160681, 2509342411, 2272129379, 2032390491,
  1789984783, 1544750151, 1296497011, 1045002841, 789995981, 531144652, 268028389, 0]

private def eVec130 : List Nat :=
[0, 7203499, 14389736, 21558551, 28709784, 35843277, 42958872, 50056412, 57135740, 64196702,
  71239144, 78262911, 85267851, 92253813, 99220647, 106168201, 113096328, 120004879, 126893707, 133762666,
  140611611, 147440397, 154248880, 161036919, 167804372, 174551098, 181276957, 187981810, 194665520, 201327948,
  207968961, 214588421, 221186195, 227762150, 234316154, 240848074, 247357781, 253845144, 260310036, 266752329,
  273171895, 279568610, 285942348, 292292985, 298620399, 304924468, 311205070, 317462085, 323695394, 329904880,
  336090424, 342251911, 348389225, 354502252, 360590877, 366654990, 372694478, 378709230, 384699137, 390664091,
  396603983, 402518706, 408408156, 414272226, 420110814, 425923815, 431711128, 437472652, 443208287, 448917933,
  454601492, 460258867, 465889962, 471494681, 477072930, 482624614, 488149643, 493647923, 499119364, 504563877,
  509981372, 515371762, 520734960, 526070880, 531379437, 536660546, 541914124, 547140090, 552338361, 557508858,
  562651501, 567766211, 572852911, 577911524, 582941974, 587944187, 592918089, 597863606, 602780667, 607669201,
  612529138, 617360409, 622162945, 626936680, 631681548, 636397484, 641084422, 645742301, 650371057, 654970631,
  659540961, 664081988, 668593655, 673075903, 677528678, 681951922, 686345583, 690709607, 695043942, 699348536,
  703623339, 707868302, 712083377, 716268517, 720423674, 724548804, 728643863, 732708807, 736743593, 740748181,
  744722531, 748666602, 752580356, 756463757, 760316767, 764139351, 767931474, 771693104, 775424207, 779124752,
  782794709, 786434047, 790042738, 793620754, 797168069, 800684656, 804170491, 807625550, 811049810, 814443248,
  817805843, 821137576, 824438427, 827708377, 830947410, 834155508, 837332656, 840478839, 843594044, 846678257,
  849731467, 852753662, 855744832, 858704968, 861634061, 864532103, 867399088, 870235010, 873039864, 875813645,
  878556351, 881267978, 883948526, 886597992, 889216379, 891803685, 894359913, 896885065, 899379145, 901842156,
  904274104, 906674994, 909044833, 911383627, 913691385, 915968116, 918213830, 920428536, 922612246, 924764971,
  926886724, 928977519, 931037370, 933066291, 935064298, 937031407, 938967635, 940873000, 942747521, 944591216,
  946404105, 948186209, 949937548, 951658146, 953348023, 955007204, 956635712, 958233572, 959800809, 961337448,
  962843517, 964319042, 965764051, 967178572, 968562635, 969916268, 971239503, 972532369, 973794898, 975027123,
  976229075, 977400789, 978542300, 979653644, 980734858, 981785982, 982807055, 983798119, 984759216, 985690389,
  986591684, 987463144, 988304818, 989116753, 989898997, 990651601, 991374616, 992068092, 992732083, 993366642,
  993971823, 994547684, 995094278, 995611665, 996099901, 996559046, 996989160, 997390302, 997762535, 998105920,
  998420520, 998706399, 998963621, 999192251, 999392354, 999563998, 999707249, 999822174, 999908843, 999967323,
  999997686, 1000000000, 999974337, 999920768, 999839364, 999730199, 999593345, 999428875, 999236864, 999017387,
  998770517, 998496331, 998194904, 997866314, 997510635, 997127947, 996718326, 996281850, 995818598, 995328649,
  994812082, 994268976, 993699412, 993103468, 992481227, 991832769, 991158175, 990457527, 989730906, 988978395,
  988200075, 987396030, 986566343, 985711096, 984830372, 983924256, 982992832, 982036182, 981054392, 980047546,
  979015728, 977959024, 976877518, 975771295, 974640441, 973485041, 972305181, 971100946, 969872423, 968619697,
  967342854, 966041980, 964717162, 963368487, 961996040, 960599908, 959180178, 957736937, 956270271, 954780267,
  953267012, 951730593, 950171097, 948588611, 946983221, 945355015, 943704081, 942030504, 940334372, 938615773,
  936874792, 935111518, 933326037, 931518436, 929688803, 927837224, 925963786, 924068576, 922151681, 920213188,
  918253183, 916271753, 914268985, 912244965, 910199780, 908133517, 906046261, 903938098, 901809116, 899659400,
  897489110, 895298403, 893087437, 890856368, 888605351, 886334538, 884044083, 881734135, 879404846, 877056364,
  874688836, 872302409, 869897229, 867473440, 865031184, 862570604, 860091841, 857595035, 855080325, 852547847,
  849997740, 847430138, 844845176, 842242988, 839623706, 836987462, 834334385, 831664607, 828978254, 826275455,
  823556337, 820821023, 818069640, 815302311, 812519158, 809720304, 806905868, 804075971, 801230732, 798370269,
  795494699, 792604138, 789698701, 786778503, 783843657, 780894277, 777930473, 774952357, 771960039, 768953628,
  765933233, 762898961, 759850919, 756789212, 753713947, 750625226, 747523155, 744407835, 741279368, 738137856,
  734983398, 731816095, 728636045, 725443346, 722238096, 719020391, 715790326, 712547998, 709293500, 706026926,
  702748369, 699457921, 696155673, 692841717, 689516141, 686179037, 682830492, 679470594, 676099431, 672717089,
  669323655, 665919213, 662503848, 659077645, 655640687, 652193056, 648734835, 645266105, 641786946, 638297440,
  634797665, 631287701, 627767626, 624237518, 620697454, 617147511, 613587764, 610018289, 606439161, 602850454,
  599252241, 595644597, 592027593, 588401301, 584765794, 581121141, 577467413, 573804680, 570133012, 566452476,
  562763141, 559065076, 555358346, 551643019, 547919160, 544186836, 540446112, 536697051, 532939719, 529174179,
  525400494, 521618726, 517828939, 514031193, 510225549, 506412069, 502590813, 498761841, 494925212, 491088583,
  487251954, 483415325, 479578696, 475742067, 471905438, 468068809, 464232180, 460395551, 456558922, 452722293,
  448885664, 445049035, 441212406, 437375777, 433539148, 429702519, 425865890, 422029261, 418192632, 414356003,
  410519374, 406682745, 402846116, 399009487, 395172858, 391336229, 387499600, 383662971, 379826342, 375989713,
  372153084, 368316455, 364479826, 360643197, 356806568, 352969939, 349133310, 345296681, 341460052, 337623423,
  333786794, 329950165, 326113536, 322276907, 318440278, 314603649, 310767020, 306930391, 303093762, 299257133,
  295420504, 291583875, 287747246, 283910617, 280073988, 276237359, 272400730, 268564100, 264727470, 260890840,
  257054210, 253217580, 249380950, 245544320, 241707690, 237871060, 234034430, 230197800, 226361170, 222524540,
  218687910, 214851280, 211014650, 207178020, 203341390, 199504760, 195668130, 191831500, 187994870, 184158240,
  180321610, 176484980, 172648350, 168811720, 164975090, 161138460, 157301830, 153465200, 149628570, 145791940,
  141955310, 138118680, 134282050, 130445420, 126608790, 122772160, 118935530, 115098900, 111262270, 107425640,
  103589010, 99752380, 95915750, 92079120, 88242490, 84405860, 80569230, 76732600, 72895970, 69059340,
  65222710, 61386080, 57549450, 53712820, 49876190, 46039560, 42202930, 38366300, 34529670, 30693040,
  26856410, 23019780, 19183150, 15346520, 11509890, 7673260, 3836630, 0]

private def u130 : List Nat :=
[0, 218950677, 437181812, 654693402, 871485445, 1087557936, 1302910873, 1517544253, 1731458074, 1944652332,
  2157127025, 2368882151, 2579917708, 2790233693, 2999830104, 3208706941, 3416864200, 3624301880, 3831019980, 4037018501,
  4242297439, 4446856795, 4650696569, 4853816761, 5056217370, 5257898397, 5458859843, 5659101709, 5858623995, 6057426703,
  6255509835, 6452873394, 6649517381, 6845441798, 7040646649, 7235131938, 7428897666, 7621943837, 7814270456, 8005877528,
  8196765055, 8386933044, 8576381499, 8765110426, 8953119830, 9140409716, 9326980091, 9512830963, 9697962335, 9882374216,
  10066066612, 10249039531, 10431292979, 10612826964, 10793641494, 10973736576, 11153112220, 11331768431, 11509705218, 11686922589,
  11863420553, 12039199117, 12214258289, 12388598078, 12562218491, 12735119538, 12907301224, 13078763557, 13249506545, 13419530197,
  13588834517, 13757419512, 13925285189, 14092431554, 14258858613, 14424566369, 14589554827, 14753823991, 14917373864, 15080204450,
  15242315748, 15403707761, 15564380488, 15724333928, 15883568080, 16042082939, 16199878501, 16356954761, 16513311711, 16668949344,
  16823867648, 16978066611, 17131546220, 17284306460, 17436347315, 17587668766, 17738270795, 17888153383, 18037316510, 18185760155,
  18333484295, 18480488910, 18626773977, 18772339473, 18917185378, 19061311666, 19204718317, 19347405308, 19489372617, 19630620223,
  19771148106, 19910956243, 20050044615, 20188413203, 20326061988, 20462990952, 20599200079, 20734689352, 20869458756, 21003508277,
  21136837903, 21269447621, 21401337422, 21532507294, 21662957230, 21792687223, 21921697267, 22049987358, 22177557493, 22304407671,
  22430537890, 22555948152, 22680638459, 22804608815, 22927859226, 23050389701, 23172200245, 23293290870, 23413661588, 23533312412,
  23652243357, 23770454438, 23887945675, 24004717084, 24120768687, 24236100506, 24350712564, 24464604885, 24577777496, 24690230423,
  24801963696, 24912977343, 25023271394, 25132845882, 25241700839, 25349836298, 25457252294, 25563948863, 25669926041, 25775183863,
  25879722368, 25983541594, 26086641579, 26189022363, 26290683984, 26391626483, 26491849899, 26591354273, 26690139644, 26788206052,
  26885553536, 26982182136, 27078091891, 27173282839, 27267755018, 27361508465, 27454543217, 27546859309, 27638456774, 27729335646,
  27819495956, 27908937734, 27997661008, 28085665805, 28172952150, 28259520065, 28345369570, 28430500683, 28514913419, 28598607789,
  28681583804, 28763841469, 28845380787, 28926201756, 29006304372, 29085688626, 29164354505, 29242301990, 29319531059, 29396041685,
  29471833834, 29546907469, 29621262542, 29694899004, 29767816797, 29840015856, 29911496109, 29982257475, 30052299867, 30121623187,
  30190227330, 30258112179, 30325277608, 30391723480, 30457449646, 30522455944, 30586742200, 30650308225, 30713153817, 30775278753,
  30836682795, 30897365723, 30957327336, 31016567449, 31075085893, 31132882516, 31189957181, 31246309772, 31301940184, 31356848326,
  31411034122, 31464497510, 31517238441, 31569256880, 31620552805, 31671126206, 31720977084, 31770105454, 31818511341, 31866194780,
  31913155818, 31959394513, 32004910930, 32049705145, 32093777243, 32137127318, 32179755473, 32221661817, 32262846467, 32303309548,
  32343051192, 32382071537, 32420370728, 32457948916, 32494806256, 32530942909, 32566359041, 32601054822, 32635030427, 32668286033,
  32700821822, 32732637983, 32763734719, 32794112232, 32823770728, 32852710412, 32880931490, 32908434168, 32935218652, 32961285148,
  32986633865, 33011265011, 33035178792, 33058375411, 33080855069, 33102617964, 33123664291, 33143994240, 33163608000, 33182505753,
  33200687677, 33218153946, 33234904728, 33250940185, 33266260473, 33280865742, 33294756138, 33307931801, 33320392861, 33332139441,
  33343171654, 33353489604, 33363093387, 33371983087, 33380158779, 33387620526, 33394368379, 33400402378, 33405722551, 33410328912,
  33414221462, 33417400189, 33419865068, 33421616055, 33422653093, 33422976106, 33422585005, 33421479681, 33419660005, 33417125833,
  33413876998, 33409913314, 33405234574, 33399840549, 33393730988, 33386905615, 33379364130, 33371106207, 33362131494, 33352439611,
  33342030151, 33330902675, 33319056716, 33306491773, 33293207311, 33279202763, 33264477522, 33249030944, 33232862343, 33215970993,
  33198356122, 33180016914, 33160952503, 33141161972, 33120644350, 33099398609, 33077423659, 33054718347, 33031281451, 33007111673,
  32982207641, 32956567895, 32930190883, 32903074954, 32875218347, 32846619181, 32817275439, 32787184951, 32756345373, 32724754151,
  32692413407, 32659325309, 32625491904, 32590915081, 32555596771, 32519538870, 32482743957, 32445213250, 32406948576, 32367951724,
  32328224446, 32287768457, 32246585434, 32204677017, 32162044810, 32118690332, 32074615110, 32029820635, 31984308359, 31938079697,
  31891136026, 31843478637, 31795108831, 31746027870, 31696236977, 31645737340, 31594530055, 31542616230, 31489996935, 31436673199,
  31382646012, 31327916325, 31272485048, 31216353051, 31159521112, 31101990020, 31043760524, 30984833331, 30925209107, 30864888476,
  30803872695, 30742163536, 30679761365, 30616666616, 30552879568, 30488400451, 30423229571, 30357367069, 30290813041, 30223568266,
  30155632740, 30087006410, 30017689178, 29947680895, 29876981363, 29805590334, 29733507642, 29660732936, 29587265812, 29513105814,
  29438252570, 29362705515, 29286464026, 29209527569, 29131895405, 29053567181, 28974542186, 28894819496, 28814398124, 28733277023,
  28651455078, 28568931269, 28485704345, 28401772987, 28317135804, 28231791332, 28145738206, 28058974810, 27971499449, 27883310346,
  27794405906, 27704784323, 27614443300, 27523380871, 27431594880, 27339082905, 27245842738, 27151871727, 27057167514, 26961727184,
  26865548010, 26768627063, 26670961278, 26572547490, 26473382371, 26373462424, 26272784032, 26171343426, 26069136676, 25966159700,
  25862408200, 25757877879, 25652564047, 25546461806, 25439566037, 25331871386, 25223372246, 25114062748, 25003936732, 24892987737,
  24781208971, 24668593376, 24555133395, 24440821054, 24325647927, 24209605084, 24092683044, 23974871719, 23856160340, 23736537410,
  23615990510, 23494506236, 23372070036, 23248666013, 23124276682, 22998882600, 22872461924, 22744989743, 22616436361, 22487407331,
  22357910575, 22227932714, 22097454763, 21966484665, 21835019537, 21703150077, 21570701983, 21437755541, 21304307740, 21170355527,
  21035895806, 20900925438, 20765441244, 20629439996, 20492912520, 20355861402, 20218283275, 20080174721, 19941532273, 19802352412,
  19662625376, 19522353737, 19381533813, 19240161879, 19098234127, 18955740234, 18812682761, 18669057743, 18524861124, 18380088796,
  18234736584, 18088800244, 17942275461, 17795150920, 17647429094, 17499105446, 17350175356, 17200634124, 17050476968, 16899786796,
  16748631985, 16596831196, 16444394042, 16291300244, 16137544302, 15983136002, 15828054258, 15672293275, 15515942171, 15358899752,
  15201159838, 15042716153, 14883562259, 14723691602, 14563097503, 14401790260, 14239745711, 14076956734, 13913416013, 13749134101,
  13584085321, 13418261882, 13251674491, 13084296211, 12916176235, 12747267704, 12577542362, 12406991205, 12235604954, 12063374113,
  11890309792, 11716381079, 11541577694, 11365889094, 11189304402, 11011834928, 10833446657, 10654127734, 10473865970, 10292683106,
  10110549994, 9927401250, 9743277422, 9558152038, 9371987982, 9184811115, 8996561275, 8807273888, 8616874557, 8425384484,
  8232774877, 8039024914, 7844118684, 7648031913, 7450739126, 7252221424, 7052455173, 6851415874, 6649079801, 6445414645,
  6240416367, 6034029639, 5826222632, 5616961786, 5406211368, 5193933183, 4980087452, 4764630618, 4547517258, 4328698032,
  4108131494, 3885745780, 3661479091, 3435264400, 3207028183, 2976689753, 2744160683, 2509342413, 2272129381, 2032390493,
  1789984785, 1544750152, 1296497012, 1045002842, 789995982, 531144653, 268028390, 0]

private def c170_out : List Nat :=
[0, 184304526, 368005406, 551102613, 733596124, 915485915, 1096771963, 1277454247, 1457532747, 1637007442,
  1815878313, 1994145343, 2171808514, 2348867810, 2525323216, 2701174716, 2876422298, 3051065948, 3225105654, 3398541404,
  3571373188, 3743600995, 3915224816, 4086244643, 4256660467, 4426472281, 4595680077, 4764283850, 4932283593, 5099679301,
  5266470968, 5432658590, 5598242163, 5763221682, 5927597144, 6091368545, 6254535881, 6417099149, 6579058347, 6740413471,
  6901164518, 7061311485, 7220854369, 7379793166, 7538127874, 7695858488, 7852985005, 8009507420, 8165425729, 8320739927,
  8475450008, 8629555966, 8783057795, 8935955487, 9088249034, 9239938427, 9391023656, 9541504710, 9691381578, 9840654247,
  9989322703, 10137386931, 10284846915, 10431702636, 10577954076, 10723601213, 10868644025, 11013082487, 11156916574, 11300146257,
  11442771506, 11584792290, 11726208573, 11867020319, 12007227489, 12146830041, 12285827930, 12424221110, 12562009529, 12699193135,
  12835771871, 12971745676, 13107114488, 13241878239, 13376036857, 13509590268, 13642538392, 13774881145, 13906618438, 14037750177,
  14168276264, 14298196594, 14427511058, 14556219539, 14684321915, 14811818056, 14938707827, 15064991083, 15190667673, 15315737436,
  15440200201, 15564055809, 15687304108, 15809944958, 15931978231, 16053403809, 16174221582, 16294431447, 16414033312, 16533027090,
  16651412705, 16769190087, 16886359174, 17002919911, 17118872251, 17234216154, 17348951588, 17463078526, 17576596948, 17689506842,
  17801808201, 17913501025, 18024585320, 18135061097, 18244928374, 18354187174, 18462837527, 18570879468, 18678313037, 18785138280,
  18891355247, 18996963993, 19101964578, 19206357065, 19310141523, 19413318025, 19515886647, 19617847469, 19719200576, 19819946056,
  19920084001, 20019614505, 20118537667, 20216853589, 20314562375, 20411664133, 20508158972, 20604047008, 20699328356, 20794003133,
  20888071459, 20981533456, 21074389247, 21166638959, 21258282718, 21349320654, 21439752896, 21529579577, 21618800828, 21707416784,
  21795427578, 21882833347, 21969634225, 22055830349, 22141421856, 22226408882, 22310791564, 22394570039, 22477744442, 22560314910,
  22642281578, 22723644581, 22804404053, 22884560127, 22964112935, 23043062607, 23121409273, 23199153061, 23276294097, 23352832505,
  23428768407, 23504101927, 23578833192, 23652962325, 23726489447, 23799414676, 23871738126, 23943459908, 24014580130, 24085098894,
  24155016304, 24224332457, 24293047447, 24361161363, 24428674289, 24495586304, 24561897482, 24627607892, 24692717598, 24757226658,
  24821135123, 24884443040, 24947150450, 25009257385, 25070763874, 25131669936, 25191975588, 25251680838, 25310785687, 25369290128,
  25427194147, 25484497720, 25541200817, 25597303398, 25652805414, 25707706807, 25762007509, 25815707444, 25868806525, 25921304654,
  25973201724, 26024497616, 26075192203, 26125285343, 26174776883, 26223666658, 26271954490, 26319640190, 26366723552, 26413204360,
  26459082382, 26504357372, 26549029068, 26593097193, 26636561455, 26679421544, 26721677134, 26763327881, 26804373421, 26844813374,
  26884647338, 26923874893, 26962495596, 27000508984, 27037914571, 27074711847, 27110900278, 27146479303, 27181448336, 27215806762,
  27249553938, 27282689190, 27315211812, 27347121066, 27378416177, 27409096333, 27439160684, 27468608338, 27497438358, 27525649761,
  27553241513, 27580212527, 27606561657, 27632287694, 27657389360, 27681865302, 27705714082, 27728934167, 27751523915, 27773481553,
  27794808518, 27815506228, 27835576446, 27855021083, 27873841485, 27892038978, 27909614846, 27926570378, 27942906846, 27958625503,
  27973727583, 27988214276, 28002086779, 28015346271, 28027993913, 28040030845, 28051458165, 28062276923, 28072488205, 28082093133,
  28091092700, 28099487855, 28107279636, 28114469037, 28121057059, 28127044826, 28132433245, 28137223174, 28141415483, 28145011078,
  28148010790, 28150415430, 28152225789, 28153442640, 28154066737, 28154098843, 28153539702, 28152390008, 28150650436, 28148321672,
  28145404381, 28141899273, 28137806973, 28133127991, 28127862881, 28122012178, 28115576945, 28108557215, 28100953493, 28092766262,
  28083995986, 28074643107, 28064708047, 28054191205, 28043092959, 28031413632, 28019153560, 28006313056, 27992892412, 27978891898,
  27964311762, 27949152192, 27933413390, 27917095537, 27900198788, 27882723278, 27864669078, 27846036274, 27826824929, 27807035081,
  27786666744, 27765719907, 27744194535, 27722090566, 27699407874, 27676146347, 27652305846, 27627886208, 27602887241, 27577308727,
  27551150937, 27524414543, 27497099145, 27469204403, 27440729860, 27411675028, 27382039480, 27351822667, 27321024010, 27289643457,
  27257680362, 27225134044, 27192003792, 27158288859, 27123988465, 27089101795, 27053628099, 27017566490, 26980916044, 26943675798,
  26905844859, 26867422186, 26828406699, 26788797388, 26748593090, 26707792938, 26666395795, 26624400363, 26581805300, 26538609216,
  26494810675, 26450408313, 26405400593, 26359785926, 26313562671, 26266729132, 26219283689, 26171224532, 26122549792, 26073257539,
  26023345982, 25972813169, 25921656774, 25869874725, 25817464805, 25764424591, 25710751828, 25656443918, 25601498489, 25545912743,
  25489684025, 25432809524, 25375286325, 25317111434, 25258281734, 25198793975, 25138644814, 25077830790, 25016348318, 24954193692,
  24891363040, 24827852487, 24763657857, 24698774808, 24633198829, 24566925222, 24499949094, 24432265344, 24363868646, 24294753437,
  24224913896, 24154343990, 24083037301, 24010987082, 23938186231, 23864627254, 23790302225, 23715202743, 23639319875, 23562644117,
  23485165248, 23406872272, 23327753301, 23247795397, 23166984378, 23085304537, 23002738286, 22919265625, 22834862485, 22750071544,
  22664891062, 22579380878, 22493568238, 22407358721, 22320750523, 22233737557, 22146322247, 22058502734, 21970277137, 21881643557,
  21792595686, 21703135975, 21613262463, 21522973169, 21432266090, 21341134682, 21249572315, 21157586031, 21065182957, 20972342482,
  20879057747, 20785345299, 20691198247, 20596619130, 20501629637, 20406193993, 20310305054, 20213965312, 20117182194, 20019943495,
  19922246785, 19824089596, 19725469450, 19626383827, 19526835282, 19426821265, 19326334023, 19225370900, 19123934484, 19022022086,
  18919641627, 18816779724, 18713417391, 18609562566, 18505212366, 18400457483, 18295123615, 18189291044, 18082956755, 17976117693,
  17868770759, 17760912812, 17652540667, 17543651095, 17434234917, 17324294718, 17213827126, 17102828720, 16991296029, 16879225531,
  16766607459, 16653444383, 16539732617, 16425468431, 16310648014, 16195261040, 16079310063, 15962791116, 15845700138, 15728033017,
  15609785574, 15490953560, 15371532655, 15251511540, 15130892683, 15009671541, 14887843490, 14765403825, 14642347759, 14518758193,
  14394703500, 14270002335, 14144664306, 14018669127, 13892011292, 13764700582, 13636715903, 13508051455, 13378796348, 13248849383,
  13118204372, 12986855032, 12854794918, 12722017467, 12588515994, 12454300788, 12319347679, 12183649536, 12047199035, 11910006722,
  11772046908, 11633311793, 11493812076, 11353520808, 11212487173, 11070664301, 10928023925, 10784557028, 10640254321, 10495106296,
  10349124050, 10202276659, 10054553828, 9905945002, 9756439287, 9606047978, 9454737047, 9302494621, 9149308494, 8995200391,
  8840141143, 8684065349, 8527013537, 8368959214, 8209865243, 8049757461, 7888575684, 7726355311, 7563021920, 7398596685,
  7233050785, 7066363366, 6898518487, 6729491840, 6559257912, 6387797767, 6215087730, 6041103259, 5865820582, 5689207339,
  5511259441, 5331921500, 5151161627, 4968946196, 4785239403, 4600002974, 4413197045, 4224777968, 4034700215, 3842914335,
  3649378755, 3454021471, 3256780527, 3057588715, 2856372309, 2653050383, 2447534236, 2239724981, 2029516667, 1816777723,
  1601366586, 1383120386, 1161848515, 937327019, 709282090, 477378367, 241188222, 0]

private def c171_out : List Nat :=
[0, 182787138, 364975929, 546566364, 727558434, 907952133, 1087747454, 1266944391, 1445542939, 1623543094,
  1800944853, 1977748212, 2153953169, 2329559723, 2504567873, 2678977618, 2852788959, 3026001897, 3198616433, 3370632570,
  3542050310, 3712869656, 3883090611, 4052713180, 4221737367, 4390163176, 4557990613, 4725219682, 4891850390, 5057882742,
  5223316745, 5388152404, 5552389726, 5716028717, 5879069384, 6041511733, 6203355770, 6364601502, 6525248935, 6685298075,
  6844748927, 7003601498, 7161855792, 7319511815, 7476569571, 7633029064, 7788890297, 7944153274, 8098817997, 8252884467,
  8406352685, 8559222652, 8711494366, 8863167826, 9014243030, 9164719973, 9314598651, 9463879057, 9612561184, 9760645024,
  9908130566, 10055017799, 10201306709, 10346997282, 10492089501, 10636583347, 10780478800, 10923775837, 11066474434, 11208574564,
  11350076198, 11490979304, 11631283848, 11770989793, 11910097099, 12048605724, 12186515622, 12323826745, 12460539040, 12596652451,
  12732166920, 12867082383, 13001398773, 13135116019, 13268234045, 13400752771, 13532672113, 13663991980, 13794712277, 13924832904,
  14054353754, 14183274715, 14311595667, 14439316485, 14566437036, 14692957180, 14818876768, 14944195642, 15068913636, 15193030592,
  15316546362, 15439460808, 15561773804, 15683485233, 15804594986, 15925102962, 16045009069, 16164313221, 16283015340, 16401115357,
  16518613210, 16635508843, 16751802207, 16867493261, 16982581971, 17097068309, 17210952253, 17324233787, 17436912902, 17548989595,
  17660463868, 17771335730, 17881605194, 17991272279, 18100337012, 18208799423, 18316659548, 18423917427, 18530573106, 18636626634,
  18742078065, 18846927458, 18951174875, 19054820383, 19157864052, 19260305956, 19362146173, 19463384784, 19564021873, 19664057529,
  19763491843, 19862324909, 19960556824, 20058187687, 20155217600, 20251646671, 20347475006, 20442702715, 20537329909, 20631356701,
  20724783206, 20817609540, 20909835822, 21001462172, 21092488710, 21182915559, 21272742842, 21361970683, 21450599206, 21538628537,
  21626058802, 21712890127, 21799122638, 21884756462, 21969791725, 22054228553, 22138067073, 22221307409, 22303949686, 22385994029,
  22467440560, 22548289402, 22628540676, 22708194502, 22787250998, 22865710281, 22943572465, 23020837664, 23097505989, 23173577552,
  23249052468, 23323930849, 23398212805, 23471898442, 23544987863, 23617481167, 23689378450, 23760679803, 23831385318, 23901495081,
  23971009173, 24039927672, 24108250651, 24175978177, 24243110312, 24309647114, 24375588635, 24440934920, 24505686011, 24569841942,
  24633402741, 24696368431, 24758739027, 24820514539, 24881694970, 24942280318, 25002270572, 25061665714, 25120465719, 25178670551,
  25236280169, 25293294521, 25349713548, 25405537181, 25460765340, 25515397939, 25569434879, 25622876053, 25675721341, 25727970616,
  25779623738, 25830680555, 25881140904, 25931004611, 25980271487, 26028941331, 26077013930, 26124489056, 26171366468, 26217645910,
  26263327112, 26308409787, 26352893633, 26396778331, 26440063547, 26482748927, 26524834100, 26566318676, 26607202247, 26647484382,
  26687164633, 26726242528, 26764717574, 26802589254, 26839857026, 26876520324, 26912578554, 26948031096, 26982877300, 27017116487,
  27050747946, 27083770933, 27116184669, 27147988339, 27179181088, 27209762020, 27239730196, 27269084630, 27297824287, 27325948078,
  27353454856, 27380343413, 27406612471, 27432260678, 27457286598, 27481688701, 27505465351, 27528614779, 27551138396, 27573037594,
  27594313747, 27614968570, 27635003927, 27654421121, 27673221435, 27691406109, 27708976390, 27725933508, 27742278674, 27758013081,
  27773137877, 27787654219, 27801563246, 27814866077, 27827563815, 27839657516, 27851148193, 27862036893, 27872324699, 27882012567,
  27891101407, 27899592221, 27907485965, 27914783604, 27921486224, 27927594696, 27933109843, 27938032499, 27942363536, 27946103749,
  27949253915, 27951814792, 27953787119, 27955171615, 27955969011, 27956180018, 27955805297, 27954845491, 27953301254, 27951173220,
  27948462066, 27945168387, 27941292663, 27936835417, 27931797153, 27926178902, 27919980670, 27913202933, 27905846145, 27897910741,
  27889397134, 27880305718, 27870636864, 27860390923, 27849568191, 27838168976, 27826193565, 27813642224, 27800515196, 27786812703,
  27772534907, 27757681986, 27742254095, 27726251365, 27709673905, 27692521763, 27674795002, 27656493660, 27637617752, 27618167269,
  27598142178, 27577542420, 27556367912, 27534618505, 27512294065, 27489394434, 27465919425, 27441868827, 27417242401, 27392040395,
  27366263454, 27339911160, 27312983154, 27285478959, 27257398070, 27228740041, 27199504306, 27169690267, 27139297853, 27108326400,
  27076775212, 27044643561, 27011930684, 26978635786, 26944758036, 26910296668, 26875250781, 26839619436, 26803401656, 26766596533,
  26729203014, 26691220005, 26652646483, 26613481272, 26573723490, 26533371988, 26492425457, 26450882543, 26408741846, 26366001918,
  26322661385, 26278718700, 26234172265, 26189020430, 26143261490, 26096893816, 26049915590, 26002324935, 25954119914, 25905298729,
  25855859420, 25805799657, 25755117361, 25703810310, 25651876077, 25599312402, 25546116685, 25492286548, 25437819193, 25382711960,
  25326962039, 25270566512, 25213522386, 25155826542, 25097475732, 25038466616, 24978795733, 24918459501, 24857454219, 24795776019,
  24733421030, 24670385082, 24606663841, 24542252803, 24477147281, 24411342390, 24344833042, 24277613923, 24209679484, 24141023919,
  24071641213, 24001524965, 23930668449, 23859064586, 23786705906, 23713584511, 23639692029, 23565019559, 23489557633, 23413296069,
  23336223916, 23258329336, 23179599443, 23100020119, 23019575727, 22938248759, 22856019310, 22772863429, 22689321478, 22605391726,
  22521072433, 22436423438, 22351471987, 22266123659, 22180376651, 22094224874, 22007670753, 21920712429, 21833348022, 21745575631,
  21657388949, 21568790427, 21479778104, 21390349999, 21300504110, 21210233891, 21119532713, 21028407618, 20936865733, 20844886447,
  20752462901, 20659611642, 20566325779, 20472607851, 20378479548, 20283905094, 20188877344, 20093398791, 19997476862, 19901099352,
  19804263832, 19706967832, 19609208875, 19510984441, 19412297085, 19313144258, 19213518206, 19113416273, 19012841046, 18911789838,
  18810270568, 18708269855, 18605768711, 18502775076, 18399286065, 18295392372, 18190919693, 18085948311, 17980475212, 17874497339,
  17768011594, 17661014837, 17553503882, 17445475499, 17336920511, 17227841501, 17118235098, 17008097881, 16897426380, 16786217071,
  16674460189, 16562158302, 16449307725, 16335904729, 16221945501, 16107419716, 15992329929, 15876672171, 15760442383, 15643636452,
  15526250198, 15408279373, 15289719657, 15170559731, 15050802063, 14930442110, 14809475248, 14687896772, 14565701895, 14442973519,
  14319780015, 14195940040, 14071463200, 13946329211, 13820532566, 13694083046, 13566959557, 13439156299, 13310762382, 13181676606,
  13051892785, 12921404634, 12790205709, 12658289447, 12525649163, 12392295146, 12258203226, 12123366273, 11987776962, 11851445838,
  11714347213, 11576473287, 11437834759, 11298404681, 11158232235, 11017270552, 10875491365, 10732885658, 10589444141, 10445157305,
  10300036248, 10154050046, 10007188404, 9859440767, 9710796241, 9561266122, 9410816380, 9259435143, 9107110206, 8953863293,
  8799665235, 8644450631, 8488260009, 8331066875, 8172834094, 8013587501, 7853266913, 7691907729, 7529435527, 7365871481,
  7201186770, 7035360541, 6868376852, 6700211395, 6530838656, 6360239701, 6188390854, 6015267572, 5840846084, 5665094031,
  5488007323, 5309530572, 5129631888, 4948277647, 4765432043, 4581056804, 4395112065, 4207554178, 4018337615, 3827412924,
  3634738533, 3440242438, 3243862683, 3045532060, 2845176843, 2642716106, 2438061148, 2231113083, 2021765959, 1809888204,
  1595338257, 1377953247, 1157542566, 933882260, 706698520, 475655987, 240327032, 0]

private def c172_m0 : List Nat :=
[0, 180716969, 360842053, 540375270, 719316639, 897666178, 1075423908, 1252589848, 1429164020, 1605146444,
  1780537142, 1955336136, 2129543448, 2303159101, 2476183118, 2648615523, 2820456340, 2991705593, 3162363306, 3332429504,
  3501904212, 3670787454, 3839079256, 4006779643, 4173888641, 4340406275, 4506332570, 4671667552, 4836411246, 5000563677,
  5164124870, 5327094850, 5489473641, 5651261268, 5812457755, 5973063126, 6133077404, 6292500612, 6451332772, 6609573907,
  6767224037, 6924283184, 7080751367, 7236628605, 7391914917, 7546610320, 7700714832, 7854228467, 8007151241, 8159483167,
  8311224257, 8462374523, 8612933975, 8762902621, 8912280468, 9061067522, 9209263787, 9356869266, 9503883959, 9650307864,
  9796140979, 9941383299, 10086034817, 10230095523, 10373565406, 10516444452, 10658732644, 10800429963, 10941536388, 11082051895,
  11221976456, 11361310040, 11500052614, 11638204141, 11775764581, 11912733890, 12049112021, 12184898921, 12320094536, 12454698805,
  12588711664, 12722133044, 12854962872, 12987201068, 13118847549, 13249902225, 13380365000, 13510235773, 13639514436, 13768200873,
  13896294963, 14023796576, 14150705574, 14277021810, 14402745129, 14527875383, 14652412434, 14776356152, 14899706415, 15022463113,
  15144626145, 15266195419, 15387170851, 15507552363, 15627339885, 15746533355, 15865132717, 15983137923, 16100548931, 16217365705,
  16333588217, 16449216444, 16564250371, 16678689986, 16792535286, 16905786271, 17018442949, 17130505332, 17241973437, 17352847287,
  17463126910, 17572812339, 17681903613, 17790400775, 17898303873, 18005612959, 18112328090, 18218449326, 18323976731, 18428910374,
  18533250326, 18636996663, 18740149463, 18842708809, 18944674786, 19046047482, 19146826989, 19247013400, 19346606814, 19445607330,
  19544015050, 19641830079, 19739052523, 19835682493, 19931720100, 20027165456, 20122018676, 20216279875, 20309949171, 20403026682,
  20495512529, 20587406832, 20678709714, 20769421297, 20859541704, 20949071060, 21038009489, 21126357116, 21214114066, 21301280464,
  21387856436, 21473842106, 21559237598, 21644043036, 21728258544, 21811884244, 21894920258, 21977366707, 22059223711, 22140491389,
  22221169857, 22301259231, 22380759625, 22459671151, 22537993919, 22615728037, 22692873611, 22769430748, 22845399557, 22920780144,
  22995572613, 23069777064, 23143393592, 23216422291, 23288863249, 23360716551, 23431982281, 23502660518, 23572751336, 23642254805,
  23711170990, 23779499950, 23847241740, 23914396409, 23980964000, 24046944552, 24112338096, 24177144658, 24241364258, 24304996909,
  24368042618, 24430501386, 24492373207, 24553658069, 24614355952, 24674466829, 24733990664, 24792927413, 24851277025, 24909039439,
  24966214585, 25022802384, 25078802748, 25134215579, 25189040770, 25243278203, 25296927749, 25349989270, 25402462617, 25454347627,
  25505644128, 25556351934, 25606470848, 25656000659, 25704941143, 25753292063, 25801053167, 25848224190, 25894804851, 25940794854,
  25986193887, 26031001622, 26075217714, 26118841801, 26161873502, 26204312417, 26246158128, 26287410197, 26328068165, 26368131552,
  26407599856, 26446472551, 26484749087, 26522428889, 26559511355, 26595995857, 26631881737, 26667168309, 26701854854, 26735940622,
  26769424826, 26802306645, 26834585218, 26866259643, 26897328976, 26927792225, 26957648351, 26986896260, 27015534803, 27043562767,
  27070978873, 27097781767, 27123970013, 27149542081, 27174496335, 27198831010, 27222547473, 27245647074, 27268131145, 27290001000,
  27311258293, 27331904827, 27351941845, 27371370574, 27390192196, 27408407902, 27426018865, 27443026239, 27459431162, 27475234728,
  27490438039, 27505042179, 27519048214, 27532457192, 27545270118, 27557487951, 27569111687, 27580142356, 27590580864, 27600428070,
  27609684926, 27618352337, 27626431218, 27633922604, 27640827318, 27647146135, 27652879840, 27658029258, 27662595137, 27666578206,
  27669979177, 27672798743, 27675037577, 27676696364, 27677775771, 27678276415, 27678198894, 27677543817, 27676311776, 27674503403,
  27672119250, 27669159755, 27665625400, 27661516647, 27656834482, 27651578873, 27645750255, 27639349042, 27632375629, 27624830389,
  27616713677, 27608025825, 27598767145, 27588937895, 27578538345, 27567568744, 27556029321, 27543920282, 27531241813, 27517994040,
  27504177104, 27489791125, 27474836199, 27459312401, 27443219743, 27426558254, 27409327939, 27391528779, 27373160732, 27354223732,
  27334717687, 27314642482, 27293997937, 27272783886, 27251000139, 27228646480, 27205722666, 27182228428, 27158163981, 27133529936,
  27108325846, 27082551323, 27056205862, 27029288930, 27001800054, 26973738640, 26945104066, 26915896229, 26886114440, 26855757977,
  26824826087, 26793317983, 26761232844, 26728569816, 26695328108, 26661506796, 26627104917, 26592121473, 26556555532, 26520406018,
  26483671816, 26446351881, 26408445016, 26369950317, 26330866614, 26291192577, 26250926834, 26210067966, 26168614506, 26126565061,
  26083918066, 26040671905, 25996824911, 25952375363, 25907321615, 25861661833, 25815394125, 25768516539, 25721027260, 25672924315,
  25624205361, 25574868306, 25524910914, 25474330748, 25423125534, 25371292662, 25318829742, 25265733967, 25212002668, 25157633025,
  25102622112, 25046966928, 24990664348, 24933711117, 24876103889, 24817839199, 24758913460, 24699322968, 24639063852, 24578132239,
  24516523958, 24454234675, 24391259888, 24327594911, 24263234864, 24198174663, 24132409000, 24065932332, 23998738863, 23930822587,
  23862177116, 23792795737, 23722671387, 23651796614, 23580163540, 23507763817, 23434588570, 23360628359, 23285873036, 23210311687,
  23133932515, 23056722684, 22978668131, 22899753281, 22819960702, 22739270575, 22657659060, 22575663180, 22493281231, 22410511481,
  22327352190, 22243863197, 22160071748, 22075883421, 21991296414, 21906304639, 21820910520, 21735112198, 21648907792, 21562295403,
  21475268722, 21387830201, 21299977880, 21211709776, 21123023888, 21033913671, 20944372495, 20854407402, 20764025519, 20673206235,
  20581942691, 20490251434, 20398125573, 20305567646, 20212599344, 20119184891, 20025317143, 19930998592, 19836236665, 19741019157,
  19645343638, 19549207640, 19452608685, 19355544253, 19258016898, 19160024072, 19061558021, 18962616089, 18863200864, 18763309657,
  18662950389, 18562109677, 18460768535, 18358934901, 18256605892, 18153872200, 18050559522, 17946748142, 17842435044, 17737617173,
  17632291430, 17526454674, 17420103720, 17313235339, 17205840352, 17097921344, 16989474942, 16880497727, 16770986227, 16660936920,
  16550340039, 16439198153, 16327507577, 16215264582, 16102465356, 15989099572, 15875169786, 15760672030, 15645602243, 15529956313,
  15413730061, 15296919238, 15179519524, 15061519599, 14942921933, 14823721982, 14703915122, 14583496648, 14462461773, 14340893398,
  14218859896, 14096179922, 13972863084, 13848889096, 13724252452, 13598962933, 13472999445, 13346356188, 13219122272, 13091196498,
  12962572678, 12833244529, 12703205606, 12572449346, 12440969063, 12308775048, 12175843129, 12042166177, 11907736867, 11772565745,
  11636627122, 11499913198, 11362434671, 11224164594, 11085152150, 10945350468, 10804731283, 10663285577, 10521004061, 10377877227,
  10233916172, 10089089972, 9943388332, 9796800697, 9649316172, 9500946054, 9351656313, 9201435077, 9050270141, 8898183229,
  8745145172, 8591090569, 8436059948, 8280026816, 8122954036, 7964867445, 7805706858, 7645507675, 7484195475, 7321791430,
  7158266721, 6993600493, 6827776805, 6660771349, 6492558612, 6323119658, 6152430812, 5980467531, 5807206045, 5632613993,
  5456687286, 5279370536, 5100631854, 4920437614, 4738752012, 4555536774, 4370752036, 4184354150, 3996297588, 3806532898,
  3615018509, 3421682416, 3226462662, 3029292041, 2830096826, 2628796091, 2425301135, 2219513071, 2011325948, 1800608195,
  1587218249, 1370993240, 1151742560, 929242255, 703218517, 473335985, 239167031, 0]

private def c172_out : List Nat :=
[0, 180709876, 360827890, 540354060, 719288405, 897630944, 1075381696, 1252540682, 1429107923, 1605083440,
  1780467255, 1955259390, 2129459867, 2303068709, 2476085940, 2648511583, 2820345662, 2991588202, 3162239227, 3332298762,
  3501766831, 3670643460, 3838928674, 4006622499, 4173724960, 4340236082, 4506155891, 4671484412, 4836221671, 5000367693,
  5163922503, 5326886126, 5489258587, 5651039910, 5812230120, 5972829240, 6132837294, 6292254304, 6451080294, 6609315285,
  6766959299, 6924012356, 7080474476, 7236345679, 7391625983, 7546315406, 7700413965, 7853921675, 8006838551, 8159164607,
  8310899856, 8462044308, 8612597974, 8762560862, 8911932980, 9060714333, 9208904925, 9356504759, 9503513835, 9649932153,
  9795759709, 9940996499, 10085642515, 10229697748, 10373162187, 10516035818, 10658318624, 10800010587, 10941111685, 11081621893,
  11221541185, 11360869530, 11499606894, 11637753241, 11775308530, 11912272718, 12048645757, 12184427595, 12319618177, 12454217443,
  12588225329, 12721641766, 12854466681, 12986699995, 13118341623, 13249391476, 13379849459, 13509715470, 13638989401, 13767671137,
  13895760556, 14023257528, 14150161915, 14276473571, 14402192340, 14527318075, 14651850638, 14775789898, 14899135734, 15021888035,
  15144046701, 15265611640, 15386582768, 15506960007, 15626743287, 15745932546, 15864527728, 15982528785, 16099935674, 16216748361,
  16332966817, 16448591019, 16563620951, 16678056603, 16791897970, 16905145054, 17017797861, 17129856404, 17241320701, 17352190774,
  17462466651, 17572148365, 17681235956, 17789729466, 17897628943, 18004934439, 18111646011, 18217763719, 18323287628, 18428217805,
  18532554323, 18636297256, 18739446684, 18842002689, 18943965356, 19045334773, 19146111032, 19246294227, 19345884455, 19444881817,
  19543286414, 19641098351, 19738317733, 19834944673, 19930979281, 20026421669, 20121271951, 20215530244, 20309196664, 20402271331,
  20494754364, 20586645884, 20677946013, 20768654874, 20858772591, 20948299287, 21037235087, 21125580116, 21213334499, 21300498360,
  21387071825, 21473055019, 21558448066, 21643251089, 21727464213, 21811087559, 21894121250, 21976565406, 22058420148, 22139685593,
  22220361859, 22300449061, 22379947313, 22458856727, 22537177414, 22614909481, 22692053034, 22768608180, 22844575028, 22919953684,
  22994744252, 23068946831, 23142561518, 23215588405, 23288027581, 23359879131, 23431143138, 23501819682, 23571908837, 23641410672,
  23710325252, 23778652637, 23846392881, 23913546033, 23980112137, 24046091230, 24111483345, 24176288507, 24240506736, 24304138045,
  24367182441, 24429639925, 24491510490, 24552794125, 24613490810, 24673600518, 24733123213, 24792058851, 24850407380, 24908168739,
  24965342859, 25021929660, 25077929055, 25133340945, 25188165223, 25242401771, 25296050461, 25349111153, 25401583699, 25453467937,
  25504763693, 25555470782, 25605589007, 25655118156, 25704058006, 25752408320, 25800168846, 25847339318, 25893919455, 25939908961,
  25985307525, 26030114818, 26074330495, 26117954194, 26160985534, 26203424116, 26245269521, 26286521310, 26327179025, 26367242186,
  26406710290, 26445582812, 26483859201, 26521538882, 26558621254, 26595105689, 26630991528, 26666278085, 26700964642, 26735050447,
  26768534715, 26801416624, 26833695312, 26865369878, 26896439378, 26926902820, 26956759164, 26986007318, 27014646131, 27042674390,
  27070090817, 27096894057, 27123082674, 27148655138, 27173609813, 27197944934, 27221661869, 27244761967, 27267246559, 27289116960,
  27310374823, 27331021951, 27351059587, 27370488958, 27389311246, 27407527641, 27425139317, 27442147428, 27458553111, 27474357460,
  27489561577, 27504166545, 27518173431, 27531583283, 27544397105, 27556615857, 27568240533, 27579272165, 27589711657, 27599559870,
  27608817754, 27617486214, 27625566166, 27633058645, 27639964473, 27646284425, 27652019286, 27657169880, 27661736956, 27665721243,
  27669123452, 27671944276, 27674184389, 27675844475, 27676925201, 27677427184, 27677351021, 27676697322, 27675466678, 27673659722,
  27671277005, 27668318965, 27664786084, 27660678824, 27655998172, 27650744095, 27644917027, 27638517383, 27631545557, 27624001922,
  27615886833, 27607200622, 27597943601, 27588116028, 27577718173, 27566750285, 27555212592, 27543105301, 27530428597, 27517182606,
  27503367470, 27488983308, 27474030216, 27458508268, 27442417477, 27425757872, 27408529457, 27390732214, 27372366100, 27353431049,
  27333926970, 27313853747, 27293211200, 27271999163, 27250217446, 27227865832, 27204944079, 27181451918, 27157389563, 27132757626,
  27107555659, 27081783273, 27055439965, 27028525201, 27001038508, 26972979292, 26944346930, 26915141320, 26885361773, 26855007566,
  26824077947, 26792572128, 26760489288, 26727828573, 26694589193, 26660770222, 26626370698, 26591389623, 26555826064, 26519678946,
  26482947155, 26445629644, 26407725216, 26369232968, 26330151728, 26290480168, 26250216915, 26209360550, 26167909606, 26125862690,
  26083218237, 26039974631, 25996130205, 25951683237, 25906632081, 25860974904, 25814709814, 25767834858, 25720348221, 25672247930,
  25623531643, 25574197266, 25524242564, 25473665100, 25422462600, 25370632453, 25318172271, 25265079245, 25211350707, 25156983836,
  25101975707, 25046323318, 24990023544, 24933073131, 24875468731, 24817206881, 24758283993, 24698696362, 24638440118, 24577511388,
  24515906001, 24453619623, 24390647751, 24326985700, 24262628589, 24197571335, 24131808629, 24065334929, 23998144438, 23930231150,
  23861588677, 23792210306, 23722088974, 23651217230, 23579587194, 23507190519, 23434018329, 23360061186, 23285308940, 23209750678,
  23133374603, 23056167878, 22978116440, 22899204715, 22819415270, 22738728287, 22657119925, 22575127198, 22492748402, 22409981805,
  22326825667, 22243339827, 22159551530, 22075366356, 21990782502, 21905793879, 21820402913, 21734607744, 21648406491, 21561797255,
  21474773727, 21387338359, 21299489191, 21211224240, 21122541505, 21033434441, 20943896417, 20853934477, 20763555747, 20672739615,
  20581479223, 20489791119, 20397668410, 20305113636, 20212148487, 20118737187, 20024872592, 19930557194, 19835798420, 19740584065,
  19644911699, 19548778853, 19452183051, 19355121772, 19257597570, 19159607897, 19061144999, 18962206220, 18862794148, 18762906094,
  18662549979, 18561712420, 18460374431, 18358543950, 18256218094, 18153487555, 18050178030, 17946369802, 17842059857, 17737245138,
  17631922548, 17526088945, 17419741144, 17312875916, 17205484082, 17097568226, 16989124977, 16880150915, 16770642568, 16660596413,
  16550002685, 16438863952, 16327176529, 16214936687, 16102140614, 15988777983, 15874851350, 15760356746, 15645290112, 15529647335,
  15413424235, 15296616565, 15179220004, 15061223232, 14942628718, 14823431919, 14703628212, 14583212890, 14462181168, 14340615946,
  14218585597, 14095908776, 13972595090, 13848624255, 13723990764, 13598704398, 13472744063, 13346103959, 13218873196, 13090950575,
  12962329908, 12833004912, 12702969142, 12572216035, 12440738905, 12308548043, 12175619277, 12041945478, 11907519321, 11772351352,
  11636415881, 11499705110, 11362229736, 11223962812, 11084953521, 10945154992, 10804538960, 10663096407, 10520818044, 10377694363,
  10233736461, 10088913413, 9943214925, 9796630443, 9649149071, 9500782106, 9351495518, 9201277435, 9050115652, 8898031893,
  8744996989, 8590945539, 8435918071, 8279888091, 8122818464, 7964735026, 7805577592, 7645381562, 7484072514, 7321671622,
  7158150065, 6993486990, 6827666455, 6660664152, 6492454568, 6323018767, 6152333074, 5980372946, 5807114613, 5632525714,
  5456602160, 5279288563, 5100553033, 4920361946, 4738679496, 4555467411, 4370685826, 4184291093, 3996237684, 3806476147,
  3614964910, 3421631970, 3226415369, 3029247901, 2830055838, 2628758256, 2425266452, 2219481541, 2011297571, 1800582971,
  1587196178, 1370974322, 1151726795, 929229643, 703209058, 473329679, 239163878, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 607 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 477 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 102591507 103386790 1000000 tailC_130_1024 477 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 329106465571 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    329106465571 * 795283 ^ 100 ≤ 38 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 38 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 607, (runPrimalTours 607 130 1024 100 (gsInitList180 607)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 607) (b := 130) (epsP := 1024) (s_sub_b := 477) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 102591507) (bp := 103386790) (p := 795283) (q := 1000000)
    (D := 1000000000) (A := 329106465571) (B := 38) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 607 170 44000 8 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 437) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 607 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 436) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 607 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 435) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 607 172 44000 5 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 435) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 607 172 44000 19 c171_out = c172_out := by
  have ha0 : runPrimalTours 607 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 607 172 44000 19 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 607 172 44000 t c171_out) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 607 172 44000 14 5 c171_out).trans
        ((congrArg (runPrimalTours 607 172 44000 5) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 607 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 607 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 180709123 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 607 W14_D_FIN W14_EPS_172 (runCone 607 w14OuterCone c172_out) = 180709123 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 180709123 D24 (2182319 * 2182319) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 607 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 607 607 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 607 607 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 607, (gsSchedUQ24_180 607 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 607 w14OuterStages = (runPrimalTours 607 172 W14_EPS_172 19 (runPrimalTours 607 171 W14_EPS_172 2 (runPrimalTours 607 170 W14_EPS_172 8 (runPrimalTours 607 130 W14_EPS_PRE 100 (gsInitList180 607))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 607 w14OuterStages = (runPrimalTours 607 172 44000 19 (runPrimalTours 607 171 44000 2 (runPrimalTours 607 170 44000 8 (runPrimalTours 607 130 1024 100 (gsInitList180 607))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 607, (runPrimalTours 607 170 44000 8 (runPrimalTours 607 130 1024 100 (gsInitList180 607))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h_stage0_le r hr
  have h2 : ∀ r ≤ 607, (runPrimalTours 607 171 44000 2 (runPrimalTours 607 170 44000 8 (runPrimalTours 607 130 1024 100 (gsInitList180 607)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 607 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 607) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 607) (le_refl 607)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 607) (le_refl 607)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 180709123 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 607 W14_D_FIN W14_EPS_172
            (runCone 607 w14OuterCone (gsSchedUQ24_180 607 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 607 W14_D_FIN W14_EPS_172 (runCone 607 w14OuterCone c172_out) := hmono_n
      _ = 180709123 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((180709123 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2182319 * 2182319 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
