import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 565` Hermite Multiplier (`gamma = 1512256 / 10000 = 151.225600`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x5 -> 171x3 -> 172x22` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `168402052` (`gamma_exact = 151.225522 <= 151.225600`).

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
def W14_GAMMA_NUM : Nat := 1512256
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 170 5 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 22 W14_EPS_172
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
[0, 1424600832, 2844149888, 4258647168, 5668092672, 7072486400, 8471828352, 9866118528, 11255356928, 12639543552,
  14018678400, 15392761472, 16761792768, 18125772288, 19484700032, 20838576000, 22187400192, 23531172608, 24869893248, 26203562112,
  27532179200, 28855744512, 30174258048, 31487719808, 32796129792, 34099488000, 35397794432, 36691049088, 37979251968, 39262403072,
  40540502400, 41813549952, 43081545728, 44344489728, 45602381952, 46855222400, 48103011072, 49345747968, 50583433088, 51816066432,
  53043648000, 54266177792, 55483655808, 56696082048, 57903456512, 59105779200, 60303050112, 61495269248, 62682436608, 63864552192,
  65041616000, 66213628032, 67380588288, 68542496768, 69699353472, 70851158400, 71997911552, 73139612928, 74276262528, 75407860352,
  76534406400, 77655900672, 78772343168, 79883733888, 80990072832, 82091360000, 83187595392, 84278779008, 85364910848, 86445990912,
  87522019200, 88592995712, 89658920448, 90719793408, 91775614592, 92826384000, 93872101632, 94912767488, 95948381568, 96978943872,
  98004454400, 99024913152, 100040320128, 101050675328, 102055978752, 103056230400, 104051430272, 105041578368, 106026674688, 107006719232,
  107981712000, 108951652992, 109916542208, 110876379648, 111831165312, 112780899200, 113725581312, 114665211648, 115599790208, 116529316992,
  117453792000, 118373215232, 119287586688, 120196906368, 121101174272, 122000390400, 122894554752, 123783667328, 124667728128, 125546737152,
  126420694400, 127289599872, 128153453568, 129012255488, 129866005632, 130714704000, 131558350592, 132396945408, 133230488448, 134058979712,
  134882419200, 135700806912, 136514142848, 137322427008, 138125659392, 138923840000, 139716968832, 140505045888, 141288071168, 142066044672,
  142838966400, 143606836352, 144369654528, 145127420928, 145880135552, 146627798400, 147370409472, 148107968768, 148840476288, 149567932032,
  150290336000, 151007688192, 151719988608, 152427237248, 153129434112, 153826579200, 154518672512, 155205714048, 155887703808, 156564641792,
  157236528000, 157903362432, 158565145088, 159221875968, 159873555072, 160520182400, 161161757952, 161798281728, 162429753728, 163056173952,
  163677542400, 164293859072, 164905123968, 165511337088, 166112498432, 166708608000, 167299665792, 167885671808, 168466626048, 169042528512,
  169613379200, 170179178112, 170739925248, 171295620608, 171846264192, 172391856000, 172932396032, 173467884288, 173998320768, 174523705472,
  175044038400, 175559319552, 176069548928, 176574726528, 177074852352, 177569926400, 178059948672, 178544919168, 179024837888, 179499704832,
  179969520000, 180434283392, 180893995008, 181348654848, 181798262912, 182242819200, 182682323712, 183116776448, 183546177408, 183970526592,
  184389824000, 184804069632, 185213263488, 185617405568, 186016495872, 186410534400, 186799521152, 187183456128, 187562339328, 187936170752,
  188304950400, 188668678272, 189027354368, 189380978688, 189729551232, 190073072000, 190411540992, 190744958208, 191073323648, 191396637312,
  191714899200, 192028109312, 192336267648, 192639374208, 192937428992, 193230432000, 193518383232, 193801282688, 194079130368, 194351926272,
  194619670400, 194882362752, 195140003328, 195392592128, 195640129152, 195882614400, 196120047872, 196352429568, 196579759488, 196802037632,
  197019264000, 197231438592, 197438561408, 197640632448, 197837651712, 198029619200, 198216534912, 198398398848, 198575211008, 198746971392,
  198913680000, 199075336832, 199231941888, 199383495168, 199529996672, 199671446400, 199807844352, 199939190528, 200065484928, 200186727552,
  200302918400, 200414057472, 200520144768, 200621180288, 200717164032, 200808096000, 200893976192, 200974804608, 201050581248, 201121306112,
  201186979200, 201247600512, 201303170048, 201353687808, 201399153792, 201439568000, 201474930432, 201505241088, 201530499968, 201550707072,
  201565862400, 201575965952, 201581017728, 201581017728, 201575965952, 201565862400, 201550707072, 201530499968, 201505241088, 201474930432,
  201439568000, 201399153792, 201353687808, 201303170048, 201247600512, 201186979200, 201121306112, 201050581248, 200974804608, 200893976192,
  200808096000, 200717164032, 200621180288, 200520144768, 200414057472, 200302918400, 200186727552, 200065484928, 199939190528, 199807844352,
  199671446400, 199529996672, 199383495168, 199231941888, 199075336832, 198913680000, 198746971392, 198575211008, 198398398848, 198216534912,
  198029619200, 197837651712, 197640632448, 197438561408, 197231438592, 197019264000, 196802037632, 196579759488, 196352429568, 196120047872,
  195882614400, 195640129152, 195392592128, 195140003328, 194882362752, 194619670400, 194351926272, 194079130368, 193801282688, 193518383232,
  193230432000, 192937428992, 192639374208, 192336267648, 192028109312, 191714899200, 191396637312, 191073323648, 190744958208, 190411540992,
  190073072000, 189729551232, 189380978688, 189027354368, 188668678272, 188304950400, 187936170752, 187562339328, 187183456128, 186799521152,
  186410534400, 186016495872, 185617405568, 185213263488, 184804069632, 184389824000, 183970526592, 183546177408, 183116776448, 182682323712,
  182242819200, 181798262912, 181348654848, 180893995008, 180434283392, 179969520000, 179499704832, 179024837888, 178544919168, 178059948672,
  177569926400, 177074852352, 176574726528, 176069548928, 175559319552, 175044038400, 174523705472, 173998320768, 173467884288, 172932396032,
  172391856000, 171846264192, 171295620608, 170739925248, 170179178112, 169613379200, 169042528512, 168466626048, 167885671808, 167299665792,
  166708608000, 166112498432, 165511337088, 164905123968, 164293859072, 163677542400, 163056173952, 162429753728, 161798281728, 161161757952,
  160520182400, 159873555072, 159221875968, 158565145088, 157903362432, 157236528000, 156564641792, 155887703808, 155205714048, 154518672512,
  153826579200, 153129434112, 152427237248, 151719988608, 151007688192, 150290336000, 149567932032, 148840476288, 148107968768, 147370409472,
  146627798400, 145880135552, 145127420928, 144369654528, 143606836352, 142838966400, 142066044672, 141288071168, 140505045888, 139716968832,
  138923840000, 138125659392, 137322427008, 136514142848, 135700806912, 134882419200, 134058979712, 133230488448, 132396945408, 131558350592,
  130714704000, 129866005632, 129012255488, 128153453568, 127289599872, 126420694400, 125546737152, 124667728128, 123783667328, 122894554752,
  122000390400, 121101174272, 120196906368, 119287586688, 118373215232, 117453792000, 116529316992, 115599790208, 114665211648, 113725581312,
  112780899200, 111831165312, 110876379648, 109916542208, 108951652992, 107981712000, 107006719232, 106026674688, 105041578368, 104051430272,
  103056230400, 102055978752, 101050675328, 100040320128, 99024913152, 98004454400, 96978943872, 95948381568, 94912767488, 93872101632,
  92826384000, 91775614592, 90719793408, 89658920448, 88592995712, 87522019200, 86445990912, 85364910848, 84278779008, 83187595392,
  82091360000, 80990072832, 79883733888, 78772343168, 77655900672, 76534406400, 75407860352, 74276262528, 73139612928, 71997911552,
  70851158400, 69699353472, 68542496768, 67380588288, 66213628032, 65041616000, 63864552192, 62682436608, 61495269248, 60303050112,
  59105779200, 57903456512, 56696082048, 55483655808, 54266177792, 53043648000, 51816066432, 50583433088, 49345747968, 48103011072,
  46855222400, 45602381952, 44344489728, 43081545728, 41813549952, 40540502400, 39262403072, 37979251968, 36691049088, 35397794432,
  34099488000, 32796129792, 31487719808, 30174258048, 28855744512, 27532179200, 26203562112, 24869893248, 23531172608, 22187400192,
  20838576000, 19484700032, 18125772288, 16761792768, 15392761472, 14018678400, 12639543552, 11255356928, 9866118528, 8471828352,
  7072486400, 5668092672, 4258647168, 2844149888, 1424600832, 0]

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
[0, 203908363, 407097203, 609566526, 811316338, 1012346645, 1212657453, 1412248770, 1611120602, 1809272957,
  2006705841, 2203419262, 2399413228, 2594687746, 2789242825, 2983078472, 3176194695, 3368591502, 3560268902, 3751226902,
  3941465510, 4130984735, 4319784584, 4507865066, 4695226188, 4881867957, 5067790382, 5252993469, 5437477225, 5621241656,
  5804286769, 5986612570, 6168219064, 6349106256, 6529274150, 6708722750, 6887452060, 7065462081, 7242752816, 7419324265,
  7595176428, 7770309304, 7944722891, 8118417186, 8291392184, 8463647880, 8635184266, 8806001334, 8976099074, 9145477473,
  9314136518, 9482076194, 9649296484, 9815797371, 9981578836, 10146640860, 10310983423, 10474606503, 10637510079, 10799694130,
  10961158633, 11121903565, 11281928905, 11441234630, 11599820717, 11757687144, 11914833889, 12071260931, 12226968249, 12381955822,
  12536223630, 12689771654, 12842599875, 12994708275, 13146096838, 13296765547, 13446714387, 13595943345, 13744452407, 13892241561,
  14039310797, 14185660105, 14331289477, 14476198906, 14620388386, 14763857913, 14906607484, 15048637097, 15189946752, 15330536450,
  15470406193, 15609555986, 15747985834, 15885695744, 16022685725, 16158955787, 16294505941, 16429336201, 16563446582, 16696837100,
  16829507772, 16961458617, 17092689656, 17223200911, 17352992405, 17482064163, 17610416210, 17738048574, 17864961282, 17991154365,
  18116627852, 18241381776, 18365416169, 18488731064, 18611326496, 18733202501, 18854359114, 18974796372, 19094514313, 19213512975,
  19331792396, 19449352616, 19566193674, 19682315609, 19797718461, 19912402271, 20026367078, 20139612922, 20252139842, 20363947878,
  20475037069, 20585407453, 20695059068, 20803991951, 20912206139, 21019701666, 21126478567, 21232536875, 21337876621, 21442497835,
  21546400545, 21649584778, 21752050559, 21853797910, 21954826851, 22055137400, 22154729572, 22253603379, 22351758830, 22449195931,
  22545914685, 22641915090, 22737197142, 22831760832, 22925606147, 23018733069, 23111141575, 23202831637, 23293803222, 23384056292,
  23473590801, 23562406699, 23650503928, 23737882423, 23824542112, 23910482915, 23995704743, 24080207500, 24163991079, 24247055364,
  24329400229, 24411025537, 24491931139, 24572116874, 24651582566, 24730328028, 24808353055, 24885657427, 24962240905, 25038103270,
  25113244319, 25187663868, 25261361748, 25334337807, 25406591908, 25478123935, 25548933783, 25619021361, 25688386593, 25757029417,
  25824949784, 25892147659, 25958623020, 26024375857, 26089406172, 26153713978, 26217299301, 26280162176, 26342302651, 26403720782,
  26464416635, 26524390286, 26583641821, 26642171333, 26699978924, 26757064704, 26813428790, 26869071307, 26923992387, 26978192169,
  27031670797, 27084428421, 27136465197, 27187781287, 27238376856, 27288252074, 27337407115, 27385842157, 27433557382, 27480552979,
  27526829151, 27572386101, 27617224033, 27661343153, 27704743667, 27747425781, 27789389702, 27830635634, 27871163787, 27910974369,
  27950067586, 27988443641, 28026102735, 28063045066, 28099270829, 28134780215, 28169573411, 28203650600, 28237011960, 28269657665,
  28301587883, 28332802776, 28363302500, 28393087206, 28422157039, 28450512138, 28478152634, 28505078650, 28531290299, 28556787685,
  28581570904, 28605640041, 28628995169, 28651636352, 28673563641, 28694777077, 28715276687, 28735062485, 28754134471, 28772492634,
  28790136949, 28807067372, 28823283846, 28838786297, 28853574632, 28867648744, 28881008504, 28893653768, 28905584369, 28916800121,
  28927300818, 28937086230, 28946156105, 28954510168, 28962148119, 28969069632, 28975274355, 28980761909, 28985531885, 28989583845,
  28992917322, 28995531815, 28997426791, 28998601680, 28999055876, 28998788734, 28997799569, 28996087655, 28993652221, 28990492449,
  28986607474, 28981996379, 28976658194, 28970591889, 28963796376, 28956270501, 28948013041, 28939022700, 28929298104, 28918837794,
  28907640218, 28895703725, 28883026555, 28869606825, 28855442519, 28840531467, 28824871326, 28808459540, 28791298232, 28773389570,
  28754735602, 28735338215, 28715199341, 28694320876, 28672705399, 28650354129, 28627268891, 28603451475, 28578903634, 28553627081,
  28527623495, 28500894515, 28473441744, 28445266702, 28416370916, 28386755877, 28356423038, 28325373813, 28293609579, 28261131626,
  28227941256, 28194039731, 28159428276, 28124108076, 28088080228, 28051345840, 28013905981, 27975761681, 27936913930, 27897363679,
  27857111838, 27816159278, 27774506776, 27732155121, 27689105061, 27645357304, 27600912516, 27555771321, 27509934976, 27463405254,
  27416182519, 27368267207, 27319659595, 27270359915, 27220368472, 27169685407, 27118310815, 27066245476, 27013489386, 26960042493,
  26905904697, 26851075850, 26795555754, 26739344161, 26682440905, 26624845635, 26566557947, 26507577386, 26447903579, 26387535960,
  26326473908, 26264716887, 26202264160, 26139115373, 26075269814, 26010726560, 25945484626, 25879542962, 25812900454, 25745556081,
  25677508594, 25608756672, 25539298925, 25469133890, 25398260201, 25326676242, 25254380317, 25181370650, 25107645647, 25033203500,
  24958041913, 24882158920, 24805552366, 24728219827, 24650159096, 24571367522, 24491842745, 24411581852, 24330582114, 24248840604,
  24166354255, 24083119903, 23999134220, 23914393709, 23828894754, 23742633584, 23655606271, 23567808732, 23479236669, 23389885784,
  23299751388, 23208828583, 23117112251, 23024597037, 22931277334, 22837147273, 22742200694, 22646431135, 22549831805, 22452395646,
  22354115102, 22254982198, 22154988507, 22054125100, 21952382496, 21849750607, 21746218665, 21641775172, 21536407710, 21430102872,
  21322846108, 21214621522, 21105411627, 20995196982, 20883955743, 20771662999, 20658289053, 20544439459, 20430122139, 20315323714,
  20200025200, 20084234538, 19967948847, 19851258823, 19733990165, 19616223160, 19497954795, 19379182018, 19259901733, 19140110803,
  19019806045, 18898984234, 18777636194, 18655764513, 18533365822, 18410436705, 18286973694, 18162973270, 18038425670, 17913333467,
  17787692980, 17661500483, 17534752167, 17407437711, 17279559674, 17151114092, 17022096910, 16892504019, 16762331243, 16631574340,
  16500228993, 16368283889, 16235741500, 16102597288, 15968846634, 15834484838, 15699507119, 15563996383, 15428021008, 15291399656,
  15154141939, 15016227578, 14877651072, 14738422209, 14598519901, 14457938355, 14316766687, 14174903705, 14032343228, 13889078980,
  13745104523, 13600413302, 13454998640, 13308870834, 13162005721, 13014396180, 12866034895, 12716932421, 12567063077, 12416419074,
  12265011120, 12112812277, 11959871738, 11806142644, 11651596739, 11496225018, 11340018203, 11182966798, 11025081913, 10866332637,
  10706708688, 10546199526, 10384794270, 10222504232, 10059295398, 9895155911, 9730073583, 9564070156, 9397116480, 9229147172,
  9060202780, 8890256832, 8719272213, 8547274782, 8374204379, 8200096428, 8024876534, 7848565897, 7671135727, 7492565200,
  7312838406, 7131931072, 6949817721, 6766479455, 6581892640, 6396032777, 6208876141, 6020390421, 5830571581, 5639364290,
  5446736719, 5252655310, 5057084329, 4859985581, 4661319286, 4461041889, 4259107965, 4055468175, 3850081073, 3642874795,
  3433787543, 3222752288, 3009695508, 2794536514, 2577186881, 2357548047, 2135514452, 1910955001, 1683728729, 1453673534,
  1220599830, 984285096, 744457672, 500785780, 252848953, 0]

private def eVec130 : List Nat :=
[0, 7921477, 15820975, 23698299, 31553253, 39385643, 47195277, 54981963, 62745511, 70485732,
  78202439, 85895446, 93564567, 101209618, 108830418, 116426785, 123998539, 131545502, 139067497, 146564347,
  154035877, 161481915, 168902288, 176296825, 183665358, 191007717, 198323735, 205613248, 212876090, 220112099,
  227321112, 234502970, 241657514, 248784585, 255884026, 262955683, 269999402, 277015029, 284002414, 290961407,
  297891858, 304793620, 311666547, 318510495, 325325318, 332110876, 338867026, 345593630, 352290549, 358957645,
  365594783, 372201828, 378778647, 385325108, 391841081, 398326435, 404781043, 411204779, 417597517, 423959134,
  430289506, 436588513, 442856034, 449091952, 455296149, 461468509, 467608919, 473717265, 479793436, 485837322,
  491848814, 497827804, 503774187, 509687858, 515568714, 521416654, 527231576, 533013382, 538761975, 544477258,
  550159137, 555807518, 561422310, 567003421, 572550763, 578064249, 583543791, 588989305, 594400707, 599777916,
  605120850, 610429430, 615703579, 620943219, 626148276, 631318676, 636454346, 641555215, 646621214, 651652274,
  656648329, 661609312, 666535161, 671425811, 676281201, 681101272, 685885964, 690635220, 695348983, 700027200,
  704669816, 709276779, 713848039, 718383546, 722883251, 727347109, 731775072, 736167097, 740523141, 744843162,
  749127120, 753374974, 757586688, 761762225, 765901548, 770004625, 774071421, 778101906, 782096048, 786053819,
  789975189, 793860134, 797708625, 801520640, 805296155, 809035148, 812737598, 816403485, 820032790, 823625497,
  827181588, 830701049, 834183866, 837630025, 841039516, 844412327, 847748448, 851047872, 854310591, 857536599,
  860725890, 863878461, 866994309, 870073430, 873115826, 876121495, 879090439, 882022660, 884918161, 887776946,
  890599022, 893384393, 896133067, 898845053, 901520359, 904158995, 906760974, 909326306, 911855006, 914347086,
  916802562, 919221450, 921603766, 923949528, 926258754, 928531465, 930767680, 932967421, 935130710, 937257570,
  939348028, 941402111, 943419848, 945401270, 947346410, 949255302, 951127981, 952964486, 954764855, 956529128,
  958257349, 959949560, 961605806, 963226135, 964810593, 966359230, 967872097, 969349246, 970790730, 972196603,
  973566922, 974901743, 976201125, 977465127, 978693811, 979887237, 981045469, 982168572, 983256609, 984309649,
  985327757, 986311002, 987259455, 988173184, 989052262, 989896761, 990706754, 991482315, 992223519, 992930443,
  993603163, 994241756, 994846303, 995416880, 995953570, 996456452, 996925609, 997361122, 997763075, 998131551,
  998466636, 998768415, 999036972, 999272396, 999474772, 999644189, 999780735, 999884500, 999955572, 999994042,
  1000000000, 999973538, 999914747, 999823720, 999700549, 999545328, 999358150, 999139109, 998888300, 998605817,
  998291757, 997946215, 997569288, 997161071, 996721662, 996251159, 995749658, 995217258, 994654058, 994060155,
  993435649, 992780639, 992095225, 991379506, 990633583, 989857556, 989051525, 988215591, 987349856, 986454420,
  985529385, 984574853, 983590925, 982577703, 981535290, 980463789, 979363300, 978233928, 977075775, 975888944,
  974673537, 973429659, 972157411, 970856898, 969528224, 968171490, 966786802, 965374263, 963933976, 962466045,
  960970575, 959447668, 957897429, 956319961, 954715369, 953083757, 951425228, 949739887, 948027837, 946289182,
  944524026, 942732473, 940914627, 939070592, 937200472, 935304369, 933382388, 931434633, 929461302, 927462591,
  925438696, 923389810, 921316126, 919217834, 917095124, 914948184, 912777199, 910582356, 908363837, 906121824,
  903856499, 901568040, 899256626, 896922433, 894565636, 892186409, 889784926, 887361356, 884915870, 882448636,
  879959823, 877449595, 874918117, 872365553, 869792066, 867197815, 864582962, 861947663, 859292077, 856616360,
  853920666, 851205150, 848469962, 845715256, 842941181, 840147886, 837335519, 834504226, 831654154, 828785446,
  825898246, 822992697, 820068939, 817127112, 814167356, 811189808, 808194606, 805181884, 802151778, 799104422,
  796039948, 792958488, 789860172, 786745131, 783613492, 780465384, 777300933, 774120266, 770923505, 767710777,
  764482202, 761237904, 757978003, 754702619, 751411872, 748105879, 744784757, 741448624, 738097595, 734731783,
  731351303, 727956268, 724546790, 721122980, 717684947, 714232802, 710766653, 707286608, 703792773, 700285255,
  696764158, 693229588, 689681649, 686120442, 682546070, 678958634, 675358234, 671744972, 668118944, 664480250,
  660828987, 657165252, 653489140, 649800747, 646100167, 642387495, 638662822, 634926242, 631177845, 627417724,
  623645967, 619862665, 616067907, 612261780, 608444371, 604615769, 600776058, 596925324, 593063653, 589191128,
  585307832, 581413849, 577509260, 573594148, 569668593, 565732676, 561786476, 557830073, 553863544, 549886968,
  545900422, 541903983, 537897727, 533881729, 529856065, 525820808, 521776033, 517731258, 513686483, 509641708,
  505596933, 501552158, 497507383, 493462608, 489417833, 485373058, 481328283, 477283508, 473238733, 469193958,
  465149183, 461104408, 457059633, 453014858, 448970083, 444925308, 440880533, 436835758, 432790983, 428746208,
  424701433, 420656658, 416611883, 412567108, 408522333, 404477558, 400432783, 396388008, 392343233, 388298458,
  384253683, 380208908, 376164133, 372119358, 368074583, 364029808, 359985033, 355940258, 351895483, 347850708,
  343805933, 339761158, 335716383, 331671608, 327626833, 323582058, 319537283, 315492508, 311447733, 307402958,
  303358183, 299313408, 295268633, 291223858, 287179083, 283134308, 279089533, 275044758, 270999983, 266955208,
  262910433, 258865658, 254820883, 250776108, 246731333, 242686558, 238641783, 234597008, 230552232, 226507456,
  222462680, 218417904, 214373128, 210328352, 206283576, 202238800, 198194024, 194149248, 190104472, 186059696,
  182014920, 177970144, 173925368, 169880592, 165835816, 161791040, 157746264, 153701488, 149656712, 145611936,
  141567160, 137522384, 133477608, 129432832, 125388056, 121343280, 117298504, 113253728, 109208952, 105164176,
  101119400, 97074624, 93029848, 88985072, 84940296, 80895520, 76850744, 72805968, 68761192, 64716416,
  60671640, 56626864, 52582088, 48537312, 44492536, 40447760, 36402984, 32358208, 28313432, 24268656,
  20223880, 16179104, 12134328, 8089552, 4044776, 0]

private def u130 : List Nat :=
[0, 203908364, 407097204, 609566527, 811316339, 1012346646, 1212657454, 1412248771, 1611120603, 1809272958,
  2006705842, 2203419263, 2399413229, 2594687747, 2789242826, 2983078473, 3176194696, 3368591503, 3560268903, 3751226903,
  3941465511, 4130984736, 4319784585, 4507865067, 4695226189, 4881867958, 5067790383, 5252993470, 5437477226, 5621241657,
  5804286770, 5986612571, 6168219065, 6349106257, 6529274151, 6708722751, 6887452061, 7065462082, 7242752817, 7419324266,
  7595176429, 7770309305, 7944722892, 8118417187, 8291392185, 8463647881, 8635184267, 8806001335, 8976099075, 9145477474,
  9314136519, 9482076195, 9649296485, 9815797372, 9981578837, 10146640861, 10310983424, 10474606504, 10637510080, 10799694131,
  10961158634, 11121903566, 11281928906, 11441234631, 11599820718, 11757687145, 11914833890, 12071260932, 12226968250, 12381955823,
  12536223631, 12689771655, 12842599876, 12994708276, 13146096839, 13296765548, 13446714388, 13595943346, 13744452408, 13892241562,
  14039310798, 14185660106, 14331289478, 14476198907, 14620388387, 14763857914, 14906607485, 15048637098, 15189946753, 15330536451,
  15470406194, 15609555987, 15747985835, 15885695745, 16022685726, 16158955788, 16294505942, 16429336202, 16563446583, 16696837101,
  16829507773, 16961458618, 17092689657, 17223200912, 17352992406, 17482064164, 17610416211, 17738048575, 17864961283, 17991154366,
  18116627853, 18241381777, 18365416170, 18488731065, 18611326497, 18733202502, 18854359115, 18974796373, 19094514314, 19213512976,
  19331792397, 19449352617, 19566193675, 19682315610, 19797718462, 19912402272, 20026367079, 20139612923, 20252139843, 20363947879,
  20475037070, 20585407454, 20695059069, 20803991952, 20912206140, 21019701667, 21126478568, 21232536876, 21337876622, 21442497836,
  21546400546, 21649584779, 21752050560, 21853797911, 21954826852, 22055137401, 22154729573, 22253603380, 22351758831, 22449195932,
  22545914686, 22641915091, 22737197143, 22831760833, 22925606148, 23018733070, 23111141576, 23202831638, 23293803223, 23384056293,
  23473590802, 23562406700, 23650503929, 23737882424, 23824542113, 23910482916, 23995704744, 24080207501, 24163991080, 24247055365,
  24329400230, 24411025538, 24491931140, 24572116875, 24651582567, 24730328029, 24808353056, 24885657428, 24962240906, 25038103271,
  25113244320, 25187663869, 25261361749, 25334337808, 25406591909, 25478123936, 25548933784, 25619021362, 25688386594, 25757029418,
  25824949785, 25892147660, 25958623021, 26024375858, 26089406173, 26153713979, 26217299302, 26280162177, 26342302652, 26403720783,
  26464416636, 26524390287, 26583641822, 26642171334, 26699978925, 26757064705, 26813428791, 26869071308, 26923992388, 26978192170,
  27031670798, 27084428422, 27136465198, 27187781288, 27238376857, 27288252075, 27337407116, 27385842158, 27433557383, 27480552980,
  27526829152, 27572386102, 27617224034, 27661343154, 27704743668, 27747425782, 27789389703, 27830635635, 27871163788, 27910974370,
  27950067587, 27988443642, 28026102736, 28063045067, 28099270830, 28134780216, 28169573412, 28203650601, 28237011961, 28269657666,
  28301587884, 28332802777, 28363302501, 28393087207, 28422157040, 28450512139, 28478152635, 28505078651, 28531290300, 28556787686,
  28581570905, 28605640042, 28628995170, 28651636353, 28673563642, 28694777078, 28715276688, 28735062486, 28754134472, 28772492635,
  28790136950, 28807067373, 28823283847, 28838786298, 28853574633, 28867648745, 28881008505, 28893653769, 28905584370, 28916800122,
  28927300819, 28937086231, 28946156106, 28954510169, 28962148120, 28969069633, 28975274356, 28980761910, 28985531886, 28989583846,
  28992917323, 28995531816, 28997426792, 28998601681, 28999055877, 28998788735, 28997799570, 28996087656, 28993652222, 28990492450,
  28986607475, 28981996380, 28976658195, 28970591890, 28963796377, 28956270502, 28948013042, 28939022701, 28929298105, 28918837795,
  28907640219, 28895703726, 28883026556, 28869606826, 28855442520, 28840531468, 28824871327, 28808459541, 28791298233, 28773389571,
  28754735603, 28735338216, 28715199342, 28694320877, 28672705400, 28650354130, 28627268892, 28603451476, 28578903635, 28553627082,
  28527623496, 28500894516, 28473441745, 28445266703, 28416370917, 28386755878, 28356423039, 28325373814, 28293609580, 28261131627,
  28227941257, 28194039732, 28159428277, 28124108077, 28088080229, 28051345841, 28013905982, 27975761682, 27936913931, 27897363680,
  27857111839, 27816159279, 27774506777, 27732155122, 27689105062, 27645357305, 27600912517, 27555771322, 27509934977, 27463405255,
  27416182520, 27368267208, 27319659596, 27270359916, 27220368473, 27169685408, 27118310816, 27066245477, 27013489387, 26960042494,
  26905904698, 26851075851, 26795555755, 26739344162, 26682440906, 26624845636, 26566557948, 26507577387, 26447903580, 26387535961,
  26326473909, 26264716888, 26202264161, 26139115374, 26075269815, 26010726561, 25945484627, 25879542963, 25812900455, 25745556082,
  25677508595, 25608756673, 25539298926, 25469133891, 25398260202, 25326676243, 25254380318, 25181370651, 25107645648, 25033203501,
  24958041914, 24882158921, 24805552367, 24728219828, 24650159097, 24571367523, 24491842746, 24411581853, 24330582115, 24248840605,
  24166354256, 24083119904, 23999134221, 23914393710, 23828894755, 23742633585, 23655606272, 23567808733, 23479236670, 23389885785,
  23299751389, 23208828584, 23117112252, 23024597038, 22931277335, 22837147274, 22742200695, 22646431136, 22549831806, 22452395647,
  22354115103, 22254982199, 22154988508, 22054125101, 21952382497, 21849750608, 21746218666, 21641775173, 21536407711, 21430102873,
  21322846109, 21214621523, 21105411628, 20995196983, 20883955744, 20771663000, 20658289054, 20544439460, 20430122140, 20315323715,
  20200025201, 20084234539, 19967948848, 19851258824, 19733990166, 19616223161, 19497954796, 19379182019, 19259901734, 19140110804,
  19019806046, 18898984235, 18777636195, 18655764514, 18533365823, 18410436706, 18286973695, 18162973271, 18038425671, 17913333468,
  17787692981, 17661500484, 17534752168, 17407437712, 17279559675, 17151114093, 17022096911, 16892504020, 16762331244, 16631574341,
  16500228994, 16368283890, 16235741501, 16102597289, 15968846635, 15834484839, 15699507120, 15563996384, 15428021009, 15291399657,
  15154141940, 15016227579, 14877651073, 14738422210, 14598519902, 14457938356, 14316766688, 14174903706, 14032343229, 13889078981,
  13745104524, 13600413303, 13454998641, 13308870835, 13162005722, 13014396181, 12866034896, 12716932422, 12567063078, 12416419075,
  12265011121, 12112812278, 11959871739, 11806142645, 11651596740, 11496225019, 11340018204, 11182966799, 11025081914, 10866332638,
  10706708689, 10546199527, 10384794271, 10222504233, 10059295399, 9895155912, 9730073584, 9564070157, 9397116481, 9229147173,
  9060202781, 8890256833, 8719272214, 8547274783, 8374204380, 8200096429, 8024876535, 7848565898, 7671135728, 7492565201,
  7312838407, 7131931073, 6949817722, 6766479456, 6581892641, 6396032778, 6208876142, 6020390422, 5830571582, 5639364291,
  5446736720, 5252655311, 5057084330, 4859985582, 4661319287, 4461041890, 4259107966, 4055468176, 3850081074, 3642874796,
  3433787544, 3222752289, 3009695509, 2794536515, 2577186882, 2357548048, 2135514453, 1910955002, 1683728730, 1453673535,
  1220599831, 984285097, 744457673, 500785781, 252848954, 0]

private def c170_out : List Nat :=
[0, 174719010, 348823938, 522314707, 695191239, 867453458, 1039101287, 1210134649, 1380553469, 1550357669,
  1719547174, 1888121907, 2056081792, 2223426752, 2390156710, 2556271589, 2721771311, 2886655798, 3050924971, 3214578751,
  3377617058, 3540039811, 3701846928, 3863038327, 4023613924, 4183573634, 4342917371, 4501645047, 4659756574, 4817251861,
  4974130816, 5130393344, 5286039351, 5441068738, 5595481406, 5749277252, 5902456172, 6055018059, 6206962803, 6358290291,
  6509000408, 6659093035, 6808568050, 6957425327, 7105664737, 7253286147, 7400289419, 7546674412, 7692440979, 7837588968,
  7982118224, 8126028584, 8269319880, 8411991938, 8554044578, 8695477612, 8836290844, 8976484071, 9116057081, 9255009672,
  9393341652, 9531052842, 9668143076, 9804612197, 9940460059, 10075686524, 10210291463, 10344274757, 10477636296, 10610375977,
  10742493708, 10873989403, 11004862985, 11135114385, 11264743542, 11393750403, 11522134921, 11649897058, 11777036783, 11903554071,
  12029448904, 12154721271, 12279371168, 12403398597, 12526803567, 12649586094, 12771746199, 12893283909, 13014199257, 13134492281,
  13254163025, 13373211536, 13491637869, 13609442081, 13726624236, 13843184401, 13959122648, 14074439054, 14189133699, 14303206668,
  14416658049, 14529487936, 14641696424, 14753283613, 14864249605, 14974594508, 15084318432, 15193421488, 15301903791, 15409765458,
  15517006609, 15623627366, 15729627854, 15835008199, 15939768529, 16043908975, 16147429668, 16250330742, 16352612332, 16454274573,
  16555317602, 16655741557, 16755546577, 16854732801, 16953300368, 17051249419, 17148580094, 17245292534, 17341386878, 17436863267,
  17531721840, 17625962737, 17719586096, 17812592055, 17904980751, 17996752319, 18087906894, 18178444608, 18268365593, 18357669982,
  18446357911, 18534429514, 18621884922, 18708724264, 18794947666, 18880555250, 18965547135, 19049923437, 19133684271, 19216829748,
  19299359975, 19381275055, 19462575086, 19543260162, 19623330370, 19702785795, 19781626516, 19859852607, 19937464135, 20014461162,
  20090843745, 20166611935, 20241765776, 20316305306, 20390230558, 20463541559, 20536238327, 20608320875, 20679789206, 20750643316,
  20820883194, 20890508819, 20959520162, 21027917184, 21095699839, 21162868070, 21229421810, 21295360984, 21360685504, 21425395274,
  21489490187, 21552970124, 21615834953, 21678084532, 21739718705, 21800737305, 21861140150, 21920927046, 21980097785, 22038652143,
  22096589883, 22153910751, 22210614479, 22266700781, 22322169355, 22377019881, 22431252021, 22484865419, 22537859699, 22590234464,
  22641989298, 22693123763, 22743637398, 22793529719, 22842800218, 22891448360, 22939473585, 22986875305, 23033652903, 23079805731,
  23125333111, 23170234330, 23214508641, 23258155259, 23301173362, 23343562084, 23385320516, 23426447702, 23466942637, 23506804261,
  23546031456, 23584623041, 23622577767, 23659894308, 23696571254, 23732607101, 23768000236, 23802748914, 23836854644, 23870318918,
  23903143569, 23935330580, 23966881368, 23997797330, 24028079819, 24057730195, 24086749799, 24115139952, 24142901957, 24170037072,
  24196546562, 24222431673, 24247693632, 24272333647, 24296352881, 24319752450, 24342533505, 24364697234, 24386244694, 24407176898,
  24427494948, 24447199901, 24466292822, 24484774897, 24502647094, 24519910335, 24536565550, 24552613708, 24568055699, 24582892395,
  24597124648, 24610753291, 24623779135, 24636203004, 24648025701, 24659247978, 24669870568, 24679894214, 24689319639, 24698147610,
  24706378808, 24714013801, 24721053198, 24727497589, 24733348094, 24738604800, 24743268266, 24747339031, 24750817612, 24753704506,
  24756000186, 24757705106, 24758819697, 24759344334, 24759279405, 24758625275, 24757382288, 24755550765, 24753131004, 24750123245,
  24746527740, 24742344720, 24737574390, 24732216934, 24726272472, 24719741140, 24712623049, 24704918285, 24696626911, 24687748963,
  24678284454, 24668233369, 24657595629, 24646371168, 24634559894, 24622161690, 24609176410, 24595603882, 24581444421, 24566698745,
  24551366499, 24535447387, 24518940995, 24501846881, 24484164661, 24465893829, 24447033850, 24427584715, 24407545820, 24386916527,
  24365696167, 24343884035, 24321479393, 24298481467, 24274889549, 24250702792, 24225920312, 24200541188, 24174564567, 24147989448,
  24120814791, 24093039625, 24064662827, 24035683569, 24006100751, 23975913116, 23945119359, 23913718129, 23881708027, 23849087728,
  23815855732, 23782010487, 23747550389, 23712473779, 23676779074, 23640464501, 23603528226, 23565968355, 23527783133, 23488970644,
  23449528598, 23409454957, 23368747538, 23327403955, 23285421986, 23242799068, 23199532863, 23155620607, 23111059678, 23065847300,
  23019980590, 22973456588, 22926272209, 22878424236, 22829909360, 22780724151, 22730865055, 22680328400, 22629110345, 22577207048,
  22524614362, 22471327978, 22417343415, 22362656007, 22307260890, 22251152995, 22194327026, 22136777450, 22078498476, 22019484102,
  21959727937, 21899223265, 21837963013, 21775939717, 21713145479, 21649571928, 21585210158, 21520050694, 21454083343, 21387297137,
  21319680217, 21251219671, 21181901347, 21111709564, 21040626761, 20968632965, 20895704135, 20822387504, 20748681332, 20674645458,
  20600307128, 20525571920, 20450438032, 20374899375, 20298958375, 20222613172, 20145861885, 20068702615, 19991129053, 19913143651,
  19834744449, 19755929464, 19676696695, 19597039597, 19516951539, 19436439565, 19355510801, 19274144635, 19192334210, 19110096072,
  19027423330, 18944318522, 18860803339, 18776842005, 18692427376, 18607561944, 18522253136, 18436488747, 18350266347, 18263583468,
  18176437632, 18088826319, 18000752083, 17912212376, 17823199444, 17733710631, 17643748525, 17553310437, 17462404288, 17371016695,
  17279128672, 17186748157, 17093872267, 17000591694, 16906732135, 16812373874, 16717513895, 16622149142, 16526276518, 16429892881,
  16332995046, 16235579784, 16137637916, 16039172026, 15940178743, 15840654647, 15740596266, 15640000077, 15538856315, 15437167548,
  15334930091, 15232140215, 15128794108, 15024881443, 14920404776, 14815360139, 14709743471, 14603550660, 14496777526, 14389419822,
  14281473227, 14172926421, 14063781874, 13954035041, 13843681300, 13732715945, 13621134189, 13509018933, 13396438550, 13283211695,
  13169347976, 13054827107, 12939643582, 12823807182, 12707296813, 12590106675, 12472325878, 12353853223, 12234682522, 12114807492,
  11994221688, 11872918547, 11750891383, 11628150487, 11504671687, 11380447854, 11255471663, 11129753660, 11003268156, 10876007351,
  10747981943, 10619164985, 10489605660, 10359257097, 10228091031, 10096098444, 9963270047, 9829596332, 9695088396, 9559715314,
  9423466792, 9286332276, 9148300870, 9009383871, 8869547249, 8728779132, 8587067315, 8444433522, 8300848584, 8156247100,
  8010669598, 7864089585, 7716469924, 7567836452, 7418128984, 7267382920, 7115523838, 6962572912, 6808501322, 6653288213,
  6496917644, 6339365307, 6180605689, 6020619854, 5859384127, 5696873965, 5533065598, 5367926665, 5201453077, 5033589446,
  4864303882, 4693562761, 4521330277, 4347568158, 4172236539, 3995291772, 3816688329, 3636376758, 3454315487, 3270432513,
  3084665878, 2896948376, 2707206279, 2515358663, 2321316826, 2124981881, 1926247877, 1724983243, 1521046416, 1314274526,
  1104476965, 891429779, 674859160, 454429747, 229713912, 0]

private def c171_out : List Nat :=
[0, 170544533, 340490340, 509837410, 678585733, 846735299, 1014286096, 1181238112, 1347591334, 1513345749,
  1678501343, 1843058100, 2007016004, 2170375038, 2333135184, 2495296422, 2656858732, 2817822091, 2978186476, 3137951862,
  3297118223, 3455685530, 3613653753, 3771022860, 3927792818, 4083963591, 4239535141, 4394507428, 4548880409, 4702654040,
  4855828273, 5008403057, 5160378340, 5311754066, 5462530175, 5612706606, 5762283292, 5911260164, 6059637150, 6207414172,
  6354591150, 6501167999, 6647144629, 6792520946, 6937296850, 7081472238, 7225047000, 7368021021, 7510394179, 7652166347,
  7793337390, 7933907168, 8073875531, 8213242323, 8352007378, 8490170521, 8627731587, 8764690420, 8901046873, 9036800810,
  9171952107, 9306500649, 9440446328, 9573789045, 9706528708, 9838665235, 9970198549, 10101128583, 10231455275, 10361178572,
  10490298428, 10618814803, 10746727664, 10874036985, 11000742746, 11126844934, 11252343541, 11377238566, 11501530014, 11625217894,
  11748302222, 11870783020, 11992660315, 12113934141, 12234604535, 12354671539, 12474135201, 12592995573, 12711252711, 12828906675,
  12945957530, 13062405345, 13178250192, 13293492147, 13408131290, 13522167705, 13635601478, 13748432700, 13860661464, 13972287867,
  14083312008, 14193733988, 14303553912, 14412771889, 14521388029, 14629402443, 14736815244, 14843626548, 14949836473, 15055445137,
  15160452661, 15264859168, 15368664780, 15471869622, 15574473820, 15676477500, 15777880789, 15878683815, 15978886706, 16078489591,
  16177492599, 16275895858, 16373699498, 16470903647, 16567508433, 16663513985, 16758920429, 16853727893, 16947936502, 17041546380,
  17134557652, 17226970439, 17318784863, 17410001043, 17500619096, 17590639138, 17680061282, 17768885643, 17857112339, 17944741485,
  18031773193, 18118207572, 18204044727, 18289284760, 18373927769, 18457973848, 18541423091, 18624275587, 18706531421, 18788190672,
  18869253416, 18949719723, 19029589657, 19108863279, 19187540643, 19265621798, 19343106787, 19419995648, 19496288412, 19571985103,
  19647085740, 19721590334, 19795498893, 19868811416, 19941527895, 20013648315, 20085172653, 20156100876, 20226432946, 20296168814,
  20365308422, 20433851704, 20501798585, 20569148979, 20635902791, 20702059916, 20767620238, 20832583631, 20896949958, 20960719071,
  21023890808, 21086464998, 21148441455, 21209819981, 21270600365, 21330782383, 21390365795, 21449350349, 21507735776, 21565521793,
  21622708100, 21679294382, 21735280306, 21790665521, 21845449660, 21899632335, 21953213139, 22006191646, 22058567409, 22110339960,
  22161508807, 22212073436, 22262033309, 22311387861, 22360136502, 22408278614, 22455813550, 22502740633, 22549059155, 22594768375,
  22639867517, 22684355767, 22728232274, 22771496144, 22814146441, 22856182182, 22897602333, 22938405809, 22978591465, 23018158096,
  23057104426, 23095429106, 23133130703, 23170207690, 23206658432, 23242481164, 23277677301, 23312248240, 23346195358, 23379520376,
  23412225163, 23444311025, 23475779250, 23506631083, 23536867775, 23566490561, 23595500655, 23623899255, 23651687514, 23678866592,
  23705437633, 23731401760, 23756760080, 23781513654, 23805663498, 23829210664, 23852156238, 23874501181, 23896246408, 23917392924,
  23937941689, 23957893672, 23977249963, 23996011436, 24014178919, 24031753250, 24048735304, 24065125881, 24080925761, 24096135706,
  24110756458, 24124788741, 24138233289, 24151090817, 24163361990, 24175047455, 24186147869, 24196663869, 24206596136, 24215945269,
  24224711751, 24232896109, 24240498850, 24247521010, 24253962597, 24259824091, 24265105949, 24269808610, 24273932490, 24277477986,
  24280445473, 24282835306, 24284647783, 24285883216, 24286541895, 24286624089, 24286130045, 24285059987, 24283414082, 24281192510,
  24278395429, 24275022974, 24271075257, 24266552329, 24261454255, 24255781077, 24249532813, 24242709458, 24235310980, 24227337324,
  24218788410, 24209664092, 24199964240, 24189688697, 24178837280, 24167409781, 24155405964, 24142826079, 24129670775, 24115939636,
  24101632306, 24086748311, 24071287148, 24055248374, 24038631426, 24021435710, 24003661156, 23985307103, 23966372859, 23946857697,
  23926760857, 23906081547, 23884818938, 23862972268, 23840540637, 23817523110, 23793918712, 23769726538, 23744945536, 23719574616,
  23693612757, 23667058785, 23639911822, 23612170720, 23583834172, 23554900828, 23525369290, 23495238112, 23464505923, 23433171178,
  23401232281, 23368687584, 23335535385, 23301774058, 23267401786, 23232416695, 23196816851, 23160600456, 23123765554, 23086309817,
  23048231168, 23009527388, 22970196052, 22930234901, 22889641338, 22848412987, 22806547052, 22764040876, 22720891650, 22677096459,
  22632652312, 22587556092, 22541804553, 22495394357, 22448322045, 22400584037, 22352176634, 22303095970, 22253338177, 22202899085,
  22151774364, 22099959511, 22047449840, 21994240470, 21940326314, 21885702060, 21830362160, 21774300811, 21717511999, 21659989326,
  21601726067, 21542715145, 21482949092, 21422420012, 21361119534, 21299038760, 21236168224, 21172497745, 21108016374, 21042712273,
  20976572561, 20909583120, 20841728314, 20772990638, 20703350188, 20632783015, 20561829773, 20490488730, 20418758146, 20346697860,
  20274335117, 20201575497, 20128417197, 20054854128, 19980888716, 19906519101, 19831743402, 19756559720, 19680961746, 19604951932,
  19528528318, 19451688921, 19374431740, 19296750230, 19218637760, 19140101374, 19061148198, 18981757620, 18901922782, 18821660232,
  18740963077, 18659833857, 18578294262, 18496308516, 18413869475, 18330979631, 18247646411, 18163857610, 18079610798, 17994903506,
  17909733258, 17824097533, 17737998885, 17651434766, 17564397422, 17476884197, 17388897679, 17300435179, 17211504618, 17122092613,
  17032180178, 16941775251, 16850874949, 16759569964, 16667685993, 16575303319, 16482418928, 16389029763, 16295132727, 16200724678,
  16105802431, 16010362757, 15914396477, 15817906175, 15720888480, 15623339972, 15525257179, 15426636578, 15327468404, 15227755225,
  15127493356, 15026679068, 14925308549, 14823371472, 14720870393, 14617801343, 14514160263, 14409943040, 14305145494, 14199763378,
  14093792371, 13987221153, 13880052193, 13772280948, 13663902795, 13554913028, 13445306860, 13335167192, 13224562397, 13113311130,
  13001422999, 12888877718, 12775669781, 12661808969, 12547274188, 12432059638, 12316254429, 12199757362, 12082562249, 11964662807,
  11846052591, 11726725038, 11606673462, 11485908154, 11364404942, 11242156697, 11119156094, 10995413679, 10870903763, 10745618546,
  10619568726, 10492727356, 10365143619, 10236770644, 10107580166, 9977563167, 9846710358, 9715012231, 9582479883, 9449082389,
  9314809455, 9179650527, 9043594709, 8906653298, 8768792264, 8629999735, 8490263506, 8349605301, 8207995951, 8065370055,
  7921768141, 7777163715, 7631519642, 7484861758, 7337129878, 7188359402, 7038475908, 6887500570, 6735404567, 6582167046,
  6427772065, 6272195316, 6115411286, 5957401039, 5798140900, 5637606326, 5475773547, 5312610202, 5148112202, 4982224159,
  4814914183, 4646148650, 4475891754, 4304105223, 4130749192, 3955780013, 3779152158, 3600816175, 3420730492, 3238823106,
  3055032059, 2869290145, 2681523636, 2491651608, 2299585358, 2105226001, 1908467585, 1709178539, 1507217300, 1302420998,
  1094599025, 883527427, 668932396, 450478571, 227738324, 0]

private def c172_m0 : List Nat :=
[0, 168405386, 336219865, 503443455, 670076172, 836118032, 1001569049, 1166429238, 1330698610, 1494377177,
  1657464949, 1819961935, 1981868141, 2143183574, 2303908237, 2464042133, 2623585262, 2782537623, 2940899214, 3098670029,
  3255850061, 3412439301, 3568437737, 3723845356, 3878662141, 4032888073, 4186523130, 4339567288, 4492020520, 4643882795,
  4795154080, 4945834338, 5095923529, 5245421608, 5394328529, 5542644239, 5690368683, 5837501802, 5984043531, 6129993801,
  6275352538, 6420119664, 6564295094, 6707878739, 6850870503, 6993270285, 7135077977, 7276293463, 7416916622, 7556947324,
  7696385431, 7835230796, 7973483264, 8111142687, 8248208927, 8384681854, 8520561347, 8655847294, 8790539596, 8924638160,
  9058142901, 9191053743, 9323370615, 9455093455, 9586222208, 9716756825, 9846697263, 9976043488, 10104795471, 10232953189,
  10360516626, 10487485772, 10613860623, 10739641179, 10864827448, 10989419442, 11113417178, 11236820680, 11359629975, 11481845096,
  11603466082, 11724492976, 11844925826, 11964764684, 12084009607, 12202660655, 12320717892, 12438181386, 12555051210, 12671327438,
  12787010149, 12902099426, 13016595354, 13130498021, 13243807518, 13356523940, 13468647384, 13580177950, 13691115741, 13801460860,
  13911213414, 14020373514, 14128941270, 14236916795, 14344300203, 14451091610, 14557291134, 14662898893, 14767915007, 14872339597,
  14976172784, 15079414692, 15182065444, 15284125164, 15385593977, 15486472007, 15586759380, 15686456220, 15785562653, 15884078803,
  15982004795, 16079340752, 16176086798, 16272243056, 16367809647, 16462786692, 16557174311, 16650972623, 16744181744, 16836801790,
  16928832875, 17020275111, 17111128608, 17201393474, 17291069815, 17380157737, 17468657350, 17556568760, 17643892071, 17730627382,
  17816774789, 17902334385, 17987306259, 18071690496, 18155487179, 18238696388, 18321318197, 18403352675, 18484799887, 18565659893,
  18645932747, 18725618498, 18804717190, 18883228860, 18961153540, 19038491257, 19115242030, 19191405872, 19266982790, 19341972785,
  19416375851, 19490191975, 19563421139, 19636063314, 19708118465, 19779586548, 19850467512, 19920761295, 19990467828, 20059587032,
  20128118819, 20196063090, 20263419739, 20330188647, 20396369686, 20461962717, 20526967591, 20591384146, 20655212208, 20718451593,
  20781102103, 20843163527, 20904635641, 20965518208, 21025810977, 21085513681, 21144626040, 21203147758, 21261078523, 21318418007,
  21375165865, 21431321734, 21486885234, 21541855965, 21596233509, 21650017427, 21703207260, 21755802529, 21807802731, 21859207340,
  21910015807, 21960227556, 22009841985, 22058858467, 22107276343, 22155094927, 22202313500, 22248931312, 22294947577, 22340361472,
  22385172137, 22429378670, 22472980126, 22515975515, 22558363796, 22600143876, 22641314606, 22681874773, 22721823097, 22761158225,
  22799878720, 22837983052, 22875469586, 22912336556, 22948585330, 22984217257, 23019233669, 23053635880, 23087425544, 23120604464,
  23153173883, 23185135027, 23216489079, 23247237229, 23277380650, 23306920497, 23335857907, 23364193974, 23391929800, 23419066469,
  23445605047, 23471546582, 23496892079, 23521642497, 23545798831, 23569362112, 23592333245, 23614713090, 23636502597, 23657702673,
  23678314232, 23698338310, 23717775728, 23736627262, 23754893697, 23772575858, 23789674492, 23806190329, 23822124081, 23837476440,
  23852248079, 23866439684, 23880051921, 23893085407, 23905540740, 23917418530, 23928719367, 23939443884, 23949592633, 23959166052,
  23968164622, 23976588806, 23984439590, 23991716941, 23998421295, 24004553065, 24010112646, 24015100412, 24019516716, 24023361891,
  24026636250, 24029340049, 24031473559, 24033037029, 24034030688, 24034454742, 24034309376, 24033594717, 24032310906, 24030458062,
  24028036282, 24025045639, 24021486147, 24017357834, 24012660705, 24007394742, 24001559902, 23995156118, 23988183299, 23980641330,
  23972530031, 23963849236, 23954598755, 23944778371, 23934387842, 23923426899, 23911895756, 23899795024, 23887124257, 23873883065,
  23860070945, 23845687363, 23830731846, 23815203801, 23799102604, 23782428153, 23765179759, 23747356701, 23728958224, 23709983542,
  23690431834, 23670302245, 23649593986, 23628306130, 23606437716, 23583987745, 23560955286, 23537339262, 23513138559, 23488352131,
  23462978781, 23437017606, 23410467434, 23383326937, 23355594742, 23327269429, 23298349533, 23268833659, 23238720243, 23208007670,
  23176694271, 23144778326, 23112258189, 23079132025, 23045397943, 23011053990, 22976098352, 22940529055, 22904343757, 22867540365,
  22830116644, 22792070155, 22753398626, 22714099446, 22674170226, 22633608158, 22592410573, 22550574650, 22508097465, 22464976016,
  22421207178, 22376787696, 22331714223, 22285983295, 22239591325, 22192534608, 22144809274, 22096411450, 22047336964, 21997581483,
  21947140504, 21896009342, 21844183116, 21791656742, 21738424913, 21684482086, 21629822464, 21574440041, 21518328429, 21461480916,
  21403890437, 21345549542, 21286450352, 21226584519, 21165943167, 21104516858, 21042295442, 20979268006, 20915422754, 20850746849,
  20785226227, 20718845314, 20651586677, 20583430498, 20514352937, 20444891011, 20375043016, 20304807220, 20234181883, 20163226844,
  20091969349, 20020314976, 19948261923, 19875804102, 19802943937, 19729679569, 19656009117, 19581930682, 19507437955, 19432533388,
  19357215021, 19281480871, 19205328937, 19128752674, 19051745451, 18974314312, 18896466383, 18818181052, 18739451462, 18660294159,
  18580702252, 18500678279, 18420243931, 18339363432, 18258029638, 18176245041, 18094017068, 18011333514, 17928191949, 17844589905,
  17760524904, 17675994426, 17591001025, 17505542153, 17419610056, 17333202078, 17246320807, 17158963554, 17071138240, 16982831482,
  16894024294, 16804724614, 16714929559, 16624729821, 16533951097, 16442673671, 16350894527, 16258610609, 16165818820, 16072516018,
  15978699018, 15884364591, 15789503558, 15694118504, 15598206056, 15501762795, 15404785249, 15307269895, 15209206968, 15110599036,
  15011442414, 14911733373, 14811468101, 14710636271, 14609240439, 14507276637, 14404740804, 14301628828, 14197936529, 14093659660,
  13988793900, 13883327929, 13777264217, 13670598220, 13563325314, 13455440794, 13346939873, 13237905452, 13128405904, 13018259884,
  12907477000, 12796036966, 12683934276, 12571178711, 12457749177, 12343639874, 12228939912, 12113548092, 11997458226, 11880664031,
  11763159062, 11644936756, 11525990427, 11406330366, 11285932401, 11164789403, 11042894047, 10920256879, 10796852210, 10672672240,
  10547727667, 10421991544, 10295513054, 10168245326, 10040160095, 9911248343, 9781500781, 9650907901, 9519480800, 9387188553,
  9254020866, 9119967185, 8985016614, 8849180450, 8712424663, 8574737381, 8436106399, 8296553441, 8156049338, 8014528689,
  7872032022, 7728532844, 7583994018, 7438441381, 7291814748, 7144149519, 6995371273, 6845501182, 6694510427, 6542378153,
  6389088419, 6234616917, 6078938134, 5922033134, 5763878242, 5604448915, 5443721383, 5281663285, 5118270532, 4953487736,
  4787283007, 4619622721, 4450471072, 4279789788, 4107539004, 3933675072, 3758152464, 3580921728, 3401941292, 3221139153,
  3038453353, 2853816686, 2667155424, 2478388643, 2287427641, 2094173531, 1898520362, 1700336563, 1499480571, 1295789516,
  1089072790, 879106439, 665616655, 448268077, 226633077, 0]

private def c172_out : List Nat :=
[0, 168402111, 336213327, 503433666, 670063144, 836101777, 1001549581, 1166406568, 1330672752, 1494348143,
  1657432752, 1819926587, 1981829655, 2143141962, 2303863513, 2463994309, 2623534352, 2782483640, 2940842171, 3098609939,
  3255786938, 3412373158, 3568368587, 3723773212, 3878587017, 4032809982, 4186442087, 4339483306, 4491933613, 4643792977,
  4795061364, 4945738738, 5095825058, 5245320281, 5394224359, 5542537241, 5690258871, 5837389189, 5983928132, 6129875630,
  6275231609, 6419995991, 6564168692, 6707749622, 6850738686, 6993135782, 7134940802, 7276153632, 7416774149, 7556802223,
  7696237717, 7835080484, 7973330369, 8110987224, 8248050910, 8384521298, 8520398267, 8655681705, 8790371512, 8924467596,
  9057969873, 9190878265, 9323192703, 9454913124, 9586039473, 9716571701, 9846509766, 9975853632, 10104603271, 10232758661,
  10360319785, 10487286634, 10613659202, 10739437491, 10864621508, 10989211266, 11113206781, 11236608077, 11359415181, 11481628127,
  11603246953, 11724271703, 11844702425, 11964539170, 12083781995, 12202430960, 12320486130, 12437947573, 12554815361, 12671089569,
  12786770276, 12901857564, 13016351518, 13130252227, 13243559782, 13356274277, 13468395810, 13579924481, 13690860391, 13801203645,
  13910954350, 14020112616, 14128678554, 14236652277, 14344033899, 14450823535, 14557021303, 14662627322, 14767641711, 14872064592,
  14975896086, 15079136316, 15181785406, 15283843480, 15385310662, 15486187077, 15586472850, 15686168106, 15785272970, 15883787567,
  15981712021, 16079046456, 16175790996, 16271945763, 16367510878, 16462486463, 16556872637, 16650669519, 16743877226, 16836495874,
  16928525576, 17019966444, 17110818589, 17201082118, 17290757137, 17379843753, 17468342075, 17556252210, 17643574260, 17730308326,
  17816454504, 17902012886, 17986983561, 18071366614, 18155162129, 18238370184, 18320990854, 18403024209, 18484470313, 18565329226,
  18645601002, 18725285690, 18804383334, 18882893972, 18960817635, 19038154349, 19114904134, 19191067004, 19266642965, 19341632017,
  19416034155, 19489849367, 19563077633, 19635718925, 19707773208, 19779240438, 19850120563, 19920413522, 19990119246, 20059237655,
  20127768662, 20195712168, 20263068066, 20329836238, 20396016555, 20461608879, 20526613060, 20591028937, 20654856336, 20718095072,
  20780744947, 20842805751, 20904277259, 20965159235, 21025451426, 21085153567, 21144265378, 21202786562, 21260716807, 21318055785,
  21374803151, 21430958542, 21486521578, 21541491859, 21595868967, 21649652463, 21702841889, 21755436765, 21807436587, 21858840831,
  21909648946, 21959860357, 22009474462, 22058490633, 22106908213, 22154726514, 22201944818, 22248562374, 22294578397, 22339992064,
  22384802514, 22429008846, 22472610115, 22515605330, 22557993450, 22599773383, 22640943979, 22681504025, 22721452242, 22760787276,
  22799507690, 22837611955, 22875098434, 22911965363, 22948214109, 22983846021, 23018862431, 23053264653, 23087054341, 23120233297,
  23152802765, 23184763970, 23216118096, 23246866333, 23277009853, 23306549812, 23335487346, 23363823549, 23391559523, 23418696352,
  23445235102, 23471176821, 23496522513, 23521273138, 23545429690, 23568993201, 23591964576, 23614344674, 23636134446, 23657334798,
  23677946644, 23697971020, 23717408748, 23736260603, 23754527370, 23772209873, 23789308860, 23805825061, 23821759187, 23837111931,
  23851883967, 23866075979, 23879688633, 23892722547, 23905178318, 23917056556, 23928357851, 23939082837, 23949232065, 23958805973,
  23967805042, 23976229735, 23984081038, 23991358918, 23998063810, 24004196128, 24009756267, 24014744600, 24019161481, 24023007243,
  24026282198, 24028986602, 24031120727, 24032684822, 24033679114, 24034103810, 24033959095, 24033245096, 24031961955, 24030109790,
  24027688697, 24024698751, 24021139964, 24017012365, 24012315959, 24007050727, 24001216627, 23994813591, 23987841529, 23980300326,
  23972189801, 23963509788, 23954260097, 23944440512, 23934050790, 23923090662, 23911560342, 23899460442, 23886790514, 23873550170,
  23859738905, 23845356186, 23830401540, 23814874374, 23798774064, 23782100508, 23764853016, 23747030867, 23728633307, 23709659549,
  23690108773, 23669980124, 23649272811, 23627985910, 23606118458, 23583669456, 23560637973, 23537022933, 23512823221, 23488037791,
  23462665446, 23436705282, 23410156129, 23383016658, 23355285495, 23326961222, 23298042372, 23268527551, 23238415195, 23207703688,
  23176391362, 23144476496, 23111957445, 23078832374, 23045099391, 23010756544, 22975802018, 22940233840, 22904049667, 22867247406,
  22829824822, 22791779477, 22753109098, 22713811074, 22673883016, 22633322116, 22592125705, 22550290963, 22507814964, 22464694707,
  22420927067, 22376508789, 22331436526, 22285706814, 22239316066, 22192260577, 22144536476, 22096139891, 22047066649, 21997312418,
  21946872695, 21895742794, 21843917835, 21791392734, 21738162182, 21684220638, 21629562304, 21574181175, 21518070862, 21461224653,
  21403635484, 21345295904, 21286198034, 21226333526, 21165693505, 21104268532, 21042048457, 20979022367, 20915178466, 20850503917,
  20784984656, 20718605109, 20651347843, 20583193040, 20514116860, 20444656315, 20374809700, 20304575284, 20233951327, 20162997668,
  20091741553, 20020088561, 19948036889, 19875580448, 19802721663, 19729458675, 19655789604, 19581712549, 19507221203, 19432318017,
  19357001030, 19281268261, 19205117708, 19128542825, 19051536983, 18974107224, 18896260675, 18817976725, 18739248515, 18660092592,
  18580502065, 18500479473, 18420046506, 18339167387, 18257834973, 18176051756, 18093825163, 18011142989, 17928002805, 17844402141,
  17760338520, 17675809422, 17590817402, 17505359911, 17419429195, 17333022598, 17246142707, 17158786835, 17070962901, 16982657524,
  16893851716, 16804553417, 16714759742, 16624561385, 16533784042, 16442507996, 16350730233, 16258447696, 16165657287, 16072355865,
  15978540246, 15884207199, 15789347547, 15693963873, 15598052806, 15501610925, 15404634760, 15307120787, 15209059241, 15110452690,
  15011297449, 14911589789, 14811325897, 14710495448, 14609100997, 14507138575, 14404604123, 14301493528, 14197802610, 14093527121,
  13988662741, 13883198151, 13777135819, 13670471202, 13563199676, 13455316536, 13346816995, 13237783955, 13128285787, 13018141148,
  12907359644, 12795920991, 12683819682, 12571065498, 12457637345, 12343529423, 12228830842, 12113440402, 11997351917, 11880559102,
  11763055513, 11644834587, 11525889639, 11406230958, 11285834374, 11164692757, 11042798782, 10920162994, 10796759705, 10672581115,
  10547637923, 10421903181, 10295426071, 10168159724, 10040075873, 9911165502, 9781419321, 9650827821, 9519402100, 9387111234,
  9253944928, 9119892627, 8984943437, 8849108654, 8712354248, 8574668347, 8436038746, 8296487168, 8155984446, 8014465178,
  7871969892, 7728472094, 7583934648, 7438383391, 7291758139, 7144094291, 6995317425, 6845448715, 6694459340, 6542328447,
  6389040094, 6234569973, 6078892570, 5921988951, 5763835440, 5604407494, 5443681342, 5281624625, 5118233253, 4953451838,
  4787248490, 4619589585, 4450439317, 4279759414, 4107510011, 3933647460, 3758126232, 3580896877, 3401917822, 3221117063,
  3038432644, 2853797357, 2667137476, 2478372075, 2287412453, 2094159724, 1898507936, 1700325517, 1499470906, 1295781232,
  1089065887, 879100917, 665612513, 448265316, 226631696, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 565 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 435 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 98961963 99729110 1000000 tailC_130_1024 435 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 289695122549 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    289695122549 * 767147 ^ 100 ≤ 1 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 565, (runPrimalTours 565 130 1024 100 (gsInitList180 565)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 565) (b := 130) (epsP := 1024) (s_sub_b := 435) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 98961963) (bp := 99729110) (p := 767147) (q := 1000000)
    (D := 1000000000) (A := 289695122549) (B := 1) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 565 170 44000 5 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 395) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 565 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 394) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 565 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 393) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 565 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 393) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 565 172 44000 22 c171_out = c172_out := by
  have ha0 : runPrimalTours 565 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 565 172 44000 22 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 565 172 44000 t c171_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 565 172 44000 14 8 c171_out).trans
        ((congrArg (runPrimalTours 565 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 565 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 565 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 168402052 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 565 W14_D_FIN W14_EPS_172 (runCone 565 w14OuterCone c172_out) = 168402052 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 168402052 D24 (1512256 * 1512256) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 565 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 565 565 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 565 565 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 565, (gsSchedUQ24_180 565 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 565 w14OuterStages = (runPrimalTours 565 172 W14_EPS_172 22 (runPrimalTours 565 171 W14_EPS_172 3 (runPrimalTours 565 170 W14_EPS_172 5 (runPrimalTours 565 130 W14_EPS_PRE 100 (gsInitList180 565))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 565 w14OuterStages = (runPrimalTours 565 172 44000 22 (runPrimalTours 565 171 44000 3 (runPrimalTours 565 170 44000 5 (runPrimalTours 565 130 1024 100 (gsInitList180 565))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 565, (runPrimalTours 565 170 44000 5 (runPrimalTours 565 130 1024 100 (gsInitList180 565))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  have h2 : ∀ r ≤ 565, (runPrimalTours 565 171 44000 3 (runPrimalTours 565 170 44000 5 (runPrimalTours 565 130 1024 100 (gsInitList180 565)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 565 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 565) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 565) (le_refl 565)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 565) (le_refl 565)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 168402052 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 565 W14_D_FIN W14_EPS_172
            (runCone 565 w14OuterCone (gsSchedUQ24_180 565 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 565 W14_D_FIN W14_EPS_172 (runCone 565 w14OuterCone c172_out) := hmono_n
      _ = 168402052 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((168402052 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1512256 * 1512256 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
