import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 525` Hermite Multiplier (`gamma = 1067549 / 10000 = 106.754900`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x5 -> 171x3 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `156717135` (`gamma_exact = 106.754796 <= 106.754900`).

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
def W14_GAMMA_NUM : Nat := 1067549
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 5 W14_EPS_172
  , .primal 171 3 W14_EPS_172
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
[0, 1323565312, 2642078848, 3955540608, 5263950592, 6567308800, 7865615232, 9158869888, 10447072768, 11730223872,
  13008323200, 14281370752, 15549366528, 16812310528, 18070202752, 19323043200, 20570831872, 21813568768, 23051253888, 24283887232,
  25511468800, 26733998592, 27951476608, 29163902848, 30371277312, 31573600000, 32770870912, 33963090048, 35150257408, 36332372992,
  37509436800, 38681448832, 39848409088, 41010317568, 42167174272, 43318979200, 44465732352, 45607433728, 46744083328, 47875681152,
  49002227200, 50123721472, 51240163968, 52351554688, 53457893632, 54559180800, 55655416192, 56746599808, 57832731648, 58913811712,
  59989840000, 61060816512, 62126741248, 63187614208, 64243435392, 65294204800, 66339922432, 67380588288, 68416202368, 69446764672,
  70472275200, 71492733952, 72508140928, 73518496128, 74523799552, 75524051200, 76519251072, 77509399168, 78494495488, 79474540032,
  80449532800, 81419473792, 82384363008, 83344200448, 84298986112, 85248720000, 86193402112, 87133032448, 88067611008, 88997137792,
  89921612800, 90841036032, 91755407488, 92664727168, 93568995072, 94468211200, 95362375552, 96251488128, 97135548928, 98014557952,
  98888515200, 99757420672, 100621274368, 101480076288, 102333826432, 103182524800, 104026171392, 104864766208, 105698309248, 106526800512,
  107350240000, 108168627712, 108981963648, 109790247808, 110593480192, 111391660800, 112184789632, 112972866688, 113755891968, 114533865472,
  115306787200, 116074657152, 116837475328, 117595241728, 118347956352, 119095619200, 119838230272, 120575789568, 121308297088, 122035752832,
  122758156800, 123475508992, 124187809408, 124895058048, 125597254912, 126294400000, 126986493312, 127673534848, 128355524608, 129032462592,
  129704348800, 130371183232, 131032965888, 131689696768, 132341375872, 132988003200, 133629578752, 134266102528, 134897574528, 135523994752,
  136145363200, 136761679872, 137372944768, 137979157888, 138580319232, 139176428800, 139767486592, 140353492608, 140934446848, 141510349312,
  142081200000, 142646998912, 143207746048, 143763441408, 144314084992, 144859676800, 145400216832, 145935705088, 146466141568, 146991526272,
  147511859200, 148027140352, 148537369728, 149042547328, 149542673152, 150037747200, 150527769472, 151012739968, 151492658688, 151967525632,
  152437340800, 152902104192, 153361815808, 153816475648, 154266083712, 154710640000, 155150144512, 155584597248, 156013998208, 156438347392,
  156857644800, 157271890432, 157681084288, 158085226368, 158484316672, 158878355200, 159267341952, 159651276928, 160030160128, 160403991552,
  160772771200, 161136499072, 161495175168, 161848799488, 162197372032, 162540892800, 162879361792, 163212779008, 163541144448, 163864458112,
  164182720000, 164495930112, 164804088448, 165107195008, 165405249792, 165698252800, 165986204032, 166269103488, 166546951168, 166819747072,
  167087491200, 167350183552, 167607824128, 167860412928, 168107949952, 168350435200, 168587868672, 168820250368, 169047580288, 169269858432,
  169487084800, 169699259392, 169906382208, 170108453248, 170305472512, 170497440000, 170684355712, 170866219648, 171043031808, 171214792192,
  171381500800, 171543157632, 171699762688, 171851315968, 171997817472, 172139267200, 172275665152, 172407011328, 172533305728, 172654548352,
  172770739200, 172881878272, 172987965568, 173089001088, 173184984832, 173275916800, 173361796992, 173442625408, 173518402048, 173589126912,
  173654800000, 173715421312, 173770990848, 173821508608, 173866974592, 173907388800, 173942751232, 173973061888, 173998320768, 174018527872,
  174033683200, 174043786752, 174048838528, 174048838528, 174043786752, 174033683200, 174018527872, 173998320768, 173973061888, 173942751232,
  173907388800, 173866974592, 173821508608, 173770990848, 173715421312, 173654800000, 173589126912, 173518402048, 173442625408, 173361796992,
  173275916800, 173184984832, 173089001088, 172987965568, 172881878272, 172770739200, 172654548352, 172533305728, 172407011328, 172275665152,
  172139267200, 171997817472, 171851315968, 171699762688, 171543157632, 171381500800, 171214792192, 171043031808, 170866219648, 170684355712,
  170497440000, 170305472512, 170108453248, 169906382208, 169699259392, 169487084800, 169269858432, 169047580288, 168820250368, 168587868672,
  168350435200, 168107949952, 167860412928, 167607824128, 167350183552, 167087491200, 166819747072, 166546951168, 166269103488, 165986204032,
  165698252800, 165405249792, 165107195008, 164804088448, 164495930112, 164182720000, 163864458112, 163541144448, 163212779008, 162879361792,
  162540892800, 162197372032, 161848799488, 161495175168, 161136499072, 160772771200, 160403991552, 160030160128, 159651276928, 159267341952,
  158878355200, 158484316672, 158085226368, 157681084288, 157271890432, 156857644800, 156438347392, 156013998208, 155584597248, 155150144512,
  154710640000, 154266083712, 153816475648, 153361815808, 152902104192, 152437340800, 151967525632, 151492658688, 151012739968, 150527769472,
  150037747200, 149542673152, 149042547328, 148537369728, 148027140352, 147511859200, 146991526272, 146466141568, 145935705088, 145400216832,
  144859676800, 144314084992, 143763441408, 143207746048, 142646998912, 142081200000, 141510349312, 140934446848, 140353492608, 139767486592,
  139176428800, 138580319232, 137979157888, 137372944768, 136761679872, 136145363200, 135523994752, 134897574528, 134266102528, 133629578752,
  132988003200, 132341375872, 131689696768, 131032965888, 130371183232, 129704348800, 129032462592, 128355524608, 127673534848, 126986493312,
  126294400000, 125597254912, 124895058048, 124187809408, 123475508992, 122758156800, 122035752832, 121308297088, 120575789568, 119838230272,
  119095619200, 118347956352, 117595241728, 116837475328, 116074657152, 115306787200, 114533865472, 113755891968, 112972866688, 112184789632,
  111391660800, 110593480192, 109790247808, 108981963648, 108168627712, 107350240000, 106526800512, 105698309248, 104864766208, 104026171392,
  103182524800, 102333826432, 101480076288, 100621274368, 99757420672, 98888515200, 98014557952, 97135548928, 96251488128, 95362375552,
  94468211200, 93568995072, 92664727168, 91755407488, 90841036032, 89921612800, 88997137792, 88067611008, 87133032448, 86193402112,
  85248720000, 84298986112, 83344200448, 82384363008, 81419473792, 80449532800, 79474540032, 78494495488, 77509399168, 76519251072,
  75524051200, 74523799552, 73518496128, 72508140928, 71492733952, 70472275200, 69446764672, 68416202368, 67380588288, 66339922432,
  65294204800, 64243435392, 63187614208, 62126741248, 61060816512, 59989840000, 58913811712, 57832731648, 56746599808, 55655416192,
  54559180800, 53457893632, 52351554688, 51240163968, 50123721472, 49002227200, 47875681152, 46744083328, 45607433728, 44465732352,
  43318979200, 42167174272, 41010317568, 39848409088, 38681448832, 37509436800, 36332372992, 35150257408, 33963090048, 32770870912,
  31573600000, 30371277312, 29163902848, 27951476608, 26733998592, 25511468800, 24283887232, 23051253888, 21813568768, 20570831872,
  19323043200, 18070202752, 16812310528, 15549366528, 14281370752, 13008323200, 11730223872, 10447072768, 9158869888, 7865615232,
  6567308800, 5263950592, 3955540608, 2642078848, 1323565312, 0]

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
[0, 189599879, 378480469, 566641767, 754083768, 940806467, 1126809856, 1312093927, 1496658670, 1680504072,
  1863630120, 2046036799, 2227724092, 2408691982, 2588940450, 2768469477, 2947279043, 3125369126, 3302739705, 3479390759,
  3655322265, 3830534200, 4005026543, 4178799270, 4351852360, 4524185790, 4695799538, 4866693583, 5036867904, 5206322480,
  5375057291, 5543072317, 5710367541, 5876942944, 6042798509, 6207934221, 6372350064, 6536046024, 6699022089, 6861278246,
  7022814485, 7183630796, 7343727171, 7503103603, 7661760086, 7819696616, 7976913190, 8133409806, 8289186464, 8444243165,
  8598579911, 8752196706, 8905093556, 9057270469, 9208727452, 9359464516, 9509481673, 9658778936, 9807356320, 9955213840,
  10102351515, 10248769363, 10394467405, 10539445663, 10683704160, 10827242920, 10970061970, 11112161336, 11253541047, 11394201133,
  11534141623, 11673362550, 11811863946, 11949645844, 12086708279, 12223051287, 12358674903, 12493579164, 12627764108, 12761229773,
  12893976197, 13026003420, 13157311480, 13287900418, 13417770273, 13546921085, 13675352895, 13803065742, 13930059665, 14056334704,
  14181890898, 14306728285, 14430846903, 14554246789, 14676927980, 14798890510, 14920134414, 15040659725, 15160466474, 15279554691,
  15397924404, 15515575640, 15632508424, 15748722778, 15864218722, 15978996274, 16093055448, 16206396257, 16319018711, 16430922815,
  16542108572, 16652575980, 16762325035, 16871355728, 16979668046, 17087261970, 17194137478, 17300294543, 17405733131, 17510453204,
  17614454716, 17717737617, 17820301849, 17922147347, 18023274039, 18123681844, 18223370675, 18322340434, 18420591016, 18518122304,
  18614934172, 18711026483, 18806399088, 18901051825, 18994984520, 19088196984, 19180689014, 19272460389, 19363510870, 19453840237,
  19543448289, 19632334841, 19720499724, 19807942786, 19894663890, 19980662920, 20065939771, 20150494352, 20234326587, 20317436414,
  20399823784, 20481488662, 20562431026, 20642650866, 20722148183, 20800922992, 20878975318, 20956305196, 21032912673, 21108797806,
  21183960662, 21258401316, 21332119853, 21405116367, 21477390961, 21548943744, 21619774833, 21689884353, 21759272436, 21827939220,
  21895884850, 21963109477, 22029613256, 22095396348, 22160458919, 22224801139, 22288423183, 22351325228, 22413507456, 22474970056,
  22535713231, 22595737183, 22655042118, 22713628241, 22771495758, 22828644875, 22885075798, 22940788733, 22995783889, 23050061474,
  23103621694, 23156464752, 23208590849, 23260000183, 23310692949, 23360669337, 23409929536, 23458473728, 23506302091, 23553414799,
  23599812020, 23645493916, 23690460643, 23734712351, 23778249186, 23821071288, 23863178787, 23904571806, 23945250458, 23985214847,
  24024465069, 24063001208, 24100823339, 24137931525, 24174325817, 24210006255, 24244972867, 24279225667, 24312764656, 24345589822,
  24377701140, 24409098566, 24439782043, 24469751496, 24499006834, 24527547949, 24555374712, 24582486979, 24608884583, 24634567338,
  24659535037, 24683787451, 24707324329, 24730145395, 24752250349, 24773638865, 24794310591, 24814265147, 24833502126, 24852021089,
  24869821569, 24886903065, 24903265043, 24918906934, 24933828132, 24948027993, 24961505831, 24974260920, 24986292488, 24997599719,
  25008181747, 25018037655, 25027166472, 25035567170, 25043238659, 25050179786, 25056389329, 25061865991, 25066608398, 25070615090,
  25073884517, 25076415027, 25078204859, 25079252132, 25079554829, 25079110780, 25077917641, 25075972858, 25073278553, 25069836894,
  25065649929, 25060719545, 25055047674, 25048636212, 25041487738, 25033603470, 25024985235, 25015634822, 25005553983, 24994744433,
  24983207849, 24970945872, 24957960104, 24944252065, 24929823282, 24914675246, 24898809409, 24882227186, 24864929954, 24846919004,
  24828195637, 24808761115, 24788616662, 24767763464, 24746202618, 24723935232, 24700962376, 24677285079, 24652904331, 24627821083,
  24602036245, 24575550688, 24548365188, 24520480535, 24491897478, 24462616724, 24432638939, 24401964747, 24370595405, 24338532685,
  24305776953, 24272328644, 24238188035, 24203355357, 24167830916, 24131614853, 24094707263, 24057108927, 24018819840, 23979839950,
  23940169157, 23899807313, 23858754220, 23817009630, 23774573377, 23731445110, 23687624425, 23643110866, 23597904062, 23552003446,
  23505408396, 23458118378, 23410132653, 23361450868, 23312072312, 23261996061, 23211221129, 23159746467, 23107570961, 23054693591,
  23001113106, 22946828187, 22891837443, 22836139410, 22779732724, 22722615767, 22664786845, 22606244181, 22546986180, 22487011036,
  22426316452, 22364900462, 22302760911, 22239895375, 22176301647, 22111977075, 22046919301, 21981125410, 21914592675, 21847318168,
  21779298822, 21710531472, 21641012792, 21570739284, 21499707331, 21427913164, 21355352853, 21282022317, 21207917256, 21133033374,
  21057365981, 20980910179, 20903660849, 20825612637, 20746759937, 20667096878, 20586617301, 20505314745, 20423182418, 20340213262,
  20256399720, 20171733819, 20086207131, 19999810727, 19912535126, 19824370240, 19735305300, 19645328809, 19554428349, 19462590514,
  19369800753, 19276043169, 19181300277, 19085552634, 18988778397, 18890952656, 18792045713, 18692663122, 18592812805, 18492481383,
  18391649871, 18290326212, 18188507524, 18086284503, 17983482848, 17880182845, 17776381483, 17672075708, 17567262426, 17461938498,
  17356100743, 17249745934, 17142864897, 17035460218, 16927528530, 16819066415, 16710070407, 16600536985, 16490456388, 16379831188,
  16268657703, 16156932208, 16044650895, 15931803442, 15818392408, 15704413829, 15589863649, 15474737760, 15359031987, 15242742087,
  15125863743, 15008385641, 14890310254, 14771633045, 14652349394, 14532454601, 14411943885, 14290900152, 14169391780, 14047237430,
  13924446715, 13800999356, 13676889853, 13552127993, 13426692688, 13300578144, 13173873479, 13046477499, 12918384024, 12789586778,
  12660079324, 12529855106, 12398907446, 12267246642, 12134848532, 12001705994, 11867811712, 11733176240, 11597773899, 11461596899,
  11324655947, 11186924106, 11048450569, 10909188477, 10769109575, 10628204857, 10486465045, 10343880643, 10200462761, 10056180487,
  9911023541, 9764981381, 9618043128, 9470220093, 9321478261, 9171805777, 9021190452, 8869654028, 8717167355, 8563665050,
  8409187661, 8253708716, 8097191099, 7939660671, 7781057271, 7621416323, 7460663431, 7298819797, 7135856629, 6971753104,
  6806493313, 6640052982, 6472406634, 6303535371, 6133415559, 5962022699, 5789333065, 5615314348, 5439962510, 5263222221,
  5085061653, 4905447246, 4724343267, 4541711521, 4357512229, 4171701835, 3984234914, 3795062127, 3604142028, 3411402753,
  3216782503, 3020214251, 2821624474, 2620932483, 2418049852, 2212878021, 2005311428, 1795218979, 1582459710, 1366871517,
  1148264816, 926417085, 701056664, 471851774, 238381950, 0]

private def eVec130 : List Nat :=
[0, 8745141, 17462083, 26150585, 34810406, 43441309, 52043056, 60615415, 69158151, 77671034,
  86153835, 94606327, 103028283, 111419480, 119779697, 128108713, 136406310, 144672273, 152906386, 161108437,
  169278215, 177415512, 185520122, 193591839, 201630460, 209635785, 217607615, 225545752, 233450001, 241320170,
  249156067, 256957503, 264724291, 272456245, 280153183, 287814923, 295441286, 303032094, 310587173, 318106350,
  325589451, 333036310, 340446758, 347820629, 355157762, 362457993, 369721165, 376947120, 384135702, 391286758,
  398400137, 405475690, 412513269, 419512728, 426473926, 433396719, 440280969, 447126538, 453933291, 460701095,
  467429817, 474119328, 480769501, 487380210, 493951332, 500482743, 506974326, 513425961, 519837533, 526208928,
  532540033, 538830739, 545080937, 551290520, 557459385, 563587428, 569674550, 575720650, 581725631, 587689400,
  593611862, 599492926, 605332502, 611130503, 616886843, 622601437, 628274203, 633905061, 639493931, 645040737,
  650545404, 656007859, 661428029, 666805844, 672141237, 677434141, 682684492, 687892226, 693057282, 698179600,
  703259123, 708295795, 713289560, 718240366, 723148163, 728012899, 732834527, 737613002, 742348278, 747040311,
  751689062, 756294489, 760856555, 765375222, 769850456, 774282222, 778670489, 783015226, 787316404, 791573996,
  795787975, 799958317, 804084998, 808167998, 812207296, 816202873, 820154712, 824062797, 827927114, 831747650,
  835524393, 839257333, 842946461, 846591770, 850193253, 853750906, 857264726, 860734710, 864160858, 867543171,
  870881654, 874176313, 877427159, 880634203, 883797459, 886916944, 889992678, 893024680, 896012975, 898957589,
  901858550, 904715887, 907529633, 910299822, 913026491, 915709678, 918349423, 920945769, 923498760, 926008442,
  928474863, 930898072, 933278123, 935615067, 937908960, 940159859, 942367822, 944532909, 946655183, 948734706,
  950771543, 952765761, 954717428, 956626612, 958493386, 960317821, 962099990, 963839970, 965537835, 967193665,
  968807538, 970379533, 971909734, 973398222, 974845082, 976250398, 977614257, 978936746, 980217955, 981457971,
  982656887, 983814793, 984931783, 986007950, 987043389, 988038196, 988992467, 989906300, 990779793, 991613045,
  992406157, 993159230, 993872365, 994545665, 995179234, 995773176, 996327595, 996842597, 997318289, 997754777,
  998152170, 998510576, 998830104, 999110863, 999352964, 999556518, 999721636, 999848431, 999937014, 999987499,
  1000000000, 999974631, 999911506, 999810740, 999672450, 999496750, 999283759, 999033591, 998746366, 998422200,
  998061212, 997663519, 997229242, 996758498, 996251408, 995708091, 995128667, 994513257, 993861981, 993174961,
  992452317, 991694172, 990900646, 990071861, 989207941, 988309007, 987375181, 986406587, 985403347, 984365585,
  983293424, 982186986, 981046396, 979871778, 978663255, 977420950, 976144989, 974835494, 973492591, 972116403,
  970707055, 969264670, 967789374, 966281292, 964740546, 963167262, 961561565, 959923578, 958253551, 956551729,
  954818358, 953053680, 951257936, 949431364, 947574202, 945686686, 943769048, 941821521, 939844334, 937837716,
  935801892, 933737088, 931643527, 929521429, 927371014, 925192501, 922986104, 920752039, 918490519, 916201755,
  913885955, 911543329, 909174083, 906778420, 904356546, 901908660, 899434964, 896935656, 894410932, 891860989,
  889286020, 886686218, 884061773, 881412877, 878739715, 876042476, 873321344, 870576503, 867808136, 865016424,
  862201545, 859363679, 856503002, 853619689, 850713915, 847785853, 844835673, 841863547, 838869642, 835854127,
  832817168, 829758929, 826679574, 823579267, 820458167, 817316434, 814154229, 810971707, 807769026, 804546340,
  801303804, 798041569, 794759788, 791458610, 788138186, 784798663, 781440188, 778062906, 774666963, 771252503,
  767819666, 764368596, 760899431, 757412312, 753907376, 750384760, 746844601, 743287033, 739712191, 736120207,
  732511212, 728885339, 725242716, 721583473, 717907737, 714215636, 710507294, 706782838, 703042391, 699286076,
  695514015, 691726329, 687923138, 684104563, 680270720, 676421728, 672557702, 668678760, 664785015, 660876581,
  656953571, 653016098, 649064272, 645098204, 641118004, 637123780, 633115641, 629093692, 625058041, 621008793,
  616946053, 612869923, 608780508, 604677909, 600562228, 596433565, 592292021, 588137694, 583970683, 579791086,
  575598998, 571394516, 567177736, 562948753, 558707659, 554454548, 550189514, 545924480, 541659445, 537394410,
  533129375, 528864340, 524599305, 520334270, 516069235, 511804200, 507539165, 503274130, 499009095, 494744060,
  490479025, 486213990, 481948955, 477683920, 473418885, 469153850, 464888815, 460623780, 456358745, 452093710,
  447828675, 443563640, 439298605, 435033570, 430768535, 426503500, 422238465, 417973430, 413708395, 409443360,
  405178325, 400913290, 396648255, 392383220, 388118185, 383853150, 379588115, 375323080, 371058045, 366793010,
  362527975, 358262940, 353997905, 349732870, 345467835, 341202800, 336937765, 332672730, 328407695, 324142660,
  319877625, 315612590, 311347555, 307082520, 302817485, 298552450, 294287415, 290022380, 285757345, 281492310,
  277227275, 272962240, 268697205, 264432170, 260167135, 255902100, 251637065, 247372030, 243106995, 238841960,
  234576925, 230311890, 226046855, 221781820, 217516785, 213251750, 208986715, 204721680, 200456645, 196191610,
  191926575, 187661540, 183396505, 179131470, 174866435, 170601400, 166336365, 162071330, 157806295, 153541260,
  149276225, 145011190, 140746155, 136481120, 132216085, 127951050, 123686015, 119420980, 115155945, 110890910,
  106625875, 102360840, 98095805, 93830770, 89565735, 85300700, 81035665, 76770630, 72505595, 68240560,
  63975525, 59710490, 55445455, 51180420, 46915385, 42650350, 38385315, 34120280, 29855245, 25590210,
  21325175, 17060140, 12795105, 8530070, 4265035, 0]

private def u130 : List Nat :=
[0, 189599880, 378480470, 566641768, 754083769, 940806468, 1126809857, 1312093928, 1496658671, 1680504073,
  1863630121, 2046036800, 2227724093, 2408691983, 2588940451, 2768469478, 2947279044, 3125369127, 3302739706, 3479390760,
  3655322267, 3830534202, 4005026545, 4178799272, 4351852362, 4524185792, 4695799540, 4866693585, 5036867906, 5206322482,
  5375057293, 5543072319, 5710367543, 5876942946, 6042798511, 6207934223, 6372350066, 6536046026, 6699022091, 6861278248,
  7022814487, 7183630798, 7343727174, 7503103606, 7661760089, 7819696619, 7976913193, 8133409809, 8289186467, 8444243168,
  8598579914, 8752196709, 8905093559, 9057270472, 9208727455, 9359464519, 9509481676, 9658778939, 9807356323, 9955213843,
  10102351518, 10248769366, 10394467408, 10539445666, 10683704163, 10827242924, 10970061974, 11112161340, 11253541051, 11394201137,
  11534141627, 11673362554, 11811863950, 11949645848, 12086708283, 12223051291, 12358674907, 12493579168, 12627764112, 12761229777,
  12893976201, 13026003424, 13157311484, 13287900422, 13417770277, 13546921089, 13675352899, 13803065746, 13930059669, 14056334708,
  14181890902, 14306728289, 14430846907, 14554246794, 14676927985, 14798890515, 14920134419, 15040659730, 15160466479, 15279554696,
  15397924409, 15515575645, 15632508429, 15748722783, 15864218727, 15978996279, 16093055453, 16206396262, 16319018716, 16430922820,
  16542108577, 16652575985, 16762325040, 16871355733, 16979668051, 17087261975, 17194137483, 17300294548, 17405733136, 17510453209,
  17614454721, 17717737622, 17820301854, 17922147352, 18023274044, 18123681849, 18223370680, 18322340439, 18420591021, 18518122309,
  18614934178, 18711026489, 18806399094, 18901051831, 18994984526, 19088196990, 19180689020, 19272460395, 19363510876, 19453840243,
  19543448295, 19632334847, 19720499730, 19807942792, 19894663896, 19980662926, 20065939777, 20150494358, 20234326593, 20317436420,
  20399823790, 20481488668, 20562431032, 20642650872, 20722148189, 20800922998, 20878975324, 20956305202, 21032912679, 21108797812,
  21183960668, 21258401322, 21332119859, 21405116373, 21477390967, 21548943750, 21619774839, 21689884359, 21759272442, 21827939226,
  21895884856, 21963109483, 22029613262, 22095396354, 22160458925, 22224801145, 22288423189, 22351325234, 22413507462, 22474970062,
  22535713237, 22595737189, 22655042124, 22713628247, 22771495764, 22828644881, 22885075804, 22940788739, 22995783895, 23050061480,
  23103621700, 23156464758, 23208590855, 23260000189, 23310692955, 23360669343, 23409929542, 23458473734, 23506302097, 23553414805,
  23599812026, 23645493922, 23690460649, 23734712357, 23778249192, 23821071294, 23863178793, 23904571812, 23945250464, 23985214853,
  24024465075, 24063001214, 24100823345, 24137931531, 24174325823, 24210006261, 24244972873, 24279225673, 24312764662, 24345589828,
  24377701146, 24409098572, 24439782049, 24469751502, 24499006840, 24527547955, 24555374718, 24582486985, 24608884589, 24634567344,
  24659535043, 24683787457, 24707324335, 24730145401, 24752250355, 24773638871, 24794310597, 24814265153, 24833502132, 24852021095,
  24869821575, 24886903071, 24903265049, 24918906940, 24933828138, 24948027999, 24961505837, 24974260926, 24986292494, 24997599725,
  25008181753, 25018037661, 25027166478, 25035567176, 25043238665, 25050179792, 25056389335, 25061865997, 25066608404, 25070615096,
  25073884523, 25076415033, 25078204865, 25079252138, 25079554835, 25079110786, 25077917647, 25075972864, 25073278559, 25069836900,
  25065649935, 25060719551, 25055047680, 25048636218, 25041487744, 25033603476, 25024985241, 25015634828, 25005553989, 24994744439,
  24983207855, 24970945878, 24957960110, 24944252071, 24929823288, 24914675252, 24898809415, 24882227192, 24864929960, 24846919010,
  24828195643, 24808761121, 24788616668, 24767763470, 24746202624, 24723935238, 24700962382, 24677285085, 24652904337, 24627821089,
  24602036251, 24575550694, 24548365194, 24520480541, 24491897484, 24462616730, 24432638945, 24401964753, 24370595411, 24338532691,
  24305776959, 24272328650, 24238188041, 24203355363, 24167830922, 24131614859, 24094707269, 24057108933, 24018819846, 23979839956,
  23940169162, 23899807318, 23858754225, 23817009635, 23774573382, 23731445115, 23687624430, 23643110871, 23597904067, 23552003451,
  23505408401, 23458118383, 23410132658, 23361450873, 23312072317, 23261996066, 23211221134, 23159746472, 23107570966, 23054693596,
  23001113111, 22946828192, 22891837448, 22836139415, 22779732729, 22722615772, 22664786850, 22606244186, 22546986185, 22487011041,
  22426316457, 22364900467, 22302760916, 22239895380, 22176301652, 22111977080, 22046919306, 21981125415, 21914592680, 21847318173,
  21779298827, 21710531477, 21641012797, 21570739289, 21499707336, 21427913169, 21355352858, 21282022322, 21207917260, 21133033378,
  21057365985, 20980910183, 20903660853, 20825612641, 20746759941, 20667096882, 20586617305, 20505314749, 20423182422, 20340213266,
  20256399724, 20171733823, 20086207135, 19999810731, 19912535130, 19824370244, 19735305304, 19645328813, 19554428353, 19462590518,
  19369800757, 19276043173, 19181300281, 19085552638, 18988778401, 18890952660, 18792045717, 18692663126, 18592812809, 18492481387,
  18391649875, 18290326216, 18188507528, 18086284507, 17983482852, 17880182849, 17776381487, 17672075712, 17567262429, 17461938501,
  17356100746, 17249745937, 17142864900, 17035460221, 16927528533, 16819066418, 16710070410, 16600536988, 16490456391, 16379831191,
  16268657706, 16156932211, 16044650898, 15931803445, 15818392411, 15704413832, 15589863652, 15474737763, 15359031990, 15242742090,
  15125863746, 15008385644, 14890310257, 14771633048, 14652349397, 14532454604, 14411943888, 14290900155, 14169391783, 14047237433,
  13924446718, 13800999359, 13676889856, 13552127996, 13426692691, 13300578147, 13173873482, 13046477501, 12918384026, 12789586780,
  12660079326, 12529855108, 12398907448, 12267246644, 12134848534, 12001705996, 11867811714, 11733176242, 11597773901, 11461596901,
  11324655949, 11186924108, 11048450571, 10909188479, 10769109577, 10628204859, 10486465047, 10343880645, 10200462763, 10056180489,
  9911023543, 9764981383, 9618043130, 9470220095, 9321478263, 9171805779, 9021190454, 8869654030, 8717167357, 8563665052,
  8409187663, 8253708718, 8097191101, 7939660673, 7781057273, 7621416325, 7460663432, 7298819798, 7135856630, 6971753105,
  6806493314, 6640052983, 6472406635, 6303535372, 6133415560, 5962022700, 5789333066, 5615314349, 5439962511, 5263222222,
  5085061654, 4905447247, 4724343268, 4541711522, 4357512230, 4171701836, 3984234915, 3795062128, 3604142029, 3411402754,
  3216782504, 3020214252, 2821624475, 2620932484, 2418049853, 2212878022, 2005311429, 1795218980, 1582459711, 1366871518,
  1148264817, 926417086, 701056665, 471851775, 238381951, 0]

private def c170_out : List Nat :=
[0, 161296431, 321982482, 482058019, 641522905, 800376998, 958620152, 1116252218, 1273273040, 1429682459,
  1585480310, 1740666422, 1895240619, 2049202717, 2202552528, 2355289854, 2507414492, 2658926229, 2809824843, 2960110123,
  3109781869, 3258839892, 3407284016, 3555114075, 3702329912, 3848931379, 3994918338, 4140290660, 4285048223, 4429190915,
  4572718632, 4715631278, 4857928765, 4999611014, 5140677952, 5281129515, 5420965645, 5560186292, 5698791413, 5836780973,
  5974154941, 6110913295, 6247056019, 6382583102, 6517494542, 6651790343, 6785470513, 6918535067, 7050984025, 7182817413,
  7314035262, 7444637607, 7574624489, 7703995953, 7832752050, 7960892834, 8088418364, 8215328703, 8341623918, 8467304081,
  8592369267, 8716819555, 8840655028, 8963875771, 9086481873, 9208473429, 9329850534, 9450613285, 9570761784, 9690296133,
  9809216439, 9927522809, 10045215354, 10162294186, 10278759419, 10394611169, 10509849553, 10624474690, 10738486701, 10851885706,
  10964671828, 11076845190, 11188405916, 11299354130, 11409689958, 11519413525, 11628524956, 11737024376, 11844911911, 11952187685,
  12058851824, 12164904452, 12270345692, 12375175667, 12479394498, 12583002305, 12685999208, 12788385324, 12890160769, 12991325661,
  13091880121, 13191824267, 13291158215, 13389882079, 13487995968, 13585499990, 13682394248, 13778678842, 13874353872, 13969419433,
  14063875617, 14157722511, 14250960197, 14343588753, 14435608251, 14527018761, 14617820345, 14708013061, 14797596961, 14886572091,
  14974938493, 15062696201, 15149845244, 15236385644, 15322317418, 15407640577, 15492355124, 15576461055, 15659958358, 15742847013,
  15825126992, 15906798259, 15987860769, 16068314468, 16148159293, 16227395171, 16306022021, 16384039750, 16461448255, 16538247424,
  16614437134, 16690017249, 16764987622, 16839348095, 16913098497, 16986238644, 17058768339, 17130687371, 17201995516, 17272692535,
  17342778175, 17412252166, 17481114224, 17549364047, 17617001317, 17684025699, 17750436839, 17816234364, 17881417883, 17945986983,
  18009941232, 18073280177, 18136003341, 18198110224, 18259600301, 18320473023, 18380727814, 18440364069, 18499381156, 18557778412,
  18615555142, 18672710618, 18729244078, 18785154721, 18840441708, 18895104159, 18949141149, 19002551706, 19055334809, 19107489383,
  19159014295, 19209908348, 19260170277, 19309798741, 19358792315, 19407149479, 19454868604, 19501947930, 19548388940, 19594193096,
  19639362206, 19683898226, 19727802546, 19771076536, 19813721523, 19855738840, 19897129802, 19937895705, 19978037825, 20017557395,
  20056455654, 20094733823, 20132393104, 20169434679, 20205859686, 20241669217, 20276864399, 20311446394, 20345416236, 20378774913,
  20411523503, 20443663039, 20475194562, 20506119235, 20536438003, 20566151763, 20595261423, 20623767928, 20651672146, 20678974926,
  20705677097, 20731779469, 20757282832, 20782187987, 20806495714, 20830206744, 20853321787, 20875841565, 20897766780, 20919098176,
  20939836414, 20959982040, 20979535642, 20998497789, 21016869580, 21034651082, 21051842833, 21068445351, 21084459133, 21099884655,
  21114722371, 21128972714, 21142636095, 21155712869, 21168203405, 21180108049, 21191427125, 21202160934, 21212309756, 21221873810,
  21230853331, 21239248529, 21247059593, 21254286686, 21260929910, 21266989383, 21272465197, 21277357421, 21281666099, 21285391249,
  21288532866, 21291090917, 21293065305, 21294455948, 21295262736, 21295485533, 21295124177, 21294178478, 21292648736, 21290535650,
  21287838848, 21284558018, 21280692730, 21276242524, 21271207000, 21265585636, 21259377880, 21252583707, 21245202497, 21237233597,
  21228676320, 21219529947, 21209793723, 21199466859, 21188548631, 21177038177, 21164934598, 21152236958, 21138944387, 21125055870,
  21110570352, 21095486847, 21079804217, 21063521619, 21046637940, 21029151906, 21011062199, 20992367454, 20973066257, 20953157268,
  20932638974, 20911509808, 20889768153, 20867412336, 20844440760, 20820851637, 20796643121, 20771813304, 20746360417, 20720282531,
  20693577342, 20666242799, 20638276707, 20609676666, 20580440440, 20550565455, 20520049359, 20488889375, 20457082869, 20424627052,
  20391519028, 20357755825, 20323334346, 20288251361, 20252503548, 20216087466, 20178999549, 20141236112, 20102793303, 20063667266,
  20023853844, 19983348716, 19942147389, 19900245186, 19857637231, 19814318444, 19770283516, 19725526904, 19680042805, 19633825206,
  19586867705, 19539163575, 19490705732, 19441486700, 19391498571, 19340732962, 19289180958, 19236833072, 19183679101, 19129708067,
  19074908099, 19019266275, 18962768432, 18905398880, 18847140047, 18787971950, 18727870537, 18667381324, 18606502569, 18545294112,
  18483783199, 18421875409, 18359568939, 18296857700, 18233744117, 18170226331, 18106302462, 18041970609, 17977224465, 17912066481,
  17846494697, 17780507130, 17714101779, 17647272098, 17580011458, 17512326902, 17444225555, 17375686807, 17306703799, 17237293079,
  17167447754, 17097170364, 17026482599, 16955348683, 16883761472, 16811723457, 16739242067, 16666305096, 16592910114, 16519054652,
  16444736233, 16369952338, 16294705520, 16218993231, 16142807717, 16066146322, 15989011634, 15911400964, 15833322232, 15754762057,
  15675701451, 15596148354, 15516099882, 15435646727, 15354614586, 15273083742, 15191051181, 15108513846, 15025468640, 14941912421,
  14857842004, 14773254159, 14688139709, 14602501237, 14516335372, 14429638693, 14342407730, 14254638959, 14166322615, 14077461266,
  13988051227, 13898088769, 13807570080, 13716484833, 13624835584, 13532618364, 13439829114, 13346463721, 13252518005, 13157987719,
  13062868541, 12967149153, 12870832023, 12773912608, 12676386284, 12578248346, 12479494008, 12380206170, 12280453204, 12180053767,
  12079017465, 11977324014, 11874967907, 11771958925, 11668275974, 11563913254, 11458959875, 11353314637, 11246971354, 11139923741,
  11032165355, 10923689631, 10814489885, 10704576406, 10593925024, 10482528609, 10370379836, 10257489251, 10143831164, 10029397776,
  9914199786, 9798210246, 9681478338, 9563957193, 9445618544, 9326453375, 9206452396, 9085606098, 8963925579, 8841379915,
  8717958811, 8593651712, 8468447724, 8342358143, 8215348939, 8087408240, 7958523841, 7828717466, 7697959946, 7566185880,
  7433435796, 7299683200, 7164890957, 7029084902, 6892204852, 6754286206, 6615254542, 6475131034, 6333886861, 6191501170,
  6047958019, 5903233100, 5757300900, 5610142483, 5461734174, 5312051430, 5161070480, 5008758965, 4855112795, 4700076582,
  4543618436, 4385704733, 4226299667, 4065364966, 3902860765, 3738743416, 3572967391, 3405483238, 3236249385, 3065193829,
  2892254612, 2717364527, 2540449848, 2361429649, 2180215229, 1996707702, 1810801116, 1622363899, 1431254490, 1237310018,
  1040339875, 840120107, 636376906, 428774911, 216886494, 0]

private def c171_out : List Nat :=
[0, 158184394, 315771319, 472760681, 629152383, 784946321, 940142386, 1094740463, 1248740433, 1402142168,
  1554945534, 1707150391, 1858756590, 2009763975, 2160172381, 2309981633, 2459191566, 2607802025, 2755812862, 2903223942,
  3050035140, 3196246340, 3341857435, 3486868324, 3631278917, 3775089129, 3918298884, 4060908112, 4202916753, 4344324751,
  4485132059, 4625338637, 4764944451, 4903949473, 5042353681, 5180157061, 5317359604, 5453961307, 5589962173, 5725362210,
  5860161432, 5994359859, 6127957516, 6260954435, 6393350651, 6525146204, 6656341139, 6786935506, 6916929359, 7046322755,
  7175115757, 7303308431, 7430900847, 7557893078, 7684285202, 7810077299, 7935269453, 8059861751, 8183854284, 8307247145,
  8430040431, 8552234240, 8673828672, 8794823835, 8915219834, 9035016777, 9154214774, 9272813937, 9390814381, 9508216220,
  9625019572, 9741224555, 9856831289, 9971839894, 10086250492, 10200063206, 10313278159, 10425895475, 10537915278, 10649337693,
  10760162844, 10870390857, 10980021856, 11089055965, 11197493309, 11305334011, 11412578194, 11519225980, 11625277491, 11730732847,
  11835592167, 11939855569, 12043523169, 12146595082, 12249071421, 12350952297, 12452237818, 12552928095, 12653023241, 12752523366,
  12851428577, 12949738978, 13047454670, 13144575749, 13241102309, 13337034439, 13432372228, 13527115760, 13621265114, 13714820366,
  13807781585, 13900148836, 13991922179, 14083101669, 14173687355, 14263679281, 14353077485, 14441881999, 14530092849, 14617710054,
  14704733627, 14791163575, 14876999899, 14962242594, 15046891646, 15130947035, 15214408731, 15297276698, 15379550890, 15461231254,
  15542317727, 15622810237, 15702708702, 15782013032, 15860723126, 15938838874, 16016360153, 16093286833, 16169618771, 16245355812,
  16320497790, 16395044528, 16468995834, 16542351504, 16615111322, 16687275057, 16758842465, 16829813287, 16900187249, 16969964062,
  17039143420, 17107725002, 17175708470, 17243093467, 17309879619, 17376066533, 17441653797, 17506640978, 17571027624, 17634813260,
  17697997390, 17760579493, 17822559025, 17883935415, 17944708068, 18004876359, 18064439636, 18123397216, 18181748385, 18239492395,
  18296628465, 18353155776, 18409073469, 18464380646, 18519076364, 18573159634, 18626629417, 18679484621, 18731724097, 18783346631,
  18834350944, 18884735680, 18934499399, 18983640569, 19032157549, 19080048568, 19127315029, 19173958317, 19219979797, 19265381179,
  19310164319, 19354330512, 19397881035, 19440817121, 19483140010, 19524850925, 19565951069, 19606441628, 19646323745, 19685598569,
  19724267232, 19762330847, 19799790509, 19836647268, 19872902130, 19908556136, 19943610363, 19978065759, 20011923229, 20045183768,
  20077848326, 20109917861, 20141393453, 20172275966, 20202566217, 20232265034, 20261373283, 20289891753, 20317821215, 20345162420,
  20371916101, 20398082972, 20423663757, 20448659161, 20473069841, 20496896433, 20520139585, 20542799925, 20564878124, 20586374772,
  20607290342, 20627625353, 20647380303, 20666556217, 20685153096, 20703171409, 20720611606, 20737474116, 20753759347, 20769467687,
  20784599502, 20799155138, 20813134885, 20826539046, 20839367903, 20851621716, 20863300723, 20874405141, 20884935128, 20894890856,
  20904272474, 20913080109, 20921313865, 20928973785, 20936059926, 20942572323, 20948510985, 20953875898, 20958667024, 20962884300,
  20966527638, 20969596884, 20972091900, 20974012522, 20975358559, 20976129795, 20976325987, 20975947378, 20974994609, 20973467257,
  20971364958, 20968687232, 20965433568, 20961603516, 20957196506, 20952211936, 20946649730, 20940509220, 20933789706, 20926490454,
  20918610699, 20910149640, 20901106443, 20891480338, 20881270418, 20870475741, 20859095327, 20847128263, 20834573491, 20821429915,
  20807696506, 20793372085, 20778455766, 20762946396, 20746842662, 20730143206, 20712846624, 20694951465, 20676456351, 20657359731,
  20637660003, 20617355513, 20596444552, 20574925488, 20552796499, 20530055705, 20506701165, 20482731077, 20458143477, 20432936033,
  20407106661, 20380653136, 20353573028, 20325864072, 20297523666, 20268549428, 20238938556, 20208688388, 20177796109, 20146258798,
  20114073459, 20081236971, 20047746081, 20013597445, 19978787601, 19943312962, 19907169825, 19870354317, 19832862566, 19794690397,
  19755833474, 19716287289, 19676047152, 19635108175, 19593465267, 19551113111, 19508046155, 19464258590, 19419744397, 19374497173,
  19328510189, 19281776362, 19234288221, 19186037863, 19137016914, 19087216471, 19036627062, 18985238502, 18933039838, 18880019228,
  18826163785, 18771459387, 18715890393, 18659439294, 18602086182, 18543807103, 18485141954, 18426089004, 18366646513, 18306874320,
  18246799671, 18186328145, 18125457939, 18064182964, 18002505645, 17940424123, 17877936518, 17815040929, 17751731049, 17688009329,
  17623873808, 17559322505, 17494353418, 17428960001, 17363135625, 17296887332, 17230222249, 17163119765, 17095573021, 17027598564,
  16959189503, 16890348377, 16821096876, 16751399223, 16681248275, 16610646524, 16539601397, 16468100689, 16396141971, 16323722773,
  16250840618, 16177492986, 16103682432, 16029406406, 15954657155, 15879432024, 15803733599, 15727559193, 15650916725, 15573792814,
  15496168472, 15418051639, 15339439430, 15260422539, 15180826662, 15100732082, 15020135784, 14939034713, 14857425770, 14775305814,
  14692671661, 14609520080, 14525841894, 14441639686, 14356910085, 14271649670, 14185854971, 14099522464, 14012642384, 13925217299,
  13837243524, 13748717330, 13659634904, 13569985921, 13479772936, 13388991980, 13297638994, 13205709865, 13113200413, 13020106390,
  12926423476, 12832140352, 12737259486, 12641776335, 12545686275, 12448984601, 12351666526, 12253814952, 12155498250, 12056535077,
  11956935039, 11856677852, 11755758009, 11654185291, 11551938604, 11449012148, 11345495033, 11241286059, 11136379039, 11030767690,
  10924445567, 10817406107, 10709642625, 10601165410, 10491950292, 10381990141, 10271277632, 10159823310, 10047601487, 9934604363,
  9820842637, 9706289361, 9590993717, 9474908836, 9358006451, 9240277546, 9121712831, 9002302797, 8882058542, 8760949142,
  8638964302, 8516093467, 8392325743, 8267672426, 8142099486, 8015595051, 7888146915, 7759776803, 7630455547, 7500117744,
  7368803924, 7236487592, 7103131612, 6968761821, 6833318035, 6696835653, 6559240253, 6420553009, 6280745100, 6139795673,
  5997688786, 5854400131, 5709904194, 5564182041, 5417209996, 5268963516, 5119418830, 4968543579, 4816333673, 4662733724,
  4507711842, 4351234403, 4193265601, 4033767164, 3872699227, 3710018142, 3545678380, 3379630491, 3211832902, 3042213609,
  2870710656, 2697256835, 2521778420, 2344194485, 2164416329, 1982345066, 1797874744, 1610873791, 1421200646, 1228692438,
  1033158558, 834375054, 632068116, 425902384, 215450230, 0]

private def c172_m0 : List Nat :=
[0, 156717968, 312844252, 468378762, 623321402, 777672071, 931430661, 1084597057, 1237171137, 1389152771,
  1540541821, 1691338141, 1841541574, 1991151974, 2140169202, 2288593129, 2436423633, 2583660602, 2730303937, 2876353546,
  3021809344, 3166671253, 3310939204, 3454613135, 3597692990, 3740178720, 3882070284, 4023367646, 4164070777, 4304179655,
  4443694264, 4582614593, 4720940638, 4858672400, 4995809887, 5132353110, 5268302087, 5403656841, 5538417400, 5672583796,
  5806156069, 5939134262, 6071518423, 6203308603, 6334504860, 6465107253, 6595115847, 6724530710, 6853351914, 6981579534,
  7109213649, 7236254342, 7362701697, 7488555803, 7613816751, 7738484636, 7862559554, 7986041606, 8108930894, 8231227522,
  8352931596, 8474043228, 8594562528, 8714489609, 8833824585, 8952567571, 9070718685, 9188278046, 9305245774, 9421621989,
  9537406814, 9652600371, 9767202784, 9881214176, 9994634673, 10107464399, 10219703479, 10331352038, 10442410201, 10552878093,
  10662755838, 10772043560, 10880741383, 10988849429, 11096367819, 11203296675, 11309636117, 11415386262, 11520547228, 11625119131,
  11729102084, 11832496200, 11935301588, 12037518356, 12139146611, 12240186459, 12340638009, 12440501367, 12539776637, 12638463919,
  12736563308, 12834074898, 12930998777, 13027335030, 13123083741, 13218244988, 13312818846, 13406805385, 13500204670, 13593016759,
  13685241707, 13776879564, 13867930373, 13958394171, 14048270990, 14137560857, 14226263791, 14314379805, 14401908907, 14488851096,
  14575206367, 14660974708, 14746156099, 14830750513, 14914757914, 14998178258, 15081011493, 15163257558, 15244916384, 15325987892,
  15406471993, 15486368590, 15565677575, 15644398830, 15722532226, 15800077625, 15877034878, 15953403822, 16029184285, 16104376081,
  16178979012, 16252992868, 16326417425, 16399252446, 16471497679, 16543152858, 16614217702, 16684691915, 16754575186, 16823867186,
  16892567571, 16960675977, 17028192024, 17095115313, 17161445425, 17227181921, 17292324343, 17356872211, 17420825022, 17484182251,
  17546943347, 17609107735, 17670674814, 17731643955, 17792014501, 17851785765, 17910957029, 17969527541, 18027496516, 18084863131,
  18141626526, 18197785799, 18253340005, 18308288154, 18362629205, 18416362065, 18469485584, 18521998550, 18573899683, 18625187629,
  18675860952, 18725918122, 18775357503, 18824177330, 18872378971, 18919963775, 18966933073, 19013288179, 19059030748, 19104162582,
  19148684924, 19192599000, 19235905993, 19278607094, 19320703475, 19362196291, 19403086679, 19443375733, 19483064555, 19522154228,
  19560645819, 19598540376, 19635838903, 19672542359, 19708651740, 19744168077, 19779092274, 19813425191, 19847167779, 19880320944,
  19912885600, 19944862783, 19976253315, 20007057971, 20037277536, 20066912835, 20095964615, 20124433606, 20152320519, 20179626047,
  20206350864, 20232495654, 20258061084, 20283047770, 20307456311, 20331287316, 20354541376, 20377219124, 20399321111, 20420847775,
  20441799598, 20462177042, 20481981093, 20501211719, 20519869354, 20537954413, 20555467290, 20572408359, 20588777973, 20604576465,
  20619804147, 20634461277, 20648548125, 20662064940, 20675011950, 20687389362, 20699197360, 20710436072, 20721105639, 20731206179,
  20740737789, 20749700543, 20758094455, 20765919552, 20773175840, 20779863300, 20785981889, 20791531540, 20796512163, 20800923642,
  20804765797, 20808038462, 20810741447, 20812874535, 20814437484, 20815430025, 20815852372, 20815705136, 20814987871, 20813700187,
  20811841581, 20809411519, 20806409527, 20802835013, 20798687352, 20793966444, 20788671598, 20782802093, 20776357175, 20769336057,
  20761737918, 20753561904, 20744807225, 20735472955, 20725558133, 20715061759, 20703982902, 20692320486, 20680073396, 20667240586,
  20653820859, 20639813312, 20625216773, 20610029914, 20594251362, 20577879698, 20560913455, 20543351240, 20525191488, 20506432583,
  20487072857, 20467110590, 20446544135, 20425371659, 20403591269, 20381201013, 20358199077, 20334583487, 20310351900, 20285502223,
  20260032222, 20233939458, 20207221658, 20179876211, 20151900729, 20123292403, 20094048565, 20064166394, 20033642965, 20002475276,
  19970660202, 19938194489, 19905074789, 19871297639, 19836859451, 19801756520, 19765984976, 19729540946, 19692420258, 19654618580,
  19616131408, 19576954057, 19537081646, 19496509091, 19455231084, 19413242084, 19370536292, 19327107704, 19282949930, 19238056259,
  19192419627, 19146032582, 19098887246, 19050975270, 19002287780, 18952815336, 18902547789, 18851474226, 18799582850, 18746860825,
  18693294087, 18638867061, 18583562315, 18527360031, 18470236368, 18412728340, 18354834243, 18296552345, 18237880906, 18178879765,
  18119576168, 18059875693, 17999776538, 17939272615, 17878366348, 17817055878, 17755339324, 17693214787, 17630675958, 17567725289,
  17504360820, 17440580568, 17376382532, 17311760167, 17246706843, 17181229602, 17115335571, 17049004139, 16982228447, 16915025042,
  16847387033, 16779316958, 16710836508, 16641909907, 16572530011, 16502699312, 16432425237, 16361695581, 16290507914, 16218859768,
  16146748665, 16074172085, 16001132582, 15927627608, 15853649409, 15779195329, 15704267956, 15628864601, 15552993185, 15476640325,
  15399787035, 15322441253, 15244600096, 15166354256, 15087529430, 15008205902, 14928380656, 14848050637, 14767212746, 14685863842,
  14604000740, 14521620211, 14438713076, 14355281920, 14271323370, 14186834007, 14101810359, 14016248904, 13930139875, 13843485841,
  13756283117, 13668527974, 13580216600, 13491338668, 13401896734, 13311886830, 13221304895, 13130146817, 13038408417, 12946085446,
  12853173584, 12759661511, 12665551697, 12570839598, 12475520590, 12379589968, 12283042945, 12185962422, 12088416772, 11990224650,
  11891395664, 11791909528, 11691760736, 11590959069, 11489483433, 11387328028, 11284581964, 11181144042, 11077008074, 10972167777,
  10866616706, 10760348298, 10653355867, 10545649704, 10437205637, 10328016537, 10218075079, 10107391809, 9995941038, 9883714966,
  9770724291, 9656942066, 9542417474, 9427103644, 9310972311, 9194014457, 9076220793, 8957581811, 8838108608, 8717770260,
  8596556472, 8474456689, 8351460016, 8227577750, 8102775861, 7977042477, 7850365393, 7722766333, 7594216128, 7464649377,
  7334106608, 7202561328, 7069976400, 6936377661, 6801704926, 6665993595, 6529169247, 6391253054, 6252216197, 6112037821,
  5970701985, 5828184381, 5684459496, 5539508394, 5393307400, 5245831971, 5097058337, 4946954137, 4795515282, 4642686384,
  4488435554, 4332729166, 4175531416, 4016804030, 3856507144, 3694597110, 3531028400, 3365751562, 3198725025, 3029876784,
  2859144882, 2686462113, 2511754750, 2334941867, 2155934763, 1974634551, 1790935280, 1604705379, 1415803285, 1224066128,
  1029303300, 831290847, 629754961, 424360281, 214679179, 0]

private def c172_out : List Nat :=
[0, 156717140, 312842599, 468376288, 623318111, 777667966, 931425746, 1084591336, 1237164613, 1389145448,
  1540533703, 1691329232, 1841531878, 1991141494, 2140157943, 2288581094, 2436410826, 2583647027, 2730289598, 2876338446,
  3021793487, 3166654644, 3310921847, 3454595033, 3597674147, 3740159140, 3882049971, 4023346604, 4164049010, 4304157167,
  4443671059, 4582590675, 4720916011, 4858647068, 4995783854, 5132326381, 5268274666, 5403628731, 5538388605, 5672554321,
  5806125918, 5939103439, 6071486932, 6203276449, 6334472046, 6465073784, 6595081727, 6724495943, 6853316504, 6981543486,
  7109176967, 7236217029, 7362663758, 7488517242, 7613777572, 7738444843, 7862519152, 7986000599, 8108889286, 8231185317,
  8352888799, 8473999843, 8594518559, 8714445060, 8833779460, 8952521875, 9070672422, 9188231220, 9305198389, 9421574050,
  9537358325, 9652551337, 9767153209, 9881164065, 9994584029, 10107413227, 10219651783, 10331299822, 10442357469, 10552824850,
  10662702088, 10771989308, 10880686632, 10988794184, 11096312085, 11203240456, 11309579416, 11415329085, 11520489579, 11625061014,
  11729043503, 11832437159, 11935242092, 12037458409, 12139086217, 12240125622, 12340576734, 12440439658, 12539714499, 12638401355,
  12736500323, 12834011496, 12930934963, 13027270808, 13123019115, 13218179963, 13312753426, 13406739574, 13500138472, 13592950179,
  13685174749, 13776812231, 13867862670, 13958326102, 14048202560, 14137492070, 14226194651, 14314310317, 14401839074, 14488780923,
  14575135858, 14660903867, 14746084930, 14830679020, 14914686101, 14998106130, 15080939054, 15163184813, 15244843336, 15325914545,
  15406398352, 15486294659, 15565603358, 15644324331, 15722457450, 15800002576, 15876959559, 15953328238, 16029108440, 16104299979,
  16178902658, 16252916266, 16326340578, 16399175358, 16471420354, 16543075300, 16614139916, 16684613905, 16754496956, 16823788740,
  16892488913, 16960597111, 17028112954, 17095036043, 17161365959, 17227102263, 17292244497, 17356792181, 17420744813, 17484101866,
  17546862790, 17609027011, 17670593927, 17731562909, 17791933300, 17851704412, 17910875528, 17969445896, 18027414731, 18084781210,
  18141544473, 18197703618, 18253257700, 18308205728, 18362546662, 18416279409, 18469402819, 18521915680, 18573816712, 18625104561,
  18675777791, 18725834872, 18775274167, 18824093912, 18872295474, 18919880203, 18966849430, 19013204469, 19058946974, 19104078748,
  19148601034, 19192515058, 19235822003, 19278523059, 19320619399, 19362112177, 19403002531, 19443291554, 19482980348, 19522069997,
  19560561567, 19598456107, 19635754620, 19672458066, 19708567440, 19744083773, 19779007970, 19813340890, 19847083485, 19880236660,
  19912801329, 19944778529, 19976169080, 20006973759, 20037193350, 20066828678, 20095880490, 20124349516, 20152236468, 20179542038,
  20206266899, 20232411737, 20257977217, 20282963957, 20307372555, 20331203620, 20354457742, 20377135555, 20399237610, 20420764345,
  20441716242, 20462093763, 20481897894, 20501128603, 20519786324, 20537871471, 20555384439, 20572325602, 20588695313, 20604493905,
  20619721690, 20634378925, 20648465880, 20661982805, 20674929928, 20687307455, 20699115572, 20710354405, 20721024095, 20731124761,
  20740656500, 20749619386, 20758013432, 20765838666, 20773095093, 20779782694, 20785901427, 20791451225, 20796431997, 20800843628,
  20804685937, 20807958758, 20810661902, 20812795151, 20814358263, 20815350969, 20815773484, 20815626419, 20814909326, 20813621817,
  20811763388, 20809333505, 20806331695, 20802757365, 20798609891, 20793889171, 20788594516, 20782725204, 20776280481, 20769259560,
  20761661621, 20753485809, 20744731334, 20735397270, 20725482656, 20714986492, 20703907847, 20692245645, 20679998771, 20667166179,
  20653746673, 20639739348, 20625143034, 20609956402, 20594178079, 20577806645, 20560840634, 20543278653, 20525119137, 20506360470,
  20487000985, 20467038960, 20446472749, 20425300519, 20403520377, 20381130371, 20358128686, 20334513349, 20310282017, 20285432597,
  20259962855, 20233870352, 20207152814, 20179807632, 20151832416, 20123224358, 20093980790, 20064098890, 20033575734, 20002408320,
  19970593523, 19938128088, 19905008668, 19871231799, 19836793894, 19801691248, 19765919991, 19729476249, 19692355851, 19654554464,
  19616067585, 19576890529, 19537018414, 19496446157, 19455168450, 19413179751, 19370474262, 19327045978, 19282888510, 19237995146,
  19192358823, 19145972088, 19098827064, 19050915402, 19002228227, 18952756100, 18902488871, 18851415627, 18799524572, 18746802869,
  18693236454, 18638809754, 18583505335, 18527303379, 18470180045, 18412672347, 18354778579, 18296497010, 18237825900, 18178825088,
  18119521820, 18059821675, 17999722850, 17939219256, 17878313318, 17817003177, 17755286953, 17693162745, 17630624246, 17567673907,
  17504309767, 17440529845, 17376332139, 17311710103, 17246657108, 17181180196, 17115286494, 17048955391, 16982180028, 16914976952,
  16847339272, 16779269527, 16710789406, 16641863134, 16572483567, 16502653197, 16432379451, 16361650124, 16290462786, 16218814969,
  16146704195, 16074127944, 16001088771, 15927584126, 15853606256, 15779152505, 15704225461, 15628822436, 15552951349, 15476598819,
  15399745858, 15322400406, 15244559578, 15166314068, 15087489572, 15008166373, 14928341456, 14848011766, 14767174204, 14685825629,
  14603962856, 14521582656, 14438675850, 14355245023, 14271286803, 14186797769, 14101774451, 14016213325, 13930104625, 13843450921,
  13756248527, 13668493714, 13580182669, 13491305067, 13401863463, 13311853888, 13221272283, 13130114535, 13038376464, 12946053822,
  12853142289, 12759630546, 12665521061, 12570809291, 12475490612, 12379560319, 12283013625, 12185933431, 12088388110, 11990196318,
  11891367661, 11791881854, 11691733392, 11590932055, 11489456749, 11387301673, 11284555939, 11181118346, 11076982707, 10972142739,
  10866591997, 10760323918, 10653331817, 10545625983, 10437182246, 10327993476, 10218052348, 10107369407, 9995918965, 9883693222,
  9770702877, 9656920982, 9542396719, 9427083219, 9310952215, 9193994691, 9076201357, 8957562704, 8838089830, 8717751811,
  8596538352, 8474438898, 8351442555, 8227560619, 8102759060, 7977026006, 7850349251, 7722750520, 7594200645, 7464634223,
  7334091783, 7202546832, 7069962233, 6936363823, 6801691418, 6665980417, 6529156398, 6391240535, 6252204007, 6112025961,
  5970690455, 5828173181, 5684448625, 5539497853, 5393297189, 5245822090, 5097048785, 4946944915, 4795506389, 4642677821,
  4488427320, 4332721262, 4175523841, 4016796785, 3856500228, 3694590523, 3531022142, 3365745634, 3198719426, 3029871514,
  2859139942, 2686457502, 2511750468, 2334937914, 2155931139, 1974631257, 1790932316, 1604702744, 1415800979, 1224064152,
  1029301653, 831289530, 629753973, 424359622, 214678849, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 525 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 395 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 94809969 95544930 1000000 tailC_130_1024 395 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 254437152802 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    254437152802 * 734961 ^ 80 ≤ 6 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 6 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 525, (runPrimalTours 525 130 1024 80 (gsInitList180 525)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 525) (b := 130) (epsP := 1024) (s_sub_b := 395) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 94809969) (bp := 95544930) (p := 734961) (q := 1000000)
    (D := 1000000000) (A := 254437152802) (B := 6) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 525 170 44000 5 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 355) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 525 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 354) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 525 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 353) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 525 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 353) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 525 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 525 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 525 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 525 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 525 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 525 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 525 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 525 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 156717135 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 525 W14_D_FIN W14_EPS_172 (runCone 525 w14OuterCone c172_out) = 156717135 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 156717135 D24 (1067549 * 1067549) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 525 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 525 525 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 525 525 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 525, (gsSchedUQ24_180 525 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 525 w14OuterStages = (runPrimalTours 525 172 W14_EPS_172 23 (runPrimalTours 525 171 W14_EPS_172 3 (runPrimalTours 525 170 W14_EPS_172 5 (runPrimalTours 525 130 W14_EPS_PRE 80 (gsInitList180 525))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 525 w14OuterStages = (runPrimalTours 525 172 44000 23 (runPrimalTours 525 171 44000 3 (runPrimalTours 525 170 44000 5 (runPrimalTours 525 130 1024 80 (gsInitList180 525))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 525, (runPrimalTours 525 170 44000 5 (runPrimalTours 525 130 1024 80 (gsInitList180 525))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  have h2 : ∀ r ≤ 525, (runPrimalTours 525 171 44000 3 (runPrimalTours 525 170 44000 5 (runPrimalTours 525 130 1024 80 (gsInitList180 525)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 525 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 525) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 525) (le_refl 525)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 525) (le_refl 525)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 156717135 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 525 W14_D_FIN W14_EPS_172
            (runCone 525 w14OuterCone (gsSchedUQ24_180 525 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 525 W14_D_FIN W14_EPS_172 (runCone 525 w14OuterCone c172_out) := hmono_n
      _ = 156717135 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((156717135 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1067549 * 1067549 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
