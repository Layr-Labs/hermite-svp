import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 653` Hermite Multiplier (`gamma = 3265854 / 10000 = 326.585400`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x3 -> 170x6 -> 171x3 -> 172x16` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `194236216` (`gamma_exact = 326.585025 <= 326.585400`).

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
def W14_GAMMA_NUM : Nat := 3265854
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 6 W14_EPS_172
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
[0, 1646878976, 3288706176, 4925481600, 6557205248, 8183877120, 9805497216, 11422065536, 13033582080, 14640046848,
  16241459840, 17837821056, 19429130496, 21015388160, 22596594048, 24172748160, 25743850496, 27309901056, 28870899840, 30426846848,
  31977742080, 33523585536, 35064377216, 36600117120, 38130805248, 39656441600, 41177026176, 42692558976, 44203040000, 45708469248,
  47208846720, 48704172416, 50194446336, 51679668480, 53159838848, 54634957440, 56105024256, 57570039296, 59030002560, 60484914048,
  61934773760, 63379581696, 64819337856, 66254042240, 67683694848, 69108295680, 70527844736, 71942342016, 73351787520, 74756181248,
  76155523200, 77549813376, 78939051776, 80323238400, 81702373248, 83076456320, 84445487616, 85809467136, 87168394880, 88522270848,
  89871095040, 91214867456, 92553588096, 93887256960, 95215874048, 96539439360, 97857952896, 99171414656, 100479824640, 101783182848,
  103081489280, 104374743936, 105662946816, 106946097920, 108224197248, 109497244800, 110765240576, 112028184576, 113286076800, 114538917248,
  115786705920, 117029442816, 118267127936, 119499761280, 120727342848, 121949872640, 123167350656, 124379776896, 125587151360, 126789474048,
  127986744960, 129178964096, 130366131456, 131548247040, 132725310848, 133897322880, 135064283136, 136226191616, 137383048320, 138534853248,
  139681606400, 140823307776, 141959957376, 143091555200, 144218101248, 145339595520, 146456038016, 147567428736, 148673767680, 149775054848,
  150871290240, 151962473856, 153048605696, 154129685760, 155205714048, 156276690560, 157342615296, 158403488256, 159459309440, 160510078848,
  161555796480, 162596462336, 163632076416, 164662638720, 165688149248, 166708608000, 167724014976, 168734370176, 169739673600, 170739925248,
  171735125120, 172725273216, 173710369536, 174690414080, 175665406848, 176635347840, 177600237056, 178560074496, 179514860160, 180464594048,
  181409276160, 182348906496, 183283485056, 184213011840, 185137486848, 186056910080, 186971281536, 187880601216, 188784869120, 189684085248,
  190578249600, 191467362176, 192351422976, 193230432000, 194104389248, 194973294720, 195837148416, 196695950336, 197549700480, 198398398848,
  199242045440, 200080640256, 200914183296, 201742674560, 202566114048, 203384501760, 204197837696, 205006121856, 205809354240, 206607534848,
  207400663680, 208188740736, 208971766016, 209749739520, 210522661248, 211290531200, 212053349376, 212811115776, 213563830400, 214311493248,
  215054104320, 215791663616, 216524171136, 217251626880, 217974030848, 218691383040, 219403683456, 220110932096, 220813128960, 221510274048,
  222202367360, 222889408896, 223571398656, 224248336640, 224920222848, 225587057280, 226248839936, 226905570816, 227557249920, 228203877248,
  228845452800, 229481976576, 230113448576, 230739868800, 231361237248, 231977553920, 232588818816, 233195031936, 233796193280, 234392302848,
  234983360640, 235569366656, 236150320896, 236726223360, 237297074048, 237862872960, 238423620096, 238979315456, 239529959040, 240075550848,
  240616090880, 241151579136, 241682015616, 242207400320, 242727733248, 243243014400, 243753243776, 244258421376, 244758547200, 245253621248,
  245743643520, 246228614016, 246708532736, 247183399680, 247653214848, 248117978240, 248577689856, 249032349696, 249481957760, 249926514048,
  250366018560, 250800471296, 251229872256, 251654221440, 252073518848, 252487764480, 252896958336, 253301100416, 253700190720, 254094229248,
  254483216000, 254867150976, 255246034176, 255619865600, 255988645248, 256352373120, 256711049216, 257064673536, 257413246080, 257756766848,
  258095235840, 258428653056, 258757018496, 259080332160, 259398594048, 259711804160, 260019962496, 260323069056, 260621123840, 260914126848,
  261202078080, 261484977536, 261762825216, 262035621120, 262303365248, 262566057600, 262823698176, 263076286976, 263323824000, 263566309248,
  263803742720, 264036124416, 264263454336, 264485732480, 264702958848, 264915133440, 265122256256, 265324327296, 265521346560, 265713314048,
  265900229760, 266082093696, 266258905856, 266430666240, 266597374848, 266759031680, 266915636736, 267067190016, 267213691520, 267355141248,
  267491539200, 267622885376, 267749179776, 267870422400, 267986613248, 268097752320, 268203839616, 268304875136, 268400858880, 268491790848,
  268577671040, 268658499456, 268734276096, 268805000960, 268870674048, 268931295360, 268986864896, 269037382656, 269082848640, 269123262848,
  269158625280, 269188935936, 269214194816, 269234401920, 269249557248, 269259660800, 269264712576, 269264712576, 269259660800, 269249557248,
  269234401920, 269214194816, 269188935936, 269158625280, 269123262848, 269082848640, 269037382656, 268986864896, 268931295360, 268870674048,
  268805000960, 268734276096, 268658499456, 268577671040, 268491790848, 268400858880, 268304875136, 268203839616, 268097752320, 267986613248,
  267870422400, 267749179776, 267622885376, 267491539200, 267355141248, 267213691520, 267067190016, 266915636736, 266759031680, 266597374848,
  266430666240, 266258905856, 266082093696, 265900229760, 265713314048, 265521346560, 265324327296, 265122256256, 264915133440, 264702958848,
  264485732480, 264263454336, 264036124416, 263803742720, 263566309248, 263323824000, 263076286976, 262823698176, 262566057600, 262303365248,
  262035621120, 261762825216, 261484977536, 261202078080, 260914126848, 260621123840, 260323069056, 260019962496, 259711804160, 259398594048,
  259080332160, 258757018496, 258428653056, 258095235840, 257756766848, 257413246080, 257064673536, 256711049216, 256352373120, 255988645248,
  255619865600, 255246034176, 254867150976, 254483216000, 254094229248, 253700190720, 253301100416, 252896958336, 252487764480, 252073518848,
  251654221440, 251229872256, 250800471296, 250366018560, 249926514048, 249481957760, 249032349696, 248577689856, 248117978240, 247653214848,
  247183399680, 246708532736, 246228614016, 245743643520, 245253621248, 244758547200, 244258421376, 243753243776, 243243014400, 242727733248,
  242207400320, 241682015616, 241151579136, 240616090880, 240075550848, 239529959040, 238979315456, 238423620096, 237862872960, 237297074048,
  236726223360, 236150320896, 235569366656, 234983360640, 234392302848, 233796193280, 233195031936, 232588818816, 231977553920, 231361237248,
  230739868800, 230113448576, 229481976576, 228845452800, 228203877248, 227557249920, 226905570816, 226248839936, 225587057280, 224920222848,
  224248336640, 223571398656, 222889408896, 222202367360, 221510274048, 220813128960, 220110932096, 219403683456, 218691383040, 217974030848,
  217251626880, 216524171136, 215791663616, 215054104320, 214311493248, 213563830400, 212811115776, 212053349376, 211290531200, 210522661248,
  209749739520, 208971766016, 208188740736, 207400663680, 206607534848, 205809354240, 205006121856, 204197837696, 203384501760, 202566114048,
  201742674560, 200914183296, 200080640256, 199242045440, 198398398848, 197549700480, 196695950336, 195837148416, 194973294720, 194104389248,
  193230432000, 192351422976, 191467362176, 190578249600, 189684085248, 188784869120, 187880601216, 186971281536, 186056910080, 185137486848,
  184213011840, 183283485056, 182348906496, 181409276160, 180464594048, 179514860160, 178560074496, 177600237056, 176635347840, 175665406848,
  174690414080, 173710369536, 172725273216, 171735125120, 170739925248, 169739673600, 168734370176, 167724014976, 166708608000, 165688149248,
  164662638720, 163632076416, 162596462336, 161555796480, 160510078848, 159459309440, 158403488256, 157342615296, 156276690560, 155205714048,
  154129685760, 153048605696, 151962473856, 150871290240, 149775054848, 148673767680, 147567428736, 146456038016, 145339595520, 144218101248,
  143091555200, 141959957376, 140823307776, 139681606400, 138534853248, 137383048320, 136226191616, 135064283136, 133897322880, 132725310848,
  131548247040, 130366131456, 129178964096, 127986744960, 126789474048, 125587151360, 124379776896, 123167350656, 121949872640, 120727342848,
  119499761280, 118267127936, 117029442816, 115786705920, 114538917248, 113286076800, 112028184576, 110765240576, 109497244800, 108224197248,
  106946097920, 105662946816, 104374743936, 103081489280, 101783182848, 100479824640, 99171414656, 97857952896, 96539439360, 95215874048,
  93887256960, 92553588096, 91214867456, 89871095040, 88522270848, 87168394880, 85809467136, 84445487616, 83076456320, 81702373248,
  80323238400, 78939051776, 77549813376, 76155523200, 74756181248, 73351787520, 71942342016, 70527844736, 69108295680, 67683694848,
  66254042240, 64819337856, 63379581696, 61934773760, 60484914048, 59030002560, 57570039296, 56105024256, 54634957440, 53159838848,
  51679668480, 50194446336, 48704172416, 47208846720, 45708469248, 44203040000, 42692558976, 41177026176, 39656441600, 38130805248,
  36600117120, 35064377216, 33523585536, 31977742080, 30426846848, 28870899840, 27309901056, 25743850496, 24172748160, 22596594048,
  21015388160, 19429130496, 17837821056, 16241459840, 14640046848, 13033582080, 11422065536, 9805497216, 8183877120, 6557205248,
  4925481600, 3288706176, 1646878976, 0]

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
[0, 235432265, 470145051, 704138360, 937412192, 1169966549, 1401801432, 1632916843, 1863312782, 2092989250,
  2321946248, 2550183777, 2777701837, 3004500429, 3230579553, 3455939208, 3680579395, 3904500113, 4127701362, 4350183142,
  4571945451, 4792988289, 5013311655, 5232915547, 5451799964, 5669964904, 5887410365, 6104136346, 6320142845, 6535429859,
  6749997386, 6963845424, 7176973970, 7389383022, 7601072576, 7812042630, 8022293181, 8231824226, 8440635762, 8648727785,
  8856100293, 9062753282, 9268686749, 9473900691, 9678395104, 9882169985, 10085225331, 10287561139, 10489177405, 10690074126,
  10890251299, 11089708921, 11288446989, 11486465500, 11683764452, 11880343841, 12076203665, 12271343922, 12465764610, 12659465726,
  12852447268, 13044709235, 13236251625, 13427074436, 13617177668, 13806561319, 13995225388, 14183169875, 14370394780, 14556900102,
  14742685842, 14927752000, 15112098577, 15295725574, 15478632991, 15660820831, 15842289095, 16023037784, 16203066902, 16382376450,
  16560966432, 16738836851, 16915987710, 17092419013, 17268130763, 17443122965, 17617395624, 17790948744, 17963782330, 18135896388,
  18307290923, 18477965941, 18647921448, 18817157450, 18985673953, 19153470965, 19320548492, 19486906542, 19652545121, 19817464237,
  19981663898, 20145144111, 20307904885, 20469946227, 20631268145, 20791870647, 20951753742, 21110917437, 21269361740, 21427086660,
  21584092204, 21740378381, 21895945198, 22050792662, 22204920781, 22358329563, 22511019014, 22662989140, 22814239948, 22964771444,
  23114583633, 23263676520, 23412050109, 23559704404, 23706639409, 23852855125, 23998351555, 24143128699, 24287186557, 24430525128,
  24573144410, 24715044400, 24856225093, 24996686484, 25136428565, 25275451328, 25413754763, 25551338857, 25688203597, 25824348968,
  25959774953, 26094481535, 26228468695, 26361736414, 26494284672, 26626113447, 26757222718, 26887612464, 27017282662, 27146233289,
  27274464324, 27401975744, 27528767526, 27654839648, 27780192088, 27904824825, 28028737838, 28151931106, 28274404609, 28396158328,
  28517192244, 28637506339, 28757100597, 28875975001, 28994129536, 29111564189, 29228278946, 29344273795, 29459548726, 29574103729,
  29687938796, 29801053920, 29913449095, 30025124317, 30136079583, 30246314891, 30355830241, 30464625634, 30572701072, 30680056560,
  30786692103, 30892607708, 30997803384, 31102279141, 31206034990, 31309070945, 31411387021, 31512983234, 31613859601, 31714016141,
  31813452875, 31912169825, 32010167014, 32107444467, 32204002209, 32299840268, 32394958671, 32489357449, 32583036631, 32675996250,
  32768236338, 32859756928, 32950558055, 33040639755, 33130002063, 33218645016, 33306568652, 33393773009, 33480258125, 33566024040,
  33651070793, 33735398423, 33819006970, 33901896475, 33984066977, 34065518516, 34146251131, 34226264862, 34305559748, 34384135827,
  34461993137, 34539131715, 34615551598, 34691252820, 34766235416, 34840499419, 34914044860, 34986871769, 35058980174, 35130370102,
  35201041578, 35270994624, 35340229260, 35408745504, 35476543371, 35543622873, 35609984019, 35675626815, 35740551264, 35804757364,
  35868245111, 35931014496, 35993065506, 36054398123, 36115012324, 36174908081, 36234085361, 36292544126, 36350284330, 36407305923,
  36463608847, 36519193037, 36574058421, 36628204919, 36681632442, 36734340894, 36786330168, 36837600148, 36888150708, 36937981711,
  36987093008, 37035484438, 37083155825, 37130106982, 37176337704, 37221847771, 37266636944, 37310705004, 37354051748, 37396676992,
  37438580567, 37479762321, 37520222117, 37559959839, 37598975382, 37637268655, 37674839582, 37711688101, 37747814163, 37783217733,
  37817898789, 37851857321, 37885093331, 37917606832, 37949397850, 37980466420, 38010812590, 38040436416, 38069337964, 38097517310,
  38124974540, 38151709747, 38177723033, 38203014508, 38227584289, 38251432501, 38274559276, 38296964753, 38318649076, 38339612395,
  38359854866, 38379376651, 38398177915, 38416258828, 38433619564, 38450260301, 38466181221, 38481382513, 38495864380, 38509627025,
  38522670652, 38534995467, 38546601676, 38557489485, 38567659101, 38577110728, 38585844576, 38593860853, 38601159765, 38607741515,
  38613606304, 38618754330, 38623185788, 38626900869, 38629899760, 38632182644, 38633749699, 38634601099, 38634737012, 38634157600,
  38632863019, 38630853420, 38628128948, 38624689742, 38620535933, 38615667644, 38610084988, 38603788069, 38596776983, 38589051815,
  38580612638, 38571459516, 38561592500, 38551011631, 38539716936, 38527708429, 38514986110, 38501549968, 38487399978, 38472536096,
  38456958265, 38440666411, 38423660441, 38405940248, 38387505703, 38368356662, 38348492958, 38327914405, 38306620797, 38284611904,
  38261887474, 38238447232, 38214290878, 38189418086, 38163828504, 38137521753, 38110497424, 38082755079, 38054294251, 38025114439,
  37995215110, 37964595694, 37933255585, 37901194138, 37868410668, 37834904449, 37800674710, 37765720633, 37730041353, 37693635953,
  37656503463, 37618642853, 37580053035, 37540732855, 37500681090, 37459896444, 37418377543, 37376122928, 37333131047, 37289400249,
  37244928774, 37199714739, 37153756128, 37107050771, 37059596324, 37011390233, 36962434620, 36912731653, 36862283380, 36811091688,
  36759158509, 36706485739, 36653075957, 36598930382, 36544050839, 36488439118, 36432096972, 36375026114, 36317228223, 36258704938,
  36199457862, 36139488515, 36078798424, 36017389080, 35955261936, 35892418406, 35828859867, 35764587609, 35699602934, 35633907104,
  35567501344, 35500386839, 35432564686, 35364035993, 35294801829, 35224863224, 35154221168, 35082876612, 35010830466, 34938083601,
  34864636794, 34790490834, 34715646469, 34640104407, 34563865314, 34486929814, 34409299164, 34330975137, 34251958097, 34172248480,
  34091846563, 34010752578, 33928966830, 33846489460, 33763320563, 33679460919, 33594910524, 33509669326, 33423737225, 33337114073,
  33249799672, 33161793774, 33073096213, 32983706638, 32893624645, 32802849779, 32711381667, 32619219743, 32526363386, 32432812060,
  32338565028, 32243621936, 32147982072, 32051644513, 31954608274, 31856872305, 31758435492, 31659296814, 31559455022, 31458908795,
  31357656743, 31255697403, 31153029409, 31049651145, 30945560915, 30840756943, 30735237635, 30629001183, 30522045291, 30414367993,
  30305967134, 30196840290, 30086985254, 29976399375, 29865080293, 29753025095, 29640231052, 29526695237, 29412414583, 29297385926,
  29181605938, 29065071122, 28947777862, 28829722387, 28710900769, 28591308925, 28470942557, 28349797367, 28227868666, 28105151556,
  27981640919, 27857331400, 27732217392, 27606293026, 27479552142, 27351988278, 27223594643, 27094364179, 26964289330, 26833362121,
  26701574125, 26568916413, 26435379504, 26300953310, 26165627063, 26029389265, 25892227498, 25754128355, 25615077286, 25475058395,
  25334054195, 25192045245, 25049009701, 24904922652, 24759754401, 24614110502, 24467998877, 24321406147, 24174313328, 24026728361,
  23878648365, 23730164036, 23581101073, 23431539763, 23281477093, 23130910011, 22979835421, 22828250186, 22676151123, 22523535007,
  22370392662, 22216726676, 22062533680, 21907810258, 21752552942, 21596758213, 21440416308, 21283529800, 21126095008, 20968108206,
  20809565585, 20650456824, 20490784482, 20330544595, 20169733108, 20008345912, 19846378831, 19683827623, 19520687971, 19356948561,
  19192611867, 19027673350, 18862128391, 18695972290, 18529200266, 18361895225, 18194125545, 18025709888, 17856657866, 17686949200,
  17516578389, 17345555221, 17173858608, 17001482757, 16828516784, 16654859497, 16480504715, 16305446162, 16129677400, 15953191874,
  15775982907, 15598060796, 15419401378, 15239997532, 15059841942, 14878945163, 14697281514, 14514843206, 14331640947, 14147647799,
  13962912955, 13777389556, 13591049346, 13403883320, 13215882200, 13027036490, 12837357300, 12646813719, 12455395465, 12263091998,
  12069892437, 11875808094, 11680804955, 11484871163, 11287994530, 11090196798, 10891448817, 10691685204, 10490946507, 10289206254,
  10086427330, 9882635594, 9677770886, 9471868630, 9264854431, 9056749489, 8847525014, 8637160182, 8425639083, 8212937444,
  7999029788, 7783897217, 7567516097, 7349861929, 7130910988, 6910630963, 6689017818, 6466016222, 6241594346, 6015718632,
  5788353345, 5559460292, 5328999692, 5096927990, 4863199761, 4627765666, 4390584259, 4151583676, 3910702119, 3667872559,
  3423021474, 3176068175, 2926924236, 2675491097, 2421663197, 2165309441, 1906288864, 1644439364, 1379571355, 1111462316,
  839840587, 564374390, 284643258, 0]

private def eVec130 : List Nat :=
[0, 6548755, 13083993, 19605584, 26113400, 32607311, 39087189, 45552909, 52004342, 58441363,
  64863846, 71271667, 77664702, 84042826, 90405916, 96753851, 103086508, 109403767, 115705506, 121991605,
  128261946, 134516409, 140754877, 146977231, 153183356, 159373134, 165546451, 171703190, 177843238, 183966482,
  190072807, 196162102, 202234254, 208289153, 214326688, 220346749, 226349226, 232334012, 238300998, 244250077,
  250181142, 256094087, 261988807, 267865197, 273723154, 279562573, 285383352, 291185388, 296968582, 302732831,
  308478036, 314204097, 319910915, 325598393, 331266433, 336914938, 342543813, 348152961, 353742289, 359311701,
  364861105, 370390408, 375899518, 381388344, 386856795, 392304780, 397732212, 403139000, 408525058, 413890298,
  419234633, 424557977, 429860246, 435141355, 440401220, 445639758, 450856886, 456052523, 461226588, 466379000,
  471509680, 476618548, 481705527, 486770539, 491813506, 496834353, 501833005, 506809385, 511763421, 516695039,
  521604165, 526490728, 531354657, 536195881, 541014330, 545809934, 550582625, 555332336, 560058998, 564762546,
  569442913, 574100034, 578733845, 583344283, 587931283, 592494784, 597034725, 601551043, 606043678, 610512572,
  614957665, 619378899, 623776216, 628149559, 632498872, 636824100, 641125188, 645402081, 649654726, 653883071,
  658087062, 662266650, 666421782, 670552410, 674658482, 678739951, 682796769, 686828888, 690836262, 694818844,
  698776589, 702709452, 706617389, 710500357, 714358313, 718191215, 721999021, 725781691, 729539185, 733271462,
  736978486, 740660216, 744316617, 747947650, 751553281, 755133473, 758688192, 762217404, 765721075, 769199174,
  772651667, 776078525, 779479715, 782855209, 786204976, 789528990, 792827221, 796099643, 799346230, 802566955,
  805761793, 808930722, 812073716, 815190753, 818281811, 821346868, 824385904, 827398898, 830385831, 833346685,
  836281441, 839190082, 842072591, 844928953, 847759153, 850563175, 853341006, 856092633, 858818043, 861517225,
  864190167, 866836860, 869457293, 872051457, 874619344, 877160946, 879676257, 882165269, 884627978, 887064377,
  889474464, 891858233, 894215683, 896546810, 898851612, 901130090, 903382242, 905608069, 907807571, 909980749,
  912127607, 914248147, 916342371, 918410285, 920451893, 922467200, 924456211, 926418934, 928355376, 930265543,
  932149445, 934007091, 935838490, 937643651, 939422587, 941175307, 942901824, 944602151, 946276300, 947924285,
  949546120, 951141820, 952711400, 954254876, 955772265, 957263583, 958728848, 960168078, 961581291, 962968507,
  964329745, 965665026, 966974370, 968257799, 969515334, 970746997, 971952811, 973132801, 974286988, 975415398,
  976518055, 977594985, 978646213, 979671766, 980671670, 981645953, 982594641, 983517764, 984415350, 985287428,
  986134026, 986955177, 987750908, 988521252, 989266240, 989985903, 990680274, 991349385, 991993269, 992611959,
  993205490, 993773895, 994317208, 994835466, 995328704, 995796957, 996240261, 996658654, 997052173, 997420858,
  997764749, 998083885, 998378309, 998648062, 998893189, 999113732, 999309737, 999481248, 999628313, 999750979,
  999849291, 999923301, 999973055, 999998605, 1000000000, 999977292, 999930532, 999859773, 999765068, 999646470,
  999504033, 999337813, 999147865, 998934244, 998697007, 998436211, 998151913, 997844172, 997513045, 997158593,
  996780874, 996379948, 995955876, 995508718, 995038536, 994545392, 994029346, 993490463, 992928805, 992344435,
  991737417, 991107815, 990455693, 989781116, 989084149, 988364857, 987623306, 986859563, 986073693, 985265762,
  984435839, 983583990, 982710282, 981814783, 980897562, 979958686, 978998223, 978016243, 977012814, 975988006,
  974941887, 973874527, 972785997, 971676365, 970545701, 969394077, 968221562, 967028227, 965814142, 964579379,
  963324008, 962048101, 960751729, 959434962, 958097874, 956740534, 955363015, 953965389, 952547727, 951110101,
  949652584, 948175247, 946678163, 945161404, 943625042, 942069150, 940493799, 938899063, 937285013, 935651723,
  933999265, 932327710, 930637133, 928927605, 927199199, 925451988, 923686044, 921901440, 920098248, 918276541,
  916436392, 914577873, 912701056, 910806014, 908892819, 906961545, 905012263, 903045045, 901059964, 899057092,
  897036501, 894998264, 892942451, 890869137, 888778391, 886670287, 884544896, 882402289, 880242538, 878065715,
  875871892, 873661139, 871433528, 869189129, 866928015, 864650256, 862355980, 860045314, 857718385, 855375317,
  853016234, 850641260, 848250517, 845844126, 843422207, 840984881, 838532265, 836064477, 833581635, 831083852,
  828571246, 826043929, 823502015, 820945616, 818374843, 815789807, 813190619, 810577385, 807950216, 805309217,
  802654496, 799986157, 797304306, 794609047, 791900482, 789178714, 786443845, 783695975, 780935204, 778161632,
  775375357, 772576476, 769765088, 766941287, 764105170, 761256831, 758396364, 755523863, 752639419, 749743126,
  746835073, 743915353, 740984053, 738041264, 735087073, 732121569, 729144838, 726156967, 723158042, 720148147,
  717127367, 714095786, 711053486, 708000551, 704937061, 701863099, 698778745, 695684078, 692579178, 689464124,
  686338994, 683203865, 680058814, 676903918, 673739252, 670564892, 667380912, 664187385, 660984387, 657771988,
  654550262, 651319281, 648079115, 644829835, 641571512, 638304215, 635028012, 631742973, 628449166, 625146657,
  621835514, 618515803, 615187590, 611850941, 608505921, 605152593, 601791021, 598421270, 595043402, 591657480,
  588263564, 584861718, 581452002, 578034476, 574609201, 571176235, 567735640, 564287472, 560831790, 557368652,
  553898116, 550420238, 546935075, 543442683, 539943117, 536436433, 532922685, 529401928, 525874215, 522339601,
  518798138, 515249878, 511694875, 508133180, 504564845, 500989920, 497408456, 493820504, 490226114, 486625334,
  483018215, 479404804, 475785151, 472159304, 468527310, 464895316, 461263322, 457631328, 453999334, 450367340,
  446735346, 443103352, 439471358, 435839364, 432207370, 428575376, 424943382, 421311388, 417679394, 414047400,
  410415406, 406783412, 403151418, 399519424, 395887430, 392255436, 388623442, 384991448, 381359454, 377727460,
  374095466, 370463472, 366831478, 363199484, 359567490, 355935496, 352303502, 348671508, 345039514, 341407520,
  337775526, 334143532, 330511538, 326879544, 323247550, 319615556, 315983562, 312351568, 308719574, 305087580,
  301455585, 297823590, 294191595, 290559600, 286927605, 283295610, 279663615, 276031620, 272399625, 268767630,
  265135635, 261503640, 257871645, 254239650, 250607655, 246975660, 243343665, 239711670, 236079675, 232447680,
  228815685, 225183690, 221551695, 217919700, 214287705, 210655710, 207023715, 203391720, 199759725, 196127730,
  192495735, 188863740, 185231745, 181599750, 177967755, 174335760, 170703765, 167071770, 163439775, 159807780,
  156175785, 152543790, 148911795, 145279800, 141647805, 138015810, 134383815, 130751820, 127119825, 123487830,
  119855835, 116223840, 112591845, 108959850, 105327855, 101695860, 98063865, 94431870, 90799875, 87167880,
  83535885, 79903890, 76271895, 72639900, 69007905, 65375910, 61743915, 58111920, 54479925, 50847930,
  47215935, 43583940, 39951945, 36319950, 32687955, 29055960, 25423965, 21791970, 18159975, 14527980,
  10895985, 7263990, 3631995, 0]

private def u130 : List Nat :=
[0, 235432266, 470145052, 704138361, 937412193, 1169966550, 1401801433, 1632916844, 1863312784, 2092989252,
  2321946250, 2550183779, 2777701839, 3004500431, 3230579555, 3455939210, 3680579398, 3904500116, 4127701365, 4350183145,
  4571945454, 4792988292, 5013311658, 5232915550, 5451799968, 5669964908, 5887410369, 6104136350, 6320142849, 6535429863,
  6749997390, 6963845428, 7176973975, 7389383027, 7601072581, 7812042635, 8022293186, 8231824231, 8440635767, 8648727790,
  8856100299, 9062753288, 9268686755, 9473900697, 9678395110, 9882169991, 10085225337, 10287561145, 10489177411, 10690074133,
  10890251306, 11089708928, 11288446996, 11486465507, 11683764459, 11880343848, 12076203672, 12271343929, 12465764618, 12659465734,
  12852447276, 13044709243, 13236251633, 13427074444, 13617177676, 13806561327, 13995225396, 14183169884, 14370394789, 14556900111,
  14742685851, 14927752009, 15112098586, 15295725583, 15478633000, 15660820840, 15842289105, 16023037794, 16203066912, 16382376460,
  16560966442, 16738836861, 16915987720, 17092419023, 17268130773, 17443122975, 17617395635, 17790948755, 17963782341, 18135896399,
  18307290934, 18477965952, 18647921459, 18817157461, 18985673964, 19153470976, 19320548504, 19486906554, 19652545133, 19817464249,
  19981663910, 20145144123, 20307904897, 20469946239, 20631268157, 20791870659, 20951753754, 21110917450, 21269361753, 21427086673,
  21584092217, 21740378394, 21895945211, 22050792675, 22204920794, 22358329576, 22511019027, 22662989153, 22814239961, 22964771458,
  23114583647, 23263676534, 23412050123, 23559704418, 23706639423, 23852855139, 23998351569, 24143128713, 24287186571, 24430525142,
  24573144424, 24715044415, 24856225108, 24996686499, 25136428580, 25275451343, 25413754778, 25551338872, 25688203612, 25824348983,
  25959774968, 26094481550, 26228468710, 26361736429, 26494284688, 26626113463, 26757222734, 26887612480, 27017282678, 27146233305,
  27274464340, 27401975760, 27528767542, 27654839664, 27780192104, 27904824841, 28028737854, 28151931122, 28274404625, 28396158345,
  28517192261, 28637506356, 28757100614, 28875975018, 28994129553, 29111564206, 29228278963, 29344273812, 29459548743, 29574103746,
  29687938813, 29801053937, 29913449112, 30025124334, 30136079600, 30246314909, 30355830259, 30464625652, 30572701090, 30680056578,
  30786692121, 30892607726, 30997803402, 31102279159, 31206035008, 31309070963, 31411387039, 31512983252, 31613859619, 31714016159,
  31813452893, 31912169843, 32010167032, 32107444485, 32204002227, 32299840287, 32394958690, 32489357468, 32583036650, 32675996269,
  32768236357, 32859756947, 32950558074, 33040639774, 33130002082, 33218645035, 33306568671, 33393773028, 33480258144, 33566024059,
  33651070812, 33735398442, 33819006989, 33901896494, 33984066996, 34065518535, 34146251150, 34226264881, 34305559767, 34384135846,
  34461993156, 34539131735, 34615551618, 34691252840, 34766235436, 34840499439, 34914044880, 34986871789, 35058980194, 35130370122,
  35201041598, 35270994644, 35340229280, 35408745524, 35476543391, 35543622893, 35609984039, 35675626835, 35740551284, 35804757384,
  35868245131, 35931014516, 35993065526, 36054398143, 36115012344, 36174908101, 36234085381, 36292544146, 36350284350, 36407305943,
  36463608867, 36519193057, 36574058441, 36628204939, 36681632462, 36734340914, 36786330188, 36837600168, 36888150728, 36937981731,
  36987093028, 37035484458, 37083155845, 37130107002, 37176337724, 37221847791, 37266636964, 37310705024, 37354051768, 37396677012,
  37438580587, 37479762341, 37520222137, 37559959859, 37598975402, 37637268675, 37674839602, 37711688121, 37747814183, 37783217753,
  37817898809, 37851857341, 37885093351, 37917606852, 37949397870, 37980466440, 38010812610, 38040436436, 38069337984, 38097517330,
  38124974560, 38151709767, 38177723053, 38203014528, 38227584309, 38251432521, 38274559296, 38296964773, 38318649096, 38339612415,
  38359854886, 38379376671, 38398177935, 38416258848, 38433619584, 38450260321, 38466181241, 38481382533, 38495864400, 38509627045,
  38522670672, 38534995487, 38546601696, 38557489505, 38567659121, 38577110748, 38585844596, 38593860873, 38601159785, 38607741535,
  38613606324, 38618754350, 38623185808, 38626900889, 38629899780, 38632182664, 38633749719, 38634601119, 38634737032, 38634157620,
  38632863039, 38630853440, 38628128968, 38624689762, 38620535953, 38615667664, 38610085008, 38603788089, 38596777003, 38589051835,
  38580612658, 38571459536, 38561592520, 38551011651, 38539716956, 38527708449, 38514986130, 38501549988, 38487399998, 38472536116,
  38456958284, 38440666430, 38423660460, 38405940267, 38387505722, 38368356681, 38348492977, 38327914424, 38306620816, 38284611923,
  38261887493, 38238447251, 38214290897, 38189418105, 38163828523, 38137521772, 38110497443, 38082755098, 38054294270, 38025114458,
  37995215129, 37964595713, 37933255604, 37901194157, 37868410687, 37834904468, 37800674729, 37765720652, 37730041372, 37693635971,
  37656503481, 37618642871, 37580053053, 37540732873, 37500681108, 37459896462, 37418377561, 37376122946, 37333131065, 37289400267,
  37244928792, 37199714757, 37153756146, 37107050789, 37059596342, 37011390251, 36962434638, 36912731671, 36862283398, 36811091706,
  36759158527, 36706485757, 36653075974, 36598930399, 36544050856, 36488439135, 36432096989, 36375026131, 36317228240, 36258704955,
  36199457879, 36139488532, 36078798441, 36017389097, 35955261953, 35892418423, 35828859884, 35764587626, 35699602951, 35633907121,
  35567501361, 35500386855, 35432564702, 35364036009, 35294801845, 35224863240, 35154221184, 35082876628, 35010830482, 34938083617,
  34864636810, 34790490850, 34715646485, 34640104423, 34563865330, 34486929830, 34409299180, 34330975153, 34251958113, 34172248495,
  34091846578, 34010752593, 33928966845, 33846489475, 33763320578, 33679460934, 33594910539, 33509669341, 33423737240, 33337114088,
  33249799687, 33161793789, 33073096228, 32983706653, 32893624660, 32802849794, 32711381681, 32619219757, 32526363400, 32432812074,
  32338565042, 32243621950, 32147982086, 32051644527, 31954608288, 31856872319, 31758435506, 31659296828, 31559455036, 31458908809,
  31357656757, 31255697417, 31153029422, 31049651158, 30945560928, 30840756956, 30735237648, 30629001196, 30522045304, 30414368006,
  30305967147, 30196840303, 30086985267, 29976399388, 29865080306, 29753025108, 29640231065, 29526695249, 29412414595, 29297385938,
  29181605950, 29065071134, 28947777874, 28829722399, 28710900781, 28591308937, 28470942569, 28349797379, 28227868678, 28105151568,
  27981640931, 27857331412, 27732217403, 27606293037, 27479552153, 27351988289, 27223594654, 27094364190, 26964289341, 26833362132,
  26701574136, 26568916424, 26435379515, 26300953321, 26165627074, 26029389276, 25892227508, 25754128365, 25615077296, 25475058405,
  25334054205, 25192045255, 25049009711, 24904922662, 24759754411, 24614110512, 24467998887, 24321406157, 24174313338, 24026728371,
  23878648374, 23730164045, 23581101082, 23431539772, 23281477102, 23130910020, 22979835430, 22828250195, 22676151132, 22523535016,
  22370392671, 22216726685, 22062533689, 21907810266, 21752552950, 21596758221, 21440416316, 21283529808, 21126095016, 20968108214,
  20809565593, 20650456832, 20490784490, 20330544603, 20169733116, 20008345920, 19846378839, 19683827630, 19520687978, 19356948568,
  19192611874, 19027673357, 18862128398, 18695972297, 18529200273, 18361895232, 18194125552, 18025709895, 17856657873, 17686949207,
  17516578396, 17345555227, 17173858614, 17001482763, 16828516790, 16654859503, 16480504721, 16305446168, 16129677406, 15953191880,
  15775982913, 15598060802, 15419401384, 15239997538, 15059841948, 14878945168, 14697281519, 14514843211, 14331640952, 14147647804,
  13962912960, 13777389561, 13591049351, 13403883325, 13215882205, 13027036495, 12837357305, 12646813724, 12455395469, 12263092002,
  12069892441, 11875808098, 11680804959, 11484871167, 11287994534, 11090196802, 10891448821, 10691685208, 10490946511, 10289206258,
  10086427334, 9882635598, 9677770889, 9471868633, 9264854434, 9056749492, 8847525017, 8637160185, 8425639086, 8212937447,
  7999029791, 7783897220, 7567516100, 7349861932, 7130910991, 6910630966, 6689017820, 6466016224, 6241594348, 6015718634,
  5788353347, 5559460294, 5328999694, 5096927992, 4863199763, 4627765668, 4390584261, 4151583678, 3910702121, 3667872561,
  3423021475, 3176068176, 2926924237, 2675491098, 2421663198, 2165309442, 1906288865, 1644439365, 1379571356, 1111462317,
  839840588, 564374391, 284643259, 0]

private def c169_out : List Nat :=
[0, 213883163, 427130481, 639741675, 851716467, 1063054578, 1273755730, 1483819645, 1693246047, 1902034659,
  2110185205, 2317697408, 2524570993, 2730805684, 2936401205, 3141357281, 3345673637, 3549349998, 3752386089, 3954781634,
  4156536358, 4357649985, 4558122240, 4757952847, 4957141531, 5155688017, 5353592030, 5550853296, 5747471540, 5943446488,
  6138777867, 6333465404, 6527508827, 6720907863, 6913662242, 7105771693, 7297235947, 7488054734, 7678227786, 7867754836,
  8056635618, 8244869865, 8432457314, 8619397700, 8805690761, 8991336235, 9176333862, 9360683382, 9544384537, 9727437070,
  9909840724, 10091595245, 10272700379, 10453155874, 10632961478, 10812116941, 10990622015, 11168476452, 11345680006, 11522232433,
  11698133489, 11873382931, 12047980519, 12221926014, 12395219177, 12567859772, 12739847564, 12911182319, 13081863804, 13251891788,
  13421266042, 13589986337, 13758052447, 13925464145, 14092221208, 14258323413, 14423770538, 14588562362, 14752698667, 14916179235,
  15079003850, 15241172296, 15402684360, 15563539829, 15723738491, 15883280135, 16042164552, 16200391534, 16357960874, 16514872366,
  16671125804, 16826720984, 16981657703, 17135935759, 17289554950, 17442515076, 17594815937, 17746457334, 17897439068, 18047760941,
  18197422756, 18346424317, 18494765428, 18642445892, 18789465515, 18935824101, 19081521456, 19226557385, 19370931694, 19514644189,
  19657694676, 19800082960, 19941808846, 20082872140, 20223272647, 20363010172, 20502084519, 20640495492, 20778242893, 20915326525,
  21051746190, 21187501688, 21322592818, 21457019379, 21590781168, 21723877981, 21856309612, 21988075853, 22119176496, 22249611329,
  22379380139, 22508482711, 22636918827, 22764688267, 22891790808, 23018226224, 23143994286, 23269094761, 23393527413, 23517292003,
  23640388286, 23762816014, 23884574934, 24005664788, 24126085313, 24245836239, 24364917290, 24483328185, 24601068633, 24718138337,
  24834537012, 24950264388, 25065320213, 25179704246, 25293416259, 25406456036, 25518823373, 25630518078, 25741539970, 25851888880,
  25961564649, 26070567131, 26178896189, 26286551697, 26393533540, 26499841613, 26605475820, 26710436076, 26814722305, 26918334440,
  27021272425, 27123536211, 27225125758, 27326041036, 27426282025, 27525848712, 27624741092, 27722959169, 27820502954, 27917372465,
  28013567729, 28109088779, 28203935656, 28298108406, 28391607084, 28484431750, 28576582472, 28668059322, 28758862380, 28848991731,
  28938447466, 29027229683, 29115338484, 29202773976, 29289536271, 29375625489, 29461041752, 29545785187, 29629855926, 29713254103,
  29795979859, 29878033338, 29959414687, 30040124057, 30120161603, 30199527482, 30278221856, 30356244889, 30433596748, 30510277603,
  30586287625, 30661626989, 30736295872, 30810294452, 30883622910, 30956281428, 31028270189, 31099589379, 31170239184, 31240219791,
  31309531388, 31378174164, 31446148308, 31513454011, 31580091462, 31646060851, 31711362368, 31775996202, 31839962543, 31903261582,
  31965893516, 32027858540, 32089156847, 32149788629, 32209754075, 32269053373, 32327686708, 32385654263, 32442956221, 32499592762,
  32555564063, 32610870297, 32665511633, 32719488238, 32772800273, 32825447896, 32877431261, 32928750517, 32979405808, 33029397274,
  33078725049, 33127389263, 33175390039, 33222727495, 33269401746, 33315412899, 33360761055, 33405446309, 33449468749, 33492828454,
  33535525497, 33577559943, 33618931849, 33659641263, 33699688225, 33739072766, 33777794907, 33815854661, 33853252030, 33889987007,
  33926059575, 33961469705, 33996217357, 34030302480, 34063725010, 34096484872, 34128581977, 34160016223, 34190787496, 34220895665,
  34250340588, 34279122105, 34307240042, 34334694209, 34361484399, 34387610388, 34413071933, 34437868773, 34462000629, 34485467201,
  34508268170, 34530403194, 34551871909, 34572673929, 34592808842, 34612276211, 34631075573, 34649206437, 34666668284, 34683460564,
  34699582695, 34715034063, 34729814018, 34743921873, 34757356902, 34770118337, 34782205366, 34793617129, 34804352717, 34814411167,
  34823791457, 34832492501, 34840513144, 34847852155, 34854508218, 34860479921, 34865765743, 34870364030, 34874276544, 34877505393,
  34880052833, 34881920547, 34883110198, 34883623403, 34883461784, 34882626942, 34881120458, 34878943892, 34876098758, 34872586575,
  34868408841, 34863567034, 34858062612, 34851896985, 34845071515, 34837587598, 34829446663, 34820650011, 34811198892, 34801094649,
  34790338574, 34778931968, 34766876252, 34754172627, 34740822244, 34726826263, 34712185880, 34696902213, 34680976358, 34664409390,
  34647202363, 34629356311, 34610872275, 34591751276, 34571994283, 34551602244, 34530576115, 34508916833, 34486625374, 34463702630,
  34440149375, 34415966426, 34391154577, 34365715156, 34339648450, 34312955219, 34285636203, 34257692117, 34229123655, 34199931487,
  34170116262, 34139678604, 34108619081, 34076938272, 34044636732, 34011714993, 33978173563, 33944012928, 33909233510, 33873835747,
  33837820051, 33801186809, 33763936384, 33726069076, 33687585197, 33648485035, 33608768852, 33568436884, 33527489341, 33485926406,
  33443748237, 33400954921, 33357546562, 33313523236, 33268884990, 33223631844, 33177763789, 33131281306, 33084185279, 33036475513,
  32988151871, 32939214098, 32889661906, 32839495067, 32788713231, 32737316014, 32685303563, 32632675424, 32579431110, 32525570099,
  32471091834, 32415995724, 32360281140, 32303947518, 32246994155, 32189420310, 32131225202, 32072408118, 32012968197, 31952904537,
  31892216304, 31830902510, 31768962465, 31706395203, 31643199599, 31579374480, 31514918625, 31449830765, 31384109703, 31317754067,
  31250762431, 31183133316, 31114865188, 31045956587, 30976405861, 30906211298, 30835371124, 30763883703, 30691747238, 30618959553,
  30545518727, 30471422693, 30396669175, 30321256066, 30245180913, 30168441488, 30091035136, 30012959342, 29934211437, 29854788643,
  29774688104, 29693906838, 29612441730, 29530289570, 29447447028, 29363910647, 29279676852, 29194741896, 29109102031, 29022753203,
  28935691192, 28847911607, 28759409868, 28670181198, 28580220610, 28489522891, 28398082588, 28305893987, 28212951163, 28119247799,
  28024777250, 27929532511, 27833506184, 27736690435, 27639076952, 27540656886, 27441420814, 27341358591, 27240459293, 27138711097,
  27036101124, 26932615244, 26828237791, 26722951208, 26616735511, 26509566623, 26402008194, 26294120063, 26185929476, 26077342012,
  25968355867, 25858964954, 25749171697, 25638974237, 25528370694, 25417359167, 25305933349, 25194095691, 25081844232, 24969176991,
  24856091966, 24742582611, 24628642297, 24514278066, 24399497045, 24284278623, 24168615941, 24052525546, 23936000547, 23819043483,
  23701676043, 23583862452, 23465595566, 23346877877, 23227716812, 23108100166, 22988025509, 22867490373, 22746492280, 22625028710,
  22503102218, 22380710254, 22257845065, 22134503995, 22010689632, 21886399287, 21761640881, 21636401031, 21510660751, 21384427979,
  21257699832, 21130567003, 21002855188, 20874644670, 20745932434, 20616715425, 20486990544, 20356754650, 20226004558, 20094737039,
  19962942914, 19830624768, 19697779229, 19564402876, 19430492239, 19296043794, 19161047775, 19025506752, 18889417039, 18752774907,
  18615576543, 18477811622, 18339482699, 18200585805, 18061116880, 17921071812, 17780446422, 17639236461, 17497437609, 17355038547,
  17212041743, 17068442654, 16924236656, 16779419044, 16633985031, 16488017518, 16341584878, 16194505767, 16046789791, 15898416665,
  15749380883, 15599692227, 15449329601, 15298287206, 15146654152, 14994329240, 14841306282, 14687578995, 14533140934, 14377985536,
  14222106116, 14065512963, 13908181907, 13750105817, 13591277369, 13431707109, 13271369348, 13110256286, 12948378622, 12785709408,
  12622297826, 12458097007, 12293078684, 12127233840, 11960553186, 11793027214, 11624667021, 11455441683, 11285340905, 11114354132,
  10942470470, 10769701215, 10596012337, 10421391964, 10245827890, 10069341840, 9891904645, 9713450904, 9534021145, 9353588875,
  9172116957, 8989631228, 8806071504, 8621473184, 8435761846, 8248958664, 8061034817, 7871969452, 7681746626, 7490342032,
  7297730157, 7103892065, 6908804081, 6712441663, 6514781039, 6315789849, 6115464004, 5913748117, 5710610297, 5506016920,
  5299932180, 5092317805, 4883133929, 4672336905, 4459881205, 4245717378, 4029803851, 3812068620, 3592449729, 3370879970,
  3147285617, 2921585744, 2693691650, 2463504448, 2230918188, 1995801297, 1758012213, 1517388067, 1273738249, 1026838807,
  776415931, 522134261, 263566169, 0]

private def c170_out : List Nat :=
[0, 198361750, 396119714, 593273835, 789824056, 985770320, 1181112572, 1375850756, 1569984819, 1763514706,
  1956440365, 2148761744, 2340478791, 2531591455, 2722099687, 2912003438, 3101302660, 3289997306, 3478087329, 3665572684,
  3852453327, 4038729214, 4224400302, 4409466550, 4593927917, 4777784363, 4961035850, 5143682340, 5325723796, 5507160183,
  5687991466, 5868217611, 6047838585, 6226854357, 6405264896, 6583070172, 6760270157, 6936864823, 7112854143, 7288238092,
  7463016645, 7637189779, 7810757471, 7983719700, 8156076445, 8327827686, 8498973405, 8669513584, 8839448207, 9008777257,
  9177500720, 9345618582, 9513130830, 9680037452, 9846338437, 10012033774, 10177123454, 10341607469, 10505485810, 10668758471,
  10831425446, 10993486729, 11154942316, 11315792203, 11476036387, 11635674866, 11794707638, 11953134703, 12110956060, 12268171709,
  12424781651, 12580785888, 12736184422, 12890977255, 13045164391, 13198745833, 13351721584, 13504091649, 13655856032, 13807014737,
  13957567770, 14107515136, 14256856840, 14405592888, 14553723285, 14701248037, 14848167149, 14994480627, 15140188476, 15285290702,
  15429787309, 15573678303, 15716963687, 15859643466, 16001717644, 16143186224, 16284049209, 16424306601, 16563958402, 16703004612,
  16841445232, 16979280260, 17116509695, 17253133535, 17389151776, 17524564413, 17659371440, 17793572850, 17927168634, 18060158782,
  18192543283, 18324322124, 18455495290, 18586062765, 18716024530, 18845380565, 18974130848, 19102275354, 19229814056, 19356746925,
  19483073930, 19608795036, 19733910206, 19858419401, 19982322577, 20105619689, 20228310688, 20350395520, 20471874130, 20592746457,
  20713012438, 20832672005, 20951725085, 21070171601, 21188011472, 21305244611, 21421870927, 21537890322, 21653302693, 21768107932,
  21882305923, 21995896543, 22108879664, 22221255148, 22333022850, 22444182616, 22554734283, 22664677697, 22774012714, 22882739200,
  22990857035, 23098366106, 23205266310, 23311557551, 23417239742, 23522312805, 23626776668, 23730631268, 23833876549, 23936512464,
  24038538971, 24139956036, 24240763633, 24340961742, 24440550349, 24539529447, 24637899036, 24735659122, 24832809716, 24929350836,
  25025282505, 25120604752, 25215317613, 25309421129, 25402915346, 25495800315, 25588076091, 25679742736, 25770800315, 25861248897,
  25951088556, 26040319370, 26128941421, 26216954795, 26304359582, 26391155875, 26477343770, 26562923369, 26647894775, 26732258095,
  26816013439, 26899160919, 26981700650, 27063632752, 27144957346, 27225674554, 27305784501, 27385287313, 27464183120, 27542472052,
  27620154241, 27697229821, 27773698926, 27849561694, 27924818261, 27999468766, 28073513348, 28146952147, 28219785303, 28292012957,
  28363635251, 28434652325, 28505064321, 28574871380, 28644073642, 28712671248, 28780664338, 28848053051, 28914837525, 28981017898,
  29046594306, 29111566884, 29175935765, 29239701082, 29302862965, 29365421542, 29427376940, 29488729286, 29549478712, 29609625345,
  29669169310, 29728110728, 29786449718, 29844186395, 29901320870, 29957853251, 30013783643, 30069112149, 30123838866, 30177963888,
  30231487302, 30284409191, 30336729632, 30388448699, 30439566459, 30490082973, 30539998297, 30589312481, 30638025569, 30686137598,
  30733648599, 30780558596, 30826867609, 30872575649, 30917682721, 30962188822, 31006093941, 31049398058, 31092101145, 31134203166,
  31175704076, 31216603820, 31256902333, 31296599543, 31335695365, 31374189706, 31412082461, 31449373515, 31486062743, 31522150007,
  31557635158, 31592518033, 31626798458, 31660476246, 31693551196, 31726023093, 31757891709, 31789156801, 31819818110, 31849875362,
  31879328268, 31908176521, 31936419797, 31964057755, 31991090036, 32017516261, 32043336032, 32068548930, 32093154517, 32117152332,
  32140541892, 32163322689, 32185494192, 32207055844, 32228007060, 32248347229, 32268075710, 32287191832, 32305694892, 32323584153,
  32340858844, 32357518156, 32373561241, 32388987209, 32403795127, 32417984013, 32431552837, 32444500514, 32456825900, 32468527789,
  32479604906, 32490055900, 32499879335, 32509073680, 32517637297, 32525568414, 32532868471, 32539538888, 32545581430, 32550998011,
  32555789979, 32559958662, 32563505346, 32566431323, 32568737867, 32570426233, 32571497657, 32571953331, 32571794455, 32571022209,
  32569637756, 32567642239, 32565036757, 32561822363, 32558000145, 32553571227, 32548536604, 32542897227, 32536654136, 32529808327,
  32522360803, 32514312690, 32505664896, 32496418283, 32486573721, 32476132119, 32465094310, 32453461106, 32441233301, 32428411670,
  32414996967, 32400989958, 32386391389, 32371201956, 32355422336, 32339053216, 32322095264, 32304549190, 32286415622, 32267695072,
  32248388095, 32228495228, 32208017536, 32186955054, 32165308288, 32143077724, 32120263826, 32096867039, 32072887785, 32048326466,
  32023183462, 31997459097, 31971153708, 31944267611, 31916801099, 31888754444, 31860127895, 31830921642, 31801135889, 31770770817,
  31739826584, 31708303326, 31676201115, 31643520040, 31610260165, 31576421529, 31542004148, 31507008013, 31471433089, 31435279317,
  31398546571, 31361234741, 31323343691, 31284873257, 31245823250, 31206193454, 31165984140, 31125195982, 31083828581, 31041881599,
  30999354580, 30956247037, 30912558545, 30868288557, 30823436494, 30778002306, 30731985348, 30685384942, 30638200376, 30590430906,
  30542075753, 30493134102, 30443605206, 30393488178, 30342782096, 30291485998, 30239598992, 30187120039, 30134048060, 30080382047,
  30026120837, 29971263564, 29915809093, 29859756127, 29803103325, 29745849299, 29687992613, 29629531905, 29570465639, 29510792228,
  29450510031, 29389617353, 29328112576, 29265993891, 29203259430, 29139907264, 29075935604, 29011342498, 28946125622, 28880282904,
  28813812129, 28746710875, 28678976887, 28610607570, 28541600552, 28471953036, 28401662368, 28330725739, 28259140233, 28186902859,
  28114010500, 28040459907, 27966247740, 27891370537, 27815824714, 27739606567, 27662712224, 27585137812, 27506879155, 27427931913,
  27348291575, 27267953445, 27186912630, 27105164030, 27022702321, 26939521940, 26855617066, 26770981670, 26685609332, 26599493307,
  26512626494, 26425001400, 26336610100, 26247444194, 26157494749, 26066752263, 25975206514, 25882846509, 25789660361, 25695635131,
  25600756639, 25505009179, 25408375164, 25310834594, 25212363401, 25113504407, 25014255872, 24914677635, 24814796942, 24714519372,
  24613843122, 24512762103, 24411278740, 24309391174, 24207097525, 24104395892, 24001279968, 23897752204, 23793810639, 23689453292,
  23584678161, 23479478700, 23373848280, 23267793943, 23161322816, 23054414288, 22947061500, 22839280999, 22731065894, 22622418724,
  22513361178, 22403857481, 22293900489, 22183492694, 22072641523, 21961334771, 21849570008, 21737344766, 21624656567, 21511502891,
  21397886293, 21283804223, 21169248928, 21054217752, 20938713283, 20822732833, 20706284321, 20589354366, 20471923980, 20354001103,
  20235582850, 20116759915, 19997357994, 19877457370, 19757055028, 19636147913, 19514732926, 19392806926, 19270366728, 19147409103,
  19023924873, 18899916621, 18775380976, 18650314517, 18524713774, 18398575223, 18271889099, 18144657970, 18016878151, 17888545913,
  17759657443, 17630202416, 17500183387, 17369596387, 17238437357, 17106702184, 16974386688, 16841486621, 16707997663, 16573908495,
  16439221585, 16303932390, 16168036286, 16031528568, 15894404449, 15756746830, 15618624084, 15479854867, 15340448785, 15200385553,
  15059659666, 14918280904, 14776228173, 14633495672, 14490172513, 14346157495, 14201444431, 14056027038, 13909898871, 13763053367,
  13615483841, 13467200582, 13318179420, 13168413225, 13017894672, 12866634306, 12714606439, 12561803271, 12408235501, 12253876181,
  12098774493, 11942883568, 11786175139, 11628640190, 11470269431, 11311053353, 11151003054, 10990087610, 10828296726, 10665619847,
  10502046079, 10337586718, 10172207734, 10005897255, 9838643075, 9670466919, 9501339619, 9331195772, 9160075907, 8987953531,
  8814791507, 8640615672, 8465365842, 8289077416, 8111675972, 7933182684, 7753568731, 7572813260, 7390900329, 7207805630,
  7023503649, 6837975452, 6651197363, 6463144839, 6273794109, 6083112814, 5891096863, 5697690870, 5502862944, 5306579461,
  5108804615, 4909500134, 4708626152, 4506139023, 4301993217, 4096139284, 3888535651, 3679110314, 3467801317, 3254541452,
  3039256993, 2821867014, 2602282814, 2380405507, 2156129141, 1929322144, 1699842954, 1467528702, 1232188778, 993599230,
  751486248, 505514472, 255256274, 0]

private def c171_out : List Nat :=
[0, 196270650, 391943664, 587019009, 781496651, 975376558, 1168658698, 1361343039, 1553429550, 1744918201,
  1935808962, 2126101804, 2315796699, 2504893619, 2693392537, 2881293426, 3068596260, 3255301015, 3441407666, 3626916190,
  3811826564, 3996138766, 4179852775, 4362968571, 4545486133, 4727405443, 4908726483, 5089449236, 5269573685, 5449099815,
  5628027611, 5806357059, 5984088145, 6161220858, 6337755186, 6513691118, 6689028645, 6863767757, 7037908446, 7211450705,
  7384394527, 7556739906, 7728486838, 7899635318, 8070185342, 8240136908, 8409490014, 8578244659, 8746400842, 8913958563,
  9080917824, 9247278626, 9413040971, 9578204862, 9742770304, 9906737300, 10070105855, 10232875975, 10395047666, 10556620935,
  10717595790, 10877972238, 11037750288, 11196929950, 11355511232, 11513494145, 11670878699, 11827664904, 11983852773, 12139442316,
  12294433546, 12448826474, 12602621113, 12755817476, 12908415576, 13060415425, 13211817037, 13362620425, 13512825602, 13662432581,
  13811441375, 13959851997, 14107664461, 14254878779, 14401494963, 14547513026, 14692932980, 14837754837, 14981978608, 15125604303,
  15268631933, 15411061508, 15552893037, 15694126528, 15834761989, 15974799428, 16114238850, 16253080260, 16391323663, 16528969062,
  16666016459, 16802465855, 16938317250, 17073570642, 17208226028, 17342283404, 17475742764, 17608604100, 17740867403, 17872532662,
  18003599864, 18134068994, 18263940034, 18393212966, 18521887768, 18649964417, 18777442886, 18904323147, 19030605167, 19156288913,
  19281374347, 19405861429, 19529750115, 19653040358, 19775732107, 19897825309, 20019319905, 20140215834, 20260513029, 20380211420,
  20499310931, 20617811483, 20735712991, 20853015365, 20969718509, 21085822322, 21201326696, 21316231518, 21430536666, 21544242013,
  21657347423, 21769852752, 21881757848, 21993062549, 22103766703, 22213870166, 22323372803, 22432274491, 22540575117, 22648274577,
  22755372776, 22861869626, 22967765046, 23073058964, 23177751316, 23281842043, 23385331096, 23488218431, 23590504011, 23692187807,
  23793269797, 23893749963, 23993628295, 24092904788, 24191579444, 24289652271, 24387123282, 24483992495, 24580259935, 24675925631,
  24770989619, 24865451940, 24959312640, 25052571768, 25145229379, 25237285533, 25328740293, 25419593726, 25509845904, 25599496902,
  25688546799, 25776995678, 25864843626, 25952090731, 26038737087, 26124782789, 26210227937, 26295072634, 26379316983, 26462961092,
  26546005071, 26628449034, 26710293095, 26791537370, 26872181978, 26952227039, 27031672674, 27110519008, 27188766165, 27266414271,
  27343463454, 27419913842, 27495765564, 27571018751, 27645673533, 27719730042, 27793188409, 27866048766, 27938311245, 28009975979,
  28081043099, 28151512736, 28221385021, 28290660085, 28359338058, 28427419069, 28494903246, 28561790716, 28628081604, 28693776035,
  28758874132, 28823376016, 28887281806, 28950591620, 29013305572, 29075423779, 29136946361, 29197873433, 29258205109, 29317941498,
  29377082707, 29435628839, 29493579993, 29550936264, 29607697747, 29663864531, 29719436701, 29774414338, 29828797518, 29882586310,
  29935780780, 29988380989, 30040386991, 30091798835, 30142616564, 30192840215, 30242469819, 30291505401, 30339946979, 30387794565,
  30435048165, 30481707778, 30527773396, 30573245003, 30618122574, 30662406077, 30706095472, 30749190710, 30791691733, 30833598473,
  30874910853, 30915628788, 30955752181, 30995280925, 31034214903, 31072553988, 31110298042, 31147446915, 31184000445, 31219958457,
  31255320765, 31290087170, 31324257458, 31357831403, 31390808765, 31423189288, 31454972703, 31486158724, 31516747050, 31546737363,
  31576129328, 31604922593, 31633116787, 31660711521, 31687706386, 31714100953, 31739894773, 31765087376, 31789678268, 31813666932,
  31837052827, 31859835386, 31882014016, 31903588097, 31924556979, 31944919983, 31964676398, 31983825480, 32002366449, 32020298490,
  32037620749, 32054332329, 32070432291, 32085919648, 32100793365, 32115052352, 32128695463, 32141721488, 32154129149, 32165917094,
  32177083886, 32187627995, 32197547783, 32206841482, 32215510496, 32223556210, 32230979990, 32237783546, 32243968737, 32249536857,
  32254489184, 32258826951, 32262551400, 32265663753, 32268165216, 32270056975, 32271340172, 32272015958, 32272085466, 32271549809,
  32270410083, 32268667339, 32266322584, 32263376859, 32259831240, 32255686679, 32250944080, 32245604438, 32239668704, 32233137837,
  32226012918, 32218294811, 32209984334, 32201082316, 32191589623, 32181507044, 32170835351, 32159575297, 32147727614, 32135293017,
  32122272231, 32108665962, 32094474867, 32079699582, 32064340757, 32048399020, 32031875042, 32014769414, 31997082610, 31978815149,
  31959967529, 31940540777, 31920534893, 31899950348, 31878787592, 31857047055, 31834729145, 31811834250, 31788362737, 31764314953,
  31739691188, 31714491746, 31688716909, 31662366938, 31635442072, 31607942527, 31579868463, 31551220051, 31521997442, 31492200763,
  31461830119, 31430885553, 31399367123, 31367274863, 31334608784, 31301368872, 31267555089, 31233167373, 31198205636, 31162669725,
  31126559503, 31089874805, 31052615442, 31014781198, 30976371830, 30937387582, 30897829095, 30857695947, 30816987775, 30775704098,
  30733844406, 30691408250, 30648395059, 30604804233, 30560635696, 30515888780, 30470562785, 30424656979, 30378170596, 30331102836,
  30283452865, 30235219914, 30186403077, 30137001412, 30087013939, 30036439745, 29985277773, 29933526927, 29881186179, 29828254350,
  29774730555, 29720613641, 29665902295, 29610595160, 29554690832, 29498187861, 29441084869, 29383380305, 29325072568, 29266160003,
  29206640903, 29146513636, 29085776381, 29024427257, 28962464324, 28899885780, 28836689662, 28772873638, 28708435625, 28643373397,
  28577684525, 28511366745, 28444417454, 28376834272, 28308614396, 28239755165, 28170253765, 28100107275, 28029312698, 27957866914,
  27885766671, 27813008626, 27739589315, 27665505153, 27590752436, 27515327293, 27439225851, 27362443936, 27284977213, 27206821173,
  27127971127, 27048422188, 26968169264, 26887207039, 26805529961, 26723132221, 26640007802, 26556150299, 26471552985, 26386208777,
  26300110203, 26213249362, 26125617879, 26037206852, 25948006809, 25858007566, 25767198169, 25675566777, 25583100503, 25489785226,
  25395605305, 25300543231, 25204579096, 25107688947, 25010412729, 24912748710, 24814695150, 24716311888, 24617626169, 24518543573,
  24419062297, 24319176252, 24218887864, 24118195273, 24017096598, 23915589939, 23813668989, 23711336199, 23608589609, 23505427236,
  23401847079, 23297842593, 23193407147, 23088547785, 22983271633, 22877558079, 22771400265, 22664814739, 22557794608, 22450342412,
  22342479841, 22234171119, 22125409102, 22016196281, 21906540085, 21796428308, 21685858520, 21574828252, 21463335027, 21351376326,
  21238954702, 21126067607, 21012707287, 20898871086, 20784561592, 20669776116, 20554522579, 20438787598, 20322552187, 20205824284,
  20088601006, 19970973045, 19852766098, 19734060448, 19614853081, 19495140940, 19374920928, 19254189903, 19132944680, 19011182029,
  18888892773, 18766079495, 18642738824, 18518867339, 18394461570, 18269517993, 18144026843, 18017990688, 17891405843, 17764268579,
  17636575084, 17508315031, 17379490976, 17250098950, 17120134894, 16989594695, 16858474173, 16726769081, 16594475098, 16461580904,
  16328088968, 16193994747, 16059293617, 15923980873, 15788051729, 15651589085, 15514661314, 15377087071, 15238875963, 15100007706,
  14960476793, 14820293005, 14679435248, 14537897722, 14395769537, 14252949494, 14109431405, 13965208987, 13820275795, 13674625266,
  13528250714, 13381162430, 13233336242, 13084765021, 12935441442, 12785376051, 12634543158, 12482934964, 12330562168, 12177397822,
  12023491109, 11868795158, 11713281704, 11556941729, 11399765944, 11241744841, 11082889517, 10923169047, 10762573137, 10601091233,
  10438712439, 10275448052, 10111264042, 9946148537, 9780089332, 9613108151, 9445175825, 9276226953, 9106302063, 8935374661,
  8763407612, 8590426751, 8416371895, 8241278443, 8065071973, 7887773659, 7709354680, 7529794183, 7349076226, 7167176501,
  6984069495, 6799736272, 6614153157, 6427295607, 6239139852, 6049653531, 5858832555, 5666621536, 5472988584, 5277900075,
  5081320203, 4883210696, 4683531689, 4482239534, 4279288703, 4074629744, 3868221085, 3659990723, 3449876700, 3237811809,
  3023722324, 2807527320, 2589138094, 2368455761, 2145374369, 1919762347, 1691478132, 1460358854, 1226213905, 988819331,
  747901324, 503124523, 254061300, 0]

private def c172_m0 : List Nat :=
[0, 194250502, 387908944, 580975316, 773449608, 965331810, 1156621913, 1347319908, 1537425787, 1726939543,
  1915861168, 2104190655, 2291927999, 2479073195, 2665626237, 2851587122, 3036955846, 3221732406, 3405916801, 3589509028,
  3772509087, 3954916978, 4136732701, 4317956257, 4498587648, 4678626877, 4858073947, 5036928862, 5215191626, 5392862245,
  5569940725, 5746427073, 5922321296, 6097623402, 6272333399, 6446451297, 6619977107, 6792910839, 6965252504, 7137002115,
  7308159684, 7478725224, 7648698750, 7818080276, 7986869817, 8155067390, 8322673010, 8489686694, 8656108460, 8821938326,
  8987176311, 9151822433, 9315876712, 9479339169, 9642209824, 9804488697, 9966175811, 10127271187, 10287774848, 10447686817,
  10607007116, 10765735770, 10923872801, 11081418235, 11238372095, 11394734406, 11550505193, 11705684481, 11860272295, 12014268660,
  12167673602, 12320487145, 12472709316, 12624340139, 12775379640, 12925827844, 13075684776, 13224950461, 13373624923, 13521708187,
  13669200276, 13816101215, 13962411026, 14108129733, 14253257358, 14397793923, 14541739449, 14685093957, 14827857467, 14970029998,
  15111611568, 15252602195, 15393001896, 15532810686, 15672028580, 15810655591, 15948691732, 16086137014, 16222991447, 16359255040,
  16494927799, 16630009730, 16764500838, 16898401124, 17031710590, 17164429234, 17296557053, 17428094042, 17559040194, 17689395499,
  17819159946, 17948333521, 18076916208, 18204907988, 18332308839, 18459118736, 18585337653, 18710965558, 18836002419, 18960448198,
  19084302855, 19207566346, 19330238624, 19452319637, 19573809329, 19694707641, 19815014508, 19934729861, 20053853627, 20172385727,
  20290326077, 20407674587, 20524431162, 20640595699, 20756168091, 20871148223, 20985535973, 21099331212, 21212533801, 21325143594,
  21437160434, 21548584175, 21659414678, 21769651813, 21879295459, 21988345505, 22096801851, 22204664404, 22311933080, 22418607802,
  22524688500, 22630175111, 22735067580, 22839365858, 22943069903, 23046179680, 23148695161, 23250616323, 23351943149, 23452675630,
  23552813761, 23652357543, 23751306983, 23849662094, 23947422893, 24044589403, 24141161652, 24237139673, 24332523505, 24427313192,
  24521508781, 24615110324, 24708117877, 24800531502, 24892351262, 24983577226, 25074209465, 25164248055, 25253693075, 25342544607,
  25430802737, 25518467552, 25605539145, 25692017609, 25777903042, 25863195544, 25947895217, 26032002165, 26115516495, 26198438318,
  26280767745, 26362504888, 26443649862, 26524202782, 26604163766, 26683532933, 26762310402, 26840496295, 26918090734, 26995093841,
  27071505740, 27147326556, 27222556412, 27297195434, 27371243747, 27444701476, 27517568746, 27589845681, 27661532407, 27732629047,
  27803135725, 27873052563, 27942379684, 28011117208, 28079265255, 28146823943, 28213793390, 28280173712, 28345965022, 28411167433,
  28475781054, 28539805994, 28603242359, 28666090255, 28728349792, 28790021077, 28851104213, 28911599299, 28971506432, 29030825705,
  29089557206, 29147701021, 29205257233, 29262225921, 29318607160, 29374401020, 29429607565, 29484226855, 29538258945, 29591703884,
  29644561715, 29696832476, 29748516199, 29799612911, 29850122631, 29900045373, 29949381143, 29998129942, 30046291764, 30093866598,
  30140854424, 30187255214, 30233068933, 30278295538, 30322934976, 30366987187, 30410452101, 30453329640, 30495619715, 30537322228,
  30578437073, 30618964131, 30658903273, 30698254362, 30737017248, 30775191769, 30812777753, 30849775014, 30886183355, 30922002565,
  30957232420, 30991872683, 31025923103, 31059383414, 31092253335, 31124532570, 31156220808, 31187317721, 31217822963, 31247736173,
  31277056969, 31305784953, 31333919706, 31361460790, 31388407746, 31414760094, 31440517332, 31465678934, 31490244351, 31514213007,
  31537584301, 31560357604, 31582532260, 31604107581, 31625082849, 31645457313, 31665230188, 31684400652, 31702967844, 31720930862,
  31738288762, 31755040553, 31771185195, 31786721595, 31801648603, 31815965008, 31829669529, 31842760813, 31855237423, 31867097830,
  31878340398, 31888963362, 31898968090, 31908355932, 31917128219, 31925286266, 31932831727, 31939766405, 31946091543, 31951808367,
  31956918061, 31961421816, 31965320804, 31968616181, 31971309084, 31973400607, 31974891851, 31975783902, 31976077825, 31975774669,
  31974875438, 31973381093, 31971292628, 31968611075, 31965337339, 31961472279, 31957016847, 31951971949, 31946338500, 31940117535,
  31933309877, 31925916301, 31917937593, 31909374577, 31900228001, 31890498595, 31880187071, 31869294121, 31857820419, 31845766651,
  31833133483, 31819921532, 31806131396, 31791763685, 31776818990, 31761297944, 31745201099, 31728528893, 31711281808, 31693460306,
  31675065374, 31656096979, 31636555557, 31616441521, 31595755267, 31574497168, 31552667578, 31530266830, 31507295237, 31483753056,
  31459640557, 31434957990, 31409705583, 31383883543, 31357492055, 31330531247, 31303001259, 31274902211, 31246234199, 31216997298,
  31187191521, 31156816896, 31125873429, 31094361101, 31062279869, 31029629667, 30996410405, 30962621967, 30928264173, 30893336858,
  30857839831, 30821772876, 30785135750, 30747928185, 30710150396, 30671802994, 30632885531, 30593397620, 30553338756, 30512708406,
  30471506097, 30429731236, 30387383200, 30344461886, 30300966606, 30256896638, 30212251228, 30167029590, 30121230903, 30074854313,
  30027899030, 29980364128, 29932248645, 29883551583, 29834272011, 29784408852, 29733960992, 29682927386, 29631306836, 29579098439,
  29526301024, 29472913263, 29418933783, 29364361164, 29309193941, 29253430720, 29197069936, 29140109974, 29082549166, 29024385792,
  28965618205, 28906244572, 28846263001, 28785671539, 28724468373, 28662651528, 28600218663, 28537167684, 28473496356, 28409202242,
  28344283069, 28278736226, 28212559324, 28145749555, 28078304251, 28010220591, 27941495650, 27872126427, 27802109797, 27731442505,
  27660121204, 27588142430, 27515502597, 27442197999, 27368224766, 27293579026, 27218256607, 27142253176, 27065564230, 26988185084,
  26910110857, 26831336465, 26751856601, 26671665722, 26590758032, 26509127525, 26426767812, 26343672182, 26259833571, 26175244527,
  26089897172, 26003783158, 25916893610, 25829219089, 25740749446, 25651473767, 25561380256, 25470456077, 25378687166, 25286057949,
  25192550993, 25098146480, 25002820570, 24907110296, 24811013952, 24714529807, 24617656121, 24520452733, 24422946889, 24325044168,
  24226742766, 24128036596, 24028928082, 23929415365, 23829496564, 23729169780, 23628428705, 23527275790, 23425709074, 23323726576,
  23221326294, 23118501682, 23015246111, 22911566623, 22807470345, 22702936666, 22597958727, 22492553075, 22386712819, 22280440498,
  22173757801, 22066628953, 21959046810, 21851013864, 21742537542, 21633605639, 21524215725, 21414365332, 21304051982, 21193273155,
  21082031406, 20970324185, 20858143739, 20745487412, 20632357792, 20518752190, 20404678527, 20290123420, 20175067883, 20059519854,
  19943476450, 19827028364, 19710001292, 19592475517, 19474448024, 19355915758, 19236875620, 19117324469, 18997259120, 18876676344,
  18755566962, 18633933559, 18511772763, 18389081153, 18265855258, 18142091556, 18017780280, 17892924000, 17767519030, 17641561641,
  17515048020, 17387967842, 17260323662, 17132111511, 17003327329, 16873967004, 16744026357, 16613501139, 16482387030, 16350672711,
  16218360650, 16085446304, 15951925049, 15817792180, 15683042910, 15547760140, 15412012243, 15275617874, 15138586641, 15000898258,
  14862547219, 14723543306, 14583865423, 14443507771, 14302559460, 14160919291, 14018581076, 13875538532, 13731785214, 13587314559,
  13442119882, 13296211472, 13149565159, 13002173812, 12854030107, 12705144590, 12555491572, 12405063253, 12253870332, 12101885860,
  11949159021, 11795642945, 11641309365, 11486149264, 11330153353, 11173312124, 11015636674, 10857096079, 10697680044, 10537378014,
  10376179095, 10214094582, 10051090447, 9887154817, 9722275486, 9556474179, 9389721727, 9221952729, 9053207713, 8883460186,
  8712673011, 8540872025, 8367997044, 8194083467, 8019056872, 7842938433, 7665699329, 7487318707, 7307780624, 7127060773,
  6945133641, 6761980292, 6577577051, 6391899376, 6204923495, 6016617048, 5826975946, 5635944802, 5443491725, 5249583090,
  5054183093, 4857253460, 4658754327, 4458642046, 4256871089, 4053392005, 3848163221, 3641112733, 3432178585, 3221293569,
  3008383959, 2793368829, 2576159478, 2356657019, 2134755502, 1910323354, 1683219013, 1453279609, 1220314534, 984099835,
  744361702, 500764775, 252881426, 0]

private def c172_out : List Nat :=
[0, 194241796, 387891557, 580949272, 773414932, 965288526, 1156570046, 1347259483, 1537356829, 1726862076,
  1915775217, 2104096246, 2291825158, 2478961947, 2665506608, 2851459138, 3036819533, 3221587791, 3405763909, 3589347886,
  3772339722, 3954739416, 4136546969, 4317762382, 4498385658, 4678416799, 4857855808, 5036702689, 5214957448, 5392620089,
  5569690619, 5746169044, 5922055372, 6097349612, 6272051772, 6446161861, 6619679890, 6792605870, 6964939812, 7136681729,
  7307831633, 7478389537, 7648355456, 7817729405, 7986511398, 8154701452, 8322299583, 8489305808, 8655720145, 8821542612,
  8986773228, 9151412011, 9315458982, 9478914160, 9641777567, 9804049223, 9965729150, 10126817370, 10287313906, 10447218780,
  10606532016, 10765253637, 10923383668, 11080922132, 11237869054, 11394224458, 11549988370, 11705160814, 11859741816, 12013731401,
  12167129594, 12319936421, 12472151907, 12623776078, 12774808959, 12925250575, 13075100951, 13224360112, 13373028083, 13521104888,
  13668590551, 13815485096, 13961788547, 14107500926, 14252622256, 14397152559, 14541091856, 14684440168, 14827197515, 14969363916,
  15110939390, 15251923954, 15392317625, 15532120418, 15671332349, 15809953431, 15947983676, 16085423096, 16222271701, 16358529499,
  16494196497, 16629272701, 16763758115, 16897652742, 17030956582, 17163669635, 17295791897, 17427323363, 17558264026, 17688613877,
  17818372904, 17947541093, 18076118428, 18204104890, 18331500458, 18458305107, 18584518809, 18710141535, 18835173250, 18959613918,
  19083463499, 19206721949, 19329389220, 19451465261, 19572950016, 19693843426, 19814145426, 19933855947, 20052974916, 20171502253,
  20289437875, 20406781692, 20523533609, 20639693524, 20755261329, 20870236909, 20984620142, 21098410898, 21211609039, 21324214419,
  21436226882, 21547646281, 21658472477, 21768705341, 21878344751, 21987390596, 22095842776, 22203701198, 22310965779, 22417636441,
  22523713114, 22629195735, 22734084249, 22838378608, 22942078770, 23045184699, 23147696367, 23249613751, 23350936835, 23451665609,
  23551800068, 23651340213, 23750286052, 23848637597, 23946394865, 24043557880, 24140126669, 24236101265, 24331481707, 24426268038,
  24520460307, 24614058565, 24707062869, 24799473279, 24891289859, 24982512678, 25073141808, 25163177324, 25252619304, 25341467831,
  25429722991, 25517384871, 25604453563, 25690929162, 25776811765, 25862101471, 25946798383, 26030902605, 26114414244, 26197333410,
  26279660215, 26361394771, 26442537192, 26523087594, 26603046094, 26682412811, 26761187865, 26839371377, 26916963469, 26993964264,
  27070373885, 27146192456, 27221420102, 27296056948, 27370103119, 27443558740, 27516423936, 27588698831, 27660383551, 27731478219,
  27801982958, 27871897891, 27941223140, 28009958826, 28078105069, 28145661987, 28212629697, 28279008315, 28344797955, 28409998729,
  28474610747, 28538634117, 28602068945, 28664915337, 28727173403, 28788843250, 28849924980, 28910418694, 28970324487, 29029642453,
  29088372680, 29146515253, 29204070256, 29261037768, 29317417863, 29373210611, 29428416077, 29483034321, 29537065396, 29590509352,
  29643366232, 29695636075, 29747318912, 29798414769, 29848923666, 29898845617, 29948180628, 29996928699, 30045089825, 30092663994,
  30139651187, 30186051376, 30231864525, 30277090590, 30321729520, 30365781254, 30409245722, 30452122846, 30494412537, 30536114697,
  30577229219, 30617755985, 30657694866, 30697045724, 30735808410, 30773982762, 30811568607, 30848565759, 30884974021, 30920793182,
  30956023018, 30990663293, 31024713754, 31058174136, 31091044158, 31123323524, 31155011923, 31186109026, 31216614488, 31246527947,
  31275849022, 31304577314, 31332712404, 31360253854, 31387201205, 31413553977, 31439311668, 31464473752, 31489039679, 31513008874,
  31536380736, 31559154636, 31581329917, 31602905891, 31623881841, 31644257015, 31664030628, 31683201858, 31701769844, 31719733685,
  31737092435, 31753845104, 31769990652, 31785527986, 31800455955, 31814773348, 31828478885, 31841571212, 31854048893, 31865910398,
  31877154091, 31887778207, 31897784114, 31907173161, 31915946680, 31924105985, 31931652731, 31938588720, 31944915195, 31950633382,
  31955744465, 31960249634, 31964150062, 31967446903, 31970141295, 31972234332, 31973727116, 31974620731, 31974916243, 31974614700,
  31973717106, 31972224422, 31970137642, 31967457798, 31964185794, 31960322490, 31955868838, 31950825743, 31945194120, 31938975004,
  31932169218, 31924777537, 31916800746, 31908239669, 31899095055, 31889367633, 31879058115, 31868167193, 31856695541, 31844643844,
  31832012769, 31818802932, 31805014932, 31790649378, 31775706861, 31760188014, 31744093389, 31727423423, 31710178599, 31692359378,
  31673966748, 31655000675, 31635461595, 31615349922, 31594666050, 31573410353, 31551583185, 31529184878, 31506215745, 31482676043,
  31458566043, 31433885994, 31408636124, 31382816640, 31356427727, 31329469512, 31301942136, 31273845718, 31245180355, 31215946120,
  31186143027, 31155771105, 31124830358, 31093320768, 31061242292, 31028594864, 30995378393, 30961592763, 30927237794, 30892313321,
  30856819154, 30820755076, 30784120844, 30746916190, 30709141328, 30670796869, 30631882367, 30592397432, 30552341561, 30511714220,
  30470514936, 30428743116, 30386398137, 30343479896, 30299987705, 30255920841, 30211278551, 30166060048, 30120264512, 30073891088,
  30026938986, 29979407280, 29931295009, 29882601173, 29833324842, 29783464939, 29733020350, 29681990029, 29630372779, 29578167696,
  29525373610, 29471989192, 29418013068, 29363443820, 29308279981, 29252520159, 29196162788, 29139206252, 29081648884, 29023488963,
  28964724843, 28905354691, 28845376614, 28784788660, 28723589014, 28661775703, 28599346384, 28536298964, 28472631209, 28408340680,
  28343425105, 28277881872, 28211708593, 28144902460, 28077460804, 28009380805, 27940659537, 27871293999, 27801281066, 27730617483,
  27659299904, 27587324864, 27514688776, 27441387936, 27367418472, 27292776513, 27217457886, 27141458259, 27064773128, 26987397808,
  26909327419, 26830556877, 26751080873, 26670893866, 26589990059, 26508363446, 26426007638, 26342915924, 26259081239, 26174496132,
  26089152725, 26003042670, 25916157091, 25828486550, 25740020897, 25650749219, 25560659719, 25469739561, 25377974681, 25285349506,
  25191846602, 25097446151, 25002124313, 24906418110, 24810325838, 24713845765, 24616976151, 24519776835, 24422275062, 24324376412,
  24226079082, 24127376983, 24028272541, 23928763896, 23828849167, 23728526455, 23627789451, 23526640607, 23425077963, 23323099536,
  23220703325, 23117882785, 23014631285, 22910955869, 22806863663, 22702334055, 22597360187, 22491958607, 22386122422, 22279854172,
  22173175547, 22066050771, 21958472700, 21850443826, 21741971576, 21633043745, 21523657903, 21413811582, 21303502304, 21192727549,
  21081489871, 20969786722, 20857610348, 20744958093, 20631832545, 20518231015, 20404161424, 20289610389, 20174558924, 20059014967,
  19942975635, 19826531620, 19709508619, 19591986916, 19473963495, 19355435300, 19236399234, 19116852155, 18996790878, 18876212174,
  18755106864, 18633477532, 18511320807, 18388633269, 18265411446, 18141651815, 18017344611, 17892492402, 17767091503, 17641138185,
  17514628636, 17387552529, 17259912420, 17131704341, 17002924231, 16873567978, 16743631402, 16613110256, 16482000219, 16350289971,
  16217981981, 16085071706, 15951554523, 15817425726, 15682680528, 15547401830, 15411658005, 15275267708, 15138240547, 15000556236,
  14862209269, 14723209427, 14583535616, 14443182036, 14302237797, 14160601700, 14018267557, 13875229085, 13731479839, 13587013256,
  13441822650, 13295918312, 13149276070, 13001888795, 12853749162, 12704867717, 12555218771, 12404794524, 12253605674, 12101625274,
  11948902507, 11795390502, 11641060994, 11485904965, 11329913126, 11173075969, 11015404591, 10856868067, 10697456103, 10537158145,
  10375963297, 10213882856, 10050882792, 9886951233, 9722075974, 9556278739, 9389530359, 9221765433, 9053024489, 8883281034,
  8712497931, 8540701017, 8367830107, 8193920601, 8018898077, 7842783709, 7665548677, 7487172126, 7307638115, 7126922336,
  6944999276, 6761849999, 6577450830, 6391777226, 6204805417, 6016503042, 5826866012, 5635838939, 5443389933, 5249485370,
  5054089444, 4857163883, 4658668822, 4458560613, 4256793728, 4053318715, 3848094002, 3641047586, 3432117509, 3221236565,
  3008331026, 2793319968, 2576114688, 2356616301, 2134718855, 1910290779, 1683190510, 1453255178, 1220294175, 984083547,
  744349486, 500756631, 252877354, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 653 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 523 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 105886167 106706990 1000000 tailC_130_1024 523 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 375065416665 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    375065416665 * 820823 ^ 120 ≤ 20 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 20 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 653, (runPrimalTours 653 130 1024 120 (gsInitList180 653)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 653) (b := 130) (epsP := 1024) (s_sub_b := 523) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 105886167) (bp := 106706990) (p := 820823) (q := 1000000)
    (D := 1000000000) (A := 375065416665) (B := 20) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 653 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 484) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 653 170 44000 6 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 483) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 653 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 482) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 653 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 481) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 653 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 481) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 653 172 44000 16 c171_out = c172_out := by
  have ha0 : runPrimalTours 653 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 653 172 44000 16 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 653 172 44000 t c171_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 653 172 44000 14 2 c171_out).trans
        ((congrArg (runPrimalTours 653 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 653 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 653 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 194236216 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 653 W14_D_FIN W14_EPS_172 (runCone 653 w14OuterCone c172_out) = 194236216 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 194236216 D24 (3265854 * 3265854) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 653 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 653 653 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 653 653 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 653, (gsSchedUQ24_180 653 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 653 w14OuterStages = (runPrimalTours 653 172 W14_EPS_172 16 (runPrimalTours 653 171 W14_EPS_172 3 (runPrimalTours 653 170 W14_EPS_172 6 (runPrimalTours 653 169 W14_EPS_172 3 (runPrimalTours 653 130 W14_EPS_PRE 120 (gsInitList180 653)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 653 w14OuterStages = (runPrimalTours 653 172 44000 16 (runPrimalTours 653 171 44000 3 (runPrimalTours 653 170 44000 6 (runPrimalTours 653 169 44000 3 (runPrimalTours 653 130 1024 120 (gsInitList180 653)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 653, (runPrimalTours 653 169 44000 3 (runPrimalTours 653 130 1024 120 (gsInitList180 653))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 653, (runPrimalTours 653 170 44000 6 (runPrimalTours 653 169 44000 3 (runPrimalTours 653 130 1024 120 (gsInitList180 653)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h1 r hr
  have h3 : ∀ r ≤ 653, (runPrimalTours 653 171 44000 3 (runPrimalTours 653 170 44000 6 (runPrimalTours 653 169 44000 3 (runPrimalTours 653 130 1024 120 (gsInitList180 653))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 653 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 653) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 653) (le_refl 653)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 653) (le_refl 653)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 194236216 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 653 W14_D_FIN W14_EPS_172
            (runCone 653 w14OuterCone (gsSchedUQ24_180 653 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 653 W14_D_FIN W14_EPS_172 (runCone 653 w14OuterCone c172_out) := hmono_n
      _ = 194236216 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((194236216 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((3265854 * 3265854 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
