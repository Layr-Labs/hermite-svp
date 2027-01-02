import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 990` Hermite Multiplier (`gamma = 65749682 / 10000 = 6574.968200`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x22 -> 171x5` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `294977812` (`gamma_exact = 6574.960507 <= 6574.968200`).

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
def W14_GAMMA_NUM : Nat := 65749682
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 22 W14_EPS_172
  , .primal 171 5 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨685, 172, W14_EPS_172⟩
  , ⟨514, 172, W14_EPS_172⟩
  , ⟨343, 172, W14_EPS_172⟩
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
[0, 2498103232, 4991154688, 7479154368, 9962102272, 12439998400, 14912842752, 17380635328, 19843376128, 22301065152,
  24753702400, 27201287872, 29643821568, 32081303488, 34513733632, 36941112000, 39363438592, 41780713408, 44192936448, 46600107712,
  49002227200, 51399294912, 53791310848, 56178275008, 58560187392, 60937048000, 63308856832, 65675613888, 68037319168, 70393972672,
  72745574400, 75092124352, 77433622528, 79770068928, 82101463552, 84427806400, 86749097472, 89065336768, 91376524288, 93682660032,
  95983744000, 98279776192, 100570756608, 102856685248, 105137562112, 107413387200, 109684160512, 111949882048, 114210551808, 116466169792,
  118716736000, 120962250432, 123202713088, 125438123968, 127668483072, 129893790400, 132114045952, 134329249728, 136539401728, 138744501952,
  140944550400, 143139547072, 145329491968, 147514385088, 149694226432, 151869016000, 154038753792, 156203439808, 158363074048, 160517656512,
  162667187200, 164811666112, 166951093248, 169085468608, 171214792192, 173339064000, 175458284032, 177572452288, 179681568768, 181785633472,
  183884646400, 185978607552, 188067516928, 190151374528, 192230180352, 194303934400, 196372636672, 198436287168, 200494885888, 202548432832,
  204596928000, 206640371392, 208678763008, 210712102848, 212740390912, 214763627200, 216781811712, 218794944448, 220803025408, 222806054592,
  224804032000, 226796957632, 228784831488, 230767653568, 232745423872, 234718142400, 236685809152, 238648424128, 240605987328, 242558498752,
  244505958400, 246448366272, 248385722368, 250318026688, 252245279232, 254167480000, 256084628992, 257996726208, 259903771648, 261805765312,
  263702707200, 265594597312, 267481435648, 269363222208, 271239956992, 273111640000, 274978271232, 276839850688, 278696378368, 280547854272,
  282394278400, 284235650752, 286071971328, 287903240128, 289729457152, 291550622400, 293366735872, 295177797568, 296983807488, 298784765632,
  300580672000, 302371526592, 304157329408, 305938080448, 307713779712, 309484427200, 311250022912, 313010566848, 314766059008, 316516499392,
  318261888000, 320002224832, 321737509888, 323467743168, 325192924672, 326913054400, 328628132352, 330338158528, 332043132928, 333743055552,
  335437926400, 337127745472, 338812512768, 340492228288, 342166892032, 343836504000, 345501064192, 347160572608, 348815029248, 350464434112,
  352108787200, 353748088512, 355382338048, 357011535808, 358635681792, 360254776000, 361868818432, 363477809088, 365081747968, 366680635072,
  368274470400, 369863253952, 371446985728, 373025665728, 374599293952, 376167870400, 377731395072, 379289867968, 380843289088, 382391658432,
  383934976000, 385473241792, 387006455808, 388534618048, 390057728512, 391575787200, 393088794112, 394596749248, 396099652608, 397597504192,
  399090304000, 400578052032, 402060748288, 403538392768, 405010985472, 406478526400, 407941015552, 409398452928, 410850838528, 412298172352,
  413740454400, 415177684672, 416609863168, 418036989888, 419459064832, 420876088000, 422288059392, 423694979008, 425096846848, 426493662912,
  427885427200, 429272139712, 430653800448, 432030409408, 433401966592, 434768472000, 436129925632, 437486327488, 438837677568, 440183975872,
  441525222400, 442861417152, 444192560128, 445518651328, 446839690752, 448155678400, 449466614272, 450772498368, 452073330688, 453369111232,
  454659840000, 455945516992, 457226142208, 458501715648, 459772237312, 461037707200, 462298125312, 463553491648, 464803806208, 466049068992,
  467289280000, 468524439232, 469754546688, 470979602368, 472199606272, 473414558400, 474624458752, 475829307328, 477029104128, 478223849152,
  479413542400, 480598183872, 481777773568, 482952311488, 484121797632, 485286232000, 486445614592, 487599945408, 488749224448, 489893451712,
  491032627200, 492166750912, 493295822848, 494419843008, 495538811392, 496652728000, 497761592832, 498865405888, 499964167168, 501057876672,
  502146534400, 503230140352, 504308694528, 505382196928, 506450647552, 507514046400, 508572393472, 509625688768, 510673932288, 511717124032,
  512755264000, 513788352192, 514816388608, 515839373248, 516857306112, 517870187200, 518878016512, 519880794048, 520878519808, 521871193792,
  522858816000, 523841386432, 524818905088, 525791371968, 526758787072, 527721150400, 528678461952, 529630721728, 530577929728, 531520085952,
  532457190400, 533389243072, 534316243968, 535238193088, 536155090432, 537066936000, 537973729792, 538875471808, 539772162048, 540663800512,
  541550387200, 542431922112, 543308405248, 544179836608, 545046216192, 545907544000, 546763820032, 547615044288, 548461216768, 549302337472,
  550138406400, 550969423552, 551795388928, 552616302528, 553432164352, 554242974400, 555048732672, 555849439168, 556645093888, 557435696832,
  558221248000, 559001747392, 559777195008, 560547590848, 561312934912, 562073227200, 562828467712, 563578656448, 564323793408, 565063878592,
  565798912000, 566528893632, 567253823488, 567973701568, 568688527872, 569398302400, 570103025152, 570802696128, 571497315328, 572186882752,
  572871398400, 573550862272, 574225274368, 574894634688, 575558943232, 576218200000, 576872404992, 577521558208, 578165659648, 578804709312,
  579438707200, 580067653312, 580691547648, 581310390208, 581924180992, 582532920000, 583136607232, 583735242688, 584328826368, 584917358272,
  585500838400, 586079266752, 586652643328, 587220968128, 587784241152, 588342462400, 588895631872, 589443749568, 589986815488, 590524829632,
  591057792000, 591585702592, 592108561408, 592626368448, 593139123712, 593646827200, 594149478912, 594647078848, 595139627008, 595627123392,
  596109568000, 596586960832, 597059301888, 597526591168, 597988828672, 598446014400, 598898148352, 599345230528, 599787260928, 600224239552,
  600656166400, 601083041472, 601504864768, 601921636288, 602333356032, 602740024000, 603141640192, 603538204608, 603929717248, 604316178112,
  604697587200, 605073944512, 605445250048, 605811503808, 606172705792, 606528856000, 606879954432, 607226001088, 607566995968, 607902939072,
  608233830400, 608559669952, 608880457728, 609196193728, 609506877952, 609812510400, 610113091072, 610408619968, 610699097088, 610984522432,
  611264896000, 611540217792, 611810487808, 612075706048, 612335872512, 612590987200, 612841050112, 613086061248, 613326020608, 613560928192,
  613790784000, 614015588032, 614235340288, 614450040768, 614659689472, 614864286400, 615063831552, 615258324928, 615447766528, 615632156352,
  615811494400, 615985780672, 616155015168, 616319197888, 616478328832, 616632408000, 616781435392, 616925411008, 617064334848, 617198206912,
  617327027200, 617450795712, 617569512448, 617683177408, 617791790592, 617895352000, 617993861632, 618087319488, 618175725568, 618259079872,
  618337382400, 618410633152, 618478832128, 618541979328, 618600074752, 618653118400, 618701110272, 618744050368, 618781938688, 618814775232,
  618842560000, 618865292992, 618882974208, 618895603648, 618903181312, 618905707200, 618903181312, 618895603648, 618882974208, 618865292992,
  618842560000, 618814775232, 618781938688, 618744050368, 618701110272, 618653118400, 618600074752, 618541979328, 618478832128, 618410633152,
  618337382400, 618259079872, 618175725568, 618087319488, 617993861632, 617895352000, 617791790592, 617683177408, 617569512448, 617450795712,
  617327027200, 617198206912, 617064334848, 616925411008, 616781435392, 616632408000, 616478328832, 616319197888, 616155015168, 615985780672,
  615811494400, 615632156352, 615447766528, 615258324928, 615063831552, 614864286400, 614659689472, 614450040768, 614235340288, 614015588032,
  613790784000, 613560928192, 613326020608, 613086061248, 612841050112, 612590987200, 612335872512, 612075706048, 611810487808, 611540217792,
  611264896000, 610984522432, 610699097088, 610408619968, 610113091072, 609812510400, 609506877952, 609196193728, 608880457728, 608559669952,
  608233830400, 607902939072, 607566995968, 607226001088, 606879954432, 606528856000, 606172705792, 605811503808, 605445250048, 605073944512,
  604697587200, 604316178112, 603929717248, 603538204608, 603141640192, 602740024000, 602333356032, 601921636288, 601504864768, 601083041472,
  600656166400, 600224239552, 599787260928, 599345230528, 598898148352, 598446014400, 597988828672, 597526591168, 597059301888, 596586960832,
  596109568000, 595627123392, 595139627008, 594647078848, 594149478912, 593646827200, 593139123712, 592626368448, 592108561408, 591585702592,
  591057792000, 590524829632, 589986815488, 589443749568, 588895631872, 588342462400, 587784241152, 587220968128, 586652643328, 586079266752,
  585500838400, 584917358272, 584328826368, 583735242688, 583136607232, 582532920000, 581924180992, 581310390208, 580691547648, 580067653312,
  579438707200, 578804709312, 578165659648, 577521558208, 576872404992, 576218200000, 575558943232, 574894634688, 574225274368, 573550862272,
  572871398400, 572186882752, 571497315328, 570802696128, 570103025152, 569398302400, 568688527872, 567973701568, 567253823488, 566528893632,
  565798912000, 565063878592, 564323793408, 563578656448, 562828467712, 562073227200, 561312934912, 560547590848, 559777195008, 559001747392,
  558221248000, 557435696832, 556645093888, 555849439168, 555048732672, 554242974400, 553432164352, 552616302528, 551795388928, 550969423552,
  550138406400, 549302337472, 548461216768, 547615044288, 546763820032, 545907544000, 545046216192, 544179836608, 543308405248, 542431922112,
  541550387200, 540663800512, 539772162048, 538875471808, 537973729792, 537066936000, 536155090432, 535238193088, 534316243968, 533389243072,
  532457190400, 531520085952, 530577929728, 529630721728, 528678461952, 527721150400, 526758787072, 525791371968, 524818905088, 523841386432,
  522858816000, 521871193792, 520878519808, 519880794048, 518878016512, 517870187200, 516857306112, 515839373248, 514816388608, 513788352192,
  512755264000, 511717124032, 510673932288, 509625688768, 508572393472, 507514046400, 506450647552, 505382196928, 504308694528, 503230140352,
  502146534400, 501057876672, 499964167168, 498865405888, 497761592832, 496652728000, 495538811392, 494419843008, 493295822848, 492166750912,
  491032627200, 489893451712, 488749224448, 487599945408, 486445614592, 485286232000, 484121797632, 482952311488, 481777773568, 480598183872,
  479413542400, 478223849152, 477029104128, 475829307328, 474624458752, 473414558400, 472199606272, 470979602368, 469754546688, 468524439232,
  467289280000, 466049068992, 464803806208, 463553491648, 462298125312, 461037707200, 459772237312, 458501715648, 457226142208, 455945516992,
  454659840000, 453369111232, 452073330688, 450772498368, 449466614272, 448155678400, 446839690752, 445518651328, 444192560128, 442861417152,
  441525222400, 440183975872, 438837677568, 437486327488, 436129925632, 434768472000, 433401966592, 432030409408, 430653800448, 429272139712,
  427885427200, 426493662912, 425096846848, 423694979008, 422288059392, 420876088000, 419459064832, 418036989888, 416609863168, 415177684672,
  413740454400, 412298172352, 410850838528, 409398452928, 407941015552, 406478526400, 405010985472, 403538392768, 402060748288, 400578052032,
  399090304000, 397597504192, 396099652608, 394596749248, 393088794112, 391575787200, 390057728512, 388534618048, 387006455808, 385473241792,
  383934976000, 382391658432, 380843289088, 379289867968, 377731395072, 376167870400, 374599293952, 373025665728, 371446985728, 369863253952,
  368274470400, 366680635072, 365081747968, 363477809088, 361868818432, 360254776000, 358635681792, 357011535808, 355382338048, 353748088512,
  352108787200, 350464434112, 348815029248, 347160572608, 345501064192, 343836504000, 342166892032, 340492228288, 338812512768, 337127745472,
  335437926400, 333743055552, 332043132928, 330338158528, 328628132352, 326913054400, 325192924672, 323467743168, 321737509888, 320002224832,
  318261888000, 316516499392, 314766059008, 313010566848, 311250022912, 309484427200, 307713779712, 305938080448, 304157329408, 302371526592,
  300580672000, 298784765632, 296983807488, 295177797568, 293366735872, 291550622400, 289729457152, 287903240128, 286071971328, 284235650752,
  282394278400, 280547854272, 278696378368, 276839850688, 274978271232, 273111640000, 271239956992, 269363222208, 267481435648, 265594597312,
  263702707200, 261805765312, 259903771648, 257996726208, 256084628992, 254167480000, 252245279232, 250318026688, 248385722368, 246448366272,
  244505958400, 242558498752, 240605987328, 238648424128, 236685809152, 234718142400, 232745423872, 230767653568, 228784831488, 226796957632,
  224804032000, 222806054592, 220803025408, 218794944448, 216781811712, 214763627200, 212740390912, 210712102848, 208678763008, 206640371392,
  204596928000, 202548432832, 200494885888, 198436287168, 196372636672, 194303934400, 192230180352, 190151374528, 188067516928, 185978607552,
  183884646400, 181785633472, 179681568768, 177572452288, 175458284032, 173339064000, 171214792192, 169085468608, 166951093248, 164811666112,
  162667187200, 160517656512, 158363074048, 156203439808, 154038753792, 151869016000, 149694226432, 147514385088, 145329491968, 143139547072,
  140944550400, 138744501952, 136539401728, 134329249728, 132114045952, 129893790400, 127668483072, 125438123968, 123202713088, 120962250432,
  118716736000, 116466169792, 114210551808, 111949882048, 109684160512, 107413387200, 105137562112, 102856685248, 100570756608, 98279776192,
  95983744000, 93682660032, 91376524288, 89065336768, 86749097472, 84427806400, 82101463552, 79770068928, 77433622528, 75092124352,
  72745574400, 70393972672, 68037319168, 65675613888, 63308856832, 60937048000, 58560187392, 56178275008, 53791310848, 51399294912,
  49002227200, 46600107712, 44192936448, 41780713408, 39363438592, 36941112000, 34513733632, 32081303488, 29643821568, 27201287872,
  24753702400, 22301065152, 19843376128, 17380635328, 14912842752, 12439998400, 9962102272, 7479154368, 4991154688, 2498103232,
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

private def sStar130 : List Nat :=
[0, 356371583, 712023661, 1066956234, 1421169302, 1774662865, 2127436923, 2479491476, 2830826524, 3181442067,
  3531338105, 3880514638, 4228971666, 4576709189, 4923727207, 5270025720, 5615604728, 5960464232, 6304604231, 6648024725,
  6990725714, 7332707198, 7673969177, 8014511651, 8354334620, 8693438084, 9031822043, 9369486497, 9706431447, 10042656892,
  10378162832, 10712949267, 11047016197, 11380363622, 11712991542, 12044899957, 12376088867, 12706558272, 13036308172, 13365338567,
  13693649457, 14021240842, 14348112722, 14674265097, 14999697967, 15324411332, 15648405192, 15971679547, 16294234397, 16616069742,
  16937185582, 17257581917, 17577258747, 17896216071, 18214453890, 18531972204, 18848771013, 19164850317, 19480210115, 19794850408,
  20108771196, 20421972478, 20734454255, 21046216527, 21357259293, 21667582554, 21977186310, 22286070560, 22594235305, 22901680544,
  23208406278, 23514412507, 23819699230, 24124266448, 24428114160, 24731242367, 25033651068, 25335340264, 25636309954, 25936560139,
  26236090818, 26534901992, 26832993660, 27130365823, 27427018480, 27722951632, 28018165278, 28312659419, 28606434054, 28899489184,
  29191824808, 29483440927, 29774337541, 30064514649, 30353972252, 30642710350, 30930728942, 31218028029, 31504607611, 31790467688,
  32075608260, 32360029326, 32643730887, 32926712943, 33208975494, 33490518540, 33771342081, 34051446118, 34330830650, 34609495677,
  34887441199, 35164667217, 35441173730, 35716960738, 35992028242, 36266376241, 36540004736, 36812913726, 37085103212, 37356573193,
  37627323670, 37897354643, 38166666111, 38435258075, 38703130535, 38970283491, 39236716943, 39502430891, 39767425334, 40031700273,
  40295255708, 40558091639, 40820208066, 41081604989, 41342282408, 41602240323, 41861478734, 42119997641, 42377797044, 42634876942,
  42891237336, 43146878226, 43401799612, 43656001494, 43909483871, 44162246744, 44414290113, 44665613977, 44916218337, 45166103192,
  45415268543, 45663714389, 45911440730, 46158447567, 46404734899, 46650302726, 46895151048, 47139279865, 47382689176, 47625378982,
  47867349283, 48108600078, 48349131368, 48588943152, 48828035430, 49066408202, 49304061468, 49540995228, 49777209482, 50012704230,
  50247479472, 50481535207, 50714871436, 50947488158, 51179385373, 51410563081, 51641021282, 51870759977, 52099779164, 52328078844,
  52555659017, 52782519683, 53008660842, 53234082493, 53458784637, 53682767273, 53906030402, 54128574023, 54350398137, 54571502743,
  54791887842, 55011553433, 55230499517, 55448726093, 55666233162, 55883020724, 56099088778, 56314437325, 56529066365, 56742975898,
  56956165924, 57168636443, 57380387455, 57591418960, 57801730959, 58011323451, 58220196437, 58428349917, 58635783891, 58842498360,
  59048493323, 59253768781, 59458324734, 59662161182, 59865278126, 60067675566, 60269353502, 60470311934, 60670550862, 60870070287,
  61068870209, 61266950628, 61464311545, 61660952960, 61856874873, 62052077284, 62246560194, 62440323603, 62633367511, 62825691918,
  63017296825, 63208182231, 63398348137, 63587794543, 63776521450, 63964528857, 64151816764, 64338385172, 64524234081, 64709363491,
  64893773402, 65077463813, 65260434725, 65442686138, 65624218052, 65805030467, 65985123383, 66164496799, 66343150716, 66521085133,
  66698300051, 66874795469, 67050571386, 67225627803, 67399964719, 67573582134, 67746480048, 67918658460, 68090117370, 68260856778,
  68430876683, 68600177085, 68768757983, 68936619377, 69103761267, 69270183652, 69435886531, 69600869904, 69765133770, 69928678129,
  70091502981, 70253608325, 70414994160, 70575660486, 70735607302, 70894834607, 71053342401, 71211130684, 71368199455, 71524548713,
  71680178458, 71835088690, 71989279407, 72142750610, 72295502298, 72447534470, 72598847126, 72749440266, 72899313889, 73048467995,
  73196902583, 73344617654, 73491613207, 73637889241, 73783445757, 73928282754, 74072400233, 74215798193, 74358476634, 74500435556,
  74641674959, 74782194844, 74921995210, 75061076058, 75199437388, 75337079200, 75474001495, 75610204273, 75745687535, 75880451281,
  76014495511, 76147820227, 76280425429, 76412311117, 76543477293, 76673923957, 76803651111, 76932658755, 77060946890, 77188515518,
  77315364640, 77441494256, 77566904368, 77691594978, 77815566086, 77938817694, 78061349804, 78183162416, 78304255533, 78424629155,
  78544283285, 78663217923, 78781433072, 78898928733, 79015704907, 79131761596, 79247098802, 79361716526, 79475614769, 79588793533,
  79701252819, 79812992629, 79924012964, 80034313825, 80143895214, 80252757131, 80360899577, 80468322553, 80575026060, 80681010098,
  80786274668, 80890819769, 80994645402, 81097751567, 81200138263, 81301805490, 81402753248, 81502981535, 81602490351, 81701279694,
  81799349564, 81896699959, 81993330877, 82089242316, 82184434275, 82278906752, 82372659744, 82465693249, 82558007265, 82649601789,
  82740476818, 82830632350, 82920068382, 83008784911, 83096781934, 83184059448, 83270617449, 83356455935, 83441574902, 83525974347,
  83609654267, 83692614658, 83774855517, 83856376841, 83937178626, 84017260870, 84096623569, 84175266720, 84253190320, 84330394366,
  84406878855, 84482643784, 84557689151, 84632014953, 84705621188, 84778507853, 84850674947, 84922122467, 84992850412, 85062858780,
  85132147569, 85200716778, 85268566407, 85335696454, 85402106919, 85467797802, 85532769102, 85597020820, 85660552956, 85723365511,
  85785458485, 85846831880, 85907485697, 85967419938, 86026634605, 86085129701, 86142905227, 86199961187, 86256297584, 86311914421,
  86366811701, 86420989429, 86474447609, 86527186245, 86579205343, 86630504907, 86681084942, 86730945455, 86780086450, 86828507934,
  86876209914, 86923192395, 86969455385, 87014998890, 87059822917, 87103927474, 87147312568, 87189978207, 87231924398, 87273151150,
  87313658470, 87353446366, 87392514846, 87430863918, 87468493591, 87505403872, 87541594770, 87577066292, 87611818447, 87645851242,
  87679164684, 87711758781, 87743633541, 87774788970, 87805225074, 87834941860, 87863939334, 87892217501, 87919776366, 87946615933,
  87972736206, 87998137188, 88022818882, 88046781289, 88070024411, 88092548247, 88114352796, 88135438056, 88155804024, 88175450695,
  88194378064, 88212586123, 88230074864, 88246844277, 88262894349, 88278225067, 88292836416, 88306728379, 88319900939, 88332354077,
  88344087774, 88355102010, 88365396763, 88374972012, 88383827736, 88391963912, 88399380517, 88406077530, 88412054927, 88417312687,
  88421850787, 88425669205, 88428767920, 88431146911, 88432806157, 88433745638, 88433965335, 88433465229, 88432245302, 88430305537,
  88427645919, 88424266432, 88420167062, 88415347797, 88409808624, 88403549533, 88396570514, 88388871559, 88380452661, 88371313814,
  88361455014, 88350876258, 88339577544, 88327558872, 88314820243, 88301361659, 88287183124, 88272284644, 88256666227, 88240327880,
  88223269614, 88205491441, 88186993374, 88167775428, 88147837618, 88127179963, 88105802481, 88083705193, 88060888121, 88037351288,
  88013094718, 87988118438, 87962422474, 87936006855, 87908871611, 87881016771, 87852442368, 87823148434, 87793135002, 87762402107,
  87730949785, 87698778071, 87665887002, 87632276616, 87597946951, 87562898045, 87527129938, 87490642668, 87453436276, 87415510801,
  87376866283, 87337502763, 87297420280, 87256618873, 87215098582, 87172859446, 87129901503, 87086224791, 87041829347, 86996715208,
  86950882408, 86904330982, 86857060963, 86809072382, 86760365269, 86710939652, 86660795558, 86609933012, 86558352036, 86506052650,
  86453034872, 86399298716, 86344844195, 86289671319, 86233780093, 86177170520, 86119842598, 86061796323, 86003031686, 85943548674,
  85883347268, 85822427446, 85760789181, 85698432439, 85635357182, 85571563364, 85507050935, 85441819837, 85375870005, 85309201367,
  85241813842, 85173707343, 85104881772, 85035337024, 84965072982, 84894089520, 84822386501, 84749963776, 84676821183, 84602958548,
  84528375682, 84453072382, 84377048427, 84300303578, 84222837615, 84144650337, 84065741559, 83986111112, 83905758844, 83824684618,
  83742888318, 83660369839, 83577129090, 83493165995, 83408480492, 83323072532, 83236942080, 83150089114, 83062513624, 82974215611,
  82885195090, 82795452086, 82704986634, 82613798781, 82521888585, 82429256111, 82335901435, 82241824642, 82147025826, 82051505090,
  81955262543, 81858298302, 81760612492, 81662205245, 81563076699, 81463226999, 81362656296, 81261364745, 81159352507, 81056619748,
  80953166638, 80848993352, 80744100067, 80638486965, 80532154235, 80425102080, 80317330702, 80208840307, 80099631100, 79989703287,
  79879057074, 79767692667, 79655610272, 79542810098, 79429292353, 79315057243, 79200104971, 79084435738, 78968049742, 78850947178,
  78733128236, 78614593105, 78495341967, 78375375000, 78254692378, 78133294269, 78011180835, 77888352232, 77764808610, 77640550115,
  77515576887, 77389889056, 77263486745, 77136370067, 77008539126, 76879994018, 76750734827, 76620761628, 76490074484, 76358673446,
  76226558554, 76093729836, 75960187306, 75825930965, 75690960801, 75555276789, 75418878885, 75281767032, 75143941155, 75005401163,
  74866146948, 74726178381, 74585495318, 74444097592, 74301985017, 74159157386, 74015614470, 73871356018, 73726381754, 73580691378,
  73434284564, 73287160960, 73139320186, 72990761835, 72841485468, 72691490618, 72540776784, 72389343432, 72237189993, 72084315861,
  71930720392, 71776402900, 71621362659, 71465598897, 71309110798, 71151897496, 70993958074, 70835291561, 70675896929, 70515773088,
  70354918885, 70193333098, 70031014430, 69867961507, 69704172870, 69539646967, 69374382147, 69208376649, 69041628592, 68874135959,
  68705896580, 68536908111, 68367167998, 68196678363, 68025441374, 67853459079, 67680733365, 67507266164, 67333059372, 67158115568,
  66982435970, 66806022405, 66628876662, 66451000493, 66272395613, 66093063699, 65913006392, 65732225294, 65550721925, 65368497812,
  65185554446, 65001893279, 64817515726, 64632423164, 64446616884, 64260098187, 64072868335, 63884928552, 63696280024, 63506923848,
  63316861132, 63126092946, 62934620319, 62742444241, 62549565663, 62355985495, 62161704608, 61966723778, 61771043795, 61574665408,
  61377589324, 61179816209, 60981346687, 60782182015, 60582323965, 60381772903, 60180529264, 59978593325, 59775965317, 59572645546,
  59368634153, 59163931233, 58958537567, 58752453150, 58545677930, 58338211807, 58130054633, 57921206210, 57711666290, 57501434707,
  57290511110, 57078895095, 56866586206, 56653584072, 56439888126, 56225497746, 56010412398, 55794631343, 55578154228, 55360980342,
  55143108761, 54924538499, 54705268507, 54485297671, 54264624971, 54043249156, 53821168907, 53598382833, 53374889470, 53150687454,
  52925775167, 52700150915, 52473812921, 52246759590, 52018989116, 51790499202, 51561287882, 51331353001, 51100692135, 50869303077,
  50637183175, 50404330071, 50170740850, 49936412785, 49701342948, 49465528272, 49228965592, 48991651582, 48753582744, 48514755461,
  48275165964, 48034810323, 47793684457, 47551784066, 47309104854, 47065642131, 46821390999, 46576346339, 46330502797, 46083854767,
  45836396378, 45588121471, 45339023585, 45089095928, 44838331442, 44586722570, 44334261339, 44080939321, 43826747587, 43571676656,
  43315716440, 43058856170, 42801084349, 42542388559, 42282755394, 42022170303, 41760617389, 41498079167, 41234536194, 40969966627,
  40704345556, 40437643283, 40170465362, 39902819715, 39634692963, 39366066121, 39096947132, 38827333114, 38557314763, 38286717778,
  38015622445, 37744025753, 37471924648, 37199316036, 36926196778, 36652563693, 36378413554, 36103737187, 35828537178, 35552810160,
  35276552715, 34999761377, 34722432625, 34444556698, 34166136168, 33887167353, 33607646528, 33327569885, 33046927102, 32765720738,
  32483946829, 32201601319, 31918680100, 31635178997, 31351093767, 31066420093, 30781146661, 30495275944, 30208803405, 29921724424,
  29634034301, 29345728255, 29056889192, 28767585490, 28477635810, 28187049765, 27895807076, 27603902243, 27311345053, 27018114418,
  26724204544, 26429704549, 26134513239, 25838624434, 25542031858, 25244729074, 24946709526, 24647966536, 24348510402, 24048316962,
  23747379094, 23445689482, 23143258680, 22840061009, 22536088679, 22231352397, 21925825226, 21619556359, 21312498937, 21004624705,
  20695924657, 20386389515, 20076009783, 19764796571, 19452718967, 19139766691, 18825929201, 18511195618, 18195577253, 17879040091,
  17561572277, 17243161622, 16923829868, 16603547865, 16282250230, 15959977511, 15636703236, 15312390289, 14987064531, 14660665801,
  14333229523, 14004681301, 13675042337, 13344283839, 13012384984, 12679329863, 12345094202, 12009652524, 11672985931, 11335070789,
  10995882599, 10655397635, 10313583588, 9970436420, 9625900801, 9279944903, 8932535166, 8583635857, 8233208781, 7881214159,
  7527608435, 7172346184, 6815378067, 6456662638, 6096128033, 5733712453, 5369348871, 5002963764, 4634476443, 4263798482,
  3890831321, 3515469398, 3137581619, 2757027020, 2373643497, 1987241466, 1597598405, 1204442654, 807442434, 406177280,
  0]

private def eVec130 : List Nat :=
[0, 3902481, 7801497, 11697011, 15588985, 19477383, 23362169, 27243306, 31120756, 34994484,
  38864454, 42730628, 46592971, 50451447, 54306018, 58156650, 62003306, 65845951, 69684548, 73519061,
  77349456, 81175696, 84997746, 88815570, 92629133, 96438399, 100243334, 104043902, 107840068, 111631797,
  115419054, 119201805, 122980014, 126753646, 130522668, 134287043, 138046739, 141801721, 145551954, 149297403,
  153038036, 156773817, 160504713, 164230690, 167951713, 171667750, 175378766, 179084728, 182785603, 186481356,
  190171954, 193857365, 197537555, 201212491, 204882139, 208546468, 212205443, 215859033, 219507204, 223149924,
  226787160, 230418880, 234045052, 237665643, 241280622, 244889955, 248493611, 252091558, 255683764, 259270198,
  262850827, 266425620, 269994546, 273557574, 277114671, 280665807, 284210950, 287750070, 291283135, 294810115,
  298330978, 301845695, 305354234, 308856565, 312352658, 315842481, 319326006, 322803202, 326274038, 329738485,
  333196512, 336648091, 340093191, 343531783, 346963837, 350389324, 353808215, 357220479, 360626089, 364025015,
  367417228, 370802699, 374181399, 377553300, 380918374, 384276591, 387627924, 390972343, 394309822, 397640331,
  400963843, 404280330, 407589764, 410892117, 414187362, 417475471, 420756417, 424030172, 427296710, 430556003,
  433808023, 437052745, 440290141, 443520185, 446742849, 449958108, 453165935, 456366303, 459559187, 462744560,
  465922396, 469092669, 472255353, 475410424, 478557854, 481697619, 484829692, 487954050, 491070666, 494179515,
  497280572, 500373813, 503459212, 506536746, 509606388, 512668115, 515721902, 518767725, 521805559, 524835382,
  527857168, 530870893, 533876534, 536874068, 539863470, 542844717, 545817786, 548782653, 551739296, 554687691,
  557627814, 560559645, 563483159, 566398333, 569305146, 572203576, 575093598, 577975192, 580848336, 583713006,
  586569182, 589416841, 592255963, 595086524, 597908504, 600721882, 603526635, 606322744, 609110186, 611888941,
  614658989, 617420307, 620172877, 622916676, 625651686, 628377885, 631095253, 633803770, 636503417, 639194172,
  641876018, 644548933, 647212899, 649867895, 652513904, 655150904, 657778878, 660397806, 663007670, 665608450,
  668200128, 670782686, 673356104, 675920365, 678475451, 681021342, 683558022, 686085472, 688603675, 691112613,
  693612267, 696102622, 698583659, 701055361, 703517712, 705970693, 708414289, 710848482, 713273256, 715688594,
  718094479, 720490896, 722877828, 725255259, 727623173, 729981554, 732330386, 734669654, 736999341, 739319434,
  741629915, 743930770, 746221984, 748503542, 750775429, 753037630, 755290131, 757532916, 759765972, 761989284,
  764202838, 766406619, 768600614, 770784810, 772959191, 775123745, 777278457, 779423315, 781558305, 783683414,
  785798629, 787903937, 789999325, 792084780, 794160289, 796225840, 798281421, 800327020, 802362623, 804388219,
  806403796, 808409343, 810404847, 812390296, 814365680, 816330987, 818286205, 820231324, 822166332, 824091219,
  826005973, 827910583, 829805040, 831689333, 833563451, 835427384, 837281122, 839124655, 840957972, 842781065,
  844593923, 846396537, 848188897, 849970994, 851742819, 853504363, 855255616, 856996569, 858727215, 860447543,
  862157546, 863857216, 865546543, 867225519, 868894137, 870552389, 872200266, 873837761, 875464866, 877081573,
  878687876, 880283767, 881869238, 883444282, 885008893, 886563064, 888106788, 889640058, 891162868, 892675211,
  894177081, 895668471, 897149377, 898619791, 900079709, 901529123, 902968030, 904396422, 905814295, 907221643,
  908618461, 910004745, 911380489, 912745688, 914100338, 915444434, 916777971, 918100945, 919413353, 920715189,
  922006450, 923287131, 924557229, 925816741, 927065662, 928303989, 929531718, 930748848, 931955373, 933151292,
  934336600, 935511297, 936675378, 937828841, 938971683, 940103903, 941225498, 942336466, 943436804, 944526512,
  945605586, 946674025, 947731828, 948778993, 949815519, 950841404, 951856647, 952861248, 953855205, 954838517,
  955811184, 956773205, 957724579, 958665306, 959595386, 960514819, 961423604, 962321742, 963209232, 964086075,
  964952271, 965807821, 966652725, 967486984, 968310599, 969123570, 969925899, 970717586, 971498634, 972269042,
  973028813, 973777949, 974516450, 975244319, 975961557, 976668167, 977364150, 978049509, 978724246, 979388363,
  980041863, 980684749, 981317023, 981938688, 982549747, 983150203, 983740059, 984319319, 984887986, 985446063,
  985993553, 986530462, 987056791, 987572546, 988077731, 988572348, 989056404, 989529901, 989992844, 990445239,
  990887089, 991318399, 991739174, 992149419, 992549140, 992938341, 993317027, 993685204, 994042878, 994390054,
  994726737, 995052934, 995368650, 995673891, 995968664, 996252975, 996526829, 996790234, 997043196, 997285721,
  997517816, 997739488, 997950744, 998151591, 998342036, 998522086, 998691749, 998851031, 998999941, 999138486,
  999266674, 999384512, 999492009, 999589172, 999676010, 999752530, 999818742, 999874653, 999920272, 999955607,
  999980668, 999995462, 1000000000, 999994289, 999978340, 999952160, 999915759, 999869148, 999812334, 999745328,
  999668139, 999580777, 999483252, 999375573, 999257751, 999129796, 998991718, 998843527, 998685233, 998516848,
  998338381, 998149842, 997951244, 997742597, 997523910, 997295197, 997056466, 996807731, 996549001, 996280289,
  996001605, 995712961, 995414369, 995105841, 994787388, 994459021, 994120754, 993772598, 993414566, 993046668,
  992668919, 992281330, 991883914, 991476684, 991059651, 990632830, 990196233, 989749872, 989293762, 988827914,
  988352344, 987867063, 987372085, 986867425, 986353095, 985829109, 985295482, 984752227, 984199358, 983636889,
  983064835, 982483210, 981892028, 981291303, 980681052, 980061287, 979432024, 978793277, 978145062, 977487394,
  976820288, 976143758, 975457821, 974762492, 974057786, 973343719, 972620306, 971887563, 971145506, 970394151,
  969633514, 968863611, 968084458, 967296072, 966498468, 965691663, 964875674, 964050518, 963216210, 962372767,
  961520208, 960658547, 959787802, 958907991, 958019131, 957121238, 956214329, 955298424, 954373537, 953439688,
  952496894, 951545171, 950584539, 949615015, 948636616, 947649361, 946653268, 945648354, 944634638, 943612138,
  942580871, 941540858, 940492115, 939434661, 938368516, 937293696, 936210222, 935118111, 934017382, 932908055,
  931790148, 930663679, 929528669, 928385135, 927233098, 926072576, 924903588, 923726153, 922540292, 921346023,
  920143365, 918932338, 917712962, 916485257, 915249240, 914004934, 912752356, 911491527, 910222466, 908945194,
  907659730, 906366094, 905064305, 903754385, 902436353, 901110229, 899776033, 898433786, 897083507, 895725216,
  894358935, 892984682, 891602479, 890212346, 888814303, 887408371, 885994571, 884572924, 883143451, 881706172,
  880261110, 878808286, 877347722, 875879439, 874403459, 872919804, 871428496, 869929559, 868423013, 866908881,
  865387186, 863857951, 862321198, 860776951, 859225231, 857666063, 856099469, 854525472, 852944096, 851355365,
  849759301, 848155928, 846545270, 844927350, 843302192, 841669820, 840030258, 838383530, 836729660, 835068671,
  833400588, 831725434, 830043235, 828354015, 826657796, 824954605, 823244465, 821527401, 819803437, 818072597,
  816334907, 814590390, 812839071, 811080975, 809316126, 807544549, 805766269, 803981310, 802189696, 800391454,
  798586607, 796775180, 794957198, 793132685, 791301667, 789464167, 787620212, 785769825, 783913031, 782049856,
  780180323, 778304458, 776422286, 774533830, 772639117, 770738170, 768831014, 766917675, 764998176, 763072542,
  761140799, 759202970, 757259081, 755309156, 753353219, 751391296, 749423410, 747449586, 745469849, 743484223,
  741492733, 739495403, 737492258, 735483321, 733468618, 731448171, 729422007, 727390149, 725352621, 723309447,
  721260651, 719206259, 717146293, 715080777, 713009736, 710933194, 708851174, 706763700, 704670797, 702572487,
  700468795, 698359744, 696245358, 694125660, 692000675, 689870425, 687734934, 685594225, 683448322, 681297248,
  679141026, 676979680, 674813232, 672641706, 670465124, 668283510, 666096886, 663905276, 661708703, 659507188,
  657300754, 655089426, 652873224, 650652186, 648426350, 646195753, 643960430, 641720419, 639475756, 637226476,
  634972615, 632714208, 630451290, 628183895, 625912059, 623635815, 621355198, 619070240, 616780976, 614487438,
  612189659, 609887673, 607581510, 605271204, 602956786, 600638289, 598315742, 595989178, 593658627, 591324120,
  588985688, 586643360, 584297167, 581947138, 579593303, 577235691, 574874331, 572509252, 570140483, 567768052,
  565391987, 563012316, 560629067, 558242267, 555851944, 553458125, 551060837, 548660106, 546255958, 543848421,
  541437520, 539023281, 536605730, 534184892, 531760793, 529333457, 526902910, 524469175, 522032279, 519592245,
  517149097, 514702859, 512253554, 509801208, 507345842, 504887480, 502426146, 499961862, 497494650, 495024533,
  492551534, 490075675, 487596978, 485115464, 482631156, 480144074, 477654240, 475161676, 472666401, 470168438,
  467667807, 465164528, 462658622, 460150108, 457639008, 455125340, 452609125, 450090382, 447569131, 445045391,
  442519181, 439990519, 437459426, 434925920, 432390018, 429851740, 427311105, 424768129, 422222831, 419675229,
  417125341, 414573184, 412018775, 409462133, 406903274, 404342215, 401778973, 399213565, 396646007, 394076317,
  391504511, 388930604, 386354613, 383776554, 381196443, 378614296, 376030128, 373443955, 370855792, 368265655,
  365673558, 363079518, 360483548, 357885665, 355285881, 352684213, 350080674, 347475279, 344868042, 342258978,
  339648100, 337035423, 334422746, 331810069, 329197392, 326584715, 323972038, 321359361, 318746684, 316134007,
  313521330, 310908653, 308295976, 305683299, 303070622, 300457945, 297845268, 295232591, 292619914, 290007237,
  287394560, 284781883, 282169206, 279556529, 276943852, 274331175, 271718498, 269105821, 266493144, 263880467,
  261267790, 258655113, 256042436, 253429759, 250817082, 248204405, 245591728, 242979051, 240366374, 237753697,
  235141020, 232528342, 229915664, 227302986, 224690308, 222077630, 219464952, 216852274, 214239596, 211626918,
  209014240, 206401562, 203788884, 201176206, 198563528, 195950850, 193338172, 190725494, 188112816, 185500138,
  182887460, 180274782, 177662104, 175049426, 172436748, 169824070, 167211392, 164598714, 161986036, 159373358,
  156760680, 154148002, 151535324, 148922646, 146309968, 143697290, 141084612, 138471934, 135859256, 133246578,
  130633900, 128021222, 125408544, 122795866, 120183188, 117570510, 114957832, 112345154, 109732476, 107119798,
  104507120, 101894442, 99281764, 96669086, 94056408, 91443730, 88831052, 86218374, 83605696, 80993018,
  78380340, 75767662, 73154984, 70542306, 67929628, 65316950, 62704272, 60091594, 57478916, 54866238,
  52253560, 49640882, 47028204, 44415526, 41802848, 39190170, 36577492, 33964814, 31352136, 28739458,
  26126780, 23514102, 20901424, 18288746, 15676068, 13063390, 10450712, 7838034, 5225356, 2612678,
  0]

private def u130 : List Nat :=
[0, 356371584, 712023662, 1066956235, 1421169303, 1774662866, 2127436924, 2479491477, 2830826525, 3181442068,
  3531338106, 3880514639, 4228971667, 4576709190, 4923727208, 5270025721, 5615604729, 5960464233, 6304604232, 6648024726,
  6990725715, 7332707199, 7673969178, 8014511652, 8354334621, 8693438085, 9031822044, 9369486498, 9706431448, 10042656893,
  10378162833, 10712949268, 11047016198, 11380363623, 11712991543, 12044899958, 12376088868, 12706558273, 13036308174, 13365338569,
  13693649459, 14021240844, 14348112724, 14674265099, 14999697969, 15324411334, 15648405194, 15971679549, 16294234399, 16616069744,
  16937185584, 17257581919, 17577258749, 17896216073, 18214453892, 18531972206, 18848771015, 19164850319, 19480210117, 19794850410,
  20108771198, 20421972480, 20734454257, 21046216529, 21357259295, 21667582556, 21977186312, 22286070562, 22594235307, 22901680546,
  23208406280, 23514412509, 23819699232, 24124266450, 24428114162, 24731242369, 25033651070, 25335340267, 25636309957, 25936560142,
  26236090821, 26534901995, 26832993663, 27130365826, 27427018483, 27722951635, 28018165281, 28312659422, 28606434057, 28899489187,
  29191824811, 29483440930, 29774337544, 30064514652, 30353972255, 30642710353, 30930728945, 31218028032, 31504607614, 31790467691,
  32075608263, 32360029329, 32643730890, 32926712946, 33208975497, 33490518543, 33771342084, 34051446121, 34330830653, 34609495680,
  34887441202, 35164667220, 35441173733, 35716960741, 35992028245, 36266376244, 36540004739, 36812913729, 37085103215, 37356573197,
  37627323674, 37897354647, 38166666115, 38435258079, 38703130539, 38970283495, 39236716947, 39502430895, 39767425338, 40031700277,
  40295255712, 40558091643, 40820208070, 41081604993, 41342282412, 41602240327, 41861478738, 42119997645, 42377797048, 42634876946,
  42891237340, 43146878230, 43401799616, 43656001498, 43909483875, 44162246748, 44414290117, 44665613981, 44916218341, 45166103196,
  45415268547, 45663714393, 45911440734, 46158447571, 46404734903, 46650302730, 46895151052, 47139279869, 47382689180, 47625378986,
  47867349287, 48108600082, 48349131372, 48588943156, 48828035434, 49066408207, 49304061473, 49540995233, 49777209487, 50012704235,
  50247479477, 50481535212, 50714871441, 50947488163, 51179385378, 51410563086, 51641021287, 51870759982, 52099779169, 52328078849,
  52555659022, 52782519688, 53008660847, 53234082498, 53458784642, 53682767278, 53906030407, 54128574028, 54350398142, 54571502748,
  54791887847, 55011553438, 55230499522, 55448726098, 55666233167, 55883020729, 56099088783, 56314437330, 56529066370, 56742975903,
  56956165929, 57168636448, 57380387460, 57591418965, 57801730964, 58011323456, 58220196442, 58428349922, 58635783896, 58842498365,
  59048493328, 59253768786, 59458324739, 59662161187, 59865278131, 60067675571, 60269353507, 60470311939, 60670550867, 60870070293,
  61068870215, 61266950634, 61464311551, 61660952966, 61856874879, 62052077290, 62246560200, 62440323609, 62633367517, 62825691924,
  63017296831, 63208182237, 63398348143, 63587794549, 63776521456, 63964528863, 64151816770, 64338385178, 64524234087, 64709363497,
  64893773408, 65077463819, 65260434731, 65442686144, 65624218058, 65805030473, 65985123389, 66164496805, 66343150722, 66521085139,
  66698300057, 66874795475, 67050571392, 67225627809, 67399964725, 67573582140, 67746480054, 67918658466, 68090117376, 68260856784,
  68430876689, 68600177091, 68768757989, 68936619383, 69103761273, 69270183658, 69435886537, 69600869910, 69765133776, 69928678135,
  70091502987, 70253608331, 70414994166, 70575660492, 70735607308, 70894834613, 71053342407, 71211130690, 71368199461, 71524548719,
  71680178464, 71835088696, 71989279413, 72142750616, 72295502304, 72447534476, 72598847132, 72749440272, 72899313896, 73048468002,
  73196902590, 73344617661, 73491613214, 73637889248, 73783445764, 73928282761, 74072400240, 74215798200, 74358476641, 74500435563,
  74641674966, 74782194851, 74921995217, 75061076065, 75199437395, 75337079207, 75474001502, 75610204280, 75745687542, 75880451288,
  76014495518, 76147820234, 76280425436, 76412311124, 76543477300, 76673923964, 76803651118, 76932658762, 77060946897, 77188515525,
  77315364647, 77441494263, 77566904375, 77691594985, 77815566093, 77938817701, 78061349811, 78183162423, 78304255540, 78424629162,
  78544283292, 78663217930, 78781433079, 78898928740, 79015704914, 79131761603, 79247098809, 79361716533, 79475614776, 79588793540,
  79701252826, 79812992636, 79924012971, 80034313832, 80143895221, 80252757138, 80360899584, 80468322560, 80575026067, 80681010105,
  80786274675, 80890819776, 80994645409, 81097751574, 81200138270, 81301805497, 81402753255, 81502981542, 81602490358, 81701279701,
  81799349571, 81896699966, 81993330884, 82089242323, 82184434282, 82278906759, 82372659751, 82465693256, 82558007272, 82649601796,
  82740476825, 82830632357, 82920068389, 83008784918, 83096781941, 83184059455, 83270617456, 83356455942, 83441574909, 83525974354,
  83609654274, 83692614665, 83774855524, 83856376848, 83937178633, 84017260877, 84096623576, 84175266727, 84253190327, 84330394373,
  84406878862, 84482643791, 84557689158, 84632014960, 84705621195, 84778507860, 84850674954, 84922122474, 84992850419, 85062858787,
  85132147576, 85200716785, 85268566414, 85335696461, 85402106926, 85467797809, 85532769109, 85597020827, 85660552963, 85723365518,
  85785458492, 85846831887, 85907485704, 85967419945, 86026634612, 86085129708, 86142905234, 86199961194, 86256297591, 86311914428,
  86366811708, 86420989436, 86474447616, 86527186252, 86579205350, 86630504914, 86681084949, 86730945462, 86780086457, 86828507941,
  86876209921, 86923192402, 86969455392, 87014998897, 87059822924, 87103927481, 87147312575, 87189978214, 87231924405, 87273151157,
  87313658477, 87353446373, 87392514853, 87430863925, 87468493598, 87505403879, 87541594777, 87577066299, 87611818454, 87645851249,
  87679164691, 87711758788, 87743633548, 87774788977, 87805225081, 87834941867, 87863939341, 87892217508, 87919776373, 87946615940,
  87972736213, 87998137195, 88022818889, 88046781296, 88070024418, 88092548254, 88114352803, 88135438063, 88155804031, 88175450702,
  88194378071, 88212586130, 88230074871, 88246844284, 88262894356, 88278225074, 88292836423, 88306728386, 88319900946, 88332354084,
  88344087781, 88355102017, 88365396770, 88374972019, 88383827743, 88391963919, 88399380524, 88406077537, 88412054934, 88417312694,
  88421850794, 88425669212, 88428767927, 88431146918, 88432806164, 88433745645, 88433965342, 88433465236, 88432245309, 88430305544,
  88427645926, 88424266439, 88420167069, 88415347804, 88409808631, 88403549540, 88396570521, 88388871566, 88380452668, 88371313821,
  88361455021, 88350876265, 88339577551, 88327558879, 88314820250, 88301361666, 88287183131, 88272284651, 88256666234, 88240327887,
  88223269621, 88205491448, 88186993381, 88167775435, 88147837625, 88127179970, 88105802488, 88083705200, 88060888128, 88037351295,
  88013094725, 87988118445, 87962422481, 87936006862, 87908871618, 87881016778, 87852442375, 87823148441, 87793135009, 87762402114,
  87730949792, 87698778078, 87665887009, 87632276623, 87597946958, 87562898052, 87527129945, 87490642675, 87453436283, 87415510808,
  87376866290, 87337502770, 87297420287, 87256618880, 87215098589, 87172859453, 87129901510, 87086224798, 87041829354, 86996715215,
  86950882415, 86904330989, 86857060970, 86809072389, 86760365276, 86710939659, 86660795565, 86609933019, 86558352043, 86506052657,
  86453034879, 86399298723, 86344844202, 86289671326, 86233780100, 86177170527, 86119842605, 86061796330, 86003031693, 85943548681,
  85883347275, 85822427453, 85760789188, 85698432446, 85635357189, 85571563371, 85507050942, 85441819844, 85375870012, 85309201374,
  85241813849, 85173707350, 85104881779, 85035337031, 84965072989, 84894089527, 84822386508, 84749963783, 84676821190, 84602958555,
  84528375689, 84453072389, 84377048434, 84300303585, 84222837622, 84144650344, 84065741566, 83986111119, 83905758851, 83824684625,
  83742888325, 83660369846, 83577129097, 83493166002, 83408480499, 83323072539, 83236942087, 83150089121, 83062513631, 82974215618,
  82885195097, 82795452093, 82704986641, 82613798788, 82521888592, 82429256118, 82335901441, 82241824648, 82147025832, 82051505096,
  81955262549, 81858298308, 81760612498, 81662205251, 81563076705, 81463227005, 81362656302, 81261364751, 81159352513, 81056619754,
  80953166644, 80848993358, 80744100073, 80638486971, 80532154241, 80425102086, 80317330708, 80208840313, 80099631106, 79989703293,
  79879057080, 79767692673, 79655610278, 79542810104, 79429292359, 79315057249, 79200104977, 79084435744, 78968049748, 78850947184,
  78733128242, 78614593111, 78495341973, 78375375006, 78254692384, 78133294275, 78011180841, 77888352238, 77764808616, 77640550121,
  77515576893, 77389889062, 77263486751, 77136370073, 77008539132, 76879994024, 76750734833, 76620761634, 76490074490, 76358673452,
  76226558560, 76093729842, 75960187312, 75825930971, 75690960807, 75555276795, 75418878891, 75281767038, 75143941161, 75005401169,
  74866146954, 74726178387, 74585495324, 74444097598, 74301985023, 74159157392, 74015614476, 73871356024, 73726381760, 73580691384,
  73434284570, 73287160966, 73139320192, 72990761841, 72841485473, 72691490623, 72540776789, 72389343437, 72237189998, 72084315866,
  71930720397, 71776402905, 71621362664, 71465598902, 71309110803, 71151897501, 70993958079, 70835291566, 70675896934, 70515773093,
  70354918890, 70193333103, 70031014435, 69867961512, 69704172875, 69539646972, 69374382152, 69208376654, 69041628597, 68874135964,
  68705896585, 68536908116, 68367168003, 68196678368, 68025441379, 67853459084, 67680733370, 67507266169, 67333059377, 67158115573,
  66982435975, 66806022410, 66628876667, 66451000498, 66272395618, 66093063704, 65913006397, 65732225299, 65550721930, 65368497817,
  65185554451, 65001893284, 64817515731, 64632423169, 64446616889, 64260098192, 64072868340, 63884928557, 63696280029, 63506923853,
  63316861137, 63126092951, 62934620324, 62742444246, 62549565668, 62355985500, 62161704613, 61966723783, 61771043799, 61574665412,
  61377589328, 61179816213, 60981346691, 60782182019, 60582323969, 60381772907, 60180529268, 59978593329, 59775965321, 59572645550,
  59368634157, 59163931237, 58958537571, 58752453154, 58545677934, 58338211811, 58130054637, 57921206214, 57711666294, 57501434711,
  57290511114, 57078895099, 56866586210, 56653584076, 56439888130, 56225497750, 56010412402, 55794631347, 55578154232, 55360980346,
  55143108765, 54924538503, 54705268511, 54485297675, 54264624975, 54043249160, 53821168911, 53598382837, 53374889474, 53150687458,
  52925775171, 52700150919, 52473812925, 52246759594, 52018989120, 51790499206, 51561287886, 51331353005, 51100692139, 50869303081,
  50637183179, 50404330075, 50170740854, 49936412789, 49701342952, 49465528276, 49228965595, 48991651585, 48753582747, 48514755464,
  48275165967, 48034810326, 47793684460, 47551784069, 47309104857, 47065642134, 46821391002, 46576346342, 46330502800, 46083854770,
  45836396381, 45588121474, 45339023588, 45089095931, 44838331445, 44586722573, 44334261342, 44080939324, 43826747590, 43571676659,
  43315716443, 43058856173, 42801084352, 42542388562, 42282755397, 42022170306, 41760617392, 41498079170, 41234536197, 40969966630,
  40704345559, 40437643286, 40170465365, 39902819718, 39634692966, 39366066124, 39096947135, 38827333117, 38557314766, 38286717781,
  38015622448, 37744025756, 37471924651, 37199316039, 36926196781, 36652563696, 36378413557, 36103737190, 35828537181, 35552810163,
  35276552718, 34999761379, 34722432627, 34444556700, 34166136170, 33887167355, 33607646530, 33327569887, 33046927104, 32765720740,
  32483946831, 32201601321, 31918680102, 31635178999, 31351093769, 31066420095, 30781146663, 30495275946, 30208803407, 29921724426,
  29634034303, 29345728257, 29056889194, 28767585492, 28477635812, 28187049767, 27895807078, 27603902245, 27311345055, 27018114420,
  26724204546, 26429704551, 26134513241, 25838624436, 25542031860, 25244729076, 24946709528, 24647966538, 24348510404, 24048316964,
  23747379096, 23445689484, 23143258682, 22840061011, 22536088681, 22231352399, 21925825228, 21619556361, 21312498939, 21004624707,
  20695924659, 20386389517, 20076009785, 19764796573, 19452718969, 19139766693, 18825929202, 18511195619, 18195577254, 17879040092,
  17561572278, 17243161623, 16923829869, 16603547866, 16282250231, 15959977512, 15636703237, 15312390290, 14987064532, 14660665802,
  14333229524, 14004681302, 13675042338, 13344283840, 13012384985, 12679329864, 12345094203, 12009652525, 11672985932, 11335070790,
  10995882600, 10655397636, 10313583589, 9970436421, 9625900802, 9279944904, 8932535167, 8583635858, 8233208782, 7881214160,
  7527608436, 7172346185, 6815378068, 6456662639, 6096128034, 5733712454, 5369348872, 5002963765, 4634476444, 4263798483,
  3890831322, 3515469399, 3137581620, 2757027021, 2373643498, 1987241467, 1597598406, 1204442655, 807442435, 406177281,
  0]

private def c170_m0 : List Nat :=
[0, 304505897, 608405154, 911697694, 1214383440, 1516462315, 1817934242, 2118799145, 2419056947, 2718707572,
  3017750944, 3316186987, 3614015625, 3911236783, 4207850385, 4503856357, 4799254623, 5094045109, 5388227740, 5681802442,
  5974769140, 6267127761, 6558878231, 6850020476, 7140554423, 7430479998, 7719797129, 8008505742, 8296605765, 8584097126,
  8870979752, 9157253571, 9442918511, 9727974501, 10012421469, 10296259344, 10579488054, 10862107529, 11144117698, 11425518491,
  11706309838, 11986491668, 12266063911, 12545026498, 12823379360, 13101122427, 13378255630, 13654778900, 13930692169, 14205995368,
  14480688429, 14754771284, 15028243865, 15301106105, 15573357937, 15844999293, 16116030107, 16386450311, 16656259840, 16925458627,
  17194046606, 17462023711, 17729389877, 17996145039, 18262289131, 18527822089, 18792743848, 19057054343, 19320753511, 19583841287,
  19846317608, 20108182410, 20369435630, 20630077206, 20890107074, 21149525172, 21408331438, 21666525809, 21924108224, 22181078622,
  22437436941, 22693183120, 22948317099, 23202838816, 23456748212, 23710045227, 23962729801, 24214801874, 24466261387, 24717108281,
  24967342498, 25216963979, 25465972665, 25714368499, 25962151423, 26209321380, 26455878312, 26701822163, 26947152876, 27191870394,
  27435974662, 27679465623, 27922343222, 28164607404, 28406258113, 28647295295, 28887718895, 29127528859, 29366725133, 29605307664,
  29843276397, 30080631280, 30317372260, 30553499284, 30789012299, 31023911253, 31258196095, 31491866773, 31724923236, 31957365432,
  32189193311, 32420406822, 32651005915, 32880990539, 33110360645, 33339116184, 33567257106, 33794783362, 34021694903, 34247991681,
  34473673647, 34698740754, 34923192953, 35147030197, 35370252439, 35592859631, 35814851727, 36036228680, 36256990444, 36477136972,
  36696668219, 36915584139, 37133884686, 37351569815, 37568639480, 37785093637, 38000932241, 38216155248, 38430762613, 38644754292,
  38858130241, 39070890416, 39283034773, 39494563269, 39705475860, 39915772504, 40125453157, 40334517777, 40542966320, 40750798745,
  40958015009, 41164615070, 41370598885, 41575966413, 41780717613, 41984852443, 42188370861, 42391272827, 42593558299, 42795227237,
  42996279599, 43196715346, 43396534437, 43595736832, 43794322491, 43992291375, 44189643444, 44386378659, 44582496980, 44777998369,
  44972882786, 45167150194, 45360800554, 45553833828, 45746249978, 45938048966, 46129230755, 46319795308, 46509742588, 46699072558,
  46887785182, 47075880423, 47263358246, 47450218614, 47636461493, 47822086847, 48007094641, 48191484840, 48375257410, 48558412317,
  48740949527, 48922869006, 49104170722, 49284854641, 49464920730, 49644368958, 49823199292, 50001411700, 50179006151, 50355982614,
  50532341058, 50708081453, 50883203768, 51057707974, 51231594041, 51404861940, 51577511642, 51749543119, 51920956343, 52091751286,
  52261927921, 52431486220, 52600426157, 52768747706, 52936450841, 53103535536, 53270001766, 53435849506, 53601078732, 53765689420,
  53929681546, 54093055087, 54255810020, 54417946323, 54579463973, 54740362949, 54900643229, 55060304793, 55219347619, 55377771688,
  55535576980, 55692763476, 55849331156, 56005280002, 56160609996, 56315321120, 56469413357, 56622886690, 56775741102, 56927976577,
  57079593099, 57230590652, 57380969222, 57530728794, 57679869353, 57828390886, 57976293379, 58123576819, 58270241193, 58416286488,
  58561712693, 58706519796, 58850707785, 58994276649, 59137226378, 59279556961, 59421268389, 59562360651, 59702833738, 59842687641,
  59981922351, 60120537859, 60258534158, 60395911239, 60532669095, 60668807718, 60804327101, 60939227237, 61073508119, 61207169740,
  61340212095, 61472635177, 61604438980, 61735623498, 61866188726, 61996134658, 62125461289, 62254168614, 62382256627, 62509725323,
  62636574697, 62762804745, 62888415461, 63013406840, 63137778877, 63261531567, 63384664905, 63507178886, 63629073505, 63750348756,
  63871004633, 63991041131, 64110458244, 64229255966, 64347434290, 64464993210, 64581932718, 64698252807, 64813953470, 64929034698,
  65043496482, 65157338813, 65270561682, 65383165078, 65495148989, 65606513405, 65717258312, 65827383699, 65936889552, 66045775857,
  66154042601, 66261689770, 66368717350, 66475125327, 66580913686, 66686082412, 66790631491, 66894560909, 66997870651, 67100560703,
  67202631051, 67304081681, 67404912580, 67505123734, 67604715130, 67703686755, 67802038597, 67899770644, 67996882884, 68093375307,
  68189247902, 68284500659, 68379133568, 68473146621, 68566539809, 68659313125, 68751466562, 68843000114, 68933913775, 69024207540,
  69113881406, 69202935369, 69291369426, 69379183576, 69466377817, 69552952150, 69638906575, 69724241094, 69808955709, 69893050424,
  69976525243, 70059380171, 70141615214, 70223230378, 70304225672, 70384601104, 70464356685, 70543492424, 70622008334, 70699904426,
  70777180715, 70853837214, 70929873939, 71005290906, 71080088133, 71154265637, 71227823438, 71300761556, 71373080012, 71444778828,
  71515858026, 71586317630, 71656157665, 71725378157, 71793979132, 71861960617, 71929322640, 71996065231, 72062188419, 72127692235,
  72192576711, 72256841879, 72320487772, 72383514424, 72445921870, 72507710145, 72568879285, 72629429328, 72689360311, 72748672272,
  72807365251, 72865439287, 72922894421, 72979730693, 73035948145, 73091546820, 73146526760, 73200888008, 73254630607, 73307754602,
  73360260038, 73412146959, 73463415410, 73514065437, 73564097085, 73613510401, 73662305431, 73710482221, 73758040817, 73804981266,
  73851303615, 73897007910, 73942094197, 73986562523, 74030412935, 74073645478, 74116260198, 74158257141, 74199636352, 74240397876,
  74280541757, 74320068039, 74358976765, 74397267978, 74434941721, 74471998034, 74508436958, 74544258533, 74579462797, 74614049788,
  74648019543, 74681372098, 74714107487, 74746225743, 74777726898, 74808610982, 74838878024, 74868528051, 74897561089, 74925977161,
  74953776289, 74980958494, 75007523793, 75033472202, 75058803735, 75083518403, 75107616215, 75131097176, 75153961290, 75176208558,
  75197838978, 75218852544, 75239249247, 75259029076, 75278192014, 75296738043, 75314667140, 75331979277, 75348674424, 75364752544,
  75380213598, 75395057540, 75409284320, 75422893883, 75435886168, 75448261108, 75460018630, 75471158654, 75481681094, 75491585856,
  75500872839, 75509541934, 75517593022, 75525025975, 75531840674, 75538037011, 75543614887, 75548574217, 75552914923, 75556636937,
  75559740198, 75562224655, 75564090262, 75565336984, 75565964792, 75565973665, 75565363589, 75564134557, 75562286570, 75559819636,
  75556733769, 75553028989, 75548705324, 75543762807, 75538201478, 75532021381, 75525222569, 75517805098, 75509769031, 75501114437,
  75491841391, 75481949972, 75471440264, 75460312356, 75448566342, 75436202321, 75423220394, 75409620669, 75395403256, 75380568270,
  75365115830, 75349046058, 75332359080, 75315055025, 75297134025, 75278596217, 75259441740, 75239670736, 75219283349, 75198279726,
  75176660019, 75154424380, 75131572963, 75108105925, 75084023424, 75059325620, 75034012675, 75008084752, 74981542017, 74954384635,
  74926612774, 74898226602, 74869226289, 74839612004, 74809383918, 74778542202, 74747087027, 74715018565, 74682336987, 74649042465,
  74615135170, 74580615273, 74545482945, 74509738355, 74473381672, 74436413065, 74398832701, 74360640745, 74321837362, 74282422715,
  74242396966, 74201760274, 74160512796, 74118654689, 74076186109, 74033107215, 73989418164, 73945119111, 73900210205, 73854691593,
  73808563419, 73761825823, 73714478940, 73666522905, 73617957848, 73568783894, 73519001165, 73468609776, 73417609838, 73366001457,
  73313784733, 73260959761, 73207526630, 73153485423, 73098836218, 73043579085, 72987714090, 72931241290, 72874160736, 72816472475,
  72758176545, 72699272978, 72639761797, 72579643018, 72518916647, 72457582683, 72395641117, 72333091929, 72269935091, 72206170564,
  72141798301, 72076818245, 72011230327, 71945034469, 71878230582, 71810818565, 71742798307, 71674169683, 71604932557, 71535086779,
  71464632187, 71393568606, 71321895846, 71249613704, 71176721961, 71103220383, 71029108722, 70954386712, 70879054071, 70803110501,
  70726555684, 70649389285, 70571610950, 70493220305, 70414216955, 70334600485, 70254370459, 70173526418, 70092067877, 70009994329,
  69927305241, 69844000051, 69760078172, 69675538985, 69590381843, 69504606067, 69418210942, 69331195721, 69243559617, 69155301806,
  69066421420, 68976917548, 68886789232, 68796035464, 68704655181, 68612647262, 68520010524, 68426743713, 68332845500, 68238314472,
  68143149120, 68047347827, 67950908844, 67853833641, 67756123668, 67657780721, 67558806743, 67459203112, 67358971187, 67258112282,
  67156627719, 67054518801, 66951786811, 66848433015, 66744458633, 66639864894, 66534653006, 66428824160, 66322379527, 66215320234,
  66107647361, 65999362024, 65890465374, 65780958434, 65670842181, 65560117682, 65448785960, 65336848044, 65224305087, 65111158023,
  64997407739, 64883055132, 64768101137, 64652546611, 64536392393, 64419639302, 64302288137, 64184339678, 64065794716, 63946654021,
  63826918315, 63706588297, 63585664680, 63464148156, 63342039459, 63219339240, 63096048035, 62972166424, 62847694965, 62722634748,
  62596985830, 62470748741, 62343923989, 62216512062, 62088513426, 61959928526, 61830757787, 61701001611, 61570660344, 61439734345,
  61308223951, 61176129478, 61043451218, 60910189442, 60776344362, 60641916202, 60506905165, 60371311431, 60235135155, 60098376430,
  59961035366, 59823112047, 59684606533, 59545518859, 59405849037, 59265597052, 59124762865, 58983346369, 58841347474, 58698766063,
  58555601993, 58411855093, 58267525166, 58122612503, 57977117795, 57831040664, 57684380790, 57537137735, 57389311031, 57240900271,
  57091904927, 56942324438, 56792158772, 56641407301, 56490069366, 56338144272, 56185631293, 56032529667, 55878838598, 55724557355,
  55569685069, 55414220834, 55258163706, 55101512809, 54944267122, 54786425582, 54627987197, 54468950822, 54309315607, 54149080433,
  53988244019, 53826805041, 53664762126, 53502113855, 53338858881, 53174995684, 53010522692, 52845438281, 52679740771, 52513428560,
  52346499853, 52178952798, 52010785481, 51841996127, 51672582800, 51502543191, 51331875243, 51160576755, 50988645320, 50816078698,
  50642874307, 50469029790, 50294542365, 50119409391, 49943628073, 49767195511, 49590108727, 49412364617, 49233959946, 49054891387,
  48875155493, 48694748693, 48513667297, 48331907446, 48149465280, 47966336636, 47782517188, 47598002437, 47412787701, 47226868099,
  47040238545, 46852893727, 46664828094, 46476035839, 46286510944, 46096247003, 45905237283, 45713474695, 45520951758, 45327660559,
  45133592711, 44938739293, 44743090814, 44546637064, 44349367062, 44151268933, 43952329749, 43752535343, 43551870019, 43350316202,
  43147853904, 42944459068, 42740676431, 42536504253, 42332002373, 42127198037, 41921996824, 41716396931, 41510392269, 41303985263,
  41097174054, 40889956762, 40682331486, 40474291919, 40265840512, 40056975304, 39847694314, 39637995540, 39427872436, 39217318373,
  39006340393, 38794945623, 38583113452, 38370837021, 38158132877, 37944994129, 37731423316, 37517442127, 37303014787, 37088134152,
  36872802714, 36657027900, 36440797505, 36224109099, 36006960214, 35789348372, 35571271053, 35352730812, 35133725099, 34914246161,
  34694291342, 34473863230, 34252959137, 34031586982, 33809733384, 33587379355, 33364532835, 33141190939, 32917444361, 32693118797,
  32468294530, 32242968545, 32017137787, 31790799157, 31563949514, 31336585673, 31108704405, 30880296532, 30651364637, 30421905349,
  30191915247, 29961390861, 29730328667, 29498718900, 29266564128, 29033860666, 28800604785, 28566792672, 28332414002, 28097471330,
  27861960687, 27625878014, 27389219198, 27151980059, 26914156349, 26675743748, 26436730937, 26197120384, 25956907546, 25716087799,
  25474656438, 25232608676, 24990027414, 24746981025, 24503288165, 24258958440, 24013971565, 23768322035, 23522019630, 23275043256,
  23027387112, 22779140310, 22530201649, 22280564942, 22030223906, 21779172096, 21527402949, 21274909780, 21021702878, 20767758073,
  20513068235, 20257626039, 20001442030, 19744490520, 19486763709, 19228272296, 18968989333, 18708964002, 18448149434, 18186517362,
  17924058770, 17660764368, 17396624647, 17131650705, 16865811618, 16599097091, 16331496569, 16062999158, 15793616154, 15523313527,
  15252079405, 14979901582, 14706801783, 14432750840, 14157683350, 13881639842, 13604593823, 13326508156, 13047408678, 12767235205,
  12486023136, 12203698049, 11920281118, 11635743522, 11350064408, 11063227834, 10775209492, 10485983868, 10195532028, 9903830296,
  9610854129, 9316579756, 9020974818, 8724035224, 8425705588, 8125954019, 7824746893, 7522048404, 7217820280, 6912022655,
  6604611883, 6295542434, 5984764858, 5672237582, 5357888602, 5041655962, 4723472454, 4403264352, 4080950730, 3756442887,
  3429641937, 3100441928, 2768711288, 2434308455, 2097070560, 1756806993, 1413293802, 1066257177, 715361758, 360179917,
  0]

private def c170_out : List Nat :=
[0, 298564761, 596529775, 893895018, 1190660466, 1486826095, 1782391882, 2077357802, 2371723832, 2665489949,
  2958656129, 3251222348, 3543188583, 3834554810, 4125321006, 4415487148, 4705053212, 4994019176, 5282385016, 5570150709,
  5857316231, 6143881560, 6429846673, 6715211547, 6999976159, 7284140486, 7567704505, 7850668194, 8133031530, 8414794490,
  8695957052, 8976519194, 9256480892, 9535842125, 9814602870, 10092763105, 10370322808, 10647281956, 10923640528, 11199398501,
  11474555853, 11749112563, 12023068608, 12296423967, 12569178618, 12841332540, 13112885710, 13383838107, 13654189710, 13923940497,
  14193090447, 14461639539, 14729587751, 14996935062, 15263681451, 15529826897, 15795371379, 16060314876, 16324657367, 16588398832,
  16851539250, 17114078600, 17376016862, 17637354015, 17898090039, 18158224914, 18417758619, 18676691135, 18935022441, 19192752517,
  19449881343, 19706408900, 19962335168, 20217660127, 20472383757, 20726506040, 20980026955, 21232946484, 21485264607, 21736981305,
  21988096559, 22238610350, 22488522660, 22737833469, 22986542759, 23234650512, 23482156708, 23729061330, 23975364359, 24221065777,
  24466165566, 24710663708, 24954560185, 25197854979, 25440548073, 25682639449, 25924129089, 26165016977, 26405303094, 26644987424,
  26884069950, 27122550654, 27360429520, 27597706531, 27834381670, 28070454921, 28305926267, 28540795692, 28775063179, 29008728713,
  29241792277, 29474253855, 29706113432, 29937370992, 30168026519, 30398079997, 30627531411, 30856380746, 31084627986, 31312273117,
  31539316123, 31765756989, 31991595700, 32216832242, 32441466599, 32665498757, 32888928702, 33111756419, 33333981894, 33555605112,
  33776626060, 33997044723, 34216861087, 34436075138, 34654686862, 34872696245, 35090103274, 35306907935, 35523110214, 35738710097,
  35953707571, 36168102623, 36381895239, 36595085405, 36807673108, 37019658335, 37231041072, 37441821306, 37651999024, 37861574212,
  38070546857, 38278916945, 38486684464, 38693849400, 38900411740, 39106371470, 39311728577, 39516483048, 39720634869, 39924184027,
  40127130509, 40329474302, 40531215392, 40732353766, 40932889410, 41132822311, 41332152456, 41530879831, 41729004423, 41926526219,
  42123445205, 42319761368, 42515474695, 42710585172, 42905092786, 43098997523, 43292299371, 43484998316, 43677094345, 43868587445,
  44059477602, 44249764803, 44439449036, 44628530287, 44817008543, 45004883791, 45192156019, 45378825213, 45564891361, 45750354450,
  45935214467, 46119471400, 46303125236, 46486175962, 46668623566, 46850468036, 47031709360, 47212347526, 47392382522, 47571814335,
  47750642954, 47928868368, 48106490564, 48283509532, 48459925260, 48635737737, 48810946951, 48985552892, 49159555549, 49332954911,
  49505750968, 49677943710, 49849533126, 50020519206, 50190901940, 50360681319, 50529857333, 50698429973, 50866399229, 51033765092,
  51200527554, 51366686606, 51532242239, 51697194445, 51861543216, 52025288544, 52188430422, 52350968841, 52512903795, 52674235276,
  52834963278, 52995087793, 53154608816, 53313526340, 53471840358, 53629550865, 53786657856, 53943161325, 54099061266, 54254357675,
  54409050547, 54563139877, 54716625661, 54869507895, 55021786575, 55173461697, 55324533258, 55475001255, 55624865684, 55774126543,
  55922783829, 56070837540, 56218287673, 56365134227, 56511377199, 56657016588, 56802052393, 56946484612, 57090313245, 57233538291,
  57376159749, 57518177618, 57659591899, 57800402591, 57940609694, 58080213209, 58219213135, 58357609474, 58495402226, 58632591391,
  58769176971, 58905158967, 59040537380, 59175312211, 59309483461, 59443051132, 59576015225, 59708375742, 59840132685, 59971286055,
  60101835854, 60231782083, 60361124744, 60489863839, 60617999370, 60745531338, 60872459745, 60998784592, 61124505881, 61249623614,
  61374137791, 61498048414, 61621355484, 61744059001, 61866158966, 61987655380, 62108548243, 62228837555, 62348523315, 62467605523,
  62586084179, 62703959281, 62821230827, 62937898815, 63053963243, 63169424108, 63284281407, 63398535136, 63512185290, 63625231864,
  63737674853, 63849514250, 63960750048, 64071382240, 64181410816, 64290835768, 64399657085, 64507874756, 64615488770, 64722499115,
  64828905779, 64934708749, 65039908012, 65144503555, 65248495364, 65351883425, 65454667724, 65556848247, 65658424980, 65759397908,
  65859767017, 65959532293, 66058693722, 66157251289, 66255204981, 66352554784, 66449300684, 66545442668, 66640980722, 66735914834,
  66830244992, 66923971183, 67017093396, 67109611620, 67201525844, 67292836057, 67383542250, 67473644413, 67563142537, 67652036615,
  67740326638, 67828012599, 67915094492, 68001572311, 68087446051, 68172715708, 68257381277, 68341442755, 68424900140, 68507753430,
  68590002623, 68671647720, 68752688720, 68833125625, 68912958437, 68992187159, 69070811793, 69148832344, 69226248817, 69303061218,
  69379269553, 69454873830, 69529874056, 69604270241, 69678062394, 69751250525, 69823834646, 69895814769, 69967190906, 70037963071,
  70108131278, 70177695543, 70246655881, 70315012308, 70382764842, 70449913501, 70516458303, 70582399268, 70647736416, 70712469768,
  70776599345, 70840125169, 70903047263, 70965365650, 71027080354, 71088191400, 71148698813, 71208602619, 71267902844, 71326599515,
  71384692659, 71442182305, 71499068481, 71555351215, 71611030537, 71666106477, 71720579065, 71774448332, 71827714308, 71880377025,
  71932436514, 71983892806, 72034745934, 72084995929, 72134642824, 72183686650, 72232127440, 72279965227, 72327200042, 72373831918,
  72419860887, 72465286981, 72510110231, 72554330669, 72597948327, 72640963235, 72683375424, 72725184925, 72766391766, 72806995978,
  72846997588, 72886396625, 72925193116, 72963387088, 73000978567, 73037967577, 73074354143, 73110138288, 73145320033, 73179899400,
  73213876408, 73247251076, 73280023421, 73312193459, 73343761205, 73374726671, 73405089868, 73434850805, 73464009491, 73492565931,
  73520520129, 73547872086, 73574621803, 73600769276, 73626314501, 73651257470, 73675598174, 73699336599, 73722472730, 73745006549,
  73766938034, 73788267160, 73808993899, 73829118220, 73848640088, 73867559464, 73885876305, 73903590565, 73920702192, 73937211130,
  73953117319, 73968420694, 73983121184, 73997218713, 74010713200, 74023604558, 74035892692, 74047577503, 74058658883, 74069136718,
  74079010885, 74088281253, 74096947683, 74105010026, 74112468142, 74119321899, 74125571178, 74131215871, 74136255878, 74140691108,
  74144521478, 74147746912, 74150367343, 74152382711, 74153792963, 74154598055, 74154797949, 74154392613, 74153382024, 74151766165,
  74149545026, 74146718601, 74143286893, 74139249910, 74134607666, 74129360180, 74123507478, 74117049591, 74109986555, 74102318414,
  74094045215, 74085167011, 74075683859, 74065595821, 74054902964, 74043605359, 74031703081, 74019196209, 74006084827, 73992369021,
  73978048882, 73963124504, 73947595985, 73931463426, 73914726931, 73897386607, 73879442565, 73860894919, 73841743783, 73821989276,
  73801631520, 73780670639, 73759106757, 73736940001, 73714170500, 73690798385, 73666823788, 73642246842, 73617067683, 73591286447,
  73564903271, 73537918293, 73510331653, 73482143490, 73453353944, 73423963156, 73393971267, 73363378418, 73332184750, 73300390403,
  73267995519, 73235000237, 73201404696, 73167209036, 73132413395, 73097017909, 73061022715, 73024427948, 72987233741, 72949440226,
  72911047532, 72872055788, 72832465120, 72792275653, 72751487512, 72710100824, 72668115715, 72625532307, 72582350719, 72538571066,
  72494193460, 72449218009, 72403644817, 72357473987, 72310705617, 72263339801, 72215376628, 72166816182, 72117658542, 72067903781,
  72017551968, 71966603166, 71915057432, 71862914817, 71810175367, 71756839121, 71702906111, 71648376363, 71593249897, 71537526726,
  71481206858, 71424290292, 71366777019, 71308667022, 71249960277, 71190656750, 71130756399, 71070259173, 71009165012, 70947473845,
  70885185593, 70822300166, 70758817464, 70694737377, 70630059783, 70564784551, 70498911536, 70432440582, 70365371521, 70297704171,
  70229438339, 70160573816, 70091110382, 70021047801, 69950385823, 69879124183, 69807262599, 69734800775, 69661738397, 69588075134,
  69513810638, 69438944541, 69363476458, 69287405983, 69210732690, 69133456133, 69055575844, 68977091331, 68898002079, 68818307550,
  68738007178, 68657100371, 68575586509, 68493464944, 68410734996, 68327395955, 68243447076, 68158887579, 68073716648, 67987933426,
  67901537015, 67814526473, 67726900810, 67638658988, 67549799913, 67460322433, 67370225334, 67279507332, 67188167067, 67096203095,
  67003613876, 66910397763, 66816552977, 66722080934, 66626983032, 66531261014, 66434916771, 66337951630, 66240366897, 66142163836,
  66043343718, 65943907794, 65843857299, 65743193447, 65641917410, 65540030366, 65437533475, 65334427878, 65230714699, 65126395016,
  65021469861, 64915940302, 64809807443, 64703072260, 64595735682, 64487798731, 64379262383, 64270127621, 64160395552, 64050067065,
  63939143001, 63827624213, 63715511590, 63602805946, 63489508075, 63375618752, 63261138733, 63146068755, 63030409565, 62914161890,
  62797326409, 62679903780, 62561894673, 62443299737, 62324119666, 62204355069, 62084006441, 61963074321, 61841559227, 61719462208,
  61596783281, 61473522935, 61349681639, 61225259842, 61100257970, 60974676430, 60848515607, 60721775865, 60594457511, 60466560867,
  60338086232, 60209033884, 60079404078, 59949197047, 59818412966, 59687052023, 59555114384, 59422600191, 59289509565, 59155842563,
  59021599258, 58886779699, 58751383911, 58615411895, 58478863626, 58341739056, 58204038110, 58065760648, 57926906546, 57787475652,
  57647467789, 57506882754, 57365720316, 57223980733, 57081664664, 56938771697, 56795301480, 56651253542, 56506627384, 56361422567,
  56215638530, 56069274682, 55922330959, 55774806702, 55626701220, 55478013789, 55328743650, 55178890013, 55028452050, 54877429000,
  54725819964, 54573624007, 54420840156, 54267467505, 54113505003, 53958951559, 53803806151, 53648067606, 53491735046, 53334807322,
  53177283126, 53019161106, 52860439861, 52701117944, 52541193980, 52380666423, 52219533673, 52057794078, 51895445932, 51732487606,
  51568917279, 51404733072, 51239933045, 51074515397, 50908478166, 50741819017, 50574535867, 50406626489, 50238088452, 50068919490,
  49899116996, 49728678588, 49557601460, 49385882946, 49213520226, 49040510376, 48866850393, 48692537150, 48517567388, 48341937756,
  48165644784, 47988684876, 47811054320, 47632749233, 47453765732, 47274099632, 47093746583, 46912702064, 46730961370, 46548519598,
  46365371639, 46181512159, 45996935586, 45811636091, 45625607633, 45438843785, 45251337792, 45063082544, 44874070540, 44684293845,
  44493744050, 44302412214, 44110288825, 43917363653, 43723625696, 43529063058, 43333662792, 43137410710, 42940291097, 42742286356,
  42543376481, 42343537395, 42143310508, 41942694080, 41741747950, 41540499364, 41338853900, 41136809756, 40934360844, 40731509588,
  40528254129, 40324592586, 40120523060, 39916039242, 39711143584, 39505834126, 39300108885, 39093965860, 38887398506, 38680400192,
  38472977962, 38265138942, 38056862520, 37848141839, 37638993445, 37429410447, 37219395383, 37008969944, 36798098354, 36586773469,
  36374997781, 36162778717, 35950104072, 35736971416, 35523378281, 35309322189, 35094800620, 34879816128, 34664366165, 34448442977,
  34232043908, 34015171546, 33797823202, 33580006797, 33361708948, 33142910669, 32923619898, 32703833752, 32483642923, 32262873108,
  32041604591, 31819834356, 31597559347, 31374776467, 31151482574, 30927674483, 30703348965, 30478496841, 30253120696, 30027217157,
  29800782805, 29573814168, 29346307723, 29118253705, 28889654682, 28660506969, 28430806837, 28200550474, 27969727553, 27738340630,
  27506385737, 27273858813, 27040755746, 26807072356, 26572804396, 26337947545, 26102490483, 25866435680, 25629778592, 25392514595,
  25154638984, 24916146972, 24677121460, 24437630821, 24197493710, 23956719735, 23715288610, 23473194829, 23230448173, 22987027548,
  22742927154, 22498236101, 22252853190, 22006772233, 21759986947, 21512490887, 21264277490, 21015340070, 20765688918, 20515299862,
  20264165773, 20012279326, 19759651067, 19506255307, 19252084246, 18997148582, 18741421368, 18484951787, 18227692968, 17969616646,
  17710713803, 17450975150, 17190391179, 16928972987, 16666689649, 16403530871, 16139486099, 15874544437, 15608717182, 15341970304,
  15074291931, 14805669858, 14536125809, 14265630615, 13994118875, 13721631117, 13448140848, 13173610931, 12898067203, 12621449479,
  12343793159, 12065023822, 11785162640, 11504180794, 11222057429, 10938776604, 10654314011, 10368644137, 10081748046, 9793602063,
  9504181645, 9213463022, 8921413833, 8628029989, 8333256102, 8037060282, 7739408905, 7440266165, 7139593790, 6837351915,
  6533496892, 6227983193, 5920761366, 5611789839, 5300996609, 4988319718, 4673691960, 4357039607, 4038281735, 3717329642,
  3394084441, 3068440181, 2740265291, 2409418208, 2075736062, 1739028245, 1399070803, 1055589928, 708250259, 356624168,
  0]

private def c171_out : List Nat :=
[0, 296556720, 592517189, 887881390, 1182649307, 1476820924, 1770396225, 2063375195, 2355757817, 2647544075,
  2938733953, 3229327435, 3519324506, 3808725149, 4097529349, 4385737090, 4673348356, 4960363131, 5246781400, 5532603147,
  5817828356, 6102457012, 6386489099, 6669924601, 6952763503, 7235005789, 7516651444, 7797700452, 8078152798, 8358008467,
  8637267442, 8915929709, 9193995252, 9471464056, 9748336106, 10024611386, 10300289882, 10575371578, 10849856458, 11123744508,
  11397035713, 11669730057, 11941827526, 12213328105, 12484231778, 12754538531, 13024248349, 13293361217, 13561877120, 13829796044,
  14097117974, 14363842895, 14629970792, 14895501651, 15160435458, 15424772197, 15688511855, 15951654417, 16214199869, 16476148196,
  16737499384, 16998253419, 17258410287, 17517969973, 17776932464, 18035297745, 18293065803, 18550236623, 18806810192, 19062786496,
  19318165521, 19572947254, 19827131681, 20080718788, 20333708562, 20586100990, 20837896058, 21089093752, 21339694060, 21589696968,
  21839102463, 22087910532, 22336121162, 22583734340, 22830750053, 23077168289, 23322989034, 23568212276, 23812838003, 24056866201,
  24300296859, 24543129964, 24785365503, 25027003464, 25268043836, 25508486606, 25748331761, 25987579290, 26226229181, 26464281422,
  26701736002, 26938592908, 27174852129, 27410513654, 27645577471, 27880043568, 28113911934, 28347182558, 28579855429, 28811930535,
  29043407866, 29274287410, 29504569157, 29734253095, 29963339214, 30191827503, 30419717951, 30647010547, 30873705281, 31099802143,
  31325301122, 31550202207, 31774505389, 31998210656, 32221317999, 32443827407, 32665738871, 32887052380, 33107767924, 33327885492,
  33547405075, 33766326663, 33984650246, 34202375814, 34419503357, 34636032865, 34851964329, 35067297738, 35282033083, 35496170353,
  35709709539, 35922650631, 36134993619, 36346738493, 36557885243, 36768433859, 36978384331, 37187736650, 37396490805, 37604646786,
  37812204583, 38019164186, 38225525585, 38431288769, 38636453728, 38841020452, 39044988931, 39248359154, 39451131111, 39653304792,
  39854880186, 40055857282, 40256236070, 40456016540, 40655198681, 40853782482, 41051767933, 41249155023, 41445943741, 41642134077,
  41837726020, 42032719560, 42227114685, 42420911385, 42614109649, 42806709467, 42998710827, 43190113719, 43380918133, 43571124057,
  43760731481, 43949740395, 44138150787, 44325962647, 44513175965, 44699790730, 44885806931, 45071224558, 45256043601, 45440264049,
  45623885892, 45806909119, 45989333721, 46171159687, 46352387008, 46533015673, 46713045672, 46892476996, 47071309635, 47249543579,
  47427178819, 47604215346, 47780653150, 47956492221, 48131732551, 48306374131, 48480416952, 48653861005, 48826706281, 48998952772,
  49170600470, 49341649366, 49512099452, 49681950721, 49851203164, 50019856774, 50187911543, 50355367464, 50522224530, 50688482734,
  50854142068, 51019202527, 51183664103, 51347526790, 51510790582, 51673455473, 51835521458, 51996988530, 52157856684, 52318125915,
  52477796217, 52636867586, 52795340017, 52953213505, 53110488046, 53267163635, 53423240269, 53578717944, 53733596656, 53887876402,
  54041557178, 54194638982, 54347121811, 54499005662, 54650290532, 54800976419, 54951063321, 55100551236, 55249440163, 55397730099,
  55545421044, 55692512996, 55839005954, 55984899917, 56130194884, 56274890855, 56418987830, 56562485808, 56705384789, 56847684773,
  56989385760, 57130487750, 57270990744, 57410894742, 57550199745, 57688905754, 57827012770, 57964520793, 58101429825, 58237739866,
  58373450918, 58508562982, 58643076059, 58776990151, 58910305259, 59043021384, 59175138528, 59306656692, 59437575877, 59567896085,
  59697617317, 59826739574, 59955262857, 60083187167, 60210512506, 60337238874, 60463366272, 60588894700, 60713824159, 60838154649,
  60961886170, 61085018722, 61207552305, 61329486917, 61450822558, 61571559227, 61691696921, 61811235639, 61930175379, 62048516137,
  62166257911, 62283400697, 62399944490, 62515889286, 62631235080, 62745981865, 62860129635, 62973678383, 63086628101, 63198978780,
  63310730410, 63421882981, 63532436482, 63642390902, 63751746227, 63860502446, 63968659544, 64076217508, 64183176324, 64289535978,
  64395296455, 64500457739, 64605019816, 64708982670, 64812346286, 64915110649, 65017275743, 65118841552, 65219808061, 65320175255,
  65419943118, 65519111636, 65617680793, 65715650575, 65813020967, 65909791955, 66005963525, 66101535664, 66196508358, 66290881595,
  66384655363, 66477829649, 66570404442, 66662379731, 66753755506, 66844531756, 66934708473, 67024285647, 67113263270, 67201641334,
  67289419833, 67376598760, 67463178109, 67549157875, 67634538053, 67719318640, 67803499632, 67887081028, 67970062825, 68052445023,
  68134227621, 68215410619, 68295994019, 68375977823, 68455362034, 68534146655, 68612331690, 68689917144, 68766903023, 68843289333,
  68919076082, 68994263277, 69068850928, 69142839043, 69216227633, 69289016709, 69361206283, 69432796367, 69503786974, 69574178118,
  69643969814, 69713162076, 69781754921, 69849748366, 69917142428, 69983937125, 70050132475, 70115728498, 70180725214, 70245122643,
  70308920806, 70372119725, 70434719423, 70496719922, 70558121245, 70618923417, 70679126462, 70738730405, 70797735271, 70856141086,
  70913947877, 70971155670, 71027764493, 71083774373, 71139185338, 71193997416, 71248210635, 71301825024, 71354840612, 71407257428,
  71459075501, 71510294861, 71560915536, 71610937556, 71660360950, 71709185748, 71757411979, 71805039672, 71852068855, 71898499558,
  71944331809, 71989565636, 72034201067, 72078238129, 72121676850, 72164517256, 72206759373, 72248403226, 72289448840, 72329896239,
  72369745447, 72408996486, 72447649378, 72485704143, 72523160801, 72560019371, 72596279871, 72631942317, 72667006724, 72701473106,
  72735341475, 72768611842, 72801284217, 72833358607, 72864835019, 72895713457, 72925993923, 72955676418, 72984760940, 73013247485,
  73041136048, 73068426620, 73095119190, 73121213745, 73146710269, 73171608743, 73195909146, 73219611452, 73242715634, 73265221661,
  73287129498, 73308439107, 73329150445, 73349263467, 73368778123, 73387694359, 73406012117, 73423731332, 73440851937, 73457373859,
  73473297019, 73488621332, 73503346709, 73517473053, 73531000262, 73543928226, 73556256829, 73567985945, 73579115442, 73589645179,
  73599575004, 73608904775, 73617634359, 73625763632, 73633292480, 73640220801, 73646548501, 73652275494, 73657401702, 73661927054,
  73665851487, 73669174945, 73671897380, 73674018751, 73675539023, 73676458169, 73676776168, 73676493005, 73675608671, 73674123165,
  73672036490, 73669348656, 73666059679, 73662169579, 73657678383, 73652586122, 73646892834, 73640598562, 73633703354, 73626207262,
  73618110343, 73609412660, 73600114278, 73590215267, 73579715701, 73568615659, 73556915222, 73544614475, 73531713507, 73518212411,
  73504111282, 73489410219, 73474109323, 73458208700, 73441708458, 73424608706, 73406909558, 73388611127, 73369713534, 73350216898,
  73330121341, 73309426985, 73288133956, 73266242380, 73243752386, 73220664103, 73196977662, 73172693195, 73147810834, 73122330713,
  73096252966, 73069577729, 73042305136, 73014435324, 72985968428, 72956904583, 72927243926, 72896986592, 72866132716, 72834682432,
  72802635875, 72769993178, 72736754473, 72702919891, 72668489562, 72633463616, 72597842180, 72561625379, 72524813337, 72487406177,
  72449404018, 72410806979, 72371615178, 72331828737, 72291447775, 72250472408, 72208902747, 72166738902, 72123980977, 72080629074,
  72036683291, 71992143723, 71947010463, 71901283597, 71854963208, 71808049373, 71760542164, 71712441649, 71663747889, 71614460940,
  71564580853, 71514107673, 71463041438, 71411382181, 71359129928, 71306284698, 71252846504, 71198815353, 71144191246, 71088974176,
  71033164127, 70976761077, 70919764994, 70862175839, 70803993563, 70745218109, 70685849410, 70625887391, 70565331965, 70504183038,
  70442440503, 70380104243, 70317174132, 70253650033, 70189531795, 70124819257, 70059512245, 69993610573, 69927114042, 69860022438,
  69792335536, 69724053095, 69655174861, 69585700563, 69515629916, 69444962619, 69373698354, 69301836786, 69229377563, 69156320314,
  69082664649, 69008410159, 68933556415, 68858102968, 68782049347, 68705395058, 68628139584, 68550282384, 68471822890, 68392760509,
  68313094619, 68232824571, 68151949685, 68070469249, 67988382519, 67905688714, 67822387019, 67738476578, 67653956494, 67568825827,
  67483083590, 67396728747, 67309760207, 67222176823, 67133977384, 67045160612, 66955725153, 66865669569, 66774992330, 66683691796,
  66591766199, 66499216936, 66406045386, 66312252911, 66217841214, 66122812147, 66027166999, 65930907042, 65834033504, 65736547620,
  65638450608, 65539743667, 65440427977, 65340504676, 65239974909, 65138839802, 65037100464, 64934757985, 64831813411, 64728267743,
  64624122017, 64519377304, 64414034550, 64308094654, 64201558607, 64094427353, 63986701846, 63878383162, 63769472161, 63659969655,
  63549876468, 63439193460, 63327921417, 63216061105, 63103613272, 62990578645, 62876957935, 62762751861, 62647961125, 62532586378,
  62416628253, 62300087393, 62182964423, 62065260009, 61946974737, 61828109076, 61708663541, 61588638626, 61468035353, 61346853718,
  61225094186, 61102757204, 60979843196, 60856352566, 60732285699, 60607642957, 60482424682, 60356631160, 60230262690, 60103319551,
  59975801999, 59847710269, 59719044574, 59589805068, 59459991919, 59329605273, 59198645254, 59067111961, 58935005435, 58802325729,
  58669072873, 58535246874, 58400847715, 58265875353, 58130329722, 57994210731, 57857518223, 57720252056, 57582412063, 57443998050,
  57305009797, 57165447058, 57025310072, 56884599478, 56743314850, 56601455820, 56459021904, 56316012589, 56172427422, 56028265829,
  55883527205, 55738211471, 55592317956, 55445845957, 55298794738, 55151163529, 55002951527, 54854157895, 54704781860, 54554822513,
  54404278908, 54253150062, 54101435059, 53949132839, 53796242302, 53642762417, 53488692001, 53334030167, 53178775758, 53022927458,
  52866483907, 52709443698, 52551805377, 52393567564, 52234728704, 52075287193, 51915241375, 51754589538, 51593330047, 51431461078,
  51268980747, 51105887112, 50942178367, 50777852547, 50612907316, 50447340588, 50281150135, 50114333525, 49946888491, 49778812428,
  49610102952, 49440757258, 49270772682, 49100146406, 48928875507, 48756956987, 48584387721, 48411164455, 48237283843, 48062742420,
  47887536597, 47711662668, 47535116758, 47357894993, 47179993195, 47001407027, 46822131978, 46642163356, 46461496271, 46280125629,
  46098046111, 45915252163, 45731737974, 45547497523, 45362524405, 45176811888, 44990352888, 44803139931, 44615165112, 44426420056,
  44236895856, 44046583040, 43855471420, 43663550040, 43470807057, 43277229582, 43082803491, 42887513141, 42691341021, 42494267221,
  42296267785, 42097882279, 41899108972, 41699946124, 41500453574, 41300658568, 41100466685, 40899876122, 40698880790, 40497483114,
  40295681235, 40093473273, 39890857327, 39687827090, 39484385013, 39280529135, 39076257475, 38871568031, 38666454257, 38460909524,
  38254940874, 38048555434, 37841732593, 37634465492, 37426770678, 37218641260, 37010079777, 36801107919, 36591689909, 36381818604,
  36171496496, 35960731012, 35749509947, 35537830872, 35325691317, 35113088805, 34900020816, 34686489905, 34472493523, 34258023916,
  34043078428, 33827659646, 33611764883, 33395402058, 33178557790, 32961213091, 32743375901, 32525043335, 32306306087, 32086989853,
  31867174916, 31646858262, 31426036834, 31204707534, 30982867221, 30760512711, 30537640773, 30314242230, 30090319665, 29865869707,
  29640888935, 29415373879, 29189321015, 28962720578, 28735575136, 28507881004, 28279634453, 28050831670, 27821462330, 27591528988,
  27361027675, 27129954332, 26898304846, 26666075037, 26433260657, 26199857386, 25965853905, 25731252682, 25496049174, 25260238757,
  25023816726, 24786778294, 24549206363, 24311169304, 24072485774, 23833165379, 23593187835, 23352547635, 23111254560, 22869287516,
  22626640703, 22383403231, 22139473900, 21894846524, 21649514818, 21403472338, 21156712521, 20909228682, 20661031110, 20412095635,
  20162415127, 19911982261, 19660807582, 19408865402, 19156147921, 18902665838, 18648392205, 18393376204, 18137570966, 17880948224,
  17623498962, 17365213890, 17106083499, 16846118887, 16585289130, 16323583933, 16060992741, 15797504660, 15533130986, 15267837689,
  15001612897, 14734444405, 14466353936, 14197312323, 13927254164, 13656219987, 13384183298, 13111106961, 12837016813, 12561852670,
  12285649931, 12008334174, 11729926573, 11450398307, 11169728523, 10887901279, 10604892267, 10320675973, 10035233463, 9748541061,
  9460574224, 9171309181, 8880713573, 8588783310, 8295463004, 8000720765, 7704522969, 7406833810, 7107615016, 6806826722,
  6504425280, 6200365161, 5894596915, 5587078969, 5277739319, 4966516009, 4653341831, 4338143059, 4020838767, 3701340254,
  3379548634, 3055357955, 2728636645, 2399243143, 2067014578, 1731760342, 1393256481, 1051229186, 705343098, 355170587,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 990 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 860 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118476180 119394600 1000000 tailC_130_1024 860 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 800682652819 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    800682652819 * 918420 ^ 300 ≤ 7 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 7 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 990, (runPrimalTours 990 130 1024 300 (gsInitList180 990)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 990) (b := 130) (epsP := 1024) (s_sub_b := 860) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118476180) (bp := 119394600) (p := 918420) (q := 1000000)
    (D := 1000000000) (A := 800682652819) (B := 7) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 990 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 820) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 990 170 44000 8 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 820) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 990 170 44000 22 u130 = c170_out := by
  have ha0 : runPrimalTours 990 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 990 170 44000 22 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 990 170 44000 t u130) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 990 170 44000 14 8 u130).trans
        ((congrArg (runPrimalTours 990 170 44000 8) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 990 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 819) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 990 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 990 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 294977812 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 990 W14_D_FIN W14_EPS_172 (runCone 990 w14OuterCone c171_out) = 294977812 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 294977812 D24 (65749682 * 65749682) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 990 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 990 990 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 990 990 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 990, (gsSchedUQ24_180 990 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 990 w14OuterStages = (runPrimalTours 990 171 W14_EPS_172 5 (runPrimalTours 990 170 W14_EPS_172 22 (runPrimalTours 990 130 W14_EPS_PRE 300 (gsInitList180 990)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 990 w14OuterStages = (runPrimalTours 990 171 44000 5 (runPrimalTours 990 170 44000 22 (runPrimalTours 990 130 1024 300 (gsInitList180 990)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 990, (runPrimalTours 990 170 44000 22 (runPrimalTours 990 130 1024 300 (gsInitList180 990))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 990 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 990) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 990) (le_refl 990)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 990) (le_refl 990)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 294977812 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 990 W14_D_FIN W14_EPS_172
            (runCone 990 w14OuterCone (gsSchedUQ24_180 990 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 990 W14_D_FIN W14_EPS_172 (runCone 990 w14OuterCone c171_out) := hmono_n
      _ = 294977812 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((294977812 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((65749682 * 65749682 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
