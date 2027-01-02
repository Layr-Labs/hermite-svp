import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 987` Hermite Multiplier (`gamma = 63989824 / 10000 = 6398.982400`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x22 -> 171x5` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `294067473` (`gamma_exact = 6398.978416 <= 6398.982400`).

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
def W14_GAMMA_NUM : Nat := 63989824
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
[0, 2490525568, 4975999360, 7456421376, 9931791616, 12402110080, 14867376768, 17327591680, 19782754816, 22232866176,
  24677925760, 27117933568, 29552889600, 31982793856, 34407646336, 36827447040, 39242195968, 41651893120, 44056538496, 46456132096,
  48850673920, 51240163968, 53624602240, 56003988736, 58378323456, 60747606400, 63111837568, 65471016960, 67825144576, 70174220416,
  72518244480, 74857216768, 77191137280, 79520006016, 81843822976, 84162588160, 86476301568, 88784963200, 91088573056, 93387131136,
  95680637440, 97969091968, 100252494720, 102530845696, 104804144896, 107072392320, 109335587968, 111593731840, 113846823936, 116094864256,
  118337852800, 120575789568, 122808674560, 125036507776, 127259289216, 129477018880, 131689696768, 133897322880, 136099897216, 138297419776,
  140489890560, 142677309568, 144859676800, 147036992256, 149209255936, 151376467840, 153538627968, 155695736320, 157847792896, 159994797696,
  162136750720, 164273651968, 166405501440, 168532299136, 170654045056, 172770739200, 174882381568, 176988972160, 179090510976, 181186998016,
  183278433280, 185364816768, 187446148480, 189522428416, 191593656576, 193659832960, 195720957568, 197777030400, 199828051456, 201874020736,
  203914938240, 205950803968, 207981617920, 210007380096, 212028090496, 214043749120, 216054355968, 218059911040, 220060414336, 222055865856,
  224046265600, 226031613568, 228011909760, 229987154176, 231957346816, 233922487680, 235882576768, 237837614080, 239787599616, 241732533376,
  243672415360, 245607245568, 247537024000, 249461750656, 251381425536, 253296048640, 255205619968, 257110139520, 259009607296, 260904023296,
  262793387520, 264677699968, 266556960640, 268431169536, 270300326656, 272164432000, 274023485568, 275877487360, 277726437376, 279570335616,
  281409182080, 283242976768, 285071719680, 286895410816, 288714050176, 290527637760, 292336173568, 294139657600, 295938089856, 297731470336,
  299519799040, 301303075968, 303081301120, 304854474496, 306622596096, 308385665920, 310143683968, 311896650240, 313644564736, 315387427456,
  317125238400, 318857997568, 320585704960, 322308360576, 324025964416, 325738516480, 327446016768, 329148465280, 330845862016, 332538206976,
  334225500160, 335907741568, 337584931200, 339257069056, 340924155136, 342586189440, 344243171968, 345895102720, 347541981696, 349183808896,
  350820584320, 352452307968, 354078979840, 355700599936, 357317168256, 358928684800, 360535149568, 362136562560, 363732923776, 365324233216,
  366910490880, 368491696768, 370067850880, 371638953216, 373205003776, 374766002560, 376321949568, 377872844800, 379418688256, 380959479936,
  382495219840, 384025907968, 385551544320, 387072128896, 388587661696, 390098142720, 391603571968, 393103949440, 394599275136, 396089549056,
  397574771200, 399054941568, 400530060160, 402000126976, 403465142016, 404925105280, 406380016768, 407829876480, 409274684416, 410714440576,
  412149144960, 413578797568, 415003398400, 416422947456, 417837444736, 419246890240, 420651283968, 422050625920, 423444916096, 424834154496,
  426218341120, 427597475968, 428971559040, 430340590336, 431704569856, 433063497600, 434417373568, 435766197760, 437109970176, 438448690816,
  439782359680, 441110976768, 442434542080, 443753055616, 445066517376, 446374927360, 447678285568, 448976592000, 450269846656, 451558049536,
  452841200640, 454119299968, 455392347520, 456660343296, 457923287296, 459181179520, 460434019968, 461681808640, 462924545536, 464162230656,
  465394864000, 466622445568, 467844975360, 469062453376, 470274879616, 471482254080, 472684576768, 473881847680, 475074066816, 476261234176,
  477443349760, 478620413568, 479792425600, 480959385856, 482121294336, 483278151040, 484429955968, 485576709120, 486718410496, 487855060096,
  488986657920, 490113203968, 491234698240, 492351140736, 493462531456, 494568870400, 495670157568, 496766392960, 497857576576, 498943708416,
  500024788480, 501100816768, 502171793280, 503237718016, 504298590976, 505354412160, 506405181568, 507450899200, 508491565056, 509527179136,
  510557741440, 511583251968, 512603710720, 513619117696, 514629472896, 515634776320, 516635027968, 517630227840, 518620375936, 519605472256,
  520585516800, 521560509568, 522530450560, 523495339776, 524455177216, 525409962880, 526359696768, 527304378880, 528244009216, 529178587776,
  530108114560, 531032589568, 531952012800, 532866384256, 533775703936, 534679971840, 535579187968, 536473352320, 537362464896, 538246525696,
  539125534720, 539999491968, 540868397440, 541732251136, 542591053056, 543444803200, 544293501568, 545137148160, 545975742976, 546809286016,
  547637777280, 548461216768, 549279604480, 550092940416, 550901224576, 551704456960, 552502637568, 553295766400, 554083843456, 554866868736,
  555644842240, 556417763968, 557185633920, 557948452096, 558706218496, 559458933120, 560206595968, 560949207040, 561686766336, 562419273856,
  563146729600, 563869133568, 564586485760, 565298786176, 566006034816, 566708231680, 567405376768, 568097470080, 568784511616, 569466501376,
  570143439360, 570815325568, 571482160000, 572143942656, 572800673536, 573452352640, 574098979968, 574740555520, 575377079296, 576008551296,
  576634971520, 577256339968, 577872656640, 578483921536, 579090134656, 579691296000, 580287405568, 580878463360, 581464469376, 582045423616,
  582621326080, 583192176768, 583757975680, 584318722816, 584874418176, 585425061760, 585970653568, 586511193600, 587046681856, 587577118336,
  588102503040, 588622835968, 589138117120, 589648346496, 590153524096, 590653649920, 591148723968, 591638746240, 592123716736, 592603635456,
  593078502400, 593548317568, 594013080960, 594472792576, 594927452416, 595377060480, 595821616768, 596261121280, 596695574016, 597124974976,
  597549324160, 597968621568, 598382867200, 598792061056, 599196203136, 599595293440, 599989331968, 600378318720, 600762253696, 601141136896,
  601514968320, 601883747968, 602247475840, 602606151936, 602959776256, 603308348800, 603651869568, 603990338560, 604323755776, 604652121216,
  604975434880, 605293696768, 605606906880, 605915065216, 606218171776, 606516226560, 606809229568, 607097180800, 607380080256, 607657927936,
  607930723840, 608198467968, 608461160320, 608718800896, 608971389696, 609218926720, 609461411968, 609698845440, 609931227136, 610158557056,
  610380835200, 610598061568, 610810236160, 611017358976, 611219430016, 611416449280, 611608416768, 611795332480, 611977196416, 612154008576,
  612325768960, 612492477568, 612654134400, 612810739456, 612962292736, 613108794240, 613250243968, 613386641920, 613517988096, 613644282496,
  613765525120, 613881715968, 613992855040, 614098942336, 614199977856, 614295961600, 614386893568, 614472773760, 614553602176, 614629378816,
  614700103680, 614765776768, 614826398080, 614881967616, 614932485376, 614977951360, 615018365568, 615053728000, 615084038656, 615109297536,
  615129504640, 615144659968, 615154763520, 615159815296, 615159815296, 615154763520, 615144659968, 615129504640, 615109297536, 615084038656,
  615053728000, 615018365568, 614977951360, 614932485376, 614881967616, 614826398080, 614765776768, 614700103680, 614629378816, 614553602176,
  614472773760, 614386893568, 614295961600, 614199977856, 614098942336, 613992855040, 613881715968, 613765525120, 613644282496, 613517988096,
  613386641920, 613250243968, 613108794240, 612962292736, 612810739456, 612654134400, 612492477568, 612325768960, 612154008576, 611977196416,
  611795332480, 611608416768, 611416449280, 611219430016, 611017358976, 610810236160, 610598061568, 610380835200, 610158557056, 609931227136,
  609698845440, 609461411968, 609218926720, 608971389696, 608718800896, 608461160320, 608198467968, 607930723840, 607657927936, 607380080256,
  607097180800, 606809229568, 606516226560, 606218171776, 605915065216, 605606906880, 605293696768, 604975434880, 604652121216, 604323755776,
  603990338560, 603651869568, 603308348800, 602959776256, 602606151936, 602247475840, 601883747968, 601514968320, 601141136896, 600762253696,
  600378318720, 599989331968, 599595293440, 599196203136, 598792061056, 598382867200, 597968621568, 597549324160, 597124974976, 596695574016,
  596261121280, 595821616768, 595377060480, 594927452416, 594472792576, 594013080960, 593548317568, 593078502400, 592603635456, 592123716736,
  591638746240, 591148723968, 590653649920, 590153524096, 589648346496, 589138117120, 588622835968, 588102503040, 587577118336, 587046681856,
  586511193600, 585970653568, 585425061760, 584874418176, 584318722816, 583757975680, 583192176768, 582621326080, 582045423616, 581464469376,
  580878463360, 580287405568, 579691296000, 579090134656, 578483921536, 577872656640, 577256339968, 576634971520, 576008551296, 575377079296,
  574740555520, 574098979968, 573452352640, 572800673536, 572143942656, 571482160000, 570815325568, 570143439360, 569466501376, 568784511616,
  568097470080, 567405376768, 566708231680, 566006034816, 565298786176, 564586485760, 563869133568, 563146729600, 562419273856, 561686766336,
  560949207040, 560206595968, 559458933120, 558706218496, 557948452096, 557185633920, 556417763968, 555644842240, 554866868736, 554083843456,
  553295766400, 552502637568, 551704456960, 550901224576, 550092940416, 549279604480, 548461216768, 547637777280, 546809286016, 545975742976,
  545137148160, 544293501568, 543444803200, 542591053056, 541732251136, 540868397440, 539999491968, 539125534720, 538246525696, 537362464896,
  536473352320, 535579187968, 534679971840, 533775703936, 532866384256, 531952012800, 531032589568, 530108114560, 529178587776, 528244009216,
  527304378880, 526359696768, 525409962880, 524455177216, 523495339776, 522530450560, 521560509568, 520585516800, 519605472256, 518620375936,
  517630227840, 516635027968, 515634776320, 514629472896, 513619117696, 512603710720, 511583251968, 510557741440, 509527179136, 508491565056,
  507450899200, 506405181568, 505354412160, 504298590976, 503237718016, 502171793280, 501100816768, 500024788480, 498943708416, 497857576576,
  496766392960, 495670157568, 494568870400, 493462531456, 492351140736, 491234698240, 490113203968, 488986657920, 487855060096, 486718410496,
  485576709120, 484429955968, 483278151040, 482121294336, 480959385856, 479792425600, 478620413568, 477443349760, 476261234176, 475074066816,
  473881847680, 472684576768, 471482254080, 470274879616, 469062453376, 467844975360, 466622445568, 465394864000, 464162230656, 462924545536,
  461681808640, 460434019968, 459181179520, 457923287296, 456660343296, 455392347520, 454119299968, 452841200640, 451558049536, 450269846656,
  448976592000, 447678285568, 446374927360, 445066517376, 443753055616, 442434542080, 441110976768, 439782359680, 438448690816, 437109970176,
  435766197760, 434417373568, 433063497600, 431704569856, 430340590336, 428971559040, 427597475968, 426218341120, 424834154496, 423444916096,
  422050625920, 420651283968, 419246890240, 417837444736, 416422947456, 415003398400, 413578797568, 412149144960, 410714440576, 409274684416,
  407829876480, 406380016768, 404925105280, 403465142016, 402000126976, 400530060160, 399054941568, 397574771200, 396089549056, 394599275136,
  393103949440, 391603571968, 390098142720, 388587661696, 387072128896, 385551544320, 384025907968, 382495219840, 380959479936, 379418688256,
  377872844800, 376321949568, 374766002560, 373205003776, 371638953216, 370067850880, 368491696768, 366910490880, 365324233216, 363732923776,
  362136562560, 360535149568, 358928684800, 357317168256, 355700599936, 354078979840, 352452307968, 350820584320, 349183808896, 347541981696,
  345895102720, 344243171968, 342586189440, 340924155136, 339257069056, 337584931200, 335907741568, 334225500160, 332538206976, 330845862016,
  329148465280, 327446016768, 325738516480, 324025964416, 322308360576, 320585704960, 318857997568, 317125238400, 315387427456, 313644564736,
  311896650240, 310143683968, 308385665920, 306622596096, 304854474496, 303081301120, 301303075968, 299519799040, 297731470336, 295938089856,
  294139657600, 292336173568, 290527637760, 288714050176, 286895410816, 285071719680, 283242976768, 281409182080, 279570335616, 277726437376,
  275877487360, 274023485568, 272164432000, 270300326656, 268431169536, 266556960640, 264677699968, 262793387520, 260904023296, 259009607296,
  257110139520, 255205619968, 253296048640, 251381425536, 249461750656, 247537024000, 245607245568, 243672415360, 241732533376, 239787599616,
  237837614080, 235882576768, 233922487680, 231957346816, 229987154176, 228011909760, 226031613568, 224046265600, 222055865856, 220060414336,
  218059911040, 216054355968, 214043749120, 212028090496, 210007380096, 207981617920, 205950803968, 203914938240, 201874020736, 199828051456,
  197777030400, 195720957568, 193659832960, 191593656576, 189522428416, 187446148480, 185364816768, 183278433280, 181186998016, 179090510976,
  176988972160, 174882381568, 172770739200, 170654045056, 168532299136, 166405501440, 164273651968, 162136750720, 159994797696, 157847792896,
  155695736320, 153538627968, 151376467840, 149209255936, 147036992256, 144859676800, 142677309568, 140489890560, 138297419776, 136099897216,
  133897322880, 131689696768, 129477018880, 127259289216, 125036507776, 122808674560, 120575789568, 118337852800, 116094864256, 113846823936,
  111593731840, 109335587968, 107072392320, 104804144896, 102530845696, 100252494720, 97969091968, 95680637440, 93387131136, 91088573056,
  88784963200, 86476301568, 84162588160, 81843822976, 79520006016, 77191137280, 74857216768, 72518244480, 70174220416, 67825144576,
  65471016960, 63111837568, 60747606400, 58378323456, 56003988736, 53624602240, 51240163968, 48850673920, 46456132096, 44056538496,
  41651893120, 39242195968, 36827447040, 34407646336, 31982793856, 29552889600, 27117933568, 24677925760, 22232866176, 19782754816,
  17327591680, 14867376768, 12402110080, 9931791616, 7456421376, 4975999360, 2490525568, 0]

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
[0, 355294077, 709868649, 1063723716, 1416859279, 1769275337, 2120971890, 2471948938, 2822206481, 3171744519,
  3520563052, 3868662080, 4216041603, 4562701621, 4908642134, 5253863142, 5598364645, 5942146643, 6285209136, 6627552124,
  6969175608, 7310079587, 7650264061, 7989729030, 8328474494, 8666500453, 9003806907, 9340393856, 9676261300, 10011409239,
  10345837673, 10679546603, 11012536028, 11344805948, 11676356363, 12007187273, 12337298678, 12666690578, 12995362973, 13323315863,
  13650549248, 13977063128, 14302857503, 14627932373, 14952287738, 15275923597, 15598839951, 15921036800, 16242514144, 16563271983,
  16883310317, 17202629146, 17521228469, 17839108287, 18156268600, 18472709408, 18788430711, 19103432508, 19417714800, 19731277587,
  20044120868, 20356244644, 20667648915, 20978333680, 21288298940, 21597544694, 21906070943, 22213877687, 22520964925, 22827332658,
  23132980885, 23437909607, 23742118823, 24045608534, 24348378739, 24650429439, 24951760633, 25252372322, 25552264505, 25851437183,
  26149890355, 26447624022, 26744638183, 27040932839, 27336507989, 27631363634, 27925499773, 28218916407, 28511613536, 28803591159,
  29094849277, 29385387889, 29675206996, 29964306598, 30252686695, 30540347286, 30827288372, 31113509953, 31399012029, 31683794600,
  31967857666, 32251201227, 32533825283, 32815729834, 33096914880, 33377380421, 33657126457, 33936152989, 34214460016, 34492047538,
  34768915556, 35045064069, 35320493078, 35595202582, 35869192582, 36142463077, 36415014068, 36686845554, 36957957536, 37228350014,
  37498022988, 37766976457, 38035210422, 38302724883, 38569519840, 38835595293, 39100951242, 39365587687, 39629504628, 39892702065,
  40155179997, 40416938425, 40677977349, 40938296769, 41197896685, 41456777097, 41714938005, 41972379409, 42229101309, 42485103704,
  42740386595, 42994949982, 43248793865, 43501918243, 43754323117, 44006008486, 44256974351, 44507220711, 44756747566, 45005554917,
  45253642763, 45501011104, 45747659940, 45993589271, 46238799097, 46483289418, 46727060233, 46970111543, 47212443348, 47454055647,
  47694948440, 47935121728, 48174575510, 48413309786, 48651324556, 48888619820, 49125195577, 49361051828, 49596188572, 49830605810,
  50064303541, 50297281766, 50529540484, 50761079695, 50991899399, 51221999596, 51451380286, 51680041469, 51907983144, 52135205312,
  52361707973, 52587491126, 52812554772, 53036898910, 53260523541, 53483428664, 53705614280, 53927080388, 54147826989, 54367854082,
  54587161668, 54805749746, 55023618317, 55240767381, 55457196937, 55672906986, 55887897528, 56102168563, 56315720091, 56528552112,
  56740664627, 56952057635, 57162731137, 57372685133, 57581919623, 57790434607, 57998230085, 58205306058, 58411662526, 58617299489,
  58822216947, 59026414900, 59229893349, 59432652294, 59634691735, 59836011673, 60036612108, 60236493040, 60435654469, 60634096395,
  60831818819, 61028821741, 61225105162, 61420669081, 61615513499, 61809638416, 62003043832, 62195729748, 62387696164, 62578943080,
  62769470496, 62959278412, 63148366828, 63336735745, 63524385162, 63711315080, 63897525499, 64083016419, 64267787840, 64451839762,
  64635172185, 64817785109, 64999678533, 65180852458, 65361306884, 65541041810, 65720057237, 65898353164, 66075929591, 66252786518,
  66428923944, 66604341870, 66779040295, 66953019218, 67126278640, 67298818560, 67470638977, 67641739891, 67812121302, 67981783210,
  68150725613, 68318948512, 68486451906, 68653235794, 68819300176, 68984645052, 69149270421, 69313176282, 69476362635, 69638829479,
  69800576814, 69961604639, 70121912954, 70281501758, 70440371050, 70598520830, 70755951098, 70912661852, 71068653093, 71223924820,
  71378477032, 71532309729, 71685422910, 71837816575, 71989490724, 72140445356, 72290680471, 72440196069, 72588992149, 72737068711,
  72884425755, 73031063280, 73176981287, 73322179775, 73466658744, 73610418194, 73753458126, 73895778539, 74037379433, 74178260809,
  74318422666, 74457865005, 74596587827, 74734591131, 74871874918, 75008439189, 75144283944, 75279409184, 75413814909, 75547501120,
  75680467818, 75812715003, 75944242677, 76075050840, 76205139493, 76334508638, 76463158275, 76591088406, 76718299032, 76844790154,
  76970561773, 77095613890, 77219946507, 77343559626, 77466453248, 77588627374, 77710082006, 77830817145, 77950832793, 78070128951,
  78188705621, 78306562804, 78423700502, 78540118717, 78655817450, 78770796702, 78885056475, 78998596771, 79111417590, 79223518934,
  79334900805, 79445563203, 79555506129, 79664729584, 79773233570, 79881018086, 79988083133, 80094428712, 80200054823, 80304961465,
  80409148639, 80512616345, 80615364582, 80717393349, 80818702646, 80919292471, 81019162824, 81118313703, 81216745107, 81314457034,
  81411449483, 81507722451, 81603275937, 81698109938, 81792224452, 81885619477, 81978295010, 82070251049, 82161487590, 82252004631,
  82341802169, 82430880201, 82519238724, 82606877734, 82693797229, 82779997205, 82865477659, 82950238588, 83034279988, 83117601856,
  83200204189, 83282086984, 83363250237, 83443693945, 83523418105, 83602422714, 83680707769, 83758273267, 83835119206, 83911245582,
  83986652394, 84061339638, 84135307313, 84208555416, 84281083945, 84352892899, 84423982276, 84494352074, 84564002293, 84632932931,
  84701143988, 84768635462, 84835407354, 84901459664, 84966792391, 85031405536, 85095299100, 85158473084, 85220927488, 85282662315,
  85343677566, 85403973243, 85463549348, 85522405884, 85580542853, 85637960259, 85694658105, 85750636395, 85805895132, 85860434321,
  85914253967, 85967354074, 86019734647, 86071395692, 86122337214, 86172559219, 86222061713, 86270844702, 86318908193, 86366252192,
  86412876706, 86458781743, 86503967309, 86548433412, 86592180060, 86635207261, 86677515022, 86719103351, 86759972256, 86800121745,
  86839551827, 86878262509, 86916253800, 86953525707, 86990078239, 87025911403, 87061025207, 87095419659, 87129094766, 87162050535,
  87194286973, 87225804086, 87256601881, 87286680364, 87316039540, 87344679414, 87372599990, 87399801272, 87426283264, 87452045967,
  87477089384, 87501413515, 87525018360, 87547903918, 87570070187, 87591517164, 87612244844, 87632253222, 87651542290, 87670112040,
  87687962462, 87705093543, 87721505270, 87737197628, 87752170600, 87766424169, 87779958317, 87792773023, 87804868268, 87816244030,
  87826900288, 87836837021, 87846054206, 87854551821, 87862329843, 87869388250, 87875727019, 87881346128, 87886245556, 87890425280,
  87893885280, 87896625535, 87898646025, 87899946731, 87900527634, 87900388716, 87899529961, 87897951352, 87895652874, 87892634514,
  87888896258, 87884438094, 87879260012, 87873362002, 87866744056, 87859406167, 87851348330, 87842570539, 87833072792, 87822855087,
  87811917424, 87800259804, 87787882229, 87774784704, 87760967234, 87746429826, 87731172489, 87715195233, 87698498069, 87681081011,
  87662944074, 87644087274, 87624510628, 87604214155, 87583197876, 87561461813, 87539005989, 87515830429, 87491935158, 87467320204,
  87441985595, 87415931360, 87389157530, 87361664136, 87333451211, 87304518789, 87274866904, 87244495591, 87213404886, 87181594826,
  87149065449, 87115816793, 87081848896, 87047161798, 87011755538, 86975630155, 86938785690, 86901222182, 86862939671, 86823938197,
  86784217799, 86743778517, 86702620390, 86660743456, 86618147753, 86574833319, 86530800189, 86486048398, 86440577981, 86394388971,
  86347481399, 86299855295, 86251510688, 86202447603, 86152666066, 86102166099, 86050947722, 85999010953, 85946355807, 85892982296,
  85838890429, 85784080212, 85728551648, 85672304736, 85615339470, 85557655842, 85499253839, 85440133443, 85380294631, 85319737375,
  85258461642, 85196467394, 85133754586, 85070323166, 85006173077, 84941304254, 84875716625, 84809410110, 84742384620, 84674640059,
  84606176320, 84536993287, 84467090834, 84396468824, 84325127108, 84253065525, 84180283900, 84106782044, 84032559753, 83957616807,
  83881952967, 83805568014, 83728461745, 83650633976, 83572084538, 83492813279, 83412820062, 83332104771, 83250667301, 83168507561,
  83085625475, 83002020981, 82917694030, 82832644587, 82746872630, 82660378149, 82573161146, 82485221634, 82396559639, 82307175196,
  82217068353, 82126239166, 82034687701, 81942414035, 81849418252, 81755700446, 81661260719, 81566099181, 81470215949, 81373611148,
  81276284910, 81178237374, 81079468684, 80979978990, 80879768448, 80778837220, 80677185471, 80574813371, 80471721094, 80367908818,
  80263376725, 80158125004, 80052153858, 79945463490, 79838054104, 79729925906, 79621079102, 79511513898, 79401230501, 79290229115,
  79178509950, 79066073214, 78952919113, 78839047850, 78724459627, 78609154640, 78493133085, 78376395153, 78258941031, 78140770902,
  78021884944, 77902283331, 77781966231, 77660933806, 77539186213, 77416723601, 77293546116, 77169653897, 77045047075, 76919725773,
  76793690104, 76666940172, 76539476073, 76411297892, 76282405703, 76152799568, 76022479539, 75891445657, 75759697949, 75627236429,
  75494061097, 75360171942, 75225568939, 75090252044, 74954221200, 74817476333, 74680017350, 74541844144, 74402956586, 74263354532,
  74123037815, 73982006249, 73840259628, 73697797722, 73554620279, 73410727024, 73266117657, 73120791852, 72974749257, 72827989493,
  72680512151, 72532316793, 72383402952, 72233770127, 72083417785, 71932345356, 71780552234, 71628037774, 71474801291, 71320842059,
  71166159307, 71010752217, 70854619924, 70697761511, 70540176008, 70381862385, 70222819554, 70063046361, 69902541583, 69741303924,
  69579332010, 69416624382, 69253179488, 69088995677, 68924071189, 68758404141, 68591992517, 68424834147, 68256926688, 68088267584,
  67918858958, 67748702978, 67577801692, 67406156987, 67233770795, 67060645012, 66886782217, 66712183629, 66536851073, 66360786339,
  66183991180, 66006467309, 65828216405, 65649240107, 65469540018, 65289117658, 65107974554, 64926112197, 64743532040, 64560235497,
  64376223945, 64191498674, 64006060986, 63819912143, 63633053370, 63445485852, 63257210686, 63068228980, 62878541803, 62688150185,
  62497055116, 62305257547, 62112758388, 61919558510, 61725658690, 61531059717, 61335762339, 61139767264, 60943075158, 60745686645,
  60547602982, 60348825942, 60149355889, 59949193259, 59748338329, 59546791331, 59344552570, 59141622187, 58938000277, 58733687620,
  58528684212, 58322990001, 58116604887, 57909528722, 57701761308, 57493302397, 57284151823, 57074309235, 56863774229, 56652546350,
  56440625225, 56228010288, 56014700918, 55800696579, 55585996534, 55370600429, 55154507552, 54937716980, 54720227728, 54502038746,
  54283148920, 54063557229, 53843262424, 53622263184, 53400558119, 53178145766, 52955024759, 52731193482, 52506650239, 52281393254,
  52055420933, 51828731468, 51601322563, 51373192252, 51144338380, 50914758523, 50684450474, 50453411582, 50221639487, 49989131276,
  49755884220, 49521895392, 49287161725, 49051680055, 48815447054, 48578459225, 48340712952, 48102204464, 47862929833, 47622884976,
  47382065595, 47140467392, 46898085678, 46654915555, 46410951905, 46166189373, 45920622352, 45674244973, 45427051076, 45179034199,
  44930187551, 44680504074, 44429976212, 44178595990, 43926354981, 43673244256, 43419254334, 43164375127, 42908595867, 42651905056,
  42394290276, 42135738120, 41876234038, 41615762134, 41354304921, 41091842958, 40828354401, 40563814339, 40298193075, 40032096163,
  39765531525, 39498485782, 39230939950, 38962901970, 38694368961, 38425431619, 38155915643, 37885901320, 37615385637, 37344365542,
  37072837939, 36800799691, 36528247615, 36255178486, 35981583128, 35707464129, 35432818120, 35157641685, 34881931356, 34605683614,
  34328888696, 34051549175, 33773661370, 33495221555, 33216225921, 32936664147, 32656538792, 32375845892, 32094581392, 31812741183,
  31530321089, 31247316868, 30963724203, 30679531781, 30394742074, 30109350544, 29823352572, 29536743458, 29249518421, 28961760367,
  28673537674, 28384669004, 28095163969, 27805002290, 27514178466, 27222702285, 26930552659, 26637723795, 26344304809, 26050194509,
  25755386714, 25459875148, 25163653373, 24866714834, 24569052854, 24270677730, 23971565299, 23671708440, 23371099837, 23069750045,
  22767633383, 22464742062, 22161086790, 21856640629, 21551452772, 21245476360, 20938683137, 20631064098, 20322609965, 20013311242,
  19703179039, 19392182445, 19080311178, 18767554698, 18453902124, 18139364768, 17823908616, 17507521811, 17190192165, 16871941420,
  16552740426, 16232523800, 15911332090, 15589138824, 15265906887, 14941662138, 14616344417, 14289989148, 13962521936, 13633963981,
  13304286493, 12973468648, 12641494536, 12308339884, 11973979215, 11638393631, 11301559498, 10963452317, 10624048363, 10283315325,
  9941249167, 9597794558, 9252919669, 8906590942, 8558772643, 8209426577, 7858512964, 7505988249, 7151807007, 6795919899,
  6438285479, 6078831883, 5717497313, 5354214740, 4988910642, 4621504330, 4251907379, 3880021227, 3505740314, 3128933545,
  2749459955, 2367157442, 1981836420, 1593274368, 1201199626, 805280416, 405096271, 0]

private def eVec130 : List Nat :=
[0, 3916724, 7829948, 11739635, 15645748, 19548251, 23447105, 27342275, 31233722, 35121411,
  39005304, 42885365, 46761557, 50633844, 54502189, 58366556, 62226909, 66083210, 69935425, 73783516,
  77627449, 81467186, 85302693, 89133933, 92960870, 96783470, 100601695, 104415512, 108224884, 112029776,
  115830153, 119625979, 123417220, 127203841, 130985806, 134763080, 138535630, 142303420, 146066415, 149824581,
  153577884, 157326288, 161069761, 164808267, 168541772, 172270243, 175993645, 179711944, 183425107, 187133100,
  190835889, 194533441, 198225722, 201912698, 205594337, 209270605, 212941469, 216606896, 220266853, 223921308,
  227570226, 231213576, 234851324, 238483439, 242109888, 245730639, 249345658, 252954915, 256558376, 260156010,
  263747786, 267333670, 270913631, 274487638, 278055660, 281617663, 285173618, 288723493, 292267256, 295804877,
  299336324, 302861566, 306380574, 309893315, 313399759, 316899876, 320393634, 323881005, 327361957, 330836460,
  334304484, 337765999, 341220976, 344669383, 348111192, 351546373, 354974896, 358396732, 361811851, 365220225,
  368621824, 372016618, 375404580, 378785679, 382159888, 385527177, 388887518, 392240883, 395587243, 398926569,
  402258834, 405584010, 408902068, 412212980, 415516719, 418813257, 422102566, 425384619, 428659389, 431926847,
  435186967, 438439722, 441685085, 444923028, 448153526, 451376550, 454592075, 457800074, 461000521, 464193389,
  467378652, 470556284, 473726259, 476888551, 480043134, 483189983, 486329071, 489460374, 492583866, 495699522,
  498807316, 501907223, 504999219, 508083279, 511159377, 514227489, 517287591, 520339657, 523383665, 526419588,
  529447404, 532467088, 535478617, 538481965, 541477111, 544464029, 547442697, 550413091, 553375187, 556328964,
  559274396, 562211462, 565140139, 568060403, 570972233, 573875605, 576770497, 579656887, 582534752, 585404071,
  588264821, 591116981, 593960528, 596795440, 599621698, 602439277, 605248159, 608048320, 610839741, 613622399,
  616396274, 619161345, 621917592, 624664994, 627403529, 630133179, 632853922, 635565739, 638268609, 640962512,
  643647429, 646323340, 648990224, 651648064, 654296838, 656936529, 659567116, 662188581, 664800904, 667404068,
  669998052, 672582839, 675158410, 677724746, 680281830, 682829643, 685368166, 687897383, 690417274, 692927824,
  695429012, 697920824, 700403240, 702876243, 705339817, 707793945, 710238608, 712673792, 715099478, 717515650,
  719922292, 722319387, 724706919, 727084872, 729453230, 731811977, 734161097, 736500574, 738830392, 741150537,
  743460993, 745761745, 748052777, 750334074, 752605622, 754867405, 757119410, 759361621, 761594023, 763816604,
  766029348, 768232241, 770425269, 772608419, 774781676, 776945027, 779098459, 781241957, 783375509, 785499101,
  787612720, 789716354, 791809989, 793893613, 795967213, 798030777, 800084291, 802127744, 804161124, 806184418,
  808197615, 810200703, 812193670, 814176504, 816149194, 818111728, 820064096, 822006286, 823938287, 825860088,
  827771679, 829673048, 831564186, 833445080, 835315723, 837176102, 839026208, 840866032, 842695562, 844514790,
  846323705, 848122298, 849910560, 851688481, 853456053, 855213265, 856960110, 858696578, 860422661, 862138349,
  863843635, 865538510, 867222965, 868896993, 870560586, 872213735, 873856433, 875488672, 877110445, 878721743,
  880322560, 881912889, 883492722, 885062052, 886620873, 888169177, 889706958, 891234210, 892750925, 894257098,
  895752723, 897237792, 898712302, 900176244, 901629614, 903072407, 904504615, 905926235, 907337261, 908737688,
  910127510, 911506722, 912875321, 914233300, 915580656, 916917384, 918243480, 919558939, 920863756, 922157929,
  923441453, 924714325, 925976540, 927228095, 928468986, 929699211, 930918766, 932127647, 933325852, 934513378,
  935690222, 936856381, 938011853, 939156636, 940290726, 941414122, 942526821, 943628821, 944720122, 945800720,
  946870614, 947929803, 948978284, 950016057, 951043121, 952059474, 953065115, 954060044, 955044259, 956017759,
  956980545, 957932616, 958873971, 959804611, 960724534, 961633741, 962532232, 963420008, 964297068, 965163413,
  966019043, 966863960, 967698163, 968521654, 969334434, 970136503, 970927863, 971708515, 972478461, 973237702,
  973986239, 974724075, 975451211, 976167649, 976873392, 977568440, 978252798, 978926466, 979589448, 980241746,
  980883363, 981514302, 982134565, 982744156, 983343077, 983931332, 984508925, 985075859, 985632136, 986177762,
  986712740, 987237074, 987750767, 988253824, 988746249, 989228047, 989699221, 990159777, 990609718, 991049051,
  991477779, 991895908, 992303442, 992700387, 993086749, 993462531, 993827741, 994182384, 994526464, 994859989,
  995182964, 995495395, 995797288, 996088649, 996369485, 996639802, 996899607, 997148906, 997387707, 997616015,
  997833838, 998041183, 998238056, 998424467, 998600420, 998765925, 998920989, 999065618, 999199822, 999323608,
  999436983, 999539957, 999632536, 999714730, 999786546, 999847994, 999899081, 999939816, 999970209, 999990267,
  1000000000, 999999417, 999988527, 999967338, 999935862, 999894106, 999842081, 999779795, 999707259, 999624483,
  999531476, 999428248, 999314810, 999191171, 999057341, 998913332, 998759154, 998594816, 998420330, 998235706,
  998040956, 997836089, 997621118, 997396052, 997160903, 996915683, 996660403, 996395073, 996119706, 995834314,
  995538907, 995233498, 994918099, 994592721, 994257377, 993912079, 993556839, 993191669, 992816582, 992431591,
  992036707, 991631945, 991217316, 990792834, 990358511, 989914361, 989460397, 988996632, 988523080, 988039754,
  987546668, 987043836, 986531271, 986008986, 985476997, 984935318, 984383961, 983822943, 983252276, 982671976,
  982082056, 981482533, 980873419, 980254731, 979626483, 978988691, 978341368, 977684531, 977018194, 976342373,
  975657084, 974962342, 974258163, 973544562, 972821555, 972089158, 971347387, 970596258, 969835788, 969065992,
  968286887, 967498489, 966700815, 965893881, 965077704, 964252301, 963417688, 962573882, 961720901, 960858761,
  959987480, 959107074, 958217562, 957318959, 956411285, 955494556, 954568789, 953634003, 952690216, 951737444,
  950775706, 949805021, 948825405, 947836877, 946839455, 945833157, 944818002, 943794008, 942761193, 941719576,
  940669175, 939610010, 938542098, 937465458, 936380110, 935286071, 934183362, 933072000, 931952005, 930823397,
  929686193, 928540414, 927386078, 926223206, 925051815, 923871927, 922683559, 921486732, 920281465, 919067778,
  917845691, 916615223, 915376394, 914129223, 912873731, 911609938, 910337863, 909057527, 907768949, 906472150,
  905167149, 903853967, 902532624, 901203141, 899865536, 898519832, 897166048, 895804204, 894434321, 893056420,
  891670520, 890276643, 888874809, 887465040, 886047356, 884621778, 883188328, 881747028, 880297899, 878840963,
  877376241, 875903757, 874423531, 872935587, 871439947, 869936633, 868425667, 866907073, 865380874, 863847092,
  862305750, 860756871, 859200480, 857636598, 856065249, 854486458, 852900246, 851306639, 849705659, 848097331,
  846481678, 844858724, 843228494, 841591010, 839946298, 838294382, 836635285, 834969032, 833295648, 831615156,
  829927581, 828232948, 826531281, 824822605, 823106943, 821384322, 819654765, 817918297, 816174943, 814424728,
  812667676, 810903812, 809133161, 807355749, 805571599, 803780736, 801983186, 800178974, 798368123, 796550661,
  794726610, 792895996, 791058845, 789215181, 787365029, 785508414, 783645360, 781775894, 779900040, 778017822,
  776129267, 774234398, 772333241, 770425820, 768512161, 766592289, 764666227, 762734002, 760795638, 758851160,
  756900593, 754943961, 752981289, 751012602, 749037925, 747057283, 745070700, 743078200, 741079809, 739075551,
  737065451, 735049532, 733027821, 731000340, 728967115, 726928170, 724883529, 722833217, 720777258, 718715676,
  716648495, 714575740, 712497435, 710413603, 708324270, 706229458, 704129192, 702023496, 699912393, 697795909,
  695674065, 693546886, 691414396, 689276618, 687133577, 684985294, 682831795, 680673102, 678509239, 676340229,
  674166095, 671986861, 669802550, 667613184, 665418788, 663219383, 661014994, 658805642, 656591351, 654372144,
  652148057, 649919130, 647685398, 645446899, 643203670, 640955747, 638703167, 636445964, 634184175, 631917834,
  629646977, 627371639, 625091854, 622807656, 620519080, 618226158, 615928924, 613627412, 611321655, 609011684,
  606697533, 604379233, 602056817, 599730316, 597399762, 595065185, 592726617, 590384088, 588037630, 585687271,
  583333043, 580974974, 578613095, 576247435, 573878022, 571504886, 569128056, 566747559, 564363424, 561975679,
  559584351, 557189469, 554791060, 552389150, 549983767, 547574937, 545162688, 542747044, 540328033, 537905680,
  535480010, 533051051, 530618825, 528183360, 525744680, 523302809, 520857772, 518409594, 515958298, 513503908,
  511046449, 508585944, 506122417, 503655889, 501186386, 498713929, 496238542, 493760247, 491279065, 488795020,
  486308134, 483818428, 481325924, 478830643, 476332608, 473831838, 471328356, 468822181, 466313335, 463801839,
  461287712, 458770975, 456251648, 453729751, 451205303, 448678325, 446148835, 443616854, 441082399, 438545491,
  436006148, 433464389, 430920232, 428373696, 425824799, 423273560, 420719996, 418164125, 415605965, 413045534,
  410482849, 407917927, 405350785, 402781442, 400209913, 397636215, 395060366, 392482381, 389902277, 387320071,
  384735778, 382149415, 379560997, 376970541, 374378061, 371783575, 369187096, 366588640, 363988223, 361385860,
  358781566, 356175354, 353567241, 350957241, 348345369, 345731637, 343116063, 340498658, 337879438, 335260218,
  332640998, 330021778, 327402558, 324783338, 322164118, 319544898, 316925678, 314306458, 311687238, 309068018,
  306448798, 303829578, 301210358, 298591138, 295971918, 293352698, 290733478, 288114258, 285495038, 282875818,
  280256598, 277637378, 275018158, 272398938, 269779718, 267160498, 264541278, 261922058, 259302838, 256683618,
  254064398, 251445178, 248825958, 246206738, 243587518, 240968298, 238349078, 235729858, 233110638, 230491418,
  227872198, 225252978, 222633758, 220014538, 217395318, 214776098, 212156878, 209537658, 206918438, 204299218,
  201679998, 199060778, 196441558, 193822338, 191203118, 188583898, 185964678, 183345458, 180726238, 178107018,
  175487798, 172868578, 170249358, 167630138, 165010918, 162391698, 159772478, 157153258, 154534038, 151914818,
  149295597, 146676376, 144057155, 141437934, 138818713, 136199492, 133580271, 130961050, 128341829, 125722608,
  123103387, 120484166, 117864945, 115245724, 112626503, 110007282, 107388061, 104768840, 102149619, 99530398,
  96911177, 94291956, 91672735, 89053514, 86434293, 83815072, 81195851, 78576630, 75957409, 73338188,
  70718967, 68099746, 65480525, 62861304, 60242083, 57622862, 55003641, 52384420, 49765199, 47145978,
  44526757, 41907536, 39288315, 36669094, 34049873, 31430652, 28811431, 26192210, 23572989, 20953768,
  18334547, 15715326, 13096105, 10476884, 7857663, 5238442, 2619221, 0]

private def u130 : List Nat :=
[0, 355294078, 709868650, 1063723717, 1416859280, 1769275338, 2120971891, 2471948939, 2822206482, 3171744520,
  3520563053, 3868662081, 4216041604, 4562701622, 4908642135, 5253863143, 5598364646, 5942146644, 6285209137, 6627552125,
  6969175609, 7310079588, 7650264062, 7989729031, 8328474495, 8666500454, 9003806908, 9340393857, 9676261301, 10011409240,
  10345837674, 10679546604, 11012536029, 11344805949, 11676356364, 12007187274, 12337298679, 12666690579, 12995362974, 13323315864,
  13650549249, 13977063129, 14302857504, 14627932374, 14952287740, 15275923599, 15598839953, 15921036802, 16242514146, 16563271985,
  16883310319, 17202629148, 17521228471, 17839108289, 18156268602, 18472709410, 18788430713, 19103432510, 19417714802, 19731277589,
  20044120870, 20356244646, 20667648917, 20978333682, 21288298942, 21597544696, 21906070945, 22213877689, 22520964927, 22827332660,
  23132980887, 23437909609, 23742118825, 24045608536, 24348378741, 24650429441, 24951760635, 25252372324, 25552264507, 25851437185,
  26149890357, 26447624024, 26744638185, 27040932841, 27336507991, 27631363636, 27925499775, 28218916409, 28511613538, 28803591161,
  29094849280, 29385387892, 29675206999, 29964306601, 30252686698, 30540347289, 30827288375, 31113509956, 31399012032, 31683794603,
  31967857669, 32251201230, 32533825286, 32815729837, 33096914883, 33377380424, 33657126460, 33936152992, 34214460019, 34492047541,
  34768915559, 35045064072, 35320493081, 35595202585, 35869192585, 36142463080, 36415014071, 36686845557, 36957957539, 37228350017,
  37498022991, 37766976460, 38035210425, 38302724886, 38569519843, 38835595296, 39100951245, 39365587690, 39629504631, 39892702068,
  40155180000, 40416938428, 40677977352, 40938296772, 41197896688, 41456777100, 41714938008, 41972379412, 42229101312, 42485103707,
  42740386598, 42994949986, 43248793869, 43501918247, 43754323121, 44006008490, 44256974355, 44507220715, 44756747570, 45005554921,
  45253642767, 45501011108, 45747659944, 45993589275, 46238799101, 46483289422, 46727060237, 46970111547, 47212443352, 47454055651,
  47694948444, 47935121732, 48174575514, 48413309790, 48651324560, 48888619824, 49125195581, 49361051832, 49596188576, 49830605814,
  50064303545, 50297281770, 50529540488, 50761079699, 50991899403, 51221999600, 51451380290, 51680041473, 51907983148, 52135205316,
  52361707977, 52587491130, 52812554776, 53036898914, 53260523545, 53483428668, 53705614284, 53927080392, 54147826993, 54367854086,
  54587161672, 54805749750, 55023618321, 55240767385, 55457196941, 55672906990, 55887897532, 56102168567, 56315720095, 56528552117,
  56740664632, 56952057640, 57162731142, 57372685138, 57581919628, 57790434612, 57998230090, 58205306063, 58411662531, 58617299494,
  58822216952, 59026414905, 59229893354, 59432652299, 59634691740, 59836011678, 60036612113, 60236493045, 60435654474, 60634096400,
  60831818824, 61028821746, 61225105167, 61420669086, 61615513504, 61809638421, 62003043837, 62195729753, 62387696169, 62578943085,
  62769470501, 62959278417, 63148366833, 63336735750, 63524385167, 63711315085, 63897525504, 64083016424, 64267787845, 64451839767,
  64635172190, 64817785114, 64999678538, 65180852463, 65361306889, 65541041815, 65720057242, 65898353169, 66075929596, 66252786523,
  66428923949, 66604341875, 66779040300, 66953019223, 67126278645, 67298818565, 67470638982, 67641739896, 67812121307, 67981783215,
  68150725618, 68318948517, 68486451911, 68653235799, 68819300181, 68984645057, 69149270426, 69313176287, 69476362640, 69638829484,
  69800576819, 69961604644, 70121912959, 70281501764, 70440371056, 70598520836, 70755951104, 70912661858, 71068653099, 71223924826,
  71378477038, 71532309735, 71685422916, 71837816581, 71989490730, 72140445362, 72290680477, 72440196075, 72588992155, 72737068717,
  72884425761, 73031063286, 73176981293, 73322179781, 73466658750, 73610418200, 73753458132, 73895778545, 74037379439, 74178260815,
  74318422672, 74457865011, 74596587833, 74734591137, 74871874924, 75008439195, 75144283950, 75279409190, 75413814915, 75547501126,
  75680467824, 75812715009, 75944242683, 76075050846, 76205139499, 76334508644, 76463158281, 76591088412, 76718299038, 76844790160,
  76970561779, 77095613896, 77219946513, 77343559632, 77466453254, 77588627380, 77710082012, 77830817151, 77950832799, 78070128957,
  78188705627, 78306562810, 78423700508, 78540118723, 78655817456, 78770796708, 78885056481, 78998596777, 79111417596, 79223518940,
  79334900811, 79445563209, 79555506135, 79664729590, 79773233576, 79881018092, 79988083139, 80094428718, 80200054829, 80304961471,
  80409148645, 80512616351, 80615364588, 80717393355, 80818702652, 80919292477, 81019162830, 81118313709, 81216745113, 81314457040,
  81411449489, 81507722457, 81603275943, 81698109944, 81792224458, 81885619483, 81978295016, 82070251055, 82161487596, 82252004637,
  82341802175, 82430880207, 82519238730, 82606877740, 82693797235, 82779997211, 82865477665, 82950238594, 83034279994, 83117601862,
  83200204195, 83282086990, 83363250243, 83443693951, 83523418111, 83602422720, 83680707775, 83758273273, 83835119212, 83911245588,
  83986652400, 84061339644, 84135307319, 84208555422, 84281083951, 84352892905, 84423982282, 84494352080, 84564002299, 84632932937,
  84701143994, 84768635468, 84835407360, 84901459670, 84966792397, 85031405542, 85095299106, 85158473090, 85220927494, 85282662321,
  85343677572, 85403973249, 85463549354, 85522405890, 85580542859, 85637960265, 85694658111, 85750636401, 85805895138, 85860434327,
  85914253973, 85967354080, 86019734653, 86071395698, 86122337220, 86172559225, 86222061719, 86270844708, 86318908199, 86366252198,
  86412876712, 86458781749, 86503967315, 86548433418, 86592180066, 86635207267, 86677515028, 86719103357, 86759972262, 86800121751,
  86839551833, 86878262515, 86916253806, 86953525713, 86990078245, 87025911409, 87061025213, 87095419665, 87129094772, 87162050541,
  87194286979, 87225804092, 87256601887, 87286680370, 87316039546, 87344679420, 87372599996, 87399801278, 87426283270, 87452045973,
  87477089390, 87501413521, 87525018366, 87547903924, 87570070193, 87591517170, 87612244850, 87632253228, 87651542296, 87670112046,
  87687962468, 87705093549, 87721505276, 87737197634, 87752170606, 87766424175, 87779958323, 87792773029, 87804868274, 87816244036,
  87826900294, 87836837027, 87846054212, 87854551827, 87862329849, 87869388256, 87875727025, 87881346134, 87886245562, 87890425286,
  87893885286, 87896625541, 87898646031, 87899946737, 87900527640, 87900388722, 87899529967, 87897951358, 87895652880, 87892634520,
  87888896264, 87884438100, 87879260018, 87873362008, 87866744062, 87859406173, 87851348336, 87842570545, 87833072798, 87822855093,
  87811917430, 87800259810, 87787882235, 87774784710, 87760967240, 87746429832, 87731172495, 87715195239, 87698498075, 87681081017,
  87662944080, 87644087280, 87624510634, 87604214161, 87583197882, 87561461819, 87539005995, 87515830435, 87491935164, 87467320210,
  87441985601, 87415931366, 87389157536, 87361664142, 87333451217, 87304518795, 87274866910, 87244495597, 87213404892, 87181594832,
  87149065455, 87115816799, 87081848902, 87047161804, 87011755544, 86975630161, 86938785696, 86901222188, 86862939677, 86823938203,
  86784217805, 86743778523, 86702620396, 86660743462, 86618147759, 86574833325, 86530800195, 86486048404, 86440577987, 86394388977,
  86347481405, 86299855301, 86251510694, 86202447609, 86152666072, 86102166105, 86050947728, 85999010959, 85946355813, 85892982302,
  85838890435, 85784080218, 85728551654, 85672304742, 85615339476, 85557655848, 85499253845, 85440133449, 85380294637, 85319737381,
  85258461648, 85196467400, 85133754592, 85070323172, 85006173083, 84941304260, 84875716631, 84809410116, 84742384626, 84674640065,
  84606176326, 84536993293, 84467090840, 84396468830, 84325127114, 84253065531, 84180283906, 84106782050, 84032559759, 83957616813,
  83881952973, 83805568020, 83728461751, 83650633982, 83572084544, 83492813285, 83412820068, 83332104777, 83250667307, 83168507567,
  83085625481, 83002020987, 82917694036, 82832644593, 82746872636, 82660378155, 82573161152, 82485221640, 82396559645, 82307175202,
  82217068359, 82126239172, 82034687707, 81942414041, 81849418258, 81755700452, 81661260725, 81566099187, 81470215955, 81373611154,
  81276284916, 81178237380, 81079468690, 80979978996, 80879768454, 80778837226, 80677185477, 80574813377, 80471721099, 80367908823,
  80263376730, 80158125009, 80052153863, 79945463495, 79838054109, 79729925911, 79621079107, 79511513903, 79401230506, 79290229120,
  79178509955, 79066073219, 78952919118, 78839047855, 78724459632, 78609154645, 78493133090, 78376395158, 78258941036, 78140770907,
  78021884949, 77902283336, 77781966236, 77660933811, 77539186218, 77416723606, 77293546121, 77169653902, 77045047080, 76919725778,
  76793690109, 76666940177, 76539476078, 76411297897, 76282405708, 76152799573, 76022479544, 75891445662, 75759697954, 75627236434,
  75494061102, 75360171947, 75225568944, 75090252049, 74954221205, 74817476338, 74680017355, 74541844149, 74402956591, 74263354537,
  74123037820, 73982006254, 73840259633, 73697797727, 73554620284, 73410727029, 73266117662, 73120791857, 72974749262, 72827989498,
  72680512156, 72532316798, 72383402957, 72233770132, 72083417790, 71932345361, 71780552239, 71628037779, 71474801296, 71320842064,
  71166159312, 71010752222, 70854619929, 70697761516, 70540176013, 70381862390, 70222819559, 70063046366, 69902541588, 69741303929,
  69579332015, 69416624387, 69253179493, 69088995682, 68924071193, 68758404145, 68591992521, 68424834151, 68256926692, 68088267588,
  67918858962, 67748702982, 67577801696, 67406156991, 67233770799, 67060645016, 66886782221, 66712183633, 66536851077, 66360786343,
  66183991184, 66006467313, 65828216409, 65649240111, 65469540022, 65289117662, 65107974558, 64926112201, 64743532044, 64560235501,
  64376223949, 64191498678, 64006060990, 63819912147, 63633053374, 63445485856, 63257210690, 63068228984, 62878541807, 62688150189,
  62497055120, 62305257551, 62112758392, 61919558514, 61725658694, 61531059721, 61335762343, 61139767268, 60943075162, 60745686649,
  60547602986, 60348825946, 60149355893, 59949193263, 59748338333, 59546791335, 59344552574, 59141622191, 58938000281, 58733687624,
  58528684216, 58322990005, 58116604891, 57909528726, 57701761312, 57493302401, 57284151827, 57074309239, 56863774233, 56652546354,
  56440625229, 56228010292, 56014700922, 55800696583, 55585996538, 55370600432, 55154507555, 54937716983, 54720227731, 54502038749,
  54283148923, 54063557232, 53843262427, 53622263187, 53400558122, 53178145769, 52955024762, 52731193485, 52506650242, 52281393257,
  52055420936, 51828731471, 51601322566, 51373192255, 51144338383, 50914758526, 50684450477, 50453411585, 50221639490, 49989131279,
  49755884223, 49521895395, 49287161728, 49051680058, 48815447057, 48578459228, 48340712955, 48102204467, 47862929836, 47622884979,
  47382065598, 47140467395, 46898085681, 46654915558, 46410951908, 46166189376, 45920622355, 45674244976, 45427051079, 45179034202,
  44930187554, 44680504077, 44429976215, 44178595993, 43926354984, 43673244259, 43419254337, 43164375130, 42908595870, 42651905059,
  42394290279, 42135738123, 41876234041, 41615762137, 41354304924, 41091842961, 40828354404, 40563814342, 40298193078, 40032096166,
  39765531527, 39498485784, 39230939952, 38962901972, 38694368963, 38425431621, 38155915645, 37885901322, 37615385639, 37344365544,
  37072837941, 36800799693, 36528247617, 36255178488, 35981583130, 35707464131, 35432818122, 35157641687, 34881931358, 34605683616,
  34328888698, 34051549177, 33773661372, 33495221557, 33216225923, 32936664149, 32656538794, 32375845894, 32094581394, 31812741185,
  31530321091, 31247316870, 30963724205, 30679531783, 30394742076, 30109350546, 29823352574, 29536743460, 29249518423, 28961760369,
  28673537676, 28384669006, 28095163971, 27805002292, 27514178468, 27222702287, 26930552661, 26637723797, 26344304811, 26050194511,
  25755386716, 25459875150, 25163653375, 24866714836, 24569052856, 24270677732, 23971565301, 23671708442, 23371099839, 23069750047,
  22767633385, 22464742064, 22161086792, 21856640631, 21551452773, 21245476361, 20938683138, 20631064099, 20322609966, 20013311243,
  19703179040, 19392182446, 19080311179, 18767554699, 18453902125, 18139364769, 17823908617, 17507521812, 17190192166, 16871941421,
  16552740427, 16232523801, 15911332091, 15589138825, 15265906888, 14941662139, 14616344418, 14289989149, 13962521937, 13633963982,
  13304286494, 12973468649, 12641494537, 12308339885, 11973979216, 11638393632, 11301559499, 10963452318, 10624048364, 10283315326,
  9941249168, 9597794559, 9252919670, 8906590943, 8558772644, 8209426578, 7858512965, 7505988250, 7151807008, 6795919900,
  6438285480, 6078831884, 5717497314, 5354214741, 4988910643, 4621504331, 4251907380, 3880021228, 3505740315, 3128933546,
  2749459956, 2367157443, 1981836421, 1593274369, 1201199627, 805280417, 405096272, 0]

private def c170_m0 : List Nat :=
[0, 303488550, 606370544, 908645905, 1210314557, 1511376423, 1811831427, 2111679493, 2410920546, 2709554510,
  3007581309, 3305000868, 3601813113, 3898017968, 4193615359, 4488605212, 4782987452, 5076762005, 5369928797, 5662487755,
  5954438804, 6245781872, 6536516886, 6826643772, 7116162458, 7405072871, 7693374939, 7981068590, 8268153751, 8554630351,
  8840498319, 9125757582, 9410408070, 9694449712, 9977882437, 10260706174, 10542920853, 10824526403, 11105522755, 11385909839,
  11665687585, 11944855924, 12223414787, 12501364104, 12778703807, 13055433827, 13331554096, 13607064546, 13881965109, 14156255717,
  14429936303, 14703006799, 14975467139, 15247317255, 15518557081, 15789186550, 16059205596, 16328614154, 16597412157, 16865599540,
  17133176238, 17400142185, 17666497317, 17932241569, 18197374877, 18461897177, 18725808405, 18989108497, 19251797389, 19513875019,
  19775341323, 20036196239, 20296439704, 20556071656, 20815092033, 21073500773, 21331297815, 21588483097, 21845056559, 22101018139,
  22356367777, 22611105413, 22865230987, 23118744439, 23371645709, 23623934739, 23875611469, 24126675840, 24377127794, 24626967273,
  24876194218, 25124808572, 25372810278, 25620199278, 25866975515, 26113138933, 26358689475, 26603627085, 26847951707, 27091663286,
  27334761766, 27577247092, 27819119209, 28060378063, 28301023599, 28541055763, 28780474502, 29019279761, 29257471488, 29495049630,
  29732014133, 29968364946, 30204102016, 30439225291, 30673734720, 30907630251, 31140911833, 31373579414, 31605632945, 31837072375,
  32067897654, 32298108731, 32527705558, 32756688085, 32985056262, 33212810041, 33439949374, 33666474211, 33892384505, 34117680208,
  34342361272, 34566427650, 34789879294, 35012716158, 35234938195, 35456545358, 35677537601, 35897914878, 36117677143, 36336824350,
  36555356454, 36773273410, 36990575172, 37207261696, 37423332937, 37638788850, 37853629392, 38067854518, 38281464184, 38494458346,
  38706836960, 38918599984, 39129747373, 39340279085, 39550195077, 39759495306, 39968179729, 40176248304, 40383700988, 40590537740,
  40796758517, 41002363277, 41207351979, 41411724582, 41615481044, 41818621324, 42021145381, 42223053174, 42424344662, 42625019806,
  42825078565, 43024520898, 43223346766, 43421556129, 43619148948, 43816125184, 44012484797, 44208227748, 44403353999, 44597863511,
  44791756246, 44985032166, 45177691234, 45369733411, 45561158660, 45751966944, 45942158226, 46131732470, 46320689639, 46509029697,
  46696752607, 46883858335, 47070346844, 47256218100, 47441472068, 47626108713, 47810128001, 47993529898, 48176314370, 48358481384,
  48540030906, 48720962904, 48901277345, 49080974196, 49260053426, 49438515003, 49616358896, 49793585074, 49970193506, 50146184162,
  50321557011, 50496312024, 50670449172, 50843968426, 51016869757, 51189153137, 51360818537, 51531865931, 51702295291, 51872106590,
  52041299801, 52209874899, 52377831857, 52545170650, 52711891254, 52877993643, 53043477793, 53208343681, 53372591282, 53536220574,
  53699231534, 53861624140, 54023398369, 54184554200, 54345091612, 54505010584, 54664311096, 54822993127, 54981056658, 55138501670,
  55295328144, 55451536062, 55607125405, 55762096156, 55916448298, 56070181813, 56223296685, 56375792899, 56527670438, 56678929287,
  56829569431, 56979590856, 57128993547, 57277777491, 57425942674, 57573489083, 57720416705, 57866725528, 58012415540, 58157486729,
  58301939084, 58445772594, 58588987248, 58731583036, 58873559947, 59014917973, 59155657103, 59295777329, 59435278642, 59574161033,
  59712424494, 59850069017, 59987094594, 60123501218, 60259288881, 60394457576, 60529007297, 60662938037, 60796249789, 60928942547,
  61061016305, 61192471057, 61323306798, 61453523521, 61583121221, 61712099893, 61840459531, 61968200129, 62095321683, 62221824187,
  62347707636, 62472972024, 62597617346, 62721643597, 62845050771, 62967838863, 63090007866, 63211557775, 63332488584, 63452800287,
  63572492877, 63691566348, 63810020692, 63927855902, 64045071970, 64161668888, 64277646648, 64393005240, 64507744655, 64621864883,
  64735365913, 64848247733, 64960510332, 65072153697, 65183177815, 65293582673, 65403368257, 65512534552, 65621081545, 65729009220,
  65836317564, 65943006561, 66049076197, 66154526457, 66259357326, 66363568789, 66467160832, 66570133440, 66672486599, 66774220295,
  66875334514, 66975829243, 67075704469, 67174960179, 67273596361, 67371613003, 67469010094, 67565787622, 67661945578, 67757483951,
  67852402733, 67946701915, 68040381488, 68133441446, 68225881782, 68317702490, 68408903565, 68499485002, 68589446798, 68678788950,
  68767511456, 68855614314, 68943097524, 69029961086, 69116205001, 69201829272, 69286833901, 69371218893, 69454984252, 69538129983,
  69620656093, 69702562590, 69783849482, 69864516778, 69944564488, 70023992624, 70102801198, 70180990223, 70258559712, 70335509681,
  70411840146, 70487551123, 70562642631, 70637114688, 70710967313, 70784200528, 70856814354, 70928808813, 71000183928, 71070939724,
  71141076226, 71210593460, 71279491453, 71347770233, 71415429828, 71482470268, 71548891583, 71614693804, 71679876964, 71744441095,
  71808386230, 71871712404, 71934419652, 71996508010, 72057977514, 72118828201, 72179060110, 72238673279, 72297667747, 72356043555,
  72413800743, 72470939352, 72527459424, 72583361001, 72638644125, 72693308840, 72747355190, 72800783219, 72853592971, 72905784491,
  72957357824, 73008313015, 73058650110, 73108369155, 73157470195, 73205953277, 73253818447, 73301065750, 73347695233, 73393706942,
  73439100923, 73483877222, 73528035884, 73571576955, 73614500480, 73656806504, 73698495071, 73739566225, 73780020010, 73819856468,
  73859075642, 73897677573, 73935662302, 73973029870, 74009780315, 74045913676, 74081429991, 74116329295, 74150611624, 74184277011,
  74217325490, 74249757091, 74281571845, 74312769780, 74343350923, 74373315298, 74402662929, 74431393838, 74459508044, 74487005565,
  74513886416, 74540150610, 74565798158, 74590829068, 74615243346, 74639040995, 74662222015, 74684786403, 74706734154, 74728065258,
  74748779703, 74768877473, 74788358548, 74807222905, 74825470516, 74843101349, 74860115369, 74876512535, 74892292801, 74907456116,
  74922002425, 74935931666, 74949243772, 74961938670, 74974016280, 74985476514, 74996319279, 75006544473, 75016151986, 75025141699,
  75033513483, 75041267220, 75048402800, 75054920124, 75060819107, 75066099670, 75070761745, 75074805271, 75078230195, 75081036472,
  75083224065, 75084792946, 75085743092, 75086074490, 75085787133, 75084881020, 75083356159, 75081212563, 75078450253, 75075069255,
  75071069602, 75066451334, 75061214495, 75055359136, 75048885313, 75041793089, 75034082532, 75025753717, 75016806722, 75007241631,
  74997058533, 74986257521, 74974838692, 74962802149, 74950147998, 74936876349, 74922987316, 74908481018, 74893357576, 74877617116,
  74861259766, 74844285658, 74826694929, 74808487716, 74789664162, 74770224409, 74750168605, 74729496901, 74708209448, 74686306400,
  74663787913, 74640654145, 74616905255, 74592541405, 74567562758, 74541969478, 74515761731, 74488939684, 74461503504, 74433453360,
  74404789422, 74375511860, 74345620844, 74315116545, 74283999134, 74252268782, 74219925660, 74186969939, 74153401790, 74119221382,
  74084428884, 74049024465, 74013008293, 73976380534, 73939141354, 73901290917, 73862829385, 73823756919, 73784073678, 73743779819,
  73702875498, 73661360871, 73619236096, 73576501330, 73533156726, 73489202434, 73444638601, 73399465369, 73353682878, 73307291262,
  73260290656, 73212681190, 73164462989, 73115636173, 73066200857, 73016157152, 72965505162, 72914244988, 72862376724, 72809900459,
  72756816275, 72703124249, 72648824452, 72593916948, 72538401794, 72482279041, 72425548734, 72368210912, 72310265606, 72251712839,
  72192552626, 72132784973, 72072409878, 72011427331, 71949837312, 71887639793, 71824834734, 71761422088, 71697401797, 71632773792,
  71567537993, 71501694312, 71435242648, 71368182888, 71300514907, 71232238568, 71163353722, 71093860206, 71023757844, 70953046446,
  70881725808, 70809795711, 70737255920, 70664106187, 70590346245, 70515975813, 70440994590, 70365402260, 70289198486, 70212382914,
  70134955169, 70056914856, 69978261560, 69898994844, 69819114248, 69738619288, 69657509456, 69575784217, 69493443010, 69410485247,
  69326910310, 69242717550, 69157906287, 69072475807, 68986425362, 68899754164, 68812461389, 68724546169, 68636007592, 68546844699,
  68457056482, 68366641878, 68275599766, 68183928961, 68091628209, 67998696182, 67905131465, 67810932549, 67716097816, 67620625517,
  67524517122, 67427774080, 67330398185, 67232391381, 67133755044, 67034490533, 66934599161, 66834082249, 66732941100, 66631176996,
  66528791202, 66425784938, 66322159431, 66217915890, 66113055504, 66007579445, 65901488838, 65794784762, 65687468333, 65579540702,
  65471002890, 65361855874, 65252100721, 65141738452, 65030770097, 64919196806, 64807019514, 64694239108, 64580856483, 64466872574,
  64352288238, 64237104312, 64121321615, 64004940946, 63887963084, 63770388819, 63652218921, 63533454111, 63414095088, 63294142564,
  63173597230, 63052459820, 62930730984, 62808411258, 62685501221, 62562001431, 62437912977, 62313235915, 62187970775, 62062118064,
  61935678270, 61808651859, 61681039275, 61552840941, 61424057260, 61294688577, 61164735251, 61034197619, 60903075995, 60771370671,
  60639081918, 60506209946, 60372754981, 60238717224, 60104096854, 59968894025, 59833108832, 59696741382, 59559791760, 59422260025,
  59284146212, 59145450332, 59006172370, 58866312286, 58725869973, 58584845340, 58443238270, 58301048619, 58158276216, 58014920863,
  57870982851, 57726462871, 57581360544, 57435675549, 57289407448, 57142555773, 56995120117, 56847099950, 56698494712, 56549304370,
  56399528295, 56249165828, 56098216274, 55946678906, 55794552962, 55641837646, 55488532225, 55334635831, 55180147557, 55025066459,
  54869391661, 54713122140, 54556256834, 54398794751, 54240734744, 54082075964, 53922817290, 53762957442, 53602495095, 53441428876,
  53279757365, 53117479216, 52954592908, 52791096868, 52626989472, 52462269039, 52296933967, 52130982462, 51964412670, 51797222677,
  51629410708, 51460974826, 51291912722, 51122222339, 50951901475, 50780947723, 50609358842, 50437132251, 50264265592, 50090756083,
  49916601082, 49741797794, 49566343318, 49390234676, 49213468765, 49036042349, 48857952100, 48679194571, 48499766190, 48319663268,
  48138881945, 47957418361, 47775268352, 47592427592, 47408891582, 47224655639, 47039714882, 46854064225, 46667698355, 46480611722,
  46292798518, 46104252725, 45914967936, 45724937417, 45534154080, 45342610443, 45150298594, 44957210144, 44763336173, 44568667189,
  44373192983, 44176902572, 43979784081, 43781824583, 43583009910, 43383324366, 43182750375, 42981267948, 42778853030, 42576050311,
  42372858051, 42169336089, 41965511670, 41761290374, 41556670398, 41351645653, 41146218565, 40940387274, 40734149899, 40527504540,
  40320444890, 40112973400, 39905088110, 39696787037, 39488068180, 39278924994, 39069350848, 38859352786, 38648937934, 38438085680,
  38226789166, 38015064940, 37802906109, 37590315213, 37377313942, 37163866520, 36949965803, 36735614282, 36520819386, 36305568909,
  36089860421, 35873691453, 35657059528, 35439962127, 35222401803, 35004376008, 34785876988, 34566902087, 34347453893, 34127529717,
  33907137480, 33686263799, 33464889688, 33243023085, 33020661107, 32797894446, 32574548799, 32350704449, 32126358382, 31901507541,
  31676148829, 31450279104, 31223895181, 30996993830, 30769565874, 30541613896, 30313134525, 30084124340, 29854579871, 29624497594,
  29393867744, 29162692889, 28930969344, 28698693380, 28465861185, 28232462432, 27998499677, 27763968951, 27528866195, 27293187296,
  27056928074, 26820084282, 26582651599, 26344618705, 26105988069, 25866755148, 25626915318, 25386463874, 25145396030, 24903794686,
  24661728215, 24419015272, 24175665464, 23931658507, 23686988894, 23441666406, 23195669949, 22948993723, 22701726838, 22453768095,
  22205111306, 21955750188, 21705678296, 21454889067, 21203375815, 20951148831, 20698183943, 20444474022, 20190011743, 19934807652,
  19678836059, 19422089165, 19164577669, 18906274623, 18647229210, 18387394559, 18126742405, 17865263730, 17602949245, 17339789442,
  17075795418, 16810936248, 16545201638, 16278581034, 16011063540, 15742660453, 15473337743, 15203083538, 14931885633, 14659765752,
  14386694726, 14112607154, 13837543564, 13561477462, 13284371713, 13006252152, 12727058596, 12446826444, 12165481274, 11883044260,
  11599486581, 11314787384, 11028930727, 10741892302, 10453646596, 10164174673, 9873452858, 9581456608, 9288162153, 8993537132,
  8697577456, 8400227737, 8101456085, 7801228876, 7499510304, 7196262097, 6891444390, 6585013535, 6276924004, 5967126345,
  5655578986, 5342209924, 5026957201, 4709753610, 4390525425, 4069191720, 3745663794, 3419842761, 3091622669, 2760871947,
  2427449032, 2091191054, 1751907405, 1409374131, 1063317424, 713401923, 359200000, 0]

private def c170_out : List Nat :=
[0, 297614655, 594629611, 891044846, 1186860335, 1482076055, 1776691983, 2070708096, 2364124370, 2656940781,
  2949157307, 3240773924, 3531790610, 3822207341, 4112024094, 4401240846, 4689857574, 4977874256, 5265290868, 5552107388,
  5838323793, 6123940060, 6408956167, 6693372091, 6977187809, 7260403300, 7543018540, 7825033508, 8106448181, 8387262536,
  8667476552, 8947090206, 9226103477, 9504516342, 9782328779, 10059540766, 10336152282, 10612163305, 10887573812, 11162383783,
  11436593195, 11710202027, 11983210258, 12255617866, 12527424829, 12798631126, 13069236736, 13339241638, 13608645811, 13877449233,
  14145651884, 14413253743, 14680254788, 14946654999, 15212454356, 15477652837, 15742250422, 16006247090, 16269642821, 16532437595,
  16794631391, 17056224189, 17317215969, 17577606711, 17837396395, 18096585001, 18355172509, 18613158899, 18870544152, 19127328248,
  19383511168, 19639092892, 19894073401, 20148452675, 20402230696, 20655407444, 20907982901, 21159957047, 21411329864, 21662101333,
  21912271435, 22161840152, 22410807465, 22659173356, 22906937807, 23154100799, 23400662315, 23646622337, 23891980846, 24136737825,
  24380893256, 24624447122, 24867399405, 25109750088, 25351499154, 25592646585, 25833192364, 26073136475, 26312478900, 26551219623,
  26789358627, 27026895895, 27263831411, 27500165159, 27735897122, 27971027284, 28205555629, 28439482141, 28672806805, 28905529604,
  29137650523, 29369169546, 29600086658, 29830401843, 30060115087, 30289226374, 30517735688, 30745643015, 30972948340, 31199651648,
  31425752925, 31651252156, 31876149326, 32100444421, 32324137426, 32547228327, 32769717110, 32991603761, 33212888266, 33433570611,
  33653650781, 33873128763, 34092004544, 34310278109, 34527949445, 34745018538, 34961485375, 35177349942, 35392612226, 35607272213,
  35821329890, 36034785243, 36247638260, 36459888927, 36671537230, 36882583157, 37093026694, 37302867827, 37512106544, 37720742831,
  37928776675, 38136208063, 38343036982, 38549263418, 38754887358, 38959908789, 39164327697, 39368144069, 39571357892, 39773969153,
  39975977838, 40177383934, 40378187428, 40578388306, 40777986555, 40976982162, 41175375113, 41373165395, 41570352995, 41766937899,
  41962920094, 42158299567, 42353076305, 42547250294, 42740821521, 42933789973, 43126155637, 43317918499, 43509078547, 43699635767,
  43889590147, 44078941673, 44267690332, 44455836112, 44643378999, 44830318981, 45016656045, 45202390179, 45387521370, 45572049605,
  45755974872, 45939297159, 46122016453, 46304132742, 46485646014, 46666556257, 46846863459, 47026567609, 47205668694, 47384166703,
  47562061625, 47739353448, 47916042162, 48092127755, 48267610216, 48442489534, 48616765699, 48790438700, 48963508527, 49135975169,
  49307838617, 49479098861, 49649755890, 49819809696, 49989260269, 50158107599, 50326351678, 50493992497, 50661030047, 50827464320,
  50993295307, 51158523000, 51323147391, 51487168473, 51650586238, 51813400678, 51975611787, 52137219557, 52298223982, 52458625055,
  52618422770, 52777617121, 52936208102, 53094195707, 53251579931, 53408360768, 53564538214, 53720112263, 53875082912, 54029450155,
  54183213989, 54336374409, 54488931412, 54640884995, 54792235154, 54942981886, 55093125188, 55242665057, 55391601491, 55539934488,
  55687664046, 55834790162, 55981312836, 56127232065, 56272547849, 56417260186, 56561369076, 56704874518, 56847776512, 56990075057,
  57131770153, 57272861799, 57413349997, 57553234746, 57692516047, 57831193900, 57969268306, 58106739266, 58243606781, 58379870852,
  58515531481, 58650588668, 58785042415, 58918892723, 59052139594, 59184783029, 59316823030, 59448259599, 59579092737, 59709322445,
  59838948726, 59967971581, 60096391011, 60224207019, 60351419605, 60478028771, 60604034518, 60729436848, 60854235761, 60978431259,
  61102023342, 61225012011, 61347397266, 61469179107, 61590357535, 61710932548, 61830904147, 61950272330, 62069037096, 62187198443,
  62304756369, 62421710872, 62538061949, 62653809596, 62768953809, 62883494584, 62997431915, 63110765797, 63223496224, 63335623188,
  63447146681, 63558066694, 63668383218, 63778096243, 63887205758, 63995711751, 64103614211, 64210913125, 64317608480, 64423700263,
  64529188461, 64634073059, 64738354044, 64842031402, 64945105118, 65047575178, 65149441568, 65250704273, 65351363279, 65451418571,
  65550870136, 65649717959, 65747962026, 65845602324, 65942638839, 66039071558, 66134900468, 66230125556, 66324746811, 66418764220,
  66512177772, 66604987457, 66697193263, 66788795181, 66879793202, 66970187316, 67059977515, 67149163791, 67237746137, 67325724546,
  67413099013, 67499869532, 67586036098, 67671598707, 67756557356, 67840912043, 67924662765, 68007809521, 68090352311, 68172291135,
  68253625994, 68334356889, 68414483823, 68494006800, 68572925823, 68651240897, 68728952028, 68806059222, 68882562487, 68958461830,
  69033757260, 69108448787, 69182536420, 69256020171, 69328900052, 69401176075, 69472848254, 69543916602, 69614381135, 69684241868,
  69753498818, 69822152001, 69890201436, 69957647141, 70024489135, 70090727438, 70156362071, 70221393055, 70285820412, 70349644165,
  70412864336, 70475480950, 70537494031, 70598903604, 70659709694, 70719912328, 70779511532, 70838507334, 70896899762, 70954688843,
  71011874607, 71068457083, 71124436300, 71179812288, 71234585078, 71288754700, 71342321186, 71395284566, 71447644872, 71499402136,
  71550556389, 71601107664, 71651055992, 71700401406, 71749143937, 71797283618, 71844820481, 71891754558, 71938085880, 71983814479,
  72028940387, 72073463634, 72117384251, 72160702269, 72203417718, 72245530627, 72287041026, 72327948943, 72368254405, 72407957440,
  72447058074, 72485556333, 72523452242, 72560745824, 72597437103, 72633526100, 72669012836, 72703897330, 72738179601, 72771859666,
  72804937540, 72837413238, 72869286772, 72900558153, 72931227391, 72961294493, 72990759464, 73019622308, 73047883027, 73075541620,
  73102598085, 73129052416, 73154904605, 73180154642, 73204802515, 73228848207, 73252291700, 73275132973, 73297372000, 73319008753,
  73340043201, 73360475308, 73380305035, 73399532339, 73418157173, 73436179486, 73453599222, 73470416320, 73486630715, 73502242336,
  73517251107, 73531656946, 73545459765, 73558659471, 73571255963, 73583249134, 73594638869, 73605425046, 73615607533, 73625186191,
  73634160870, 73642531430, 73650297740, 73657459679, 73664017140, 73669970023, 73675318236, 73680061695, 73684200325, 73687734059,
  73690662836, 73692986604, 73694705317, 73695818938, 73696327435, 73696230784, 73695528968, 73694221976, 73692309804, 73689792453,
  73686669931, 73682942252, 73678609435, 73673671505, 73668128493, 73661980435, 73655227374, 73647869358, 73639906439, 73631338674,
  73622166125, 73612388859, 73602006946, 73591020461, 73579429483, 73567234095, 73554434384, 73541030440, 73527022357, 73512410232,
  73497194166, 73481374263, 73464950631, 73447923379, 73430292621, 73412058472, 73393221049, 73373780475, 73353736873, 73333090367,
  73311841084, 73289989153, 73267534704, 73244477869, 73220818782, 73196557577, 73171694390, 73146229358, 73120162620, 73093494314,
  73066224579, 73038353556, 73009881384, 72980808205, 72951134159, 72920859387, 72889984029, 72858508226, 72826432118, 72793755843,
  72760479541, 72726603349, 72692127404, 72657051842, 72621376797, 72585102403, 72548228791, 72510756090, 72472684429, 72434013934,
  72394744729, 72354876938, 72314410690, 72273346109, 72231683317, 72189422433, 72146563572, 72103106845, 72059052361, 72014400222,
  71969150532, 71923303388, 71876858884, 71829817109, 71782178146, 71733942075, 71685108968, 71635678894, 71585651916, 71535028090,
  71483807468, 71431990094, 71379576007, 71326565240, 71272957818, 71218753761, 71163953082, 71108555787, 71052561876, 70995971340,
  70938784162, 70881000317, 70822619771, 70763642482, 70704068399, 70643897460, 70583129596, 70521764726, 70459802761, 70397243601,
  70334087134, 70270333239, 70205981784, 70141032624, 70075485603, 70009340553, 69942597292, 69875255626, 69807315346, 69738776232,
  69669638047, 69599900541, 69529563449, 69458626489, 69387089364, 69314951761, 69242213348, 69168873776, 69094932678, 69020389668,
  68945244340, 68869496268, 68793145005, 68716190083, 68638631010, 68560467272, 68481698328, 68402323614, 68322342537, 68241754477,
  68160558785, 68078754782, 67996341756, 67913318963, 67829685623, 67745440919, 67660583994, 67575113950, 67489029844, 67402330687,
  67315015440, 67227083009, 67138532242, 67049361924, 66959570771, 66869157423, 66778120435, 66686458268, 66594169275, 66501251675,
  66407706884, 66313536301, 66218741667, 66123324875, 66027287249, 65930630096, 65833354679, 65735462269, 65636954117, 65537831456,
  65438095501, 65337747423, 65236788400, 65135219592, 65033042140, 64930257167, 64826865750, 64722868921, 64618267748, 64513063335,
  64407256656, 64300848642, 64193840313, 64086232645, 63978026621, 63869223347, 63759823712, 63649828558, 63539238735, 63428055134,
  63316278568, 63203909830, 63090949696, 62977398920, 62863258239, 62748528400, 62633210131, 62517304109, 62400810992, 62283731450,
  62166066132, 62047815731, 61928980856, 61809562002, 61689559707, 61568974489, 61447807396, 61326058446, 61203728127, 61080816908,
  60957325237, 60833253541, 60708602226, 60583371676, 60457562256, 60331174272, 60204208046, 60076663876, 59948542040, 59819842793,
  59690566368, 59560712939, 59430282695, 59299275801, 59167692399, 59035532608, 58902796487, 58769484108, 58635595520, 58501130747,
  58366089789, 58230472623, 58094279199, 57957509442, 57820163213, 57682240386, 57543740810, 57404664307, 57265010674, 57124779679,
  56983971581, 56842587038, 56700625639, 56558087030, 56414970741, 56271276272, 56127003184, 55982150916, 55836718876, 55690707001,
  55544114631, 55396941075, 55249185608, 55100847473, 54951925877, 54802419993, 54652329060, 54501652179, 54350388414, 54198536792,
  54046096407, 53893066207, 53739445102, 53585232070, 53430425936, 53275025823, 53119030582, 52962438905, 52805249438, 52647460781,
  52489071487, 52330080181, 52170485316, 52010285292, 51849478458, 51688063107, 51526037609, 51363400143, 51200148830, 51036281730,
  50871797042, 50706692803, 50540966679, 50374616586, 50207640297, 50040035381, 49871799571, 49702930262, 49533425070, 49363281188,
  49192495951, 49021066540, 48848990029, 48676263415, 48502883572, 48328847240, 48154151068, 47978791585, 47802765196, 47626068187,
  47448696677, 47270646782, 47091914316, 46912494930, 46732384103, 46551577129, 46370069105, 46187854923, 46004929247, 45821286506,
  45636920870, 45451826299, 45265996365, 45079424313, 44892103033, 44704025023, 44515182348, 44325566600, 44135168837, 43943979547,
  43751988500, 43559184694, 43365556233, 43171090169, 42975772314, 42779586953, 42582516490, 42384540917, 42185636158, 41986343598,
  41786661497, 41586649694, 41386335434, 41185624297, 40984514480, 40782999894, 40581082965, 40378761833, 40176034617, 39972899417,
  39769349926, 39565388595, 39361013464, 39156222550, 38951013852, 38745380825, 38539316838, 38332828935, 38125924242, 37918582147,
  37710795792, 37502581725, 37293933053, 37084852316, 36875361204, 36665423941, 36455033383, 36244192021, 36032907284, 35821166966,
  35608968637, 35396309828, 35183188062, 34969600820, 34755550655, 34541035019, 34326046158, 34110581416, 33894643381, 33678229364,
  33461347286, 33243983764, 33026119812, 32807763368, 32588911549, 32369655047, 32149819559, 31929485368, 31708649460, 31487308778,
  31265460225, 31043100659, 30820226895, 30596835703, 30372917906, 30148476087, 29923506875, 29698006849, 29471972539, 29245400421,
  29018280730, 28790616034, 28562402648, 28333636843, 28104314807, 27874426213, 27643973617, 27412953050, 27181360453, 26949191713,
  26716442650, 26483109017, 26249186493, 26014663758, 25779543281, 25543820519, 25307490848, 25070549563, 24832991878, 24594900693,
  24356344381, 24117141597, 23877301948, 23636805150, 23395645696, 23153833367, 22911347069, 22668181002, 22424424276, 22179975692,
  21934829062, 21688978103, 21442416370, 21195137300, 20947134207, 20698417382, 20448962653, 20198762891, 19947810771, 19696116839,
  19443655405, 19190418670, 18936417333, 18681624446, 18426089192, 18169764700, 17912622705, 17654654189, 17395849863, 17136200219,
  16875716354, 16614367343, 16352142892, 16089032447, 15825025112, 15560132184, 15294319633, 15027575587, 14759887841, 14491278119,
  14221717252, 13951139839, 13679586408, 13407030465, 13133434875, 12858825473, 12583142076, 12306420083, 12028585072, 11749658217,
  11469610697, 11188421659, 10906075161, 10622546895, 10337811348, 10051849584, 9764637928, 9476151837, 9186367541, 8895252679,
  8602803162, 8308963602, 8013702109, 7716985059, 7418776646, 7119038598, 6817731050, 6514810354, 6210230982, 5903943482,
  5595906282, 5286047379, 4974304815, 4660611383, 4344893357, 4027069812, 3707052045, 3384741171, 3060031238, 2732790675,
  2402877919, 2070130100, 1734356610, 1395333495, 1052786947, 706381605, 355689841, 0]

private def c171_out : List Nat :=
[0, 295631158, 590666095, 885104794, 1178947240, 1472193417, 1764843309, 2056896900, 2348354174, 2639215116,
  2929479710, 3219147940, 3508219790, 3796695245, 4084574290, 4371856908, 4658543084, 4944632803, 5230126049, 5515022806,
  5799323059, 6083026793, 6366133992, 6648644640, 6930558723, 7211876225, 7492597130, 7772721424, 8052249091, 8331180116,
  8609514483, 8887252178, 9164393185, 9440937489, 9716885076, 9992235930, 10266990036, 10541147379, 10814707944, 11087671716,
  11360038681, 11631808823, 11902982128, 12173558581, 12443538167, 12712920872, 12981706681, 13249895579, 13517487552, 13784482585,
  14050880664, 14316681774, 14581885901, 14846493031, 15110503149, 15373916241, 15636732293, 15898951290, 16160573219, 16421598065,
  16682025815, 16941856454, 17201089968, 17459726344, 17717765568, 17975207626, 18232052504, 18488300189, 18743950667, 18999003924,
  19253459947, 19507318723, 19760580238, 20013244479, 20265311433, 20516781086, 20767653426, 21017928439, 21267606112, 21516686433,
  21765169388, 22013054965, 22260343151, 22507033933, 22753127299, 22998623236, 23243521732, 23487822774, 23731526350, 23974632448,
  24217141055, 24459052159, 24700365749, 24941081812, 25181200336, 25420721310, 25659644722, 25897970560, 26135698812, 26372829467,
  26609362513, 26845297939, 27080635733, 27315375885, 27549518383, 27783063215, 28016010371, 28248359840, 28480111611, 28711265672,
  28941822013, 29171780624, 29401141493, 29629904610, 29858069964, 30085637545, 30312607342, 30538979345, 30764753543, 30989929926,
  31214508484, 31438489207, 31661872084, 31884657106, 32106844262, 32328433542, 32549424936, 32769818435, 32989614028, 33208811705,
  33427411457, 33645413273, 33862817144, 34079623060, 34295831011, 34511440987, 34726452979, 34940866976, 35154682969, 35367900948,
  35580520903, 35792542824, 36003966701, 36214792524, 36425020283, 36634649969, 36843681571, 37052115079, 37259950483, 37467187773,
  37673826938, 37879867969, 38085310855, 38290155586, 38494402152, 38698050542, 38901100746, 39103552754, 39305406555, 39506662138,
  39707319493, 39907378610, 40106839477, 40305702085, 40503966422, 40701632478, 40898700243, 41095169706, 41291040856, 41486313682,
  41680988173, 41875064319, 42068542110, 42261421534, 42453702581, 42645385240, 42836469500, 43026955351, 43216842782, 43406131783,
  43594822343, 43782914451, 43970408097, 44157303270, 44343599960, 44529298156, 44714397848, 44898899026, 45082801680, 45266105799,
  45448811374, 45630918394, 45812426849, 45993336730, 46173648026, 46353360728, 46532474826, 46710990311, 46888907174, 47066225405,
  47242944994, 47419065933, 47594588213, 47769511824, 47943836759, 48117563008, 48290690563, 48463219415, 48635149557, 48806480980,
  48977213676, 49147347637, 49316882856, 49485819325, 49654157037, 49821895985, 49989036161, 50155577559, 50321520172, 50486863993,
  50651609016, 50815755235, 50979302644, 51142251237, 51304601008, 51466351952, 51627504063, 51788057336, 51948011767, 52107367350,
  52266124081, 52424281956, 52581840970, 52738801119, 52895162400, 53050924808, 53206088341, 53360652995, 53514618767, 53667985654,
  53820753653, 53972922762, 54124492979, 54275464301, 54425836726, 54575610253, 54724784880, 54873360606, 55021337429, 55168715348,
  55315494362, 55461674471, 55607255674, 55752237970, 55896621359, 56040405841, 56183591416, 56326178084, 56468165846, 56609554701,
  56750344650, 56890535694, 57030127834, 57169121070, 57307515403, 57445310834, 57582507364, 57719104995, 57855103727, 57990503562,
  58125304501, 58259506545, 58393109696, 58526113955, 58658519323, 58790325801, 58921533391, 59052142094, 59182151911, 59311562844,
  59440374893, 59568588059, 59696202343, 59823217746, 59949634268, 60075451910, 60200670671, 60325290552, 60449311553, 60572733672,
  60695556910, 60817781265, 60939406736, 61060433321, 61180861018, 61300689824, 61419919737, 61538550754, 61656582871, 61774016083,
  61890850386, 62007085774, 62122722241, 62237759781, 62352198387, 62466038050, 62579278761, 62691920511, 62803963290, 62915407086,
  63026251888, 63136497683, 63246144458, 63355192200, 63463640895, 63571490529, 63678741087, 63785392555, 63891444917, 63996898159,
  64101752265, 64206007219, 64309663006, 64412719610, 64515177016, 64617035208, 64718294171, 64818953890, 64919014349, 65018475533,
  65117337428, 65215600019, 65313263292, 65410327233, 65506791828, 65602657064, 65697922928, 65792589408, 65886656492, 65980124168,
  66072992425, 66165261253, 66256930641, 66348000581, 66438471063, 66528342078, 66617613620, 66706285680, 66794358253, 66881831332,
  66968704913, 67054978990, 67140653560, 67225728620, 67310204167, 67394080199, 67477356715, 67560033715, 67642111200, 67723589170,
  67804467627, 67884746574, 67964426014, 68043505952, 68121986392, 68199867340, 68277148802, 68353830785, 68429913297, 68505396347,
  68580279944, 68654564099, 68728248822, 68801334125, 68873820020, 68945706520, 69016993639, 69087681392, 69157769793, 69227258859,
  69296148606, 69364439051, 69432130212, 69499222108, 69565714758, 69631608182, 69696902400, 69761597433, 69825693303, 69889190032,
  69952087642, 70014386157, 70076085601, 70137185998, 70197687373, 70257589751, 70316893158, 70375597621, 70433703166, 70491209820,
  70548117611, 70604426566, 70660136713, 70715248081, 70769760698, 70823674592, 70876989793, 70929706330, 70981824232, 71033343528,
  71084264247, 71134586418, 71184310071, 71233435235, 71281961939, 71329890211, 71377220080, 71423951575, 71470084723, 71515619552,
  71560556090, 71604894363, 71648634398, 71691776221, 71734319857, 71776265331, 71817612667, 71858361888, 71898513016, 71938066073,
  71977021079, 72015378054, 72053137017, 72090297985, 72126860974, 72162826000, 72198193076, 72232962214, 72267133426, 72300706720,
  72333682104, 72366059585, 72397839166, 72429020850, 72459604636, 72489590524, 72518978509, 72547768585, 72575960744, 72603554975,
  72630551265, 72656949597, 72682749952, 72707952309, 72732556643, 72756562925, 72779971125, 72802781208, 72824993135, 72846606864,
  72867622349, 72888039540, 72907858383, 72927078819, 72945700785, 72963724212, 72981149027, 72997975151, 73014202500, 73029830984,
  73044860506, 73059290964, 73073122248, 73086354241, 73098986818, 73111019846, 73122453183, 73133286678, 73143520190, 73153153584,
  73162186737, 73170619534, 73178451874, 73185683662, 73192314812, 73198345245, 73203774891, 73208603687, 73212831577, 73216458513,
  73219484452, 73221909361, 73223733211, 73224955982, 73225577658, 73225598232, 73225017700, 73223836067, 73222053342, 73219669541,
  73216684684, 73213098797, 73208911912, 73204124066, 73198735302, 73192745667, 73186155215, 73178964002, 73171172089, 73162779543,
  73153786433, 73144192834, 73133998823, 73123204482, 73111809896, 73099815153, 73087220346, 73074025571, 73060230925, 73045836511,
  73030842433, 73015248799, 72999055719, 72982263306, 72964871673, 72946880941, 72928291229, 72909102658, 72889315351, 72868929433,
  72847945030, 72826362271, 72804181285, 72781402202, 72758025154, 72734050274, 72709477695, 72684307551, 72658539977, 72632175109,
  72605213081, 72577654030, 72549498090, 72520745398, 72491396089, 72461450297, 72430908157, 72399769803, 72368035368, 72335704984,
  72302778782, 72269256892, 72235139443, 72200426562, 72165118375, 72129215005, 72092716574, 72055623203, 72017935009, 71979652110,
  71940774629, 71901302683, 71861236389, 71820575858, 71779321199, 71737472517, 71695029913, 71651993484, 71608363327, 71564139533,
  71519322189, 71473911377, 71427907174, 71381309653, 71334118880, 71286334917, 71237957820, 71188987639, 71139424419, 71089268198,
  71038519009, 70987176877, 70935241822, 70882713856, 70829592987, 70775879215, 70721572532, 70666672924, 70611180367, 70555094829,
  70498416271, 70441144645, 70383279893, 70324821948, 70265770733, 70206126164, 70145888144, 70085056567, 70023631317, 69961612266,
  69898999278, 69835792201, 69771990875, 69707595125, 69642604765, 69577019595, 69510839402, 69444063961, 69376693030, 69308726355,
  69240163665, 69171004675, 69101249083, 69030896572, 68959946806, 68888399433, 68816254082, 68743510363, 68670167867, 68596226165,
  68521684808, 68446543324, 68370801219, 68294457976, 68217513053, 68139965883, 68061815872, 67983062399, 67903704814, 67823742436,
  67743174554, 67662000424, 67580219265, 67497830261, 67414832556, 67331225254, 67247007413, 67162178047, 67076736119, 66990680539,
  66904010159, 66816723768, 66728820088, 66640297765, 66551155361, 66461391345, 66371004078, 66279991791, 66188355881, 66096097727,
  66003218690, 65909720473, 65815604928, 65720873344, 65625526992, 65529567101, 65432994905, 65335811621, 65238018449, 65139616569,
  65040607117, 64940991239, 64840770061, 64739944691, 64638516220, 64536485692, 64433854109, 64330622506, 64226791955, 64122363400,
  64017337741, 63911715968, 63805499026, 63698687869, 63591283571, 63483286992, 63374698945, 63265520253, 63155751777, 63045394301,
  62934448592, 62822915397, 62710795444, 62598089442, 62484798111, 62370922152, 62256462217, 62141418938, 62025792958, 61909584902,
  61792795436, 61675425145, 61557474499, 61438944012, 61319834177, 61200146016, 61079879526, 60959035172, 60837613399, 60715614632,
  60593039275, 60469887712, 60346160306, 60221857398, 60096979274, 59971526233, 59845498553, 59718896491, 59591720281, 59463970136,
  59335646209, 59206748669, 59077277662, 58947233311, 58816615716, 58685424916, 58553660965, 58421323893, 58288413706, 58154930387,
  58020873894, 57886244160, 57751041094, 57615264538, 57478914351, 57341990365, 57204492386, 57066420195, 56927773544, 56788552674,
  56648758222, 56508389762, 56367446926, 56225929230, 56083836161, 55941167266, 55797921970, 55654099670, 55509700285, 55364723144,
  55219167544, 55073032748, 54926317988, 54779022459, 54631145325, 54482685812, 54333643011, 54184015976, 54033803724, 53883005339,
  53731619760, 53579645888, 53427082691, 53273928987, 53120183887, 52965846235, 52810914715, 52655387967, 52499264584, 52342543111,
  52185222168, 52027300201, 51868775605, 51709646723, 51549911844, 51389569333, 51228617365, 51067054057, 50904877465, 50742085785,
  50578677051, 50414648926, 50249999326, 50084726022, 49918826581, 49752298737, 49585139883, 49417347636, 49248919192, 49079851885,
  48910142898, 48739789308, 48568788116, 48397136198, 48224830300, 48051867075, 47878243058, 47703954660, 47528998174, 47353369727,
  47177065443, 47000081145, 46822412495, 46644054983, 46465003915, 46285254403, 46104801352, 45923639443, 45741763122, 45559166577,
  45375843789, 45191788351, 45006993531, 44821452246, 44635157020, 44448099950, 44260272659, 44071666242, 43882271225, 43692077421,
  43501073874, 43309248740, 43116589130, 42923080921, 42728708470, 42533454265, 42337298395, 42140216905, 41942749346, 41744893986,
  41546649085, 41348074482, 41149197422, 40949923485, 40750250868, 40550173482, 40349693753, 40148809821, 39947519805, 39745821806,
  39543709515, 39341185384, 39138247453, 38934893739, 38731122241, 38526926414, 38322299627, 38117248924, 37911781431, 37705876536,
  37499527381, 37292750514, 37085539042, 36877895505, 36669841593, 36461341530, 36252388172, 36042984011, 35833136474, 35622833356,
  35412072227, 35200850618, 34989166053, 34777016011, 34564403046, 34351324610, 34137772949, 33923745407, 33709244572, 33494267755,
  33278822877, 33062896555, 32846469803, 32629550559, 32412135940, 32194316638, 31975918350, 31757021359, 31537622651, 31317719169,
  31097307816, 30876385450, 30654948886, 30432994895, 30210514298, 29987509679, 29763977667, 29539914842, 29315317732, 29090182814,
  28864500323, 28638272827, 28411496641, 28184168036, 27956283200, 27727831806, 27498816410, 27269233043, 27039077646, 26808346106,
  26577034243, 26345137810, 26112652486, 25879566951, 25645883674, 25411598112, 25176705642, 24941201558, 24705081073, 24468427088,
  24231307976, 23993542392, 23755139944, 23516080346, 23276358092, 23035982963, 22794933865, 22553204998, 22310885472, 22067874088,
  21824164658, 21579750899, 21334626366, 21088784496, 20842218603, 20594938978, 20346921449, 20098158887, 19848643967, 19598387235,
  19347363002, 19095563468, 18842999331, 18589643644, 18335545590, 18080658298, 17824953503, 17568422187, 17311055061, 17052842617,
  16793795952, 16533884141, 16273096890, 16011423645, 15748853510, 15485397782, 15221022431, 14955715585, 14689465039, 14422292517,
  14154168850, 13885028637, 13614912406, 13343793663, 13071635273, 12798463072, 12524216875, 12248932082, 11972534271, 11695044616,
  11416434296, 11136682458, 10855773160, 10573682094, 10290383747, 10005859183, 9720084727, 9433035836, 9144688740, 8855011078,
  8563998761, 8271596401, 7977772108, 7682492258, 7385721045, 7087420197, 6787549849, 6486066353, 6182924181, 5878073881,
  5571473881, 5263052178, 4952746814, 4640490583, 4326209757, 4009823412, 3691242845, 3370369171, 3047096438, 2721293075,
  2392817519, 2061506900, 1727170610, 1389584695, 1048475347, 703507205, 354252641, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 987 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 857 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118414389 119332330 1000000 tailC_130_1024 857 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 796202113911 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    796202113911 * 917941 ^ 300 ≤ 6 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 6 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 987, (runPrimalTours 987 130 1024 300 (gsInitList180 987)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 987) (b := 130) (epsP := 1024) (s_sub_b := 857) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118414389) (bp := 119332330) (p := 917941) (q := 1000000)
    (D := 1000000000) (A := 796202113911) (B := 6) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 987 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 817) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 987 170 44000 8 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 817) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 987 170 44000 22 u130 = c170_out := by
  have ha0 : runPrimalTours 987 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 987 170 44000 22 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 987 170 44000 t u130) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 987 170 44000 14 8 u130).trans
        ((congrArg (runPrimalTours 987 170 44000 8) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 987 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 816) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 987 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 987 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 294067473 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 987 W14_D_FIN W14_EPS_172 (runCone 987 w14OuterCone c171_out) = 294067473 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 294067473 D24 (63989824 * 63989824) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 987 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 987 987 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 987 987 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 987, (gsSchedUQ24_180 987 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 987 w14OuterStages = (runPrimalTours 987 171 W14_EPS_172 5 (runPrimalTours 987 170 W14_EPS_172 22 (runPrimalTours 987 130 W14_EPS_PRE 300 (gsInitList180 987)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 987 w14OuterStages = (runPrimalTours 987 171 44000 5 (runPrimalTours 987 170 44000 22 (runPrimalTours 987 130 1024 300 (gsInitList180 987)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 987, (runPrimalTours 987 170 44000 22 (runPrimalTours 987 130 1024 300 (gsInitList180 987))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 987 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 987) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 987) (le_refl 987)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 987) (le_refl 987)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 294067473 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 987 W14_D_FIN W14_EPS_172
            (runCone 987 w14OuterCone (gsSchedUQ24_180 987 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 987 W14_D_FIN W14_EPS_172 (runCone 987 w14OuterCone c171_out) := hmono_n
      _ = 294067473 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((294067473 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((63989824 * 63989824 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
