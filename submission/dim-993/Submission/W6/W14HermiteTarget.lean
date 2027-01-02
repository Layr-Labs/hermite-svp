import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 993` Hermite Multiplier (`gamma = 67578848 / 10000 = 6757.884800`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x19 -> 171x5` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `295898523` (`gamma_exact = 6757.870986 <= 6757.884800`).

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
def W14_GAMMA_NUM : Nat := 67578848
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 19 W14_EPS_172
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
[0, 2505680896, 5006310016, 7501887360, 9992412928, 12477886720, 14958308736, 17433678976, 19903997440, 22369264128,
  24829479040, 27284642176, 29734753536, 32179813120, 34619820928, 37054776960, 39484681216, 41909533696, 44329334400, 46744083328,
  49153780480, 51558425856, 53958019456, 56352561280, 58742051328, 61126489600, 63505876096, 65880210816, 68249493760, 70613724928,
  72972904320, 75327031936, 77676107776, 80020131840, 82359104128, 84693024640, 87021893376, 89345710336, 91664475520, 93978188928,
  96286850560, 98590460416, 100889018496, 103182524800, 105470979328, 107754382080, 110032733056, 112306032256, 114574279680, 116837475328,
  119095619200, 121348711296, 123596751616, 125839740160, 128077676928, 130310561920, 132538395136, 134761176576, 136978906240, 139191584128,
  141399210240, 143601784576, 145799307136, 147991777920, 150179196928, 152361564160, 154538879616, 156711143296, 158878355200, 161040515328,
  163197623680, 165349680256, 167496685056, 169638638080, 171775539328, 173907388800, 176034186496, 178155932416, 180272626560, 182384268928,
  184490859520, 186592398336, 188688885376, 190780320640, 192866704128, 194948035840, 197024315776, 199095543936, 201161720320, 203222844928,
  205278917760, 207329938816, 209375908096, 211416825600, 213452691328, 215483505280, 217509267456, 219529977856, 221545636480, 223556243328,
  225561798400, 227562301696, 229557753216, 231548152960, 233533500928, 235513797120, 237489041536, 239459234176, 241424375040, 243384464128,
  245339501440, 247289486976, 249234420736, 251174302720, 253109132928, 255038911360, 256963638016, 258883312896, 260797936000, 262707507328,
  264612026880, 266511494656, 268405910656, 270295274880, 272179587328, 274058848000, 275933056896, 277802214016, 279666319360, 281525372928,
  283379374720, 285228324736, 287072222976, 288911069440, 290744864128, 292573607040, 294397298176, 296215937536, 298029525120, 299838060928,
  301641544960, 303439977216, 305233357696, 307021686400, 308804963328, 310583188480, 312356361856, 314124483456, 315887553280, 317645571328,
  319398537600, 321146452096, 322889314816, 324627125760, 326359884928, 328087592320, 329810247936, 331527851776, 333240403840, 334947904128,
  336650352640, 338347749376, 340040094336, 341727387520, 343409628928, 345086818560, 346758956416, 348426042496, 350088076800, 351745059328,
  353396990080, 355043869056, 356685696256, 358322471680, 359954195328, 361580867200, 363202487296, 364819055616, 366430572160, 368037036928,
  369638449920, 371234811136, 372826120576, 374412378240, 375993584128, 377569738240, 379140840576, 380706891136, 382267889920, 383823836928,
  385374732160, 386920575616, 388461367296, 389997107200, 391527795328, 393053431680, 394574016256, 396089549056, 397600030080, 399105459328,
  400605836800, 402101162496, 403591436416, 405076658560, 406556828928, 408031947520, 409502014336, 410967029376, 412426992640, 413881904128,
  415331763840, 416776571776, 418216327936, 419651032320, 421080684928, 422505285760, 423924834816, 425339332096, 426748777600, 428153171328,
  429552513280, 430946803456, 432336041856, 433720228480, 435099363328, 436473446400, 437842477696, 439206457216, 440565384960, 441919260928,
  443268085120, 444611857536, 445950578176, 447284247040, 448612864128, 449936429440, 451254942976, 452568404736, 453876814720, 455180172928,
  456478479360, 457771734016, 459059936896, 460343088000, 461621187328, 462894234880, 464162230656, 465425174656, 466683066880, 467935907328,
  469183696000, 470426432896, 471664118016, 472896751360, 474124332928, 475346862720, 476564340736, 477776766976, 478984141440, 480186464128,
  481383735040, 482575954176, 483763121536, 484945237120, 486122300928, 487294312960, 488461273216, 489623181696, 490780038400, 491931843328,
  493078596480, 494220297856, 495356947456, 496488545280, 497615091328, 498736585600, 499853028096, 500964418816, 502070757760, 503172044928,
  504268280320, 505359463936, 506445595776, 507526675840, 508602704128, 509673680640, 510739605376, 511800478336, 512856299520, 513907068928,
  514952786560, 515993452416, 517029066496, 518059628800, 519085139328, 520105598080, 521121005056, 522131360256, 523136663680, 524136915328,
  525132115200, 526122263296, 527107359616, 528087404160, 529062396928, 530032337920, 530997227136, 531957064576, 532911850240, 533861584128,
  534806266240, 535745896576, 536680475136, 537610001920, 538534476928, 539453900160, 540368271616, 541277591296, 542181859200, 543081075328,
  543975239680, 544864352256, 545748413056, 546627422080, 547501379328, 548370284800, 549234138496, 550092940416, 550946690560, 551795388928,
  552639035520, 553477630336, 554311173376, 555139664640, 555963104128, 556781491840, 557594827776, 558403111936, 559206344320, 560004524928,
  560797653760, 561585730816, 562368756096, 563146729600, 563919651328, 564687521280, 565450339456, 566208105856, 566960820480, 567708483328,
  568451094400, 569188653696, 569921161216, 570648616960, 571371020928, 572088373120, 572800673536, 573507922176, 574210119040, 574907264128,
  575599357440, 576286398976, 576968388736, 577645326720, 578317212928, 578984047360, 579645830016, 580302560896, 580954240000, 581600867328,
  582242442880, 582878966656, 583510438656, 584136858880, 584758227328, 585374544000, 585985808896, 586592022016, 587193183360, 587789292928,
  588380350720, 588966356736, 589547310976, 590123213440, 590694064128, 591259863040, 591820610176, 592376305536, 592926949120, 593472540928,
  594013080960, 594548569216, 595079005696, 595604390400, 596124723328, 596640004480, 597150233856, 597655411456, 598155537280, 598650611328,
  599140633600, 599625604096, 600105522816, 600580389760, 601050204928, 601514968320, 601974679936, 602429339776, 602878947840, 603323504128,
  603763008640, 604197461376, 604626862336, 605051211520, 605470508928, 605884754560, 606293948416, 606698090496, 607097180800, 607491219328,
  607880206080, 608264141056, 608643024256, 609016855680, 609385635328, 609749363200, 610108039296, 610461663616, 610810236160, 611153756928,
  611492225920, 611825643136, 612154008576, 612477322240, 612795584128, 613108794240, 613416952576, 613720059136, 614018113920, 614311116928,
  614599068160, 614881967616, 615159815296, 615432611200, 615700355328, 615963047680, 616220688256, 616473277056, 616720814080, 616963299328,
  617200732800, 617433114496, 617660444416, 617882722560, 618099948928, 618312123520, 618519246336, 618721317376, 618918336640, 619110304128,
  619297219840, 619479083776, 619655895936, 619827656320, 619994364928, 620156021760, 620312626816, 620464180096, 620610681600, 620752131328,
  620888529280, 621019875456, 621146169856, 621267412480, 621383603328, 621494742400, 621600829696, 621701865216, 621797848960, 621888780928,
  621974661120, 622055489536, 622131266176, 622201991040, 622267664128, 622328285440, 622383854976, 622434372736, 622479838720, 622520252928,
  622555615360, 622585926016, 622611184896, 622631392000, 622646547328, 622656650880, 622661702656, 622661702656, 622656650880, 622646547328,
  622631392000, 622611184896, 622585926016, 622555615360, 622520252928, 622479838720, 622434372736, 622383854976, 622328285440, 622267664128,
  622201991040, 622131266176, 622055489536, 621974661120, 621888780928, 621797848960, 621701865216, 621600829696, 621494742400, 621383603328,
  621267412480, 621146169856, 621019875456, 620888529280, 620752131328, 620610681600, 620464180096, 620312626816, 620156021760, 619994364928,
  619827656320, 619655895936, 619479083776, 619297219840, 619110304128, 618918336640, 618721317376, 618519246336, 618312123520, 618099948928,
  617882722560, 617660444416, 617433114496, 617200732800, 616963299328, 616720814080, 616473277056, 616220688256, 615963047680, 615700355328,
  615432611200, 615159815296, 614881967616, 614599068160, 614311116928, 614018113920, 613720059136, 613416952576, 613108794240, 612795584128,
  612477322240, 612154008576, 611825643136, 611492225920, 611153756928, 610810236160, 610461663616, 610108039296, 609749363200, 609385635328,
  609016855680, 608643024256, 608264141056, 607880206080, 607491219328, 607097180800, 606698090496, 606293948416, 605884754560, 605470508928,
  605051211520, 604626862336, 604197461376, 603763008640, 603323504128, 602878947840, 602429339776, 601974679936, 601514968320, 601050204928,
  600580389760, 600105522816, 599625604096, 599140633600, 598650611328, 598155537280, 597655411456, 597150233856, 596640004480, 596124723328,
  595604390400, 595079005696, 594548569216, 594013080960, 593472540928, 592926949120, 592376305536, 591820610176, 591259863040, 590694064128,
  590123213440, 589547310976, 588966356736, 588380350720, 587789292928, 587193183360, 586592022016, 585985808896, 585374544000, 584758227328,
  584136858880, 583510438656, 582878966656, 582242442880, 581600867328, 580954240000, 580302560896, 579645830016, 578984047360, 578317212928,
  577645326720, 576968388736, 576286398976, 575599357440, 574907264128, 574210119040, 573507922176, 572800673536, 572088373120, 571371020928,
  570648616960, 569921161216, 569188653696, 568451094400, 567708483328, 566960820480, 566208105856, 565450339456, 564687521280, 563919651328,
  563146729600, 562368756096, 561585730816, 560797653760, 560004524928, 559206344320, 558403111936, 557594827776, 556781491840, 555963104128,
  555139664640, 554311173376, 553477630336, 552639035520, 551795388928, 550946690560, 550092940416, 549234138496, 548370284800, 547501379328,
  546627422080, 545748413056, 544864352256, 543975239680, 543081075328, 542181859200, 541277591296, 540368271616, 539453900160, 538534476928,
  537610001920, 536680475136, 535745896576, 534806266240, 533861584128, 532911850240, 531957064576, 530997227136, 530032337920, 529062396928,
  528087404160, 527107359616, 526122263296, 525132115200, 524136915328, 523136663680, 522131360256, 521121005056, 520105598080, 519085139328,
  518059628800, 517029066496, 515993452416, 514952786560, 513907068928, 512856299520, 511800478336, 510739605376, 509673680640, 508602704128,
  507526675840, 506445595776, 505359463936, 504268280320, 503172044928, 502070757760, 500964418816, 499853028096, 498736585600, 497615091328,
  496488545280, 495356947456, 494220297856, 493078596480, 491931843328, 490780038400, 489623181696, 488461273216, 487294312960, 486122300928,
  484945237120, 483763121536, 482575954176, 481383735040, 480186464128, 478984141440, 477776766976, 476564340736, 475346862720, 474124332928,
  472896751360, 471664118016, 470426432896, 469183696000, 467935907328, 466683066880, 465425174656, 464162230656, 462894234880, 461621187328,
  460343088000, 459059936896, 457771734016, 456478479360, 455180172928, 453876814720, 452568404736, 451254942976, 449936429440, 448612864128,
  447284247040, 445950578176, 444611857536, 443268085120, 441919260928, 440565384960, 439206457216, 437842477696, 436473446400, 435099363328,
  433720228480, 432336041856, 430946803456, 429552513280, 428153171328, 426748777600, 425339332096, 423924834816, 422505285760, 421080684928,
  419651032320, 418216327936, 416776571776, 415331763840, 413881904128, 412426992640, 410967029376, 409502014336, 408031947520, 406556828928,
  405076658560, 403591436416, 402101162496, 400605836800, 399105459328, 397600030080, 396089549056, 394574016256, 393053431680, 391527795328,
  389997107200, 388461367296, 386920575616, 385374732160, 383823836928, 382267889920, 380706891136, 379140840576, 377569738240, 375993584128,
  374412378240, 372826120576, 371234811136, 369638449920, 368037036928, 366430572160, 364819055616, 363202487296, 361580867200, 359954195328,
  358322471680, 356685696256, 355043869056, 353396990080, 351745059328, 350088076800, 348426042496, 346758956416, 345086818560, 343409628928,
  341727387520, 340040094336, 338347749376, 336650352640, 334947904128, 333240403840, 331527851776, 329810247936, 328087592320, 326359884928,
  324627125760, 322889314816, 321146452096, 319398537600, 317645571328, 315887553280, 314124483456, 312356361856, 310583188480, 308804963328,
  307021686400, 305233357696, 303439977216, 301641544960, 299838060928, 298029525120, 296215937536, 294397298176, 292573607040, 290744864128,
  288911069440, 287072222976, 285228324736, 283379374720, 281525372928, 279666319360, 277802214016, 275933056896, 274058848000, 272179587328,
  270295274880, 268405910656, 266511494656, 264612026880, 262707507328, 260797936000, 258883312896, 256963638016, 255038911360, 253109132928,
  251174302720, 249234420736, 247289486976, 245339501440, 243384464128, 241424375040, 239459234176, 237489041536, 235513797120, 233533500928,
  231548152960, 229557753216, 227562301696, 225561798400, 223556243328, 221545636480, 219529977856, 217509267456, 215483505280, 213452691328,
  211416825600, 209375908096, 207329938816, 205278917760, 203222844928, 201161720320, 199095543936, 197024315776, 194948035840, 192866704128,
  190780320640, 188688885376, 186592398336, 184490859520, 182384268928, 180272626560, 178155932416, 176034186496, 173907388800, 171775539328,
  169638638080, 167496685056, 165349680256, 163197623680, 161040515328, 158878355200, 156711143296, 154538879616, 152361564160, 150179196928,
  147991777920, 145799307136, 143601784576, 141399210240, 139191584128, 136978906240, 134761176576, 132538395136, 130310561920, 128077676928,
  125839740160, 123596751616, 121348711296, 119095619200, 116837475328, 114574279680, 112306032256, 110032733056, 107754382080, 105470979328,
  103182524800, 100889018496, 98590460416, 96286850560, 93978188928, 91664475520, 89345710336, 87021893376, 84693024640, 82359104128,
  80020131840, 77676107776, 75327031936, 72972904320, 70613724928, 68249493760, 65880210816, 63505876096, 61126489600, 58742051328,
  56352561280, 53958019456, 51558425856, 49153780480, 46744083328, 44329334400, 41909533696, 39484681216, 37054776960, 34619820928,
  32179813120, 29734753536, 27284642176, 24829479040, 22369264128, 19903997440, 17433678976, 14958308736, 12477886720, 9992412928,
  7501887360, 5006310016, 2505680896, 0]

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

private def sStar130 : List Nat :=
[0, 357449099, 714178693, 1070188782, 1425479366, 1780050445, 2133902019, 2487034088, 2839446652, 3191139711,
  3542113265, 3892367314, 4241901858, 4590716897, 4938812431, 5286188460, 5632844985, 5978782005, 6323999520, 6668497530,
  7012276035, 7355335035, 7697674530, 8039294520, 8380195005, 8720375985, 9059837460, 9398579430, 9736601896, 10073904857,
  10410488313, 10746352264, 11081496710, 11415921651, 11749627087, 12082613018, 12414879444, 12746426365, 13077253781, 13407361692,
  13736750098, 14065419000, 14393368397, 14720598289, 15047108676, 15372899558, 15697970935, 16022322807, 16345955173, 16668868034,
  16991061390, 17312535241, 17633289587, 17953324428, 18272639764, 18591235595, 18909111921, 19226268741, 19542706056, 19858423866,
  20173422171, 20487700971, 20801260265, 21114100054, 21426220338, 21737621116, 22048302389, 22358264157, 22667506419, 22976029176,
  23283832428, 23590916174, 23897280415, 24202925150, 24507850380, 24812056104, 25115542323, 25418309036, 25720356244, 26021683946,
  26322292143, 26622180834, 26921350020, 27219799700, 27517529875, 27814540544, 28110831708, 28406403366, 28701255519, 28995388167,
  29288801309, 29581494946, 29873469077, 30164723703, 30455258823, 30745074438, 31034170548, 31322547152, 31610204251, 31897141845,
  32183359933, 32468858516, 32753637594, 33037697167, 33321037235, 33603657798, 33885558856, 34166740409, 34447202457, 34726945000,
  35005968038, 35284271571, 35561855599, 35838720122, 36114865141, 36390290655, 36664996664, 36938983169, 37212250169, 37484797665,
  37756625656, 38027734143, 38298123126, 38567792604, 38836742578, 39104973048, 39372484013, 39639275474, 39905347431, 40170699884,
  40435332833, 40699246278, 40962440219, 41224914655, 41486669587, 41747705015, 42008020939, 42267617359, 42526494275, 42784651687,
  43042089595, 43298807999, 43554806899, 43810086295, 44064646186, 44318486573, 44571607456, 44824008835, 45075690709, 45326653079,
  45576895945, 45826419306, 46075223163, 46323307515, 46570672362, 46817317705, 47063243543, 47308449876, 47552936704, 47796704027,
  48039751845, 48282080158, 48523688965, 48764578267, 49004748063, 49244198354, 49482929139, 49720940418, 49958232192, 50194804460,
  50430657222, 50665790477, 50900204226, 51133898469, 51366873205, 51599128435, 51830664158, 52061480374, 52291577084, 52520954287,
  52749611983, 52977550172, 53204768854, 53431268028, 53657047695, 53882107855, 54106448507, 54330069652, 54552971290, 54775153420,
  54996616043, 55217359158, 55437382766, 55656686866, 55875271459, 56093136544, 56310282122, 56526708192, 56742414755, 56957401810,
  57171669358, 57385217399, 57598045933, 57810154960, 58021544480, 58232214493, 58442165000, 58651396000, 58859907494, 59067699481,
  59274771962, 59481124938, 59686758408, 59891672373, 60095866832, 60299341786, 60502097236, 60704133181, 60905449622, 61106046559,
  61305923992, 61505081922, 61703520348, 61901239271, 62098238692, 62294518610, 62490079026, 62684919940, 62879041352, 63072443263,
  63265125673, 63457088582, 63648331990, 63838855898, 64028660305, 64217745212, 64406110619, 64593756527, 64780682935, 64966889844,
  65152377253, 65337145163, 65521193574, 65704522486, 65887131899, 66069021813, 66250192227, 66430643142, 66610374558, 66789386475,
  66967678893, 67145251811, 67322105230, 67498239149, 67673653568, 67848348487, 68022323905, 68195579822, 68368116238, 68539933153,
  68711030566, 68881408477, 69051066886, 69220005792, 69388225195, 69555725094, 69722505489, 69888566380, 70053907766, 70218529646,
  70382432020, 70545614888, 70708078248, 70869822101, 71030846446, 71191151282, 71350736609, 71509602426, 71667748732, 71825175528,
  71981882812, 72137870584, 72293138843, 72447687589, 72601516822, 72754626541, 72907016745, 73058687434, 73209638607, 73359870264,
  73509382405, 73658175029, 73806248136, 73953601726, 74100235798, 74246150352, 74391345388, 74535820905, 74679576904, 74822613384,
  74964930345, 75106527787, 75247405710, 75387564115, 75527003001, 75665722369, 75803722218, 75941002549, 76077563362, 76213404658,
  76348526437, 76482928700, 76616611447, 76749574678, 76881818395, 77013342598, 77144147288, 77274232465, 77403598131, 77532244286,
  77660170931, 77787378068, 77913865697, 78039633820, 78164682437, 78289011550, 78412621161, 78535511270, 78657681879, 78779132990,
  78899864603, 79019876721, 79139169345, 79257742476, 79375596116, 79492730266, 79609144928, 79724840103, 79839815793, 79954072000,
  80067608725, 80180425969, 80292523734, 80403902022, 80514560833, 80624500169, 80733720031, 80842220421, 80950001339, 81057062786,
  81163404763, 81269027271, 81373930310, 81478113881, 81581577984, 81684322618, 81786347784, 81887653481, 81988239709, 82088106468,
  82187253756, 82285681573, 82383389918, 82480378789, 82576648185, 82672198104, 82767028544, 82861139504, 82954530982, 83047202975,
  83139155481, 83230388498, 83320902023, 83410696054, 83499770587, 83588125620, 83675761150, 83762677174, 83848873689, 83934350691,
  84019108178, 84103146146, 84186464592, 84269063513, 84350942905, 84432102765, 84512543090, 84592263877, 84671265122, 84749546822,
  84827108974, 84903951575, 84980074622, 85055478112, 85130162043, 85204126411, 85277371214, 85349896450, 85421702117, 85492788212,
  85563154733, 85632801679, 85701729048, 85769936838, 85837425049, 85904193679, 85970242727, 86035572193, 86100182077, 86164072378,
  86227243097, 86289694234, 86351425790, 86412437766, 86472730162, 86532302981, 86591156224, 86649289892, 86706703989, 86763398516,
  86819373477, 86874628875, 86929164713, 86982980995, 87036077724, 87088454905, 87140112543, 87191050642, 87241269207, 87290768244,
  87339547758, 87387607755, 87434948241, 87481569222, 87527470704, 87572652695, 87617115201, 87660858230, 87703881788, 87746185883,
  87787770523, 87828635715, 87868781468, 87908207789, 87946914686, 87984902167, 88022170241, 88058718915, 88094548197, 88129658096,
  88164048619, 88197719775, 88230671571, 88262904014, 88294417112, 88325210873, 88355285303, 88384640408, 88413276195, 88441192670,
  88468389838, 88494867704, 88520626272, 88545665546, 88569985530, 88593586225, 88616467634, 88638629757, 88660072594, 88680796144,
  88700800405, 88720085374, 88738651046, 88756497416, 88773624476, 88790032218, 88805720632, 88820689705, 88834939424, 88848469774,
  88861280738, 88873372299, 88884744438, 88895397136, 88905330373, 88914544127, 88923038377, 88930813102, 88937868279, 88944203885,
  88949819899, 88954716298, 88958893059, 88962350160, 88965087579, 88967105295, 88968403287, 88968981534, 88968840016, 88967978714,
  88966397609, 88964096683, 88961075920, 88957335303, 88952874817, 88947694449, 88941794185, 88935174013, 88927833923, 88919773905,
  88910993951, 88901494054, 88891274208, 88880334409, 88868674654, 88856294941, 88843195270, 88829375642, 88814836059, 88799576526,
  88783597048, 88766897632, 88749478287, 88731339023, 88712479851, 88692900785, 88672601840, 88651583032, 88629844378, 88607385897,
  88584207610, 88560309539, 88535691707, 88510354139, 88484296860, 88457519898, 88430023280, 88401807037, 88372871198, 88343215796,
  88312840863, 88281746432, 88249932538, 88217399217, 88184146504, 88150174436, 88115483051, 88080072387, 88043942482, 88007093376,
  87969525108, 87931237717, 87892231243, 87852505727, 87812061208, 87770897726, 87729015320, 87686414030, 87643093895, 87599054953,
  87554297242, 87508820799, 87462625661, 87415711862, 87368079437, 87319728419, 87270658839, 87220870727, 87170364111, 87119139018,
  87067195473, 87014533498, 86961153113, 86907054336, 86852237182, 86796701663, 86740447788, 86683475563, 86625784991, 86567376070,
  86508248796, 86448403160, 86387839149, 86326556745, 86264555925, 86201836661, 86138398920, 86074242664, 86009367847, 85943774419,
  85877462322, 85810431491, 85742681854, 85674213331, 85605025833, 85535119264, 85464493517, 85393148476, 85321084015, 85248299997,
  85174796273, 85100572682, 85025629048, 84949965184, 84873580885, 84796475931, 84718650083, 84640103122, 84560834845, 84480845068,
  84400133622, 84318700355, 84236545130, 84153667831, 84070068353, 83985746605, 83900702511, 83814936009, 83728447050, 83641235599,
  83553301634, 83464645145, 83375266134, 83285164614, 83194340611, 83102794160, 83010525309, 82917534114, 82823820641, 82729384966,
  82634227175, 82538347361, 82441745626, 82344422080, 82246376840, 82147610031, 82048121785, 81947912241, 81846981543, 81745329841,
  81642957291, 81539864055, 81436050297, 81331516189, 81226261904, 81120287620, 81013593519, 80906179790, 80798046636, 80689194260,
  80579622866, 80469332660, 80358323848, 80246596636, 80134151231, 80020987837, 79907106664, 79792507920, 79677191811, 79561158540,
  79444408308, 79326941313, 79208757750, 79089857810, 78970241680, 78849909543, 78728861577, 78607097956, 78484618848, 78361424415,
  78237514813, 78112890193, 77987550700, 77861496473, 77734727643, 77607244333, 77479046656, 77350134716, 77220508609, 77090168420,
  76959114222, 76827346079, 76694864042, 76561668152, 76427758435, 76293134907, 76157797567, 76021746404, 75884981393, 75747502490,
  75609309638, 75470402763, 75330781772, 75190446558, 75049396992, 74907632930, 74765154205, 74621960631, 74478052002, 74333428088,
  74188088637, 74042033374, 73895261999, 73747774186, 73599569583, 73450647811, 73301008461, 73150651095, 72999575246, 72847780413,
  72695266063, 72542031626, 72388076496, 72233400028, 72078001537, 71921880297, 71765035537, 71607466439, 71449172138, 71290151717,
  71130404206, 70969928575, 70808723736, 70646788535, 70484121749, 70320722082, 70156588160, 69991718524, 69826111622, 69659765803,
  69492679307, 69324850251, 69156276619, 68986956241, 68816886773, 68646065661, 68474495027, 68302177039, 68129113745, 67955307032,
  67780758832, 67605471041, 67429446238, 67252685641, 67075191077, 66896964335, 66718007168, 66538321289, 66357908377, 66176770071,
  65994907974, 65812323606, 65629018494, 65444994129, 65260251964, 65074793413, 64888619853, 64701732574, 64514132878, 64325822027,
  64136801246, 63947071720, 63756634546, 63565490832, 63373641647, 63181088021, 62987830944, 62793871367, 62599210200, 62403848314,
  62207786486, 62011025505, 61813566119, 61615409036, 61416554922, 61217004401, 61016758730, 60815819682, 60614187621, 60411862983,
  60208846045, 60005137039, 59800736270, 59595643879, 59389859961, 59183385296, 58976219880, 58768363661, 58559816539, 58350578366,
  58140648944, 57930028025, 57718715443, 57506710847, 57294013833, 57080623946, 56866540813, 56651763868, 56436292490, 56220126143,
  56003264090, 55785705977, 55567451092, 55348498512, 55128847252, 54908496262, 54687444428, 54465690729, 54243233915, 54020072667,
  53796205594, 53571631233, 53346348218, 53120354932, 52893649681, 52666230688, 52438096359, 52209244886, 51979673973, 51749381654,
  51518365774, 51286623909, 51054153852, 50820952952, 50587018849, 50352348630, 50116939566, 49880788730, 49643893055, 49406249377,
  49167854368, 48928704531, 48688796250, 48448125754, 48206689115, 47964482250, 47721500861, 47477740650, 47233196928, 46987864797,
  46741739139, 46494814599, 46247085570, 45998546183, 45749190278, 45499011393, 45248002737, 44996157252, 44743467381, 44489925151,
  44235522134, 43980249401, 43724097471, 43467056256, 43209114988, 42950262169, 42690485381, 42429771217, 42168105127, 41905471215,
  41641851994, 41377228023, 41111577457, 40844875387, 40577092115, 40308833195, 40040106549, 39770898798, 39501190958, 39230990970,
  38960295953, 38689196603, 38417518619, 38145342288, 37872664597, 37599482494, 37325792883, 37051592627, 36776878543, 36501647406,
  36225890040, 35949609033, 35672801016, 35395462573, 35117590236, 34839180486, 34560223560, 34280722031, 34000672217, 33720070394,
  33438912752, 33157188970, 32874901607, 32592046699, 32308620190, 32024617973, 31740035871, 31454869642, 31169114969, 30882760538,
  30595808823, 30308255285, 30020095305, 29731324183, 29441937138, 29152017076, 28861632375, 28570601697, 28278934654, 27986610967,
  27693625135, 27399986946, 27105675312, 26810684440, 26515103446, 26218831138, 25921861335, 25624187761, 25325803978, 25026703431,
  24726879442, 24426342310, 24125067871, 23823049004, 23520278393, 23216766593, 22912487923, 22607434594, 22301617314, 21995009145,
  21687659280, 21379520859, 21070565628, 20760784581, 20450168440, 20138707709, 19826413498, 19513254896, 19199221621, 18884303133,
  18568488551, 18251789187, 17934171027, 17615622214, 17296130560, 16975717807, 16654354805, 16331976171, 16008622453, 15684267179,
  15358873234, 15032466477, 14704986748, 14376469471, 14046840251, 13716120288, 13384280792, 13051300939, 12717164819, 12381848159,
  12045325482, 11707577890, 11368581749, 11028312560, 10686746598, 10343851552, 9999623386, 9654006769, 9306969872, 8958479137,
  8608498829, 8256990755, 7903915134, 7549228411, 7192885161, 6834836045, 6475039617, 6113424013, 5749927435, 5384482854,
  5017016748, 4647448428, 4275689468, 3901641308, 3525198387, 3146229610, 2764594012, 2380129491, 1992646461, 1601922401,
  1207685651, 809604432, 407258279, 0]

private def eVec130 : List Nat :=
[0, 3888348, 7773264, 11654712, 15532655, 19407056, 23277880, 27145090, 31008649, 34868522,
  38724673, 42577065, 46425663, 50270430, 54111331, 57948331, 61781392, 65610481, 69435561, 73256597,
  77073553, 80886395, 84695087, 88499593, 92299879, 96095910, 99887651, 103675066, 107458122, 111236783,
  115011015, 118780783, 122546053, 126306790, 130062960, 133814529, 137561462, 141303726, 145041286, 148774109,
  152502160, 156225405, 159943812, 163657347, 167365975, 171069663, 174768378, 178462087, 182150757, 185834353,
  189512844, 193186196, 196854376, 200517351, 204175090, 207827558, 211474723, 215116553, 218753016, 222384079,
  226009709, 229629875, 233244545, 236853686, 240457267, 244055256, 247647621, 251234330, 254815351, 258390654,
  261960207, 265523978, 269081937, 272634052, 276180291, 279720625, 283255022, 286783451, 290305882, 293822284,
  297332626, 300836879, 304335011, 307826992, 311312793, 314792382, 318265731, 321732808, 325193585, 328648032,
  332096118, 335537815, 338973093, 342401922, 345824273, 349240118, 352649426, 356052169, 359448318, 362837844,
  366220719, 369596913, 372966399, 376329148, 379685130, 383034319, 386376686, 389712203, 393040842, 396362575,
  399677374, 402985211, 406286059, 409579891, 412866679, 416146395, 419419013, 422684505, 425942844, 429194004,
  432437957, 435674677, 438904137, 442126310, 445341171, 448548692, 451748848, 454941612, 458126958, 461304861,
  464475294, 467638232, 470793648, 473941518, 477081817, 480214517, 483339595, 486457026, 489566783, 492668842,
  495763179, 498849768, 501928585, 504999606, 508062805, 511118158, 514165641, 517205231, 520236902, 523260632,
  526276395, 529284169, 532283929, 535275653, 538259316, 541234896, 544202368, 547161711, 550112900, 553055914,
  555990728, 558917321, 561835670, 564745752, 567647545, 570541026, 573426174, 576302966, 579171380, 582031394,
  584882986, 587726136, 590560821, 593387019, 596204710, 599013872, 601814484, 604606525, 607389974, 610164810,
  612931012, 615688560, 618437433, 621177610, 623909073, 626631799, 629345770, 632050965, 634747364, 637434947,
  640113696, 642783589, 645444608, 648096734, 650739947, 653374228, 655999558, 658615918, 661223289, 663821653,
  666410991, 668991284, 671562514, 674124664, 676677713, 679221646, 681756443, 684282087, 686798560, 689305844,
  691803923, 694292778, 696772392, 699242748, 701703829, 704155619, 706598099, 709031254, 711455066, 713869520,
  716274599, 718670286, 721056566, 723433422, 725800838, 728158798, 730507288, 732846290, 735175789, 737495771,
  739806219, 742107119, 744398455, 746680213, 748952377, 751214933, 753467866, 755711161, 757944805, 760168782,
  762383079, 764587682, 766782576, 768967748, 771143183, 773308869, 775464792, 777610937, 779747293, 781873845,
  783990581, 786097487, 788194552, 790281761, 792359102, 794426563, 796484132, 798531795, 800569541, 802597358,
  804615234, 806623156, 808621113, 810609094, 812587087, 814555080, 816513062, 818461022, 820398949, 822326832,
  824244660, 826152422, 828050107, 829937706, 831815207, 833682601, 835539876, 837387024, 839224033, 841050895,
  842867599, 844674136, 846470496, 848256670, 850032649, 851798423, 853553983, 855299321, 857034427, 858759292,
  860473909, 862178268, 863872362, 865556181, 867229718, 868892965, 870545913, 872188555, 873820883, 875442890,
  877054568, 878655909, 880246906, 881827553, 883397841, 884957765, 886507317, 888046490, 889575278, 891093675,
  892601673, 894099268, 895586452, 897063219, 898529564, 899985481, 901430964, 902866007, 904290605, 905704752,
  907108444, 908501675, 909884440, 911256734, 912618552, 913969889, 915310742, 916641105, 917960974, 919270345,
  920569213, 921857575, 923135426, 924402764, 925659583, 926905880, 928141653, 929366897, 930581609, 931785786,
  932979425, 934162524, 935335078, 936497086, 937648545, 938789451, 939919804, 941039601, 942148838, 943247516,
  944335630, 945413180, 946480163, 947536579, 948582425, 949617700, 950642403, 951656533, 952660088, 953653067,
  954635470, 955607296, 956568544, 957519213, 958459304, 959388815, 960307746, 961216098, 962113870, 963001062,
  963877675, 964743709, 965599164, 966444041, 967278340, 968102062, 968915208, 969717779, 970509776, 971291199,
  972062051, 972822333, 973572045, 974311191, 975039770, 975757786, 976465240, 977162133, 977848469, 978524249,
  979189476, 979844152, 980488279, 981121861, 981744900, 982357398, 982959359, 983550787, 984131683, 984702051,
  985261895, 985811218, 986350024, 986878316, 987396099, 987903376, 988400150, 988886427, 989362211, 989827505,
  990282314, 990726643, 991160496, 991583879, 991996795, 992399250, 992791250, 993172798, 993543900, 993904562,
  994254790, 994594588, 994923962, 995242918, 995551462, 995849601, 996137339, 996414684, 996681640, 996938216,
  997184417, 997420250, 997645722, 997860838, 998065607, 998260036, 998444130, 998617898, 998781346, 998934483,
  999077315, 999209850, 999332096, 999444061, 999545751, 999637177, 999718344, 999789262, 999849939, 999900383,
  999940602, 999970606, 999990402, 1000000000, 999999408, 999988635, 999967690, 999936583, 999895322, 999843916,
  999782376, 999710711, 999628929, 999537041, 999435057, 999322986, 999200838, 999068624, 998926353, 998774035,
  998611681, 998439302, 998256907, 998064507, 997862114, 997649736, 997427386, 997195074, 996952812, 996700610,
  996438479, 996166431, 995884476, 995592627, 995290895, 994979292, 994657829, 994326517, 993985370, 993634398,
  993273614, 992903030, 992522659, 992132512, 991732602, 991322941, 990903542, 990474419, 990035583, 989587047,
  989128825, 988660929, 988183373, 987696170, 987199334, 986692877, 986176813, 985651156, 985115920, 984571119,
  984016765, 983452875, 982879460, 982296536, 981704117, 981102218, 980490852, 979870034, 979239779, 978600102,
  977951017, 977292540, 976624685, 975947467, 975260902, 974565004, 973859790, 973145274, 972421473, 971688401,
  970946074, 970194509, 969433720, 968663724, 967884537, 967096175, 966298655, 965491991, 964676202, 963851303,
  963017310, 962174240, 961322111, 960460938, 959590738, 958711529, 957823327, 956926150, 956020014, 955104936,
  954180935, 953248026, 952306228, 951355558, 950396034, 949427673, 948450493, 947464512, 946469747, 945466216,
  944453938, 943432930, 942403211, 941364798, 940317710, 939261964, 938197580, 937124576, 936042971, 934952781,
  933854028, 932746728, 931630900, 930506564, 929373739, 928232442, 927082693, 925924511, 924757915, 923582924,
  922399557, 921207834, 920007773, 918799394, 917582715, 916357758, 915124540, 913883082, 912633402, 911375521,
  910109458, 908835233, 907552865, 906262374, 904963780, 903657103, 902342362, 901019577, 899688769, 898349957,
  897003162, 895648403, 894285700, 892915073, 891536544, 890150131, 888755855, 887353736, 885943796, 884526054,
  883100531, 881667249, 880226228, 878777489, 877321055, 875856946, 874385184, 872905791, 871418788, 869924198,
  868422043, 866912344, 865395125, 863870407, 862338213, 860798566, 859251488, 857697002, 856135131, 854565898,
  852989325, 851405437, 849814256, 848215806, 846610109, 844997190, 843377071, 841749777, 840115330, 838473755,
  836825076, 835169315, 833506498, 831836647, 830159787, 828475942, 826785136, 825087393, 823382737, 821671192,
  819952783, 818227533, 816495467, 814756609, 813010984, 811258616, 809499529, 807733748, 805961297, 804182201,
  802396484, 800604170, 798805284, 796999851, 795187896, 793369441, 791544513, 789713136, 787875334, 786031132,
  784180554, 782323626, 780460371, 778590814, 776714979, 774832892, 772944577, 771050058, 769149360, 767242507,
  765329525, 763410436, 761485267, 759554040, 757616782, 755673516, 753724266, 751769057, 749807914, 747840861,
  745867921, 743889120, 741904482, 739914030, 737917790, 735915785, 733908039, 731894577, 729875423, 727850600,
  725820133, 723784046, 721742363, 719695107, 717642303, 715583975, 713520146, 711450840, 709376080, 707295891,
  705210296, 703119319, 701022984, 698921313, 696814330, 694702059, 692584523, 690461746, 688333750, 686200560,
  684062197, 681918686, 679770049, 677616310, 675457491, 673293616, 671124707, 668950787, 666771879, 664588006,
  662399190, 660205454, 658006820, 655803312, 653594950, 651381759, 649163775, 646941035, 644713575, 642481432,
  640244641, 638003239, 635757262, 633506743, 631251719, 628992223, 626728291, 624459956, 622187252, 619910213,
  617628872, 615343262, 613053417, 610759368, 608461148, 606158789, 603852323, 601541781, 599227196, 596908597,
  594586016, 592259484, 589929031, 587594686, 585256481, 582914444, 580568605, 578218994, 575865639, 573508569,
  571147813, 568783399, 566415356, 564043711, 561668491, 559289725, 556907440, 554521662, 552132419, 549739737,
  547343643, 544944163, 542541322, 540135148, 537725665, 535312899, 532896876, 530477619, 528055155, 525629508,
  523200701, 520768761, 518333710, 515895573, 513454373, 511010134, 508562879, 506112632, 503659415, 501203252,
  498744164, 496282176, 493817308, 491349583, 488879023, 486405650, 483929485, 481450550, 478968866, 476484455,
  473997337, 471507533, 469015064, 466519950, 464022212, 461521869, 459018943, 456513452, 454005417, 451494857,
  448981791, 446466239, 443948220, 441427752, 438904856, 436379549, 433851849, 431321776, 428789348, 426254582,
  423717497, 421178110, 418636440, 416092503, 413546317, 410997900, 408447269, 405894441, 403339432, 400782259,
  398222939, 395661489, 393097925, 390532263, 387964520, 385394711, 382822851, 380248958, 377673047, 375095133,
  372515231, 369933357, 367349527, 364763754, 362176054, 359586442, 356994933, 354401541, 351806281, 349209166,
  346610212, 344009432, 341406841, 338802452, 336196280, 333590108, 330983936, 328377764, 325771592, 323165420,
  320559248, 317953076, 315346904, 312740732, 310134560, 307528388, 304922216, 302316044, 299709872, 297103700,
  294497528, 291891356, 289285184, 286679012, 284072840, 281466668, 278860496, 276254324, 273648152, 271041980,
  268435808, 265829636, 263223464, 260617292, 258011120, 255404948, 252798776, 250192604, 247586432, 244980260,
  242374088, 239767916, 237161743, 234555570, 231949397, 229343224, 226737051, 224130878, 221524705, 218918532,
  216312359, 213706186, 211100013, 208493840, 205887667, 203281494, 200675321, 198069148, 195462975, 192856802,
  190250629, 187644456, 185038283, 182432110, 179825937, 177219764, 174613591, 172007418, 169401245, 166795072,
  164188899, 161582726, 158976553, 156370380, 153764207, 151158034, 148551861, 145945688, 143339515, 140733342,
  138127169, 135520996, 132914823, 130308650, 127702477, 125096304, 122490131, 119883958, 117277785, 114671612,
  112065439, 109459266, 106853093, 104246920, 101640747, 99034574, 96428401, 93822228, 91216055, 88609882,
  86003709, 83397536, 80791363, 78185190, 75579017, 72972844, 70366671, 67760498, 65154325, 62548152,
  59941979, 57335806, 54729633, 52123460, 49517287, 46911114, 44304941, 41698768, 39092595, 36486422,
  33880249, 31274076, 28667903, 26061730, 23455557, 20849384, 18243211, 15637038, 13030865, 10424692,
  7818519, 5212346, 2606173, 0]

private def u130 : List Nat :=
[0, 357449100, 714178694, 1070188783, 1425479367, 1780050446, 2133902020, 2487034089, 2839446653, 3191139712,
  3542113266, 3892367315, 4241901859, 4590716898, 4938812432, 5286188461, 5632844986, 5978782006, 6323999521, 6668497531,
  7012276036, 7355335036, 7697674531, 8039294521, 8380195006, 8720375986, 9059837461, 9398579431, 9736601897, 10073904858,
  10410488314, 10746352265, 11081496711, 11415921653, 11749627089, 12082613020, 12414879446, 12746426367, 13077253783, 13407361694,
  13736750100, 14065419002, 14393368399, 14720598291, 15047108678, 15372899560, 15697970937, 16022322809, 16345955175, 16668868036,
  16991061392, 17312535243, 17633289589, 17953324430, 18272639766, 18591235597, 18909111923, 19226268743, 19542706058, 19858423868,
  20173422173, 20487700973, 20801260267, 21114100056, 21426220340, 21737621118, 22048302391, 22358264160, 22667506422, 22976029179,
  23283832431, 23590916177, 23897280418, 24202925153, 24507850383, 24812056107, 25115542326, 25418309039, 25720356247, 26021683949,
  26322292146, 26622180837, 26921350023, 27219799703, 27517529878, 27814540547, 28110831711, 28406403369, 28701255522, 28995388170,
  29288801312, 29581494949, 29873469080, 30164723706, 30455258826, 30745074441, 31034170551, 31322547155, 31610204254, 31897141848,
  32183359936, 32468858519, 32753637597, 33037697171, 33321037239, 33603657802, 33885558860, 34166740413, 34447202461, 34726945004,
  35005968042, 35284271575, 35561855603, 35838720126, 36114865145, 36390290659, 36664996668, 36938983173, 37212250173, 37484797669,
  37756625660, 38027734147, 38298123130, 38567792608, 38836742582, 39104973052, 39372484017, 39639275478, 39905347435, 40170699888,
  40435332837, 40699246282, 40962440223, 41224914659, 41486669591, 41747705019, 42008020943, 42267617363, 42526494279, 42784651691,
  43042089599, 43298808003, 43554806904, 43810086300, 44064646191, 44318486578, 44571607461, 44824008840, 45075690714, 45326653084,
  45576895950, 45826419311, 46075223168, 46323307520, 46570672367, 46817317710, 47063243548, 47308449881, 47552936709, 47796704032,
  48039751850, 48282080163, 48523688970, 48764578272, 49004748068, 49244198359, 49482929144, 49720940423, 49958232197, 50194804465,
  50430657227, 50665790482, 50900204231, 51133898474, 51366873210, 51599128440, 51830664163, 52061480379, 52291577089, 52520954292,
  52749611988, 52977550177, 53204768859, 53431268033, 53657047700, 53882107861, 54106448513, 54330069658, 54552971296, 54775153426,
  54996616049, 55217359164, 55437382772, 55656686872, 55875271465, 56093136550, 56310282128, 56526708198, 56742414761, 56957401816,
  57171669364, 57385217405, 57598045939, 57810154966, 58021544486, 58232214499, 58442165006, 58651396006, 58859907500, 59067699487,
  59274771968, 59481124944, 59686758414, 59891672379, 60095866838, 60299341792, 60502097242, 60704133187, 60905449628, 61106046565,
  61305923998, 61505081928, 61703520354, 61901239277, 62098238698, 62294518616, 62490079032, 62684919946, 62879041358, 63072443269,
  63265125679, 63457088588, 63648331996, 63838855904, 64028660311, 64217745219, 64406110626, 64593756534, 64780682942, 64966889851,
  65152377260, 65337145170, 65521193581, 65704522493, 65887131906, 66069021820, 66250192234, 66430643149, 66610374565, 66789386482,
  66967678900, 67145251818, 67322105237, 67498239156, 67673653575, 67848348494, 68022323912, 68195579829, 68368116245, 68539933160,
  68711030573, 68881408484, 69051066893, 69220005799, 69388225202, 69555725101, 69722505496, 69888566387, 70053907773, 70218529653,
  70382432027, 70545614895, 70708078255, 70869822108, 71030846453, 71191151289, 71350736616, 71509602433, 71667748739, 71825175535,
  71981882819, 72137870591, 72293138850, 72447687596, 72601516829, 72754626548, 72907016752, 73058687441, 73209638614, 73359870271,
  73509382412, 73658175036, 73806248143, 73953601733, 74100235805, 74246150359, 74391345395, 74535820912, 74679576911, 74822613392,
  74964930353, 75106527795, 75247405718, 75387564123, 75527003009, 75665722377, 75803722226, 75941002557, 76077563370, 76213404666,
  76348526445, 76482928708, 76616611455, 76749574686, 76881818403, 77013342606, 77144147296, 77274232473, 77403598139, 77532244294,
  77660170939, 77787378076, 77913865705, 78039633828, 78164682445, 78289011558, 78412621169, 78535511278, 78657681887, 78779132998,
  78899864611, 79019876729, 79139169353, 79257742484, 79375596124, 79492730274, 79609144936, 79724840111, 79839815801, 79954072008,
  80067608733, 80180425977, 80292523742, 80403902030, 80514560841, 80624500177, 80733720039, 80842220429, 80950001347, 81057062794,
  81163404771, 81269027279, 81373930318, 81478113889, 81581577992, 81684322626, 81786347792, 81887653489, 81988239717, 82088106476,
  82187253764, 82285681581, 82383389926, 82480378797, 82576648193, 82672198112, 82767028552, 82861139512, 82954530990, 83047202983,
  83139155489, 83230388506, 83320902031, 83410696062, 83499770595, 83588125628, 83675761158, 83762677182, 83848873697, 83934350699,
  84019108186, 84103146154, 84186464600, 84269063521, 84350942913, 84432102773, 84512543098, 84592263885, 84671265130, 84749546830,
  84827108982, 84903951583, 84980074630, 85055478120, 85130162051, 85204126419, 85277371222, 85349896458, 85421702125, 85492788220,
  85563154741, 85632801687, 85701729056, 85769936846, 85837425057, 85904193687, 85970242735, 86035572201, 86100182085, 86164072386,
  86227243105, 86289694242, 86351425798, 86412437774, 86472730170, 86532302989, 86591156232, 86649289900, 86706703997, 86763398524,
  86819373485, 86874628883, 86929164721, 86982981003, 87036077732, 87088454913, 87140112551, 87191050650, 87241269215, 87290768252,
  87339547766, 87387607763, 87434948249, 87481569230, 87527470712, 87572652703, 87617115209, 87660858238, 87703881796, 87746185891,
  87787770531, 87828635723, 87868781476, 87908207797, 87946914694, 87984902175, 88022170249, 88058718923, 88094548205, 88129658104,
  88164048627, 88197719783, 88230671579, 88262904022, 88294417120, 88325210881, 88355285311, 88384640416, 88413276203, 88441192678,
  88468389846, 88494867712, 88520626280, 88545665554, 88569985538, 88593586233, 88616467642, 88638629765, 88660072602, 88680796152,
  88700800413, 88720085382, 88738651054, 88756497424, 88773624484, 88790032226, 88805720640, 88820689713, 88834939432, 88848469782,
  88861280746, 88873372307, 88884744446, 88895397144, 88905330381, 88914544135, 88923038385, 88930813110, 88937868287, 88944203893,
  88949819907, 88954716306, 88958893067, 88962350168, 88965087587, 88967105303, 88968403295, 88968981542, 88968840024, 88967978722,
  88966397617, 88964096691, 88961075928, 88957335311, 88952874825, 88947694457, 88941794193, 88935174021, 88927833931, 88919773913,
  88910993959, 88901494062, 88891274216, 88880334417, 88868674662, 88856294949, 88843195278, 88829375650, 88814836067, 88799576534,
  88783597056, 88766897640, 88749478295, 88731339031, 88712479859, 88692900793, 88672601848, 88651583040, 88629844386, 88607385905,
  88584207618, 88560309547, 88535691715, 88510354147, 88484296868, 88457519906, 88430023288, 88401807045, 88372871206, 88343215804,
  88312840871, 88281746440, 88249932546, 88217399225, 88184146512, 88150174444, 88115483059, 88080072395, 88043942490, 88007093384,
  87969525116, 87931237725, 87892231251, 87852505735, 87812061216, 87770897734, 87729015328, 87686414038, 87643093903, 87599054961,
  87554297250, 87508820807, 87462625669, 87415711870, 87368079445, 87319728427, 87270658847, 87220870735, 87170364119, 87119139026,
  87067195481, 87014533506, 86961153121, 86907054344, 86852237190, 86796701671, 86740447796, 86683475571, 86625784999, 86567376078,
  86508248804, 86448403168, 86387839157, 86326556753, 86264555933, 86201836669, 86138398928, 86074242672, 86009367855, 85943774427,
  85877462330, 85810431499, 85742681862, 85674213339, 85605025841, 85535119272, 85464493525, 85393148484, 85321084023, 85248300005,
  85174796281, 85100572690, 85025629056, 84949965192, 84873580893, 84796475939, 84718650091, 84640103130, 84560834853, 84480845076,
  84400133630, 84318700363, 84236545138, 84153667839, 84070068361, 83985746613, 83900702518, 83814936016, 83728447057, 83641235606,
  83553301641, 83464645152, 83375266141, 83285164621, 83194340618, 83102794167, 83010525316, 82917534121, 82823820648, 82729384973,
  82634227182, 82538347368, 82441745633, 82344422087, 82246376847, 82147610038, 82048121792, 81947912248, 81846981550, 81745329848,
  81642957298, 81539864062, 81436050304, 81331516196, 81226261911, 81120287627, 81013593526, 80906179797, 80798046643, 80689194267,
  80579622873, 80469332667, 80358323855, 80246596643, 80134151238, 80020987844, 79907106671, 79792507927, 79677191818, 79561158547,
  79444408315, 79326941320, 79208757757, 79089857817, 78970241687, 78849909550, 78728861584, 78607097963, 78484618855, 78361424422,
  78237514820, 78112890200, 77987550707, 77861496480, 77734727650, 77607244340, 77479046663, 77350134723, 77220508616, 77090168427,
  76959114229, 76827346086, 76694864049, 76561668159, 76427758442, 76293134914, 76157797574, 76021746411, 75884981399, 75747502496,
  75609309644, 75470402769, 75330781778, 75190446564, 75049396998, 74907632936, 74765154211, 74621960637, 74478052008, 74333428094,
  74188088643, 74042033380, 73895262005, 73747774192, 73599569589, 73450647817, 73301008467, 73150651101, 72999575252, 72847780419,
  72695266069, 72542031632, 72388076502, 72233400034, 72078001543, 71921880303, 71765035543, 71607466445, 71449172144, 71290151723,
  71130404212, 70969928581, 70808723742, 70646788541, 70484121755, 70320722088, 70156588166, 69991718530, 69826111628, 69659765809,
  69492679313, 69324850257, 69156276625, 68986956247, 68816886779, 68646065667, 68474495033, 68302177045, 68129113751, 67955307038,
  67780758838, 67605471047, 67429446244, 67252685647, 67075191083, 66896964341, 66718007174, 66538321294, 66357908382, 66176770076,
  65994907979, 65812323611, 65629018499, 65444994134, 65260251969, 65074793418, 64888619858, 64701732579, 64514132883, 64325822032,
  64136801251, 63947071725, 63756634551, 63565490837, 63373641652, 63181088026, 62987830949, 62793871372, 62599210205, 62403848319,
  62207786491, 62011025510, 61813566124, 61615409041, 61416554927, 61217004406, 61016758735, 60815819687, 60614187626, 60411862988,
  60208846050, 60005137044, 59800736275, 59595643884, 59389859966, 59183385301, 58976219885, 58768363666, 58559816544, 58350578371,
  58140648949, 57930028030, 57718715448, 57506710852, 57294013838, 57080623951, 56866540818, 56651763873, 56436292495, 56220126148,
  56003264094, 55785705981, 55567451096, 55348498516, 55128847256, 54908496266, 54687444432, 54465690733, 54243233919, 54020072671,
  53796205598, 53571631237, 53346348222, 53120354936, 52893649685, 52666230692, 52438096363, 52209244890, 51979673977, 51749381658,
  51518365778, 51286623913, 51054153856, 50820952956, 50587018853, 50352348634, 50116939570, 49880788734, 49643893059, 49406249381,
  49167854372, 48928704535, 48688796254, 48448125758, 48206689119, 47964482254, 47721500865, 47477740654, 47233196932, 46987864801,
  46741739143, 46494814603, 46247085574, 45998546187, 45749190282, 45499011397, 45248002741, 44996157256, 44743467385, 44489925155,
  44235522137, 43980249404, 43724097474, 43467056259, 43209114991, 42950262172, 42690485384, 42429771220, 42168105130, 41905471218,
  41641851997, 41377228026, 41111577460, 40844875390, 40577092118, 40308833198, 40040106552, 39770898801, 39501190961, 39230990973,
  38960295956, 38689196606, 38417518622, 38145342291, 37872664600, 37599482497, 37325792886, 37051592630, 36776878546, 36501647409,
  36225890043, 35949609036, 35672801019, 35395462576, 35117590239, 34839180489, 34560223563, 34280722034, 34000672220, 33720070397,
  33438912755, 33157188973, 32874901610, 32592046702, 32308620193, 32024617976, 31740035874, 31454869645, 31169114971, 30882760540,
  30595808825, 30308255287, 30020095307, 29731324185, 29441937140, 29152017078, 28861632377, 28570601699, 28278934656, 27986610969,
  27693625137, 27399986948, 27105675314, 26810684442, 26515103448, 26218831140, 25921861337, 25624187763, 25325803980, 25026703433,
  24726879444, 24426342312, 24125067873, 23823049006, 23520278395, 23216766595, 22912487925, 22607434596, 22301617316, 21995009147,
  21687659282, 21379520861, 21070565630, 20760784583, 20450168442, 20138707711, 19826413500, 19513254898, 19199221623, 18884303135,
  18568488553, 18251789189, 17934171029, 17615622216, 17296130562, 16975717809, 16654354806, 16331976172, 16008622454, 15684267180,
  15358873235, 15032466478, 14704986749, 14376469472, 14046840252, 13716120289, 13384280793, 13051300940, 12717164820, 12381848160,
  12045325483, 11707577891, 11368581750, 11028312561, 10686746599, 10343851553, 9999623387, 9654006770, 9306969873, 8958479138,
  8608498830, 8256990756, 7903915135, 7549228412, 7192885162, 6834836046, 6475039618, 6113424014, 5749927436, 5384482855,
  5017016749, 4647448429, 4275689469, 3901641309, 3525198388, 3146229611, 2764594013, 2380129492, 1992646462, 1601922402,
  1207685652, 809604433, 407258280, 0]

private def c169_out : List Nat :=
[0, 335899872, 671163809, 1005791529, 1339782751, 1673137194, 2005854577, 2337934622, 2669377050, 3000181583,
  3330347944, 3659875856, 3988765043, 4317015230, 4644626143, 4971597507, 5297929050, 5623620500, 5948671584, 6273082032,
  6596851573, 6919979938, 7242466858, 7564312064, 7885515289, 8206076266, 8525994729, 8845270412, 9163903051, 9481892381,
  9799238139, 10115940062, 10431997888, 10747411356, 11062180205, 11376304176, 11689783008, 12002616444, 12314804225, 12626346094,
  12937241794, 13247491070, 13557093666, 13866049328, 14174357802, 14482018835, 14789032174, 15095397568, 15401114765, 15706183515,
  16010603569, 16314374677, 16617496591, 16919969063, 17221791846, 17522964694, 17823487361, 18123359602, 18422581172, 18721151828,
  19019071328, 19316339428, 19612955887, 19908920465, 20204232921, 20498893015, 20792900508, 21086255163, 21378956741, 21671005006,
  21962399721, 22253140651, 22543227561, 22832660217, 23121438385, 23409561832, 23697030326, 23983843636, 24270001531, 24555503780,
  24840350154, 25124540424, 25408074361, 25690951738, 25973172328, 26254735905, 26535642244, 26815891119, 27095482306, 27374415582,
  27652690723, 27930307507, 28207265713, 28483565120, 28759205507, 29034186654, 29308508343, 29582170355, 29855172472, 30127514478,
  30399196155, 30670217289, 30940577663, 31210277064, 31479315277, 31747692090, 32015407289, 32282460663, 32548852000, 32814581090,
  33079647723, 33344051689, 33607792780, 33870870787, 34133285503, 34395036721, 34656124234, 34916547837, 35176307325, 35435402493,
  35693833138, 35951599056, 36208700045, 36465135903, 36720906428, 36976011420, 37230450678, 37484224003, 37737331196, 37989772059,
  38241546394, 38492654004, 38743094692, 38992868263, 39241974521, 39490413271, 39738184319, 39985287471, 40231722535, 40477489318,
  40722587629, 40967017276, 41210778069, 41453869817, 41696292331, 41938045423, 42179128904, 42419542586, 42659286282, 42898359806,
  43136762972, 43374495594, 43611557488, 43847948469, 44083668354, 44318716960, 44553094104, 44786799605, 45019833281, 45252194951,
  45483884435, 45714901554, 45945246129, 46174917981, 46403916932, 46632242805, 46859895423, 47086874611, 47313180192, 47538811992,
  47763769836, 47988053551, 48211662963, 48434597899, 48656858187, 48878443656, 49099354135, 49319589453, 49539149441, 49758033929,
  49976242748, 50193775731, 50410632709, 50626813516, 50842317985, 51057145951, 51271297248, 51484771712, 51697569178, 51909689483,
  52121132463, 52331897956, 52541985801, 52751395836, 52960127900, 53168181833, 53375557475, 53582254668, 53788273252, 53993613070,
  54198273965, 54402255779, 54605558356, 54808181541, 55010125178, 55211389113, 55411973191, 55611877259, 55811101164, 56009644754,
  56207507876, 56404690379, 56601192113, 56797012926, 56992152670, 57186611195, 57380388352, 57573483993, 57765897970, 57957630136,
  58148680344, 58339048448, 58528734303, 58717737763, 58906058683, 59093696920, 59280652329, 59466924768, 59652514093, 59837420162,
  60021642834, 60205181967, 60388037419, 60570209051, 60751696722, 60932500292, 61112619623, 61292054575, 61470805010, 61648870789,
  61826251776, 62002947832, 62178958821, 62354284607, 62528925053, 62702880024, 62876149385, 63048733000, 63220630736, 63391842458,
  63562368032, 63732207325, 63901360204, 64069826537, 64237606192, 64404699037, 64571104940, 64736823771, 64901855399, 65066199694,
  65229856527, 65392825768, 65555107288, 65716700959, 65877606653, 66037824242, 66197353599, 66356194598, 66514347112, 66671811016,
  66828586184, 66984672491, 67140069813, 67294778025, 67448797004, 67602126627, 67754766772, 67906717316, 68057978138, 68208549116,
  68358430129, 68507621058, 68656121783, 68803932184, 68951052143, 69097481541, 69243220261, 69388268186, 69532625199, 69676291183,
  69819266023, 69961549604, 70103141811, 70244042530, 70384251648, 70523769052, 70662594629, 70800728267, 70938169854, 71074919280,
  71210976434, 71346341207, 71481013489, 71614993172, 71748280147, 71880874306, 72012775543, 72143983751, 72274498823, 72404320654,
  72533449140, 72661884175, 72789625656, 72916673479, 73043027541, 73168687740, 73293653974, 73417926141, 73541504141, 73664387873,
  73786577237, 73908072134, 74028872465, 74148978131, 74268389034, 74387105076, 74505126161, 74622452191, 74739083070, 74855018703,
  74970258993, 75084803846, 75198653166, 75311806860, 75424264833, 75536026991, 75647093241, 75757463490, 75867137644, 75976115612,
  76084397300, 76191982617, 76298871470, 76405063768, 76510559419, 76615358331, 76719460413, 76822865573, 76925573720, 77027584763,
  77128898610, 77229515170, 77329434351, 77428656062, 77527180210, 77625006704, 77722135451, 77818566359, 77914299334, 78009334283,
  78103671112, 78197309727, 78290250032, 78382491933, 78474035335, 78564880142, 78655026258, 78744473588, 78833222036, 78921271507,
  79008621905, 79095273134, 79181225100, 79266477707, 79351030861, 79434884467, 79518038431, 79600492659, 79682247058, 79763301536,
  79843656000, 79923310358, 80002264519, 80080518393, 80158071889, 80234924919, 80311077393, 80386529224, 80461280325, 80535330610,
  80608679992, 80681328387, 80753275712, 80824521883, 80895066817, 80964910434, 81034052653, 81102493394, 81170232579, 81237270130,
  81303605970, 81369240024, 81434172216, 81498402473, 81561930722, 81624756891, 81686880909, 81748302707, 81809022216, 81869039368,
  81928354096, 81986966334, 82044876018, 82102083084, 82158587469, 82214389111, 82269487949, 82323883923, 82377576974, 82430567044,
  82482854075, 82534438011, 82585318796, 82635496376, 82684970696, 82733741703, 82781809344, 82829173568, 82875834323, 82921791559,
  82967045226, 83011595275, 83055441656, 83098584322, 83141023225, 83182758318, 83223789553, 83264116884, 83303740265, 83342659650,
  83380874993, 83418386249, 83455193372, 83491296317, 83526695038, 83561389489, 83595379625, 83628665401, 83661246770, 83693123686,
  83724296102, 83754763972, 83784527247, 83813585879, 83841939820, 83869589019, 83896533427, 83922772991, 83948307660, 83973137379,
  83997262094, 84020681749, 84043396287, 84065405648, 84086709772, 84107308596, 84127202056, 84146390086, 84164872617, 84182649579,
  84199720898, 84216086499, 84231746303, 84246700228, 84260948190, 84274490101, 84287325870, 84299455402, 84310878597, 84321595352,
  84331605559, 84340909106, 84349505875, 84357395743, 84364578581, 84371054254, 84376822621, 84381883532, 84386236831, 84389882353,
  84392819946, 84395049473, 84396570813, 84397383857, 84397488508, 84396884682, 84395572305, 84393551316, 84390821664, 84387383310,
  84383236226, 84378380394, 84372815806, 84366542466, 84359560387, 84351869592, 84343470114, 84334361995, 84324545287, 84314020050,
  84302786354, 84290844277, 84278193906, 84264835337, 84250768674, 84235994031, 84220511528, 84204321292, 84187423460, 84169818174,
  84151505585, 84132485849, 84112759130, 84092325599, 84071185431, 84049338810, 84026785925, 84003526970, 83979562147, 83954891661,
  83929515725, 83903434557, 83876648379, 83849157417, 83820961904, 83792062079, 83762458183, 83732150461, 83701139163, 83669424542,
  83637006856, 83603886366, 83570063336, 83535538034, 83500310732, 83464381703, 83427751224, 83390419575, 83352387038, 83313653897,
  83274220439, 83234086953, 83193253729, 83151721059, 83109489236, 83066558556, 83022929315, 82978601810, 82933576340, 82887853203,
  82841432698, 82794315126, 82746500787, 82697989980, 82648783006, 82598880164, 82548281754, 82496988074, 82444999422, 82392316098,
  82338938407, 82284866651, 82230101131, 82174642146, 82118489992, 82061644964, 82004107353, 81945877447, 81886955535, 81827341902,
  81767036830, 81706040596, 81644353475, 81581975736, 81518907644, 81455149461, 81390701444, 81325563844, 81259736908, 81193220877,
  81126015988, 81058122471, 80989540551, 80920270446, 80850312371, 80779666534, 80708333137, 80636312373, 80563604428, 80490209482,
  80416127705, 80341359261, 80265904305, 80189762982, 80112935429, 80035421775, 79957222137, 79878336624, 79798765335, 79718508358,
  79637565771, 79555937641, 79473624022, 79390624957, 79306940477, 79222570600, 79137515331, 79051774661, 78965348569, 78878237017,
  78790439954, 78701957313, 78612789012, 78522934951, 78432395015, 78341169070, 78249256964, 78156658526, 78063373567, 77969401876,
  77874743223, 77779397355, 77683363998, 77586642852, 77489233594, 77391135875, 77292349319, 77192873523, 77092708053, 76991852446,
  76890306208, 76788068809, 76685139685, 76581518234, 76477203815, 76372195744, 76266493294, 76160095690, 76053002106, 75945211663,
  75836723421, 75727536378, 75617649461, 75507061522, 75395771326, 75283777543, 75171078734, 75057673325, 74943563193, 74828750556,
  74713237782, 74597026665, 74480118978, 74362516448, 74244220806, 74125233761, 74005557001, 73885192194, 73764140959, 73642404921,
  73519985684, 73396884830, 73273103920, 73148644467, 73023507936, 72897695826, 72771209667, 72644050860, 72516220757, 72387720798,
  72258552376, 72128716889, 71998215857, 71867050577, 71735222298, 71602732275, 71469581801, 71335772088, 71201304326, 71066179684,
  70930399310, 70793964330, 70656875878, 70519135066, 70380742955, 70241700582, 70102008995, 69961669218, 69820682317, 69679049273,
  69536770948, 69393848246, 69250282049, 69106073770, 68961223782, 68815732931, 68669602041, 68522831912, 68375423321, 68227377023,
  68078693748, 67929374204, 67779419039, 67628828914, 67477604466, 67325746307, 67173255025, 67020131184, 66866375287, 66711987849,
  66556969361, 66401320288, 66245041069, 66088132081, 65930593713, 65772426329, 65613630266, 65454205834, 65294153318, 65133472975,
  64972165036, 64810229663, 64647667031, 64484477288, 64320660554, 64156216920, 63991146448, 63825449690, 63659127600, 63492180052,
  63324606979, 63156408195, 62987583480, 62818132675, 62648055497, 62477351629, 62306021285, 62134064079, 61961479588, 61788267357,
  61614426895, 61439957674, 61264859131, 61089130766, 60912771940, 60735781975, 60558160153, 60379905824, 60201018189, 60021496408,
  59841339709, 59660547165, 59479118146, 59297051748, 59114346905, 58931002504, 58747017384, 58562390335, 58377120218, 58191205720,
  58004645473, 57817438056, 57629581991, 57441075875, 57251918114, 57062107052, 56871640971, 56680518291, 56488737269, 56296295786,
  56103191974, 55909423820, 55714989104, 55519885771, 55324111422, 55127663883, 54930540550, 54732738962, 54534256501, 54335090442,
  54135237980, 53934696184, 53733461990, 53531532239, 53328903650, 53125572818, 52921536217, 52716790149, 52511330915, 52305154510,
  52098256764, 51890633332, 51682279684, 51473191089, 51263362609, 51052789077, 50841465087, 50629384972, 50416542853, 50202932459,
  49988547191, 49773380090, 49557423803, 49340670540, 49123112034, 48904739481, 48685543502, 48465513995, 48244640081, 48022909981,
  47800310857, 47576828623, 47352447656, 47127150441, 46900917035, 46673723404, 46446140232, 46218227358, 45990012028, 45761399821,
  45532388934, 45302973278, 45073155278, 44842933075, 44612304789, 44381268519, 44149817958, 43917955557, 43685679355, 43452987371,
  43219877603, 42986343505, 42752378448, 42517989474, 42283183710, 42047940545, 41812253120, 41576137982, 41339588240, 41102606433,
  40865214251, 40627375917, 40389084288, 40150341856, 39911156048, 39671514659, 39431415260, 39190855381, 38949832545, 38708344232,
  38466392997, 38223976291, 37981086360, 37737720548, 37493881442, 37249566355, 37004783206, 36759518614, 36513753591, 36267496077,
  36020743187, 35773585615, 35525849057, 35277613796, 35028876818, 34779635066, 34529885442, 34279624805, 34028849971, 33777557709,
  33525738842, 33273395953, 33020525671, 32767124575, 32513189195, 32258716007, 32003695246, 31748129480, 31492015024, 31235348149,
  30978125042, 30720335378, 30461981712, 30203060075, 29943566408, 29683496598, 29422846465, 29161611761, 28899788166, 28637364361,
  28374342814, 28110718982, 27846488241, 27581645886, 27316187130, 27050194875, 26783737492, 26516633638, 26248892919, 25980495051,
  25711434527, 25441721128, 25171333760, 24900266623, 24628608827, 24356259172, 24083211472, 23809459442, 23534996638, 23259816497,
  22983912334, 22707294438, 22429938639, 22151837807, 21872984617, 21593389614, 21313027110, 21031889305, 20749986898, 20467292941,
  20183856616, 19899631054, 19614587988, 19328718402, 19042013006, 18754462291, 18466077355, 18176827274, 17886701753, 17595690237,
  17303781832, 17010987834, 16717274213, 16422629097, 16127040281, 15830529488, 15533067551, 15234589068, 14935134567, 14634677554,
  14333180893, 14030670421, 13727085954, 13422462891, 13116726810, 12809898885, 12501950295, 12192860187, 11882612619, 11571183283,
  11258546665, 10944683831, 10629571105, 10313183944, 9995498577, 9676482645, 9356132058, 9034391428, 8711228865, 8386610745,
  8060501262, 7732862144, 7403653526, 7072831760, 6740351317, 6406162747, 6070224477, 5732464503, 5392820869, 5051226367,
  4707607271, 4361882655, 4013963818, 3663751874, 3311140871, 2955999237, 2598185411, 2237536522, 1873861962, 1506937777,
  1136490158, 762183746, 383590911, 0]

private def c170_m0 : List Nat :=
[0, 302526610, 604449939, 905769937, 1206486552, 1506599733, 1806109430, 2105015591, 2403318166, 2701017105,
  2998112357, 3294603871, 3590491598, 3885775487, 4180455488, 4474531552, 4768003629, 5060871669, 5353135623, 5644795441,
  5935851075, 6226302475, 6516149592, 6805392377, 7094030782, 7382064758, 7669494256, 7956319228, 8242539626, 8528155402,
  8813166507, 9097572894, 9381374516, 9664571324, 9947163271, 10229150310, 10510532393, 10791309474, 11071481505, 11351048440,
  11630010231, 11908366833, 12186118199, 12463264282, 12739805037, 13015740417, 13291070376, 13565794869, 13839913850, 14113427274,
  14386335095, 14658637268, 14930333748, 15201424490, 15471909449, 15741788581, 16011061841, 16279729185, 16547790568, 16815245947,
  17082095277, 17348338515, 17613975617, 17879006540, 18143431241, 18407249676, 18670461802, 18933067577, 19195066958, 19456459902,
  19717246367, 19977426310, 20236999690, 20495966465, 20754326593, 21012080032, 21269226742, 21525766680, 21781699806, 22037026079,
  22291745458, 22545857903, 22799363373, 23052261828, 23304553228, 23556237533, 23807314704, 24057784701, 24307647484, 24556903015,
  24805551254, 25053592162, 25301025701, 25547851833, 25794070519, 26039681721, 26284685401, 26529081522, 26772870046, 27016050935,
  27258624153, 27500589662, 27741947426, 27982697408, 28222839571, 28462373879, 28701300297, 28939618788, 29177329316, 29414431847,
  29650926344, 29886812773, 30122091099, 30356761287, 30590823302, 30824277110, 31057122676, 31289359967, 31520988949, 31752009588,
  31982421851, 32212225704, 32441421115, 32670008050, 32897986477, 33125356363, 33352117675, 33578270382, 33803814451, 34028749850,
  34253076548, 34476794513, 34699903714, 34922404120, 35144295699, 35365578421, 35586252255, 35806317170, 36025773136, 36244620123,
  36462858101, 36680487039, 36897506908, 37113917678, 37329719319, 37544911802, 37759495098, 37973469177, 38186834011, 38399589570,
  38611735825, 38823272748, 39034200310, 39244518482, 39454227236, 39663326544, 39871816377, 40079696707, 40286967506, 40493628746,
  40699680398, 40905122435, 41109954829, 41314177553, 41517790578, 41720793877, 41923187423, 42124971188, 42326145145, 42526709267,
  42726663526, 42926007896, 43124742349, 43322866859, 43520381399, 43717285942, 43913580461, 44109264930, 44304339323, 44498803613,
  44692657775, 44885901782, 45078535608, 45270559227, 45461972614, 45652775743, 45842968589, 46032551127, 46221523331, 46409885176,
  46597636637, 46784777690, 46971308310, 47157228473, 47342538154, 47527237329, 47711325975, 47894804067, 48077671582, 48259928497,
  48441574788, 48622610432, 48803035407, 48982849689, 49162053257, 49340646088, 49518628160, 49695999451, 49872759940, 50048909605,
  50224448425, 50399376379, 50573693447, 50747399608, 50920494841, 51092979127, 51264852446, 51436114779, 51606766106, 51776806408,
  51946235667, 52115053864, 52283260981, 52450857000, 52617841903, 52784215673, 52949978293, 53115129746, 53279670016, 53443599086,
  53606916940, 53769623563, 53931718939, 54093203054, 54254075892, 54414337439, 54573987681, 54733026604, 54891454194, 55049270438,
  55206475323, 55363068837, 55519050967, 55674421701, 55829181027, 55983328934, 56136865410, 56289790445, 56442104029, 56593806151,
  56744896801, 56895375970, 57045243648, 57194499827, 57343144498, 57491177652, 57638599281, 57785409378, 57931607935, 58077194944,
  58222170399, 58366534293, 58510286620, 58653427374, 58795956548, 58937874137, 59079180136, 59219874540, 59359957344, 59499428543,
  59638288133, 59776536110, 59914172470, 60051197209, 60187610324, 60323411811, 60458601667, 60593179890, 60727146476, 60860501423,
  60993244729, 61125376391, 61256896407, 61387804775, 61518101493, 61647786559, 61776859972, 61905321729, 62033171829, 62160410271,
  62287037053, 62413052173, 62538455630, 62663247422, 62787427547, 62910996004, 63033952791, 63156297905, 63278031345, 63399153109,
  63519663195, 63639561600, 63758848321, 63877523355, 63995586700, 64113038351, 64229878305, 64346106558, 64461723105, 64576727942,
  64691121063, 64804902462, 64918072133, 65030630068, 65142576261, 65253910703, 65364633385, 65474744298, 65584243432, 65693130776,
  65801406318, 65909070046, 66016121948, 66122562011, 66228390223, 66333606570, 66438211038, 66542203614, 66645584283, 66748353032,
  66850509847, 66952054714, 67052987619, 67153308548, 67253017487, 67352114422, 67450599341, 67548472230, 67645733076, 67742381866,
  67838418588, 67933843230, 68028655781, 68122856229, 68216444564, 68309420775, 68401784853, 68493536788, 68584676572, 68675204197,
  68765119655, 68854422940, 68943114045, 69031192964, 69118659693, 69205514228, 69291756565, 69377386701, 69462404635, 69546810365,
  69630603890, 69713785211, 69796354329, 69878311246, 69959655965, 70040388489, 70120508822, 70200016970, 70278912939, 70357196735,
  70434868366, 70511927841, 70588375170, 70664210362, 70739433429, 70814044383, 70888043237, 70961430005, 71034204701, 71106367340,
  71177917940, 71248856517, 71319183089, 71388897675, 71458000295, 71526490970, 71594369721, 71661636570, 71728291540, 71794334655,
  71859765939, 71924585418, 71988793118, 72052389066, 72115373289, 72177745815, 72239506674, 72300655895, 72361193509, 72421119546,
  72480434039, 72539137019, 72597228520, 72654708575, 72711577219, 72767834486, 72823480412, 72878515032, 72932938383, 72986750501,
  73039951424, 73092541189, 73144519835, 73195887399, 73246643920, 73296789437, 73346323989, 73395247616, 73443560357, 73491262251,
  73538353338, 73584833658, 73630703250, 73675962155, 73720610412, 73764648060, 73808075139, 73850891687, 73893097744, 73934693348,
  73975678538, 74016053351, 74055817825, 74094971997, 74133515903, 74171449578, 74208773058, 74245486377, 74281589569, 74317082666,
  74351965700, 74386238701, 74419901700, 74452954725, 74485397803, 74517230961, 74548454223, 74579067613, 74609071153, 74638464863,
  74667248762, 74695422867, 74722987192, 74749941752, 74776286557, 74802021617, 74827146938, 74851662526, 74875568382, 74898864506,
  74921550895, 74943627544, 74965094444, 74985951583, 75006198947, 75025836518, 75044864275, 75063282192, 75081090241, 75098288390,
  75114876601, 75130854834, 75146223044, 75160981181, 75175129189, 75188667009, 75201594576, 75213911819, 75225618660, 75236715017,
  75247200801, 75257075915, 75266340255, 75274993710, 75283036160, 75290467477, 75297287522, 75303496166, 75309093290, 75314078785,
  75318452554, 75322214510, 75325364572, 75327902670, 75329828740, 75331142726, 75331844581, 75331934265, 75331411745, 75330276995,
  75328529998, 75326170742, 75323199223, 75319615442, 75315419409, 75310611138, 75305190650, 75299157973, 75292513139, 75285256187,
  75277387162, 75268906113, 75259813098, 75250108177, 75239791417, 75228862889, 75217322669, 75205170838, 75192407481, 75179032687,
  75165046550, 75150449166, 75135240637, 75119421068, 75102990568, 75085949249, 75068297226, 75050034618, 75031161547, 75011678139,
  74991584521, 74970880824, 74949567181, 74927643729, 74905110607, 74881967954, 74858215912, 74833854626, 74808884241, 74783304904,
  74757116765, 74730319974, 74702914682, 74674901043, 74646279209, 74617049336, 74587211579, 74556766093, 74525713035, 74494052561,
  74461784828, 74428909992, 74395428211, 74361339640, 74326644435, 74291342752, 74255434746, 74218920570, 74181800377, 74144074320,
  74105742549, 74066805214, 74027262462, 73987114439, 73946361290, 73905003157, 73863040181, 73820472502, 73777300265, 73733523612,
  73689142680, 73644157605, 73598568518, 73552375547, 73505578817, 73458178448, 73410174558, 73361567263, 73312356672, 73262542891,
  73212126021, 73161106156, 73109483386, 73057257797, 73004429468, 72950998472, 72896964877, 72842328744, 72787090129, 72731249081,
  72674805642, 72617759848, 72560111730, 72501861310, 72443008605, 72383553622, 72323496361, 72262836813, 72201574962, 72139710782,
  72077244238, 72014175286, 71950503872, 71886229933, 71821353396, 71755874177, 71689792182, 71623107306, 71555819434, 71487928438,
  71419434177, 71350336501, 71280635243, 71210330227, 71139421261, 71067908140, 70995790645, 70923068542, 70849741582, 70775809500,
  70701272016, 70626128832, 70550379634, 70474024089, 70397061846, 70319492536, 70241315769, 70162531136, 70083138206, 70003136527,
  69922525624, 69841304999, 69759474128, 69677032462, 69593979425, 69510314414, 69426036796, 69341145907, 69255641053, 69169521505,
  69082786499, 68995435234, 68907466870, 68818880525, 68729675273, 68639850140, 68549404102, 68458336082, 68366644945, 68274329491,
  68181388452, 68087820484, 67993624159, 67898797953, 67803340234, 67707249238, 67610526408, 67513173170, 67415191293, 67316582696,
  67217348731, 67117490731, 67017009986, 66915907792, 66814185427, 66711844151, 66608885205, 66505309784, 66401119093, 66296314316,
  66190896621, 66084867154, 65978227019, 65870977273, 65763119008, 65654653351, 65545581303, 65435903818, 65325621941, 65214736670,
  65103249014, 64991160102, 64878470846, 64765182111, 64651294772, 64536809742, 64421727857, 64306049934, 64189776770, 64072909143,
  63955447812, 63837393546, 63718747095, 63599509159, 63479680418, 63359261563, 63238253265, 63116656239, 62994471115, 62871698409,
  62748338681, 62624392469, 62499860844, 62374743842, 62249041974, 62122755729, 61995885575, 61868431960, 61740395309, 61611776028,
  61482574500, 61352791052, 61222426025, 61091479737, 60959952486, 60827844546, 60695156169, 60561887549, 60428038892, 60293610384,
  60158602185, 60023014434, 59886847207, 59750100595, 59612774665, 59474869460, 59336384998, 59197321274, 59057678256, 58917455887,
  58776654045, 58635272622, 58493311485, 58350770474, 58207649402, 58063948055, 57919666709, 57774806039, 57629365650, 57483345206,
  57336744254, 57189562310, 57041798952, 56893453635, 56744525784, 56595015351, 56444921693, 56294244134, 56142981967, 55991134449,
  55838700804, 55685680220, 55532071952, 55377875116, 55223088792, 55067712022, 54911743915, 54755183435, 54598029506, 54440281121,
  54281937121, 54122996643, 53963458552, 53803321556, 53642584315, 53481245444, 53319303509, 53156757150, 52993604834, 52829844976,
  52665475937, 52500496025, 52334903625, 52168696929, 52001874072, 51834433127, 51666372306, 51497689661, 51328382870, 51158449863,
  50987888426, 50816696141, 50644870755, 50472409674, 50299310529, 50125570525, 49951187010, 49776157177, 49600478113, 49424146828,
  49247160207, 49069515004, 48891207879, 48712235374, 48532593907, 48352279776, 48171289110, 47989618039, 47807262388, 47624217820,
  47440479825, 47256043710, 47070904583, 46885057347, 46698496678, 46511217017, 46323212544, 46134477231, 45945004661, 45754788091,
  45563820421, 45372094161, 45179601387, 44986333701, 44792282172, 44597437299, 44401788863, 44205325871, 44008036439, 43809907629,
  43610925264, 43411073639, 43210335168, 43008689854, 42806113630, 42603149605, 42399796039, 42196112771, 41992127047, 41787744446,
  41582963165, 41377777115, 41172188721, 40966196124, 40759797444, 40552990780, 40345769825, 40138137030, 39930090434, 39721628056,
  39512747894, 39303443402, 39093707951, 38883548583, 38672972425, 38461958866, 38250501047, 38038615515, 37826295379, 37613543178,
  37400380602, 37186771874, 36972709851, 36758197025, 36543240823, 36327829040, 36111959247, 35895628974, 35678835744, 35461577037,
  35243855408, 35025668307, 34807007981, 34587871774, 34368262274, 34148176793, 33927623250, 33706588264, 33485052847, 33263024939,
  33040501655, 32817573689, 32594066737, 32370061082, 32145553709, 31920541563, 31695021545, 31468990514, 31242445286, 31015382630,
  30787793369, 30559680086, 30331039410, 30101867920, 29872162146, 29641918564, 29411127409, 29179791249, 28947906399, 28715469130,
  28482475629, 28248915571, 28014791511, 27780099480, 27544835419, 27308995215, 27072574688, 26835569590, 26597975601, 26359781402,
  26120989461, 25881595235, 25641594100, 25400981351, 25159752201, 24917989552, 24675761775, 24432887527, 24189376414, 23945208152,
  23700377234, 23454893441, 23208735679, 22961898148, 22714469958, 22466349909, 22217531814, 21968009390, 21717776192, 21466825657,
  21215151100, 20962762810, 20709636617, 20455765391, 20201141807, 19945776410, 19689643512, 19432735313, 19175062512, 18916598161,
  18657391442, 18397395486, 18136582026, 17874942046, 17612466256, 17349145147, 17084989817, 16819969342, 16554073427, 16287291517,
  16019612718, 15751048326, 15481564311, 15211148801, 14939789590, 14667508403, 14394276072, 14120027194, 13844802299, 13568574892,
  13291307837, 13013026971, 12733672110, 12453278653, 12171772178, 11889173859, 11605454875, 11320594373, 11034576411, 10747376681,
  10458969669, 10169336441, 9878453321, 9586295766, 9292840005, 8998053679, 8701932698, 8404421674, 8105488717, 7805100203,
  7503220326, 7199810814, 6894831802, 6588239642, 6279988805, 5970029841, 5658321177, 5344790809, 5029376781, 4712011885,
  4392622395, 4071127385, 3747438154, 3421455816, 3093074419, 2762162391, 2428578171, 2092158888, 1752713933, 1410019354,
  1063801341, 713724534, 359361305, 0]

private def c170_out : List Nat :=
[0, 299559267, 598518688, 896878237, 1194637890, 1491797623, 1788357411, 2084317229, 2379677053, 2674436858,
  2968596621, 3262156316, 3555115920, 3847475409, 4139234758, 4430393943, 4720952941, 5010911727, 5300270277, 5589028568,
  5877186576, 6164744277, 6451701647, 6738058663, 7023815301, 7308971538, 7593527350, 7877482713, 8160837604, 8443592000,
  8725745878, 9007299215, 9288251987, 9568604171, 9848355744, 10127506684, 10406056967, 10684006570, 10961355471, 11238103647,
  11514251075, 11789797732, 12064743596, 12339088645, 12612832856, 12885976206, 13158518673, 13430460235, 13701800870, 13972540556,
  14242679270, 14512216991, 14781153697, 15049489365, 15317223974, 15584357503, 15850889929, 16116821231, 16382151388, 16646880378,
  16911008179, 17174534771, 17437460132, 17699784241, 17961507077, 18222628618, 18483148844, 18743067734, 19002385268, 19261101424,
  19519216183, 19776729523, 20033641424, 20289951866, 20545660828, 20800768291, 21055274234, 21309178637, 21562481481, 21815182745,
  22067282410, 22318780456, 22569676863, 22819971612, 23069664684, 23318756060, 23567245720, 23815133645, 24062419816, 24309104215,
  24555186822, 24800667619, 25045546587, 25289823708, 25533498963, 25776572334, 26019043803, 26260913352, 26502180962, 26742846616,
  26982910296, 27222371985, 27461231665, 27699489318, 27937144927, 28174198475, 28410649944, 28646499318, 28881746579, 29116391711,
  29350434697, 29583875520, 29816714164, 30048950613, 30280584850, 30511616858, 30742046622, 30971874126, 31201099354, 31429722290,
  31657742918, 31885161222, 32111977188, 32338190799, 32563802041, 32788810898, 33013217355, 33237021397, 33460223009, 33682822176,
  33904818883, 34126213116, 34347004860, 34567194100, 34786780822, 35005765012, 35224146655, 35441925737, 35659102244, 35875676162,
  36091647477, 36307016175, 36521782242, 36735945664, 36949506427, 37162464518, 37374819923, 37586572628, 37797722619, 38008269883,
  38218214406, 38427556174, 38636295174, 38844431393, 39051964816, 39258895430, 39465223222, 39670948178, 39876070284, 40080589527,
  40284505894, 40487819370, 40690529942, 40892637597, 41094142321, 41295044100, 41495342921, 41695038770, 41894131634, 42092621499,
  42290508351, 42487792177, 42684472963, 42880550696, 43076025362, 43270896947, 43465165438, 43658830822, 43851893085, 44044352213,
  44236208193, 44427461012, 44618110656, 44808157111, 44997600365, 45186440404, 45374677215, 45562310784, 45749341099, 45935768146,
  46121591912, 46306812385, 46491429551, 46675443397, 46858853911, 47041661080, 47223864892, 47405465333, 47586462392, 47766856056,
  47946646313, 48125833150, 48304416556, 48482396518, 48659773025, 48836546065, 49012715626, 49188281697, 49363244267, 49537603324,
  49711358858, 49884510857, 50057059311, 50229004209, 50400345540, 50571083294, 50741217461, 50910748031, 51079674994, 51247998340,
  51415718060, 51582834145, 51749346585, 51915255372, 52080560496, 52245261949, 52409359723, 52572853809, 52735744200, 52898030887,
  53059713863, 53220793121, 53381268653, 53541140452, 53700408512, 53859072826, 54017133387, 54174590190, 54331443228, 54487692496,
  54643337988, 54798379699, 54952817624, 55106651758, 55259882096, 55412508634, 55564531368, 55715950293, 55866765406, 56016976704,
  56166584183, 56315587840, 56463987672, 56611783677, 56758975852, 56905564195, 57051548704, 57196929377, 57341706212, 57485879208,
  57629448364, 57772413679, 57914775152, 58056532782, 58197686568, 58338236511, 58478182610, 58617524866, 58756263278, 58894397847,
  59031928573, 59168855457, 59305178500, 59440897703, 59576013067, 59710524592, 59844432281, 59977736134, 60110436153, 60242532339,
  60374024694, 60504913220, 60635197918, 60764878790, 60893955838, 61022429063, 61150298467, 61277564052, 61404225819, 61530283770,
  61655737907, 61780588231, 61904834744, 62028477447, 62151516341, 62273951427, 62395782706, 62517010179, 62637633847, 62757653709,
  62877069766, 62995882017, 63114090462, 63231695100, 63348695930, 63465092950, 63580886159, 63696075554, 63810661132, 63924642890,
  64038020824, 64150794930, 64262965203, 64374531637, 64485494226, 64595852963, 64705607840, 64814758849, 64923305980, 65031249223,
  65138588568, 65245324003, 65351455517, 65456983097, 65561906731, 65666226406, 65769942108, 65873053824, 65975561540, 66077465242,
  66178764917, 66279460550, 66379552127, 66479039633, 66577923055, 66676202378, 66773877589, 66870948673, 66967415617, 67063278408,
  67158537032, 67253191477, 67347241729, 67440687777, 67533529608, 67625767211, 67717400575, 67808429689, 67898854543, 67988675128,
  68077891434, 68166503453, 68254511176, 68341914596, 68428713706, 68514908499, 68600498970, 68685485114, 68769866927, 68853644405,
  68936817544, 69019386343, 69101350799, 69182710912, 69263466682, 69343618109, 69423165195, 69502107941, 69580446351, 69658180428,
  69735310176, 69811835601, 69887756708, 69963073505, 70037785998, 70111894196, 70185398108, 70258297744, 70330593115, 70402284232,
  70473371107, 70543853753, 70613732184, 70683006414, 70751676459, 70819742334, 70887204057, 70954061645, 71020315116, 71085964488,
  71151009782, 71215451018, 71279288217, 71342521400, 71405150590, 71467175810, 71528597083, 71589414434, 71649627887, 71709237468,
  71768243203, 71826645119, 71884443242, 71941637601, 71998228223, 72054215137, 72109598373, 72164377960, 72218553928, 72272126307,
  72325095129, 72377460424, 72429222224, 72480380560, 72530935465, 72580886970, 72630235108, 72678979911, 72727121412, 72774659643,
  72821594637, 72867926426, 72913655043, 72958780520, 73003302890, 73047222184, 73090538435, 73133251674, 73175361932, 73216869240,
  73257773629, 73298075128, 73337773768, 73376869577, 73415362583, 73453252814, 73490540298, 73527225060, 73563307125, 73598786518,
  73633663262, 73667937380, 73701608892, 73734677819, 73767144180, 73799007992, 73830269271, 73860928032, 73890984289, 73920438052,
  73949289332, 73977538136, 74005184470, 74032228339, 74058669745, 74084508688, 74109745165, 74134379172, 74158410701, 74181839743,
  74204666286, 74226890314, 74248511810, 74269530752, 74289947116, 74309760874, 74328971995, 74347580444, 74365586183, 74382989169,
  74399789356, 74415986693, 74431581125, 74446572591, 74460961027, 74474746362, 74487928521, 74500507423, 74512482981, 74523855102,
  74534623685, 74544788624, 74554349804, 74563307104, 74571660393, 74579409532, 74586554372, 74593094773, 74599030605, 74604361748,
  74609088095, 74613209546, 74616726010, 74619637405, 74621943655, 74623644694, 74624740462, 74625230907, 74625115985, 74624395658,
  74623069895, 74621138673, 74618601976, 74615459793, 74611712120, 74607358960, 74602400321, 74596836217, 74590666669, 74583891702,
  74576511348, 74568525643, 74559934632, 74550738362, 74540936886, 74530530262, 74519518553, 74507901826, 74495680153, 74482853609,
  74469422273, 74455386229, 74440745565, 74425500371, 74409650742, 74393196777, 74376138576, 74358476245, 74340209891, 74321339626,
  74301865563, 74281787817, 74261106508, 74239821758, 74217933692, 74195442434, 74172348112, 74148650855, 74124350794, 74099448062,
  74073942793, 74047835123, 74021125188, 73993813126, 73965899076, 73937383177, 73908265569, 73878546393, 73848225791, 73817303903,
  73785780871, 73753656837, 73720931942, 73687606326, 73653680131, 73619153496, 73584026561, 73548299464, 73511972343, 73475045334,
  73437518573, 73399392194, 73360666328, 73321341106, 73281416657, 73240893108, 73199770584, 73158049210, 73115729115, 73072810424,
  73029293260, 72985177742, 72940463986, 72895152105, 72849242207, 72802734396, 72755628775, 72707925444, 72659624497, 72610726023,
  72561230107, 72511136828, 72460446260, 72409158472, 72357273528, 72304791486, 72251712397, 72198036307, 72143763255, 72088893275,
  72033426393, 71977362629, 71920701997, 71863444505, 71805590152, 71747138931, 71688090825, 71628445810, 71568203852, 71507364911,
  71445928936, 71383895866, 71321265632, 71258038155, 71194213346, 71129791106, 71064771324, 70999153879, 70932938640, 70866125464,
  70798714194, 70730704663, 70662096690, 70592890082, 70523084631, 70452680117, 70381676304, 70310072943, 70237869769, 70165066502,
  70091662845, 70017658485, 69943053091, 69867846316, 69792037793, 69715627136, 69638613941, 69560997782, 69482778213, 69403954766,
  69324526950, 69244494252, 69163856132, 69082612026, 69000761342, 68918303461, 68835237735, 68751563485, 68667280001, 68582386538,
  68496882317, 68410766522, 68324038297, 68236696744, 68148740922, 68060169842, 67970982466, 67881177700, 67790754393, 67699711331,
  67608047230, 67515760731, 67422850391, 67329314671, 67235151923, 67140360368, 67044941424, 66948896490, 66852227309, 66754935774,
  66657023211, 66558490928, 66459340189, 66359572266, 66259188411, 66158189859, 66056577826, 65954353484, 65851518012, 65748072570,
  65644018301, 65539356329, 65434087732, 65328213544, 65221734833, 65114652703, 65006968132, 64898682049, 64789795477, 64680309392,
  64570224779, 64459542744, 64348264178, 64236389923, 64123920831, 64010857793, 63897201623, 63782953116, 63668113048, 63552682175,
  63436661234, 63320050973, 63202852121, 63085065356, 62966691337, 62847730735, 62728184200, 62608052426, 62487336023, 62366035487,
  62244151356, 62121684150, 61998634918, 61875003678, 61750790919, 61625997111, 61500622703, 61374668123, 61248133778, 61121020053,
  60993327312, 60865055864, 60736206031, 60606778113, 60476772387, 60346189110, 60215028515, 60083290778, 59950976087, 59818084609,
  59684616487, 59550571841, 59415950730, 59280753227, 59144979381, 59008629218, 58871702739, 58734199921, 58596120715, 58457465047,
  58318232778, 58178423783, 58038037912, 57897074989, 57755534810, 57613417145, 57470722252, 57327450791, 57183602351, 57039176579,
  56894173006, 56748591133, 56602430521, 56455690610, 56308370809, 56160471055, 56011990689, 55862929021, 55713285327, 55563058849,
  55412248796, 55260854342, 55108874726, 54956309050, 54803156379, 54649415739, 54495086226, 54340166789, 54184656338, 54028553852,
  53871858156, 53714568374, 53556683357, 53398201799, 53239122346, 53079443599, 52919164110, 52758282506, 52596797240, 52434706713,
  52272009274, 52108703217, 51944786913, 51780258542, 51615116225, 51449358023, 51282982134, 51115986597, 50948369078, 50780127494,
  50611259619, 50441763021, 50271635435, 50100874255, 49929477099, 49757441161, 49584763775, 49411442123, 49237473280, 49062854244,
  48887581888, 48711652953, 48535064089, 48357811825, 48179892567, 48001302602, 47822038049, 47642095025, 47461469344, 47280156657,
  47098152444, 46915451999, 46732050420, 46547942599, 46363123202, 46177586657, 45991327135, 45804338596, 45616614613, 45428148432,
  45238932943, 45048960644, 44858223601, 44666713406, 44474421118, 44281337225, 44087451498, 43892752935, 43697229640, 43500868667,
  43303655827, 43105575406, 42906609808, 42706739026, 42505938984, 42304751141, 42103173757, 41901266671, 41699057128, 41496450708,
  41293445608, 41090035739, 40886223527, 40682007112, 40477384613, 40272354131, 40066909357, 39861052743, 39654782329, 39448096132,
  39240992151, 39033463841, 38825504571, 38617121385, 38408321409, 38199084031, 37989402393, 37779293043, 37568749088, 37357773068,
  37146386673, 36934554127, 36722268286, 36509531641, 36296351621, 36082716020, 35868622408, 35654068316, 35439051267, 35223568742,
  35007623294, 34791212375, 34574328231, 34356968206, 34139134888, 33920825588, 33702048227, 33482789422, 33263030187, 33042778460,
  32822031358, 32600879573, 32379148802, 32156919328, 31934188137, 31710952172, 31487208336, 31262953487, 31038184440, 30812897965,
  30587084885, 30360747783, 30133883288, 29906487979, 29678558386, 29450090985, 29221076011, 28991516032, 28761407363, 28530746275,
  28299528956, 28067745079, 27835397200, 27602481350, 27368993470, 27134929447, 26900285101, 26665056185, 26429238378, 26192820360,
  25955804600, 25718186555, 25479961601, 25241125033, 25001672065, 24761685597, 24521234002, 24280135935, 24038401003, 23796008922,
  23552954185, 23309246573, 23064864992, 22819803642, 22574151633, 22327807766, 22080765853, 21833019611, 21584562595, 21335388242,
  21085489866, 20834877758, 20583527746, 20331432701, 20078585298, 19824996083, 19570639366, 19315507348, 19059610728, 18802922558,
  18545492021, 18287272246, 18028234968, 17768371169, 17507671560, 17246126633, 16983747485, 16720503191, 16456383457, 16191377729,
  15925475111, 15658686900, 15390979066, 15122339737, 14852756708, 14582251703, 14310795553, 14038322857, 13764874143, 13490422917,
  13214932044, 12938427359, 12660848679, 12382231403, 12102501109, 11821678971, 11539736168, 11256651847, 10972410066, 10686986517,
  10400355687, 10112498640, 9823391701, 9533010327, 9241330748, 8948320603, 8653975803, 8358240960, 8061084184, 7762471851,
  7462368155, 7160734824, 6857531993, 6552716014, 6246241359, 5938058576, 5628126093, 5316371907, 5002734060, 4687145345,
  4369532036, 4049813208, 3727900158, 3403694001, 3077088785, 2747952939, 2416144900, 2081501798, 1743833025, 1402914627,
  1058472796, 710172171, 357585124, 0]

private def c171_out : List Nat :=
[0, 297503795, 594411283, 890722448, 1186437274, 1481555744, 1776077842, 2070003551, 2363332855, 2656065738,
  2948202183, 3239742174, 3530685695, 3821032729, 4110783260, 4399937272, 4688494749, 4976455675, 5263820033, 5550587808,
  5836758983, 6122333543, 6407311471, 6691692752, 6975477369, 7258665307, 7541256550, 7823251081, 8104648885, 8385449947,
  8665654250, 8945261779, 9224272518, 9502686451, 9780503563, 10057723838, 10334347260, 10610373814, 10885803484, 11160636255,
  11434872111, 11708511037, 11981553018, 12253998038, 12525846082, 12797097134, 13067751179, 13337808203, 13607268189, 13876131123,
  14144396990, 14412065775, 14679137462, 14945612037, 15211489484, 15476769789, 15741452937, 16005538913, 16269027703, 16531919292,
  16794213665, 17055910807, 17317010704, 17577513341, 17837418704, 18096726779, 18355437551, 18613551006, 18871067129, 19127985907,
  19384307325, 19640031369, 19895158025, 20149687279, 20403619117, 20656953526, 20909690491, 21161829999, 21413372036, 21664316589,
  21914663643, 22164413186, 22413565204, 22662119684, 22910076612, 23157435975, 23404197760, 23650361954, 23895928544, 24140897517,
  24385268860, 24629042560, 24872218604, 25114796980, 25356777675, 25598160676, 25838945971, 26079133548, 26318723394, 26557715497,
  26796109845, 27033906426, 27271105228, 27507706238, 27743709445, 27979114837, 28213922402, 28448132129, 28681744005, 28914758020,
  29147174162, 29378992419, 29610212780, 29840835234, 30070859769, 30300286375, 30529115040, 30757345754, 30984978505, 31212013283,
  31438450076, 31664288874, 31889529666, 32114172442, 32338217191, 32561663902, 32784512565, 33006763170, 33228415706, 33449470163,
  33669926530, 33889784797, 34109044954, 34327706991, 34545770898, 34763236664, 34980104280, 35196373735, 35412045020, 35627118124,
  35841593037, 36055469749, 36268748250, 36481428531, 36693510581, 36904994390, 37115879948, 37326167245, 37535856271, 37744947015,
  37953439468, 38161333619, 38368629459, 38575326977, 38781426162, 38986927005, 39191829495, 39396133621, 39599839374, 39802946743,
  40005455717, 40207366286, 40408678439, 40609392166, 40809507456, 41009024298, 41207942682, 41406262597, 41603984033, 41801106979,
  41997631423, 42193557356, 42388884766, 42583613642, 42777743974, 42971275751, 43164208962, 43356543596, 43548279643, 43739417091,
  43929955930, 44119896149, 44309237737, 44497980684, 44686124978, 44873670609, 45060617566, 45246965839, 45432715417, 45617866289,
  45802418445, 45986371874, 46169726566, 46352482510, 46534639696, 46716198114, 46897157754, 47077518605, 47257280658, 47436443902,
  47615008328, 47792973926, 47970340686, 48147108598, 48323277653, 48498847842, 48673819155, 48848191583, 49021965118, 49195139750,
  49367715470, 49539692270, 49711070141, 49881849074, 50052029062, 50221610096, 50390592168, 50558975270, 50726759395, 50893944535,
  51060530682, 51226517830, 51391905971, 51556695098, 51720885205, 51884476285, 52047468332, 52209861339, 52371655300, 52532850209,
  52693446061, 52853442850, 53012840571, 53171639219, 53329838788, 53487439274, 53644440672, 53800842978, 53956646188, 54111850297,
  54266455302, 54420461199, 54573867984, 54726675655, 54878884208, 55030493640, 55181503949, 55331915132, 55481727187, 55630940112,
  55779553904, 55927568562, 56074984085, 56221800471, 56368017718, 56513635826, 56658654793, 56803074619, 56946895304, 57090116847,
  57232739247, 57374762505, 57516186620, 57657011593, 57797237424, 57936864113, 58075891661, 58214320068, 58352149336, 58489379465,
  58626010456, 58762042310, 58897475028, 59032308611, 59166543061, 59300178379, 59433214566, 59565651624, 59697489554, 59828728357,
  59959368035, 60089408589, 60218850020, 60347692330, 60475935519, 60603579589, 60730624542, 60857070378, 60982917098, 61108164703,
  61232813193, 61356862569, 61480312831, 61603163979, 61725416013, 61847068932, 61968122736, 62088577424, 62208432995, 62327689447,
  62446346778, 62564404986, 62681864068, 62798724021, 62914984841, 63030646524, 63145709065, 63260172460, 63374036702, 63487301785,
  63599967701, 63712034443, 63823502002, 63934370368, 64044639531, 64154309480, 64263380203, 64371851688, 64479723923, 64586996894,
  64693670587, 64799744988, 64905220083, 65010095858, 65114372297, 65218049385, 65321127107, 65423605448, 65525484392, 65626763924,
  65727444029, 65827524691, 65927005895, 66025887625, 66124169867, 66221852606, 66318935827, 66415419516, 66511303659, 66606588242,
  66701273251, 66795358673, 66888844496, 66981730708, 67074017296, 67165704250, 67256791558, 67347279210, 67437167196, 67526455507,
  67615144134, 67703233069, 67790722304, 67877611833, 67963901649, 68049591746, 68134682119, 68219172764, 68303063677, 68386354855,
  68469046296, 68551137999, 68632629962, 68713522185, 68793814669, 68873507416, 68952600427, 69031093705, 69108987254, 69186281077,
  69262975180, 69339069569, 69414564251, 69489459233, 69563754522, 69637450128, 69710546060, 69783042329, 69854938946, 69926235922,
  69996933270, 70067031004, 70136529137, 70205427684, 70273726661, 70341426084, 70408525969, 70475026334, 70540927197, 70606228577,
  70670930493, 70735032966, 70798536016, 70861439664, 70923743932, 70985448842, 71046554418, 71107060683, 71166967661, 71226275376,
  71284983854, 71343093121, 71400603202, 71457514124, 71513825914, 71569538599, 71624652207, 71679166766, 71733082304, 71786398850,
  71839116432, 71891235080, 71942754822, 71993675688, 72043997708, 72093720911, 72142845326, 72191370983, 72239297911, 72286626140,
  72333355699, 72379486617, 72425018923, 72469952645, 72514287812, 72558024452, 72601162592, 72643702260, 72685643482, 72726986285,
  72767730694, 72807876734, 72847424430, 72886373804, 72924724880, 72962477679, 72999632223, 73036188531, 73072146622, 73107506514,
  73142268223, 73176431765, 73209997154, 73242964402, 73275333521, 73307104520, 73338277407, 73368852189, 73398828869, 73428207451,
  73456987935, 73485170320, 73512754602, 73539740775, 73566128832, 73591918761, 73617110550, 73641704183, 73665699641, 73689096902,
  73711895942, 73734096734, 73755699246, 73776703444, 73797109290, 73816916742, 73836125755, 73854736279, 73872748260, 73890161639,
  73906976353, 73923192335, 73938809511, 73953827803, 73968247127, 73982067393, 73995288505, 74007910360, 74019932849, 74031355856,
  74042179256, 74052402916, 74062026695, 74071050443, 74079474017, 74087297285, 74094520122, 74101142415, 74107164062, 74112584969,
  74117405051, 74121624229, 74125242434, 74128259602, 74130675678, 74132490614, 74133704368, 74134316907, 74134328203, 74133738235,
  74132546989, 74130754456, 74128360635, 74125365530, 74121769151, 74117571513, 74112772638, 74107372552, 74101371287, 74094768881,
  74087565377, 74079760823, 74071355272, 74062348782, 74052741414, 74042533235, 74031724315, 74020314728, 74008304553, 73995693871,
  73982482768, 73968671333, 73954259659, 73939247842, 73923635980, 73907424176, 73890612535, 73873201165, 73855190176, 73836579682,
  73817369797, 73797560641, 73777152334, 73756144997, 73734538755, 73712333732, 73689530055, 73666127853, 73642127255, 73617528393,
  73592331399, 73566536405, 73540143546, 73513152956, 73485564770, 73457379124, 73428596154, 73399215996, 73369238786, 73338664659,
  73307493752, 73275726200, 73243362138, 73210401700, 73176845019, 73142692228, 73107943459, 73072598842, 73036658506, 73000122579,
  72962991187, 72925264454, 72886942502, 72848025452, 72808513422, 72768406531, 72727704902, 72686408653, 72644517900, 72602032755,
  72558953328, 72515279724, 72471012045, 72426150388, 72380694850, 72334645523, 72288002494, 72240765846, 72192935657, 72144511999,
  72095494939, 72045884539, 71995680856, 71944883941, 71893493839, 71841510588, 71788934222, 71735764766, 71682002241, 71627646659,
  71572698028, 71517156349, 71461021615, 71404293811, 71346972915, 71289058895, 71230551712, 71171451318, 71111757656, 71051470659,
  70990590252, 70929116350, 70867048857, 70804387667, 70741132664, 70677283722, 70612840704, 70547803460, 70482171828, 70415945636,
  70349124696, 70281708811, 70213697767, 70145091339, 70075889287, 70006091356, 69935697276, 69864706762, 69793119513, 69720935212,
  69648153524, 69574774097, 69500796560, 69426220524, 69351045581, 69275271301, 69198897236, 69121922915, 69044347844, 68966171506,
  68887393360, 68808012839, 68728029350, 68647442273, 68566250957, 68484454723, 68402052859, 68319044621, 68235429230, 68151205870,
  68066373685, 67980931779, 67894879212, 67808214997, 67720938098, 67633047425, 67544541830, 67455420104, 67365680968, 67275323068,
  67184344968, 67092745137, 67000521936, 66907673596, 66814201516, 66720107075, 66625391634, 66530056897, 66434104717, 66337536384,
  66240353169, 66142556302, 66044147018, 65945126534, 65845496051, 65745256749, 65644409766, 65542956248, 65440897321, 65338234094,
  65234967659, 65131099061, 65026629301, 64921559416, 64815890478, 64709623433, 64602759180, 64495298710, 64387242968, 64278592909,
  64169349609, 64059513927, 63949086677, 63838068683, 63726460806, 63614263831, 63501478525, 63388105636, 63274145892, 63159600004,
  63044468692, 62928752657, 62812452551, 62695569008, 62578102671, 62460054165, 62341424157, 62222213232, 62102421861, 61982050558,
  61861099818, 61739570663, 61617463089, 61494777563, 61371514530, 61247674416, 61123257626, 60998264543, 60872695531, 60746550932,
  60619831032, 60492536131, 60364666507, 60236222417, 60107204097, 59977611759, 59847445558, 59716705662, 59585392218, 59453505350,
  59321045158, 59188011681, 59054404974, 58920225068, 58785471969, 58650145660, 58514246100, 58377773222, 58240726935, 58103107083,
  57964913524, 57826146091, 57686804591, 57546888804, 57406398484, 57265333871, 57123695604, 56981483256, 56838696461, 56695334734,
  56551397563, 56406884495, 56261794956, 56116128343, 55969884575, 55823062983, 55675662863, 55527683479, 55379124062, 55229983810,
  55080261885, 54929957514, 54779069789, 54627597764, 54475540456, 54322896950, 54169666186, 54015847064, 53861438553, 53706439472,
  53550848932, 53394665777, 53237888692, 53080516316, 52922547243, 52763980019, 52604813264, 52445045424, 52284674895, 52123700020,
  51962119088, 51799930464, 51637132325, 51473722787, 51309699907, 51145061881, 50979806743, 50813932158, 50647436040, 50480316161,
  50312570090, 50144195559, 49975189963, 49805550919, 49635275622, 49464361408, 49292805460, 49120604855, 48947756594, 48774257554,
  48600104481, 48425294028, 48249822730, 48073686999, 47896883129, 47719407246, 47541255475, 47362423639, 47182907400, 47002702249,
  46821803492, 46640206241, 46457905402, 46274895656, 46091171449, 45906726970, 45721556199, 45535652729, 45349009831, 45161620419,
  44973477020, 44784571730, 44594896172, 44404441441, 44213198065, 44021155856, 43828303858, 43634630228, 43440122077, 43244765282,
  43048544200, 42851441320, 42653436732, 42454506480, 42255190158, 42055486036, 41855392372, 41654969006, 41454243184, 41253120485,
  41051599106, 40849672958, 40647344466, 40444611771, 40241472993, 40037926231, 39833965178, 39629592285, 39424805592, 39219603116,
  39013982856, 38807938266, 38601462717, 38394563252, 38187246996, 37979493339, 37771295422, 37562669793, 37353609559, 37144117260,
  36934214586, 36723865761, 36513063641, 36301810717, 36090114418, 35877962538, 35665352647, 35452282276, 35238748948, 35024750144,
  34810288417, 34595361219, 34379960796, 34164084492, 33947734895, 33730909316, 33513615675, 33295840591, 33077565076, 32858797070,
  32639533689, 32419865625, 32199618575, 31978872822, 31757625352, 31535873108, 31313612993, 31090841865, 30867556539, 30643753785,
  30419424426, 30194571045, 29969190271, 29743278683, 29516832811, 29289849131, 29062317878, 28834241620, 28605616672, 28376439305,
  28146705707, 27916405551, 27685541393, 27454109264, 27222105105, 26989524803, 26756364178, 26522618983, 26288284896, 26053350599,
  25817818560, 25581684236, 25344943003, 25107590156, 24869620909, 24631118162, 24392150287, 24152535941, 23912284730, 23671376370,
  23429805354, 23187581463, 22944683603, 22701105974, 22456937686, 22212077539, 21966519347, 21720256825, 21473283530, 21225592897,
  20977178242, 20728049854, 20478183563, 20227572239, 19976208557, 19724103063, 19471230067, 19217581770, 18963168871, 18707964422,
  18452017605, 18195281551, 17937727993, 17679347915, 17420132027, 17160070820, 16899175392, 16637414819, 16374778806, 16111256798,
  15846837901, 15581533411, 15315309298, 15048153690, 14780054382, 14511033098, 14241060669, 13970071694, 13698106701, 13425139196,
  13151132044, 12876111080, 12600016121, 12322882566, 12044635993, 11765297576, 11484838494, 11203237894, 10920479834, 10636540006,
  10351392897, 10065019571, 9777396353, 9488498700, 9198302841, 8906776417, 8613915338, 8319664216, 8023991161, 7726862549,
  7428242574, 7128092964, 6826373854, 6523041596, 6218050662, 5911351600, 5602902838, 5292632373, 4980478247, 4666373253,
  4350243665, 4032008557, 3711579228, 3388856792, 3063735297, 2736083171, 2405758853, 2072599472, 1736414420, 1396979743,
  1054021633, 707204729, 356101403, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 993 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 863 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118537584 119456480 1000000 tailC_130_1024 863 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 805173953149 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    805173953149 * 918896 ^ 300 ≤ 8 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 8 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 993, (runPrimalTours 993 130 1024 300 (gsInitList180 993)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 993) (b := 130) (epsP := 1024) (s_sub_b := 863) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118537584) (bp := 119456480) (p := 918896) (q := 1000000)
    (D := 1000000000) (A := 805173953149) (B := 8) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 993 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 824) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 993 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 823) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 993 170 44000 5 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 823) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 993 170 44000 19 c169_out = c170_out := by
  have ha0 : runPrimalTours 993 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 993 170 44000 19 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 993 170 44000 t c169_out) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 993 170 44000 14 5 c169_out).trans
        ((congrArg (runPrimalTours 993 170 44000 5) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 993 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 822) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 993 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 993 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 295898523 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 993 W14_D_FIN W14_EPS_172 (runCone 993 w14OuterCone c171_out) = 295898523 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 295898523 D24 (67578848 * 67578848) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 993 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 993 993 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 993 993 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 993, (gsSchedUQ24_180 993 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 993 w14OuterStages = (runPrimalTours 993 171 W14_EPS_172 5 (runPrimalTours 993 170 W14_EPS_172 19 (runPrimalTours 993 169 W14_EPS_172 3 (runPrimalTours 993 130 W14_EPS_PRE 300 (gsInitList180 993))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 993 w14OuterStages = (runPrimalTours 993 171 44000 5 (runPrimalTours 993 170 44000 19 (runPrimalTours 993 169 44000 3 (runPrimalTours 993 130 1024 300 (gsInitList180 993))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 993, (runPrimalTours 993 169 44000 3 (runPrimalTours 993 130 1024 300 (gsInitList180 993))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 993, (runPrimalTours 993 170 44000 19 (runPrimalTours 993 169 44000 3 (runPrimalTours 993 130 1024 300 (gsInitList180 993)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 993 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 993) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 993) (le_refl 993)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 993) (le_refl 993)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 295898523 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 993 W14_D_FIN W14_EPS_172
            (runCone 993 w14OuterCone (gsSchedUQ24_180 993 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 993 W14_D_FIN W14_EPS_172 (runCone 993 w14OuterCone c171_out) := hmono_n
      _ = 295898523 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((295898523 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((67578848 * 67578848 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
