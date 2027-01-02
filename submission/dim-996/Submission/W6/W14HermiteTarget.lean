import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 996` Hermite Multiplier (`gamma = 69484860 / 10000 = 6948.486000`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x16 -> 171x7` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `296831754` (`gamma_exact = 6948.462059 <= 6948.486000`).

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
def W14_GAMMA_NUM : Nat := 69484860
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 16 W14_EPS_172
  , .primal 171 7 W14_EPS_172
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
[0, 2513258560, 5021465344, 7524620352, 10022723584, 12515775040, 15003774720, 17486722624, 19964618752, 22437463104,
  24905255680, 27367996480, 29825685504, 32278322752, 34725908224, 37168441920, 39605923840, 42038353984, 44465732352, 46888058944,
  49305333760, 51717556800, 54124728064, 56526847552, 58923915264, 61315931200, 63702895360, 66084807744, 68461668352, 70833477184,
  73200234240, 75561939520, 77918593024, 80270194752, 82616744704, 84958242880, 87294689280, 89626083904, 91952426752, 94273717824,
  96589957120, 98901144640, 101207280384, 103508364352, 105804396544, 108095376960, 110381305600, 112662182464, 114938007552, 117208780864,
  119474502400, 121735172160, 123990790144, 126241356352, 128486870784, 130727333440, 132962744320, 135193103424, 137418410752, 139638666304,
  141853870080, 144064022080, 146269122304, 148469170752, 150664167424, 152854112320, 155039005440, 157218846784, 159393636352, 161563374144,
  163728060160, 165887694400, 168042276864, 170191807552, 172336286464, 174475713600, 176610088960, 178739412544, 180863684352, 182982904384,
  185097072640, 187206189120, 189310253824, 191409266752, 193503227904, 195592137280, 197675994880, 199754800704, 201828554752, 203897257024,
  205960907520, 208019506240, 210073053184, 212121548352, 214164991744, 216203383360, 218236723200, 220265011264, 222288247552, 224306432064,
  226319564800, 228327645760, 230330674944, 232328652352, 234321577984, 236309451840, 238292273920, 240270044224, 242242762752, 244210429504,
  246173044480, 248130607680, 250083119104, 252030578752, 253972986624, 255910342720, 257842647040, 259769899584, 261692100352, 263609249344,
  265521346560, 267428392000, 269330385664, 271227327552, 273119217664, 275006056000, 276887842560, 278764577344, 280636260352, 282502891584,
  284364471040, 286220998720, 288072474624, 289918898752, 291760271104, 293596591680, 295427860480, 297254077504, 299075242752, 300891356224,
  302702417920, 304508427840, 306309385984, 308105292352, 309896146944, 311681949760, 313462700800, 315238400064, 317009047552, 318774643264,
  320535187200, 322290679360, 324041119744, 325786508352, 327526845184, 329262130240, 330992363520, 332717545024, 334437674752, 336152752704,
  337862778880, 339567753280, 341267675904, 342962546752, 344652365824, 346337133120, 348016848640, 349691512384, 351361124352, 353025684544,
  354685192960, 356339649600, 357989054464, 359633407552, 361272708864, 362906958400, 364536156160, 366160302144, 367779396352, 369393438784,
  371002429440, 372606368320, 374205255424, 375799090752, 377387874304, 378971606080, 380550286080, 382123914304, 383692490752, 385256015424,
  386814488320, 388367909440, 389916278784, 391459596352, 392997862144, 394531076160, 396059238400, 397582348864, 399100407552, 400613414464,
  402121369600, 403624272960, 405122124544, 406614924352, 408102672384, 409585368640, 411063013120, 412535605824, 414003146752, 415465635904,
  416923073280, 418375458880, 419822792704, 421265074752, 422702305024, 424134483520, 425561610240, 426983685184, 428400708352, 429812679744,
  431219599360, 432621467200, 434018283264, 435410047552, 436796760064, 438178420800, 439555029760, 440926586944, 442293092352, 443654545984,
  445010947840, 446362297920, 447708596224, 449049842752, 450386037504, 451717180480, 453043271680, 454364311104, 455680298752, 456991234624,
  458297118720, 459597951040, 460893731584, 462184460352, 463470137344, 464750762560, 466026336000, 467296857664, 468562327552, 469822745664,
  471078112000, 472328426560, 473573689344, 474813900352, 476049059584, 477279167040, 478504222720, 479724226624, 480939178752, 482149079104,
  483353927680, 484553724480, 485748469504, 486938162752, 488122804224, 489302393920, 490476931840, 491646417984, 492810852352, 493970234944,
  495124565760, 496273844800, 497418072064, 498557247552, 499691371264, 500820443200, 501944463360, 503063431744, 504177348352, 505286213184,
  506390026240, 507488787520, 508582497024, 509671154752, 510754760704, 511833314880, 512906817280, 513975267904, 515038666752, 516097013824,
  517150309120, 518198552640, 519241744384, 520279884352, 521312972544, 522341008960, 523363993600, 524381926464, 525394807552, 526402636864,
  527405414400, 528403140160, 529395814144, 530383436352, 531366006784, 532343525440, 533315992320, 534283407424, 535245770752, 536203082304,
  537155342080, 538102550080, 539044706304, 539981810752, 540913863424, 541840864320, 542762813440, 543679710784, 544591556352, 545498350144,
  546400092160, 547296782400, 548188420864, 549075007552, 549956542464, 550833025600, 551704456960, 552570836544, 553432164352, 554288440384,
  555139664640, 555985837120, 556826957824, 557663026752, 558494043904, 559320009280, 560140922880, 560956784704, 561767594752, 562573353024,
  563374059520, 564169714240, 564960317184, 565745868352, 566526367744, 567301815360, 568072211200, 568837555264, 569597847552, 570353088064,
  571103276800, 571848413760, 572588498944, 573323532352, 574053513984, 574778443840, 575498321920, 576213148224, 576922922752, 577627645504,
  578327316480, 579021935680, 579711503104, 580396018752, 581075482624, 581749894720, 582419255040, 583083563584, 583742820352, 584397025344,
  585046178560, 585690280000, 586329329664, 586963327552, 587592273664, 588216168000, 588835010560, 589448801344, 590057540352, 590661227584,
  591259863040, 591853446720, 592441978624, 593025458752, 593603887104, 594177263680, 594745588480, 595308861504, 595867082752, 596420252224,
  596968369920, 597511435840, 598049449984, 598582412352, 599110322944, 599633181760, 600150988800, 600663744064, 601171447552, 601674099264,
  602171699200, 602664247360, 603151743744, 603634188352, 604111581184, 604583922240, 605051211520, 605513449024, 605970634752, 606422768704,
  606869850880, 607311881280, 607748859904, 608180786752, 608607661824, 609029485120, 609446256640, 609857976384, 610264644352, 610666260544,
  611062824960, 611454337600, 611840798464, 612222207552, 612598564864, 612969870400, 613336124160, 613697326144, 614053476352, 614404574784,
  614750621440, 615091616320, 615427559424, 615758450752, 616084290304, 616405078080, 616720814080, 617031498304, 617337130752, 617637711424,
  617933240320, 618223717440, 618509142784, 618789516352, 619064838144, 619335108160, 619600326400, 619860492864, 620115607552, 620365670464,
  620610681600, 620850640960, 621085548544, 621315404352, 621540208384, 621759960640, 621974661120, 622184309824, 622388906752, 622588451904,
  622782945280, 622972386880, 623156776704, 623336114752, 623510401024, 623679635520, 623843818240, 624002949184, 624157028352, 624306055744,
  624450031360, 624588955200, 624722827264, 624851647552, 624975416064, 625094132800, 625207797760, 625316410944, 625419972352, 625518481984,
  625611939840, 625700345920, 625783700224, 625862002752, 625935253504, 626003452480, 626066599680, 626124695104, 626177738752, 626225730624,
  626268670720, 626306559040, 626339395584, 626367180352, 626389913344, 626407594560, 626420224000, 626427801664, 626430327552, 626427801664,
  626420224000, 626407594560, 626389913344, 626367180352, 626339395584, 626306559040, 626268670720, 626225730624, 626177738752, 626124695104,
  626066599680, 626003452480, 625935253504, 625862002752, 625783700224, 625700345920, 625611939840, 625518481984, 625419972352, 625316410944,
  625207797760, 625094132800, 624975416064, 624851647552, 624722827264, 624588955200, 624450031360, 624306055744, 624157028352, 624002949184,
  623843818240, 623679635520, 623510401024, 623336114752, 623156776704, 622972386880, 622782945280, 622588451904, 622388906752, 622184309824,
  621974661120, 621759960640, 621540208384, 621315404352, 621085548544, 620850640960, 620610681600, 620365670464, 620115607552, 619860492864,
  619600326400, 619335108160, 619064838144, 618789516352, 618509142784, 618223717440, 617933240320, 617637711424, 617337130752, 617031498304,
  616720814080, 616405078080, 616084290304, 615758450752, 615427559424, 615091616320, 614750621440, 614404574784, 614053476352, 613697326144,
  613336124160, 612969870400, 612598564864, 612222207552, 611840798464, 611454337600, 611062824960, 610666260544, 610264644352, 609857976384,
  609446256640, 609029485120, 608607661824, 608180786752, 607748859904, 607311881280, 606869850880, 606422768704, 605970634752, 605513449024,
  605051211520, 604583922240, 604111581184, 603634188352, 603151743744, 602664247360, 602171699200, 601674099264, 601171447552, 600663744064,
  600150988800, 599633181760, 599110322944, 598582412352, 598049449984, 597511435840, 596968369920, 596420252224, 595867082752, 595308861504,
  594745588480, 594177263680, 593603887104, 593025458752, 592441978624, 591853446720, 591259863040, 590661227584, 590057540352, 589448801344,
  588835010560, 588216168000, 587592273664, 586963327552, 586329329664, 585690280000, 585046178560, 584397025344, 583742820352, 583083563584,
  582419255040, 581749894720, 581075482624, 580396018752, 579711503104, 579021935680, 578327316480, 577627645504, 576922922752, 576213148224,
  575498321920, 574778443840, 574053513984, 573323532352, 572588498944, 571848413760, 571103276800, 570353088064, 569597847552, 568837555264,
  568072211200, 567301815360, 566526367744, 565745868352, 564960317184, 564169714240, 563374059520, 562573353024, 561767594752, 560956784704,
  560140922880, 559320009280, 558494043904, 557663026752, 556826957824, 555985837120, 555139664640, 554288440384, 553432164352, 552570836544,
  551704456960, 550833025600, 549956542464, 549075007552, 548188420864, 547296782400, 546400092160, 545498350144, 544591556352, 543679710784,
  542762813440, 541840864320, 540913863424, 539981810752, 539044706304, 538102550080, 537155342080, 536203082304, 535245770752, 534283407424,
  533315992320, 532343525440, 531366006784, 530383436352, 529395814144, 528403140160, 527405414400, 526402636864, 525394807552, 524381926464,
  523363993600, 522341008960, 521312972544, 520279884352, 519241744384, 518198552640, 517150309120, 516097013824, 515038666752, 513975267904,
  512906817280, 511833314880, 510754760704, 509671154752, 508582497024, 507488787520, 506390026240, 505286213184, 504177348352, 503063431744,
  501944463360, 500820443200, 499691371264, 498557247552, 497418072064, 496273844800, 495124565760, 493970234944, 492810852352, 491646417984,
  490476931840, 489302393920, 488122804224, 486938162752, 485748469504, 484553724480, 483353927680, 482149079104, 480939178752, 479724226624,
  478504222720, 477279167040, 476049059584, 474813900352, 473573689344, 472328426560, 471078112000, 469822745664, 468562327552, 467296857664,
  466026336000, 464750762560, 463470137344, 462184460352, 460893731584, 459597951040, 458297118720, 456991234624, 455680298752, 454364311104,
  453043271680, 451717180480, 450386037504, 449049842752, 447708596224, 446362297920, 445010947840, 443654545984, 442293092352, 440926586944,
  439555029760, 438178420800, 436796760064, 435410047552, 434018283264, 432621467200, 431219599360, 429812679744, 428400708352, 426983685184,
  425561610240, 424134483520, 422702305024, 421265074752, 419822792704, 418375458880, 416923073280, 415465635904, 414003146752, 412535605824,
  411063013120, 409585368640, 408102672384, 406614924352, 405122124544, 403624272960, 402121369600, 400613414464, 399100407552, 397582348864,
  396059238400, 394531076160, 392997862144, 391459596352, 389916278784, 388367909440, 386814488320, 385256015424, 383692490752, 382123914304,
  380550286080, 378971606080, 377387874304, 375799090752, 374205255424, 372606368320, 371002429440, 369393438784, 367779396352, 366160302144,
  364536156160, 362906958400, 361272708864, 359633407552, 357989054464, 356339649600, 354685192960, 353025684544, 351361124352, 349691512384,
  348016848640, 346337133120, 344652365824, 342962546752, 341267675904, 339567753280, 337862778880, 336152752704, 334437674752, 332717545024,
  330992363520, 329262130240, 327526845184, 325786508352, 324041119744, 322290679360, 320535187200, 318774643264, 317009047552, 315238400064,
  313462700800, 311681949760, 309896146944, 308105292352, 306309385984, 304508427840, 302702417920, 300891356224, 299075242752, 297254077504,
  295427860480, 293596591680, 291760271104, 289918898752, 288072474624, 286220998720, 284364471040, 282502891584, 280636260352, 278764577344,
  276887842560, 275006056000, 273119217664, 271227327552, 269330385664, 267428392000, 265521346560, 263609249344, 261692100352, 259769899584,
  257842647040, 255910342720, 253972986624, 252030578752, 250083119104, 248130607680, 246173044480, 244210429504, 242242762752, 240270044224,
  238292273920, 236309451840, 234321577984, 232328652352, 230330674944, 228327645760, 226319564800, 224306432064, 222288247552, 220265011264,
  218236723200, 216203383360, 214164991744, 212121548352, 210073053184, 208019506240, 205960907520, 203897257024, 201828554752, 199754800704,
  197675994880, 195592137280, 193503227904, 191409266752, 189310253824, 187206189120, 185097072640, 182982904384, 180863684352, 178739412544,
  176610088960, 174475713600, 172336286464, 170191807552, 168042276864, 165887694400, 163728060160, 161563374144, 159393636352, 157218846784,
  155039005440, 152854112320, 150664167424, 148469170752, 146269122304, 144064022080, 141853870080, 139638666304, 137418410752, 135193103424,
  132962744320, 130727333440, 128486870784, 126241356352, 123990790144, 121735172160, 119474502400, 117208780864, 114938007552, 112662182464,
  110381305600, 108095376960, 105804396544, 103508364352, 101207280384, 98901144640, 96589957120, 94273717824, 91952426752, 89626083904,
  87294689280, 84958242880, 82616744704, 80270194752, 77918593024, 75561939520, 73200234240, 70833477184, 68461668352, 66084807744,
  63702895360, 61315931200, 58923915264, 56526847552, 54124728064, 51717556800, 49305333760, 46888058944, 44465732352, 42038353984,
  39605923840, 37168441920, 34725908224, 32278322752, 29825685504, 27367996480, 24905255680, 22437463104, 19964618752, 17486722624,
  15003774720, 12515775040, 10022723584, 7524620352, 5021465344, 2513258560, 0]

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
[0, 358526626, 716333747, 1073421363, 1429789474, 1785438080, 2140367181, 2494576777, 2848066868, 3200837454,
  3552888535, 3904220111, 4254832182, 4604724748, 4953897809, 5302351365, 5650085416, 5997099962, 6343395003, 6688970539,
  7033826570, 7377963096, 7721380117, 8064077633, 8406055645, 8747314152, 9087853154, 9427672651, 9766772643, 10105153130,
  10442814112, 10779755589, 11115977561, 11451480028, 11786262990, 12120326448, 12453670401, 12786294849, 13118199792, 13449385230,
  13779851163, 14109597591, 14438624514, 14766931932, 15094519845, 15421388253, 15747537156, 16072966554, 16397676447, 16721666835,
  17044937718, 17367489096, 17689320969, 18010433337, 18330826200, 18650499558, 18969453411, 19287687759, 19605202601, 19921997938,
  20238073770, 20553430097, 20868066919, 21181984235, 21495182046, 21807660352, 22119419153, 22430458448, 22740778238, 23050378523,
  23359259302, 23667420576, 23974862345, 24281584608, 24587587366, 24892870618, 25197434365, 25501278607, 25804403343, 26106808574,
  26408494299, 26709460519, 27009707233, 27309234442, 27608042145, 27906130343, 28203499035, 28500148222, 28796077903, 29091288079,
  29385778749, 29679549914, 29972601573, 30264933727, 30556546375, 30847439518, 31137613155, 31427067287, 31715801914, 32003817035,
  32291112651, 32577688762, 32863545367, 33148682467, 33433100062, 33716798152, 33999776736, 34282035815, 34563575389, 34844395458,
  35124496022, 35403877081, 35682538635, 35960480685, 36237703230, 36514206270, 36789989805, 37065053835, 37339398361, 37613023382,
  37885928899, 38158114911, 38429581419, 38700328422, 38970355921, 39239663915, 39508252405, 39776121391, 40043270872, 40309700849,
  40575411322, 40840402291, 41104673756, 41368225716, 41631058172, 41893171124, 42154564572, 42415238516, 42675192956, 42934427892,
  43192943324, 43450739252, 43707815676, 43964172596, 44219810012, 44474727923, 44728926330, 44982405233, 45235164632, 45487204527,
  45738524917, 45989125803, 46239007185, 46488169062, 46736611435, 46984334303, 47231337667, 47477621526, 47723185880, 47968030729,
  48212156074, 48455561914, 48698248249, 48940215078, 49181462402, 49421990221, 49661798535, 49900887343, 50139256646, 50376906443,
  50613836734, 50850047519, 51085538798, 51320310571, 51554362838, 51787695599, 52020308853, 52252202601, 52483376842, 52713831577,
  52943566805, 53172582526, 53400878740, 53628455447, 53855312647, 54081450340, 54306868526, 54531567205, 54755546377, 54978806041,
  55201346198, 55423166847, 55644267989, 55864649623, 56084311750, 56303254369, 56521477481, 56738981085, 56955765182, 57171829771,
  57387174853, 57601800427, 57815706494, 58028893054, 58241360107, 58453107653, 58664135692, 58874444224, 59084033249, 59292902767,
  59501052779, 59708483284, 59915194283, 60121185776, 60326457763, 60531010245, 60734843221, 60937956692, 61140350658, 61342025119,
  61542980076, 61743215529, 61942731478, 62141527923, 62339604864, 62536962302, 62733600237, 62929518669, 63124717599, 63319197027,
  63512956953, 63705997377, 63898318300, 64089919722, 64280801643, 64470964063, 64660406982, 64849130401, 65037134320, 65224418739,
  65410983658, 65596829078, 65781954998, 65966361419, 66150048341, 66333015764, 66515263687, 66696792111, 66877601036, 67057690462,
  67237060389, 67415710817, 67593641746, 67770853175, 67947345105, 68123117535, 68298170466, 68472503897, 68646117827, 68819012257,
  68991187186, 69162642614, 69333378541, 69503394966, 69672691889, 69841269310, 70009127228, 70176265643, 70342684554, 70508383961,
  70673363864, 70837624261, 71001165153, 71163986539, 71326088418, 71487470790, 71648133655, 71808077011, 71967300859, 72125805197,
  72283590026, 72440655344, 72597001151, 72752627447, 72907534231, 73061721502, 73215189260, 73367937504, 73519966234, 73671275450,
  73821865151, 73971735336, 74120886005, 74269317158, 74417028794, 74564020913, 74710293514, 74855846598, 75000680164, 75144794211,
  75288188740, 75430863750, 75572819242, 75714055215, 75854571669, 75994368604, 76133446020, 76271803918, 76409442297, 76546361158,
  76682560501, 76818040326, 76952800634, 77086841425, 77220162700, 77352764459, 77484646702, 77615809431, 77746252646, 77875976347,
  78004980536, 78133265213, 78260830380, 78387676037, 78513802185, 78639208826, 78763895960, 78887863589, 79011111714, 79133640336,
  79255449457, 79376539078, 79496909200, 79616559825, 79735490955, 79853702590, 79971194733, 80087967384, 80204020546, 80319354220,
  80433968407, 80547863109, 80661038327, 80773494064, 80885230320, 80996247097, 81106544396, 81216122219, 81324980567, 81433119441,
  81540538843, 81647238773, 81753219232, 81858480221, 81963021741, 82066843792, 82169946375, 82272329489, 82373993135, 82474937313,
  82575162022, 82674667262, 82773453033, 82871519333, 82968866162, 83065493518, 83161401401, 83256589808, 83351058739, 83444808191,
  83537838163, 83630148652, 83721739657, 83812611175, 83902763204, 83992195741, 84080908783, 84168902328, 84256176373, 84342730915,
  84428565951, 84513681477, 84598077491, 84681753990, 84764710970, 84846948428, 84928466360, 85009264764, 85089343636, 85168702973,
  85247342771, 85325263028, 85402463740, 85478944904, 85554706517, 85629748576, 85704071078, 85777674020, 85850557400, 85922721215,
  85994165463, 86064890141, 86134895248, 86204180781, 86272746739, 86340593119, 86407719921, 86474127143, 86539814785, 86604782845,
  86669031323, 86732560219, 86795369532, 86857459263, 86918829412, 86979479980, 87039410967, 87098622375, 87157114205, 87214886459,
  87271939139, 87328272247, 87383885786, 87438779759, 87492954168, 87546409018, 87599144311, 87651160052, 87702456245, 87753032894,
  87802890005, 87852027582, 87900445630, 87948144155, 87995123163, 88041382660, 88086922653, 88131743147, 88175844150, 88219225668,
  88261887708, 88303830278, 88345053385, 88385557037, 88425341241, 88464406006, 88502751339, 88540377248, 88577283741, 88613470826,
  88648938512, 88683686806, 88717715717, 88751025252, 88783615420, 88815486228, 88846637683, 88877069793, 88906782565, 88935776006,
  88964050123, 88991604922, 89018440409, 89044556589, 89069953467, 89094631047, 89118589333, 89141828328, 89164348035, 89186148455,
  89207229590, 89227591439, 89247234001, 89266157274, 89284361255, 89301845939, 89318611321, 89334657393, 89349984147, 89364591573,
  89378479658, 89391648389, 89404097751, 89415827727, 89426838300, 89437129451, 89446701161, 89455553409, 89463686175, 89471099437,
  89477793173, 89483767362, 89489021980, 89493557006, 89497372416, 89500468189, 89502844302, 89504500733, 89505437461, 89505654465,
  89505151724, 89503929218, 89501986927, 89499324834, 89495942920, 89491841168, 89487019563, 89481478089, 89475216732, 89468235480,
  89460534320, 89452113242, 89442972236, 89433111294, 89422530409, 89411229575, 89399208788, 89386468045, 89373007344, 89358826685,
  89343926068, 89328305497, 89311964975, 89294904508, 89277124104, 89258623770, 89239403517, 89219463357, 89198803303, 89177423370,
  89155323573, 89132503931, 89108964462, 89084705187, 89059726128, 89034027308, 89007608751, 88980470484, 88952612533, 88924034927,
  88894737695, 88864720868, 88833984478, 88802528557, 88770353138, 88737458256, 88703843946, 88669510245, 88634457189, 88598684816,
  88562193164, 88524982271, 88487052177, 88448402920, 88409034541, 88368947079, 88328140574, 88286615067, 88244370596, 88201407202,
  88157724924, 88113323801, 88068203871, 88022365172, 87975807741, 87928531615, 87880536828, 87831823415, 87782391409, 87732240841,
  87681371741, 87629784137, 87577478056, 87524453523, 87470710560, 87416249187, 87361069422, 87305171279, 87248554771, 87191219908,
  87133166695, 87074395134, 87014905225, 86954696963, 86893770339, 86832125340, 86769761947, 86706680138, 86642879886, 86578361157,
  86513123913, 86447168108, 86380493692, 86313100607, 86244988788, 86176158162, 86106608650, 86036340164, 85965352606, 85893645871,
  85821219842, 85748074393, 85674209387, 85599624675, 85524320095, 85448295473, 85371550620, 85294085333, 85215899391, 85136992555,
  85057364605, 84977015340, 84895944575, 84814152141, 84731637886, 84648401673, 84564443386, 84479762920, 84394360184, 84308235102,
  84221387612, 84133817665, 84045525226, 83956510273, 83866772796, 83776312796, 83685130288, 83593225297, 83500597858, 83407248018,
  83313175834, 83218381373, 83122864710, 83026625930, 82929665127, 82831982404, 82733577869, 82634451641, 82534603844, 82434034610,
  82332744077, 82230732390, 82127999700, 82024546162, 81920371937, 81815477191, 81709862094, 81603526820, 81496471548, 81388696459,
  81280201742, 81170987600, 81061054235, 80950401853, 80839030659, 80726940859, 80614132659, 80500606265, 80386361883, 80271399722,
  80155719990, 80039322893, 79922208634, 79804377414, 79685829431, 79566564880, 79446583951, 79325886833, 79204473708, 79082344754,
  78959500145, 78835940049, 78711664628, 78586674038, 78460968429, 78334547947, 78207412732, 78079562914, 77950998616, 77821719951,
  77691727023, 77561019928, 77429598750, 77297463564, 77164614433, 77031051408, 76896774529, 76761783824, 76626079307, 76489660979,
  76352528828, 76214682829, 76076122938, 75936849098, 75796861234, 75656159255, 75514743052, 75372612498, 75229767448, 75086207735,
  74941933173, 74796943555, 74651238652, 74504818213, 74357681962, 74209829599, 74061260798, 73911975207, 73761972446, 73611252108,
  73459813754, 73307656917, 73154781096, 73001185757, 72846870331, 72691834212, 72536076756, 72379597277, 72222395049, 72064469300,
  71905819214, 71746443925, 71586342516, 71425514016, 71263957397, 71101671569, 70938655379, 70774907604, 70610426949, 70445212039,
  70279261414, 70112573524, 69945146717, 69776979232, 69608069188, 69438414568, 69268013202, 69096862746, 68924960645, 68752309023,
  68578910047, 68404765765, 68229878063, 68054248875, 67877880096, 67700774305, 67522932720, 67344357168, 67165049438, 66985011282,
  66804244415, 66622750514, 66440531220, 66257588135, 66073922779, 65889536679, 65704431326, 65518608172, 65332068632, 65144814083,
  64956845816, 64768165132, 64578773293, 64388671523, 64197861008, 64006342845, 63814118142, 63621187969, 63427553355, 63233215290,
  63038174725, 62842432570, 62645989696, 62448846879, 62251004909, 62052464535, 61853226464, 61653291362, 61452659853, 61251333194,
  61049313157, 60846600108, 60643194482, 60439096556, 60234306561, 60028824803, 59822651423, 59615786516, 59408230863, 59199984459,
  58991047252, 58781419142, 58571099981, 58360089571, 58148387664, 57935994094, 57722908510, 57509130508, 57294659632, 57079495511,
  56863637578, 56647085211, 56429837876, 56211894834, 55993255732, 55773919859, 55553886291, 55333154042, 55111722063, 54889589240,
  54666754553, 54443216751, 54218974515, 53994026454, 53768371104, 53542007101, 53314932827, 53087146588, 52858646607, 52629431289,
  52399498828, 52168846927, 51937473620, 51705376752, 51472553899, 51239002854, 51004720965, 50769705874, 50533954666, 50297464614,
  50060232790, 49822256127, 49583531460, 49344055463, 49103824638, 48862835368, 48621083884, 48378566256, 48135278403, 47891216025,
  47646374826, 47400750116, 47154336997, 46907130350, 46659124821, 46410314804, 46160694428, 45910257534, 45658997661, 45406908017,
  45153981544, 44900210685, 44645587467, 44390103462, 44133749741, 43876516823, 43618394620, 43359372363, 43099438555, 42838580778,
  42576785626, 42314038548, 42050323647, 41785623438, 41519918478, 41253186924, 40985403866, 40716539606, 40447199698, 40177392064,
  39907103325, 39636314496, 39365033520, 39093257515, 38821077177, 38548318205, 38275060885, 38001302206, 37727039114, 37452268515,
  37176987270, 36901192198, 36624880072, 36348041718, 36070679722, 35792790717, 35514371285, 35235417960, 34955927221, 34675889307,
  34395306790, 34114175988, 33832493176, 33550254546, 33267449776, 32984081425, 32700145529, 32415638032, 32130554826, 31844891736,
  31558644519, 31271808858, 30984373439, 30696340735, 30407706209, 30118465241, 29828613131, 29538145098, 29247144048, 28955678359,
  28663566692, 28370818660, 28077413984, 27783347164, 27488627987, 27193235365, 26897163504, 26600501522, 26303148225, 26005097433,
  25706342870, 25406878099, 25106696564, 24805791587, 24504173466, 24201818039, 23898718184, 23594866585, 23290273796, 22984914138,
  22678779821, 22371881552, 22064192394, 21755761540, 21446542131, 21136505912, 20825643877, 20513946748, 20201405029, 19888029830,
  19573790239, 19258675976, 18942676499, 18625780929, 18308000577, 17989301428, 17669671627, 17349098985, 17027605244, 16705161254,
  16381701632, 16057266926, 15731830664, 15405355730, 15077867985, 14749307268, 14419709003, 14088998794, 13757197843, 13424277358,
  13090216516, 12754999408, 12418601760, 12080998095, 11742169515, 11402092386, 11060742209, 10718095258, 10374119224, 10028810069,
  9682112463, 9333994578, 8984422854, 8633361558, 8280772495, 7926615886, 7570848175, 7213423937, 6854293833, 6493416417,
  6130719825, 5766142258, 5399616689, 5031069595, 4660420287, 4287580339, 3912451191, 3534927281, 3154877515, 2772160929,
  2386615419, 1998051401, 1606246353, 1210928615, 811766408, 408339267, 0]

private def eVec130 : List Nat :=
[0, 3874308, 7745216, 11612690, 15476693, 19337188, 23194140, 27047513, 30897271, 34743378,
  38585799, 42424497, 46259437, 50090583, 53917901, 57741354, 61560907, 65376525, 69188173, 72995816,
  76799418, 80598944, 84394361, 88185632, 91972723, 95755600, 99534227, 103308571, 107078596, 110844268,
  114605554, 118362418, 122114826, 125862745, 129606140, 133344978, 137079224, 140808845, 144533807, 148254076,
  151969619, 155680402, 159386391, 163087555, 166783858, 170475269, 174161753, 177843278, 181519811, 185191319,
  188857769, 192519129, 196175365, 199826446, 203472339, 207113011, 210748430, 214378564, 218003381, 221622848,
  225236934, 228845607, 232448834, 236046585, 239638828, 243225530, 246806661, 250382188, 253952082, 257516309,
  261074841, 264627644, 268174689, 271715944, 275251378, 278780961, 282304663, 285822452, 289334298, 292840171,
  296340040, 299833876, 303321647, 306803325, 310278879, 313748279, 317211495, 320668499, 324119259, 327563747,
  331001934, 334433789, 337859284, 341278390, 344691077, 348097316, 351497079, 354890337, 358277062, 361657223,
  365030794, 368397745, 371758049, 375111676, 378458600, 381798791, 385132222, 388458865, 391778693, 395091676,
  398397789, 401697003, 404989291, 408274626, 411552980, 414824327, 418088639, 421345889, 424596051, 427839098,
  431075003, 434303740, 437525281, 440739602, 443946675, 447146474, 450338974, 453524148, 456701970, 459872415,
  463035457, 466191070, 469339229, 472479909, 475613084, 478738728, 481856818, 484967327, 488070232, 491165506,
  494253126, 497333067, 500405304, 503469813, 506526570, 509575550, 512616730, 515650084, 518675590, 521693224,
  524702961, 527704778, 530698653, 533684560, 536662478, 539632382, 542594250, 545548059, 548493785, 551431406,
  554360900, 557282243, 560195414, 563100389, 565997146, 568885664, 571765921, 574637893, 577501560, 580356899,
  583203889, 586042508, 588872736, 591694549, 594507928, 597312851, 600109297, 602897245, 605676674, 608447564,
  611209894, 613963642, 616708790, 619445316, 622173201, 624892424, 627602965, 630304804, 632997922, 635682298,
  638357914, 641024750, 643682786, 646332003, 648972382, 651603904, 654226550, 656840300, 659445138, 662041043,
  664627997, 667205982, 669774979, 672334971, 674885939, 677427865, 679960732, 682484521, 684999214, 687504795,
  690001246, 692488550, 694966688, 697435645, 699895403, 702345945, 704787255, 707219315, 709642109, 712055621,
  714459834, 716854732, 719240299, 721616518, 723983375, 726340852, 728688935, 731027607, 733356854, 735676659,
  737987008, 740287885, 742579275, 744861164, 747133536, 749396376, 751649671, 753893405, 756127564, 758352134,
  760567100, 762772449, 764968166, 767154238, 769330651, 771497392, 773654446, 775801800, 777939441, 780067356,
  782185531, 784293954, 786392612, 788481492, 790560581, 792629867, 794689337, 796738979, 798778781, 800808731,
  802828816, 804839025, 806839346, 808829767, 810810277, 812780865, 814741518, 816692226, 818632978, 820563762,
  822484568, 824395385, 826296202, 828187009, 830067795, 831938550, 833799264, 835649926, 837490526, 839321055,
  841141503, 842951860, 844752117, 846542264, 848322291, 850092190, 851851951, 853601565, 855341024, 857070319,
  858789440, 860498380, 862197130, 863885681, 865564026, 867232156, 868890062, 870537738, 872175176, 873802367,
  875419304, 877025981, 878622388, 880208519, 881784368, 883349926, 884905187, 886450144, 887984791, 889509121,
  891023127, 892526803, 894020143, 895503141, 896975790, 898438085, 899890020, 901331588, 902762786, 904183606,
  905594045, 906994095, 908383753, 909763013, 911131871, 912490321, 913838359, 915175979, 916503179, 917819953,
  919126296, 920422206, 921707677, 922982707, 924247290, 925501423, 926745103, 927978326, 929201089, 930413388,
  931615220, 932806582, 933987472, 935157886, 936317821, 937467275, 938606246, 939734730, 940852726, 941960231,
  943057244, 944143762, 945219783, 946285306, 947340328, 948384849, 949418867, 950442380, 951455388, 952457888,
  953449881, 954431364, 955402338, 956362802, 957312754, 958252195, 959181124, 960099541, 961007445, 961904836,
  962791716, 963668082, 964533937, 965389280, 966234111, 967068431, 967892242, 968705543, 969508335, 970300620,
  971082398, 971853671, 972614440, 973364707, 974104472, 974833738, 975552506, 976260778, 976958556, 977645842,
  978322638, 978988946, 979644769, 980290109, 980924969, 981549351, 982163258, 982766693, 983359659, 983942159,
  984514196, 985075774, 985626896, 986167564, 986697784, 987217558, 987726891, 988225786, 988714247, 989192279,
  989659885, 990117070, 990563839, 991000195, 991426144, 991841691, 992246839, 992641594, 993025962, 993399946,
  993763553, 994116788, 994459656, 994792162, 995114313, 995426114, 995727571, 996018690, 996299477, 996569938,
  996830079, 997079907, 997319428, 997548649, 997767576, 997976216, 998174576, 998362662, 998540483, 998708045,
  998865354, 999012420, 999149248, 999275847, 999392224, 999498386, 999594343, 999680101, 999755668, 999821053,
  999876264, 999921309, 999956197, 999980935, 999995534, 1000000000, 999994343, 999978573, 999952697, 999916724,
  999870665, 999814528, 999748322, 999672057, 999585743, 999489388, 999383003, 999266598, 999140182, 999003764,
  998857356, 998700968, 998534609, 998358289, 998172020, 997975812, 997769674, 997553619, 997327656, 997091796,
  996846051, 996590431, 996324947, 996049611, 995764433, 995469425, 995164599, 994849966, 994525537, 994191325,
  993847340, 993493595, 993130102, 992756873, 992373920, 991981255, 991578890, 991166839, 990745112, 990313724,
  989872687, 989422012, 988961714, 988491806, 988012299, 987523208, 987024546, 986516326, 985998561, 985471265,
  984934451, 984388134, 983832327, 983267043, 982692297, 982108103, 981514475, 980911427, 980298974, 979677130,
  979045909, 978405326, 977755395, 977096132, 976427552, 975749668, 975062497, 974366053, 973660351, 972945408,
  972221237, 971487855, 970745277, 969993519, 969232597, 968462525, 967683321, 966895000, 966097578, 965291071,
  964475495, 963650867, 962817203, 961974519, 961122832, 960262158, 959392515, 958513919, 957626386, 956729933,
  955824578, 954910338, 953987229, 953055268, 952114474, 951164863, 950206453, 949239261, 948263304, 947278601,
  946285169, 945283025, 944272187, 943252674, 942224503, 941187692, 940142260, 939088223, 938025601, 936954412,
  935874674, 934786405, 933689623, 932584348, 931470598, 930348391, 929217746, 928078682, 926931216, 925775369,
  924611160, 923438606, 922257726, 921068541, 919871069, 918665329, 917451340, 916229121, 914998692, 913760072,
  912513281, 911258336, 909995260, 908724069, 907444785, 906157426, 904862013, 903558565, 902247101, 900927641,
  899600206, 898264814, 896921486, 895570242, 894211101, 892844083, 891469209, 890086498, 888695971, 887297647,
  885891547, 884477691, 883056099, 881626793, 880189792, 878745119, 877292794, 875832837, 874365272, 872890119,
  871407399, 869917134, 868419347, 866914058, 865401291, 863881067, 862353408, 860818337, 859275876, 857726047,
  856168874, 854604379, 853032585, 851453514, 849867190, 848273636, 846672874, 845064928, 843449821, 841827576,
  840198217, 838561768, 836918251, 835267690, 833610110, 831945533, 830273983, 828595484, 826910060, 825217734,
  823518531, 821812475, 820099589, 818379898, 816653425, 814920195, 813180232, 811433559, 809680202, 807920184,
  806153529, 804380262, 802600407, 800813989, 799021031, 797221557, 795415593, 793603163, 791784290, 789958999,
  788127315, 786289262, 784444865, 782594146, 780737132, 778873847, 777004314, 775128558, 773246603, 771358475,
  769464196, 767563792, 765657287, 763744705, 761826071, 759901408, 757970741, 756034094, 754091492, 752142958,
  750188517, 748228194, 746262011, 744289994, 742312166, 740328552, 738339175, 736344060, 734343230, 732336710,
  730324523, 728306694, 726283245, 724254202, 722219588, 720179426, 718133741, 716082556, 714025894, 711963780,
  709896237, 707823288, 705744957, 703661268, 701572243, 699477907, 697378282, 695273392, 693163259, 691047908,
  688927362, 686801643, 684670774, 682534779, 680393680, 678247501, 676096264, 673939992, 671778708, 669612434,
  667441193, 665265008, 663083901, 660897895, 658707013, 656511275, 654310706, 652105326, 649895159, 647680241,
  645460609, 643236298, 641007346, 638773787, 636535657, 634292992, 632045825, 629794193, 627538128, 625277666,
  623012839, 620743683, 618470229, 616192511, 613910562, 611624414, 609334099, 607039651, 604741100, 602438478,
  600131816, 597821145, 595506497, 593187902, 590865390, 588538991, 586208735, 583874653, 581536772, 579195123,
  576849735, 574500636, 572147855, 569791420, 567431359, 565067700, 562700472, 560329700, 557955413, 555577638,
  553196401, 550811729, 548423649, 546032186, 543637367, 541239218, 538837764, 536433030, 534025042, 531613825,
  529199404, 526781803, 524361047, 521937159, 519510165, 517080088, 514646952, 512210780, 509771595, 507329422,
  504884282, 502436199, 499985195, 497531293, 495074514, 492614882, 490152419, 487687144, 485219082, 482748252,
  480274677, 477798377, 475319373, 472837686, 470353338, 467866347, 465376735, 462884521, 460389727, 457892370,
  455392473, 452890053, 450385130, 447877724, 445367853, 442855537, 440340794, 437823643, 435304103, 432782192,
  430257927, 427731329, 425202413, 422671198, 420137702, 417601943, 415063937, 412523702, 409981255, 407436613,
  404889794, 402340813, 399789687, 397236434, 394681068, 392123608, 389564067, 387002464, 384438813, 381873130,
  379305431, 376735731, 374164046, 371590391, 369014782, 366437232, 363857758, 361276374, 358693094, 356107934,
  353520907, 350932028, 348341312, 345748772, 343154422, 340558277, 337960350, 335360655, 332760960, 330161265,
  327561570, 324961875, 322362180, 319762485, 317162790, 314563095, 311963400, 309363705, 306764010, 304164315,
  301564620, 298964925, 296365230, 293765535, 291165840, 288566145, 285966450, 283366755, 280767060, 278167365,
  275567670, 272967975, 270368280, 267768585, 265168890, 262569195, 259969500, 257369805, 254770110, 252170415,
  249570720, 246971025, 244371330, 241771635, 239171940, 236572245, 233972550, 231372855, 228773160, 226173465,
  223573770, 220974075, 218374380, 215774685, 213174990, 210575295, 207975600, 205375905, 202776210, 200176515,
  197576820, 194977125, 192377430, 189777735, 187178040, 184578345, 181978650, 179378955, 176779260, 174179565,
  171579870, 168980175, 166380480, 163780785, 161181090, 158581395, 155981700, 153382005, 150782310, 148182615,
  145582920, 142983225, 140383530, 137783835, 135184140, 132584445, 129984750, 127385055, 124785360, 122185665,
  119585970, 116986275, 114386580, 111786885, 109187190, 106587495, 103987800, 101388105, 98788410, 96188715,
  93589020, 90989325, 88389630, 85789935, 83190240, 80590545, 77990850, 75391155, 72791460, 70191765,
  67592070, 64992375, 62392680, 59792985, 57193290, 54593595, 51993900, 49394205, 46794510, 44194815,
  41595120, 38995425, 36395730, 33796035, 31196340, 28596645, 25996950, 23397255, 20797560, 18197865,
  15598170, 12998475, 10398780, 7799085, 5199390, 2599695, 0]

private def u130 : List Nat :=
[0, 358526627, 716333748, 1073421364, 1429789475, 1785438081, 2140367182, 2494576778, 2848066869, 3200837455,
  3552888536, 3904220112, 4254832183, 4604724749, 4953897810, 5302351366, 5650085417, 5997099963, 6343395004, 6688970540,
  7033826571, 7377963097, 7721380118, 8064077634, 8406055646, 8747314153, 9087853155, 9427672653, 9766772645, 10105153132,
  10442814114, 10779755591, 11115977563, 11451480030, 11786262992, 12120326450, 12453670403, 12786294851, 13118199794, 13449385232,
  13779851165, 14109597593, 14438624516, 14766931934, 15094519847, 15421388255, 15747537158, 16072966556, 16397676449, 16721666837,
  17044937720, 17367489098, 17689320971, 18010433339, 18330826203, 18650499561, 18969453414, 19287687762, 19605202604, 19921997941,
  20238073773, 20553430100, 20868066922, 21181984238, 21495182049, 21807660355, 22119419156, 22430458451, 22740778241, 23050378526,
  23359259305, 23667420579, 23974862348, 24281584611, 24587587369, 24892870621, 25197434368, 25501278610, 25804403346, 26106808577,
  26408494302, 26709460522, 27009707237, 27309234446, 27608042149, 27906130347, 28203499039, 28500148226, 28796077907, 29091288083,
  29385778753, 29679549918, 29972601577, 30264933731, 30556546379, 30847439522, 31137613159, 31427067291, 31715801918, 32003817039,
  32291112655, 32577688766, 32863545371, 33148682471, 33433100066, 33716798156, 33999776740, 34282035819, 34563575393, 34844395462,
  35124496026, 35403877086, 35682538640, 35960480690, 36237703235, 36514206275, 36789989810, 37065053840, 37339398366, 37613023387,
  37885928904, 38158114916, 38429581424, 38700328427, 38970355926, 39239663920, 39508252410, 39776121396, 40043270877, 40309700854,
  40575411327, 40840402296, 41104673761, 41368225721, 41631058177, 41893171129, 42154564577, 42415238521, 42675192961, 42934427897,
  43192943329, 43450739257, 43707815682, 43964172602, 44219810018, 44474727929, 44728926336, 44982405239, 45235164638, 45487204533,
  45738524923, 45989125809, 46239007191, 46488169068, 46736611441, 46984334309, 47231337673, 47477621532, 47723185886, 47968030735,
  48212156080, 48455561920, 48698248255, 48940215084, 49181462408, 49421990227, 49661798541, 49900887349, 50139256652, 50376906449,
  50613836740, 50850047525, 51085538804, 51320310577, 51554362844, 51787695605, 52020308860, 52252202608, 52483376849, 52713831584,
  52943566812, 53172582533, 53400878747, 53628455454, 53855312654, 54081450347, 54306868533, 54531567212, 54755546384, 54978806048,
  55201346205, 55423166854, 55644267996, 55864649630, 56084311757, 56303254376, 56521477488, 56738981092, 56955765189, 57171829778,
  57387174860, 57601800434, 57815706501, 58028893061, 58241360114, 58453107660, 58664135699, 58874444231, 59084033256, 59292902774,
  59501052786, 59708483291, 59915194290, 60121185783, 60326457770, 60531010253, 60734843229, 60937956700, 61140350666, 61342025127,
  61542980084, 61743215537, 61942731486, 62141527931, 62339604872, 62536962310, 62733600245, 62929518677, 63124717607, 63319197035,
  63512956961, 63705997385, 63898318308, 64089919730, 64280801651, 64470964071, 64660406990, 64849130409, 65037134328, 65224418747,
  65410983666, 65596829086, 65781955006, 65966361427, 66150048349, 66333015772, 66515263695, 66696792119, 66877601044, 67057690470,
  67237060397, 67415710825, 67593641754, 67770853183, 67947345113, 68123117543, 68298170474, 68472503905, 68646117835, 68819012266,
  68991187195, 69162642623, 69333378550, 69503394975, 69672691898, 69841269319, 70009127237, 70176265652, 70342684563, 70508383970,
  70673363873, 70837624270, 71001165162, 71163986548, 71326088427, 71487470799, 71648133664, 71808077020, 71967300868, 72125805206,
  72283590035, 72440655353, 72597001160, 72752627456, 72907534240, 73061721511, 73215189269, 73367937513, 73519966243, 73671275459,
  73821865160, 73971735345, 74120886014, 74269317167, 74417028803, 74564020922, 74710293523, 74855846607, 75000680173, 75144794220,
  75288188749, 75430863759, 75572819251, 75714055224, 75854571678, 75994368613, 76133446029, 76271803927, 76409442306, 76546361167,
  76682560510, 76818040335, 76952800643, 77086841434, 77220162709, 77352764468, 77484646711, 77615809441, 77746252656, 77875976357,
  78004980546, 78133265223, 78260830390, 78387676047, 78513802195, 78639208836, 78763895970, 78887863599, 79011111724, 79133640346,
  79255449467, 79376539088, 79496909210, 79616559835, 79735490965, 79853702600, 79971194743, 80087967394, 80204020556, 80319354230,
  80433968417, 80547863119, 80661038337, 80773494074, 80885230330, 80996247107, 81106544406, 81216122229, 81324980577, 81433119451,
  81540538853, 81647238783, 81753219242, 81858480231, 81963021751, 82066843802, 82169946385, 82272329499, 82373993145, 82474937323,
  82575162032, 82674667272, 82773453043, 82871519343, 82968866172, 83065493528, 83161401411, 83256589818, 83351058749, 83444808201,
  83537838173, 83630148662, 83721739667, 83812611185, 83902763214, 83992195751, 84080908793, 84168902338, 84256176383, 84342730925,
  84428565961, 84513681487, 84598077501, 84681754000, 84764710980, 84846948438, 84928466370, 85009264774, 85089343646, 85168702983,
  85247342781, 85325263038, 85402463750, 85478944914, 85554706527, 85629748586, 85704071088, 85777674030, 85850557410, 85922721225,
  85994165473, 86064890151, 86134895258, 86204180791, 86272746749, 86340593129, 86407719931, 86474127153, 86539814795, 86604782855,
  86669031333, 86732560229, 86795369542, 86857459273, 86918829422, 86979479990, 87039410977, 87098622385, 87157114215, 87214886469,
  87271939149, 87328272257, 87383885796, 87438779769, 87492954178, 87546409028, 87599144321, 87651160062, 87702456255, 87753032904,
  87802890015, 87852027592, 87900445640, 87948144165, 87995123173, 88041382670, 88086922663, 88131743157, 88175844160, 88219225678,
  88261887718, 88303830288, 88345053395, 88385557047, 88425341251, 88464406016, 88502751349, 88540377258, 88577283751, 88613470836,
  88648938522, 88683686816, 88717715727, 88751025262, 88783615430, 88815486238, 88846637693, 88877069803, 88906782575, 88935776016,
  88964050133, 88991604932, 89018440419, 89044556599, 89069953477, 89094631057, 89118589343, 89141828338, 89164348045, 89186148465,
  89207229600, 89227591449, 89247234011, 89266157284, 89284361265, 89301845949, 89318611331, 89334657403, 89349984157, 89364591583,
  89378479668, 89391648399, 89404097761, 89415827737, 89426838310, 89437129461, 89446701171, 89455553419, 89463686185, 89471099447,
  89477793183, 89483767372, 89489021990, 89493557016, 89497372426, 89500468199, 89502844312, 89504500743, 89505437471, 89505654475,
  89505151734, 89503929228, 89501986937, 89499324844, 89495942930, 89491841178, 89487019573, 89481478099, 89475216742, 89468235490,
  89460534330, 89452113252, 89442972246, 89433111304, 89422530419, 89411229585, 89399208798, 89386468055, 89373007354, 89358826695,
  89343926078, 89328305507, 89311964985, 89294904518, 89277124114, 89258623780, 89239403527, 89219463367, 89198803313, 89177423380,
  89155323583, 89132503941, 89108964472, 89084705197, 89059726138, 89034027318, 89007608761, 88980470494, 88952612543, 88924034937,
  88894737705, 88864720878, 88833984488, 88802528567, 88770353148, 88737458266, 88703843956, 88669510255, 88634457199, 88598684826,
  88562193174, 88524982281, 88487052187, 88448402930, 88409034551, 88368947089, 88328140584, 88286615077, 88244370606, 88201407212,
  88157724934, 88113323811, 88068203881, 88022365182, 87975807751, 87928531625, 87880536838, 87831823425, 87782391419, 87732240851,
  87681371751, 87629784147, 87577478066, 87524453533, 87470710570, 87416249197, 87361069432, 87305171289, 87248554781, 87191219918,
  87133166705, 87074395144, 87014905235, 86954696973, 86893770349, 86832125350, 86769761957, 86706680148, 86642879896, 86578361167,
  86513123923, 86447168118, 86380493702, 86313100617, 86244988798, 86176158172, 86106608660, 86036340174, 85965352616, 85893645881,
  85821219851, 85748074402, 85674209396, 85599624684, 85524320104, 85448295482, 85371550629, 85294085342, 85215899400, 85136992564,
  85057364614, 84977015349, 84895944584, 84814152150, 84731637895, 84648401682, 84564443395, 84479762929, 84394360193, 84308235111,
  84221387621, 84133817674, 84045525235, 83956510282, 83866772805, 83776312805, 83685130297, 83593225306, 83500597867, 83407248027,
  83313175843, 83218381382, 83122864719, 83026625939, 82929665136, 82831982413, 82733577878, 82634451650, 82534603853, 82434034619,
  82332744086, 82230732399, 82127999709, 82024546171, 81920371946, 81815477200, 81709862103, 81603526829, 81496471557, 81388696468,
  81280201751, 81170987609, 81061054244, 80950401862, 80839030668, 80726940868, 80614132668, 80500606274, 80386361892, 80271399731,
  80155719999, 80039322902, 79922208643, 79804377423, 79685829439, 79566564888, 79446583959, 79325886841, 79204473716, 79082344762,
  78959500153, 78835940057, 78711664636, 78586674046, 78460968437, 78334547955, 78207412740, 78079562922, 77950998624, 77821719959,
  77691727031, 77561019936, 77429598758, 77297463572, 77164614441, 77031051416, 76896774537, 76761783832, 76626079315, 76489660987,
  76352528836, 76214682837, 76076122946, 75936849106, 75796861242, 75656159263, 75514743060, 75372612506, 75229767456, 75086207743,
  74941933181, 74796943563, 74651238660, 74504818221, 74357681970, 74209829607, 74061260806, 73911975215, 73761972454, 73611252116,
  73459813762, 73307656925, 73154781104, 73001185765, 72846870339, 72691834219, 72536076763, 72379597284, 72222395056, 72064469307,
  71905819221, 71746443932, 71586342523, 71425514023, 71263957404, 71101671576, 70938655386, 70774907611, 70610426956, 70445212046,
  70279261421, 70112573531, 69945146724, 69776979239, 69608069195, 69438414575, 69268013209, 69096862753, 68924960652, 68752309030,
  68578910054, 68404765772, 68229878070, 68054248882, 67877880103, 67700774312, 67522932727, 67344357175, 67165049445, 66985011289,
  66804244422, 66622750521, 66440531227, 66257588142, 66073922786, 65889536686, 65704431333, 65518608179, 65332068639, 65144814090,
  64956845823, 64768165138, 64578773299, 64388671529, 64197861014, 64006342851, 63814118148, 63621187975, 63427553361, 63233215296,
  63038174731, 62842432576, 62645989702, 62448846885, 62251004915, 62052464541, 61853226470, 61653291368, 61452659859, 61251333200,
  61049313163, 60846600114, 60643194488, 60439096562, 60234306567, 60028824809, 59822651429, 59615786522, 59408230869, 59199984465,
  58991047258, 58781419148, 58571099987, 58360089577, 58148387670, 57935994100, 57722908516, 57509130514, 57294659638, 57079495517,
  56863637584, 56647085217, 56429837881, 56211894839, 55993255737, 55773919864, 55553886296, 55333154047, 55111722068, 54889589245,
  54666754558, 54443216756, 54218974520, 53994026459, 53768371109, 53542007106, 53314932832, 53087146593, 52858646612, 52629431294,
  52399498833, 52168846932, 51937473625, 51705376757, 51472553904, 51239002859, 51004720970, 50769705879, 50533954671, 50297464619,
  50060232795, 49822256132, 49583531465, 49344055468, 49103824643, 48862835373, 48621083889, 48378566261, 48135278408, 47891216030,
  47646374831, 47400750121, 47154337001, 46907130354, 46659124825, 46410314808, 46160694432, 45910257538, 45658997665, 45406908021,
  45153981548, 44900210689, 44645587471, 44390103466, 44133749745, 43876516827, 43618394624, 43359372367, 43099438559, 42838580782,
  42576785630, 42314038552, 42050323651, 41785623442, 41519918482, 41253186928, 40985403870, 40716539610, 40447199702, 40177392068,
  39907103329, 39636314500, 39365033524, 39093257519, 38821077181, 38548318209, 38275060889, 38001302210, 37727039118, 37452268519,
  37176987274, 36901192201, 36624880075, 36348041721, 36070679725, 35792790720, 35514371288, 35235417963, 34955927224, 34675889310,
  34395306793, 34114175991, 33832493179, 33550254549, 33267449779, 32984081428, 32700145532, 32415638035, 32130554829, 31844891739,
  31558644522, 31271808861, 30984373442, 30696340738, 30407706212, 30118465244, 29828613134, 29538145101, 29247144051, 28955678362,
  28663566695, 28370818663, 28077413987, 27783347167, 27488627990, 27193235368, 26897163507, 26600501525, 26303148228, 26005097436,
  25706342872, 25406878101, 25106696566, 24805791589, 24504173468, 24201818041, 23898718186, 23594866587, 23290273798, 22984914140,
  22678779823, 22371881554, 22064192396, 21755761542, 21446542133, 21136505914, 20825643879, 20513946750, 20201405031, 19888029832,
  19573790241, 19258675978, 18942676501, 18625780931, 18308000579, 17989301430, 17669671629, 17349098987, 17027605246, 16705161256,
  16381701634, 16057266928, 15731830666, 15405355732, 15077867987, 14749307270, 14419709005, 14088998796, 13757197844, 13424277359,
  13090216517, 12754999409, 12418601761, 12080998096, 11742169516, 11402092387, 11060742210, 10718095259, 10374119225, 10028810070,
  9682112464, 9333994579, 8984422855, 8633361559, 8280772496, 7926615887, 7570848176, 7213423938, 6854293834, 6493416418,
  6130719826, 5766142259, 5399616690, 5031069596, 4660420288, 4287580340, 3912451192, 3534927282, 3154877516, 2772160930,
  2386615420, 1998051402, 1606246354, 1210928616, 811766409, 408339268, 0]

private def c169_out : List Nat :=
[0, 336977398, 673318861, 1009024107, 1344092855, 1678524824, 2012319734, 2345477305, 2677997259, 3009879318,
  3341123204, 3671728641, 4001695354, 4331023067, 4659711505, 4987760395, 5315169464, 5641938439, 5968067049, 6293555022,
  6618402089, 6942607979, 7266172424, 7589095156, 7911375906, 8233014409, 8554010397, 8874363606, 9194073770, 9513140626,
  9831563910, 10149343359, 10466478711, 10782969705, 11098816080, 11414017577, 11728573935, 12042484897, 12355750204, 12668369599,
  12980342826, 13291669628, 13602349751, 13912382940, 14221768941, 14530507501, 14838598367, 15146041288, 15452836013, 15758982291,
  16064479872, 16369328508, 16673527950, 16977077950, 17279978261, 17582228637, 17883828832, 18184778601, 18485077700, 18784725885,
  19083722914, 19382068543, 19679762532, 19976804639, 20273194624, 20568932248, 20864017271, 21158449456, 21452228564, 21745354359,
  22037826605, 22329645065, 22620809506, 22911319692, 23201175391, 23490376369, 23778922394, 24066813234, 24354048659, 24640628438,
  24926552342, 25211820142, 25496431610, 25780386518, 26063684639, 26346325746, 26628309615, 26909636020, 27190304737, 27470315542,
  27749668213, 28028362527, 28306398262, 28583775197, 28860493112, 29136551788, 29411951005, 29686690545, 29960770190, 30234189723,
  30506948927, 30779047587, 31050485488, 31321262415, 31591378154, 31860832492, 32129625216, 32397756114, 32665224976, 32932031590,
  33198175746, 33463657235, 33728475848, 33992631377, 34256123615, 34518952354, 34781117388, 35042618512, 35303455520, 35563628208,
  35823136373, 36081979811, 36340158319, 36597671696, 36854519740, 37110702251, 37366219028, 37621069872, 37875254584, 38128772965,
  38381624818, 38633809946, 38885328153, 39136179242, 39386363018, 39635879287, 39884727854, 40132908526, 40380421109, 40627265412,
  40873441243, 41118948410, 41363786723, 41607955992, 41851456028, 42094286641, 42336447644, 42577938849, 42818760069, 43058911117,
  43298391807, 43537201954, 43775341374, 44012809882, 44249607294, 44485733428, 44721188101, 44955971131, 45190082337, 45423521538,
  45656288554, 45888383206, 46119805314, 46350554700, 46580631186, 46810034595, 47038764750, 47266821475, 47494204594, 47720913933,
  47946949317, 48172310572, 48396997525, 48621010003, 48844347834, 49067010846, 49288998868, 49510311730, 49730949262, 49950911295,
  50170197660, 50388808188, 50606742712, 50824001065, 51040583081, 51256488594, 51471717438, 51686269448, 51900144461, 52113342312,
  52325862839, 52537705879, 52748871270, 52959358850, 53169168459, 53378299936, 53586753122, 53794527858, 54001623985, 54208041344,
  54413779779, 54618839132, 54823219247, 55026919969, 55229941142, 55432282611, 55633944222, 55834925821, 56035227256, 56234848373,
  56433789021, 56632049048, 56829628304, 57026526638, 57222743900, 57418279941, 57613134612, 57807307765, 58000799252, 58193608925,
  58385736639, 58577182246, 58767945602, 58958026561, 59147424978, 59336140709, 59524173610, 59711523539, 59898190352, 60084173907,
  60269474063, 60454090678, 60638023611, 60821272722, 61003837871, 61185718918, 61366915724, 61547428151, 61727256060, 61906399314,
  62084857775, 62262631306, 62439719770, 62616123031, 62791840954, 62966873402, 63141220241, 63314881336, 63487856553, 63660145758,
  63831748818, 64002665600, 64172895970, 64342439797, 64511296948, 64679467293, 64846950699, 65013747037, 65179856176, 65345277986,
  65510012337, 65674059100, 65837418147, 66000089349, 66162072578, 66323367707, 66483974609, 66643893157, 66803123225, 66961664687,
  67119517418, 67276681293, 67433156187, 67588941977, 67744038538, 67898445748, 68052163483, 68205191622, 68357530043, 68509178624,
  68660137245, 68810405785, 68959984124, 69108872143, 69257069723, 69404576745, 69551393092, 69697518646, 69842953290, 69987696907,
  70131749382, 70275110599, 70417780443, 70559758800, 70701045556, 70841640598, 70981543812, 71120755087, 71259274310, 71397101370,
  71534236157, 71670678560, 71806428470, 71941485777, 72075850373, 72209522150, 72342501000, 72474786816, 72606379492, 72737278921,
  72867484999, 72996997620, 73125816680, 73253942075, 73381373702, 73508111458, 73634155240, 73759504947, 73884160478, 74008121732,
  74131388608, 74253961007, 74375838830, 74497021977, 74617510351, 74737303853, 74856402386, 74974805854, 75092514159, 75209527206,
  75325844899, 75441467143, 75556393842, 75670624903, 75784160231, 75896999733, 76009143315, 76120590885, 76231342349, 76341397615,
  76450756591, 76559419186, 76667385307, 76774654864, 76881227765, 76987103919, 77092283236, 77196765624, 77300550994, 77403639255,
  77506030316, 77607724087, 77708720478, 77809019398, 77908620757, 78007524465, 78105730431, 78203238564, 78300048773, 78396160966,
  78491575052, 78586290939, 78680308534, 78773627744, 78866248476, 78958170637, 79049394132, 79139918867, 79229744747, 79318871678,
  79407299565, 79495028314, 79582057830, 79668388018, 79754018784, 79838950033, 79923181672, 80006713607, 80089545744, 80171677990,
  80253110252, 80333842438, 80413874457, 80493206217, 80571837627, 80649768597, 80726999037, 80803528858, 80879357972, 80954486291,
  81028913729, 81102640199, 81175665615, 81247989893, 81319612950, 81390534702, 81460755067, 81530273963, 81599091310, 81667207029,
  81734621041, 81801333268, 81867343633, 81932652060, 81997258475, 82061162803, 82124364972, 82186864909, 82248662544, 82309757807,
  82370150628, 82429840940, 82488828676, 82547113770, 82604696157, 82661575773, 82717752556, 82773226443, 82827997373, 82882065286,
  82935430123, 82988091825, 83040050335, 83091305597, 83141857554, 83191706152, 83240851337, 83289293056, 83337031256, 83384065886,
  83430396894, 83476024230, 83520947845, 83565167689, 83608683713, 83651495870, 83693604113, 83735008394, 83775708667, 83815704885,
  83854997003, 83893584976, 83931468758, 83968648304, 84005123570, 84040894510, 84075961080, 84110323236, 84143980932, 84176934124,
  84209182767, 84240726815, 84271566223, 84301700945, 84331130935, 84359856145, 84387876529, 84415192038, 84441802623, 84467708234,
  84492908820, 84517404330, 84541194711, 84564279909, 84586659869, 84608334534, 84629303845, 84649567743, 84669126166, 84687979050,
  84706126329, 84723567936, 84740303801, 84756333852, 84771658013, 84786276206, 84800188351, 84813394364, 84825894157, 84837687640,
  84848774718, 84859155293, 84868829262, 84877796518, 84886056949, 84893610439, 84900456864, 84906596097, 84912028003, 84916752441,
  84920769263, 84924078314, 84926679428, 84928572455, 84929757258, 84930233716, 84930001721, 84929061178, 84927412002, 84925054120,
  84921987472, 84918212007, 84913727688, 84908534486, 84902632384, 84896021376, 84888701465, 84880672665, 84871935000, 84862488504,
  84852333218, 84841469196, 84829896499, 84817615196, 84804625367, 84790927099, 84776520488, 84761405640, 84745582668, 84729051693,
  84711812844, 84693866257, 84675212076, 84655850452, 84635781541, 84615005508, 84593522524, 84571332766, 84548436417, 84524833667,
  84500524712, 84475509752, 84449788995, 84423362654, 84396230946, 84368394095, 84339852328, 84310605877, 84280654982, 84249999885,
  84218640831, 84186578071, 84153811859, 84120342453, 84086170114, 84051295108, 84015717703, 83979438170, 83942456785, 83904773824,
  83866389568, 83827304299, 83787518302, 83747031864, 83705845275, 83663958825, 83621372807, 83578087516, 83534103246, 83489420295,
  83444038960, 83397959540, 83351182334, 83303707642, 83255535765, 83206667003, 83157101657, 83106840027, 83055882414, 83004229117,
  82951880435, 82898836667, 82845098113, 82790665078, 82735537865, 82679716776, 82623202110, 82565994164, 82508093232, 82449499606,
  82390213576, 82330235430, 82269565454, 82208203930, 82146151137, 82083407348, 82019972834, 81955847861, 81891032690, 81825527579,
  81759332780, 81692448539, 81624875099, 81556612697, 81487661563, 81418021923, 81347693996, 81276677997, 81204974134, 81132582609,
  81059503616, 80985737343, 80911283968, 80836143663, 80760316592, 80683802910, 80606602763, 80528716288, 80450143614, 80370884860,
  80290940134, 80210309535, 80128993153, 80046991066, 79964303340, 79880930031, 79796871182, 79712126824, 79626696976, 79540581643,
  79453780817, 79366294477, 79278122585, 79189265091, 79099721929, 79009493016, 78918578253, 78826977525, 78734690699, 78641717624,
  78548058129, 78453712024, 78358679100, 78262959126, 78166551851, 78069457000, 77971674274, 77873203350, 77774043880, 77674195488,
  77573657771, 77472430297, 77370512602, 77267904192, 77164604538, 77060613076, 76955929205, 76850552284, 76744481630, 76637716516,
  76530256167, 76422099758, 76313246409, 76203695181, 76093445073, 75982495012, 75870843850, 75758490353, 75645433191, 75531670925,
  75417201982, 75302028239, 75186151915, 75069575378, 74952300422, 74834328821, 74715662303, 74596302598, 74476251417, 74355510448,
  74234081358, 74111965768, 73989165304, 73865681569, 73741516146, 73616670596, 73491146433, 73364945123, 73238068163, 73110517086,
  72982293292, 72853398133, 72723833051, 72593599438, 72462698694, 72331132337, 72198901667, 72066007932, 71932452388, 71798236327,
  71663360962, 71527827484, 71391637063, 71254790846, 71117289960, 70979135539, 70840328696, 70700870491, 70560761963, 70420004159,
  70278598104, 70136544865, 69993845423, 69850500640, 69706511420, 69561878646, 69416603731, 69270687048, 69124129445, 68976931744,
  68829094747, 68680619231, 68531505951, 68381755638, 68231369000, 68080346685, 67928689355, 67776397646, 67623472171, 67469913519,
  67315722254, 67160898880, 67005443911, 66849357839, 66692641129, 66535294221, 66377317491, 66218711330, 66059476100, 65899612140,
  65739119760, 65577999246, 65416250854, 65253874816, 65090871294, 64927240464, 64762982474, 64598097444, 64432585465, 64266446599,
  64099681399, 63932290819, 63764274735, 63595633078, 63426365663, 63256472270, 63085952741, 62914806793, 62743034110, 62570634905,
  62397608792, 62223955350, 62049674123, 61874764620, 61699226314, 61523058642, 61346261104, 61168833062, 60990773837, 60812082713,
  60632759039, 60452802017, 60272210806, 60090984635, 59909122578, 59726624004, 59543488010, 59359713530, 59175299452, 58990244614,
  58804547806, 58618207891, 58431223554, 58243593429, 58055316094, 57866390072, 57676813961, 57486586167, 57295705033, 57104168842,
  56911976014, 56719124806, 56525613099, 56331439026, 56136600575, 55941095525, 55744921821, 55548077065, 55350559082, 55152365270,
  54953493167, 54753940156, 54553703511, 54352780428, 54151167976, 53948863091, 53745862615, 53542163267, 53337761642, 53132654213,
  52926837284, 52720307156, 52513059823, 52305091116, 52096396690, 51886972015, 51676812361, 51465912790, 51254268135, 51041872989,
  50828721687, 50614808349, 50400126706, 50184670157, 49968431744, 49751404114, 49533579478, 49314949568, 49095505581, 48875238138,
  48654137137, 48432191699, 48209390045, 47985719338, 47761165492, 47535712884, 47309343999, 47082038895, 46853773537, 46625118638,
  46396134037, 46166846980, 45937163046, 45707080432, 45476593049, 45245703322, 45014409392, 44782709379, 44550601382, 44318079094,
  44085144966, 43851797037, 43618033326, 43383851831, 43149246006, 42914209222, 42678748521, 42442871030, 42206556138, 41969796986,
  41732610121, 41494988652, 41256935118, 41018471209, 40779561148, 40540197792, 40300383633, 40060126098, 39819412982, 39578241856,
  39336610250, 39094515687, 38851955647, 38608932685, 38365444252, 38121482594, 37877045055, 37632134222, 37386747408, 37140892532,
  36894556213, 36647719463, 36400390222, 36152565605, 35904336306, 35655528021, 35406221033, 35156412328, 34906098849, 34655277498,
  34403945135, 34152098574, 33899734585, 33646843991, 33393429375, 33139487366, 32885014543, 32630007436, 32374462521, 32118370033,
  31861732540, 31604546357, 31346807755, 31088512921, 30829651530, 30570226137, 30310232773, 30049667379, 29788525842, 29526803982,
  29264497551, 29001602229, 28738106697, 28474013423, 28209317864, 27944015396, 27678101314, 27411570831, 27144506849, 26876977739,
  26608802158, 26339989712, 26070520117, 25800387866, 25529602740, 25258143645, 24986004781, 24713275258, 24439853876, 24165734449,
  23890910692, 23615376161, 23339124293, 23062148403, 22784458780, 22506031254, 22226858695, 21946933778, 21666267048, 21384832817,
  21102623285, 20819649151, 20535883467, 20251375415, 19966078126, 19679963333, 19393022020, 19105244897, 18816622455, 18527165792,
  18236843984, 17945646736, 17653563493, 17360583361, 17066717636, 16771932288, 16476215445, 16179554902, 15881972382, 15583438718,
  15283888508, 14983362280, 14681833540, 14379265152, 14075682953, 13771026759, 13465331969, 13158524161, 12850624509, 12541604192,
  12231442357, 11920123062, 11607621999, 11293913654, 10978979093, 10662794640, 10345335752, 10026578658, 9706490999, 9385068685,
  9062256328, 8738022038, 8412332191, 8085150981, 7756440136, 7426159791, 7094266298, 6760714129, 6425453832, 6088443835,
  5749612134, 5408896773, 5066230544, 4721539721, 4374743378, 4025752814, 3674469143, 3320786413, 2964573052, 2605687499,
  2243966883, 1879220596, 1511224684, 1139705338, 764327199, 384662638, 0]

private def c170_m0 : List Nat :=
[0, 303517157, 606430961, 908741360, 1210448303, 1511551738, 1812051614, 2111947879, 2411240482, 2709929371,
  3008014496, 3305495806, 3602373250, 3898646778, 4194316339, 4489381883, 4783843359, 5077700717, 5370953907, 5663602880,
  5955647585, 6247087973, 6537923994, 6828155599, 7117782739, 7406805364, 7695223426, 7983036875, 8270245663, 8556849741,
  8842849061, 9128243574, 9413033232, 9697217986, 9980797789, 10263772593, 10546142350, 10827907012, 11109066532, 11389620862,
  11669569955, 11948913764, 12227652242, 12505785342, 12783313018, 13060235223, 13336551910, 13612263033, 13887368546, 14161868403,
  14435762558, 14709050965, 14981733579, 15253810354, 15525281245, 15796146206, 16066405193, 16336058161, 16605105064, 16873545859,
  17141380500, 17408608944, 17675231146, 17941247062, 18206656649, 18471459862, 18735656658, 18999246994, 19262230826, 19524608112,
  19786378808, 20047542872, 20308100260, 20568050931, 20827394842, 21086131951, 21344262216, 21601785595, 21858702047, 22115011530,
  22370714003, 22625809424, 22880297753, 23134178949, 23387452971, 23640119778, 23892179331, 24143631589, 24394476512, 24644714061,
  24894344196, 25143366877, 25391782066, 25639589723, 25886789809, 26133382286, 26379367115, 26624744258, 26869513676, 27113675332,
  27357229188, 27600175206, 27842513349, 28084243579, 28325365860, 28565880155, 28805786427, 29045084639, 29283774755, 29521856739,
  29759330556, 29996196169, 30232453543, 30468102642, 30703143432, 30937575877, 31171399943, 31404615594, 31637222797, 31869221517,
  32100611720, 32331393373, 32561566441, 32791130892, 33020086691, 33248433806, 33476172204, 33703301852, 33929822717, 34155734767,
  34381037970, 34605732293, 34829817705, 35053294174, 35276161669, 35498420158, 35720069610, 35941109994, 36161541278, 36381363433,
  36600576427, 36819180231, 37037174813, 37254560144, 37471336194, 37687502933, 37903060331, 38118008359, 38332346987, 38546076186,
  38759195927, 38971706181, 39183606919, 39394898112, 39605579731, 39815651747, 40025114132, 40233966857, 40442209894, 40649843215,
  40856866792, 41063280596, 41269084600, 41474278775, 41678863094, 41882837528, 42086202051, 42288956634, 42491101250, 42692635872,
  42893560472, 43093875023, 43293579497, 43492673868, 43691158109, 43889032192, 44086296091, 44282949779, 44478993230, 44674426417,
  44869249313, 45063461892, 45257064128, 45450055995, 45642437467, 45834208518, 46025369123, 46215919255, 46405858889, 46595188000,
  46783906563, 46972014552, 47159511943, 47346398710, 47532674830, 47718340277, 47903395027, 48087839056, 48271672340, 48454894855,
  48637506578, 48819507485, 49000897552, 49181676757, 49361845076, 49541402487, 49720348967, 49898684494, 50076409046, 50253522601,
  50430025137, 50605916632, 50781197066, 50955866417, 51129924664, 51303371787, 51476207765, 51648432579, 51820046208, 51991048633,
  52161439834, 52331219792, 52500388489, 52668945906, 52836892024, 53004226825, 53170950292, 53337062407, 53502563153, 53667452513,
  53831730470, 53995397007, 54158452109, 54320895760, 54482727944, 54643948646, 54804557851, 54964555544, 55123941711, 55282716338,
  55440879412, 55598430918, 55755370844, 55911699177, 56067415904, 56222521013, 56377014493, 56530896331, 56684166516, 56836825038,
  56988871885, 57140307048, 57291130516, 57441342280, 57590942330, 57739930657, 57888307252, 58036072106, 58183225212, 58329766561,
  58475696146, 58621013959, 58765719993, 58909814242, 59053296699, 59196167358, 59338426213, 59480073258, 59621108488, 59761531897,
  59901343481, 60040543235, 60179131154, 60317107235, 60454471473, 60591223865, 60727364407, 60862893096, 60997809929, 61132114903,
  61265808015, 61398889262, 61531358642, 61663216153, 61794461793, 61925095560, 62055117451, 62184527465, 62313325601, 62441511857,
  62569086231, 62696048722, 62822399328, 62948138048, 63073264881, 63197779825, 63321682879, 63444974041, 63567653310, 63689720684,
  63811176162, 63932019742, 64052251421, 64171871198, 64290879071, 64409275037, 64527059093, 64644231236, 64760791463, 64876739770,
  64992076154, 65106800610, 65220913133, 65334413719, 65447302361, 65559579054, 65671243791, 65782296564, 65892737366, 66002566188,
  66111783021, 66220387854, 66328380677, 66435761479, 66542530248, 66648686972, 66754231639, 66859164235, 66963484748, 67067193164,
  67170289470, 67272773652, 67374645697, 67475905590, 67576553318, 67676588867, 67776012224, 67874823375, 67973022307, 68070609006,
  68167583460, 68263945655, 68359695580, 68454833222, 68549358570, 68643271612, 68736572337, 68829260735, 68921336796, 69012800511,
  69103651870, 69193890865, 69283517489, 69372531734, 69460933593, 69548723061, 69635900132, 69722464802, 69808417066, 69893756922,
  69978484367, 70062599399, 70146102017, 70228992221, 70311270012, 70392935391, 70473988360, 70554428922, 70634257081, 70713472841,
  70792076208, 70870067188, 70947445789, 71024212018, 71100365884, 71175907397, 71250836568, 71325153408, 71398857929, 71471950145,
  71544430070, 71616297718, 71687553105, 71758196248, 71828227165, 71897645874, 71966452394, 72034646745, 72102228948, 72169199024,
  72235556996, 72301302888, 72366436723, 72430958526, 72494868323, 72558166141, 72620852006, 72682925946, 72744387990, 72805238167,
  72865476507, 72925103041, 72984117800, 73042520816, 73100312122, 73157491751, 73214059738, 73270016116, 73325360921, 73380094188,
  73434215953, 73487726253, 73540625125, 73592912607, 73644588736, 73695653551, 73746107091, 73795949394, 73845180499, 73893800446,
  73941809275, 73989207025, 74035993736, 74082169448, 74127734202, 74172688037, 74217030993, 74260763110, 74303884428, 74346394987,
  74388294826, 74429583984, 74470262500, 74510330413, 74549787761, 74588634582, 74626870913, 74664496790, 74701512250, 74737917328,
  74773712059, 74808896476, 74843470612, 74877434500, 74910788170, 74943531653, 74975664978, 75007188172, 75038101262, 75068404273,
  75098097228, 75127180150, 75155653060, 75183515977, 75210768918, 75237411898, 75263444931, 75288868029, 75313681201, 75337884455,
  75361477795, 75384461224, 75406834742, 75428598347, 75449752033, 75470295792, 75490229613, 75509553481, 75528267379, 75546371286,
  75563865177, 75580749024, 75597022795, 75612686454, 75627739960, 75642183268, 75656016328, 75669239086, 75681851482, 75693853452,
  75705244925, 75716025824, 75726196067, 75735755565, 75744704221, 75753041932, 75760768588, 75767884068, 75774388245, 75780280980,
  75785562145, 75790231620, 75794289298, 75797735082, 75800568885, 75802790627, 75804400237, 75805397652, 75805782817, 75805555685,
  75804716216, 75803264378, 75801200145, 75798523500, 75795234432, 75791332937, 75786819017, 75781692681, 75775953944, 75769602829,
  75762639362, 75755063577, 75746875513, 75738075215, 75728662733, 75718638124, 75708001450, 75696752778, 75684892179, 75672419730,
  75659335511, 75645639608, 75631332111, 75616413114, 75600882714, 75584741013, 75567988116, 75550624132, 75532649174, 75514063358,
  75494866803, 75475059631, 75454641968, 75433613943, 75411975686, 75389727330, 75366869014, 75343400876, 75319323057, 75294635699,
  75269338946, 75243432944, 75216917841, 75189793787, 75162060933, 75133719430, 75104769432, 75075211092, 75045044566, 75014270009,
  74982887577, 74950897427, 74918299716, 74885094601, 74851282240, 74816862789, 74781836405, 74746203244, 74709963462, 74673117214,
  74635664654, 74597605936, 74558941212, 74519670634, 74479794351, 74439312511, 74398225261, 74356532746, 74314235108, 74271332489,
  74227825029, 74183712874, 74138996165, 74093675041, 74047749638, 74001220087, 73954086517, 73906349053, 73858007815, 73809062922,
  73759514490, 73709362629, 73658607445, 73607249039, 73555287506, 73502722937, 73449555417, 73395785026, 73341411838, 73286435920,
  73230857335, 73174676139, 73117892381, 73060506104, 73002517344, 72943926131, 72884732490, 72824936437, 72764537980, 72703537118,
  72641933844, 72579728141, 72516919984, 72453509339, 72389496162, 72324880400, 72259661990, 72193840859, 72127416924, 72060390090,
  71992760254, 71924527300, 71855691101, 71786251518, 71716208399, 71645561579, 71574310881, 71502456114, 71429997074, 71356933542,
  71283265285, 71208992053, 71134113583, 71058629594, 70982539789, 70905843854, 70828541457, 70750632247, 70672115856, 70592991894,
  70513259951, 70432919598, 70351970384, 70270411833, 70188243448, 70105464705, 70022075055, 69938073924, 69853460708, 69768234774,
  69682395460, 69595942071, 69508873879, 69421190121, 69332889996, 69243972663, 69154437241, 69064282805, 68973508381, 68882112946,
  68790095423, 68697454677, 68604189509, 68510298651, 68415780759, 68320634406, 68224858068, 68128450113, 68031408778, 67933735507,
  67835431727, 67736499206, 67636939864, 67536755054, 67435946109, 67334514320, 67232460984, 67129787380, 67026494767, 66922584387,
  66818057437, 66712915121, 66607158624, 66500789114, 66393807739, 66286215603, 66178013762, 66069203310, 65959785375, 65849760958,
  65739131013, 65627896586, 65516058676, 65403618291, 65290576562, 65176934401, 65062692674, 64947852256, 64832414061, 64716378925,
  64599747665, 64482521079, 64364699946, 64246285025, 64127277086, 64007676879, 63887485104, 63766702442, 63645329585, 63523367204,
  63400816014, 63277676647, 63153949618, 63029635488, 62904734796, 62779248612, 62653176974, 62526520393, 62399279358, 62271454338,
  62143045780, 62014054111, 61884479737, 61754323041, 61623584351, 61492264009, 61360362333, 61227879621, 61094816147, 60961172164,
  60826947866, 60692143461, 60556759134, 60420795046, 60284251336, 60147128080, 60009425370, 59871143274, 59732281835, 59592841071,
  59452820977, 59312221522, 59171042650, 59029284238, 58886946180, 58744028342, 58600530565, 58456452662, 58311794420, 58166556115,
  58020738423, 57874340949, 57727363357, 57579805194, 57431665977, 57282945284, 57133642571, 56983757263, 56833289312, 56682238076,
  56530602879, 56378383014, 56225577739, 56072186278, 55918207820, 55763641620, 55608486794, 55452742422, 55296407547, 55139481278,
  54981962580, 54823850377, 54665143662, 54505841276, 54345942357, 54185445771, 54024350224, 53862654378, 53700356848, 53537456201,
  53373951077, 53209839943, 53045121214, 52879793252, 52713854365, 52547302938, 52380137164, 52212355178, 52043955053, 51874935002,
  51705293076, 51535026954, 51364134567, 51192613701, 51020461937, 50847677023, 50674256366, 50500197597, 50325497921, 50150154686,
  49974165086, 49797526208, 49620235062, 49442288534, 49263683378, 49084416254, 48904483704, 48723882146, 48542607879, 48360657033,
  48178025737, 47994709817, 47810704935, 47626006583, 47440610067, 47254510496, 47067702773, 46880181574, 46691941340, 46502976252,
  46313280282, 46122847014, 45931669704, 45739741253, 45547054170, 45353600532, 45159371941, 44964359467, 44768553609, 44571944148,
  44374520092, 44176269556, 43977179604, 43777236057, 43576423211, 43374723481, 43172116869, 42968579310, 42764653950, 42560339049,
  42355694446, 42150747387, 41945403450, 41739660833, 41533513448, 41326963719, 41120009787, 40912649771, 40704881772, 40496699481,
  40288105350, 40079097419, 39869673705, 39659832207, 39449566380, 39238869594, 39027748891, 38816211398, 38604236504, 38391817350,
  38178970483, 37965689012, 37751975475, 37537851563, 37323281500, 37108258142, 36892783981, 36676866444, 36460493326, 36243662197,
  36026370589, 35808616024, 35590395982, 35371713017, 35152564581, 34932942920, 34712845378, 34492274543, 34271227726, 34049712848,
  33827716526, 33605219774, 33382230530, 33158745911, 32934856609, 32710388321, 32485421331, 32259952623, 32033979142, 31807497789,
  31580505423, 31352998859, 31124974868, 30896424271, 30667349653, 30437747642, 30207614817, 29976947707, 29745742790, 29513990299,
  29281692803, 29048846618, 28815448013, 28581493177, 28346971783, 28111886387, 27876233021, 27640007624, 27403206084, 27165824222,
  26927857789, 26689302465, 26450146931, 26210393655, 25970038094, 25729075624, 25487501540, 25245311055, 25002587070, 24759397958,
  24515562374, 24271089926, 24025960328, 23780168074, 23533722945, 23286603847, 23038804980, 22790415454, 22541334070, 22291554640,
  22041070881, 21789876348, 21537964478, 21285328585, 21031978960, 20777891432, 20523058870, 20267473950, 20011147218, 19754052985,
  19496183451, 19237549315, 18978123628, 18717955574, 18456998283, 18195223488, 17932622172, 17669185046, 17404902602, 17139785937,
  16873804127, 16606946877, 16339203632, 16070563497, 15801037769, 15530592419, 15259215574, 14986895028, 14713652506, 14439458839,
  14164248626, 13888062395, 13610873653, 13332645263, 13053403062, 12773086865, 12491732072, 12209264262, 11925704607, 11641024288,
  11355202450, 11068223152, 10780062086, 10490693739, 10200099175, 9908254719, 9615135829, 9320718733, 9024971071, 8727888754,
  8429416394, 8129522102, 7828172252, 7525331040, 7220960192, 6915019844, 6607466348, 6298254176, 5987333877, 5674663878,
  5360172175, 5043796812, 4725470581, 4405119756, 4082663411, 3758012845, 3431069171, 3101726438, 2769853075, 2435307519,
  2097926900, 1757520610, 1413864695, 1066685347, 715647205, 360322641, 0]

private def c170_out : List Nat :=
[0, 302050771, 603499874, 904347269, 1204592919, 1504236784, 1803278826, 2101719007, 2399557288, 2696793631,
  2993427998, 3289460350, 3584890650, 3879718860, 4173944942, 4467568858, 4760590570, 5053010041, 5344827234, 5636042111,
  5926654635, 6216664769, 6506072475, 6794877717, 7083080458, 7370680660, 7657678287, 7944073303, 8229865671, 8515055354,
  8799642316, 9083626521, 9367007932, 9649786514, 9931962230, 10213535045, 10494504922, 10774871826, 11054635721, 11333796572,
  11612354343, 11890308999, 12167660505, 12444408826, 12720553926, 12996095771, 13271034325, 13545369554, 13819101423, 14092229898,
  14364754944, 14636676527, 14907994613, 15178709168, 15448820157, 15718327547, 15987231303, 16255531392, 16523227781, 16790320436,
  17056809323, 17322694410, 17587975663, 17852653049, 18116726535, 18380196088, 18643061676, 18905323266, 19166980826, 19428034323,
  19688483725, 19948329000, 20207570116, 20466207041, 20724239743, 20981668191, 21238492353, 21494712198, 21750327694, 22005338811,
  22259745517, 22513547782, 22766745575, 23019338865, 23271327622, 23522711816, 23773491416, 24023666393, 24273236716, 24522202356,
  24770563283, 25018319467, 25265470879, 25512017490, 25757959271, 26003296193, 26248028227, 26492155344, 26735677516, 26978594715,
  27220906912, 27462614079, 27703716188, 27944213212, 28184105123, 28423391893, 28662073495, 28900149902, 29137621087, 29374487022,
  29610747682, 29846403039, 30081453067, 30315897740, 30549737031, 30782970915, 31015599365, 31247622356, 31479039862, 31709851858,
  31940058319, 32169659219, 32398654534, 32627044238, 32854828307, 33082006716, 33308579441, 33534546458, 33759907742, 33984663270,
  34208813017, 34432356960, 34655295075, 34877627339, 35099353728, 35320474219, 35540988789, 35760897415, 35980200074, 36198896744,
  36416987402, 36634472025, 36851350591, 37067623077, 37283289462, 37498349723, 37712803838, 37926651786, 38139893544, 38352529091,
  38564558405, 38775981465, 38986798249, 39197008736, 39406612904, 39615610732, 39824002199, 40031787283, 40238965964, 40445538220,
  40651504030, 40856863373, 41061616228, 41265762574, 41469302390, 41672235656, 41874562350, 42076282452, 42277395941, 42477902796,
  42677802997, 42877096523, 43075783354, 43273863469, 43471336847, 43668203469, 43864463313, 44060116360, 44255162589, 44449601980,
  44643434513, 44836660168, 45029278924, 45221290762, 45412695662, 45603493605, 45793684570, 45983268538, 46172245489, 46360615404,
  46548378264, 46735534049, 46922082740, 47108024318, 47293358764, 47478086059, 47662206185, 47845719122, 48028624853, 48210923359,
  48392614622, 48573698623, 48754175345, 48934044770, 49113306880, 49291961658, 49470009086, 49647449147, 49824281824, 50000507100,
  50176124958, 50351135382, 50525538356, 50699333863, 50872521888, 51045102414, 51217075426, 51388440909, 51559198847, 51729349226,
  51898892030, 52067827245, 52236154857, 52403874851, 52570987214, 52737491932, 52903388991, 53068678378, 53233360081, 53397434086,
  53560900381, 53723758953, 53886009791, 54047652883, 54208688217, 54369115782, 54528935567, 54688147561, 54846751753, 55004748133,
  55162136692, 55318917419, 55475090305, 55630655341, 55785612517, 55939961826, 56093703258, 56246836806, 56399362461, 56551280216,
  56702590064, 56853291997, 57003386009, 57152872093, 57301750243, 57450020453, 57597682717, 57744737029, 57891183384, 58037021777,
  58182252204, 58326874660, 58470889140, 58614295641, 58757094158, 58899284689, 59040867230, 59181841777, 59322208328, 59461966880,
  59601117431, 59739659979, 59877594521, 60014921056, 60151639582, 60287750097, 60423252600, 60558147090, 60692433566, 60826112027,
  60959182473, 61091644903, 61223499316, 61354745712, 61485384091, 61615414453, 61744836797, 61873651124, 62001857433, 62129455725,
  62256446000, 62382828258, 62508602499, 62633768723, 62758326930, 62882277121, 63005619295, 63128353452, 63250479592, 63371997714,
  63492907818, 63613209904, 63732903971, 63851990017, 63970468042, 64088338044, 64205600021, 64322253971, 64438299892, 64553737781,
  64668567635, 64782789451, 64896403224, 65009408951, 65121806626, 65233596243, 65344777797, 65455351281, 65565316687, 65674674008,
  65783423234, 65891564356, 65999097363, 66106022245, 66212338990, 66318047587, 66423148023, 66527640285, 66631524360, 66734800236,
  66837467898, 66939527333, 67040978528, 67141821468, 67242056140, 67341682530, 67440700624, 67539110408, 67636911868, 67734104991,
  67830689764, 67926666173, 68022034206, 68116793850, 68210945093, 68304487923, 68397422329, 68489748299, 68581465823, 68672574891,
  68763075492, 68852967618, 68942251260, 69030926410, 69118993060, 69206451204, 69293300835, 69379541948, 69465174537, 69550198598,
  69634614128, 69718421123, 69801619581, 69884209501, 69966190882, 70047563724, 70128328027, 70208483794, 70288031026, 70366969727,
  70445299900, 70523021550, 70600134683, 70676639305, 70752535423, 70827823045, 70902502180, 70976572837, 71050035027, 71122888761,
  71195134051, 71266770911, 71337799354, 71408219394, 71478031047, 71547234329, 71615829257, 71683815848, 71751194122, 71817964097,
  71884125794, 71949679234, 72014624438, 72078961429, 72142690230, 72205810864, 72268323357, 72330227733, 72391524019, 72452212241,
  72512292426, 72571764602, 72630628798, 72688885043, 72746533367, 72803573800, 72860006373, 72915831117, 72971048065, 73025657249,
  73079658703, 73133052459, 73185838552, 73238017016, 73289587886, 73340551197, 73390906984, 73440655282, 73489796128, 73538329557,
  73586255606, 73633574311, 73680285708, 73726389834, 73771886726, 73816776419, 73861058951, 73904734357, 73947802674, 73990263937,
  74032118183, 74073365446, 74114005762, 74154039166, 74193465692, 74232285373, 74270498243, 74308104335, 74345103680, 74381496310,
  74417282256, 74452461547, 74487034213, 74521000281, 74554359778, 74587112730, 74619259162, 74650799097, 74681732557, 74712059563,
  74741780135, 74770894290, 74799402045, 74827303415, 74854598412, 74881287048, 74907369331, 74932845269, 74957714866, 74981978125,
  75005635047, 75028685629, 75051129867, 75072967754, 75094199280, 75114824431, 75134843192, 75154255544, 75173061464, 75191260927,
  75208853903, 75225840358, 75242220256, 75257993556, 75273160212, 75287720174, 75301673388, 75315019794, 75327759327, 75339891918,
  75351417491, 75362335964, 75372647250, 75382351254, 75391447875, 75399937005, 75407818527, 75415092316, 75421758239, 75427816153,
  75433265924, 75438107428, 75442340550, 75445965189, 75448981252, 75451388654, 75453187319, 75454377177, 75454958168, 75454930238,
  75454293342, 75453047442, 75451192507, 75448728513, 75445655443, 75441973287, 75437682041, 75432781708, 75427272297, 75421153823,
  75414426308, 75407089779, 75399144268, 75390589813, 75381426459, 75371654256, 75361273260, 75350283530, 75338685132, 75326478135,
  75313662614, 75300238648, 75286206319, 75271565714, 75256316925, 75240460046, 75223995175, 75206922415, 75189241871, 75170953653,
  75152057872, 75132554644, 75112444088, 75091726325, 75070401479, 75048469676, 75025931047, 75002785723, 74979033837, 74954675524,
  74929710922, 74904140169, 74877963406, 74851180776, 74823792421, 74795798487, 74767199119, 74737994464, 74708184669, 74677769882,
  74646750253, 74615125930, 74582897063, 74550063802, 74516626296, 74482584695, 74447939147, 74412689802, 74376836807, 74340380311,
  74303320460, 74265657400, 74227391275, 74188522230, 74149050406, 74108975944, 74068298982, 74027019658, 73985138107, 73942654462,
  73899568857, 73855881429, 73811592311, 73766701635, 73721209529, 73675116117, 73628421519, 73581125852, 73533229229, 73484731762,
  73435633559, 73385934722, 73335635348, 73284735531, 73233235359, 73181134914, 73128434274, 73075133511, 73021232690, 72966731872,
  72911631112, 72855930457, 72799629949, 72742729622, 72685229505, 72627129621, 72568429986, 72509130608, 72449231488, 72388732618,
  72327633981, 72265935554, 72203637303, 72140739186, 72077241152, 72013143140, 71948445079, 71883146888, 71817248476, 71750749741,
  71683650572, 71615950845, 71547650425, 71478749165, 71409246905, 71339143473, 71268438685, 71197132341, 71125224229, 71052714122,
  70979601779, 70905886944, 70831569345, 70756648693, 70681124684, 70604996996, 70528265289, 70450929205, 70372988366, 70294442377,
  70215290819, 70135533256, 70055169228, 69974198253, 69892619824, 69810433411, 69727638458, 69644234381, 69560220570, 69475596385,
  69390361155, 69304514178, 69218054718, 69130982004, 69043295228, 68954993542, 68866076057, 68776541839, 68686389908, 68595619233,
  68504228730, 68412217255, 68319583602, 68226326496, 68132444586, 68037936437, 67942800517, 67847035188, 67750638678, 67653612419,
  67555957824, 67457676649, 67358770801, 67259241620, 67159090428, 67058318502, 66956927128, 66854917571, 66752291079, 66649048881,
  66545192162, 66440722114, 66335639910, 66229946706, 66123643639, 66016731800, 65909212234, 65801086024, 65692354285, 65583018007,
  65473078133, 65362535697, 65251391687, 65139647101, 65027303057, 64914360457, 64800820155, 64686683016, 64571949942, 64456621759,
  64340699273, 64224183272, 64107074523, 63989373776, 63871081789, 63752199302, 63632727005, 63512665569, 63392015674, 63270777983,
  63148953200, 63026541946, 62903544727, 62779962093, 62655794574, 62531043230, 62405708089, 62279789652, 62153288398, 62026204787,
  61898539257, 61770292225, 61641464087, 61512055217, 61382065934, 61251496570, 61120347434, 60988618815, 60856310978, 60723424167,
  60589958567, 60455914376, 60321291771, 60186090904, 60050311905, 59913954841, 59777019796, 59639506829, 59501415974, 59362747241,
  59223500616, 59083676060, 58943273508, 58802292830, 58660733910, 58518596607, 58375880753, 58232586153, 58088712586, 57944260320,
  57799230022, 57653621290, 57507433780, 57360667032, 57213320554, 57065393916, 56916886567, 56767797924, 56618127931, 56467875939,
  56317041265, 56165623193, 56013620974, 55861033825, 55707860928, 55554101529, 55399754738, 55244819628, 55089295234, 54933180658,
  54776474858, 54619176751, 54461285323, 54302799408, 54143718136, 53984040367, 53823764801, 53662890092, 53501414848, 53339337630,
  53176657071, 53013371631, 52849479718, 52684979689, 52519869844, 52354148562, 52187814029, 52020864374, 51853297663, 51685112104,
  51516305741, 51346876246, 51176821544, 51006139415, 50834827435, 50662883345, 50490304545, 50317088660, 50143232890, 49968734577,
  49793590908, 49617798964, 49441355750, 49264258146, 49086502899, 48908086665, 48729005980, 48549257255, 48368836784, 48187740691,
  48005965100, 47823505831, 47640358541, 47456518715, 47271981655, 47086742464, 46900796039, 46714137052, 46526759937, 46338658871,
  46149827820, 45960260363, 45769949750, 45578888878, 45387070250, 45194485938, 45001127540, 44806986119, 44612052170, 44416315469,
  44219765018, 44022388928, 43824174258, 43625106824, 43425170917, 43224348947, 43022620912, 42819962741, 42616916769, 42413481256,
  42209716041, 42005648370, 41801183821, 41596320592, 41391052595, 41185382254, 40979307710, 40772827082, 40565938471, 40358635568,
  40150920825, 39942792282, 39734247956, 39525285846, 39315899407, 39106082009, 38895840694, 38685182589, 38474087083, 38262547317,
  38050579838, 37838177755, 37625343606, 37412099082, 37198408407, 36984264437, 36769669664, 36554631515, 36339137785, 36123186044,
  35906773824, 35689898647, 35472557993, 35254754416, 35036485368, 34817743095, 34598524941, 34378833494, 34158666065, 33938030575,
  33716913641, 33495296277, 33273186421, 33050581190, 32827571276, 32603982376, 32379894774, 32155305454, 31930211361, 31704609396,
  31478496418, 31251869242, 31024724639, 30797053430, 30568858200, 30340135577, 30110882140, 29881094418, 29650768889, 29419895786,
  29188477678, 28956510881, 28723991664, 28490916216, 28257274210, 28023068202, 27788294224, 27552948215, 27317026063, 27080523589,
  26843436544, 26605760608, 26367484462, 26128610574, 25889134401, 25649051319, 25408356623, 25167045526, 24925200929, 24682891205,
  24439935009, 24196341949, 23952091739, 23707178873, 23461613132, 23215373422, 22968453943, 22720943805, 22472741809, 22223841767,
  21974237396, 21723922251, 21472889769, 21221133264, 20968663027, 20715454887, 20461501713, 20206796181, 19951348837, 19695133992,
  19438143846, 19180389097, 18921842798, 18662554132, 18402476229, 18141580822, 17879858894, 17617301156, 17353898100, 17089660823,
  16824558401, 16558580539, 16291716682, 16023955935, 15755309595, 15485743633, 15215246175, 14943805017, 14671441883, 14398127604,
  14123796779, 13848489936, 13572180582, 13294831580, 13016468767, 12737031958, 12456556553, 12174968131, 11892287864, 11608486933,
  11323544483, 11037444573, 10750162895, 10461673936, 10171958760, 9880993692, 9588754189, 9295216481, 9000348207, 8704145278,
  8406552306, 8107537402, 7807066940, 7505105116, 7201613656, 6896552696, 6589878588, 6281545804, 5971504893, 5659714282,
  5346101967, 5030605992, 4713159149, 4393687712, 4072110755, 3748339577, 3422275291, 3093811946, 2762817971, 2429151803,
  2092650572, 1753123670, 1410347143, 1064047183, 713888429, 359443253, 0]

private def c171_out : List Nat :=
[0, 298501893, 596407302, 893716209, 1190428596, 1486544446, 1782063741, 2076986463, 2371312594, 2665042117,
  2958175014, 3250711267, 3542650859, 3833993773, 4124739991, 4414889495, 4704442268, 4993398292, 5281757551, 5569520026,
  5856685701, 6143254558, 6429226580, 6714601750, 6999380050, 7283561464, 7567145974, 7850133563, 8132524214, 8414317910,
  8695514634, 8976114369, 9256117098, 9535522805, 9814331472, 10092543083, 10370157621, 10647175069, 10923595410, 11199418628,
  11474644706, 11749273628, 12023305377, 12296739936, 12569577289, 12841817420, 13113460312, 13384505949, 13654954314, 13924805391,
  14194059164, 14462715617, 14730774734, 14998236499, 15265100895, 15531367907, 15797037519, 16062109715, 16326584479, 16590461795,
  16853741647, 17116424020, 17378508898, 17639996266, 17900886108, 18161178409, 18420873153, 18679970325, 18938469909, 19196371891,
  19453676255, 19710382986, 19966492069, 20222003489, 20476917231, 20731233281, 20984951623, 21238072243, 21490595126, 21742520258,
  21993847624, 22244577210, 22494709001, 22744242983, 22993179141, 23241517462, 23489257931, 23736400535, 23982945259, 24228892090,
  24474241014, 24718992017, 24963145085, 25206700205, 25449657363, 25692016546, 25933777741, 26174940934, 26415506113, 26655473264,
  26894842374, 27133613430, 27371786419, 27609361329, 27846338147, 28082716860, 28318497456, 28553679922, 28788264246, 29022250416,
  29255638419, 29488428243, 29720619877, 29952213308, 30183208524, 30413605514, 30643404266, 30872604768, 31101207008, 31329210975,
  31556616658, 31783424045, 32009633125, 32235243887, 32460256319, 32684670411, 32908486151, 33131703529, 33354322534, 33576343154,
  33797765379, 34018589199, 34238814602, 34458441578, 34677470117, 34895900208, 35113731840, 35330965003, 35547599687, 35763635882,
  35979073577, 36193912761, 36408153425, 36621795558, 36834839150, 37047284191, 37259130671, 37470378579, 37681027905, 37891078639,
  38100530771, 38309384291, 38517639188, 38725295452, 38932353073, 39138812040, 39344672343, 39549933972, 39754596916, 39958661165,
  40162126709, 40364993537, 40567261639, 40768931004, 40970001621, 41170473481, 41370346572, 41569620884, 41768296406, 41966373128,
  42163851039, 42360730128, 42557010385, 42752691799, 42947774359, 43142258054, 43336142874, 43529428808, 43722115845, 43914203975,
  44105693187, 44296583470, 44486874814, 44676567208, 44865660641, 45054155102, 45242050581, 45429347068, 45616044552, 45802143022,
  45987642468, 46172542879, 46356844246, 46540546557, 46723649803, 46906153973, 47088059058, 47269365047, 47450071930, 47630179697,
  47809688339, 47988597845, 48166908206, 48344619413, 48521731456, 48698244325, 48874158012, 49049472507, 49224187801, 49398303885,
  49571820750, 49744738388, 49917056790, 50088775948, 50259895853, 50430416497, 50600337872, 50769659971, 50938382785, 51106506307,
  51274030530, 51440955446, 51607281048, 51773007329, 51938134283, 52102661902, 52266590181, 52429919113, 52592648692, 52754778912,
  52916309767, 53077241251, 53237573360, 53397306088, 53556439430, 53714973381, 53872907937, 54030243093, 54186978845, 54343115189,
  54498652121, 54653589637, 54807927734, 54961666409, 55114805658, 55267345479, 55419285869, 55570626826, 55721368347, 55871510430,
  56021053073, 56169996275, 56318340034, 56466084348, 56613229217, 56759774640, 56905720615, 57051067143, 57195814222, 57339961853,
  57483510035, 57626458769, 57768808055, 57910557893, 58051708283, 58192259227, 58332210725, 58471562778, 58610315388, 58748468555,
  58886022281, 59022976567, 59159331415, 59295086827, 59430242804, 59564799348, 59698756461, 59832114145, 59964872402, 60097031235,
  60228590645, 60359550634, 60489911204, 60619672358, 60748834098, 60877396426, 61005359343, 61132722852, 61259486955, 61385651654,
  61511216950, 61636182845, 61760549341, 61884316439, 62007484140, 62130052446, 62252021357, 62373390874, 62494160997, 62614331726,
  62733903061, 62852875002, 62971247548, 63089020698, 63206194450, 63322768803, 63438743754, 63554119300, 63668895438, 63783072164,
  63896649474, 64009627362, 64122005823, 64233784851, 64344964438, 64455544577, 64565525259, 64674906474, 64783688212, 64891870463,
  64999453215, 65106436456, 65212820174, 65318604355, 65423788987, 65528374056, 65632359549, 65735745451, 65838531748, 65940718426,
  66042305470, 66143292866, 66243680599, 66343468655, 66442657019, 66541245677, 66639234614, 66736623817, 66833413271, 66929602963,
  67025192879, 67120183006, 67214573331, 67308363841, 67401554524, 67494145369, 67586136364, 67677527498, 67768318761, 67858510142,
  67948101632, 68037093222, 68125484904, 68213276670, 68300468512, 68387060424, 68473052400, 68558444434, 68643236522, 68727428659,
  68811020842, 68894013068, 68976405335, 69058197641, 69139389986, 69219982370, 69299974793, 69379367257, 69458159764, 69536352317,
  69613944920, 69690937577, 69767330293, 69843123074, 69918315927, 69992908860, 70066901880, 70140294997, 70213088220, 70285281560,
  70356875028, 70427868636, 70498262397, 70568056324, 70637250431, 70705844733, 70773839246, 70841233985, 70908028968, 70974224213,
  71039819738, 71104815562, 71169211704, 71233008185, 71296205025, 71358802246, 71420799871, 71482197922, 71542996422, 71603195395,
  71662794865, 71721794857, 71780195397, 71837996510, 71895198224, 71951800565, 72007803560, 72063207237, 72118011624, 72172216750,
  72225822643, 72278829333, 72331236849, 72383045221, 72434254478, 72484864651, 72534875769, 72584287863, 72633100963, 72681315099,
  72728930302, 72775946602, 72822364029, 72868182613, 72913402384, 72958023371, 73002045605, 73045469114, 73088293927, 73130520072,
  73172147578, 73213176471, 73253606779, 73293438529, 73332671745, 73371306453, 73409342678, 73446780442, 73483619769, 73519860680,
  73555503195, 73590547335, 73624993118, 73658840561, 73692089680, 73724740490, 73756793004, 73788247235, 73819103192, 73849360885,
  73879020320, 73908081503, 73936544437, 73964409123, 73991675561, 74018343748, 74044413679, 74069885346, 74094758739, 74119033847,
  74142710654, 74165789142, 74188269290, 74210151075, 74231434469, 74252119442, 74272205961, 74291693988, 74310583482, 74328874399,
  74346566689, 74363660299, 74380155171, 74396051242, 74411348446, 74426046710, 74440145956, 74453646102, 74466547057, 74478848727,
  74490551010, 74501653797, 74512156972, 74522060411, 74531363983, 74540067546, 74548170951, 74555674056, 74562576729, 74568878847,
  74574580297, 74579680977, 74584180794, 74588079664, 74591377509, 74594074259, 74596169852, 74597664233, 74598557355, 74598849177,
  74598539665, 74597628793, 74596116540, 74594002893, 74591287845, 74587971394, 74584053544, 74579534306, 74574413697, 74568691738,
  74562368456, 74555443884, 74547918060, 74539791028, 74531062837, 74521733540, 74511803195, 74501271864, 74490139614, 74478406517,
  74466072647, 74453138083, 74439602907, 74425467205, 74410731068, 74395394588, 74379457862, 74362920989, 74345784071, 74328047215,
  74309710529, 74290774125, 74271238115, 74251102615, 74230367745, 74209033626, 74187100380, 74164568131, 74141437004, 74117707127,
  74093378630, 74068451642, 74042926295, 74016802721, 73990081054, 73962761428, 73934843979, 73906328842, 73877216153, 73847506049,
  73817198666, 73786294140, 73754792608, 73722694206, 73689999070, 73656707336, 73622819138, 73588334609, 73553253883, 73517577092,
  73481304367, 73444435838, 73406971632, 73368911876, 73330256695, 73291006211, 73251160546, 73210719818, 73169684146, 73128053653,
  73085828458, 73043008678, 72999594426, 72955585811, 72910982939, 72865785912, 72819994828, 72773609784, 72726630872, 72679058181,
  72630891793, 72582131786, 72532778233, 72482831202, 72432290756, 72381156951, 72329429839, 72277109464, 72224195867, 72170689080,
  72116589130, 72061896037, 72006609814, 71950730470, 71894258006, 71837192415, 71779533683, 71721281787, 71662436697, 71602998373,
  71542966769, 71482341827, 71421123481, 71359311656, 71296906267, 71233907220, 71170314408, 71106127716, 71041347018, 70975972177,
  70910003043, 70843439456, 70776281243, 70708528217, 70640180180, 70571236920, 70501698212, 70431563815, 70360833476, 70289506925,
  70217583877, 70145064032, 70071947072, 69998232663, 69923920453, 69849010073, 69773501133, 69697393224, 69620685919, 69543378768,
  69465471301, 69386963025, 69307853423, 69228141954, 69147828052, 69066911124, 68985390549, 68903265678, 68820535832, 68737200299,
  68653258336, 68568709163, 68483551965, 68397785886, 68311410031, 68224423459, 68136825185, 68048614172, 67959789330, 67870349513,
  67780293511, 67689620045, 67598327763, 67506415228, 67413880909, 67320723167, 67226940235, 67132533510, 67037504373, 66941854185,
  66845584650, 66748697622, 66651194390, 66553076227, 66454344361, 66355000029, 66255044448, 66154478819, 66053304323, 65951522097,
  65849133288, 65746139023, 65642540411, 65538338543, 65433534465, 65328129179, 65222123721, 65115519165, 65008316455, 64900516492,
  64792120267, 64683128725, 64573542821, 64463363631, 64352592016, 64241228789, 64129274773, 64016730831, 63903597748, 63789876291,
  63675567209, 63560671230, 63445189064, 63329121432, 63212469035, 63095232526, 62977412538, 62859009716, 62740024684, 62620458109,
  62500310578, 62379582561, 62258274572, 62136387106, 62013921186, 61890876808, 61767254439, 61643054525, 61518277491, 61392923742,
  61266993663, 61140487617, 61013405946, 60885748937, 60757516890, 60628710084, 60499328775, 60369373199, 60238843569, 60107740040,
  59976062781, 59843811938, 59710987635, 59577589973, 59443618992, 59309074746, 59173957266, 59038266559, 58902002608, 58765165371,
  58627754783, 58489770753, 58351213124, 58212081755, 58072376479, 57932097103, 57791243408, 57649815147, 57507812561, 57365236289,
  57222085904, 57078361040, 56934061213, 56789185911, 56643734681, 56497706949, 56351102112, 56203920090, 56056160213, 55907821778,
  55758904049, 55609406257, 55459327600, 55308667241, 55157424407, 55005598190, 54853187644, 54700191786, 54546609701, 54392440330,
  54237682572, 54082335398, 53926397625, 53769868365, 53612746463, 53455030603, 53296719425, 53137811523, 52978305443, 52818199805,
  52657493055, 52496183589, 52334269751, 52171749830, 52008622192, 51844885012, 51680536408, 51515574436, 51349997292, 51183803011,
  51016989258, 50849553947, 50681494850, 50512809536, 50343495738, 50173550850, 50002972490, 49831757853, 49659904275, 49487408939,
  49314268922, 49140481226, 48966042727, 48790950171, 48615200213, 48438789387, 48261714105, 48083970661, 47905555181, 47726463790,
  47546692313, 47366236410, 47185091573, 47003253108, 46820716127, 46637475537, 46453526018, 46268862016, 46083477721, 45897367112,
  45710523784, 45522941006, 45334611694, 45145528374, 44955683142, 44765067622, 44573672909, 44381489530, 44188507298, 43994715258,
  43800101566, 43604653333, 43408356436, 43211195233, 43013152212, 42814207463, 42614337031, 42414080530, 42213436228, 42012402385,
  41811038840, 41609372839, 41407309960, 41204848401, 41001982074, 40798713403, 40595040529, 40390961571, 40186474630, 39981573397,
  39776260324, 39570533451, 39364390795, 39157830355, 38950845586, 38743429857, 38535590212, 38327333777, 38118639940, 37909501844,
  37699936035, 37489935622, 37279503143, 37068660289, 36857371284, 36645628984, 36433435881, 36220799402, 36007707342, 35794157271,
  35580146721, 35365673214, 35150734230, 34935332323, 34719464945, 34503124342, 34286307858, 34069018081, 33851252322, 33633018502,
  33414303238, 33195087544, 32975379358, 32755175797, 32534567553, 32313380323, 32091694391, 31869506741, 31646814317, 31423614022,
  31199902714, 30975677208, 30750934275, 30525664736, 30299871176, 30073550222, 29846698455, 29619312403, 29391388543, 29162917110,
  28933900672, 28704335544, 28474217997, 28243544219, 28012303883, 27780499545, 27548127237, 27315182898, 27081662416, 26847561611,
  26612876236, 26377601970, 26141727493, 25905255275, 25668180772, 25430499360, 25192206334, 24953296907, 24713853980, 24473945926,
  24233391400, 23992200010, 23750351470, 23507840274, 23264676203, 23020838163, 22776320354, 22531211886, 22285411560, 22038913188,
  21791710487, 21543797012, 21295166200, 21045811365, 20795742798, 20544936327, 20293384823, 20041080961, 19788035287, 19534222112,
  19279633636, 19024280557, 18768135928, 18511248932, 18253572698, 17995078961, 17735758703, 17475602635, 17214601249, 16952765642,
  16690064889, 16426488696, 16162026509, 15896667432, 15630422762, 15363258469, 15095162681, 14826123193, 14556161729, 14285249120,
  14013319965, 13740414792, 13466507108, 13191559776, 12915598633, 12638563494, 12360489759, 12081303007, 11801024410, 11519625149,
  11237084369, 10953386129, 10668506121, 10382418832, 10095105326, 9806541928, 9516704095, 9225568057, 8933101453, 8639300194,
  8344108892, 8047495657, 7749426865, 7449866710, 7148776920, 6846117630, 6541845192, 6235914078, 5928274836, 5618885894,
  5307675249, 4994580943, 4679535770, 4362466002, 4043290715, 3721921207, 3398258591, 3072196916, 2743604611, 2412340113,
  2078240552, 1741115320, 1400740463, 1056842173, 709085089, 357041583, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 996 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 866 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118598343 119517710 1000000 tailC_130_1024 866 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 809679325075 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    809679325075 * 919367 ^ 300 ≤ 10 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 10 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 996, (runPrimalTours 996 130 1024 300 (gsInitList180 996)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 996) (b := 130) (epsP := 1024) (s_sub_b := 866) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118598343) (bp := 119517710) (p := 919367) (q := 1000000)
    (D := 1000000000) (A := 809679325075) (B := 10) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 996 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 827) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 996 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 826) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 996 170 44000 2 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 826) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 996 170 44000 16 c169_out = c170_out := by
  have ha0 : runPrimalTours 996 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 996 170 44000 16 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 996 170 44000 t c169_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 996 170 44000 14 2 c169_out).trans
        ((congrArg (runPrimalTours 996 170 44000 2) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 996 171 44000 7 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 825) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 996 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 996 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 296831754 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 996 W14_D_FIN W14_EPS_172 (runCone 996 w14OuterCone c171_out) = 296831754 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 296831754 D24 (69484860 * 69484860) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 996 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 996 996 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 996 996 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 996, (gsSchedUQ24_180 996 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 996 w14OuterStages = (runPrimalTours 996 171 W14_EPS_172 7 (runPrimalTours 996 170 W14_EPS_172 16 (runPrimalTours 996 169 W14_EPS_172 3 (runPrimalTours 996 130 W14_EPS_PRE 300 (gsInitList180 996))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 996 w14OuterStages = (runPrimalTours 996 171 44000 7 (runPrimalTours 996 170 44000 16 (runPrimalTours 996 169 44000 3 (runPrimalTours 996 130 1024 300 (gsInitList180 996))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 996, (runPrimalTours 996 169 44000 3 (runPrimalTours 996 130 1024 300 (gsInitList180 996))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 996, (runPrimalTours 996 170 44000 16 (runPrimalTours 996 169 44000 3 (runPrimalTours 996 130 1024 300 (gsInitList180 996)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 996 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 996) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 996) (le_refl 996)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 996) (le_refl 996)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 296831754 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 996 W14_D_FIN W14_EPS_172
            (runCone 996 w14OuterCone (gsSchedUQ24_180 996 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 996 W14_D_FIN W14_EPS_172 (runCone 996 w14OuterCone c171_out) := hmono_n
      _ = 296831754 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((296831754 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((69484860 * 69484860 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
