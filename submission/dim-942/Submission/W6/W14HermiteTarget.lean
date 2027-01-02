import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 942` Hermite Multiplier (`gamma = 42504761 / 10000 = 4250.476100`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 170x18 -> 171x9` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `280339974` (`gamma_exact = 4250.459116 <= 4250.476100`).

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
def W14_GAMMA_NUM : Nat := 42504761
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 250 W14_EPS_PRE
  , .primal 170 18 W14_EPS_172
  , .primal 171 9 W14_EPS_172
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
[0, 2376860608, 4748669440, 7115426496, 9477131776, 11833785280, 14185387008, 16531936960, 18873435136, 21209881536,
  23541276160, 25867619008, 28188910080, 30505149376, 32816336896, 35122472640, 37423556608, 39719588800, 42010569216, 44296497856,
  46577374720, 48853199808, 51123973120, 53389694656, 55650364416, 57905982400, 60156548608, 62402063040, 64642525696, 66877936576,
  69108295680, 71333603008, 73553858560, 75769062336, 77979214336, 80184314560, 82384363008, 84579359680, 86769304576, 88954197696,
  91134039040, 93308828608, 95478566400, 97643252416, 99802886656, 101957469120, 104106999808, 106251478720, 108390905856, 110525281216,
  112654604800, 114778876608, 116898096640, 119012264896, 121121381376, 123225446080, 125324459008, 127418420160, 129507329536, 131591187136,
  133669992960, 135743747008, 137812449280, 139876099776, 141934698496, 143988245440, 146036740608, 148080184000, 150118575616, 152151915456,
  154180203520, 156203439808, 158221624320, 160234757056, 162242838016, 164245867200, 166243844608, 168236770240, 170224644096, 172207466176,
  174185236480, 176157955008, 178125621760, 180088236736, 182045799936, 183998311360, 185945771008, 187888178880, 189825534976, 191757839296,
  193685091840, 195607292608, 197524441600, 199436538816, 201343584256, 203245577920, 205142519808, 207034409920, 208921248256, 210803034816,
  212679769600, 214551452608, 216418083840, 218279663296, 220136190976, 221987666880, 223834091008, 225675463360, 227511783936, 229343052736,
  231169269760, 232990435008, 234806548480, 236617610176, 238423620096, 240224578240, 242020484608, 243811339200, 245597142016, 247377893056,
  249153592320, 250924239808, 252689835520, 254450379456, 256205871616, 257956312000, 259701700608, 261442037440, 263177322496, 264907555776,
  266632737280, 268352867008, 270067944960, 271777971136, 273482945536, 275182868160, 276877739008, 278567558080, 280252325376, 281932040896,
  283606704640, 285276316608, 286940876800, 288600385216, 290254841856, 291904246720, 293548599808, 295187901120, 296822150656, 298451348416,
  300075494400, 301694588608, 303308631040, 304917621696, 306521560576, 308120447680, 309714283008, 311303066560, 312886798336, 314465478336,
  316039106560, 317607683008, 319171207680, 320729680576, 322283101696, 323831471040, 325374788608, 326913054400, 328446268416, 329974430656,
  331497541120, 333015599808, 334528606720, 336036561856, 337539465216, 339037316800, 340530116608, 342017864640, 343500560896, 344978205376,
  346450798080, 347918339008, 349380828160, 350838265536, 352290651136, 353737984960, 355180267008, 356617497280, 358049675776, 359476802496,
  360898877440, 362315900608, 363727872000, 365134791616, 366536659456, 367933475520, 369325239808, 370711952320, 372093613056, 373470222016,
  374841779200, 376208284608, 377569738240, 378926140096, 380277490176, 381623788480, 382965035008, 384301229760, 385632372736, 386958463936,
  388279503360, 389595491008, 390906426880, 392212310976, 393513143296, 394808923840, 396099652608, 397385329600, 398665954816, 399941528256,
  401212049920, 402477519808, 403737937920, 404993304256, 406243618816, 407488881600, 408729092608, 409964251840, 411194359296, 412419414976,
  413639418880, 414854371008, 416064271360, 417269119936, 418468916736, 419663661760, 420853355008, 422037996480, 423217586176, 424392124096,
  425561610240, 426726044608, 427885427200, 429039758016, 430189037056, 431333264320, 432472439808, 433606563520, 434735635456, 435859655616,
  436978624000, 438092540608, 439201405440, 440305218496, 441403979776, 442497689280, 443586347008, 444669952960, 445748507136, 446822009536,
  447890460160, 448953859008, 450012206080, 451065501376, 452113744896, 453156936640, 454195076608, 455228164800, 456256201216, 457279185856,
  458297118720, 459309999808, 460317829120, 461320606656, 462318332416, 463311006400, 464298628608, 465281199040, 466258717696, 467231184576,
  468198599680, 469160963008, 470118274560, 471070534336, 472017742336, 472959898560, 473897003008, 474829055680, 475756056576, 476678005696,
  477594903040, 478506748608, 479413542400, 480315284416, 481211974656, 482103613120, 482990199808, 483871734720, 484748217856, 485619649216,
  486486028800, 487347356608, 488203632640, 489054856896, 489901029376, 490742150080, 491578219008, 492409236160, 493235201536, 494056115136,
  494871976960, 495682787008, 496488545280, 497289251776, 498084906496, 498875509440, 499661060608, 500441560000, 501217007616, 501987403456,
  502752747520, 503513039808, 504268280320, 505018469056, 505763606016, 506503691200, 507238724608, 507968706240, 508693636096, 509413514176,
  510128340480, 510838115008, 511542837760, 512242508736, 512937127936, 513626695360, 514311211008, 514990674880, 515665086976, 516334447296,
  516998755840, 517658012608, 518312217600, 518961370816, 519605472256, 520244521920, 520878519808, 521507465920, 522131360256, 522750202816,
  523363993600, 523972732608, 524576419840, 525175055296, 525768638976, 526357170880, 526940651008, 527519079360, 528092455936, 528660780736,
  529224053760, 529782275008, 530335444480, 530883562176, 531426628096, 531964642240, 532497604608, 533025515200, 533548374016, 534066181056,
  534578936320, 535086639808, 535589291520, 536086891456, 536579439616, 537066936000, 537549380608, 538026773440, 538499114496, 538966403776,
  539428641280, 539885827008, 540337960960, 540785043136, 541227073536, 541664052160, 542095979008, 542522854080, 542944677376, 543361448896,
  543773168640, 544179836608, 544581452800, 544978017216, 545369529856, 545755990720, 546137399808, 546513757120, 546885062656, 547251316416,
  547612518400, 547968668608, 548319767040, 548665813696, 549006808576, 549342751680, 549673643008, 549999482560, 550320270336, 550636006336,
  550946690560, 551252323008, 551552903680, 551848432576, 552138909696, 552424335040, 552704708608, 552980030400, 553250300416, 553515518656,
  553775685120, 554030799808, 554280862720, 554525873856, 554765833216, 555000740800, 555230596608, 555455400640, 555675152896, 555889853376,
  556099502080, 556304099008, 556503644160, 556698137536, 556887579136, 557071968960, 557251307008, 557425593280, 557594827776, 557759010496,
  557918141440, 558072220608, 558221248000, 558365223616, 558504147456, 558638019520, 558766839808, 558890608320, 559009325056, 559122990016,
  559231603200, 559335164608, 559433674240, 559527132096, 559615538176, 559698892480, 559777195008, 559850445760, 559918644736, 559981791936,
  560039887360, 560092931008, 560140922880, 560183862976, 560221751296, 560254587840, 560282372608, 560305105600, 560322786816, 560335416256,
  560342993920, 560345519808, 560342993920, 560335416256, 560322786816, 560305105600, 560282372608, 560254587840, 560221751296, 560183862976,
  560140922880, 560092931008, 560039887360, 559981791936, 559918644736, 559850445760, 559777195008, 559698892480, 559615538176, 559527132096,
  559433674240, 559335164608, 559231603200, 559122990016, 559009325056, 558890608320, 558766839808, 558638019520, 558504147456, 558365223616,
  558221248000, 558072220608, 557918141440, 557759010496, 557594827776, 557425593280, 557251307008, 557071968960, 556887579136, 556698137536,
  556503644160, 556304099008, 556099502080, 555889853376, 555675152896, 555455400640, 555230596608, 555000740800, 554765833216, 554525873856,
  554280862720, 554030799808, 553775685120, 553515518656, 553250300416, 552980030400, 552704708608, 552424335040, 552138909696, 551848432576,
  551552903680, 551252323008, 550946690560, 550636006336, 550320270336, 549999482560, 549673643008, 549342751680, 549006808576, 548665813696,
  548319767040, 547968668608, 547612518400, 547251316416, 546885062656, 546513757120, 546137399808, 545755990720, 545369529856, 544978017216,
  544581452800, 544179836608, 543773168640, 543361448896, 542944677376, 542522854080, 542095979008, 541664052160, 541227073536, 540785043136,
  540337960960, 539885827008, 539428641280, 538966403776, 538499114496, 538026773440, 537549380608, 537066936000, 536579439616, 536086891456,
  535589291520, 535086639808, 534578936320, 534066181056, 533548374016, 533025515200, 532497604608, 531964642240, 531426628096, 530883562176,
  530335444480, 529782275008, 529224053760, 528660780736, 528092455936, 527519079360, 526940651008, 526357170880, 525768638976, 525175055296,
  524576419840, 523972732608, 523363993600, 522750202816, 522131360256, 521507465920, 520878519808, 520244521920, 519605472256, 518961370816,
  518312217600, 517658012608, 516998755840, 516334447296, 515665086976, 514990674880, 514311211008, 513626695360, 512937127936, 512242508736,
  511542837760, 510838115008, 510128340480, 509413514176, 508693636096, 507968706240, 507238724608, 506503691200, 505763606016, 505018469056,
  504268280320, 503513039808, 502752747520, 501987403456, 501217007616, 500441560000, 499661060608, 498875509440, 498084906496, 497289251776,
  496488545280, 495682787008, 494871976960, 494056115136, 493235201536, 492409236160, 491578219008, 490742150080, 489901029376, 489054856896,
  488203632640, 487347356608, 486486028800, 485619649216, 484748217856, 483871734720, 482990199808, 482103613120, 481211974656, 480315284416,
  479413542400, 478506748608, 477594903040, 476678005696, 475756056576, 474829055680, 473897003008, 472959898560, 472017742336, 471070534336,
  470118274560, 469160963008, 468198599680, 467231184576, 466258717696, 465281199040, 464298628608, 463311006400, 462318332416, 461320606656,
  460317829120, 459309999808, 458297118720, 457279185856, 456256201216, 455228164800, 454195076608, 453156936640, 452113744896, 451065501376,
  450012206080, 448953859008, 447890460160, 446822009536, 445748507136, 444669952960, 443586347008, 442497689280, 441403979776, 440305218496,
  439201405440, 438092540608, 436978624000, 435859655616, 434735635456, 433606563520, 432472439808, 431333264320, 430189037056, 429039758016,
  427885427200, 426726044608, 425561610240, 424392124096, 423217586176, 422037996480, 420853355008, 419663661760, 418468916736, 417269119936,
  416064271360, 414854371008, 413639418880, 412419414976, 411194359296, 409964251840, 408729092608, 407488881600, 406243618816, 404993304256,
  403737937920, 402477519808, 401212049920, 399941528256, 398665954816, 397385329600, 396099652608, 394808923840, 393513143296, 392212310976,
  390906426880, 389595491008, 388279503360, 386958463936, 385632372736, 384301229760, 382965035008, 381623788480, 380277490176, 378926140096,
  377569738240, 376208284608, 374841779200, 373470222016, 372093613056, 370711952320, 369325239808, 367933475520, 366536659456, 365134791616,
  363727872000, 362315900608, 360898877440, 359476802496, 358049675776, 356617497280, 355180267008, 353737984960, 352290651136, 350838265536,
  349380828160, 347918339008, 346450798080, 344978205376, 343500560896, 342017864640, 340530116608, 339037316800, 337539465216, 336036561856,
  334528606720, 333015599808, 331497541120, 329974430656, 328446268416, 326913054400, 325374788608, 323831471040, 322283101696, 320729680576,
  319171207680, 317607683008, 316039106560, 314465478336, 312886798336, 311303066560, 309714283008, 308120447680, 306521560576, 304917621696,
  303308631040, 301694588608, 300075494400, 298451348416, 296822150656, 295187901120, 293548599808, 291904246720, 290254841856, 288600385216,
  286940876800, 285276316608, 283606704640, 281932040896, 280252325376, 278567558080, 276877739008, 275182868160, 273482945536, 271777971136,
  270067944960, 268352867008, 266632737280, 264907555776, 263177322496, 261442037440, 259701700608, 257956312000, 256205871616, 254450379456,
  252689835520, 250924239808, 249153592320, 247377893056, 245597142016, 243811339200, 242020484608, 240224578240, 238423620096, 236617610176,
  234806548480, 232990435008, 231169269760, 229343052736, 227511783936, 225675463360, 223834091008, 221987666880, 220136190976, 218279663296,
  216418083840, 214551452608, 212679769600, 210803034816, 208921248256, 207034409920, 205142519808, 203245577920, 201343584256, 199436538816,
  197524441600, 195607292608, 193685091840, 191757839296, 189825534976, 187888178880, 185945771008, 183998311360, 182045799936, 180088236736,
  178125621760, 176157955008, 174185236480, 172207466176, 170224644096, 168236770240, 166243844608, 164245867200, 162242838016, 160234757056,
  158221624320, 156203439808, 154180203520, 152151915456, 150118575616, 148080184000, 146036740608, 143988245440, 141934698496, 139876099776,
  137812449280, 135743747008, 133669992960, 131591187136, 129507329536, 127418420160, 125324459008, 123225446080, 121121381376, 119012264896,
  116898096640, 114778876608, 112654604800, 110525281216, 108390905856, 106251478720, 104106999808, 101957469120, 99802886656, 97643252416,
  95478566400, 93308828608, 91134039040, 88954197696, 86769304576, 84579359680, 82384363008, 80184314560, 77979214336, 75769062336,
  73553858560, 71333603008, 69108295680, 66877936576, 64642525696, 62402063040, 60156548608, 57905982400, 55650364416, 53389694656,
  51123973120, 48853199808, 46577374720, 44296497856, 42010569216, 39719588800, 37423556608, 35122472640, 32816336896, 30505149376,
  28188910080, 25867619008, 23541276160, 21209881536, 18873435136, 16531936960, 14185387008, 11833785280, 9477131776, 7115426496,
  4748669440, 2376860608, 0]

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
[0, 339132834, 677546162, 1015239985, 1352214303, 1688469116, 2024004424, 2358820227, 2692916524, 3026293316,
  3358950603, 3690888385, 4022106661, 4352605432, 4682384698, 5011444459, 5339784714, 5667405464, 5994306708, 6320488447,
  6645950681, 6970693409, 7294716632, 7618020349, 7940604561, 8262469267, 8583614468, 8904040163, 9223746353, 9542733037,
  9861000216, 10178547889, 10495376057, 10811484719, 11126873876, 11441543527, 11755493673, 12068724313, 12381235448, 12693027077,
  13004099201, 13314451820, 13624084933, 13932998541, 14241192643, 14548667240, 14855422332, 15161457918, 15466773999, 15771370575,
  16075247646, 16378405211, 16680843271, 16982561826, 17283560876, 17583840421, 17883400461, 18182240996, 18480362026, 18777763551,
  19074445571, 19370408087, 19665651098, 19960174604, 20253978606, 20547063103, 20839428095, 21131073583, 21421999566, 21712206045,
  22001693019, 22290460489, 22578508455, 22865836916, 23152445873, 23438335326, 23723505275, 24007955720, 24291686660, 24574698096,
  24856990028, 25138562456, 25419415380, 25699548800, 25978962716, 26257657128, 26535632036, 26812887440, 27089423340, 27365239735,
  27640336626, 27914714013, 28188371896, 28461310275, 28733529150, 29005028520, 29275808386, 29545868748, 29815209605, 30083830958,
  30351732807, 30618915151, 30885377990, 31151121325, 31416145155, 31680449480, 31944034300, 32206899615, 32469045425, 32730471730,
  32991178530, 33251165825, 33510433614, 33768981898, 34026810676, 34283919949, 34540309716, 34795979977, 35050930732, 35305161981,
  35558673724, 35811465961, 36063538691, 36314891915, 36565525632, 36815439843, 37064634547, 37313109744, 37560865434, 37807901617,
  38054218293, 38299815462, 38544693124, 38788851279, 39032289926, 39275009066, 39517008699, 39758288824, 39998849442, 40238690552,
  40477812155, 40716214250, 40953896838, 41190859918, 41427103491, 41662627556, 41897432114, 42131517164, 42364882707, 42597528743,
  42829455271, 43060662292, 43291149806, 43520917813, 43749966314, 43978295308, 44205904796, 44432794777, 44658965252, 44884416221,
  45109147684, 45333159642, 45556452094, 45779025041, 46000878483, 46222012420, 46442426853, 46662121781, 46881097205, 47099353126,
  47316889543, 47533706457, 47749803868, 47965181776, 48179840182, 48393779086, 48606998488, 48819498388, 49031278787, 49242339684,
  49452681080, 49662302976, 49871205371, 50079388266, 50286851661, 50493595556, 50699619951, 50904924847, 51109510243, 51313376140,
  51516522538, 51718949436, 51920656835, 52121644735, 52321913136, 52521462038, 52720291441, 52918401345, 53115791750, 53312462655,
  53508414061, 53703645967, 53898158373, 54091951279, 54285024685, 54477378591, 54669012996, 54859927900, 55050123303, 55239599204,
  55428355603, 55616392500, 55803709894, 55990307785, 56176186172, 56361345055, 56545784433, 56729504306, 56912504674, 57094785536,
  57276346891, 57457188739, 57637311079, 57816713911, 57995397235, 58173361049, 58350605353, 58527130147, 58702935430, 58878021202,
  59052387462, 59226034209, 59398961443, 59571169163, 59742657369, 59913426061, 60083475237, 60252804898, 60421415043, 60589305672,
  60756476784, 60922928379, 61088660456, 61253673015, 61417966056, 61581539579, 61744393584, 61906528070, 62067943037, 62228638486,
  62388614416, 62547870827, 62706407719, 62864225093, 63021322948, 63177701285, 63333360104, 63488299405, 63642519189, 63796019456,
  63948800206, 64100861440, 64252203159, 64402825363, 64552728053, 64701911230, 64850374895, 64998119048, 65145143690, 65291448823,
  65437034447, 65581900564, 65726047174, 65869474279, 66012181880, 66154169978, 66295438575, 66435987672, 66575817270, 66714927371,
  66853317976, 66990989087, 67127940705, 67264172832, 67399685469, 67534478618, 67668552281, 67801906459, 67934541153, 68066456365,
  68197652097, 68328128350, 68457885125, 68586922424, 68715240248, 68842838598, 68969717475, 69095876881, 69221316816, 69346037281,
  69470038277, 69593319804, 69715881862, 69837724452, 69958847574, 70079251228, 70198935413, 70317900129, 70436145375, 70553671151,
  70670477456, 70786564288, 70901931646, 71016579529, 71130507936, 71243716864, 71356206312, 71467976277, 71579026758, 71689357752,
  71798969256, 71907861269, 72016033787, 72123486808, 72230220329, 72336234347, 72441528858, 72546103860, 72649959350, 72753095324,
  72855511780, 72957208714, 73058186122, 73158444002, 73257982350, 73356801163, 73454900437, 73552280169, 73648940357, 73744880997,
  73840102086, 73934603621, 74028385599, 74121448017, 74213790873, 74305414164, 74396317888, 74486502042, 74575966624, 74664711633,
  74752737066, 74840042922, 74926629200, 75012495898, 75097643015, 75182070551, 75265778505, 75348766877, 75431035666, 75512584873,
  75593414498, 75673524541, 75752915004, 75831585888, 75909537194, 75986768924, 76063281080, 76139073664, 76214146679, 76288500128,
  76362134013, 76435048338, 76507243107, 76578718324, 76649473993, 76719510118, 76788826704, 76857423757, 76925301281, 76992459282,
  77058897766, 77124616739, 77189616207, 77253896177, 77317456655, 77380297649, 77442419165, 77503821211, 77564503794, 77624466922,
  77683710602, 77742234842, 77800039650, 77857125035, 77913491004, 77969137565, 78024064727, 78078272497, 78131760884, 78184529895,
  78236579538, 78287909821, 78338520752, 78388412338, 78437584586, 78486037503, 78533771096, 78580785371, 78627080333, 78672655988,
  78717512341, 78761649397, 78805067159, 78847765630, 78889744813, 78931004709, 78971545319, 79011366643, 79050468681, 79088851430,
  79126514886, 79163459046, 79199683903, 79235189451, 79269975681, 79304042582, 79337390143, 79370018350, 79401927188, 79433116640,
  79463586689, 79493337316, 79522368502, 79550680226, 79578272468, 79605145206, 79631298418, 79656732082, 79681446176, 79705440677,
  79728715563, 79751270812, 79773106401, 79794222308, 79814618512, 79834294991, 79853251725, 79871488695, 79889005880, 79905803262,
  79921880824, 79937238548, 79951876418, 79965794420, 79978992539, 79991470762, 80003229078, 80014267476, 80024585946, 80034184480,
  80043063071, 80051221713, 80058660402, 80065379135, 80071377910, 80076656726, 80081215585, 80085054490, 80088173444, 80090572453,
  80092251524, 80093210666, 80093449889, 80092969205, 80091768627, 80089848169, 80087207848, 80083847681, 80079767688, 80074967889,
  80069448306, 80063208962, 80056249881, 80048571090, 80040172615, 80031054485, 80021216729, 80010659378, 79999382463, 79987386017,
  79974670074, 79961234668, 79947079834, 79932205609, 79916612029, 79900299132, 79883266956, 79865515539, 79847044920, 79827855139,
  79807946236, 79787318250, 79765971221, 79743905189, 79721120194, 79697616276, 79673393474, 79648451827, 79622791373, 79596412150,
  79569314195, 79541497544, 79512962233, 79483708296, 79453735765, 79423044672, 79391635048, 79359506920, 79326660315, 79293095258,
  79258811770, 79223809873, 79188089583, 79151650916, 79114493884, 79076618496, 79038024759, 78998712674, 78958682241, 78917933455,
  78876466307, 78834280783, 78791376866, 78747754533, 78703413757, 78658354504, 78612576735, 78566080406, 78518865466, 78470931856,
  78422279512, 78372908362, 78322818326, 78272009316, 78220481234, 78168233975, 78115267422, 78061581449, 78007175919, 77952050683,
  77896205579, 77839640433, 77782355056, 77724349245, 77665622778, 77606175418, 77546006944, 77485117155, 77423505865, 77361172907,
  77298118128, 77234341391, 77169842580, 77104621590, 77038678330, 76972012724, 76904624709, 76836514238, 76767681275, 76698125798,
  76627847796, 76556847272, 76485124240, 76412678724, 76339510761, 76265620397, 76191007689, 76115672704, 76039615517, 75962836213,
  75885334886, 75807111638, 75728166579, 75648499827, 75568111506, 75487001748, 75405170691, 75322618480, 75239345265, 75155351203,
  75070636454, 74985201184, 74899045563, 74812169765, 74724573969, 74636258355, 74547223114, 74457468447, 74366994558, 74275801652,
  74183889934, 74091259610, 73997910886, 73903843968, 73809059062, 73713556377, 73617336121, 73520398499, 73422743716, 73324371972,
  73225283465, 73125478389, 73024956936, 72923719294, 72821765645, 72719096167, 72615711034, 72511610414, 72406794469, 72301263355,
  72195017222, 72088056216, 71980380476, 71871990134, 71762885311, 71653066122, 71542532670, 71431285050, 71319323348, 71206647638,
  71093257983, 70979154434, 70864337031, 70748805802, 70632560761, 70515601909, 70397929234, 70279542710, 70160442295, 70040627930,
  69920099542, 69798857039, 69676900312, 69554229234, 69430843659, 69306743422, 69181928336, 69056398194, 68930152767, 68803191803,
  68675515027, 68547122139, 68418012814, 68288186699, 68157643414, 68026382552, 67894403674, 67761706312, 67628289967, 67494154104,
  67359298154, 67223721511, 67087423530, 66950403527, 66812660775, 66674194502, 66535003892, 66395088079, 66254446146, 66113077122,
  65970979979, 65828153627, 65684596913, 65540308614, 65395287435, 65249532001, 65103040852, 64955812438, 64807845107, 64659137098,
  64509686530, 64359491386, 64208549496, 64056858516, 63904415891, 63751223745, 63597284245, 63442599439, 63287171213, 63131001501,
  62974092198, 62816445883, 62658063774, 62498947698, 62339099444, 62178520764, 62017213373, 61855178948, 61692419130, 61528935521,
  61364729640, 61199803016, 61034157139, 60867793461, 60700713397, 60532918324, 60364409533, 60195188324, 60025255961, 59854613667,
  59683262628, 59511203941, 59338438714, 59164968016, 58990792877, 58815914288, 58640333199, 58464050520, 58287067122, 58109383781,
  57931001287, 57751920389, 57572141794, 57391666168, 57210494135, 57028626951, 56846066390, 56662812817, 56478866667, 56294228216,
  56108897697, 55922875415, 55736161511, 55548756080, 55360659903, 55171872974, 54982395242, 54792226608, 54601366922, 54409815987,
  54217573556, 54024639462, 53831013353, 53636694827, 53441683427, 53245978782, 53049580325, 52852487434, 52654699575, 52456216009,
  52257036383, 52057159985, 51856585893, 51655313120, 51453340617, 51250667270, 51047292059, 50843213733, 50638430973, 50432942388,
  50226746514, 50019841986, 49812227188, 49603900424, 49394859919, 49185104077, 48974631092, 48763438667, 48551524836, 48338887443,
  48125524065, 47911432496, 47696610083, 47481054467, 47264762735, 47047732159, 46829959810, 46611442623, 46392177432, 46172160911,
  45951389561, 45729859767, 45507567759, 45284509607, 45060681230, 44836078328, 44610696605, 44384531371, 44157577728, 43929830557,
  43701284504, 43471933962, 43241773062, 43010795644, 42778995247, 42546365078, 42312898080, 42078586697, 41843422955, 41607398425,
  41370504179, 41132730736, 40894068009, 40654505228, 40414030896, 40172632595, 39930296919, 39687009317, 39442753892, 39197513158,
  38951267674, 38703995596, 38455672013, 38206267229, 37956386796, 37706038638, 37455209374, 37203880021, 36952058520, 36699741991,
  36447021128, 36193721632, 35939923788, 35685624585, 35430820969, 35175509846, 34919688077, 34663352481, 34406499831, 34149120952,
  33891218432, 33632788903, 33373828947, 33114335098, 32854303835, 32593725396, 32332602354, 32070931028, 31808707692, 31545928538,
  31282583244, 31018674369, 30754197949, 30489149928, 30223526198, 29957322584, 29690534842, 29423158657, 29155182714, 28886609486,
  28617434435, 28347652943, 28077260309, 27806251751, 27534710177, 27262703964, 26990051773, 26716763217, 26442818017, 26168210673,
  25892950972, 25617017826, 25340405441, 25063202934, 24785309113, 24506717797, 24227422710, 23947417415, 23666695356, 23385249855,
  23103091210, 22820195259, 22536554880, 22252162756, 21967029443, 21681129261, 21394454419, 21107015626, 20818785944, 20529814566,
  20240054633, 19949477889, 19658075329, 19365837676, 19072755433, 18778839710, 18484059595, 18188404808, 17891864807, 17594428713,
  17296107836, 16996868163, 16696697838, 16395584672, 16093550407, 15790565892, 15486565745, 15181590515, 14875613728, 14568598270,
  14260570001, 13951468759, 13641329970, 13330079237, 13017737762, 12704276753, 12389675387, 12073917755, 11756979583, 11438835393,
  11119466289, 10798848636, 10476957934, 10153770459, 9829253901, 9503404222, 9176166092, 8847507682, 8517395434, 8185793614,
  7852664027, 7517966893, 7181658658, 6843693896, 6504023268, 6162605327, 5819368211, 5474250120, 5127184026, 4778096408,
  4426906576, 4073526104, 3717856431, 3359791997, 2999201707, 2635944597, 2269858563, 1900754021, 1528408449, 1152550187,
  772847456, 388879791, 0]

private def eVec130 : List Nat :=
[0, 4143218, 8282369, 12417409, 16548296, 20674986, 24797438, 28915607, 33029453, 37138933,
  41244003, 45344622, 49440748, 53532339, 57619352, 61701746, 65779479, 69852509, 73920795, 77984295,
  82042968, 86096772, 90145666, 94189609, 98228561, 102262479, 106291324, 110315054, 114333629, 118347009,
  122355152, 126358018, 130355568, 134347761, 138334557, 142315916, 146291798, 150262164, 154226974, 158186187,
  162139766, 166087670, 170029860, 173966298, 177896943, 181821757, 185740702, 189653738, 193560828, 197461931,
  201357011, 205246028, 209128945, 213005723, 216876324, 220740711, 224598846, 228450691, 232296208, 236135360,
  239968110, 243794421, 247614255, 251427575, 255234345, 259034528, 262828086, 266614984, 270395184, 274168652,
  277935349, 281695241, 285448291, 289194464, 292933723, 296666032, 300391357, 304109662, 307820911, 311525070,
  315222102, 318911974, 322594650, 326270096, 329938276, 333599157, 337252703, 340898882, 344537657, 348168997,
  351792865, 355409229, 359018055, 362619310, 366212959, 369798969, 373377308, 376947942, 380510838, 384065964,
  387613285, 391152771, 394684388, 398208104, 401723886, 405231703, 408731523, 412223313, 415707041, 419182677,
  422650188, 426109544, 429560712, 433003662, 436438363, 439864783, 443282892, 446692659, 450094054, 453487046,
  456871605, 460247700, 463615302, 466974381, 470324907, 473666850, 477000181, 480324870, 483640888, 486948205,
  490246793, 493536624, 496817667, 500089894, 503353277, 506607788, 509853398, 513090078, 516317802, 519536541,
  522746266, 525946952, 529138570, 532321092, 535494492, 538658742, 541813816, 544959686, 548096326, 551223709,
  554341809, 557450599, 560550053, 563640146, 566720851, 569792142, 572853994, 575906381, 578949277, 581982658,
  585006499, 588020774, 591025458, 594020526, 597005955, 599981720, 602947795, 605904157, 608850783, 611787647,
  614714727, 617631997, 620539436, 623437019, 626324724, 629202526, 632070404, 634928333, 637776292, 640614258,
  643442208, 646260120, 649067972, 651865742, 654653408, 657430947, 660198339, 662955562, 665702594, 668439414,
  671166002, 673882335, 676588394, 679284157, 681969605, 684644716, 687309470, 689963847, 692607828, 695241391,
  697864518, 700477189, 703079384, 705671085, 708252271, 710822924, 713383024, 715932554, 718471495, 720999827,
  723517533, 726024594, 728520992, 731006710, 733481729, 735946032, 738399601, 740842419, 743274469, 745695733,
  748106195, 750505837, 752894643, 755272597, 757639681, 759995881, 762341178, 764675559, 766999006, 769311503,
  771613036, 773903589, 776183147, 778451694, 780709215, 782955696, 785191121, 787415477, 789628748, 791830920,
  794021980, 796201912, 798370704, 800528341, 802674810, 804810097, 806934189, 809047072, 811148734, 813239162,
  815318342, 817386263, 819442912, 821488276, 823522343, 825545101, 827556538, 829556642, 831545402, 833522806,
  835488842, 837443500, 839386768, 841318636, 843239092, 845148126, 847045727, 848931885, 850806589, 852669830,
  854521598, 856361882, 858190673, 860007961, 861813738, 863607992, 865390717, 867161901, 868921538, 870669617,
  872406130, 874131070, 875844426, 877546192, 879236360, 880914920, 882581867, 884237191, 885880886, 887512944,
  889133358, 890742121, 892339226, 893924666, 895498435, 897060525, 898610932, 900149648, 901676667, 903191983,
  904695592, 906187486, 907667660, 909136109, 910592828, 912037811, 913471054, 914892552, 916302299, 917700292,
  919086526, 920460996, 921823699, 923174630, 924513785, 925841162, 927156755, 928460561, 929752578, 931032802,
  932301230, 933557859, 934802686, 936035708, 937256923, 938466329, 939663923, 940849703, 942023667, 943185814,
  944336141, 945474647, 946601330, 947716190, 948819224, 949910433, 950989815, 952057369, 953113094, 954156991,
  955189058, 956209296, 957217705, 958214284, 959199033, 960171954, 961133046, 962082310, 963019747, 963945357,
  964859142, 965761103, 966651240, 967529556, 968396051, 969250728, 970093589, 970924634, 971743867, 972551289,
  973346903, 974130712, 974902717, 975662921, 976411328, 977147940, 977872761, 978585794, 979287041, 979976508,
  980654196, 981320111, 981974255, 982616634, 983247250, 983866110, 984473216, 985068573, 985652187, 986224061,
  986784202, 987332613, 987869301, 988394270, 988907526, 989409074, 989898921, 990377072, 990843533, 991298310,
  991741410, 992172838, 992592602, 993000707, 993397161, 993781970, 994155141, 994516682, 994866600, 995204901,
  995531594, 995846686, 996150185, 996442098, 996722433, 996991200, 997248405, 997494057, 997728165, 997950736,
  998161781, 998361307, 998549323, 998725839, 998890864, 999044406, 999186475, 999317082, 999436234, 999543943,
  999640217, 999725067, 999798503, 999860535, 999911174, 999950429, 999978311, 999994831, 1000000000, 999993828,
  999976327, 999947507, 999907380, 999855956, 999793249, 999719268, 999634025, 999537534, 999429804, 999310849,
  999180680, 999039310, 998886751, 998723015, 998548116, 998362065, 998164877, 997956563, 997737137, 997506612,
  997265001, 997012318, 996748576, 996473790, 996187972, 995891138, 995583300, 995264473, 994934671, 994593909,
  994242202, 993879563, 993506008, 993121551, 992726208, 992319994, 991902923, 991475011, 991036275, 990586728,
  990126387, 989655268, 989173386, 988680758, 988177400, 987663328, 987138558, 986603107, 986056992, 985500228,
  984932834, 984354825, 983766219, 983167033, 982557284, 981936990, 981306167, 980664834, 980013009, 979350708,
  978677950, 977994753, 977301134, 976597112, 975882706, 975157933, 974422812, 973677361, 972921600, 972155546,
  971379220, 970592639, 969795822, 968988790, 968171560, 967344153, 966506587, 965658883, 964801059, 963933136,
  963055132, 962167069, 961268965, 960360841, 959442717, 958514613, 957576550, 956628547, 955670624, 954702803,
  953725104, 952737548, 951740155, 950732946, 949715942, 948689163, 947652632, 946606368, 945550393, 944484729,
  943409396, 942324415, 941229809, 940125598, 939011805, 937888450, 936755556, 935613144, 934461236, 933299854,
  932129019, 930948754, 929759080, 928560021, 927351597, 926133831, 924906745, 923670362, 922424704, 921169793,
  919905651, 918632302, 917349768, 916058071, 914757233, 913447279, 912128229, 910800109, 909462940, 908116746,
  906761551, 905397379, 904024253, 902642197, 901251236, 899851395, 898442697, 897025168, 895598832, 894163714,
  892719840, 891267234, 889805923, 888335931, 886857284, 885370009, 883874130, 882369674, 880856667, 879335135,
  877805105, 876266602, 874719654, 873164287, 871600527, 870028402, 868447938, 866859162, 865262102, 863656784,
  862043235, 860421483, 858791555, 857153479, 855507281, 853852989, 852190632, 850520236, 848841829, 847155439,
  845461093, 843758820, 842048648, 840330603, 838604714, 836871010, 835129517, 833380265, 831623280, 829858592,
  828086228, 826306217, 824518586, 822723364, 820920579, 819110259, 817292432, 815467127, 813634372, 811794194,
  809946624, 808091688, 806229414, 804359832, 802482969, 800598854, 798707515, 796808980, 794903278, 792990436,
  791070483, 789143447, 787209356, 785268239, 783320123, 781365037, 779403009, 777434068, 775458240, 773475554,
  771486039, 769489722, 767486631, 765476795, 763460240, 761436996, 759407089, 757370549, 755327401, 753277676,
  751221399, 749158599, 747089303, 745013539, 742931335, 740842719, 738747716, 736646356, 734538665, 732424671,
  730304402, 728177883, 726045144, 723906210, 721761109, 719609868, 717452514, 715289074, 713119575, 710944043,
  708762506, 706574991, 704381523, 702182130, 699976838, 697765674, 695548664, 693325835, 691097212, 688862823,
  686622693, 684376848, 682125316, 679868121, 677605289, 675336865, 673062890, 670783408, 668498462, 666208092,
  663912341, 661611251, 659304862, 656993214, 654676350, 652354308, 650027128, 647694850, 645357514, 643015158,
  640667820, 638315539, 635958354, 633596301, 631229419, 628857744, 626481313, 624100163, 621714330, 619323850,
  616928759, 614529093, 612124886, 609716173, 607302990, 604885370, 602463348, 600036958, 597606232, 595171205,
  592731910, 590288379, 587840645, 585388741, 582932697, 580472547, 578008322, 575540053, 573067772, 570591508,
  568111293, 565627158, 563139131, 560647244, 558151526, 555652007, 553148715, 550641679, 548130929, 545616494,
  543098400, 540576678, 538051353, 535522455, 532990011, 530454047, 527914591, 525371671, 522825311, 520275540,
  517722383, 515165867, 512606016, 510042857, 507476415, 504906716, 502333784, 499757645, 497178323, 494595842,
  492010227, 489421502, 486829691, 484234818, 481636905, 479035977, 476432057, 473825168, 471215332, 468602573,
  465986912, 463368372, 460746976, 458122745, 455495700, 452865865, 450233259, 447597905, 444959823, 442319035,
  439675562, 437029423, 434380640, 431729232, 429075221, 426418626, 423759466, 421097763, 418433534, 415766800,
  413097581, 410425894, 407751759, 405075195, 402396221, 399714855, 397031115, 394345020, 391656588, 388965836,
  386272784, 383577448, 380879845, 378179994, 375477912, 372773616, 370067122, 367358448, 364647611, 361934627,
  359219513, 356502285, 353782959, 351061552, 348340145, 345618738, 342897331, 340175924, 337454517, 334733110,
  332011703, 329290296, 326568889, 323847482, 321126075, 318404668, 315683261, 312961854, 310240447, 307519040,
  304797633, 302076226, 299354819, 296633412, 293912005, 291190598, 288469191, 285747784, 283026377, 280304970,
  277583563, 274862156, 272140749, 269419342, 266697935, 263976528, 261255121, 258533714, 255812307, 253090900,
  250369493, 247648086, 244926679, 242205272, 239483865, 236762458, 234041051, 231319644, 228598237, 225876830,
  223155423, 220434016, 217712609, 214991202, 212269795, 209548388, 206826981, 204105574, 201384167, 198662760,
  195941353, 193219946, 190498539, 187777132, 185055725, 182334318, 179612911, 176891504, 174170097, 171448690,
  168727283, 166005876, 163284469, 160563062, 157841655, 155120248, 152398841, 149677434, 146956027, 144234620,
  141513213, 138791806, 136070399, 133348992, 130627584, 127906176, 125184768, 122463360, 119741952, 117020544,
  114299136, 111577728, 108856320, 106134912, 103413504, 100692096, 97970688, 95249280, 92527872, 89806464,
  87085056, 84363648, 81642240, 78920832, 76199424, 73478016, 70756608, 68035200, 65313792, 62592384,
  59870976, 57149568, 54428160, 51706752, 48985344, 46263936, 43542528, 40821120, 38099712, 35378304,
  32656896, 29935488, 27214080, 24492672, 21771264, 19049856, 16328448, 13607040, 10885632, 8164224,
  5442816, 2721408, 0]

private def u130 : List Nat :=
[0, 339132835, 677546163, 1015239986, 1352214304, 1688469117, 2024004426, 2358820229, 2692916526, 3026293318,
  3358950605, 3690888388, 4022106664, 4352605435, 4682384701, 5011444462, 5339784717, 5667405468, 5994306712, 6320488451,
  6645950685, 6970693413, 7294716637, 7618020354, 7940604566, 8262469272, 8583614473, 8904040168, 9223746359, 9542733043,
  9861000222, 10178547895, 10495376063, 10811484726, 11126873883, 11441543534, 11755493680, 12068724320, 12381235455, 12693027085,
  13004099209, 13314451828, 13624084941, 13932998549, 14241192652, 14548667249, 14855422341, 15161457927, 15466774008, 15771370584,
  16075247656, 16378405221, 16680843281, 16982561836, 17283560886, 17583840431, 17883400472, 18182241007, 18480362037, 18777763562,
  19074445582, 19370408098, 19665651110, 19960174616, 20253978618, 20547063115, 20839428107, 21131073595, 21421999579, 21712206058,
  22001693032, 22290460502, 22578508468, 22865836930, 23152445887, 23438335340, 23723505289, 24007955734, 24291686674, 24574698111,
  24856990043, 25138562471, 25419415395, 25699548815, 25978962731, 26257657144, 26535632052, 26812887456, 27089423356, 27365239751,
  27640336642, 27914714029, 28188371913, 28461310292, 28733529167, 29005028537, 29275808403, 29545868765, 29815209623, 30083830976,
  30351732825, 30618915169, 30885378008, 31151121343, 31416145174, 31680449499, 31944034319, 32206899634, 32469045444, 32730471749,
  32991178550, 33251165845, 33510433634, 33768981918, 34026810696, 34283919969, 34540309736, 34795979998, 35050930753, 35305162002,
  35558673745, 35811465982, 36063538712, 36314891937, 36565525654, 36815439865, 37064634569, 37313109766, 37560865456, 37807901639,
  38054218316, 38299815485, 38544693147, 38788851302, 39032289949, 39275009089, 39517008722, 39758288848, 39998849466, 40238690576,
  40477812179, 40716214274, 40953896862, 41190859942, 41427103516, 41662627581, 41897432139, 42131517189, 42364882732, 42597528768,
  42829455296, 43060662318, 43291149832, 43520917839, 43749966340, 43978295334, 44205904822, 44432794803, 44658965279, 44884416248,
  45109147711, 45333159669, 45556452121, 45779025068, 46000878510, 46222012447, 46442426881, 46662121809, 46881097233, 47099353154,
  47316889571, 47533706485, 47749803896, 47965181805, 48179840211, 48393779115, 48606998517, 48819498417, 49031278816, 49242339713,
  49452681109, 49662303006, 49871205401, 50079388296, 50286851691, 50493595586, 50699619981, 50904924877, 51109510273, 51313376171,
  51516522569, 51718949467, 51920656866, 52121644766, 52321913167, 52521462069, 52720291472, 52918401377, 53115791782, 53312462687,
  53508414093, 53703645999, 53898158405, 54091951311, 54285024717, 54477378623, 54669013029, 54859927933, 55050123336, 55239599237,
  55428355636, 55616392533, 55803709927, 55990307818, 56176186206, 56361345089, 56545784467, 56729504340, 56912504708, 57094785570,
  57276346925, 57457188773, 57637311113, 57816713945, 57995397270, 58173361084, 58350605388, 58527130182, 58702935465, 58878021237,
  59052387497, 59226034244, 59398961478, 59571169199, 59742657405, 59913426097, 60083475273, 60252804934, 60421415079, 60589305708,
  60756476820, 60922928415, 61088660492, 61253673052, 61417966093, 61581539616, 61744393621, 61906528107, 62067943074, 62228638523,
  62388614453, 62547870864, 62706407756, 62864225130, 63021322986, 63177701323, 63333360142, 63488299443, 63642519227, 63796019494,
  63948800244, 64100861478, 64252203197, 64402825401, 64552728091, 64701911269, 64850374934, 64998119087, 65145143729, 65291448862,
  65437034486, 65581900603, 65726047213, 65869474318, 66012181919, 66154170017, 66295438614, 66435987712, 66575817310, 66714927411,
  66853318016, 66990989127, 67127940745, 67264172872, 67399685509, 67534478658, 67668552321, 67801906499, 67934541193, 68066456405,
  68197652138, 68328128391, 68457885166, 68586922465, 68715240289, 68842838639, 68969717516, 69095876922, 69221316857, 69346037322,
  69470038318, 69593319845, 69715881903, 69837724493, 69958847615, 70079251270, 70198935455, 70317900171, 70436145417, 70553671193,
  70670477498, 70786564330, 70901931688, 71016579571, 71130507978, 71243716906, 71356206354, 71467976319, 71579026800, 71689357794,
  71798969298, 71907861312, 72016033830, 72123486851, 72230220372, 72336234390, 72441528901, 72546103903, 72649959393, 72753095367,
  72855511823, 72957208757, 73058186165, 73158444045, 73257982393, 73356801206, 73454900480, 73552280212, 73648940400, 73744881040,
  73840102129, 73934603665, 74028385643, 74121448061, 74213790917, 74305414208, 74396317932, 74486502086, 74575966668, 74664711677,
  74752737110, 74840042966, 74926629244, 75012495942, 75097643059, 75182070595, 75265778549, 75348766921, 75431035710, 75512584917,
  75593414542, 75673524585, 75752915048, 75831585932, 75909537238, 75986768968, 76063281125, 76139073709, 76214146724, 76288500173,
  76362134058, 76435048383, 76507243152, 76578718369, 76649474038, 76719510163, 76788826749, 76857423802, 76925301326, 76992459327,
  77058897811, 77124616784, 77189616252, 77253896222, 77317456700, 77380297694, 77442419210, 77503821256, 77564503839, 77624466967,
  77683710647, 77742234887, 77800039695, 77857125080, 77913491049, 77969137610, 78024064772, 78078272542, 78131760929, 78184529940,
  78236579583, 78287909866, 78338520797, 78388412383, 78437584631, 78486037548, 78533771141, 78580785416, 78627080378, 78672656033,
  78717512386, 78761649442, 78805067204, 78847765675, 78889744858, 78931004754, 78971545364, 79011366688, 79050468726, 79088851475,
  79126514931, 79163459091, 79199683948, 79235189496, 79269975726, 79304042627, 79337390188, 79370018395, 79401927233, 79433116685,
  79463586734, 79493337361, 79522368547, 79550680271, 79578272513, 79605145251, 79631298463, 79656732127, 79681446221, 79705440722,
  79728715608, 79751270857, 79773106446, 79794222353, 79814618557, 79834295036, 79853251770, 79871488740, 79889005925, 79905803307,
  79921880869, 79937238593, 79951876463, 79965794465, 79978992584, 79991470807, 80003229123, 80014267521, 80024585991, 80034184525,
  80043063116, 80051221758, 80058660447, 80065379180, 80071377955, 80076656771, 80081215630, 80085054535, 80088173489, 80090572498,
  80092251569, 80093210711, 80093449934, 80092969250, 80091768672, 80089848214, 80087207893, 80083847726, 80079767733, 80074967934,
  80069448351, 80063209007, 80056249926, 80048571135, 80040172660, 80031054530, 80021216774, 80010659423, 79999382508, 79987386062,
  79974670119, 79961234713, 79947079878, 79932205653, 79916612073, 79900299176, 79883267000, 79865515583, 79847044964, 79827855183,
  79807946280, 79787318294, 79765971265, 79743905233, 79721120238, 79697616320, 79673393518, 79648451871, 79622791417, 79596412194,
  79569314239, 79541497588, 79512962277, 79483708340, 79453735809, 79423044716, 79391635092, 79359506964, 79326660359, 79293095301,
  79258811813, 79223809916, 79188089626, 79151650959, 79114493927, 79076618539, 79038024802, 78998712717, 78958682284, 78917933498,
  78876466350, 78834280826, 78791376909, 78747754576, 78703413800, 78658354547, 78612576778, 78566080449, 78518865509, 78470931898,
  78422279554, 78372908404, 78322818368, 78272009358, 78220481276, 78168234017, 78115267464, 78061581491, 78007175961, 77952050725,
  77896205621, 77839640475, 77782355098, 77724349287, 77665622820, 77606175460, 77546006986, 77485117196, 77423505906, 77361172948,
  77298118169, 77234341432, 77169842621, 77104621631, 77038678371, 76972012765, 76904624750, 76836514279, 76767681316, 76698125839,
  76627847837, 76556847313, 76485124281, 76412678764, 76339510801, 76265620437, 76191007729, 76115672744, 76039615557, 75962836253,
  75885334926, 75807111678, 75728166619, 75648499867, 75568111546, 75487001788, 75405170731, 75322618520, 75239345304, 75155351242,
  75070636493, 74985201223, 74899045602, 74812169804, 74724574008, 74636258394, 74547223153, 74457468486, 74366994597, 74275801691,
  74183889973, 74091259648, 73997910924, 73903844006, 73809059100, 73713556415, 73617336159, 73520398537, 73422743754, 73324372010,
  73225283503, 73125478427, 73024956974, 72923719332, 72821765682, 72719096204, 72615711071, 72511610451, 72406794506, 72301263392,
  72195017259, 72088056253, 71980380513, 71871990171, 71762885348, 71653066159, 71542532706, 71431285086, 71319323384, 71206647674,
  71093258019, 70979154470, 70864337067, 70748805838, 70632560797, 70515601945, 70397929270, 70279542745, 70160442330, 70040627965,
  69920099577, 69798857074, 69676900347, 69554229269, 69430843694, 69306743457, 69181928371, 69056398229, 68930152801, 68803191837,
  68675515061, 68547122173, 68418012848, 68288186733, 68157643448, 68026382586, 67894403708, 67761706346, 67628290001, 67494154137,
  67359298187, 67223721544, 67087423563, 66950403560, 66812660808, 66674194535, 66535003925, 66395088112, 66254446179, 66113077154,
  65970980011, 65828153659, 65684596945, 65540308646, 65395287467, 65249532033, 65103040884, 64955812470, 64807845139, 64659137129,
  64509686561, 64359491417, 64208549527, 64056858547, 63904415922, 63751223776, 63597284276, 63442599470, 63287171244, 63131001531,
  62974092228, 62816445913, 62658063804, 62498947728, 62339099474, 62178520794, 62017213403, 61855178978, 61692419160, 61528935550,
  61364729669, 61199803045, 61034157168, 60867793490, 60700713426, 60532918353, 60364409562, 60195188353, 60025255989, 59854613695,
  59683262656, 59511203969, 59338438742, 59164968044, 58990792905, 58815914316, 58640333227, 58464050548, 58287067149, 58109383808,
  57931001314, 57751920416, 57572141821, 57391666195, 57210494162, 57028626978, 56846066417, 56662812843, 56478866693, 56294228242,
  56108897723, 55922875441, 55736161537, 55548756106, 55360659929, 55171873000, 54982395267, 54792226633, 54601366947, 54409816012,
  54217573581, 54024639487, 53831013378, 53636694852, 53441683451, 53245978806, 53049580349, 52852487458, 52654699599, 52456216033,
  52257036407, 52057160009, 51856585917, 51655313143, 51453340640, 51250667293, 51047292082, 50843213756, 50638430996, 50432942411,
  50226746537, 50019842009, 49812227210, 49603900446, 49394859941, 49185104099, 48974631114, 48763438689, 48551524858, 48338887465,
  48125524086, 47911432517, 47696610104, 47481054488, 47264762756, 47047732180, 46829959831, 46611442644, 46392177453, 46172160931,
  45951389581, 45729859787, 45507567779, 45284509627, 45060681250, 44836078348, 44610696625, 44384531390, 44157577747, 43929830576,
  43701284523, 43471933981, 43241773081, 43010795663, 42778995266, 42546365096, 42312898098, 42078586715, 41843422973, 41607398443,
  41370504197, 41132730754, 40894068027, 40654505246, 40414030913, 40172632612, 39930296936, 39687009334, 39442753909, 39197513175,
  38951267691, 38703995613, 38455672029, 38206267245, 37956386812, 37706038654, 37455209390, 37203880037, 36952058536, 36699742007,
  36447021143, 36193721647, 35939923803, 35685624600, 35430820984, 35175509861, 34919688092, 34663352496, 34406499845, 34149120966,
  33891218446, 33632788917, 33373828961, 33114335112, 32854303849, 32593725410, 32332602367, 32070931041, 31808707705, 31545928551,
  31282583257, 31018674382, 30754197962, 30489149941, 30223526211, 29957322596, 29690534854, 29423158669, 29155182726, 28886609498,
  28617434447, 28347652955, 28077260321, 27806251762, 27534710188, 27262703975, 26990051784, 26716763228, 26442818028, 26168210684,
  25892950983, 25617017836, 25340405451, 25063202944, 24785309123, 24506717807, 24227422720, 23947417425, 23666695366, 23385249864,
  23103091219, 22820195268, 22536554889, 22252162765, 21967029452, 21681129270, 21394454428, 21107015634, 20818785952, 20529814574,
  20240054641, 19949477897, 19658075337, 19365837684, 19072755441, 18778839717, 18484059602, 18188404815, 17891864814, 17594428720,
  17296107843, 16996868170, 16696697845, 16395584679, 16093550413, 15790565898, 15486565751, 15181590521, 14875613734, 14568598276,
  14260570007, 13951468765, 13641329975, 13330079242, 13017737767, 12704276758, 12389675392, 12073917760, 11756979588, 11438835398,
  11119466293, 10798848640, 10476957938, 10153770463, 9829253905, 9503404226, 9176166096, 8847507686, 8517395437, 8185793617,
  7852664030, 7517966896, 7181658661, 6843693899, 6504023271, 6162605330, 5819368213, 5474250122, 5127184028, 4778096410,
  4426906578, 4073526106, 3717856433, 3359791999, 2999201708, 2635944598, 2269858564, 1900754022, 1528408450, 1152550188,
  772847457, 388879792, 0]

private def c170_m0 : List Nat :=
[0, 288329858, 576054434, 863173661, 1149687474, 1435595807, 1720898594, 2005595770, 2289687270, 2573173028,
  2856052980, 3138327060, 3419995205, 3701057350, 3981513431, 4261363384, 4540607145, 4819244651, 5097275838, 5374700643,
  5651519003, 5927730856, 6203336139, 6478334790, 6752726746, 7026511946, 7299690328, 7572261830, 7844226392, 8115583952,
  8386334449, 8656477823, 8926014013, 9194942959, 9463264601, 9730978879, 9998085734, 10264585106, 10530476936, 10795761166,
  11060437736, 11324506589, 11587967666, 11850820909, 12113066260, 12374703662, 12635733057, 12896154389, 13155967600, 13415172634,
  13673769435, 13931757946, 14189138112, 14445909877, 14702073185, 14957627981, 15212574211, 15466911819, 15720640751, 15973760953,
  16226272371, 16478174951, 16729468639, 16980153382, 17230229127, 17479695821, 17728553412, 17976801847, 18224441074, 18471471041,
  18717891696, 18963702988, 19208904866, 19453497279, 19697480176, 19940853506, 20183617219, 20425771265, 20667315595, 20908250158,
  21148574905, 21388289787, 21627394756, 21865889762, 22103774757, 22341049692, 22577714519, 22813769191, 23049213660, 23284047878,
  23518271798, 23751885373, 23984888555, 24217281299, 24449063557, 24680235283, 24910796431, 25140746955, 25370086809, 25598815948,
  25826934326, 26054441897, 26281338616, 26507624438, 26733299318, 26958363212, 27182816074, 27406657861, 27629888527, 27852508029,
  28074516322, 28295913363, 28516699107, 28736873511, 28956436531, 29175388124, 29393728247, 29611456856, 29828573909, 30045079363,
  30260973175, 30476255302, 30690925702, 30904984333, 31118431153, 31331266120, 31543489192, 31755100327, 31966099484, 32176486622,
  32386261700, 32595424676, 32803975510, 33011914162, 33219240591, 33425954757, 33632056620, 33837546140, 34042423277, 34246687993,
  34450340248, 34653380003, 34855807219, 35057621858, 35258823881, 35459413250, 35659389928, 35858753877, 36057505059, 36255643438,
  36453168977, 36650081639, 36846381387, 37042068186, 37237141999, 37431602792, 37625450528, 37818685173, 38011306693, 38203315052,
  38394710217, 38585492154, 38775660829, 38965216209, 39154158261, 39342486952, 39530202250, 39717304124, 39903792541, 40089667470,
  40274928880, 40459576741, 40643611022, 40827031693, 41009838724, 41192032086, 41373611750, 41554577687, 41734929869, 41914668268,
  42093792857, 42272303608, 42450200494, 42627483489, 42804152567, 42980207702, 43155648868, 43330476041, 43504689195, 43678288307,
  43851273352, 44023644307, 44195401149, 44366543855, 44537072402, 44706986769, 44876286933, 45044972874, 45213044570, 45380502001,
  45547345146, 45713573986, 45879188501, 46044188672, 46208574480, 46372345907, 46535502935, 46698045546, 46859973723, 47021287449,
  47181986707, 47342071481, 47501541755, 47660397513, 47818638740, 47976265421, 48133277542, 48289675088, 48445458044, 48600626398,
  48755180135, 48909119243, 49062443708, 49215153518, 49367248661, 49518729125, 49669594897, 49819845966, 49969482321, 50118503950,
  50266910843, 50414702988, 50561880375, 50708442994, 50854390834, 50999723885, 51144442138, 51288545582, 51432034207, 51574908004,
  51717166963, 51858811075, 51999840330, 52140254719, 52280054232, 52419238860, 52557808593, 52695763421, 52833103335, 52969828325,
  53105938381, 53241433493, 53376313651, 53510578845, 53644229064, 53777264297, 53909684533, 54041489760, 54172679967, 54303255141,
  54433215270, 54562560341, 54691290340, 54819405254, 54946905067, 55073789764, 55200059330, 55325713747, 55450752999, 55575177068,
  55698985936, 55822179585, 55944757995, 56066721148, 56188069025, 56308801606, 56428918872, 56548420803, 56667307380, 56785578583,
  56903234392, 57020274789, 57136699754, 57252509267, 57367703311, 57482281866, 57596244914, 57709592437, 57822324418, 57934440840,
  58045941685, 58156826937, 58267096581, 58376750601, 58485788982, 58594211710, 58702018772, 58809210154, 58915785844, 59021745830,
  59127090102, 59231818649, 59335931461, 59439428530, 59542309847, 59644575405, 59746225198, 59847259220, 59947677466, 60047479932,
  60146666614, 60245237511, 60343192620, 60440531942, 60537255476, 60633363224, 60728855188, 60823731370, 60917991775, 61011636407,
  61104665273, 61197078379, 61288875732, 61380057341, 61470623215, 61560573365, 61649907802, 61738626539, 61826729588, 61914216964,
  62001088681, 62087344756, 62172985205, 62258010046, 62342419298, 62426212980, 62509391113, 62591953717, 62673900815, 62755232430,
  62835948585, 62916049305, 62995534616, 63074404543, 63152659114, 63230298356, 63307322298, 63383730969, 63459524399, 63534702618,
  63609265658, 63683213551, 63756546330, 63829264028, 63901366679, 63972854318, 64043726980, 64113984701, 64183627517, 64252655465,
  64321068582, 64388866906, 64456050475, 64522619327, 64588573501, 64653913035, 64718637970, 64782748344, 64846244197, 64909125569,
  64971392500, 65033045030, 65094083199, 65154507047, 65214316614, 65273511939, 65332093062, 65390060023, 65447412861, 65504151615,
  65560276323, 65615787024, 65670683755, 65724966553, 65778635455, 65831690497, 65884131715, 65935959143, 65987172815, 66037772764,
  66087759021, 66137131618, 66185890585, 66234035950, 66281567742, 66328485986, 66374790707, 66420481929, 66465559674, 66510023963,
  66553874814, 66597112244, 66639736268, 66681746899, 66723144148, 66763928024, 66804098534, 66843655682, 66882599470, 66920929897,
  66958646960, 66995750652, 67032240965, 67068117885, 67103381398, 67138031484, 67172068121, 67205491282, 67238300938, 67270497055,
  67302079594, 67333048513, 67363403764, 67393145296, 67422273051, 67450786967, 67478686976, 67505973004, 67532644971, 67558702790,
  67584146368, 67608975605, 67633190392, 67656790612, 67679776140, 67702146841, 67723902589, 67745043268, 67765568773, 67785479011,
  67804773898, 67823453358, 67841517323, 67858965733, 67875798538, 67892015693, 67907617162, 67922602917, 67936972937, 67950727208,
  67963865722, 67976388480, 67988295489, 67999586762, 68010262318, 68020322183, 68029766389, 68038594974, 68046807982, 68054405462,
  68061387469, 68067754064, 68073505314, 68078641291, 68083162072, 68087067737, 68090358373, 68093034070, 68095094923, 68096541031,
  68097372497, 68097589427, 68097191933, 68096180129, 68094554132, 68092314064, 68089460050, 68085992218, 68081910700, 68077215629,
  68071907141, 68065985376, 68059450477, 68052302589, 68044541858, 68036168432, 68027182462, 68017584100, 68007373499, 67996550815,
  67985116205, 67973069827, 67960411841, 67947142406, 67933261684, 67918769837, 67903667027, 67887953418, 67871629172, 67854694453,
  67837149425, 67818994251, 67800229094, 67780854117, 67760869482, 67740275351, 67719071885, 67697259244, 67674837587, 67651807072,
  67628167856, 67603920093, 67579063937, 67553599539, 67527527049, 67500846614, 67473558383, 67445662507, 67417159135, 67388048413,
  67358330483, 67328005484, 67297073552, 67265534818, 67233389409, 67200637453, 67167279071, 67133314381, 67098743496, 67063566523,
  67027783566, 66991394722, 66954400083, 66916799737, 66878593764, 66839782239, 66800365232, 66760342806, 66719715018, 66678481918,
  66636643548, 66594199947, 66551151146, 66507497169, 66463238031, 66418373739, 66372904292, 66326829682, 66280149890, 66232864890,
  66184974645, 66136479109, 66087378226, 66037671932, 65987360150, 65936442794, 65884919766, 65832790960, 65780056255, 65726715519,
  65672768608, 65618215364, 65563055618, 65507289187, 65450915873, 65393935465, 65336347737, 65278152447, 65219349339, 65159938140,
  65099918560, 65039290293, 64978053014, 64916206380, 64853750029, 64790683580, 64727006630, 64662718758, 64597819519, 64532308445,
  64466185046, 64399448807, 64332099186, 64264135615, 64195557498, 64126364211, 64056555098, 63986129472, 63915086612, 63843425762,
  63771146129, 63698246880, 63624727141, 63550585993, 63475822471, 63400435560, 63324424189, 63247787230, 63170523492, 63092631715,
  63014110562, 62934958613, 62855174352, 62774756155, 62693702265, 62612014140, 62529693220, 62446741287, 62363160275, 62278951549,
  62194116456, 62108656300, 62022572391, 61935866021, 61848538462, 61760590969, 61672024751, 61582841025, 61493040990, 61402625824,
  61311596689, 61219954701, 61127700929, 61034836478, 60941362489, 60847279975, 60752589902, 60657293327, 60561391262, 60464884727,
  60367774864, 60270062597, 60171748804, 60072834371, 59973320223, 59873207208, 59772496155, 59671187872, 59569283150, 59466782759,
  59363687480, 59259998074, 59155715252, 59050839705, 58945372137, 58839313229, 58732663707, 58625424213, 58517595274, 58409177460,
  58300171321, 58190577938, 58080397359, 57969630104, 57858276674, 57746337547, 57633813180, 57520704011, 57407010455, 57292732906,
  57177871701, 57062427191, 56946399705, 56829789550, 56712597010, 56594822348, 56476465767, 56357527484, 56238007693, 56117906565,
  55997224248, 55875960828, 55754116406, 55631691058, 55508684837, 55385097770, 55260929861, 55136181087, 55010851402, 54884940692,
  54758448858, 54631375776, 54503721295, 54375485238, 54246667399, 54117268063, 53987287914, 53856726566, 53725583691, 53593858844,
  53461551551, 53328661398, 53195187849, 53061130337, 52926488822, 52791262670, 52655451214, 52519053754, 52382069555, 52244497850,
  52106337835, 51967588773, 51828249788, 51688319968, 51547798363, 51406684090, 51264976120, 51122673386, 50979774888, 50836279475,
  50692186291, 50547494209, 50402201944, 50256308165, 50109811493, 49962710502, 49815003840, 49666689980, 49517767345, 49368234304,
  49218089172, 49067330339, 48915956007, 48763964316, 48611353347, 48458121320, 48304266292, 48149785949, 47994678228, 47838940922,
  47682571618, 47525568071, 47367927695, 47209648125, 47050726575, 46891160398, 46730946794, 46570082857, 46408565604, 46246391926,
  46083558583, 45920062242, 45755899450, 45591066632, 45425560092, 45259375967, 45092510391, 44924959196, 44756718051, 44587782452,
  44418147712, 44247808945, 44076761060, 43904998740, 43732516430, 43559308318, 43385368380, 43210690206, 43035267058, 42859091842,
  42682157073, 42504454833, 42325976730, 42146713839, 41966656664, 41785794991, 41604117834, 41421613313, 41238268497, 41054069213,
  40868999761, 40683042562, 40496177623, 40308380883, 40120196342, 39931622260, 39742718476, 39553512236, 39363909119, 39173907321,
  38983500755, 38792691845, 38601478732, 38409859535, 38217832355, 38025390884, 37832537573, 37639270461, 37445587567, 37251486888,
  37056961880, 36862005913, 36666626029, 36470829355, 36274595280, 36077916945, 35880810897, 35683270245, 35485297528, 35286914435,
  35088085191, 34888802652, 34689069310, 34488892592, 34288260293, 34087169983, 33885619194, 33683605448, 33481126225, 33278184080,
  33074776463, 32870895621, 32666538898, 32461708882, 32256402884, 32050628825, 31844373322, 31637617389, 31430368964, 31222625164,
  31014476681, 30805749213, 30596523042, 30386795153, 30176562491, 29965821957, 29754570410, 29542804665, 29330521493, 29117711715,
  28904377916, 28690516724, 28476124718, 28261198427, 28045734329, 27829722657, 27613165981, 27396060615, 27178402829, 26960188812,
  26741408238, 26522063661, 26302151114, 26081666536, 25860605815, 25638964772, 25416739158, 25193924653, 24970509938, 24746497481,
  24521882739, 24296661088, 24070827823, 23844378157, 23617394991, 23389946698, 23161851933, 22933120304, 22703731525, 22473680090,
  22242975780, 22011597501, 21779539453, 21546890746, 21313550181, 21079511570, 20844768630, 20609314916, 20373143865, 20136248792,
  19898639986, 19660293277, 19421201534, 19181357433, 18940771520, 18699418106, 18457289391, 18214396074, 17970711206, 17726283971,
  17481067499, 17235033523, 16988173026, 16740476719, 16491935094, 16242559248, 15992318257, 15741201826, 15489199400, 15236300085,
  14982515176, 14727810645, 14472174619, 14215594892, 13958093189, 13699640341, 13440170947, 13179725535, 12918277612, 12655790041,
  12392288659, 12127713282, 11862099309, 11595372318, 11327553483, 11058613983, 10788532964, 10517294485, 10244874238, 9971246710,
  9696392965, 9420289328, 9142911257, 8864234980, 8584228137, 8302886639, 8020155099, 7736001626, 7450392595, 7163292202,
  6874662173, 6584462644, 6292649967, 5999178614, 5703999134, 5407069954, 5108319070, 4807684526, 4505099114, 4200489108,
  3893773582, 3584863835, 3273660980, 2960059066, 2643926522, 2325121785, 2003481985, 1678816514, 1350901419, 1019462890,
  684165567, 344581822, 0]

private def c170_out : List Nat :=
[0, 285130999, 569660828, 853589451, 1136916834, 1419642942, 1701767740, 1983291195, 2264213271, 2544533935,
  2824253152, 3103370889, 3381887111, 3659801785, 3937114877, 4213826353, 4489936180, 4765444324, 5040350752, 5314655431,
  5588358328, 5861459410, 6133958644, 6405855998, 6677151438, 6947844933, 7217936449, 7487425955, 7756313418, 8024598807,
  8292282089, 8559363233, 8825842207, 9091718979, 9356993519, 9621665794, 9885735774, 10149203428, 10412068724, 10674331632,
  10935992121, 11197050161, 11457505721, 11717358771, 11976609281, 12235257221, 12493302561, 12750745272, 13007585323, 13263822686,
  13519457331, 13774489229, 14028918350, 14282744666, 14535968148, 14788588767, 15040606495, 15292021304, 15542833165, 15793042050,
  16042647932, 16291650782, 16540050573, 16787847277, 17035040866, 17281631314, 17527618593, 17773002677, 18017783538, 18261961150,
  18505535486, 18748506520, 18990874225, 19232638575, 19473799544, 19714357106, 19954311235, 20193661906, 20432409093, 20670552770,
  20908092912, 21145029494, 21381362491, 21617091878, 21852217629, 22086739721, 22320658128, 22553972826, 22786683790, 23018790996,
  23250294420, 23481194038, 23711489825, 23941181758, 24170269813, 24398753965, 24626634191, 24853910467, 25080582770, 25306651076,
  25532115361, 25756975602, 25981231776, 26204883859, 26427931827, 26650375658, 26872215328, 27093450813, 27314082091, 27534109138,
  27753531932, 27972350449, 28190564666, 28408174560, 28625180107, 28841581285, 29057378071, 29272570443, 29487158377, 29701141850,
  29914520840, 30127295324, 30339465279, 30551030682, 30761991511, 30972347743, 31182099356, 31391246327, 31599788634, 31807726255,
  32015059167, 32221787348, 32427910776, 32633429429, 32838343285, 33042652322, 33246356519, 33449455853, 33651950303, 33853839847,
  34055124464, 34255804133, 34455878832, 34655348541, 34854213238, 35052472902, 35250127513, 35447177050, 35643621493, 35839460821,
  36034695014, 36229324052, 36423347915, 36616766583, 36809580037, 37001788257, 37193391224, 37384388918, 37574781321, 37764568414,
  37953750179, 38142326597, 38330297649, 38517663318, 38704423586, 38890578436, 39076127849, 39261071809, 39445410299, 39629143302,
  39812270801, 39994792780, 40176709223, 40358020113, 40538725436, 40718825175, 40898319316, 41077207843, 41255490742, 41433167998,
  41610239597, 41786705525, 41962565768, 42137820313, 42312469146, 42486512255, 42659949626, 42832781247, 43005007106, 43176627191,
  43347641490, 43518049992, 43687852685, 43857049559, 44025640603, 44193625806, 44361005158, 44527778649, 44693946270, 44859508011,
  45024463864, 45188813819, 45352557868, 45515696002, 45678228213, 45840154493, 46001474835, 46162189232, 46322297676, 46481800160,
  46640696678, 46798987223, 46956671789, 47113750370, 47270222961, 47426089555, 47581350148, 47736004734, 47890053309, 48043495867,
  48196332404, 48348562916, 48500187398, 48651205847, 48801618258, 48951424628, 49100624953, 49249219229, 49397207454, 49544589623,
  49691365734, 49837535784, 49983099769, 50128057687, 50272409534, 50416155308, 50559295006, 50701828625, 50843756162, 50985077615,
  51125792980, 51265902255, 51405405436, 51544302521, 51682593506, 51820278388, 51957357163, 52093829828, 52229696379, 52364956812,
  52499611123, 52633659307, 52767101360, 52899937277, 53032167052, 53163790679, 53294808152, 53425219465, 53555024611, 53684223582,
  53812816370, 53940802967, 54068183364, 54194957551, 54321125517, 54446687251, 54571642742, 54695991976, 54819734940, 54942871621,
  55065402004, 55187326073, 55308643814, 55429355211, 55549460248, 55668958908, 55787851175, 55906137032, 56023816463, 56140889450,
  56257355977, 56373216026, 56488469581, 56603116625, 56717157141, 56830591112, 56943418522, 57055639355, 57167253595, 57278261226,
  57388662233, 57498456601, 57607644315, 57716225361, 57824199725, 57931567394, 58038328355, 58144482596, 58250030105, 58354970871,
  58459304883, 58563032131, 58666152605, 58768666297, 58870573199, 58971873303, 59072566602, 59172653090, 59272132762, 59371005613,
  59469271639, 59566930837, 59663983205, 59760428740, 59856267442, 59951499311, 60046124348, 60140142554, 60233553932, 60326358484,
  60418556215, 60510147129, 60601131232, 60691508531, 60781279032, 60870442744, 60958999675, 61046949836, 61134293237, 61221029889,
  61307159804, 61392682995, 61477599477, 61561909263, 61645612369, 61728708812, 61811198608, 61893081774, 61974358330, 62055028294,
  62135091686, 62214548527, 62293398839, 62371642643, 62449279962, 62526310819, 62602735239, 62678553246, 62753764865, 62828370122,
  62902369044, 62975761658, 63048547992, 63120728074, 63192301933, 63263269598, 63333631100, 63403386468, 63472535733, 63541078926,
  63609016078, 63676347222, 63743072389, 63809191612, 63874704923, 63939612355, 64003913941, 64067609714, 64130699707, 64193183954,
  64255062488, 64316335342, 64377002549, 64437064142, 64496520154, 64555370617, 64613615564, 64671255028, 64728289040, 64784717631,
  64840540833, 64895758676, 64950371191, 65004378406, 65057780351, 65110577053, 65162768540, 65214354838, 65265335973, 65315711970,
  65365482853, 65414648644, 65463209364, 65511165034, 65558515672, 65605261296, 65651401923, 65696937567, 65741868241, 65786193956,
  65829914723, 65873030548, 65915541438, 65957447397, 65998748426, 66039444525, 66079535691, 66119021918, 66157903199, 66196179523,
  66233850877, 66270917245, 66307378607, 66343234942, 66378486223, 66413132422, 66447173506, 66480609438, 66513440178, 66545665682,
  66577285901, 66608300782, 66638710267, 66668514293, 66697712793, 66726305693, 66754292915, 66781674373, 66808449977, 66834619629,
  66860183225, 66885140653, 66909491794, 66933236519, 66956374692, 66978906167, 67000830806, 67022148482, 67042859077, 67062962487,
  67082458615, 67101347374, 67119628683, 67137302470, 67154368671, 67170827230, 67186678098, 67201921233, 67216556601, 67230584175,
  67244003935, 67256815867, 67269019965, 67280616227, 67291604660, 67301985275, 67311758091, 67320923131, 67329480424, 67337430005,
  67344771916, 67351506203, 67357632918, 67363152118, 67368063865, 67372368225, 67376065269, 67379155072, 67381637714, 67383513279,
  67384781854, 67385443530, 67385498403, 67384946571, 67383788137, 67382023206, 67379651887, 67376674293, 67373090538, 67368900741,
  67364105021, 67358703502, 67352696311, 67346083576, 67338865427, 67331041995, 67322613414, 67313579820, 67303941350, 67293698143,
  67282850339, 67271398079, 67259341506, 67246680762, 67233415992, 67219547341, 67205074955, 67189998979, 67174319559, 67158036841,
  67141150972, 67123662097, 67105570363, 67086875915, 67067578897, 67047679454, 67027177729, 67006073865, 66984368003, 66962060284,
  66939150846, 66915639826, 66891527360, 66866813581, 66841498622, 66815582612, 66789065681, 66761947964, 66734229591, 66705910689,
  66676991384, 66647471795, 66617352041, 66586632234, 66555312485, 66523392902, 66490873588, 66457754644, 66424036164, 66389718237,
  66354800948, 66319284377, 66283168597, 66246453678, 66209139682, 66171226666, 66132714681, 66093603772, 66053893977, 66013585328,
  65972677850, 65931171563, 65889066479, 65846362603, 65803059933, 65759158457, 65714658157, 65669559004, 65623860963, 65577563988,
  65530668025, 65483173009, 65435078866, 65386385513, 65337092855, 65287200787, 65236709194, 65185617951, 65133926918, 65081635945,
  65028744870, 64975253517, 64921161698, 64866469211, 64811175841, 64755281358, 64698785517, 64641688059, 64583988709, 64525687176,
  64466783152, 64407276312, 64347166313, 64286452794, 64225135375, 64163213656, 64100687216, 64037555616, 63973818392, 63909475060,
  63844525110, 63778968009, 63712803198, 63646030090, 63578648071, 63510656499, 63442054700, 63372841968, 63303017565, 63232580717,
  63161530613, 63089866403, 63017587194, 62944692049, 62871179985, 62797049969, 62722300913, 62646931671, 62570941034, 62494327724,
  62417090386, 62339227583, 62260737780, 62181619336, 62101870477, 62021492630, 61940487203, 61858855949, 61776600769, 61693723000,
  61610223958, 61526104917, 61441367157, 61356011940, 61270040510, 61183454091, 61096253864, 61008441017, 60920016720, 60830982123,
  60741338359, 60651086516, 60560227635, 60468762793, 60376693103, 60284019550, 60190743073, 60096864703, 60002385423, 59907306227,
  59811628230, 59715352330, 59618479377, 59521010232, 59422945793, 59324286883, 59225034304, 59125188839, 59024751253, 58923722291,
  58822102709, 58719893242, 58617094577, 58513707380, 58409732330, 58305170084, 58200021343, 58094286725, 57987966733, 57881061913,
  57773572791, 57665500424, 57556844837, 57447606527, 57337785971, 57227383624, 57116399921, 57004835276, 56892690082, 56779964710,
  56666659475, 56552774705, 56438310707, 56323267766, 56207646145, 56091446084, 55974667764, 55857311382, 55739377110, 55620865098,
  55501775472, 55382108297, 55261863653, 55141041596, 55019642158, 54897665346, 54775111143, 54651979506, 54528270368, 54403983595,
  54279119069, 54153676646, 54027656155, 53901057399, 53773880153, 53646124683, 53517791653, 53388880658, 53259391352, 53129323270,
  52998675920, 52867448868, 52735641560, 52603253411, 52470284362, 52336733761, 52202600923, 52067885130, 51932585630, 51796701636,
  51660232328, 51523176951, 51385534611, 51247304379, 51108485287, 50969076435, 50829076778, 50688485231, 50547300777, 50405522249,
  50263148773, 50120179207, 49976612249, 49832446551, 49687680718, 49542313308, 49396342952, 49249768108, 49102587182, 48954798528,
  48806400445, 48657391308, 48507769302, 48357532553, 48206679126, 48055207225, 47903114893, 47750399800, 47597059868, 47443092875,
  47288496395, 47133268166, 46977405588, 46820906282, 46663767447, 46505986422, 46347560392, 46188486437, 46028761559, 45868382636,
  45707346413, 45545649544, 45383288563, 45220259880, 45056559786, 44892184403, 44727129853, 44561391954, 44394966361, 44227848558,
  44060033844, 43891517320, 43722293883, 43552358201, 43381704708, 43210327578, 43038220775, 42865377876, 42691792130, 42517456431,
  42342363281, 42166504751, 41989872435, 41812457397, 41634250128, 41455240403, 41275417223, 41094768696, 40913281879, 40730942588,
  40547735112, 40363641858, 40178642823, 39992713935, 39806397246, 39619691016, 39432655084, 39245316696, 39057581430, 38869447484,
  38680908769, 38491967711, 38302622450, 38112871105, 37922711777, 37732138157, 37541152697, 37349753437, 37157938394, 36965705567,
  36773048411, 36579960295, 36386448263, 36192519441, 35998153217, 35803342734, 35608104538, 35412431738, 35216326872, 35019811631,
  34822850239, 34625435552, 34427570062, 34229261196, 34030496749, 33831274291, 33631591354, 33431445460, 33230834089, 33029759795,
  32828220030, 32626207040, 32423718169, 32220756005, 32017317859, 31813411652, 31609024001, 31404135920, 31198755347, 30992879399,
  30786598768, 30579739151, 30372380832, 30164520795, 29956155984, 29747283302, 29537899607, 29328001714, 29117586394, 28906644468,
  28695178521, 28483185180, 28270661026, 28057602587, 27844006340, 27629862520, 27415173695, 27199936180, 26984146246, 26767800081,
  26550887358, 26333410633, 26115365938, 25896749212, 25677556343, 25457783151, 25237425389, 25016478736, 24794931872, 24572787267,
  24350040376, 24126686577, 23902721164, 23678139350, 23453024036, 23227443595, 23001216682, 22774352905, 22546831978, 22318648395,
  22089811937, 21860301510, 21630111314, 21399330459, 21167857746, 20935686987, 20702811899, 20469226037, 20234922838, 19999895616,
  19764154662, 19527675804, 19290451913, 19052475664, 18813757603, 18574272041, 18334011178, 18092985712, 17851168696, 17608609313,
  17365260692, 17121094568, 16876101923, 16630273468, 16383599695, 16136091701, 15887718561, 15638469981, 15388335407, 15137303943,
  14885386886, 14632550206, 14378782031, 14124070156, 13868436305, 13611851309, 13354249767, 13095672207, 12836092136, 12575472417,
  12313838887, 12051131361, 11787385239, 11522526100, 11256575116, 10989503468, 10721290301, 10451919674, 10181367279, 9909607603,
  9636621710, 9362385925, 9086875705, 8810067280, 8531928289, 8252454643, 7971590954, 7689305332, 7405564153, 7120331611,
  6833569434, 6545237757, 6255292932, 5963689431, 5670377802, 5375316473, 5078433441, 4779666748, 4478949188, 4176207033,
  3871359359, 3564317464, 3254982461, 2943248399, 2628983707, 2312046822, 1992274874, 1669477255, 1343430011, 1013859334,
  680429863, 342713970, 0]

private def c171_out : List Nat :=
[0, 281568028, 562540459, 842917282, 1122698486, 1401884060, 1680473992, 1958468272, 2235866889, 2512669833,
  2788877092, 3064488655, 3339504512, 3613924652, 3887749064, 4160977738, 4433610663, 4705647829, 4977089225, 5247934840,
  5518184664, 5787838687, 6056896898, 6325359287, 6593225844, 6860496558, 7127171420, 7393250419, 7658733545, 7923620788,
  8187912139, 8451607587, 8714707123, 8977210737, 9239118419, 9500430159, 9761145948, 10021265776, 10280789634, 10539717512,
  10798049401, 11055785291, 11312925174, 11569469040, 11825416880, 12080768684, 12335524444, 12589684151, 12843247796, 13096215370,
  13348586864, 13600362270, 13851541578, 14102124781, 14352111869, 14601502835, 14850297669, 15098496364, 15346098911, 15593105302,
  15839515529, 16085329583, 16330547457, 16575169142, 16819194631, 17062623915, 17305456987, 17547693839, 17789334463, 18030378852,
  18270826998, 18510678893, 18749934530, 18988593901, 19226656999, 19464123816, 19700994345, 19937268579, 20172946510, 20408028131,
  20642513435, 20876402414, 21109695062, 21342391371, 21574491334, 21805994944, 22036902194, 22267213076, 22496927584, 22726045710,
  22954567448, 23182492790, 23409821729, 23636554258, 23862690370, 24088230057, 24313173312, 24537520128, 24761270498, 24984424415,
  25206981871, 25428942858, 25650307369, 25871075397, 26091246934, 26310821972, 26529800504, 26748182522, 26965968019, 27183156986,
  27399749416, 27615745301, 27831144633, 28045947404, 28260153606, 28473763231, 28686776271, 28899192718, 29111012564, 29322235800,
  29532862419, 29742892412, 29952325770, 30161162486, 30369402551, 30577045957, 30784092696, 30990542759, 31196396138, 31401652824,
  31606312809, 31810376085, 32013842644, 32216712477, 32418985576, 32620661932, 32821741537, 33022224383, 33222110462, 33421399765,
  33620092285, 33818188013, 34015686941, 34212589061, 34408894365, 34604602845, 34799714493, 34994229302, 35188147263, 35381468369,
  35574192613, 35766319986, 35957850482, 36148784093, 36339120812, 36528860631, 36718003544, 36906549544, 37094498623, 37281850775,
  37468605994, 37654764272, 37840325604, 38025289983, 38209657403, 38393427858, 38576601342, 38759177849, 38941157374, 39122539911,
  39303325455, 39483514001, 39663105543, 39842100077, 40020497598, 40198298101, 40375501582, 40552108037, 40728117461, 40903529851,
  41078345203, 41252563513, 41426184778, 41599208995, 41771636160, 41943466271, 42114699325, 42285335319, 42455374251, 42624816119,
  42793660920, 42961908653, 43129559316, 43296612908, 43463069427, 43628928872, 43794191242, 43958856536, 44122924754, 44286395895,
  44449269959, 44611546945, 44773226854, 44934309685, 45094795439, 45254684117, 45413975719, 45572670246, 45730767699, 45888268078,
  46045171385, 46201477621, 46357186788, 46512298887, 46666813920, 46820731889, 46974052795, 47126776640, 47278903426, 47430433156,
  47581365831, 47731701454, 47881440027, 48030581552, 48179126032, 48327073469, 48474423865, 48621177223, 48767333545, 48912892833,
  49057855090, 49202220318, 49345988520, 49489159697, 49631733851, 49773710985, 49915091100, 50055874198, 50196060281, 50335649350,
  50474641406, 50613036450, 50750834483, 50888035506, 51024639519, 51160646521, 51296056513, 51430869494, 51565085463, 51698704419,
  51831726360, 51964151284, 52095979189, 52227210071, 52357843927, 52487880752, 52617320542, 52746163291, 52874408994, 53002057643,
  53129109231, 53255563750, 53381421191, 53506681544, 53631344798, 53755410942, 53878879964, 54001751851, 54124026591, 54245704170,
  54366784574, 54487267789, 54607153801, 54726442595, 54845134156, 54963228469, 55080725519, 55197625291, 55313927770, 55429632940,
  55544740785, 55659251291, 55773164442, 55886480224, 55999198621, 56111319619, 56222843204, 56333769361, 56444098077, 56553829338,
  56662963130, 56771499441, 56879438259, 56986779571, 57093523366, 57199669633, 57305218361, 57410169540, 57514523161, 57618279214,
  57721437691, 57823998584, 57925961886, 58027327590, 58128095690, 58228266180, 58327839055, 58426814312, 58525191947, 58622971957,
  58720154340, 58816739094, 58912726219, 59008115715, 59102907582, 59197101822, 59290698437, 59383697430, 59476098804, 59567902564,
  59659108715, 59749717263, 59839728214, 59929141576, 60017957356, 60106175564, 60193796209, 60280819301, 60367244851, 60453072870,
  60538303371, 60622936367, 60706971872, 60790409900, 60873250466, 60955493586, 61037139277, 61118187555, 61198638438, 61278491944,
  61357748093, 61436406903, 61514468395, 61591932589, 61668799507, 61745069170, 61820741601, 61895816822, 61970294857, 62044175729,
  62117459463, 62190146083, 62262235615, 62333728084, 62404623516, 62474921937, 62544623374, 62613727853, 62682235402, 62750146047,
  62817459816, 62884176737, 62950296838, 63015820146, 63080746690, 63145076497, 63208809595, 63271946011, 63334485774, 63396428911,
  63457775449, 63518525415, 63578678836, 63638235739, 63697196150, 63755560095, 63813327599, 63870498688, 63927073385, 63983051714,
  64038433698, 64093219360, 64147408721, 64201001801, 64253998621, 64306399200, 64358203555, 64409411703, 64460023661, 64510039442,
  64559459060, 64608282527, 64656509853, 64704141047, 64751176117, 64797615069, 64843457907, 64888704633, 64933355247, 64977409748,
  65020868132, 65063730394, 65105996525, 65147666515, 65188740351, 65229218018, 65269099498, 65308384769, 65347073808, 65385166588,
  65422663079, 65459563247, 65495867056, 65531574465, 65566685430, 65601199903, 65635117831, 65668439159, 65701163825, 65733291764,
  65764822905, 65795757172, 65826094485, 65855834757, 65884977896, 65913523803, 65941472373, 65968823495, 65995577048, 66021732906,
  66047290934, 66072250987, 66096612912, 66120376565, 66143541810, 66166108520, 66188076578, 66209445880, 66230216330, 66250387838,
  66269960324, 66288933715, 66307307944, 66325082954, 66342258693, 66358835116, 66374812187, 66390189875, 66404968156, 66419147012,
  66432726433, 66445706413, 66458086952, 66469868058, 66481049743, 66491632024, 66501614925, 66510998475, 66519782707, 66527967662,
  66535553384, 66542539923, 66548927332, 66554715670, 66559905000, 66564495388, 66568486905, 66571879626, 66574673629, 66576868996,
  66578465813, 66579464169, 66579864155, 66579665867, 66578869403, 66577474865, 66575482358, 66572891987, 66569703862, 66565918094,
  66561534799, 66556554093, 66550976094, 66544800922, 66538028698, 66530659545, 66522693587, 66514130950, 66504971762, 66495216150,
  66484864244, 66473916174, 66462372070, 66450232063, 66437496285, 66424164868, 66410237944, 66395715645, 66380598103, 66364885449,
  66348577815, 66331675331, 66314178128, 66296086335, 66277400081, 66258119493, 66238244697, 66217775818, 66196712980, 66175056305,
  66152805912, 66129961920, 66106524445, 66082493602, 66057869505, 66032652272, 66006842018, 65980438854, 65953442889, 65925854228,
  65897672971, 65868899217, 65839533059, 65809574589, 65779023894, 65747881058, 65716146160, 65683819272, 65650900463, 65617389796,
  65583287329, 65548593115, 65513307199, 65477429623, 65440960421, 65403899621, 65366247246, 65328003311, 65289167825, 65249740791,
  65209722205, 65169112057, 65127910327, 65086116989, 65043732006, 65000755336, 64957186926, 64913026715, 64868274632, 64822930597,
  64776994521, 64730466304, 64683345836, 64635632996, 64587327654, 64538429668, 64488938884, 64438855137, 64388178249, 64336908029,
  64285044274, 64232586768, 64179535281, 64125889568, 64071649370, 64016814413, 63961384408, 63905359049, 63848738015, 63791520967,
  63733707548, 63675297384, 63616290081, 63556685227, 63496482388, 63435681111, 63374280921, 63312281320, 63249681787, 63186481776,
  63122680717, 63058278012, 62993273036, 62927665135, 62861453625, 62794637791, 62727216884, 62659190121, 62590556681, 62521315705,
  62451466292, 62381007498, 62309938332, 62238257754, 62165964669, 62093057926, 62019536311, 61945398541, 61870643259, 61795269024,
  61719274300, 61642657445, 61565416686, 61487553414, 61409069001, 61329964801, 61250242511, 61169903977, 61088950482, 61007383290,
  60925203624, 60842412712, 60759011765, 60675001975, 60590384518, 60505160524, 60419331131, 60332897460, 60245860614, 60158221676,
  60069981686, 59981141639, 59891702565, 59801665530, 59711031472, 59619801285, 59527975954, 59435556417, 59342543623, 59248938642,
  59154742327, 59059955485, 58964578934, 58868613529, 58772060050, 58674919257, 58577191893, 58478878680, 58379980321, 58280497532,
  58180431008, 58079781396, 57978549323, 57876735426, 57774340325, 57671364682, 57567809076, 57463673972, 57358959879, 57253667286,
  57147797209, 57041349640, 56934325039, 56826723847, 56718546484, 56609793349, 56500464821, 56390561258, 56280082997, 56169030319,
  56057403518, 55945202868, 55832428621, 55719081006, 55605160232, 55490666448, 55375599818, 55259960483, 55143748561, 55026964149,
  54909607281, 54791678006, 54673176351, 54554102317, 54434455883, 54314237002, 54193445603, 54072081591, 53950144804, 53827635096,
  53704552295, 53580896204, 53456666598, 53331863227, 53206486326, 53080536530, 52954013407, 52826916587, 52699245581, 52570999872,
  52442179003, 52312782396, 52182809442, 52052260058, 51921133569, 51789429267, 51657146413, 51524284234, 51390841922, 51256818636,
  51122213599, 50987025899, 50851254586, 50714898673, 50577957240, 50440429224, 50302313521, 50163609096, 50024314763, 49884429631,
  49743952539, 49602882168, 49461217154, 49318956087, 49176097509, 49032640036, 48888582111, 48743922125, 48598658419, 48452789278,
  48306313063, 48159227947, 48011532043, 47863223404, 47714300222, 47564760529, 47414601985, 47263822501, 47112419846, 46960391585,
  46807735447, 46654448823, 46500529327, 46345974151, 46190780627, 46034945935, 45878467149, 45721341266, 45563565160, 45405135573,
  45246049156, 45086302441, 44925891836, 44764813632, 44603063951, 44440638916, 44277534347, 44113745902, 43949269069, 43784099152,
  43618231259, 43451660293, 43284380933, 43116387620, 42947674542, 42778235675, 42608064610, 42437154613, 42265498598, 42093089087,
  41919918173, 41745977478, 41571258093, 41395750542, 41219444636, 41042329416, 40864393036, 40685622604, 40506003994, 40325521561,
  40144157791, 39961892770, 39778702541, 39595126243, 39411162144, 39226808504, 39042125162, 38857139363, 38671756687, 38485975331,
  38299789206, 38113200738, 37926208067, 37738809312, 37551002574, 37362781544, 37174148674, 36985102004, 36795639551, 36605759314,
  36415454748, 36224719222, 36033559780, 35841983548, 35649969914, 35457512020, 35264626414, 35071306203, 34877553927, 34683391276,
  34488782474, 34293720377, 34098207476, 33902251200, 33705839343, 33508969475, 33311639127, 33113845823, 32915587042, 32716865338,
  32517678163, 32318017763, 32117881482, 31917271908, 31716186352, 31514632735, 31312597674, 31110062183, 30907034200, 30703510842,
  30499582801, 30295075774, 30090070044, 29884562597, 29678550376, 29472030284, 29264999179, 29057453876, 28849391146, 28640801810,
  28431688452, 28222047701, 28011876137, 27801170288, 27589926631, 27378135401, 27165799166, 26952914241, 26739476897, 26525483322,
  26310923189, 26095799054, 25880106948, 25663842812, 25447002533, 25229581931, 25011576759, 24792982696, 24573788422, 24353996406,
  24133602105, 23912600895, 23690988071, 23468758847, 23245996123, 23022768272, 22798893949, 22574382761, 22349214424, 22123383431,
  21896899563, 21669741726, 21441904120, 21213475855, 20984355732, 20754537563, 20524015065, 20292781793, 20060831184, 19828156552,
  19594768188, 19360641920, 19125770619, 18890146960, 18653781489, 18416648516, 18178740243, 17940067367, 17700602941, 17460396148,
  17219400117, 16977586583, 16734946528, 16491470663, 16247149480, 16001994076, 15755973526, 15509077536, 15261295552, 15012616678,
  14763052211, 14512568121, 14261152536, 14008793251, 13755511990, 13501279584, 13246030632, 12989805662, 12732578180, 12474311051,
  12215030110, 11954675174, 11693281642, 11430775092, 11167176698, 10902457639, 10636597062, 10369579025, 10101379220, 9831972134,
  9561338831, 9289455636, 9016298006, 8741842171, 8466055770, 8188934714, 7910423615, 7630490583, 7349101994, 7066222042,
  6781812455, 6495833368, 6208241133, 5918990222, 5628031183, 5335322444, 5040792002, 4744377899, 4446012929, 4145623364,
  3843128280, 3538438974, 3231456561, 2922075089, 2610162987, 2295578692, 1978159334, 1657714305, 1334019651, 1006801564,
  675724683, 340361380, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 942 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 812 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117418251 118328470 1000000 tailC_130_1024 812 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 730497160661 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    730497160661 * 910219 ^ 250 ≤ 45 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 45 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 942, (runPrimalTours 942 130 1024 250 (gsInitList180 942)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 942) (b := 130) (epsP := 1024) (s_sub_b := 812) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117418251) (bp := 118328470) (p := 910219) (q := 1000000)
    (D := 1000000000) (A := 730497160661) (B := 45) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 942 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 772) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 942 170 44000 4 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 772) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 942 170 44000 18 u130 = c170_out := by
  have ha0 : runPrimalTours 942 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 942 170 44000 18 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 942 170 44000 t u130) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 942 170 44000 14 4 u130).trans
        ((congrArg (runPrimalTours 942 170 44000 4) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 942 171 44000 9 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 771) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 942 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 942 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 280339974 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 942 W14_D_FIN W14_EPS_172 (runCone 942 w14OuterCone c171_out) = 280339974 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 280339974 D24 (42504761 * 42504761) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 942 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 942 942 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 942 942 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 942, (gsSchedUQ24_180 942 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 942 w14OuterStages = (runPrimalTours 942 171 W14_EPS_172 9 (runPrimalTours 942 170 W14_EPS_172 18 (runPrimalTours 942 130 W14_EPS_PRE 250 (gsInitList180 942)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 942 w14OuterStages = (runPrimalTours 942 171 44000 9 (runPrimalTours 942 170 44000 18 (runPrimalTours 942 130 1024 250 (gsInitList180 942)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 942, (runPrimalTours 942 170 44000 18 (runPrimalTours 942 130 1024 250 (gsInitList180 942))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 942 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 942) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 942) (le_refl 942)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 942) (le_refl 942)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 280339974 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 942 W14_D_FIN W14_EPS_172
            (runCone 942 w14OuterCone (gsSchedUQ24_180 942 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 942 W14_D_FIN W14_EPS_172 (runCone 942 w14OuterCone c171_out) := hmono_n
      _ = 280339974 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((280339974 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((42504761 * 42504761 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
