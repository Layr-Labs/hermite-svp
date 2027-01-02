import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 994` Hermite Multiplier (`gamma = 68193447 / 10000 = 6819.344700`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x19 -> 171x5` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `296202293` (`gamma_exact = 6819.328107 <= 6819.344700`).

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
def W14_GAMMA_NUM : Nat := 68193447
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
[0, 2508206784, 5011361792, 7509465024, 10002516480, 12490516160, 14973464064, 17451360192, 19924204544, 22391997120,
  24854737920, 27312426944, 29765064192, 32212649664, 34655183360, 37092665280, 39525095424, 41952473792, 44374800384, 46792075200,
  49204298240, 51611469504, 54013588992, 56410656704, 58802672640, 61189636800, 63571549184, 65948409792, 68320218624, 70686975680,
  73048680960, 75405334464, 77756936192, 80103486144, 82444984320, 84781430720, 87112825344, 89439168192, 91760459264, 94076698560,
  96387886080, 98694021824, 100995105792, 103291137984, 105582118400, 107868047040, 110148923904, 112424748992, 114695522304, 116961243840,
  119221913600, 121477531584, 123728097792, 125973612224, 128214074880, 130449485760, 132679844864, 134905152192, 137125407744, 139340611520,
  141550763520, 143755863744, 145955912192, 148150908864, 150340853760, 152525746880, 154705588224, 156880377792, 159050115584, 161214801600,
  163374435840, 165529018304, 167678548992, 169823027904, 171962455040, 174096830400, 176226153984, 178350425792, 180469645824, 182583814080,
  184692930560, 186796995264, 188896008192, 190989969344, 193078878720, 195162736320, 197241542144, 199315296192, 201383998464, 203447648960,
  205506247680, 207559794624, 209608289792, 211651733184, 213690124800, 215723464640, 217751752704, 219774988992, 221793173504, 223806306240,
  225814387200, 227817416384, 229815393792, 231808319424, 233796193280, 235779015360, 237756785664, 239729504192, 241697170944, 243659785920,
  245617349120, 247569860544, 249517320192, 251459728064, 253397084160, 255329388480, 257256641024, 259178841792, 261095990784, 263008088000,
  264915133440, 266817127104, 268714068992, 270605959104, 272492797440, 274374584000, 276251318784, 278123001792, 279989633024, 281851212480,
  283707740160, 285559216064, 287405640192, 289247012544, 291083333120, 292914601920, 294740818944, 296561984192, 298378097664, 300189159360,
  301995169280, 303796127424, 305592033792, 307382888384, 309168691200, 310949442240, 312725141504, 314495788992, 316261384704, 318021928640,
  319777420800, 321527861184, 323273249792, 325013586624, 326748871680, 328479104960, 330204286464, 331924416192, 333639494144, 335349520320,
  337054494720, 338754417344, 340449288192, 342139107264, 343823874560, 345503590080, 347178253824, 348847865792, 350512425984, 352171934400,
  353826391040, 355475795904, 357120148992, 358759450304, 360393699840, 362022897600, 363647043584, 365266137792, 366880180224, 368489170880,
  370093109760, 371691996864, 373285832192, 374874615744, 376458347520, 378037027520, 379610655744, 381179232192, 382742756864, 384301229760,
  385854650880, 387403020224, 388946337792, 390484603584, 392017817600, 393545979840, 395069090304, 396587148992, 398100155904, 399608111040,
  401111014400, 402608865984, 404101665792, 405589413824, 407072110080, 408549754560, 410022347264, 411489888192, 412952377344, 414409814720,
  415862200320, 417309534144, 418751816192, 420189046464, 421621224960, 423048351680, 424470426624, 425887449792, 427299421184, 428706340800,
  430108208640, 431505024704, 432896788992, 434283501504, 435665162240, 437041771200, 438413328384, 439779833792, 441141287424, 442497689280,
  443849039360, 445195337664, 446536584192, 447872778944, 449203921920, 450530013120, 451851052544, 453167040192, 454477976064, 455783860160,
  457084692480, 458380473024, 459671201792, 460956878784, 462237504000, 463513077440, 464783599104, 466049068992, 467309487104, 468564853440,
  469815168000, 471060430784, 472300641792, 473535801024, 474765908480, 475990964160, 477210968064, 478425920192, 479635820544, 480840669120,
  482040465920, 483235210944, 484424904192, 485609545664, 486789135360, 487963673280, 489133159424, 490297593792, 491456976384, 492611307200,
  493760586240, 494904813504, 496043988992, 497178112704, 498307184640, 499431204800, 500550173184, 501664089792, 502772954624, 503876767680,
  504975528960, 506069238464, 507157896192, 508241502144, 509320056320, 510393558720, 511462009344, 512525408192, 513583755264, 514637050560,
  515685294080, 516728485824, 517766625792, 518799713984, 519827750400, 520850735040, 521868667904, 522881548992, 523889378304, 524892155840,
  525889881600, 526882555584, 527870177792, 528852748224, 529830266880, 530802733760, 531770148864, 532732512192, 533689823744, 534642083520,
  535589291520, 536531447744, 537468552192, 538400604864, 539327605760, 540249554880, 541166452224, 542078297792, 542985091584, 543886833600,
  544783523840, 545675162304, 546561748992, 547443283904, 548319767040, 549191198400, 550057577984, 550918905792, 551775181824, 552626406080,
  553472578560, 554313699264, 555149768192, 555980785344, 556806750720, 557627664320, 558443526144, 559254336192, 560060094464, 560860800960,
  561656455680, 562447058624, 563232609792, 564013109184, 564788556800, 565558952640, 566324296704, 567084588992, 567839829504, 568590018240,
  569335155200, 570075240384, 570810273792, 571540255424, 572265185280, 572985063360, 573699889664, 574409664192, 575114386944, 575814057920,
  576508677120, 577198244544, 577882760192, 578562224064, 579236636160, 579905996480, 580570305024, 581229561792, 581883766784, 582532920000,
  583177021440, 583816071104, 584450068992, 585079015104, 585702909440, 586321752000, 586935542784, 587544281792, 588147969024, 588746604480,
  589340188160, 589928720064, 590512200192, 591090628544, 591664005120, 592232329920, 592795602944, 593353824192, 593906993664, 594455111360,
  594998177280, 595536191424, 596069153792, 596597064384, 597119923200, 597637730240, 598150485504, 598658188992, 599160840704, 599658440640,
  600150988800, 600638485184, 601120929792, 601598322624, 602070663680, 602537952960, 603000190464, 603457376192, 603909510144, 604356592320,
  604798622720, 605235601344, 605667528192, 606094403264, 606516226560, 606932998080, 607344717824, 607751385792, 608153001984, 608549566400,
  608941079040, 609327539904, 609708948992, 610085306304, 610456611840, 610822865600, 611184067584, 611540217792, 611891316224, 612237362880,
  612578357760, 612914300864, 613245192192, 613571031744, 613891819520, 614207555520, 614518239744, 614823872192, 615124452864, 615419981760,
  615710458880, 615995884224, 616276257792, 616551579584, 616821849600, 617087067840, 617347234304, 617602348992, 617852411904, 618097423040,
  618337382400, 618572289984, 618802145792, 619026949824, 619246702080, 619461402560, 619671051264, 619875648192, 620075193344, 620269686720,
  620459128320, 620643518144, 620822856192, 620997142464, 621166376960, 621330559680, 621489690624, 621643769792, 621792797184, 621936772800,
  622075696640, 622209568704, 622338388992, 622462157504, 622580874240, 622694539200, 622803152384, 622906713792, 623005223424, 623098681280,
  623187087360, 623270441664, 623348744192, 623421994944, 623490193920, 623553341120, 623611436544, 623664480192, 623712472064, 623755412160,
  623793300480, 623826137024, 623853921792, 623876654784, 623894336000, 623906965440, 623914543104, 623917068992, 623914543104, 623906965440,
  623894336000, 623876654784, 623853921792, 623826137024, 623793300480, 623755412160, 623712472064, 623664480192, 623611436544, 623553341120,
  623490193920, 623421994944, 623348744192, 623270441664, 623187087360, 623098681280, 623005223424, 622906713792, 622803152384, 622694539200,
  622580874240, 622462157504, 622338388992, 622209568704, 622075696640, 621936772800, 621792797184, 621643769792, 621489690624, 621330559680,
  621166376960, 620997142464, 620822856192, 620643518144, 620459128320, 620269686720, 620075193344, 619875648192, 619671051264, 619461402560,
  619246702080, 619026949824, 618802145792, 618572289984, 618337382400, 618097423040, 617852411904, 617602348992, 617347234304, 617087067840,
  616821849600, 616551579584, 616276257792, 615995884224, 615710458880, 615419981760, 615124452864, 614823872192, 614518239744, 614207555520,
  613891819520, 613571031744, 613245192192, 612914300864, 612578357760, 612237362880, 611891316224, 611540217792, 611184067584, 610822865600,
  610456611840, 610085306304, 609708948992, 609327539904, 608941079040, 608549566400, 608153001984, 607751385792, 607344717824, 606932998080,
  606516226560, 606094403264, 605667528192, 605235601344, 604798622720, 604356592320, 603909510144, 603457376192, 603000190464, 602537952960,
  602070663680, 601598322624, 601120929792, 600638485184, 600150988800, 599658440640, 599160840704, 598658188992, 598150485504, 597637730240,
  597119923200, 596597064384, 596069153792, 595536191424, 594998177280, 594455111360, 593906993664, 593353824192, 592795602944, 592232329920,
  591664005120, 591090628544, 590512200192, 589928720064, 589340188160, 588746604480, 588147969024, 587544281792, 586935542784, 586321752000,
  585702909440, 585079015104, 584450068992, 583816071104, 583177021440, 582532920000, 581883766784, 581229561792, 580570305024, 579905996480,
  579236636160, 578562224064, 577882760192, 577198244544, 576508677120, 575814057920, 575114386944, 574409664192, 573699889664, 572985063360,
  572265185280, 571540255424, 570810273792, 570075240384, 569335155200, 568590018240, 567839829504, 567084588992, 566324296704, 565558952640,
  564788556800, 564013109184, 563232609792, 562447058624, 561656455680, 560860800960, 560060094464, 559254336192, 558443526144, 557627664320,
  556806750720, 555980785344, 555149768192, 554313699264, 553472578560, 552626406080, 551775181824, 550918905792, 550057577984, 549191198400,
  548319767040, 547443283904, 546561748992, 545675162304, 544783523840, 543886833600, 542985091584, 542078297792, 541166452224, 540249554880,
  539327605760, 538400604864, 537468552192, 536531447744, 535589291520, 534642083520, 533689823744, 532732512192, 531770148864, 530802733760,
  529830266880, 528852748224, 527870177792, 526882555584, 525889881600, 524892155840, 523889378304, 522881548992, 521868667904, 520850735040,
  519827750400, 518799713984, 517766625792, 516728485824, 515685294080, 514637050560, 513583755264, 512525408192, 511462009344, 510393558720,
  509320056320, 508241502144, 507157896192, 506069238464, 504975528960, 503876767680, 502772954624, 501664089792, 500550173184, 499431204800,
  498307184640, 497178112704, 496043988992, 494904813504, 493760586240, 492611307200, 491456976384, 490297593792, 489133159424, 487963673280,
  486789135360, 485609545664, 484424904192, 483235210944, 482040465920, 480840669120, 479635820544, 478425920192, 477210968064, 475990964160,
  474765908480, 473535801024, 472300641792, 471060430784, 469815168000, 468564853440, 467309487104, 466049068992, 464783599104, 463513077440,
  462237504000, 460956878784, 459671201792, 458380473024, 457084692480, 455783860160, 454477976064, 453167040192, 451851052544, 450530013120,
  449203921920, 447872778944, 446536584192, 445195337664, 443849039360, 442497689280, 441141287424, 439779833792, 438413328384, 437041771200,
  435665162240, 434283501504, 432896788992, 431505024704, 430108208640, 428706340800, 427299421184, 425887449792, 424470426624, 423048351680,
  421621224960, 420189046464, 418751816192, 417309534144, 415862200320, 414409814720, 412952377344, 411489888192, 410022347264, 408549754560,
  407072110080, 405589413824, 404101665792, 402608865984, 401111014400, 399608111040, 398100155904, 396587148992, 395069090304, 393545979840,
  392017817600, 390484603584, 388946337792, 387403020224, 385854650880, 384301229760, 382742756864, 381179232192, 379610655744, 378037027520,
  376458347520, 374874615744, 373285832192, 371691996864, 370093109760, 368489170880, 366880180224, 365266137792, 363647043584, 362022897600,
  360393699840, 358759450304, 357120148992, 355475795904, 353826391040, 352171934400, 350512425984, 348847865792, 347178253824, 345503590080,
  343823874560, 342139107264, 340449288192, 338754417344, 337054494720, 335349520320, 333639494144, 331924416192, 330204286464, 328479104960,
  326748871680, 325013586624, 323273249792, 321527861184, 319777420800, 318021928640, 316261384704, 314495788992, 312725141504, 310949442240,
  309168691200, 307382888384, 305592033792, 303796127424, 301995169280, 300189159360, 298378097664, 296561984192, 294740818944, 292914601920,
  291083333120, 289247012544, 287405640192, 285559216064, 283707740160, 281851212480, 279989633024, 278123001792, 276251318784, 274374584000,
  272492797440, 270605959104, 268714068992, 266817127104, 264915133440, 263008088000, 261095990784, 259178841792, 257256641024, 255329388480,
  253397084160, 251459728064, 249517320192, 247569860544, 245617349120, 243659785920, 241697170944, 239729504192, 237756785664, 235779015360,
  233796193280, 231808319424, 229815393792, 227817416384, 225814387200, 223806306240, 221793173504, 219774988992, 217751752704, 215723464640,
  213690124800, 211651733184, 209608289792, 207559794624, 205506247680, 203447648960, 201383998464, 199315296192, 197241542144, 195162736320,
  193078878720, 190989969344, 188896008192, 186796995264, 184692930560, 182583814080, 180469645824, 178350425792, 176226153984, 174096830400,
  171962455040, 169823027904, 167678548992, 165529018304, 163374435840, 161214801600, 159050115584, 156880377792, 154705588224, 152525746880,
  150340853760, 148150908864, 145955912192, 143755863744, 141550763520, 139340611520, 137125407744, 134905152192, 132679844864, 130449485760,
  128214074880, 125973612224, 123728097792, 121477531584, 119221913600, 116961243840, 114695522304, 112424748992, 110148923904, 107868047040,
  105582118400, 103291137984, 100995105792, 98694021824, 96387886080, 94076698560, 91760459264, 89439168192, 87112825344, 84781430720,
  82444984320, 80103486144, 77756936192, 75405334464, 73048680960, 70686975680, 68320218624, 65948409792, 63571549184, 61189636800,
  58802672640, 56410656704, 54013588992, 51611469504, 49204298240, 46792075200, 44374800384, 41952473792, 39525095424, 37092665280,
  34655183360, 32212649664, 29765064192, 27312426944, 24854737920, 22391997120, 19924204544, 17451360192, 14973464064, 12490516160,
  10002516480, 7509465024, 5011361792, 2508206784, 0]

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
[0, 357808274, 714897043, 1071266307, 1426916066, 1781846320, 2136057069, 2489548313, 2842320052, 3194372286,
  3545705015, 3896318239, 4246211958, 4595386172, 4943840881, 5291576085, 5638591784, 5984887978, 6330464667, 6675321851,
  7019459530, 7362877704, 7705576373, 8047555537, 8388815196, 8729355351, 9069176001, 9408277146, 9746658786, 10084320921,
  10421263551, 10757486676, 11092990296, 11427774411, 11761839021, 12095184126, 12427809727, 12759715823, 13090902414, 13421369500,
  13751117081, 14080145157, 14408453728, 14736042794, 15062912355, 15389062411, 15714492962, 16039204008, 16363195549, 16686467585,
  17009020116, 17330853142, 17651966663, 17972360679, 18292035189, 18610990194, 18929225694, 19246741689, 19563538179, 19879615164,
  20194972643, 20509610617, 20823529086, 21136728050, 21449207508, 21760967461, 22072007909, 22382328852, 22691930289, 23000812221,
  23308974647, 23616417568, 23923140984, 24229144894, 24534429299, 24838994198, 25142839592, 25445965480, 25748371863, 26050058740,
  26351026112, 26651273978, 26950802339, 27249611194, 27547700544, 27845070388, 28141720727, 28437651560, 28732862888, 29027354710,
  29321127027, 29614179838, 29906513144, 30198126945, 30489021240, 30779196030, 31068651314, 31357387093, 31645403367, 31932700135,
  32219277398, 32505135156, 32790273409, 33074692156, 33358391398, 33641371135, 33923631367, 34205172094, 34485993316, 34766095033,
  35045477245, 35324139952, 35602083154, 35879306852, 36155811045, 36431595733, 36706660917, 36981006596, 37254632770, 37527539440,
  37799726605, 38071194266, 38341942422, 38611971074, 38881280222, 39149869865, 39417740004, 39684890639, 39951321770, 40217033397,
  40482025519, 40746298137, 41009851251, 41272684861, 41534798967, 41796193569, 42056868667, 42316824261, 42576060351, 42834576937,
  43092374019, 43349451596, 43605809669, 43861448238, 44116367303, 44370566864, 44624046921, 44876807473, 45128848521, 45380170065,
  45630772104, 45880654639, 46129817670, 46378261196, 46625985217, 46872989734, 47119274746, 47364840253, 47609686255, 47853812752,
  48097219744, 48339907231, 48581875213, 48823123690, 49063652661, 49303462127, 49542552087, 49780922542, 50018573491, 50255504934,
  50491716871, 50727209302, 50961982227, 51196035646, 51429369558, 51661983964, 51893878863, 52125054256, 52355510142, 52585246521,
  52814263393, 53042560758, 53270138616, 53496996967, 53723135811, 53948555148, 54173254977, 54397235299, 54620496114, 54843037421,
  55064859221, 55285961513, 55506344298, 55726007575, 55944951345, 56163175607, 56380680362, 56597465609, 56813531349, 57028877581,
  57243504306, 57457411524, 57670599234, 57883067437, 58094816133, 58305845322, 58516155005, 58725745181, 58934615851, 59142767014,
  59350198671, 59556910822, 59762903467, 59968176607, 60172730241, 60376564370, 60579678994, 60782074113, 60983749728, 61184705838,
  61384942444, 61584459547, 61783257146, 61981335242, 62178693835, 62375332925, 62571252513, 62766452599, 62960933183, 63154694265,
  63347735846, 63540057925, 63731660503, 63922543581, 64112707158, 64302151235, 64490875812, 64678880889, 64866166466, 65052732544,
  65238579122, 65423706201, 65608113781, 65791801861, 65974770442, 66157019524, 66338549107, 66519359191, 66699449776, 66878820862,
  67057472448, 67235404535, 67412617123, 67589110211, 67764883799, 67939937887, 68114272475, 68287887563, 68460783150, 68632959236,
  68804415821, 68975152904, 69145170485, 69314468564, 69483047140, 69650906213, 69818045782, 69984465847, 70150166407, 70315147462,
  70479409012, 70642951056, 70805773593, 70967876623, 71129260145, 71289924159, 71449868664, 71609093660, 71767599146, 71925385122,
  72082451587, 72238798541, 72394425983, 72549333912, 72703522328, 72856991230, 73009740618, 73161770491, 73313080849, 73463671692,
  73613543019, 73762694829, 73911127123, 74058839900, 74205833159, 74352106900, 74497661123, 74642495828, 74786611015, 74930006683,
  75072682832, 75214639463, 75355876575, 75496394168, 75636192242, 75775270797, 75913629834, 76051269353, 76188189354, 76324389837,
  76459870803, 76594632252, 76728674184, 76861996600, 76994599501, 77126482887, 77257646759, 77388091118, 77517815965, 77646821300,
  77775107124, 77902673439, 78029520245, 78155647544, 78281055336, 78405743623, 78529712406, 78652961686, 78775491465, 78897301744,
  79018392524, 79138763807, 79258415594, 79377347887, 79495560687, 79613053996, 79729827815, 79845882146, 79961216991, 80075832351,
  80189728227, 80302904621, 80415361535, 80527098970, 80638116927, 80748415408, 80857994414, 80966853946, 81074994005, 81182414593,
  81289115710, 81395097357, 81500359535, 81604902244, 81708725484, 81811829256, 81914213560, 82015878396, 82116823763, 82217049661,
  82316556089, 82415343047, 82513410534, 82610758548, 82707387088, 82803296153, 82898485741, 82992955851, 83086706481, 83179737628,
  83272049291, 83363641467, 83454514153, 83544667348, 83634101048, 83722815251, 83810809954, 83898085153, 83984640846, 84070477030,
  84155593702, 84239990858, 84323668496, 84406626611, 84488865201, 84570384263, 84651183793, 84731263787, 84810624243, 84889265157,
  84967186527, 85044388349, 85120870620, 85196633337, 85271676497, 85346000097, 85419604135, 85492488608, 85564653514, 85636098850,
  85706824614, 85776830805, 85846117420, 85914684458, 85982531918, 86049659798, 86116068097, 86181756815, 86246725951, 86310975504,
  86374505475, 86437315864, 86499406671, 86560777896, 86621429541, 86681361607, 86740574095, 86799067007, 86856840345, 86913894111,
  86970228308, 87025842938, 87080738005, 87134913512, 87188369463, 87241105862, 87293122713, 87344420020, 87394997788, 87444856023,
  87493994729, 87542413912, 87590113578, 87637093733, 87683354383, 87728895535, 87773717195, 87817819371, 87861202069, 87903865297,
  87945809062, 87987033372, 88027538234, 88067323656, 88106389646, 88144736213, 88182363364, 88219271107, 88255459450, 88290928402,
  88325677970, 88359708163, 88393018988, 88425610453, 88457482566, 88488635334, 88519068764, 88548782863, 88577777638, 88606053095,
  88633609239, 88660446076, 88686563611, 88711961849, 88736640793, 88760600446, 88783840811, 88806361889, 88828163681, 88849246187,
  88869609406, 88889253336, 88908177974, 88926383316, 88943869355, 88960636085, 88976683497, 88992011580, 89006620323, 89020509712,
  89033679731, 89046130365, 89057861596, 89068873405, 89079165773, 89088738679, 89097592103, 89105726023, 89113140417, 89119835263,
  89125810539, 89131066222, 89135602290, 89139418720, 89142515491, 89144892580, 89146549966, 89147487627, 89147705543, 89147203694,
  89145982061, 89144040625, 89141379369, 89137998275, 89133897327, 89129076511, 89123535812, 89117275217, 89110294715, 89102594294,
  89094173946, 89085033662, 89075173435, 89064593259, 89053293130, 89041273044, 89028533000, 89015072998, 89000893039, 88985993125,
  88970373261, 88954033452, 88936973705, 88919194029, 88900694434, 88881474932, 88861535536, 88840876260, 88819497121, 88797398136,
  88774579325, 88751040708, 88726782306, 88701804143, 88676106244, 88649688635, 88622551342, 88594694394, 88566117820, 88536821651,
  88506805918, 88476070654, 88444615893, 88412441669, 88379548017, 88345934974, 88311602576, 88276550861, 88240779866, 88204289631,
  88167080194, 88129151595, 88090503874, 88051137070, 88011051223, 87970246373, 87928722560, 87886479824, 87843518204, 87799837738,
  87755438466, 87710320425, 87664483652, 87617928183, 87570654054, 87522661299, 87473949950, 87424520039, 87374371596, 87323504650,
  87271919227, 87219615351, 87166593045, 87112852329, 87058393221, 87003215736, 86947319886, 86890705680, 86833373124, 86775322221,
  86716552970, 86657065366, 86596859400, 86535935058, 86474292323, 86411931172, 86348851577, 86285053506, 86220536919, 86155301772,
  86089348013, 86022675585, 85955284423, 85887174455, 85818345601, 85748797773, 85678530873, 85607544795, 85535839424, 85463414633,
  85390270285, 85316406230, 85241822308, 85166518344, 85090494149, 85013749519, 84936284234, 84858098056, 84779190764, 84699562156,
  84619212048, 84538140272, 84456346674, 84373831118, 84290593489, 84206633681, 84121951603, 84036547179, 83950420346, 83863571057,
  83775999276, 83687704980, 83598688160, 83508948818, 83418486968, 83327302634, 83235395853, 83142766671, 83049415145, 82955341342,
  82860545337, 82765027215, 82668787070, 82571825004, 82474141127, 82375735557, 82276608418, 82176759842, 82076189967, 81974898938,
  81872886905, 81770154025, 81666700458, 81562526370, 81457631931, 81352017315, 81245682700, 81138628268, 81030854209, 80922360724,
  80813148017, 80703216293, 80592565757, 80481196614, 80369109072, 80256303336, 80142779612, 80028538109, 79913579034, 79797902594,
  79681508993, 79564398431, 79446571106, 79328027212, 79208766941, 79088790480, 78968098013, 78846689717, 78724565766, 78601726328,
  78478171564, 78353901632, 78228916681, 78103216857, 77976802299, 77849673138, 77721829497, 77593271489, 77463999219, 77334012781,
  77203312261, 77071897733, 76939769260, 76806926893, 76673370672, 76539100625, 76404116766, 76268419096, 76132007603, 75994882261,
  75857043028, 75718489845, 75579222639, 75439241318, 75298545773, 75157135877, 75015011484, 74872172428, 74728618524, 74584349564,
  74439365319, 74293665537, 74147249943, 74000118237, 73852270093, 73703705160, 73554423057, 73404423376, 73253705680, 73102269500,
  72950114337, 72797239656, 72643644888, 72489329427, 72334292628, 72178533807, 72022052236, 71864847145, 71706917716, 71548263084,
  71388882333, 71228774491, 71067938530, 70906373360, 70744077828, 70581050711, 70417290713, 70252796460, 70087566493, 69921599260,
  69754893111, 69587446284, 69419256898, 69250322935, 69080642227, 68910212429, 68739030986, 68567100021, 68394421703, 68220998079,
  68046831035, 67871922504, 67696274382, 67519889248, 67342768321, 67164913427, 66986326355, 66807008857, 66626962648, 66446189405,
  66264690768, 66082468340, 65899523641, 65715858199, 65531473504, 65346371008, 65160552126, 64974018235, 64786770626, 64598810599,
  64410139418, 64220758306, 64030668449, 63839870944, 63648366899, 63456157383, 63263243426, 63069626019, 62875306111, 62680284614,
  62484562397, 62288140238, 62091018926, 61893199210, 61694681797, 61495467353, 61295556501, 61094950499, 60893651120, 60691658728,
  60488973760, 60285596491, 60081527154, 59876766054, 59671313332, 59465169083, 59258334087, 59050808340, 58842591790, 58633684338,
  58424085834, 58213796081, 58002814832, 57791141919, 57578776992, 57365719648, 57151969430, 56937525966, 56722388691, 56506556982,
  56290030304, 56072807920, 55854889476, 55636274260, 55416961349, 55196949758, 54976238437, 54754826272, 54532712242, 54309895098,
  54086373519, 53862146115, 53637211423, 53411568077, 53185214461, 52958148879, 52730369556, 52501874896, 52272663092, 52042731849,
  51812079199, 51580702988, 51348600792, 51115770405, 50882209174, 50647914740, 50412884190, 50177114796, 49940603629, 49703347623,
  49465343614, 49226588274, 48987078106, 48746809494, 48505778668, 48263981698, 48021414502, 47778072782, 47533952240, 47289048188,
  47043355727, 46796869738, 46549584867, 46301495507, 46052595789, 45802879553, 45552340337, 45300971350, 45048765534, 44795715333,
  44541812772, 44287049424, 44031416360, 43774904099, 43517502553, 43259200954, 42999987804, 42739850685, 42478776190, 42216749770,
  41953755527, 41689775975, 41424791673, 41158780777, 40891718376, 40623574774, 40354955523, 40085868546, 39816300464, 39546232293,
  39275671974, 39004616626, 38733156945, 38461118630, 38188581968, 37915543946, 37642001512, 37367951571, 37093390984, 36818316570,
  36542725102, 36266607405, 35989966067, 35712797720, 35435098946, 35156866278, 34878096197, 34598778940, 34318917080, 34038506936,
  33757544782, 33476026810, 33193942697, 32911295004, 32628079766, 32344292927, 32059930379, 31774987947, 31489461387, 31203346384,
  30916631623, 30629319577, 30341405708, 30052885397, 29763753945, 29474006569, 29183726176, 28892981144, 28601590135, 28309562761,
  28016878743, 27723532581, 27429534062, 27134862098, 26839510895, 26543569570, 26246936931, 25949606797, 25651572892, 25352828779,
  25053367901, 24753183582, 24452286119, 24150651349, 23848272151, 23545141209, 23241269078, 22936630078, 22631216418, 22325038807,
  22018070307, 21710360111, 21401861360, 21092545798, 20782404420, 20471427948, 20159606886, 19846952344, 19533433411, 19219039806,
  18903760987, 18587586075, 18270526380, 17952547889, 17633638746, 17313786762, 16993013678, 16671290345, 16348551380, 16024837332,
  15700121727, 15374367451, 15047600363, 14719760303, 14390882695, 14060893144, 13729812851, 13397613024, 13064272840, 12729776390,
  12394099400, 12057216392, 11719108470, 11379751999, 11039122479, 10697196186, 10353940809, 10009352312, 9663375364, 9315978136,
  8967127070, 8616786432, 8264918027, 7911482075, 7556435022, 7199731441, 6841321995, 6481165236, 6119189302, 5755332393,
  5389527481, 5021701045, 4651772395, 4279653105, 3905244614, 3528441362, 3149112254, 2767116326, 2382291474, 1994448113,
  1603363723, 1208766642, 810325093, 407618609, 0]

private def eVec130 : List Nat :=
[0, 3883654, 7763888, 11640664, 15513947, 19383699, 23249886, 27112470, 30971416, 34826687,
  38678248, 42526062, 46370094, 50210308, 54046668, 57879139, 61707686, 65532271, 69352861, 73169420,
  76981912, 80790303, 84594557, 88394640, 92190515, 95982149, 99769506, 103552552, 107331252, 111105572,
  114875476, 118640931, 122401902, 126158355, 129910255, 133657568, 137400261, 141138299, 144871648, 148600274,
  152324145, 156043225, 159757482, 163466881, 167171390, 170870975, 174565602, 178255239, 181939852, 185619408,
  189293875, 192963219, 196627407, 200286407, 203940187, 207588712, 211231952, 214869873, 218502444, 222129632,
  225751404, 229367729, 232978575, 236583910, 240183702, 243777919, 247366529, 250949502, 254526805, 258098407,
  261664276, 265224383, 268778694, 272327180, 275869809, 279406551, 282937374, 286462248, 289981142, 293494025,
  297000868, 300501640, 303996310, 307484849, 310967226, 314443411, 317913374, 321377086, 324834516, 328285636,
  331730415, 335168824, 338600833, 342026414, 345445536, 348858172, 352264291, 355663866, 359056866, 362443264,
  365823031, 369196138, 372562556, 375922258, 379275214, 382621398, 385960780, 389293333, 392619028, 395937839,
  399249736, 402554694, 405852683, 409143677, 412427648, 415704569, 418974413, 422237152, 425492760, 428741211,
  431982476, 435216530, 438443346, 441662897, 444875157, 448080100, 451277699, 454467929, 457650763, 460826175,
  463994141, 467154633, 470307626, 473453096, 476591016, 479721361, 482844106, 485959226, 489066696, 492166490,
  495258585, 498342955, 501419576, 504488423, 507549471, 510602698, 513648077, 516685586, 519715200, 522736895,
  525750647, 528756434, 531754230, 534744013, 537725759, 540699445, 543665048, 546622544, 549571911, 552513126,
  555446166, 558371007, 561287629, 564196008, 567096121, 569987947, 572871463, 575746648, 578613479, 581471935,
  584321993, 587163632, 589996831, 592821568, 595637821, 598445570, 601244794, 604035471, 606817580, 609591101,
  612356013, 615112295, 617859927, 620598889, 623329160, 626050719, 628763548, 631467625, 634162932, 636849448,
  639527154, 642196030, 644856056, 647507214, 650149484, 652782848, 655407285, 658022778, 660629307, 663226853,
  665815399, 668394925, 670965414, 673526847, 676079206, 678622472, 681156629, 683681658, 686197541, 688704261,
  691201800, 693690142, 696169268, 698639161, 701099805, 703551183, 705993277, 708426071, 710849548, 713263692,
  715668487, 718063916, 720449962, 722826611, 725193845, 727551649, 729900008, 732238905, 734568325, 736888253,
  739198674, 741499571, 743790931, 746072738, 748344977, 750607634, 752860693, 755104141, 757337962, 759562143,
  761776670, 763981527, 766176702, 768362181, 770537949, 772703993, 774860299, 777006854, 779143645, 781270659,
  783387882, 785495301, 787592903, 789680677, 791758608, 793826685, 795884895, 797933226, 799971665, 802000201,
  804018821, 806027514, 808026267, 810015070, 811993910, 813962777, 815921658, 817870542, 819809420, 821738278,
  823657108, 825565897, 827464636, 829353313, 831231918, 833100441, 834958872, 836807201, 838645417, 840473511,
  842291472, 844099292, 845896961, 847684470, 849461808, 851228967, 852985937, 854732711, 856469278, 858195631,
  859911760, 861617656, 863313313, 864998720, 866673870, 868338756, 869993368, 871637699, 873271741, 874895487,
  876508930, 878112060, 879704873, 881287359, 882859512, 884421326, 885972792, 887513906, 889044659, 890565045,
  892075058, 893574692, 895063940, 896542796, 898011255, 899469310, 900916956, 902354187, 903780998, 905197382,
  906603336, 907998853, 909383928, 910758557, 912122735, 913476456, 914819717, 916152513, 917474839, 918786690,
  920088064, 921378955, 922659360, 923929275, 925188696, 926437619, 927676042, 928903959, 930121369, 931328267,
  932524652, 933710519, 934885866, 936050690, 937204989, 938348759, 939481999, 940604706, 941716878, 942818512,
  943909608, 944990162, 946060173, 947119639, 948168559, 949206931, 950234754, 951252027, 952258748, 953254916,
  954240531, 955215591, 956180097, 957134046, 958077439, 959010276, 959932556, 960844278, 961745443, 962636051,
  963516102, 964385596, 965244534, 966092915, 966930741, 967758012, 968574729, 969380893, 970176504, 970961565,
  971736075, 972500037, 973253452, 973996320, 974728645, 975450427, 976161669, 976862372, 977552539, 978232171,
  978901271, 979559841, 980207884, 980845402, 981472398, 982088875, 982694835, 983290282, 983875219, 984449648,
  985013574, 985566999, 986109927, 986642363, 987164308, 987675768, 988176746, 988667247, 989147273, 989616831,
  990075923, 990524555, 990962732, 991390456, 991807735, 992214571, 992610971, 992996939, 993372481, 993737602,
  994092307, 994436602, 994770492, 995093983, 995407081, 995709791, 996002121, 996284075, 996555660, 996816882,
  997067748, 997308264, 997538437, 997758273, 997967779, 998166963, 998355831, 998534390, 998702647, 998860610,
  999008287, 999145684, 999272809, 999389670, 999496274, 999592630, 999678746, 999754629, 999820288, 999875731,
  999920966, 999956002, 999980847, 999995510, 1000000000, 999994325, 999978495, 999952519, 999916404, 999870162,
  999813801, 999747330, 999670759, 999584097, 999487355, 999380542, 999263667, 999136741, 998999773, 998852774,
  998695755, 998528724, 998351693, 998164672, 997967672, 997760703, 997543776, 997316902, 997080091, 996833355,
  996576705, 996310152, 996033706, 995747380, 995451185, 995145132, 994829234, 994503500, 994167945, 993822578,
  993467413, 993102460, 992727734, 992343245, 991949005, 991545029, 991131327, 990707912, 990274798, 989831997,
  989379521, 988917385, 988445600, 987964180, 987473139, 986972489, 986462244, 985942418, 985413024, 984874076,
  984325588, 983767573, 983200046, 982623021, 982036511, 981440532, 980835096, 980220220, 979595917, 978962203,
  978319090, 977666596, 977004734, 976333519, 975652966, 974963091, 974263909, 973555435, 972837685, 972110674,
  971374417, 970628930, 969874229, 969110331, 968337249, 967555002, 966763604, 965963072, 965153423, 964334672,
  963506835, 962669930, 961823973, 960968981, 960104969, 959231956, 958349957, 957458991, 956559073, 955650220,
  954732451, 953805783, 952870231, 951925815, 950972551, 950010457, 949039550, 948059849, 947071370, 946074132,
  945068152, 944053449, 943030040, 941997943, 940957177, 939907760, 938849710, 937783044, 936707783, 935623943,
  934531544, 933430604, 932321142, 931203175, 930076724, 928941807, 927798442, 926646648, 925486445, 924317852,
  923140886, 921955568, 920761917, 919559952, 918349691, 917131155, 915904363, 914669333, 913426086, 912174641,
  910915017, 909647234, 908371312, 907087270, 905795128, 904494906, 903186623, 901870299, 900545954, 899213608,
  897873281, 896524993, 895168763, 893804613, 892432561, 891052628, 889664834, 888269200, 886865745, 885454490,
  884035456, 882608663, 881174133, 879731885, 878281943, 876824326, 875359056, 873886156, 872405645, 870917547,
  869421883, 867918676, 866407946, 864889717, 863364011, 861830851, 860290258, 858742256, 857186867, 855624114,
  854054020, 852476607, 850891900, 849299921, 847700693, 846094240, 844480584, 842859751, 841231761, 839596641,
  837954412, 836305099, 834648726, 832985316, 831314893, 829637481, 827953103, 826261785, 824563549, 822858421,
  821146423, 819427581, 817701918, 815969459, 814230228, 812484248, 810731545, 808972143, 807206066, 805433338,
  803653984, 801868028, 800075495, 798276409, 796470795, 794658676, 792840078, 791015025, 789183541, 787345652,
  785501380, 783650752, 781793791, 779930522, 778060969, 776185157, 774303111, 772414854, 770520412, 768619809,
  766713069, 764800216, 762881276, 760956272, 759025230, 757088172, 755145124, 753196111, 751241155, 749280283,
  747313517, 745340882, 743362403, 741378104, 739388008, 737392141, 735390525, 733383186, 731370147, 729351433,
  727327066, 725297072, 723261475, 721220297, 719173563, 717121297, 715063523, 713000264, 710931544, 708857387,
  706777817, 704692856, 702602528, 700506858, 698405868, 696299582, 694188023, 692071215, 689949181, 687821943,
  685689526, 683551952, 681409245, 679261427, 677108522, 674950552, 672787540, 670619509, 668446482, 666268482,
  664085531, 661897652, 659704867, 657507199, 655304671, 653097304, 650885121, 648668159, 646446456, 644220046,
  641988967, 639753255, 637512945, 635268072, 633018671, 630764779, 628506428, 626243653, 623976489, 621704968,
  619429126, 617148994, 614864605, 612575994, 610283191, 607986230, 605685142, 603379959, 601070712, 598757433,
  596440153, 594118903, 591793712, 589464612, 587131633, 584794804, 582454154, 580109714, 577761513, 575409579,
  573053941, 570694627, 568331667, 565965087, 563594917, 561221182, 558843912, 556463132, 554078871, 551691154,
  549300009, 546905461, 544507537, 542106263, 539701665, 537293768, 534882598, 532468180, 530050538, 527629698,
  525205684, 522778520, 520348232, 517914842, 515478375, 513038854, 510596303, 508150745, 505702204, 503250702,
  500796262, 498338906, 495878658, 493415539, 490949571, 488480777, 486009178, 483534795, 481057650, 478577765,
  476095160, 473609856, 471121874, 468631235, 466137959, 463642066, 461143577, 458642512, 456138889, 453632730,
  451124053, 448612878, 446099224, 443583110, 441064555, 438543578, 436020197, 433494431, 430966299, 428435818,
  425903007, 423367883, 420830464, 418290769, 415748813, 413204616, 410658194, 408109563, 405558742, 403005748,
  400450595, 397893302, 395333885, 392772360, 390208744, 387643052, 385075300, 382505504, 379933681, 377359845,
  374784012, 372206198, 369626417, 367044685, 364461017, 361875427, 359287931, 356698544, 354107278, 351514150,
  348919174, 346322363, 343723732, 341123294, 338521065, 335917057, 333313049, 330709041, 328105033, 325501025,
  322897017, 320293009, 317689001, 315084993, 312480985, 309876977, 307272969, 304668961, 302064953, 299460945,
  296856937, 294252929, 291648921, 289044913, 286440905, 283836897, 281232889, 278628881, 276024873, 273420865,
  270816857, 268212849, 265608841, 263004833, 260400825, 257796817, 255192809, 252588801, 249984793, 247380785,
  244776777, 242172769, 239568761, 236964753, 234360745, 231756737, 229152729, 226548721, 223944713, 221340705,
  218736697, 216132689, 213528681, 210924673, 208320665, 205716657, 203112649, 200508641, 197904633, 195300625,
  192696617, 190092609, 187488601, 184884593, 182280585, 179676577, 177072569, 174468561, 171864553, 169260545,
  166656537, 164052529, 161448521, 158844513, 156240505, 153636497, 151032489, 148428481, 145824473, 143220465,
  140616457, 138012449, 135408441, 132804433, 130200425, 127596417, 124992409, 122388401, 119784393, 117180385,
  114576377, 111972369, 109368361, 106764353, 104160345, 101556337, 98952329, 96348321, 93744313, 91140305,
  88536297, 85932289, 83328281, 80724273, 78120265, 75516257, 72912249, 70308241, 67704233, 65100225,
  62496216, 59892207, 57288198, 54684189, 52080180, 49476171, 46872162, 44268153, 41664144, 39060135,
  36456126, 33852117, 31248108, 28644099, 26040090, 23436081, 20832072, 18228063, 15624054, 13020045,
  10416036, 7812027, 5208018, 2604009, 0]

private def u130 : List Nat :=
[0, 357808275, 714897044, 1071266308, 1426916067, 1781846321, 2136057070, 2489548314, 2842320053, 3194372287,
  3545705016, 3896318240, 4246211959, 4595386173, 4943840882, 5291576086, 5638591785, 5984887979, 6330464668, 6675321852,
  7019459531, 7362877705, 7705576374, 8047555538, 8388815197, 8729355352, 9069176002, 9408277147, 9746658787, 10084320922,
  10421263553, 10757486678, 11092990298, 11427774413, 11761839023, 12095184128, 12427809729, 12759715825, 13090902416, 13421369502,
  13751117083, 14080145159, 14408453730, 14736042796, 15062912357, 15389062413, 15714492964, 16039204010, 16363195551, 16686467587,
  17009020118, 17330853144, 17651966665, 17972360681, 18292035191, 18610990196, 18929225696, 19246741691, 19563538181, 19879615166,
  20194972646, 20509610620, 20823529089, 21136728053, 21449207511, 21760967464, 22072007912, 22382328855, 22691930292, 23000812224,
  23308974650, 23616417571, 23923140987, 24229144897, 24534429302, 24838994201, 25142839595, 25445965483, 25748371866, 26050058743,
  26351026115, 26651273981, 26950802342, 27249611197, 27547700547, 27845070391, 28141720730, 28437651563, 28732862891, 29027354713,
  29321127030, 29614179842, 29906513148, 30198126949, 30489021244, 30779196034, 31068651318, 31357387097, 31645403371, 31932700139,
  32219277402, 32505135160, 32790273413, 33074692160, 33358391402, 33641371139, 33923631371, 34205172098, 34485993320, 34766095037,
  35045477249, 35324139956, 35602083158, 35879306856, 36155811049, 36431595737, 36706660921, 36981006600, 37254632774, 37527539444,
  37799726609, 38071194270, 38341942426, 38611971078, 38881280227, 39149869870, 39417740009, 39684890644, 39951321775, 40217033402,
  40482025524, 40746298142, 41009851256, 41272684866, 41534798972, 41796193574, 42056868672, 42316824266, 42576060356, 42834576942,
  43092374024, 43349451601, 43605809674, 43861448243, 44116367308, 44370566869, 44624046926, 44876807478, 45128848526, 45380170070,
  45630772109, 45880654644, 46129817675, 46378261201, 46625985222, 46872989739, 47119274751, 47364840258, 47609686260, 47853812757,
  48097219749, 48339907237, 48581875219, 48823123696, 49063652667, 49303462133, 49542552093, 49780922548, 50018573497, 50255504940,
  50491716877, 50727209308, 50961982233, 51196035652, 51429369564, 51661983970, 51893878869, 52125054262, 52355510148, 52585246527,
  52814263399, 53042560764, 53270138622, 53496996973, 53723135817, 53948555154, 54173254983, 54397235305, 54620496120, 54843037427,
  55064859227, 55285961519, 55506344304, 55726007581, 55944951351, 56163175613, 56380680368, 56597465615, 56813531355, 57028877587,
  57243504312, 57457411531, 57670599241, 57883067444, 58094816140, 58305845329, 58516155012, 58725745188, 58934615858, 59142767021,
  59350198678, 59556910829, 59762903474, 59968176614, 60172730248, 60376564377, 60579679001, 60782074120, 60983749735, 61184705845,
  61384942451, 61584459554, 61783257153, 61981335249, 62178693842, 62375332932, 62571252520, 62766452606, 62960933190, 63154694272,
  63347735853, 63540057932, 63731660510, 63922543588, 64112707165, 64302151242, 64490875819, 64678880896, 64866166473, 65052732551,
  65238579129, 65423706208, 65608113788, 65791801868, 65974770449, 66157019531, 66338549114, 66519359198, 66699449784, 66878820870,
  67057472456, 67235404543, 67412617131, 67589110219, 67764883807, 67939937895, 68114272483, 68287887571, 68460783158, 68632959244,
  68804415829, 68975152912, 69145170493, 69314468572, 69483047148, 69650906221, 69818045790, 69984465855, 70150166415, 70315147470,
  70479409020, 70642951064, 70805773601, 70967876631, 71129260153, 71289924167, 71449868672, 71609093668, 71767599154, 71925385130,
  72082451595, 72238798549, 72394425991, 72549333920, 72703522336, 72856991238, 73009740626, 73161770499, 73313080857, 73463671700,
  73613543027, 73762694837, 73911127131, 74058839908, 74205833167, 74352106908, 74497661131, 74642495836, 74786611023, 74930006691,
  75072682840, 75214639471, 75355876583, 75496394176, 75636192250, 75775270805, 75913629842, 76051269361, 76188189363, 76324389846,
  76459870812, 76594632261, 76728674193, 76861996609, 76994599510, 77126482896, 77257646768, 77388091127, 77517815974, 77646821309,
  77775107133, 77902673448, 78029520254, 78155647553, 78281055345, 78405743632, 78529712415, 78652961695, 78775491474, 78897301753,
  79018392533, 79138763816, 79258415603, 79377347896, 79495560696, 79613054005, 79729827824, 79845882155, 79961217000, 80075832360,
  80189728236, 80302904630, 80415361544, 80527098979, 80638116936, 80748415417, 80857994423, 80966853955, 81074994014, 81182414602,
  81289115719, 81395097366, 81500359544, 81604902253, 81708725493, 81811829265, 81914213569, 82015878405, 82116823772, 82217049670,
  82316556098, 82415343056, 82513410543, 82610758557, 82707387097, 82803296162, 82898485750, 82992955860, 83086706490, 83179737637,
  83272049300, 83363641476, 83454514162, 83544667357, 83634101057, 83722815260, 83810809963, 83898085162, 83984640855, 84070477039,
  84155593711, 84239990867, 84323668505, 84406626620, 84488865210, 84570384272, 84651183802, 84731263796, 84810624252, 84889265166,
  84967186536, 85044388358, 85120870629, 85196633346, 85271676506, 85346000106, 85419604144, 85492488617, 85564653523, 85636098859,
  85706824623, 85776830814, 85846117429, 85914684467, 85982531927, 86049659807, 86116068106, 86181756824, 86246725960, 86310975513,
  86374505484, 86437315873, 86499406680, 86560777905, 86621429550, 86681361616, 86740574104, 86799067016, 86856840354, 86913894120,
  86970228317, 87025842947, 87080738014, 87134913521, 87188369472, 87241105871, 87293122722, 87344420029, 87394997797, 87444856032,
  87493994738, 87542413921, 87590113587, 87637093742, 87683354392, 87728895544, 87773717204, 87817819380, 87861202078, 87903865306,
  87945809071, 87987033381, 88027538243, 88067323665, 88106389655, 88144736222, 88182363373, 88219271116, 88255459459, 88290928411,
  88325677979, 88359708172, 88393018997, 88425610462, 88457482575, 88488635343, 88519068773, 88548782872, 88577777647, 88606053104,
  88633609248, 88660446085, 88686563620, 88711961858, 88736640802, 88760600455, 88783840820, 88806361898, 88828163690, 88849246196,
  88869609415, 88889253345, 88908177983, 88926383325, 88943869364, 88960636094, 88976683506, 88992011589, 89006620332, 89020509721,
  89033679740, 89046130374, 89057861605, 89068873414, 89079165782, 89088738688, 89097592112, 89105726032, 89113140426, 89119835272,
  89125810548, 89131066231, 89135602299, 89139418729, 89142515500, 89144892589, 89146549975, 89147487636, 89147705552, 89147203703,
  89145982070, 89144040634, 89141379378, 89137998284, 89133897336, 89129076520, 89123535821, 89117275226, 89110294724, 89102594303,
  89094173955, 89085033671, 89075173444, 89064593268, 89053293139, 89041273053, 89028533009, 89015073007, 89000893048, 88985993134,
  88970373270, 88954033461, 88936973714, 88919194038, 88900694443, 88881474941, 88861535545, 88840876269, 88819497130, 88797398145,
  88774579334, 88751040717, 88726782315, 88701804152, 88676106253, 88649688644, 88622551351, 88594694403, 88566117829, 88536821660,
  88506805927, 88476070663, 88444615902, 88412441678, 88379548026, 88345934983, 88311602585, 88276550870, 88240779875, 88204289640,
  88167080203, 88129151604, 88090503883, 88051137079, 88011051232, 87970246382, 87928722569, 87886479833, 87843518213, 87799837747,
  87755438475, 87710320434, 87664483661, 87617928192, 87570654063, 87522661308, 87473949959, 87424520048, 87374371605, 87323504659,
  87271919236, 87219615360, 87166593054, 87112852338, 87058393230, 87003215745, 86947319895, 86890705689, 86833373133, 86775322230,
  86716552979, 86657065375, 86596859409, 86535935067, 86474292332, 86411931181, 86348851586, 86285053515, 86220536928, 86155301781,
  86089348022, 86022675594, 85955284432, 85887174464, 85818345610, 85748797782, 85678530882, 85607544804, 85535839433, 85463414642,
  85390270294, 85316406239, 85241822317, 85166518353, 85090494158, 85013749528, 84936284243, 84858098064, 84779190772, 84699562164,
  84619212056, 84538140280, 84456346682, 84373831126, 84290593497, 84206633689, 84121951611, 84036547187, 83950420354, 83863571065,
  83775999284, 83687704988, 83598688168, 83508948826, 83418486976, 83327302642, 83235395861, 83142766679, 83049415153, 82955341350,
  82860545345, 82765027223, 82668787078, 82571825012, 82474141135, 82375735565, 82276608426, 82176759850, 82076189975, 81974898946,
  81872886913, 81770154033, 81666700466, 81562526378, 81457631939, 81352017323, 81245682708, 81138628276, 81030854217, 80922360732,
  80813148025, 80703216301, 80592565765, 80481196622, 80369109080, 80256303344, 80142779620, 80028538117, 79913579042, 79797902602,
  79681509001, 79564398439, 79446571114, 79328027220, 79208766949, 79088790488, 78968098021, 78846689725, 78724565774, 78601726336,
  78478171572, 78353901640, 78228916689, 78103216865, 77976802307, 77849673145, 77721829504, 77593271496, 77463999226, 77334012788,
  77203312268, 77071897740, 76939769267, 76806926900, 76673370679, 76539100632, 76404116773, 76268419103, 76132007610, 75994882268,
  75857043035, 75718489852, 75579222646, 75439241325, 75298545780, 75157135884, 75015011491, 74872172435, 74728618531, 74584349571,
  74439365326, 74293665544, 74147249950, 74000118244, 73852270100, 73703705167, 73554423064, 73404423383, 73253705687, 73102269507,
  72950114344, 72797239663, 72643644895, 72489329434, 72334292635, 72178533814, 72022052243, 71864847152, 71706917723, 71548263091,
  71388882340, 71228774498, 71067938537, 70906373367, 70744077835, 70581050718, 70417290720, 70252796467, 70087566500, 69921599266,
  69754893117, 69587446290, 69419256904, 69250322941, 69080642233, 68910212435, 68739030992, 68567100027, 68394421709, 68220998085,
  68046831041, 67871922510, 67696274388, 67519889254, 67342768327, 67164913433, 66986326361, 66807008863, 66626962654, 66446189411,
  66264690774, 66082468346, 65899523647, 65715858205, 65531473510, 65346371014, 65160552132, 64974018241, 64786770632, 64598810605,
  64410139424, 64220758312, 64030668455, 63839870950, 63648366905, 63456157389, 63263243432, 63069626025, 62875306117, 62680284620,
  62484562403, 62288140244, 62091018932, 61893199216, 61694681803, 61495467359, 61295556507, 61094950505, 60893651125, 60691658733,
  60488973765, 60285596496, 60081527159, 59876766059, 59671313337, 59465169088, 59258334092, 59050808345, 58842591795, 58633684343,
  58424085839, 58213796086, 58002814837, 57791141924, 57578776997, 57365719653, 57151969435, 56937525971, 56722388696, 56506556987,
  56290030309, 56072807925, 55854889481, 55636274265, 55416961354, 55196949763, 54976238442, 54754826277, 54532712247, 54309895103,
  54086373524, 53862146120, 53637211428, 53411568082, 53185214466, 52958148884, 52730369561, 52501874901, 52272663097, 52042731854,
  51812079204, 51580702993, 51348600797, 51115770409, 50882209178, 50647914744, 50412884194, 50177114800, 49940603633, 49703347627,
  49465343618, 49226588278, 48987078110, 48746809498, 48505778672, 48263981702, 48021414506, 47778072786, 47533952244, 47289048192,
  47043355731, 46796869742, 46549584871, 46301495511, 46052595793, 45802879557, 45552340341, 45300971354, 45048765538, 44795715337,
  44541812776, 44287049428, 44031416364, 43774904103, 43517502557, 43259200958, 42999987808, 42739850689, 42478776194, 42216749774,
  41953755531, 41689775979, 41424791677, 41158780781, 40891718380, 40623574778, 40354955526, 40085868549, 39816300467, 39546232296,
  39275671977, 39004616629, 38733156948, 38461118633, 38188581971, 37915543949, 37642001515, 37367951574, 37093390987, 36818316573,
  36542725105, 36266607408, 35989966070, 35712797723, 35435098949, 35156866281, 34878096200, 34598778943, 34318917083, 34038506939,
  33757544785, 33476026813, 33193942700, 32911295007, 32628079769, 32344292930, 32059930382, 31774987950, 31489461390, 31203346387,
  30916631626, 30629319580, 30341405711, 30052885400, 29763753948, 29474006572, 29183726179, 28892981147, 28601590138, 28309562763,
  28016878745, 27723532583, 27429534064, 27134862100, 26839510897, 26543569572, 26246936933, 25949606799, 25651572894, 25352828781,
  25053367903, 24753183584, 24452286121, 24150651351, 23848272153, 23545141211, 23241269080, 22936630080, 22631216420, 22325038809,
  22018070309, 21710360113, 21401861362, 21092545800, 20782404422, 20471427950, 20159606888, 19846952346, 19533433413, 19219039808,
  18903760989, 18587586077, 18270526382, 17952547891, 17633638748, 17313786764, 16993013680, 16671290347, 16348551382, 16024837334,
  15700121729, 15374367453, 15047600364, 14719760304, 14390882696, 14060893145, 13729812852, 13397613025, 13064272841, 12729776391,
  12394099401, 12057216393, 11719108471, 11379752000, 11039122480, 10697196187, 10353940810, 10009352313, 9663375365, 9315978137,
  8967127071, 8616786433, 8264918028, 7911482076, 7556435023, 7199731442, 6841321996, 6481165237, 6119189303, 5755332394,
  5389527482, 5021701046, 4651772396, 4279653106, 3905244615, 3528441363, 3149112255, 2767116327, 2382291475, 1994448114,
  1603363724, 1208766643, 810325094, 407618610, 0]

private def c169_out : List Nat :=
[0, 336259046, 671882157, 1006869051, 1341219447, 1674933064, 2008009622, 2340448841, 2672250443, 3003414150,
  3333939685, 3663826771, 3993075132, 4321684493, 4649654580, 4976985119, 5303675836, 5629726460, 5955136718, 6279906340,
  6604035055, 6927522594, 7250368688, 7572573068, 7894135467, 8215055618, 8535333255, 8854968112, 9173959925, 9492308429,
  9810013361, 10127074459, 10443491460, 10759264103, 11074392127, 11388875272, 11702713279, 12015905889, 12328452844, 12640353887,
  12951608762, 13262217212, 13572178983, 13881493820, 14190161469, 14498181677, 14805554191, 15112278760, 15418355132, 15723783057,
  16028562285, 16332692568, 16636173657, 16939005304, 17241187262, 17542719285, 17843601127, 18143832543, 18443413289, 18742343121,
  19040621796, 19338249072, 19635224707, 19931548460, 20227220091, 20522239361, 20816606030, 21110319860, 21403380614, 21695788055,
  21987541946, 22278642052, 22569088138, 22858879970, 23148017314, 23436499937, 23724327607, 24011500093, 24298017163, 24583878588,
  24869084137, 25153633582, 25437526695, 25720763248, 26003343014, 26285265767, 26566531281, 26847139332, 27127089695, 27406382146,
  27685016462, 27962992422, 28240309803, 28516968385, 28792967947, 29068308269, 29342989133, 29617010320, 29890371612, 30163072792,
  30435113644, 30706493952, 30977213501, 31247272076, 31516669463, 31785405449, 32053479822, 32320892370, 32587642881, 32853731145,
  33119156951, 33383920090, 33648020354, 33911457534, 34174231422, 34436341812, 34697788498, 34958571273, 35218689933, 35478144273,
  35736934090, 35995059180, 36252519341, 36509314371, 36765444068, 37020908232, 37275706662, 37529839159, 37783305524, 38036105559,
  38288239066, 38539705848, 38790505708, 39040638450, 39290103879, 39538901801, 39787032021, 40034494345, 40281288581, 40527414536,
  40772872019, 41017660838, 41261780803, 41505231724, 41748013411, 41990125676, 42231568330, 42472341185, 42712444055, 42951876753,
  43190639093, 43428730889, 43666151957, 43902902113, 44138981173, 44374388954, 44609125273, 44843189949, 45076582801, 45309303647,
  45541352308, 45772728604, 46003432355, 46233463384, 46462821513, 46691506564, 46919518360, 47146856726, 47373521486, 47599512465,
  47824829488, 48049472382, 48273440973, 48496735089, 48719354557, 48941299206, 49162568865, 49383163363, 49603082531, 49822326199,
  50040894199, 50258786362, 50476002521, 50692542509, 50908406160, 51123593307, 51338103785, 51551937430, 51765094077, 51977573563,
  52189375724, 52400500398, 52610947424, 52820716639, 53029807883, 53238220996, 53445955818, 53653012190, 53859389954, 54065088951,
  54270109024, 54474450016, 54678111771, 54881094133, 55083396947, 55285020058, 55485963312, 55686226556, 55885809636, 56084712400,
  56282934696, 56480476372, 56677337278, 56873517263, 57069016178, 57263833873, 57457970199, 57651425008, 57844198153, 58036289486,
  58227698861, 58418426131, 58608471151, 58797833775, 58986513859, 59174511259, 59361825831, 59548457431, 59734405917, 59919671147,
  60104252978, 60288151270, 60471365881, 60653896671, 60835743500, 61016906228, 61197384716, 61377178825, 61556288417, 61734713353,
  61912453497, 62089508710, 62265878857, 62441563801, 62616563405, 62790877535, 62964506055, 63137448830, 63309705726, 63481276609,
  63652161345, 63822359801, 63991871844, 64160697342, 64328836162, 64496288173, 64663053244, 64829131244, 64994522042, 65159225509,
  65323241515, 65486569930, 65649210626, 65811163474, 65972428347, 66133005117, 66292893656, 66452093839, 66610605538, 66768428628,
  66925562984, 67082008481, 67237764994, 67392832399, 67547210573, 67700899392, 67853898734, 68006208477, 68157828498, 68308758677,
  68458998893, 68608549026, 68757408955, 68905578562, 69053057728, 69199846334, 69345944263, 69491351397, 69636067619, 69780092814,
  69923426865, 70066069657, 70208021076, 70349281007, 70489849337, 70629725952, 70768910740, 70907403589, 71045204387, 71182313023,
  71318729386, 71454453367, 71589484856, 71723823745, 71857469925, 71990423288, 72122683727, 72254251135, 72385125405, 72515306433,
  72644794113, 72773588340, 72901689010, 73029096020, 73155809267, 73281828648, 73407154061, 73531785404, 73655722577, 73778965479,
  73901514010, 74023368070, 74144527560, 74264992382, 74384762437, 74503837628, 74622217857, 74739903028, 74856893044, 74973187810,
  75088787229, 75203691207, 75317899649, 75431412460, 75544229546, 75656350814, 75767776170, 75878505521, 75988538774, 76097875836,
  76206516616, 76314461021, 76421708959, 76528260339, 76634115069, 76739273058, 76843734215, 76947498448, 77050565667, 77152935780,
  77254608696, 77355584325, 77455862575, 77555443355, 77654326573, 77752512139, 77849999960, 77946789944, 78042881999, 78138276032,
  78232971950, 78326969660, 78420269067, 78512870077, 78604772595, 78695976527, 78786481777, 78876288250, 78965395851, 79053804484,
  79141514054, 79228524465, 79314835623, 79400447433, 79485359800, 79569572630, 79653085828, 79735899301, 79818012955, 79899426698,
  79980140437, 80060154080, 80139467535, 80218080712, 80295993521, 80373205871, 80449717674, 80525528842, 80600639287, 80675048922,
  80748757661, 80821765419, 80894072112, 80965677656, 81036581968, 81106784966, 81176286569, 81245086697, 81313185270, 81380582210,
  81447277440, 81513270884, 81578562465, 81643152110, 81707039744, 81770225296, 81832708693, 81894489865, 81955568743, 82015945258,
  82075619343, 82134590931, 82192859957, 82250426356, 82307290065, 82363451021, 82418909162, 82473664428, 82527716759, 82581066096,
  82633712382, 82685655559, 82736895571, 82787432362, 82837265878, 82886396065, 82934822870, 82982546241, 83029566126, 83075882475,
  83121495237, 83166404362, 83210609802, 83254111507, 83296909430, 83339003524, 83380393741, 83421080035, 83461062360, 83500340669,
  83538914917, 83576785058, 83613951047, 83650412839, 83686170388, 83721223649, 83755572577, 83789217127, 83822157253, 83854392910,
  83885924051, 83916750630, 83946872600, 83976289914, 84005002524, 84033010381, 84060313435, 84086911636, 84112804934, 84137993275,
  84162476607, 84186254875, 84209328023, 84231695994, 84253358730, 84274316169, 84294568250, 84314114908, 84332956078, 84351091691,
  84368521677, 84385245963, 84401264473, 84416577129, 84431183850, 84445084551, 84458279145, 84470767540, 84482549642, 84493625351,
  84503994565, 84513657176, 84522613071, 84530862133, 84538404240, 84545239263, 84551367067, 84556787510, 84561500444, 84565505712,
  84568803150, 84571392606, 84573273943, 84574447040, 84574911789, 84574668093, 84573715867, 84572055039, 84569685547, 84566607341,
  84562820382, 84558324641, 84553120101, 84547206755, 84540584607, 84533253670, 84525213967, 84516465531, 84507008405, 84496842640,
  84485968297, 84474385446, 84462094166, 84449094543, 84435386673, 84420970662, 84405846622, 84390014674, 84373474947, 84356227576,
  84338272704, 84319610482, 84300241067, 84280164622, 84259381318, 84237891332, 84215694846, 84192792050, 84169183139, 84144868314,
  84119847782, 84094121755, 84067690450, 84040554091, 84012712904, 83984167121, 83954916982, 83924962728, 83894304604, 83862942861,
  83830877752, 83798109534, 83764638469, 83730464822, 83695588861, 83660010856, 83623731083, 83586749818, 83549067341, 83510683934,
  83471599882, 83431815471, 83391330990, 83350146730, 83308262983, 83265680044, 83222398207, 83178417768, 83133739025, 83088362277,
  83042287822, 82995515960, 82948046991, 82899881216, 82851018934, 82801460446, 82751206051, 82700256049, 82648610739, 82596270419,
  82543235389, 82489505953, 82435082415, 82379965075, 82324154233, 82267650185, 82210453225, 82152563645, 82093981733, 82034707779,
  81974742067, 81914084880, 81852736495, 81790697186, 81727967223, 81664546872, 81600436394, 81535636046, 81470146080, 81403966743,
  81337098276, 81269540916, 81201294894, 81132360434, 81062737755, 80992427072, 80921428593, 80849742519, 80777369045, 80704308357,
  80630560633, 80556126046, 80481004759, 80405196926, 80328702694, 80251522199, 80173655570, 80095102925, 80015864373, 79935940012,
  79855329931, 79774034208, 79692052910, 79609386091, 79526033795, 79441996053, 79357272883, 79271864289, 79185770264, 79098990785,
  79011525816, 78923375306, 78834539187, 78745017378, 78654809779, 78563916275, 78472336732, 78380070998, 78287118903, 78193480257,
  78099154850, 78004142452, 77908442810, 77812055649, 77714980671, 77617217552, 77518765944, 77419625471, 77319795729, 77219276285,
  77118066676, 77016166407, 76913574950, 76810291740, 76706316176, 76601647616, 76496285377, 76390228732, 76283476906, 76176029073,
  76067884354, 75959041809, 75849500436, 75739259163, 75628316842, 75516672238, 75404324021, 75291270752, 75177510857, 75063046213,
  74947879039, 74832011702, 74715445997, 74598183697, 74480226529, 74361576224, 74242234491, 74122203019, 74001483475, 73880077479,
  73757986656, 73635212610, 73511756923, 73387621157, 73262806824, 73137315390, 73011148353, 72884307245, 72756793466, 72628608367,
  72499753390, 72370229927, 72240039377, 72109183259, 71977662872, 71845479463, 71712634289, 71579128641, 71444963733, 71310140754,
  71174660875, 71038525242, 70901734982, 70764291229, 70626195095, 70487447641, 70348049904, 70208002932, 70067307751, 69925965426,
  69783976937, 69641343147, 69498064960, 69354143258, 69209579454, 69064373922, 68918527507, 68772041034, 68624915303, 68477151091,
  68328749152, 68179710218, 68030034996, 67879724135, 67728778295, 67577198113, 67424984202, 67272137150, 67118657521, 66964545818,
  66809802556, 66654428226, 66498423293, 66341788197, 66184523314, 66026629034, 65868105720, 65708953710, 65549173314, 65388764817,
  65227728477, 65066064524, 64903773120, 64740854441, 64577308634, 64413135820, 64248336089, 64082909504, 63916856617, 63750178382,
  63582874673, 63414945424, 63246390447, 63077209524, 62907402495, 62736969078, 62565908956, 62394222343, 62221908852, 62048968062,
  61875399517, 61701202725, 61526377160, 61350922258, 61174837520, 60998122306, 60820775938, 60642797699, 60464186939, 60284942859,
  60105064618, 59924551445, 59743402413, 59561616892, 59379193979, 59196132607, 59012431664, 58828089988, 58643106369, 58457479669,
  58271208574, 58084291717, 57896727676, 57708514974, 57519652209, 57330137786, 57139970049, 56949147280, 56757667900, 56565530165,
  56372731956, 56179271406, 55985146502, 55790355023, 55594894915, 55398763779, 55201959440, 55004479296, 54806320885, 54607481589,
  54407958683, 54207749362, 54006850696, 53805259620, 53602972975, 53399987481, 53196299733, 52991906204, 52786803197, 52580987013,
  52374453647, 52167198928, 51959218513, 51750507870, 51541062270, 51330876774, 51119946215, 50908265187, 50695828024, 50482628846,
  50268661383, 50053919035, 49838394844, 49622081456, 49404971083, 49187055456, 48968325772, 48748772652, 48528385995, 48307154920,
  48085067649, 47862111345, 47638271921, 47413533754, 47187879329, 46961288704, 46733737845, 46505797445, 46277527342, 46048954783,
  45819985347, 45590617231, 45360844346, 45130669117, 44900089685, 44669104170, 44437710671, 44205902881, 43973683251, 43741049821,
  43508000608, 43274533611, 43040642285, 42806319999, 42571573797, 42336410805, 42100810411, 41864765757, 41628293391, 41391386420,
  41154047384, 40916297973, 40678102411, 40439453554, 40200353893, 39960810857, 39720812240, 39480355612, 39239438504, 38998058439,
  38756212898, 38513904434, 38271130499, 38027883339, 37784160298, 37539963964, 37295291648, 37050151270, 36804529449, 36558407197,
  36311792454, 36064682336, 35817167535, 35569073748, 35320481258, 35071387051, 34821788070, 34571681218, 34321063353, 34069931290,
  33818281799, 33566105703, 33313405585, 33060178074, 32806419749, 32552127140, 32297296723, 32041918733, 31785995738, 31529524053,
  31272499949, 31014919614, 30756772721, 30498061826, 30238782960, 29978932064, 29718505025, 29457497663, 29195905731, 28933724907,
  28670943873, 28407565097, 28143584036, 27878996066, 27613796482, 27347980498, 27081631014, 26814816403, 26547355320, 26279257372,
  26010502275, 25741084522, 25471013894, 25200269297, 24928844931, 24656829906, 24384123023, 24110718094, 23836608835, 23561788803,
  23286251433, 23009990041, 22733014916, 22455301888, 22176843827, 21897633408, 21617681177, 21336961444, 21055466410, 20773206774,
  20490155588, 20206362034, 19921779243, 19636378948, 19350152133, 19063089508, 18775181564, 18486439400, 18196832090, 17906349340,
  17614980595, 17322714961, 17029563734, 16735492884, 16440490539, 16144544494, 15847676473, 15549857307, 15251021595, 14951209865,
  14650395623, 14348541734, 14045674033, 13741732337, 13436752045, 13130658735, 12823473581, 12515167762, 12205720425, 11895115628,
  11583329063, 11270335217, 10956115154, 10640645199, 10323900809, 10005858214, 9686485053, 9365777237, 9043679378, 8720159586,
  8395184237, 8068717525, 7740721178, 7411155331, 7079976336, 6747138665, 6412592866, 6076297367, 5738180165, 5398179302,
  5056227571, 4712251246, 4366169401, 4017893335, 3667324162, 3314355930, 2958857067, 2600686012, 2239679894, 1875648105,
  1508366691, 1137561844, 762898203, 383948140, 0]

private def c170_m0 : List Nat :=
[0, 302856695, 605110086, 906760121, 1207806749, 1508249918, 1808089578, 2107325677, 2405958165, 2703986991,
  3001412104, 3298233454, 3594450990, 3890064662, 4185074420, 4479480214, 4773281994, 5066479710, 5359073313, 5651062753,
  5942447981, 6233228947, 6523405602, 6812977897, 7101945784, 7390309213, 7678068136, 7965222504, 8251772269, 8537717382,
  8823057796, 9107793462, 9391924332, 9675450359, 9958371495, 10240687692, 10522398903, 10803505081, 11084006178, 11363902148,
  11643192944, 11921878518, 12199958825, 12477433818, 12754303450, 13030567675, 13306226447, 13581279720, 13855727449, 14129569587,
  14402806090, 14675436911, 14947462006, 15218881329, 15489694836, 15759902481, 16029504220, 16298500009, 16566889803, 16834673557,
  17101851228, 17368422772, 17634388145, 17899747303, 18164500203, 18428646801, 18692187054, 18955120919, 19217448354, 19479169315,
  19740283760, 20000791647, 20260692933, 20519987577, 20778675536, 21036756769, 21294231234, 21551098889, 21807359694, 22063013607,
  22318060587, 22572500594, 22826333587, 23079559526, 23332178370, 23584190079, 23835594614, 24086391934, 24336582000, 24586164773,
  24835140214, 25083508283, 25331268942, 25578422152, 25824967875, 26070906072, 26316236705, 26560959736, 26805075128, 27048582843,
  27291482843, 27533775091, 27775459551, 28016536185, 28257004957, 28496865830, 28736118768, 28974763735, 29212800696, 29450229614,
  29687050454, 29923263180, 30158867758, 30393864152, 30628252328, 30862032251, 31095203886, 31327767200, 31559722158, 31791068727,
  32021806873, 32251936562, 32481457761, 32710370437, 32938674557, 33166370088, 33393456998, 33619935254, 33845804824, 34071065676,
  34295717778, 34519761099, 34743195606, 34966021269, 35188238056, 35409845936, 35630844878, 35851234852, 36071015827, 36290187772,
  36508750658, 36726704454, 36944049130, 37160784656, 37376911003, 37592428141, 37807336041, 38021634673, 38235324008, 38448404017,
  38660874671, 38872735941, 39083987798, 39294630214, 39504663160, 39714086608, 39922900529, 40131104895, 40338699677, 40545684848,
  40752060379, 40957826243, 41162982411, 41367528856, 41571465550, 41774792466, 41977509576, 42179616852, 42381114267, 42582001794,
  42782279405, 42981947073, 43181004772, 43379452474, 43577290153, 43774517781, 43971135332, 44167142780, 44362540098, 44557327260,
  44751504239, 44945071009, 45138027545, 45330373820, 45522109808, 45713235484, 45903750823, 46093655799, 46282950386, 46471634560,
  46659708295, 46847171567, 47034024351, 47220266622, 47405898356, 47590919529, 47775330116, 47959130094, 48142319439, 48324898127,
  48506866136, 48688223441, 48868970020, 49049105850, 49228630909, 49407545174, 49585848622, 49763541232, 49940622982, 50117093850,
  50292953815, 50468202856, 50642840952, 50816868083, 50990284228, 51163089366, 51335283478, 51506866544, 51677838545, 51848199461,
  52017949274, 52187087964, 52355615514, 52523531905, 52690837119, 52857531139, 53023613947, 53189085527, 53353945861, 53518194933,
  53681832727, 53844859227, 54007274417, 54169078282, 54330270807, 54490851978, 54650821779, 54810180197, 54968927218, 55127062828,
  55284587014, 55441499763, 55597801063, 55753490901, 55908569265, 56063036144, 56216891526, 56370135400, 56522767755, 56674788581,
  56826197868, 56976995605, 57127181784, 57276756395, 57425719429, 57574070877, 57721810731, 57868938984, 58015455627, 58161360653,
  58306654054, 58451335824, 58595405956, 58738864444, 58881711282, 59023946464, 59165569984, 59306581838, 59446982020, 59586770525,
  59725947349, 59864512488, 60002465937, 60139807693, 60276537752, 60412656110, 60548162764, 60683057712, 60817340950, 60951012476,
  61084072287, 61216520380, 61348356754, 61479581406, 61610194335, 61740195538, 61869585014, 61998362761, 62126528777, 62254083061,
  62381025611, 62507356426, 62633075504, 62758182843, 62882678443, 63006562301, 63129834416, 63252494786, 63374543409, 63495980283,
  63616805407, 63737018778, 63856620393, 63975610250, 64093988346, 64211754678, 64328909243, 64445452037, 64561383055, 64676702294,
  64791409748, 64905505412, 65018989281, 65131861348, 65244121606, 65355770048, 65466806666, 65577231451, 65687044393, 65796245483,
  65904834709, 66012812061, 66120177526, 66226931092, 66333072746, 66438602476, 66543520268, 66647826109, 66751519985, 66854601882,
  66957071787, 67058929685, 67160175563, 67260809406, 67360831201, 67460240935, 67559038593, 67657224163, 67754797631, 67851758984,
  67948108210, 68043845296, 68138970231, 68233483003, 68327383601, 68420672015, 68513348234, 68605412249, 68696864050, 68787703629,
  68877930979, 68967546091, 69056548959, 69144939577, 69232717939, 69319884041, 69406437878, 69492379447, 69577708745, 69662425771,
  69746530523, 69830023001, 69912903205, 69995171136, 70076826796, 70157870189, 70238301317, 70318120186, 70397326800, 70475921166,
  70553903290, 70631273181, 70708030847, 70784176297, 70859709542, 70934630594, 71008939464, 71082636166, 71155720713, 71228193120,
  71300053403, 71371301578, 71441937662, 71511961674, 71581373632, 71650173557, 71718361469, 71785937389, 71852901340, 71919253345,
  71984993428, 72050121613, 72114637926, 72178542393, 72241835041, 72304515898, 72366584992, 72428042352, 72488888008, 72549121990,
  72608744330, 72667755059, 72726154210, 72783941816, 72841117910, 72897682527, 72953635702, 73008977470, 73063707867, 73117826930,
  73171334695, 73224231200, 73276516482, 73328190580, 73379253532, 73429705376, 73479546152, 73528775899, 73577394656, 73625402463,
  73672799359, 73719585384, 73765760578, 73811324981, 73856278633, 73900621573, 73944353841, 73987475476, 74029986518, 74071887005,
  74113176977, 74153856472, 74193925527, 74233384180, 74272232468, 74310470428, 74348098095, 74385115505, 74421522692, 74457319689,
  74492506530, 74527083246, 74561049868, 74594406426, 74627152948, 74659289462, 74690815995, 74721732571, 74752039214, 74781735946,
  74810822787, 74839299756, 74867166870, 74894424145, 74921071594, 74947109228, 74972537057, 74997355087, 75021563323, 75045161768,
  75068150422, 75090529281, 75112298341, 75133457592, 75154007024, 75173946621, 75193276366, 75211996238, 75230106212, 75247606259,
  75264496347, 75280776439, 75296446495, 75311506469, 75325956312, 75339795969, 75353025380, 75365644480, 75377653198, 75389051458,
  75399839176, 75410016263, 75419582623, 75428538153, 75436882741, 75444616267, 75451738603, 75458249610, 75464149160, 75469437134,
  75474113422, 75478177929, 75481630566, 75484471254, 75486699922, 75488316506, 75489320952, 75489713211, 75489493244, 75488661018,
  75487216507, 75485159694, 75482490567, 75479209122, 75475315361, 75470809293, 75465690933, 75459960303, 75453617429, 75446662345,
  75439095089, 75430915706, 75422124246, 75412720766, 75402705328, 75392077997, 75380838846, 75368987950, 75356525390, 75343451252,
  75329765624, 75315468600, 75300560278, 75285040759, 75268910148, 75252168554, 75234816089, 75216852869, 75198279012, 75179094642,
  75159299883, 75138894864, 75117879715, 75096254568, 75074019562, 75051174835, 75027720527, 75003656781, 74978983740, 74953701550,
  74927810359, 74901310316, 74874201571, 74846484277, 74818158586, 74789224651, 74759682628, 74729532672, 74698774939, 74667409585,
  74635436767, 74602856641, 74569669365, 74535875095, 74501473988, 74466466199, 74430851884, 74394631198, 74357804296, 74320371330,
  74282332452, 74243687814, 74204437564, 74164581851, 74124120821, 74083054618, 74041383385, 73999107263, 73956226392, 73912740918,
  73868650981, 73823956721, 73778658272, 73732755766, 73686249331, 73639139091, 73591425167, 73543107678, 73494186739, 73444662460,
  73394534947, 73343804300, 73292470614, 73240533980, 73187994483, 73134852202, 73081107211, 73026759577, 72971809362, 72916256622,
  72860101406, 72803343757, 72745983710, 72688021296, 72629456538, 72570289452, 72510520047, 72450148322, 72389174268, 72327597869,
  72265419099, 72202637924, 72139254299, 72075268171, 72010679477, 71945488145, 71879694090, 71813297218, 71746297425, 71678694595,
  71610488600, 71541679301, 71472266546, 71402250170, 71331629996, 71260405832, 71188577474, 71116144703, 71043107285, 70969464971,
  70895217496, 70820364580, 70744905925, 70668841217, 70592170124, 70514892295, 70437007361, 70358514932, 70279414599, 70199705931,
  70119388477, 70038461761, 69956925285, 69874778526, 69792020935, 69708651937, 69624670927, 69540077273, 69454870312, 69369049349,
  69282613656, 69195562469, 69107894987, 69019610370, 68930707736, 68841186159, 68751044665, 68660282232, 68568897781, 68476890177,
  68384258222, 68291000647, 68197116108, 68102603177, 68007460330, 67911685936, 67815278230, 67718238657, 67620568642, 67522269954,
  67423344512, 67323793669, 67223618758, 67122821069, 67021401898, 66919362524, 66816704206, 66713428185, 66609535658, 66505027829,
  66399905883, 66294170986, 66187824287, 66080866889, 65973299848, 65865124258, 65756341246, 65646951812, 65536956911, 65426357588,
  65315154841, 65203349679, 65090943232, 64977936412, 64864330084, 64750125123, 64635322442, 64519922877, 64403927245, 64287336344,
  64170150952, 64052371828, 63933999742, 63815035443, 63695479631, 63575332987, 63454596202, 63333269947, 63211354937, 63088851803,
  62965761060, 62842083269, 62717818968, 62592969227, 62467534084, 62341514049, 62214909612, 62087721240, 61959949381, 61831594462,
  61702656887, 61573137040, 61443035249, 61312351854, 61181087175, 61049241508, 60916815128, 60783808287, 60650221179, 60516054011,
  60381306967, 60245980209, 60110073876, 59973588044, 59836522804, 59698878223, 59560654344, 59421851186, 59282468743, 59142506984,
  59001965852, 58860845225, 58719144995, 58576865029, 58434005167, 58290565223, 58146544983, 58001944722, 57856765116, 57711005770,
  57564666348, 57417746397, 57270245434, 57122163036, 56973498658, 56824251726, 56674422191, 56524009411, 56373012711, 56221431383,
  56069264684, 55916511838, 55763172034, 55609244527, 55454728433, 55299622831, 55143926764, 54987639341, 54830759526, 54673286244,
  54515218487, 54356555097, 54197295210, 54037437692, 53876981250, 53715924546, 53554266193, 53392004759, 53229138883, 53065667032,
  52901587621, 52736899013, 52571599515, 52405687511, 52239161194, 52072018699, 51904258099, 51735877606, 51566875272, 51397248776,
  51226996047, 51056114872, 50884602832, 50712457675, 50539676807, 50366257859, 50192198036, 50017494686, 49842145002, 49666146071,
  49489494904, 49312188386, 49134223270, 48955596217, 48776303769, 48596342343, 48415708238, 48234397584, 48052406510, 47869730841,
  47686366240, 47502308198, 47317552021, 47132092818, 46945925491, 46759044718, 46571444938, 46383120332, 46194064872, 46004272141,
  45813735396, 45622447538, 45430401075, 45237588085, 45044000169, 44849628397, 44654463267, 44458494561, 44261711286, 44064101558,
  43865652439, 43666349752, 43466177792, 43265118973, 43063153298, 42860256701, 42656972303, 42453298364, 42249294723, 42044988626,
  41840285652, 41635183997, 41429677574, 41223768807, 41017455837, 40810736784, 40603609747, 40396068419, 40188115251, 39979748282,
  39770965531, 39561764996, 39352140131, 39142084307, 38931604566, 38720708035, 38509374103, 38297595911, 38085390006, 37872749497,
  37659676923, 37446193973, 37232264872, 37017882476, 36803049277, 36587772702, 36372040546, 36155850379, 35939199733, 35722086130,
  35504507050, 35286465048, 35067957574, 34848976875, 34629520295, 34409590422, 34189184567, 33968310651, 33746955291, 33525099501,
  33302751219, 33079907562, 32856659223, 32632831898, 32408505870, 32183678124, 31958345605, 31732505214, 31506153810, 31279288208,
  31051905179, 30823995544, 30595561888, 30366600839, 30137108976, 29907082829, 29676518874, 29445407345, 29213750812, 28981545589,
  28748787947, 28515474073, 28281593642, 28047149209, 27812136805, 27576552370, 27340391792, 27103650892, 26866325421, 26628411059,
  26389896487, 26150784173, 25911069574, 25670748066, 25429814944, 25188265421, 24946182398, 24703634248, 24460439627, 24216608141,
  23972119505, 23726968213, 23481164047, 23234685911, 22987528006, 22739779442, 22491339020, 22242200552, 21992357755, 21741804184,
  21490533276, 21238538346, 20985829683, 20732383117, 20478191517, 20223247559, 19967561789, 19711108518, 19453879946, 19195886772,
  18937102048, 18677574956, 18417258627, 18156124794, 17894164440, 17631368276, 17367726794, 17103251091, 16837910243, 16571693955,
  16304591672, 16036592500, 15767707735, 15497903347, 15227167464, 14955487880, 14682886320, 14409333615, 14134764364, 13859219095,
  13582671315, 13305083887, 13026482648, 12746807414, 12466093584, 12184266736, 11901348044, 11617308687, 11332127812, 11045789476,
  10758269372, 10469541987, 10179588385, 9888384891, 9595906963, 9302130829, 9007024129, 8710582774, 8412751377, 8113498047,
  7812789160, 7510588910, 7206859025, 6901559639, 6594647105, 6286075895, 5975796558, 5663767521, 5349916780, 5034182379,
  4716497110, 4396787247, 4074971864, 3750962260, 3424659548, 3095957778, 2764725377, 2430820783, 2094081127, 1754315799,
  1411300847, 1064762461, 714365281, 359681679, 0]

private def c170_out : List Nat :=
[0, 299876620, 599153377, 897830246, 1195907202, 1493384220, 1790261276, 2086538345, 2382215403, 2677292425,
  2971769386, 3265646263, 3558923031, 3851599665, 4143676141, 4435152436, 4726028525, 5016304384, 5305979988, 5595055314,
  5883530338, 6171405036, 6458679385, 6745353360, 7031426938, 7316900095, 7601772808, 7886045053, 8169716807, 8452788046,
  8735258746, 9017128885, 9298398439, 9579067385, 9859135700, 10138603360, 10417470343, 10695736625, 10973402184, 11250466997,
  11526931041, 11802794293, 12078056731, 12352718332, 12626779073, 12900238932, 13173097886, 13445355913, 13717012991, 13988069098,
  14258524211, 14528378308, 14797631367, 15066283366, 15334334283, 15601784097, 15868632785, 16134880326, 16400526698, 16665571880,
  16930015850, 17193858586, 17457100068, 17719740274, 17981779183, 18243216773, 18504053024, 18764287915, 19023921424, 19282953531,
  19541384216, 19799213457, 20056441234, 20313067527, 20569092315, 20824515578, 21079337296, 21333557448, 21587176015, 21840192976,
  22092608312, 22344422003, 22595634029, 22846244370, 23096253007, 23345659921, 23594465092, 23842668501, 24090270129, 24337269957,
  24583667966, 24829464138, 25074658453, 25319250893, 25563241439, 25806630073, 26049416777, 26291601532, 26533184320, 26774165123,
  27014543923, 27254320703, 27493495444, 27732068130, 27970038742, 28207407263, 28444173676, 28680337964, 28915900109, 29150860095,
  29385217905, 29618973522, 29852126929, 30084678110, 30316627048, 30547973727, 30778718131, 31008860243, 31238400047, 31467337528,
  31695672670, 31923405457, 32150535873, 32377063903, 32602989531, 32828312742, 33053033520, 33277151851, 33500667719, 33723581110,
  33945892008, 34167600399, 34388706268, 34609209601, 34829110382, 35048408598, 35267104234, 35485197275, 35702687708, 35919575518,
  36135860691, 36351543213, 36566623070, 36781100248, 36994974734, 37208246513, 37420915572, 37632981896, 37844445472, 38055306287,
  38265564327, 38475219578, 38684272026, 38892721658, 39100568460, 39307812419, 39514453521, 39720491752, 39925927099, 40130759549,
  40334989087, 40538615700, 40741639375, 40944060098, 41145877855, 41347092633, 41547704418, 41747713196, 41947118954, 42145921679,
  42344121356, 42541717972, 42738711514, 42935101968, 43130889320, 43326073557, 43520654665, 43714632631, 43908007441, 44100779081,
  44292947538, 44484512799, 44675474850, 44865833678, 45055589269, 45244741610, 45433290688, 45621236489, 45808579000, 45995318208,
  46181454100, 46366986663, 46551915884, 46736241750, 46919964248, 47103083365, 47285599089, 47467511407, 47648820306, 47829525774,
  48009627798, 48189126367, 48368021468, 48546313089, 48724001218, 48901085843, 49077566953, 49253444536, 49428718580, 49603389074,
  49777456007, 49950919368, 50123779146, 50296035330, 50467687910, 50638736875, 50809182214, 50979023918, 51148261976, 51316896379,
  51484927117, 51652354181, 51819177561, 51985397248, 52151013233, 52316025507, 52480434062, 52644238889, 52807439980, 52970037327,
  53132030922, 53293420758, 53454206827, 53614389122, 53773967636, 53932942362, 54091313294, 54249080425, 54406243749, 54562803260,
  54718758953, 54874110822, 55028858861, 55183003066, 55336543432, 55489479954, 55641812628, 55793541449, 55944666414, 56095187519,
  56245104760, 56394418134, 56543127638, 56691233270, 56838735026, 56985632904, 57131926902, 57277617018, 57422703250, 57567185596,
  57711064055, 57854338626, 57997009308, 58139076100, 58280539001, 58421398011, 58561653130, 58701304357, 58840351693, 58978795138,
  59116634692, 59253870356, 59390502130, 59526530015, 59661954012, 59796774122, 59930990347, 60064602687, 60197611144, 60330015719,
  60461816414, 60593013231, 60723606171, 60853595236, 60982980427, 61111761746, 61239939195, 61367512776, 61494482491, 61620848341,
  61746610328, 61871768453, 61996322718, 62120273125, 62243619675, 62366362369, 62488501208, 62610036193, 62730967325, 62851294604,
  62971018030, 63090137604, 63208653326, 63326565195, 63443873210, 63560577370, 63676677674, 63792174119, 63907066704, 64021355425,
  64135040280, 64248121264, 64360598373, 64472471603, 64583740947, 64694406400, 64804467954, 64913925602, 65022779335, 65131029144,
  65238675019, 65345716950, 65452154925, 65557988932, 65663218959, 65767844994, 65871867023, 65975285034, 66078099013, 66180308946,
  66281914819, 66382916619, 66483314331, 66583107941, 66682297435, 66780882798, 66878864017, 66976241078, 67073013967, 67169182670,
  67264747174, 67359707466, 67454063533, 67547815362, 67640962942, 67733506260, 67825445304, 67916780064, 68007510529, 68097636689,
  68187158534, 68276076055, 68364389244, 68452098092, 68539202592, 68625702737, 68711598521, 68796889938, 68881576983, 68965659652,
  69049137941, 69132011847, 69214281368, 69295946502, 69377007249, 69457463608, 69537315580, 69616563166, 69695206368, 69773245190,
  69850679635, 69927509707, 70003735411, 70079356754, 70154373742, 70228786383, 70302594685, 70375798657, 70448398309, 70520393652,
  70591784697, 70662571457, 70732753944, 70802332173, 70871306158, 70939675914, 71007441457, 71074602804, 71141159972, 71207112980,
  71272461847, 71337206593, 71401347237, 71464883801, 71527816307, 71590144777, 71651869234, 71712989701, 71773506203, 71833418765,
  71892727412, 71951432171, 72009533068, 72067030130, 72123923385, 72180212861, 72235898587, 72290980592, 72345458906, 72399333559,
  72452604582, 72505272005, 72557335859, 72608796176, 72659652988, 72709906327, 72759556225, 72808602714, 72857045826, 72904885595,
  72952122052, 72998755231, 73044785164, 73090211883, 73135035421, 73179255811, 73222873084, 73265887273, 73308298409, 73350106523,
  73391311647, 73431913811, 73471913045, 73511309378, 73550102840, 73588293459, 73625881262, 73662866277, 73699248530, 73735028046,
  73770204850, 73804778965, 73838750414, 73872119217, 73904885395, 73937048967, 73968609951, 73999568362, 74029924216, 74059677525,
  74088828301, 74117376554, 74145322292, 74172665521, 74199406246, 74225544468, 74251080188, 74276013403, 74300344109, 74324072299,
  74347197963, 74369721089, 74391641661, 74412959662, 74433675071, 74453787863, 74473298011, 74492205484, 74510510247, 74528212261,
  74545311485, 74561807871, 74577701369, 74592991924, 74607679476, 74621763959, 74635245304, 74648123436, 74660398273, 74672069728,
  74683137708, 74693602113, 74703462837, 74712719765, 74721372775, 74729421737, 74736866512, 74743706951, 74749942915, 74755574273,
  74760600905, 74765022704, 74768839571, 74772051415, 74774658153, 74776659710, 74778056019, 74778847021, 74779032664, 74778612903,
  74777587702, 74775957029, 74773720862, 74770879183, 74767431983, 74763379257, 74758721008, 74753457245, 74747587982, 74741113239,
  74734033042, 74726347423, 74718056419, 74709160073, 74699658433, 74689551553, 74678839490, 74667522308, 74655600073, 74643072857,
  74629940735, 74616203788, 74601862098, 74586915754, 74571364846, 74555209469, 74538449722, 74521085706, 74503117525, 74484545288,
  74465369106, 74445589093, 74425205364, 74404218038, 74382627239, 74360433090, 74337635716, 74314235245, 74290231806, 74265625530,
  74240416550, 74214605001, 74188191018, 74161174738, 74133556299, 74105335839, 74076513498, 74047089416, 74017063734, 73986436594,
  73955208136, 73923378503, 73890947836, 73857916276, 73824283964, 73790051041, 73755217647, 73719783922, 73683750004, 73647116031,
  73609882139, 73572048464, 73533615140, 73494582299, 73454950071, 73414718586, 73373887970, 73332458348, 73290429846, 73247802593,
  73204576714, 73160752332, 73116329566, 73071308532, 73025689343, 72979472107, 72932656929, 72885243912, 72837233155, 72788624753,
  72739418795, 72689615365, 72639214543, 72588216404, 72536621016, 72484428443, 72431638743, 72378251968, 72324268163, 72269687368,
  72214509616, 72158734934, 72102363342, 72045394854, 71987829478, 71929667213, 71870908052, 71811551979, 71751598969, 71691048989,
  71629901998, 71568157945, 71505816771, 71442878405, 71379342769, 71315209774, 71250479321, 71185151299, 71119225587, 71052702055,
  70985580559, 70917860943, 70849543039, 70780626667, 70711111633, 70640997730, 70570284738, 70498972422, 70427060531, 70354548802,
  70281436953, 70207724689, 70133411696, 70058497644, 69982982185, 69906864953, 69830145562, 69752823608, 69674898664, 69596370285,
  69517238004, 69437501330, 69357159748, 69276212720, 69194659681, 69112500040, 69029733178, 68946358446, 68862375166, 68777782627,
  68692580086, 68606766763, 68520341842, 68433304467, 68345653741, 68257388722, 68168508421, 68079011800, 67988897766, 67898165168,
  67806812791, 67714839352, 67622243493, 67529023769, 67435178642, 67340706465, 67245605458, 67149877039, 67053522608, 66956543907,
  66858942830, 66760720703, 66661878834, 66562418487, 66462340934, 66361647428, 66260339204, 66158417477, 66055883419, 65952738210,
  65848983011, 65744618964, 65639647193, 65534068776, 65427884747, 65321096175, 65213704165, 65105709693, 64997113690, 64887917178,
  64778121133, 64667726540, 64556734506, 64445145921, 64332961627, 64220182477, 64106809363, 63992843098, 63878284477, 63763134276,
  63647393251, 63531062140, 63414141690, 63296632631, 63178535641, 63059851379, 62940580516, 62820723702, 62700281631, 62579254914,
  62457644046, 62335449566, 62212671993, 62089312377, 61965370735, 61840847558, 61715743315, 61590058455, 61463793406, 61336948575,
  61209524348, 61081521089, 60952939106, 60823778722, 60694040236, 60563723927, 60432830050, 60301358840, 60169310472, 60036685134,
  59903482993, 59769704193, 59635348854, 59500417034, 59364908807, 59228824222, 59092163305, 58954926057, 58817112455, 58678722450,
  58539755969, 58400212872, 58260093035, 58119396307, 57978122512, 57836271447, 57693842882, 57550837075, 57407254686, 57263095304,
  57118358577, 56973044035, 56827151179, 56680679570, 56533628649, 56385997824, 56237787033, 56088995617, 55939622885, 55789668114,
  55639130546, 55488009390, 55336303820, 55184013076, 55031136258, 54877672432, 54723620625, 54568979933, 54413749304, 54257927649,
  54101513946, 53944507021, 53786905998, 53628709728, 53469916904, 53310526174, 53150536137, 52989945347, 52828752431, 52666955841,
  52504553978, 52341545192, 52177927776, 52013700102, 51848860349, 51683406639, 51517337032, 51350649728, 51183342765, 51015413808,
  50846860775, 50677681440, 50507873372, 50337434305, 50166361634, 49994652976, 49822305525, 49649316616, 49475683430, 49301403042,
  49126472451, 48950888530, 48774648020, 48597747571, 48420183712, 48241952849, 48063051269, 47883475091, 47703220432, 47522283106,
  47340658765, 47158342887, 46975330768, 46791617506, 46607197993, 46422066894, 46236218637, 46049647394, 45862347125, 45674311403,
  45485533473, 45296006226, 45105722160, 44914673341, 44722851361, 44530247279, 44336851584, 44142654046, 43947643663, 43751808539,
  43555135728, 43357611042, 43159218766, 42959941305, 42759758651, 42558646728, 42357147004, 42155257739, 41953038772, 41750517349,
  41547599049, 41344282069, 41140560320, 40936436227, 40731907931, 40526973552, 40321631189, 40115874535, 39909706041, 39703123747,
  39496125670, 39288709809, 39080869618, 38872598468, 38663903402, 38454791545, 38245242287, 38035248769, 37824827539, 37613971704,
  37402683804, 37190985529, 36978841103, 36766243382, 36553194857, 36339702957, 36125755476, 35911349984, 35696484012, 35481155083,
  35265360678, 35049103350, 34832380551, 34615184527, 34397512622, 34179367424, 33960746244, 33741657002, 33522086317, 33302015201,
  33081451594, 32860392612, 32638928947, 32416886296, 32194344942, 31971301871, 31747754026, 31523698310, 31299131581, 31074050654,
  30848452299, 30622327339, 30395678357, 30168501982, 29940794793, 29712553320, 29483774039, 29254447185, 29024575326, 28794154777,
  28563181809, 28331652610, 28099556853, 27866897094, 27633669364, 27399869604, 27165493701, 26930537475, 26694996679, 26458866991,
  26222137093, 25984809453, 25746879528, 25508342694, 25269194246, 25029429398, 24789131050, 24548367574, 24306957627, 24064910815,
  23822206854, 23578840237, 23334820745, 23090127284, 22844754054, 22598790165, 22352134417, 22104780624, 21856722501, 21607953605,
  21358467371, 21108257115, 20857333126, 20605671234, 20353264309, 20100105026, 19846203931, 19591535334, 19336091436, 19079882936,
  18822882886, 18565140468, 18306608813, 18047259654, 17787083975, 17526072486, 17264215678, 17001524649, 16737968475, 16473536861,
  16208219252, 15942004754, 15674904663, 15406884949, 15137933740, 14868038831, 14597221946, 14325453916, 14052669340, 13778908746,
  13504145640, 13228342887, 12951526322, 12673635762, 12394706606, 12114664432, 11833530414, 11551275731, 11267879530, 10983325869,
  10697590440, 10410647730, 10122478803, 9833059984, 9542366730, 9250375270, 8957053245, 8662396565, 8366349842, 8068881186,
  7769956973, 7469541397, 7167596186, 6864081475, 6558953616, 6252167081, 5943672418, 5633428055, 5321361989, 5007412262,
  4691511667, 4373586478, 4053555769, 3731330839, 3406812802, 3079895706, 2750447979, 2418328060, 2083373078, 1745392425,
  1404162147, 1059408436, 710795931, 357897004, 0]

private def c171_out : List Nat :=
[0, 297812788, 595029259, 891649397, 1187673185, 1483100607, 1777931646, 2072166285, 2365804509, 2658846300,
  2951291643, 3243140521, 3534392917, 3825048816, 4115108201, 4404571055, 4693437363, 4981707108, 5269380274, 5556456845,
  5842936805, 6128820138, 6414106828, 6698796859, 6982890214, 7266386878, 7549286835, 7831590068, 8113296562, 8394406301,
  8674919269, 8954835451, 9234154830, 9512877391, 9791003118, 10068531995, 10345464007, 10621799138, 10897537373, 11172678695,
  11447223090, 11721170542, 11994521035, 12267274554, 12539431084, 12810990609, 13081953114, 13352318583, 13622087002, 13891258355,
  14159832627, 14427809803, 14695189868, 14961972806, 15228158603, 15493747244, 15758738714, 16023132998, 16286930081, 16550129948,
  16812732585, 17074737976, 17336146108, 17596956965, 17857170534, 18116786799, 18375805746, 18634227361, 18892051630, 19149278538,
  19405908071, 19661940215, 19917374955, 20172212278, 20426452169, 20680094615, 20933139602, 21185587116, 21437437143, 21688689669,
  21939344681, 22189402165, 22438862108, 22687724496, 22935989316, 23183656555, 23430726199, 23677198235, 23923072650, 24168349431,
  24413028565, 24657110039, 24900593840, 25143479955, 25385768372, 25627459078, 25868552060, 26109047306, 26348944803, 26588244540,
  26826946503, 27065050681, 27302557062, 27539465633, 27775776382, 28011489298, 28246604368, 28481121581, 28715040925, 28948362389,
  29181085961, 29413211629, 29644739382, 29875669209, 30106001098, 30335735038, 30564871018, 30793409027, 31021349054, 31248691088,
  31475435117, 31701581132, 31927129121, 32152079073, 32376430978, 32600184826, 32823340605, 33045898306, 33267857917, 33489219429,
  33709982831, 33930148112, 34149715263, 34368684273, 34587055132, 34804827830, 35022002357, 35238578702, 35454556856, 35669936808,
  35884718548, 36098902067, 36312487354, 36525474399, 36737863193, 36949653725, 37160845985, 37371439963, 37581435649, 37790833033,
  37999632104, 38207832853, 38415435269, 38622439342, 38828845062, 39034652419, 39239861402, 39444472001, 39648484206, 39851898006,
  40054713391, 40256930350, 40458548873, 40659568949, 40859990567, 41059813717, 41259038389, 41457664571, 41655692253, 41853121424,
  42049952074, 42246184192, 42441817766, 42636852787, 42831289243, 43025127123, 43218366417, 43411007114, 43603049203, 43794492673,
  43985337513, 44175583713, 44365231261, 44554280147, 44742730360, 44930581890, 45117834725, 45304488855, 45490544269, 45676000957,
  45860858908, 46045118112, 46228778558, 46411840235, 46594303133, 46776167242, 46957432551, 47138099051, 47318166731, 47497635581,
  47676505591, 47854776752, 48032449053, 48209522485, 48385997038, 48561872703, 48737149470, 48911827330, 49085906274, 49259386293,
  49432267378, 49604549520, 49776232710, 49947316940, 50117802201, 50287688485, 50456975784, 50625664090, 50793753395, 50961243691,
  51128134971, 51294427227, 51460120452, 51625214639, 51789709782, 51953605873, 52116902906, 52279600874, 52441699771, 52603199591,
  52764100328, 52924401977, 53084104531, 53243207986, 53401712336, 53559617577, 53716923704, 53873630712, 54029738596, 54185247353,
  54340156978, 54494467468, 54648178818, 54801291026, 54953804088, 55105718001, 55257032763, 55407748370, 55557864820, 55707382111,
  55856300240, 56004619206, 56152339007, 56299459641, 56445981107, 56591903404, 56737226530, 56881950485, 57026075268, 57169600878,
  57312527315, 57454854579, 57596582670, 57737711587, 57878241331, 58018171902, 58157503300, 58296235526, 58434368581, 58571902466,
  58708837181, 58845172727, 58980909105, 59116046317, 59250584363, 59384523245, 59517862964, 59650603522, 59782744920, 59914287159,
  60045230240, 60175574165, 60305318936, 60434464554, 60563011020, 60690958335, 60818306500, 60945055517, 61071205387, 61196756110,
  61321707687, 61446060119, 61569813407, 61692967550, 61815522549, 61937478403, 62058835113, 62179592677, 62299751095, 62419310365,
  62538270486, 62656631456, 62774393272, 62891555932, 63008119432, 63124083769, 63239448939, 63354214938, 63468381759, 63581949398,
  63694917847, 63807287100, 63919057148, 64030227983, 64140799595, 64250771974, 64360145109, 64468918989, 64577093601, 64684668932,
  64791644969, 64898021699, 65003799107, 65108977179, 65213555901, 65317535258, 65420915234, 65523695814, 65625876983, 65727458726,
  65828441027, 65928823871, 66028607243, 66127791127, 66226375508, 66324360371, 66421745701, 66518531484, 66614717706, 66710304352,
  66805291408, 66899678862, 66993466700, 67086654909, 67179243477, 67271232393, 67362621645, 67453411222, 67543601114, 67633191311,
  67722181803, 67810572582, 67898363640, 67985554969, 68072146563, 68158138415, 68243530519, 68328322870, 68412515465, 68496108299,
  68579101369, 68661494673, 68743288210, 68824481979, 68905075979, 68985070211, 69064464677, 69143259379, 69221454319, 69299049501,
  69376044930, 69452440610, 69528236547, 69603432748, 69678029221, 69752025973, 69825423014, 69898220353, 69970418000, 70042015967,
  70113014265, 70183412907, 70253211906, 70322411277, 70391011034, 70459011192, 70526411768, 70593212778, 70659414240, 70725016173,
  70790018595, 70854421525, 70918224984, 70981428992, 71044033570, 71106038741, 71167444526, 71228250949, 71288458034, 71348065804,
  71407074284, 71465483500, 71523293477, 71580504241, 71637115818, 71693128236, 71748541522, 71803355704, 71857570809, 71911186866,
  71964203904, 72016621951, 72068441037, 72119661190, 72170282440, 72220304817, 72269728350, 72318553068, 72366779001, 72414406179,
  72461434631, 72507864386, 72553695473, 72598927922, 72643561761, 72687597018, 72731033721, 72773871898, 72816111577, 72857752784,
  72898795545, 72939239886, 72979085831, 73018333406, 73056982633, 73095033536, 73132486136, 73169340454, 73205596511, 73241254325,
  73276313914, 73310775294, 73344638481, 73377903489, 73410570331, 73442639018, 73474109559, 73504981963, 73535256235, 73564932381,
  73594010403, 73622490302, 73650372076, 73677655722, 73704341234, 73730428604, 73755917821, 73780808873, 73805101743, 73828796413,
  73851892862, 73874391065, 73896290994, 73917592619, 73938295905, 73958400814, 73977907304, 73996815330, 74015124842, 74032835786,
  74049948104, 74066461733, 74082376605, 74097692646, 74112409779, 74126527919, 74140046977, 74152966857, 74165287456, 74177008665,
  74188130367, 74198652438, 74208574746, 74217897149, 74226619496, 74234741645, 74242263464, 74249184829, 74255505626, 74261225753,
  74266345117, 74270863632, 74274781219, 74278097809, 74280813339, 74282927753, 74284441004, 74285353050, 74285663857, 74285373398,
  74284481652, 74282988604, 74280894247, 74278198579, 74274901603, 74271003330, 74266503776, 74261402962, 74255700914, 74249397665,
  74242493252, 74234987718, 74226881112, 74218173486, 74208864898, 74198955410, 74188445088, 74177334003, 74165622229, 74153309844,
  74140396930, 74126883573, 74112769862, 74098055890, 74082741753, 74066827549, 74050313381, 74033199354, 74015485577, 73997172160,
  73978259215, 73958746858, 73938635208, 73917924386, 73896614513, 73874705713, 73852198111, 73829091834, 73805387010, 73781083770,
  73756182244, 73730682565, 73704584865, 73677889279, 73650595941, 73622704987, 73594216552, 73565130772, 73535447783, 73505167721,
  73474290723, 73442816924, 73410746459, 73378079464, 73344816073, 73310956419, 73276500635, 73241448852, 73205801201, 73169557811,
  73132718810, 73095284324, 73057254477, 73018629392, 72979409189, 72939593986, 72899183903, 72858179061, 72816579580, 72774385576,
  72731597161, 72688214444, 72644237531, 72599666523, 72554501519, 72508742614, 72462389901, 72415443467, 72367903395, 72319769763,
  72271042643, 72221722103, 72171808204, 72121301004, 72070200553, 72018506896, 71966220072, 71913340114, 71859867048, 71805800894,
  71751141665, 71695889369, 71640044007, 71583605572, 71526574049, 71468949415, 71410731639, 71351920683, 71292516498, 71232519027,
  71171928204, 71110743953, 71048966189, 70986594817, 70923629731, 70860070814, 70795917941, 70731170974, 70665829764, 70599894149,
  70533363956, 70466238999, 70398519079, 70330203983, 70261293486, 70191787348, 70121685314, 70050987115, 69979692465, 69907801064,
  69835312594, 69762226720, 69688543091, 69614261336, 69539381065, 69463901871, 69387823324, 69311144975, 69233866354, 69155986967,
  69077506297, 68998423803, 68918738918, 68838451049, 68757559576, 68676063848, 68593963186, 68511256879, 68427944183, 68344024318,
  68259496468, 68174359778, 68088613351, 68002256248, 67915287481, 67827706015, 67739510760, 67650700568, 67561274230, 67471230467,
  67380567925, 67289285168, 67197380665, 67104852777, 67011699736, 66917922939, 66823523767, 66728503581, 66632864084, 66536607130,
  66439734008, 66342245991, 66244144307, 66145430192, 66046104863, 65946169521, 65845625346, 65744473477, 65642715059, 65540351219,
  65437383065, 65333811689, 65229638137, 65124863410, 65019488545, 64913514614, 64806942562, 64699773290, 64592007788, 64483647002,
  64374691886, 64265143516, 64155002752, 64044270407, 63932947305, 63821034308, 63708532201, 63595441751, 63481763705, 63367498793,
  63252647724, 63137211219, 63021189980, 62904584658, 62787395887, 62669624310, 62551270553, 62432335282, 62312819083, 62192722427,
  62072045828, 61950789781, 61828955307, 61706542403, 61583551536, 61459983152, 61335837675, 61211115511, 61085817044, 60959942637,
  60833492632, 60706467315, 60578866987, 60450691926, 60321942389, 60192618611, 60062720804, 59932249124, 59801203740, 59669584797,
  59537392420, 59404626709, 59271287703, 59137375457, 59002890002, 58867831345, 58732199468, 58595994330, 58459215865, 58321863982,
  58183938524, 58045439349, 57906366291, 57766719157, 57626497727, 57485701754, 57344331479, 57202387541, 57059869513, 56916777028,
  56773109603, 56628866725, 56484047941, 56338652678, 56192680331, 56046130822, 55899003479, 55751297600, 55603012448, 55454147255,
  55304701218, 55154673500, 55004063328, 54852869793, 54701091950, 54548728816, 54395779476, 54242242870, 54088117898, 53933403529,
  53778098581, 53622202167, 53465713130, 53308630155, 53150951882, 52992676904, 52833803767, 52674331091, 52514257323, 52353580858,
  52192300040, 52030413157, 51867918575, 51704814471, 51541098961, 51376770102, 51211826089, 51046264957, 50880084370, 50713282243,
  50545856349, 50377804255, 50209123695, 50039812063, 49869866976, 49699285629, 49528065358, 49356203346, 49183696671, 49010542333,
  48836737209, 48662278045, 48487161495, 48311384093, 48134942252, 47957832265, 47780050259, 47601592358, 47422454386, 47242632005,
  47062120705, 46880915794, 46699012382, 46516405376, 46333089457, 46149059070, 45964308405, 45778831442, 45592621775, 45405672673,
  45217977052, 45029527437, 44840315925, 44650334140, 44459573177, 44268023562, 44075675108, 43882516860, 43688536975, 43493722563,
  43298059501, 43101532147, 42904122989, 42705812117, 42506575576, 42306952966, 42106942555, 41906542603, 41705812949, 41504780838,
  41303351850, 41101524182, 40899291745, 40696656965, 40493617982, 40290172915, 40086319865, 39882052523, 39677373341, 39472280359,
  39266771594, 39060845045, 38854494167, 38647712329, 38440506575, 38232884031, 38024824085, 37816319879, 37607387961, 37398021438,
  37188222850, 36978013887, 36767358773, 36556250364, 36344691152, 36132688564, 35920230395, 35707314215, 35493937555, 35280097939,
  35065792846, 34851024830, 34635791343, 34420084631, 34203902038, 33987246152, 33770114284, 33552514355, 33334432982, 33115851179,
  32896776884, 32677207214, 32457232861, 32236679522, 32015627480, 31794073721, 31572015188, 31349448784, 31126371367, 30902779752,
  30678670710, 30454035062, 30228875392, 30003188329, 29776970453, 29550218292, 29322928323, 29095090781, 28866708234, 28637776997,
  28408293341, 28178253454, 27947647009, 27716476562, 27484738144, 27252427696, 27019541105, 26786074191, 26552022707, 26317382332,
  26082141746, 25846303418, 25609862805, 25372815284, 25135156149, 24896880613, 24658071577, 24418797414, 24178876779, 23938319280,
  23697104631, 23455227326, 23212697146, 22969492997, 22725609079, 22481134502, 22235968067, 21990103586, 21743534776, 21496255192,
  21248258271, 20999537327, 20750102651, 20499930071, 20249012458, 19997342487, 19744930704, 19491751419, 19237796834, 18983077646,
  18727566908, 18471313803, 18214271460, 17956411614, 17697725247, 17438203070, 17177835575, 16916633859, 16654566997, 16391624695,
  16127796399, 15863071213, 15597460434, 15330930032, 15063468135, 14795062538, 14525734965, 14255456247, 13984160983, 13711889701,
  13438615907, 13164302466, 12888975214, 12612573966, 12335134122, 12056581260, 11776936554, 11496171183, 11214264294, 10931199945,
  10646953828, 10361500430, 10074820815, 9786891308, 9497687366, 9207185219, 8915352506, 8622185138, 8327627727, 8031648383,
  7734213482, 7435287218, 7134831319, 6832805920, 6529167373, 6223870150, 5916864799, 5608109748, 5297532994, 4985072579,
  4670661297, 4354225420, 4035684024, 3714948406, 3391919681, 3066491897, 2738533483, 2407902876, 2074437206, 1737945865,
  1398204899, 1054940500, 707817307, 356407692, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 994 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 864 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118557837 119476890 1000000 tailC_130_1024 864 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 806674698513 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    806674698513 * 919053 ^ 300 ≤ 9 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 9 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 994, (runPrimalTours 994 130 1024 300 (gsInitList180 994)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 994) (b := 130) (epsP := 1024) (s_sub_b := 864) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118557837) (bp := 119476890) (p := 919053) (q := 1000000)
    (D := 1000000000) (A := 806674698513) (B := 9) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 994 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 825) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 994 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 824) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 994 170 44000 5 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 824) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 994 170 44000 19 c169_out = c170_out := by
  have ha0 : runPrimalTours 994 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 994 170 44000 19 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 994 170 44000 t c169_out) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 994 170 44000 14 5 c169_out).trans
        ((congrArg (runPrimalTours 994 170 44000 5) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 994 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 823) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 994 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 994 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 296202293 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 994 W14_D_FIN W14_EPS_172 (runCone 994 w14OuterCone c171_out) = 296202293 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 296202293 D24 (68193447 * 68193447) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 994 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 994 994 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 994 994 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 994, (gsSchedUQ24_180 994 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 994 w14OuterStages = (runPrimalTours 994 171 W14_EPS_172 5 (runPrimalTours 994 170 W14_EPS_172 19 (runPrimalTours 994 169 W14_EPS_172 3 (runPrimalTours 994 130 W14_EPS_PRE 300 (gsInitList180 994))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 994 w14OuterStages = (runPrimalTours 994 171 44000 5 (runPrimalTours 994 170 44000 19 (runPrimalTours 994 169 44000 3 (runPrimalTours 994 130 1024 300 (gsInitList180 994))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 994, (runPrimalTours 994 169 44000 3 (runPrimalTours 994 130 1024 300 (gsInitList180 994))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 994, (runPrimalTours 994 170 44000 19 (runPrimalTours 994 169 44000 3 (runPrimalTours 994 130 1024 300 (gsInitList180 994)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 994 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 994) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 994) (le_refl 994)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 994) (le_refl 994)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 296202293 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 994 W14_D_FIN W14_EPS_172
            (runCone 994 w14OuterCone (gsSchedUQ24_180 994 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 994 W14_D_FIN W14_EPS_172 (runCone 994 w14OuterCone c171_out) := hmono_n
      _ = 296202293 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((296202293 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((68193447 * 68193447 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
