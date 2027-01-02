import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1022` Hermite Multiplier (`gamma = 88197811 / 10000 = 8819.781100`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x21 -> 171x3` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `304833704` (`gamma_exact = 8819.781022 <= 8819.781100`).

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
def W14_GAMMA_NUM : Nat := 88197811
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 21 W14_EPS_172
  , .primal 171 3 W14_EPS_172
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
[0, 2578931648, 5152811520, 7721639616, 10285415936, 12844140480, 15397813248, 17946434240, 20490003456, 23028520896,
  25561986560, 28090400448, 30613762560, 33132072896, 35645331456, 38153538240, 40656693248, 43154796480, 45647847936, 48135847616,
  50618795520, 53096691648, 55569536000, 58037328576, 60500069376, 62957758400, 65410395648, 67857981120, 70300514816, 72737996736,
  75170426880, 77597805248, 80020131840, 82437406656, 84849629696, 87256800960, 89658920448, 92055988160, 94448004096, 96834968256,
  99216880640, 101593741248, 103965550080, 106332307136, 108694012416, 111050665920, 113402267648, 115748817600, 118090315776, 120426762176,
  122758156800, 125084499648, 127405790720, 129722030016, 132033217536, 134339353280, 136640437248, 138936469440, 141227449856, 143513378496,
  145794255360, 148070080448, 150340853760, 152606575296, 154867245056, 157122863040, 159373429248, 161618943680, 163859406336, 166094817216,
  168325176320, 170550483648, 172770739200, 174985942976, 177196094976, 179401195200, 181601243648, 183796240320, 185986185216, 188171078336,
  190350919680, 192525709248, 194695447040, 196860133056, 199019767296, 201174349760, 203323880448, 205468359360, 207607786496, 209742161856,
  211871485440, 213995757248, 216114977280, 218229145536, 220338262016, 222442326720, 224541339648, 226635300800, 228724210176, 230808067776,
  232886873600, 234960627648, 237029329920, 239092980416, 241151579136, 243205126080, 245253621248, 247297064640, 249335456256, 251368796096,
  253397084160, 255420320448, 257438504960, 259451637696, 261459718656, 263462747840, 265460725248, 267453650880, 269441524736, 271424346816,
  273402117120, 275374835648, 277342502400, 279305117376, 281262680576, 283215192000, 285162651648, 287105059520, 289042415616, 290974719936,
  292901972480, 294824173248, 296741322240, 298653419456, 300560464896, 302462458560, 304359400448, 306251290560, 308138128896, 310019915456,
  311896650240, 313768333248, 315634964480, 317496543936, 319353071616, 321204547520, 323050971648, 324892344000, 326728664576, 328559933376,
  330386150400, 332207315648, 334023429120, 335834490816, 337640500736, 339441458880, 341237365248, 343028219840, 344814022656, 346594773696,
  348370472960, 350141120448, 351906716160, 353667260096, 355422752256, 357173192640, 358918581248, 360658918080, 362394203136, 364124436416,
  365849617920, 367569747648, 369284825600, 370994851776, 372699826176, 374399748800, 376094619648, 377784438720, 379469206016, 381148921536,
  382823585280, 384493197248, 386157757440, 387817265856, 389471722496, 391121127360, 392765480448, 394404781760, 396039031296, 397668229056,
  399292375040, 400911469248, 402525511680, 404134502336, 405738441216, 407337328320, 408931163648, 410519947200, 412103678976, 413682358976,
  415255987200, 416824563648, 418388088320, 419946561216, 421499982336, 423048351680, 424591669248, 426129935040, 427663149056, 429191311296,
  430714421760, 432232480448, 433745487360, 435253442496, 436756345856, 438254197440, 439746997248, 441234745280, 442717441536, 444195086016,
  445667678720, 447135219648, 448597708800, 450055146176, 451507531776, 452954865600, 454397147648, 455834377920, 457266556416, 458693683136,
  460115758080, 461532781248, 462944752640, 464351672256, 465753540096, 467150356160, 468542120448, 469928832960, 471310493696, 472687102656,
  474058659840, 475425165248, 476786618880, 478143020736, 479494370816, 480840669120, 482181915648, 483518110400, 484849253376, 486175344576,
  487496384000, 488812371648, 490123307520, 491429191616, 492730023936, 494025804480, 495316533248, 496602210240, 497882835456, 499158408896,
  500428930560, 501694400448, 502954818560, 504210184896, 505460499456, 506705762240, 507945973248, 509181132480, 510411239936, 511636295616,
  512856299520, 514071251648, 515281152000, 516486000576, 517685797376, 518880542400, 520070235648, 521254877120, 522434466816, 523609004736,
  524778490880, 525942925248, 527102307840, 528256638656, 529405917696, 530550144960, 531689320448, 532823444160, 533952516096, 535076536256,
  536195504640, 537309421248, 538418286080, 539522099136, 540620860416, 541714569920, 542803227648, 543886833600, 544965387776, 546038890176,
  547107340800, 548170739648, 549229086720, 550282382016, 551330625536, 552373817280, 553411957248, 554445045440, 555473081856, 556496066496,
  557513999360, 558526880448, 559534709760, 560537487296, 561535213056, 562527887040, 563515509248, 564498079680, 565475598336, 566448065216,
  567415480320, 568377843648, 569335155200, 570287414976, 571234622976, 572176779200, 573113883648, 574045936320, 574972937216, 575894886336,
  576811783680, 577723629248, 578630423040, 579532165056, 580428855296, 581320493760, 582207080448, 583088615360, 583965098496, 584836529856,
  585702909440, 586564237248, 587420513280, 588271737536, 589117910016, 589959030720, 590795099648, 591626116800, 592452082176, 593272995776,
  594088857600, 594899667648, 595705425920, 596506132416, 597301787136, 598092390080, 598877941248, 599658440640, 600433888256, 601204284096,
  601969628160, 602729920448, 603485160960, 604235349696, 604980486656, 605720571840, 606455605248, 607185586880, 607910516736, 608630394816,
  609345221120, 610054995648, 610759718400, 611459389376, 612154008576, 612843576000, 613528091648, 614207555520, 614881967616, 615551327936,
  616215636480, 616874893248, 617529098240, 618178251456, 618822352896, 619461402560, 620095400448, 620724346560, 621348240896, 621967083456,
  622580874240, 623189613248, 623793300480, 624391935936, 624985519616, 625574051520, 626157531648, 626735960000, 627309336576, 627877661376,
  628440934400, 628999155648, 629552325120, 630100442816, 630643508736, 631181522880, 631714485248, 632242395840, 632765254656, 633283061696,
  633795816960, 634303520448, 634806172160, 635303772096, 635796320256, 636283816640, 636766261248, 637243654080, 637715995136, 638183284416,
  638645521920, 639102707648, 639554841600, 640001923776, 640443954176, 640880932800, 641312859648, 641739734720, 642161558016, 642578329536,
  642990049280, 643396717248, 643798333440, 644194897856, 644586410496, 644972871360, 645354280448, 645730637760, 646101943296, 646468197056,
  646829399040, 647185549248, 647536647680, 647882694336, 648223689216, 648559632320, 648890523648, 649216363200, 649537150976, 649852886976,
  650163571200, 650469203648, 650769784320, 651065313216, 651355790336, 651641215680, 651921589248, 652196911040, 652467181056, 652732399296,
  652992565760, 653247680448, 653497743360, 653742754496, 653982713856, 654217621440, 654447477248, 654672281280, 654892033536, 655106734016,
  655316382720, 655520979648, 655720524800, 655915018176, 656104459776, 656288849600, 656468187648, 656642473920, 656811708416, 656975891136,
  657135022080, 657289101248, 657438128640, 657582104256, 657721028096, 657854900160, 657983720448, 658107488960, 658226205696, 658339870656,
  658448483840, 658552045248, 658650554880, 658744012736, 658832418816, 658915773120, 658994075648, 659067326400, 659135525376, 659198672576,
  659256768000, 659309811648, 659357803520, 659400743616, 659438631936, 659471468480, 659499253248, 659521986240, 659539667456, 659552296896,
  659559874560, 659562400448, 659559874560, 659552296896, 659539667456, 659521986240, 659499253248, 659471468480, 659438631936, 659400743616,
  659357803520, 659309811648, 659256768000, 659198672576, 659135525376, 659067326400, 658994075648, 658915773120, 658832418816, 658744012736,
  658650554880, 658552045248, 658448483840, 658339870656, 658226205696, 658107488960, 657983720448, 657854900160, 657721028096, 657582104256,
  657438128640, 657289101248, 657135022080, 656975891136, 656811708416, 656642473920, 656468187648, 656288849600, 656104459776, 655915018176,
  655720524800, 655520979648, 655316382720, 655106734016, 654892033536, 654672281280, 654447477248, 654217621440, 653982713856, 653742754496,
  653497743360, 653247680448, 652992565760, 652732399296, 652467181056, 652196911040, 651921589248, 651641215680, 651355790336, 651065313216,
  650769784320, 650469203648, 650163571200, 649852886976, 649537150976, 649216363200, 648890523648, 648559632320, 648223689216, 647882694336,
  647536647680, 647185549248, 646829399040, 646468197056, 646101943296, 645730637760, 645354280448, 644972871360, 644586410496, 644194897856,
  643798333440, 643396717248, 642990049280, 642578329536, 642161558016, 641739734720, 641312859648, 640880932800, 640443954176, 640001923776,
  639554841600, 639102707648, 638645521920, 638183284416, 637715995136, 637243654080, 636766261248, 636283816640, 635796320256, 635303772096,
  634806172160, 634303520448, 633795816960, 633283061696, 632765254656, 632242395840, 631714485248, 631181522880, 630643508736, 630100442816,
  629552325120, 628999155648, 628440934400, 627877661376, 627309336576, 626735960000, 626157531648, 625574051520, 624985519616, 624391935936,
  623793300480, 623189613248, 622580874240, 621967083456, 621348240896, 620724346560, 620095400448, 619461402560, 618822352896, 618178251456,
  617529098240, 616874893248, 616215636480, 615551327936, 614881967616, 614207555520, 613528091648, 612843576000, 612154008576, 611459389376,
  610759718400, 610054995648, 609345221120, 608630394816, 607910516736, 607185586880, 606455605248, 605720571840, 604980486656, 604235349696,
  603485160960, 602729920448, 601969628160, 601204284096, 600433888256, 599658440640, 598877941248, 598092390080, 597301787136, 596506132416,
  595705425920, 594899667648, 594088857600, 593272995776, 592452082176, 591626116800, 590795099648, 589959030720, 589117910016, 588271737536,
  587420513280, 586564237248, 585702909440, 584836529856, 583965098496, 583088615360, 582207080448, 581320493760, 580428855296, 579532165056,
  578630423040, 577723629248, 576811783680, 575894886336, 574972937216, 574045936320, 573113883648, 572176779200, 571234622976, 570287414976,
  569335155200, 568377843648, 567415480320, 566448065216, 565475598336, 564498079680, 563515509248, 562527887040, 561535213056, 560537487296,
  559534709760, 558526880448, 557513999360, 556496066496, 555473081856, 554445045440, 553411957248, 552373817280, 551330625536, 550282382016,
  549229086720, 548170739648, 547107340800, 546038890176, 544965387776, 543886833600, 542803227648, 541714569920, 540620860416, 539522099136,
  538418286080, 537309421248, 536195504640, 535076536256, 533952516096, 532823444160, 531689320448, 530550144960, 529405917696, 528256638656,
  527102307840, 525942925248, 524778490880, 523609004736, 522434466816, 521254877120, 520070235648, 518880542400, 517685797376, 516486000576,
  515281152000, 514071251648, 512856299520, 511636295616, 510411239936, 509181132480, 507945973248, 506705762240, 505460499456, 504210184896,
  502954818560, 501694400448, 500428930560, 499158408896, 497882835456, 496602210240, 495316533248, 494025804480, 492730023936, 491429191616,
  490123307520, 488812371648, 487496384000, 486175344576, 484849253376, 483518110400, 482181915648, 480840669120, 479494370816, 478143020736,
  476786618880, 475425165248, 474058659840, 472687102656, 471310493696, 469928832960, 468542120448, 467150356160, 465753540096, 464351672256,
  462944752640, 461532781248, 460115758080, 458693683136, 457266556416, 455834377920, 454397147648, 452954865600, 451507531776, 450055146176,
  448597708800, 447135219648, 445667678720, 444195086016, 442717441536, 441234745280, 439746997248, 438254197440, 436756345856, 435253442496,
  433745487360, 432232480448, 430714421760, 429191311296, 427663149056, 426129935040, 424591669248, 423048351680, 421499982336, 419946561216,
  418388088320, 416824563648, 415255987200, 413682358976, 412103678976, 410519947200, 408931163648, 407337328320, 405738441216, 404134502336,
  402525511680, 400911469248, 399292375040, 397668229056, 396039031296, 394404781760, 392765480448, 391121127360, 389471722496, 387817265856,
  386157757440, 384493197248, 382823585280, 381148921536, 379469206016, 377784438720, 376094619648, 374399748800, 372699826176, 370994851776,
  369284825600, 367569747648, 365849617920, 364124436416, 362394203136, 360658918080, 358918581248, 357173192640, 355422752256, 353667260096,
  351906716160, 350141120448, 348370472960, 346594773696, 344814022656, 343028219840, 341237365248, 339441458880, 337640500736, 335834490816,
  334023429120, 332207315648, 330386150400, 328559933376, 326728664576, 324892344000, 323050971648, 321204547520, 319353071616, 317496543936,
  315634964480, 313768333248, 311896650240, 310019915456, 308138128896, 306251290560, 304359400448, 302462458560, 300560464896, 298653419456,
  296741322240, 294824173248, 292901972480, 290974719936, 289042415616, 287105059520, 285162651648, 283215192000, 281262680576, 279305117376,
  277342502400, 275374835648, 273402117120, 271424346816, 269441524736, 267453650880, 265460725248, 263462747840, 261459718656, 259451637696,
  257438504960, 255420320448, 253397084160, 251368796096, 249335456256, 247297064640, 245253621248, 243205126080, 241151579136, 239092980416,
  237029329920, 234960627648, 232886873600, 230808067776, 228724210176, 226635300800, 224541339648, 222442326720, 220338262016, 218229145536,
  216114977280, 213995757248, 211871485440, 209742161856, 207607786496, 205468359360, 203323880448, 201174349760, 199019767296, 196860133056,
  194695447040, 192525709248, 190350919680, 188171078336, 185986185216, 183796240320, 181601243648, 179401195200, 177196094976, 174985942976,
  172770739200, 170550483648, 168325176320, 166094817216, 163859406336, 161618943680, 159373429248, 157122863040, 154867245056, 152606575296,
  150340853760, 148070080448, 145794255360, 143513378496, 141227449856, 138936469440, 136640437248, 134339353280, 132033217536, 129722030016,
  127405790720, 125084499648, 122758156800, 120426762176, 118090315776, 115748817600, 113402267648, 111050665920, 108694012416, 106332307136,
  103965550080, 101593741248, 99216880640, 96834968256, 94448004096, 92055988160, 89658920448, 87256800960, 84849629696, 82437406656,
  80020131840, 77597805248, 75170426880, 72737996736, 70300514816, 67857981120, 65410395648, 62957758400, 60500069376, 58037328576,
  55569536000, 53096691648, 50618795520, 48135847616, 45647847936, 43154796480, 40656693248, 38153538240, 35645331456, 33132072896,
  30613762560, 28090400448, 25561986560, 23028520896, 20490003456, 17946434240, 15397813248, 12844140480, 10285415936, 7721639616,
  5152811520, 2578931648, 0]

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
[0, 367865620, 735011735, 1101438345, 1467145450, 1832133049, 2196401143, 2559949732, 2922778816, 3284888395,
  3646278469, 4006949037, 4366900100, 4726131658, 5084643711, 5442436259, 5799509302, 6155862840, 6511496873, 6866411400,
  7220606422, 7574081939, 7926837951, 8278874458, 8630191460, 8980788957, 9330666949, 9679825436, 10028264418, 10375983895,
  10722983867, 11069264334, 11414825296, 11759666753, 12103788705, 12447191152, 12789874094, 13131837531, 13473081463, 13813605890,
  14153410812, 14492496229, 14830862141, 15168508548, 15505435450, 15841642847, 16177130739, 16511899126, 16845948008, 17179277385,
  17511887257, 17843777624, 18174948486, 18505399843, 18835131696, 19164144044, 19492436887, 19820010225, 20146864058, 20472998386,
  20798413209, 21123108527, 21447084340, 21770340648, 22092877451, 22414694749, 22735792543, 23056170832, 23375829616, 23694768895,
  24012988669, 24330488938, 24647269702, 24963330961, 25278672715, 25593294964, 25907197708, 26220380947, 26532844681, 26844588910,
  27155613634, 27465918852, 27775504565, 28084370773, 28392517476, 28699944674, 29006652367, 29312640555, 29617909237, 29922458414,
  30226288086, 30529398253, 30831788914, 31133460070, 31434411721, 31734643866, 32034156506, 32332949641, 32631023270, 32928377394,
  33225012012, 33520927125, 33816122733, 34110598835, 34404355432, 34697392523, 34989710109, 35281308189, 35572186764, 35862345833,
  36151785397, 36440505455, 36728506008, 37015787055, 37302348597, 37588190633, 37873313164, 38157716189, 38441399709, 38724363723,
  39006608232, 39288133235, 39568938733, 39849024726, 40128391213, 40407038195, 40684965671, 40962173642, 41238662108, 41514431069,
  41789480524, 42063810474, 42337420919, 42610311859, 42882483294, 43153935224, 43424667649, 43694680569, 43963973984, 44232547894,
  44500402299, 44767537199, 45033952595, 45299648486, 45564624872, 45828881754, 46092419131, 46355237004, 46617335372, 46878714236,
  47139373595, 47399313450, 47658533800, 47917034646, 48174815988, 48431877826, 48688220159, 48943842988, 49198746313, 49452930134,
  49706394451, 49959139264, 50211164573, 50462470378, 50713056679, 50962923475, 51212070767, 51460498555, 51708206839, 51955195619,
  52201464895, 52447014667, 52691844935, 52935955699, 53179346958, 53422018713, 53663970964, 53905203711, 54145716953, 54385510691,
  54624584924, 54862939653, 55100574877, 55337490597, 55573686812, 55809163522, 56043920727, 56277958427, 56511276622, 56743875312,
  56975754497, 57206914176, 57437354350, 57667075019, 57896076182, 58124357839, 58351919991, 58578762637, 58804885777, 59030289411,
  59254973539, 59478938160, 59702183275, 59924708884, 60146514986, 60367601581, 60587968670, 60807616252, 61026544327, 61244752895,
  61462241956, 61679011510, 61895061557, 62110392096, 62325003128, 62538894653, 62752066670, 62964519180, 63176252182, 63387265677,
  63597559664, 63807134144, 64015989116, 64224124581, 64431540538, 64638236988, 64844213930, 65049471365, 65254009293, 65457827713,
  65660926626, 65863306032, 66064965931, 66265906323, 66466127208, 66665628587, 66864410459, 67062472825, 67259815685, 67456439039,
  67652342887, 67847527229, 68041992066, 68235737398, 68428763225, 68621069547, 68812656364, 69003523677, 69193671486, 69383099791,
  69571808593, 69759797892, 69947067688, 70133617981, 70319448771, 70504560059, 70688951845, 70872624130, 71055576913, 71237810195,
  71419323976, 71600118256, 71780193036, 71959548316, 72138184096, 72316100376, 72493297156, 72669774436, 72845532217, 73020570498,
  73194889280, 73368488563, 73541368347, 73713528632, 73884969418, 74055690705, 74225692493, 74394974781, 74563537570, 74731380860,
  74898504650, 75064908941, 75230593732, 75395559023, 75559804814, 75723331104, 75886137894, 76048225183, 76209592970, 76370241256,
  76530170040, 76689379321, 76847869099, 77005639374, 77162690146, 77319021413, 77474633176, 77629525434, 77783698186, 77937151432,
  78089885172, 78241899405, 78393194130, 78543769347, 78693625055, 78842761254, 78991177943, 79138875122, 79285852790, 79432110946,
  79577649590, 79722468722, 79866568340, 80009948445, 80152609036, 80294550112, 80435771673, 80576273719, 80716056249, 80855119262,
  80993462758, 81131086737, 81267991199, 81404176143, 81539641569, 81674387477, 81808413866, 81941720737, 82074308089, 82206175922,
  82337324236, 82467753032, 82597462309, 82726452067, 82854722307, 82982273028, 83109104231, 83235215917, 83360608085, 83485280736,
  83609233871, 83732467490, 83854981594, 83976776183, 84097851258, 84218206820, 84337842869, 84456759407, 84574956434, 84692433951,
  84809191960, 84925230461, 85040549456, 85155148946, 85269028932, 85382189415, 85494630397, 85606351879, 85717353862, 85827636348,
  85937199338, 86046042834, 86154166837, 86261571349, 86368256371, 86474221905, 86579467952, 86683994514, 86787801593, 86890889190,
  86993257306, 87094905943, 87195835103, 87296044786, 87395534994, 87494305729, 87592356991, 87689688781, 87786301101, 87882193951,
  87977367331, 88071821242, 88165555685, 88258570660, 88350866167, 88442442205, 88533298775, 88623435876, 88712853507, 88801551668,
  88889530357, 88976789574, 89063329317, 89149149585, 89234250376, 89318631689, 89402293521, 89485235871, 89567458736, 89648962114,
  89729746003, 89809810400, 89889155303, 89967780708, 90045686613, 90122873015, 90199339911, 90275087298, 90350115173, 90424423532,
  90498012372, 90570881690, 90643031483, 90714461747, 90785172479, 90855163676, 90924435335, 90992987452, 91060820024, 91127933048,
  91194326521, 91260000440, 91324954802, 91389189605, 91452704846, 91515500522, 91577576630, 91638933169, 91699570136, 91759487529,
  91818685347, 91877163588, 91934922250, 91991961333, 92048280835, 92103880756, 92158761095, 92212921851, 92266363025, 92319084616,
  92371086625, 92422369053, 92472931901, 92522775170, 92571898861, 92620302976, 92667987517, 92714952486, 92761197886, 92806723719,
  92851529989, 92895616699, 92938983853, 92981631454, 93023559507, 93064768017, 93105256988, 93145026425, 93184076334, 93222406720,
  93260017589, 93296908947, 93333080800, 93368533155, 93403266018, 93437279396, 93470573297, 93503147727, 93535002695, 93566138207,
  93596554272, 93626250897, 93655228090, 93683485859, 93711024213, 93737843159, 93763942705, 93789322860, 93813983631, 93837925027,
  93861147055, 93883649723, 93905433039, 93926497010, 93946841643, 93966466945, 93985372923, 94003559582, 94021026929, 94037774969,
  94053803707, 94069113147, 94083703293, 94097574149, 94110725716, 94123157997, 94134870992, 94145864701, 94156139123, 94165694256,
  94174530097, 94182646641, 94190043883, 94196721816, 94202680430, 94207919716, 94212439662, 94216240253, 94219321475, 94221683312,
  94223325745, 94224248757, 94224452327, 94223936436, 94222701062, 94220746185, 94218071782, 94214677831, 94210564310, 94205731196,
  94200178467, 94193906100, 94186914073, 94179202365, 94170770953, 94161619817, 94151748936, 94141158290, 94129847860, 94117817627,
  94105067573, 94091597682, 94077407937, 94062498323, 94046868827, 94030519435, 94013450135, 93995660917, 93977151771, 93957922689,
  93937973664, 93917304691, 93895915764, 93873806881, 93850978040, 93827429241, 93803160485, 93778171774, 93752463113, 93726034507,
  93698885963, 93671017490, 93642429098, 93613120799, 93583092606, 93552344533, 93520876597, 93488688815, 93455781207, 93422153792,
  93387806593, 93352739633, 93316952937, 93280446530, 93243220440, 93205274695, 93166609324, 93127224358, 93087119828, 93046295767,
  93004752209, 92962489188, 92919506739, 92875804898, 92831383703, 92786243190, 92740383398, 92693804366, 92646506132, 92598488736,
  92549752217, 92500296616, 92450121972, 92399228325, 92347615715, 92295284182, 92242233764, 92188464501, 92133976431, 92078769593,
  92022844023, 91966199757, 91908836831, 91850755278, 91791955132, 91732436424, 91672199184, 91611243441, 91549569221, 91487176548,
  91424065445, 91360235932, 91295688027, 91230421745, 91164437098, 91097734095, 91030312742, 90962173042, 90893314994, 90823738593,
  90753443829, 90682430690, 90610699158, 90538249210, 90465080818, 90391193950, 90316588566, 90241264622, 90165222066, 90088460841,
  90010980882, 89932782117, 89853864466, 89774227840, 89693872143, 89612797268, 89531003100, 89448489512, 89365256366, 89281303514,
  89196630795, 89111238034, 89025125042, 88938291615, 88850737533, 88762462558, 88673466469, 88583749064, 88493310159, 88402149585,
  88310267190, 88217662837, 88124336411, 88030287805, 87935516930, 87840023708, 87743808078, 87646869991, 87549209412, 87450826319,
  87351720702, 87251892563, 87151341915, 87050068784, 86948073206, 86845355227, 86741914904, 86637752303, 86532867501, 86427260582,
  86320931640, 86213880777, 86106108103, 85997613735, 85888397799, 85778460426, 85667801754, 85556421928, 85444321098, 85331499421,
  85217957057, 85103694172, 84988710936, 84873007523, 84756584111, 84639440882, 84521578026, 84402995744, 84283694240, 84163673718,
  84042934384, 83921476444, 83799300105, 83676405572, 83552793050, 83428462749, 83303414877, 83177649640, 83051167241, 82923967882,
  82796051760, 82667419069, 82538070001, 82408004743, 82277223478, 82145726385, 82013513636, 81880585400, 81746941839, 81612583110,
  81477509362, 81341720741, 81205217386, 81067999428, 80930066990, 80791420185, 80652059118, 80511983883, 80371194566, 80229691241,
  80087473970, 79944542805, 79800897787, 79656538943, 79511466287, 79365679820, 79219179530, 79071965391, 78924037360, 78775395380,
  78626039377, 78475969259, 78325184917, 78173686224, 78021473034, 77868545181, 77714902480, 77560544723, 77405471681, 77249683102,
  77093178711, 76935958208, 76778021267, 76619367536, 76459996636, 76299908158, 76139101665, 75977576688, 75815332727, 75652369249,
  75488685684, 75324281426, 75159155830, 74993308212, 74826737844, 74659443956, 74491425730, 74322682301, 74153212753, 73983016114,
  73812091355, 73640437388, 73468053059, 73294937145, 73121088350, 72946505300, 72771186536, 72595130506, 72418335560, 72240799936,
  72062521752, 71883498992, 71703729487, 71523210892, 71341940652, 71159920890, 70977153774, 70793641353, 70609385512, 70424388184,
  70238651265, 70052177334, 69864967610, 69677023918, 69488348049, 69298941754, 69108806748, 68917944708, 68726357274, 68534046049,
  68341012553, 68147258314, 67952784821, 67757593528, 67561685849, 67365063161, 67167726754, 66969677930, 66770917951, 66571448042,
  66371269388, 66170383086, 65968790244, 65766491931, 65563489177, 65359782972, 65155374267, 64950263973, 64744452959, 64537942003,
  64330731894, 64122823380, 63914217170, 63704913928, 63494914279, 63284219480, 63072831304, 62860750115, 62647976349, 62434510283,
  62220352149, 62005502252, 61789960733, 61573727687, 61356803894, 61139189350, 60920884003, 60701887753, 60482200452, 60261821902,
  60040751855, 59818990145, 59596536421, 59373390280, 59149551265, 58925019004, 58699792931, 58473872425, 58247256950, 58019945769,
  57791938528, 57563234515, 57333832807, 57103732419, 56872932301, 56641431339, 56409228512, 56176322571, 55942712195, 55708395994,
  55473372505, 55237640362, 55001197949, 54764043570, 54526175449, 54287591992, 54048291391, 53808271350, 53567529903, 53326064895,
  53083873902, 52840954718, 52597304690, 52352921459, 52107802112, 51861943921, 51615343957, 51367999154, 51119906348, 50871062211,
  50621463246, 50371105837, 50119986214, 49868100447, 49615444454, 49362013937, 49107804598, 48852811749, 48597030490, 48340455704,
  48083082036, 47824903879, 47565915364, 47306110331, 47045482318, 46784024534, 46521729921, 46258590923, 45994599565, 45729747420,
  45464025559, 45197424501, 44929934158, 44661543762, 44392241815, 44122015899, 43850852607, 43578737389, 43305654349, 43031586000,
  42756512901, 42480413208, 42203262010, 41925029610, 41646321562, 41367145788, 41087488909, 40807331941, 40526682825, 40245538680,
  39963990202, 39681863090, 39399237631, 39116110812, 38832479581, 38548340842, 38263691458, 37978528246, 37692847981, 37406641487,
  37119911352, 36832654208, 36544866637, 36256545172, 35967686294, 35678280240, 35388329583, 35097830642, 34806779691, 34515172922,
  34223000012, 33930263522, 33636959486, 33343083850, 33048632505, 32753601276, 32457985919, 32161782118, 31864978560, 31567577717,
  31269575051, 30970965943, 30671745693, 30371909520, 30071540330, 29770706501, 29469226695, 29167110524, 28864337709, 28560902750,
  28256815433, 27952054671, 27646614671, 27340584549, 27033863113, 26726444182, 26418321480, 26109488569, 25799938894, 25489665778,
  25178679518, 24866955951, 24554487956, 24241268217, 23927307289, 23612579491, 23297077034, 22980810626, 22663753329, 22345954336,
  22027366788, 21707962429, 21387732254, 21066666985, 20744757126, 20422013787, 20098406057, 19773923654, 19448556038, 19122292328,
  18795143836, 18467076548, 18138078607, 17808137825, 17477275944, 17145463814, 16812636052, 16478833206, 16144028804, 15808185731,
  15471329846, 15133400989, 14794434584, 14454356236, 14113187146, 13770898522, 13427469541, 13082884293, 12737118505, 12390146700,
  12041949981, 11692504713, 11341786396, 10989771306, 10636427132, 10281749838, 9925684093, 9568198068, 9209258205, 8848828770,
  8486871568, 8123346819, 7758210968, 7391418590, 7022920346, 6652674790, 6280610058, 5906664352, 5530770643, 5152855409,
  4772837961, 4390629874, 4006132586, 3619240537, 3229822632, 2837737906, 2442824257, 2044892099, 1643718911, 1239033033,
  830502687, 417707406, 0]

private def eVec130 : List Nat :=
[0, 3756701, 7510274, 11260685, 15007900, 18751887, 22492611, 26230040, 29964141, 33694879,
  37422223, 41146140, 44866595, 48583557, 52296993, 56006869, 59713154, 63415814, 67114817, 70810131,
  74501722, 78189560, 81873610, 85553841, 89230222, 92902719, 96571300, 100235934, 103896589, 107553232,
  111205833, 114854359, 118498778, 122139059, 125775170, 129407081, 133034758, 136658172, 140277291, 143892083,
  147502518, 151108564, 154710190, 158307366, 161900060, 165488242, 169071880, 172650945, 176225406, 179795232,
  183360392, 186920857, 190476596, 194027578, 197573773, 201115153, 204651685, 208183341, 211710090, 215231903,
  218748749, 222260600, 225767425, 229269196, 232765882, 236257454, 239743883, 243225139, 246701194, 250172018,
  253637583, 257097858, 260552816, 264002428, 267446665, 270885498, 274318899, 277746839, 281169289, 284586222,
  287997610, 291403423, 294803634, 298198214, 301587137, 304970373, 308347896, 311719677, 315085689, 318445904,
  321800294, 325148833, 328491492, 331828246, 335159065, 338483925, 341802796, 345115653, 348422468, 351723215,
  355017867, 358306398, 361588780, 364864988, 368134994, 371398774, 374656300, 377907546, 381152487, 384391096,
  387623347, 390849215, 394068674, 397281699, 400488263, 403688341, 406881908, 410068938, 413249407, 416423290,
  419590560, 422751193, 425905165, 429052450, 432193024, 435326862, 438453939, 441574231, 444687715, 447794364,
  450894156, 453987066, 457073070, 460152144, 463224264, 466289406, 469347548, 472398664, 475442732, 478479728,
  481509629, 484532412, 487548053, 490556530, 493557818, 496551896, 499538741, 502518330, 505490640, 508455648,
  511413333, 514363672, 517306642, 520242222, 523170389, 526091121, 529004396, 531910193, 534808490, 537699264,
  540582496, 543458162, 546326242, 549186714, 552039557, 554884750, 557722273, 560552103, 563374220, 566188604,
  568995234, 571794089, 574585148, 577368392, 580143800, 582911352, 585671028, 588422807, 591166670, 593902597,
  596630568, 599350564, 602062565, 604766551, 607462504, 610150403, 612830230, 615501966, 618165591, 620821088,
  623468435, 626107617, 628738612, 631361404, 633975973, 636582302, 639180372, 641770164, 644351661, 646924845,
  649489698, 652046203, 654594340, 657134094, 659665446, 662188380, 664702876, 667208920, 669706493, 672195578,
  674676159, 677148219, 679611740, 682066707, 684513103, 686950911, 689380115, 691800698, 694212646, 696615941,
  699010567, 701396510, 703773752, 706142278, 708502074, 710853122, 713195409, 715528918, 717853635, 720169543,
  722476630, 724774878, 727064275, 729344804, 731616452, 733879203, 736133044, 738377960, 740613938, 742840961,
  745059018, 747268094, 749468174, 751659246, 753841296, 756014310, 758178275, 760333177, 762479003, 764615741,
  766743376, 768861896, 770971289, 773071541, 775162640, 777244574, 779317329, 781380894, 783435256, 785480403,
  787516323, 789543004, 791560435, 793568603, 795567497, 797557105, 799537416, 801508418, 803470100, 805422452,
  807365461, 809299118, 811223410, 813138328, 815043860, 816939997, 818826727, 820704040, 822571927, 824430376,
  826279377, 828118922, 829948999, 831769599, 833580713, 835382330, 837174442, 838957038, 840730110, 842493649,
  844247645, 845992089, 847726973, 849452287, 851168023, 852874173, 854570727, 856257678, 857935017, 859602736,
  861260827, 862909282, 864548093, 866177252, 867796751, 869406583, 871006741, 872597216, 874178002, 875749092,
  877310478, 878862153, 880404111, 881936344, 883458847, 884971611, 886474631, 887967901, 889451413, 890925163,
  892389143, 893843348, 895287772, 896722408, 898147252, 899562297, 900967539, 902362971, 903748589, 905124386,
  906490359, 907846501, 909192809, 910529277, 911855900, 913172674, 914479594, 915776657, 917063856, 918341189,
  919608651, 920866239, 922113947, 923351773, 924579712, 925797761, 927005917, 928204175, 929392533, 930570987,
  931739535, 932898172, 934046897, 935185706, 936314596, 937433565, 938542610, 939641729, 940730920, 941810180,
  942879506, 943938897, 944988351, 946027866, 947057441, 948077072, 949086760, 950086502, 951076296, 952056143,
  953026040, 953985986, 954935980, 955876022, 956806110, 957726244, 958636423, 959536646, 960426914, 961307225,
  962177580, 963037979, 963888420, 964728905, 965559433, 966380005, 967190621, 967991281, 968781987, 969562737,
  970333534, 971094377, 971845269, 972586209, 973317199, 974038240, 974749333, 975450480, 976141681, 976822940,
  977494256, 978155633, 978807071, 979448573, 980080140, 980701776, 981313481, 981915258, 982507110, 983089040,
  983661048, 984223140, 984775316, 985317580, 985849935, 986372384, 986884930, 987387576, 987880326, 988363182,
  988836149, 989299231, 989752429, 990195750, 990629196, 991052771, 991466479, 991870325, 992264313, 992648447,
  993022731, 993387171, 993741770, 994086534, 994421466, 994746573, 995061859, 995367328, 995662987, 995948841,
  996224894, 996491152, 996747621, 996994307, 997231214, 997458350, 997675719, 997883328, 998081182, 998269289,
  998447653, 998616282, 998775182, 998924360, 999063821, 999193573, 999313622, 999423976, 999524641, 999615624,
  999696933, 999768574, 999830555, 999882884, 999925567, 999958612, 999982028, 999995821, 1000000000, 999994572,
  999979546, 999954929, 999920730, 999876956, 999823617, 999760720, 999688275, 999606289, 999514772, 999413731,
  999303177, 999183118, 999053562, 998914519, 998765998, 998608009, 998440560, 998263661, 998077322, 997881552,
  997676360, 997461757, 997237752, 997004356, 996761577, 996509426, 996247914, 995977050, 995696845, 995407308,
  995108452, 994800285, 994482818, 994156063, 993820030, 993474729, 993120172, 992756369, 992383332, 992001072,
  991609600, 991208926, 990799063, 990380022, 989951814, 989514451, 989067945, 988612306, 988147548, 987673682,
  987190720, 986698674, 986197556, 985687378, 985168153, 984639893, 984102610, 983556317, 983001027, 982436752,
  981863505, 981281299, 980690147, 980090062, 979481056, 978863144, 978236338, 977600652, 976956100, 976302693,
  975640447, 974969375, 974289491, 973600808, 972903341, 972197102, 971482108, 970758370, 970025905, 969284725,
  968534846, 967776282, 967009047, 966233156, 965448624, 964655465, 963853695, 963043327, 962224378, 961396861,
  960560793, 959716188, 958863062, 958001430, 957131308, 956252710, 955365653, 954470152, 953566222, 952653881,
  951733142, 950804023, 949866539, 948920706, 947966540, 947004058, 946033276, 945054209, 944066875, 943071289,
  942067469, 941055431, 940035191, 939006765, 937970172, 936925427, 935872548, 934811550, 933742452, 932665270,
  931580022, 930486723, 929385393, 928276047, 927158703, 926033379, 924900091, 923758858, 922609697, 921452625,
  920287660, 919114819, 917934121, 916745583, 915549222, 914345058, 913133106, 911913387, 910685916, 909450714,
  908207796, 906957183, 905698891, 904432939, 903159345, 901878127, 900589305, 899292895, 897988918, 896677389,
  895358330, 894031757, 892697690, 891356146, 890007145, 888650706, 887286846, 885915584, 884536940, 883150933,
  881757579, 880356900, 878948913, 877533637, 876111092, 874681296, 873244268, 871800027, 870348594, 868889986,
  867424225, 865951329, 864471318, 862984213, 861490033, 859988799, 858480530, 856965248, 855442973, 853913725,
  852377525, 850834393, 849284352, 847727421, 846163622, 844592976, 843015503, 841431226, 839840166, 838242344,
  836637782, 835026501, 833408523, 831783869, 830152562, 828514623, 826870074, 825218937, 823561235, 821896988,
  820226220, 818548952, 816865207, 815175007, 813478374, 811775330, 810065898, 808350100, 806627959, 804899497,
  803164737, 801423700, 799676410, 797922890, 796163161, 794397247, 792625169, 790846952, 789062616, 787272186,
  785475684, 783673131, 781864552, 780049969, 778229405, 776402881, 774570422, 772732050, 770887787, 769037656,
  767181681, 765319883, 763452285, 761578911, 759699783, 757814924, 755924356, 754028102, 752126185, 750218627,
  748305451, 746386680, 744462337, 742532443, 740597022, 738656096, 736709688, 734757820, 732800515, 730837795,
  728869682, 726896200, 724917370, 722933216, 720943758, 718949020, 716949024, 714943793, 712933347, 710917710,
  708896904, 706870951, 704839873, 702803692, 700762431, 698716110, 696664752, 694608379, 692547014, 690480676,
  688409390, 686333175, 684252055, 682166050, 680075183, 677979474, 675878946, 673773619, 671663516, 669548658,
  667429065, 665304761, 663175764, 661042098, 658903783, 656760840, 654613290, 652461154, 650304454, 648143210,
  645977443, 643807173, 641632422, 639453211, 637269559, 635081501, 632889072, 630692304, 628491230, 626285885,
  624076301, 621862511, 619644546, 617422440, 615196223, 612965928, 610731585, 608493227, 606250883, 604004585,
  601754363, 599500248, 597242268, 594980454, 592714836, 590445442, 588172301, 585895443, 583614896, 581330689,
  579042849, 576751405, 574456384, 572157813, 569855721, 567550134, 565241079, 562928582, 560612671, 558293372,
  555970709, 553644711, 551315401, 548982805, 546646950, 544307859, 541965559, 539620072, 537271425, 534919640,
  532564744, 530206758, 527845708, 525481616, 523114507, 520744402, 518371326, 515995302, 513616351, 511234496,
  508849760, 506462165, 504071733, 501678486, 499282445, 496883631, 494482067, 492077774, 489670771, 487261081,
  484848723, 482433719, 480016089, 477595852, 475173030, 472747641, 470319706, 467889244, 465456275, 463020817,
  460582891, 458142515, 455699707, 453254487, 450806873, 448356884, 445904538, 443449852, 440992846, 438533536,
  436071941, 433608078, 431141964, 428673618, 426203055, 423730293, 421255350, 418778241, 416298984, 413817594,
  411334089, 408848485, 406360797, 403871042, 401379236, 398885395, 396389533, 393891667, 391391813, 388889985,
  386386198, 383880468, 381372809, 378863237, 376351766, 373838411, 371323187, 368806106, 366287185, 363766437,
  361243876, 358719516, 356193370, 353665454, 351135780, 348604361, 346071212, 343536345, 340999774, 338461512,
  335921572, 333379966, 330836708, 328291811, 325746914, 323202017, 320657120, 318112223, 315567326, 313022429,
  310477532, 307932635, 305387738, 302842841, 300297944, 297753047, 295208150, 292663253, 290118356, 287573459,
  285028562, 282483665, 279938768, 277393871, 274848974, 272304077, 269759180, 267214283, 264669386, 262124489,
  259579592, 257034695, 254489798, 251944901, 249400004, 246855106, 244310208, 241765310, 239220412, 236675514,
  234130616, 231585718, 229040820, 226495922, 223951024, 221406126, 218861228, 216316330, 213771432, 211226534,
  208681636, 206136738, 203591840, 201046942, 198502044, 195957146, 193412248, 190867350, 188322452, 185777554,
  183232656, 180687758, 178142860, 175597962, 173053064, 170508166, 167963268, 165418370, 162873472, 160328574,
  157783676, 155238778, 152693880, 150148982, 147604084, 145059186, 142514288, 139969390, 137424492, 134879594,
  132334696, 129789798, 127244900, 124700002, 122155104, 119610206, 117065308, 114520410, 111975512, 109430614,
  106885716, 104340818, 101795920, 99251022, 96706124, 94161226, 91616328, 89071430, 86526532, 83981634,
  81436736, 78891838, 76346940, 73802042, 71257144, 68712246, 66167348, 63622450, 61077552, 58532654,
  55987756, 53442858, 50897960, 48353062, 45808164, 43263266, 40718368, 38173470, 35628572, 33083674,
  30538776, 27993878, 25448980, 22904082, 20359184, 17814286, 15269388, 12724490, 10179592, 7634694,
  5089796, 2544898, 0]

private def u130 : List Nat :=
[0, 367865621, 735011736, 1101438346, 1467145451, 1832133050, 2196401144, 2559949733, 2922778818, 3284888397,
  3646278471, 4006949039, 4366900102, 4726131660, 5084643713, 5442436261, 5799509305, 6155862843, 6511496876, 6866411403,
  7220606425, 7574081942, 7926837954, 8278874461, 8630191464, 8980788961, 9330666953, 9679825440, 10028264422, 10375983899,
  10722983871, 11069264338, 11414825301, 11759666758, 12103788710, 12447191157, 12789874099, 13131837536, 13473081468, 13813605895,
  14153410818, 14492496235, 14830862147, 15168508554, 15505435456, 15841642853, 16177130745, 16511899132, 16845948014, 17179277392,
  17511887264, 17843777631, 18174948493, 18505399850, 18835131703, 19164144051, 19492436894, 19820010233, 20146864066, 20472998394,
  20798413217, 21123108535, 21447084348, 21770340656, 22092877459, 22414694758, 22735792552, 23056170841, 23375829625, 23694768904,
  24012988678, 24330488947, 24647269711, 24963330970, 25278672725, 25593294974, 25907197718, 26220380957, 26532844691, 26844588920,
  27155613644, 27465918862, 27775504576, 28084370784, 28392517487, 28699944685, 29006652378, 29312640566, 29617909248, 29922458425,
  30226288097, 30529398265, 30831788926, 31133460082, 31434411733, 31734643878, 32034156518, 32332949653, 32631023282, 32928377406,
  33225012025, 33520927138, 33816122746, 34110598848, 34404355445, 34697392536, 34989710122, 35281308202, 35572186777, 35862345847,
  36151785411, 36440505469, 36728506022, 37015787069, 37302348611, 37588190647, 37873313178, 38157716203, 38441399724, 38724363738,
  39006608247, 39288133250, 39568938748, 39849024741, 40128391228, 40407038210, 40684965686, 40962173658, 41238662124, 41514431085,
  41789480540, 42063810490, 42337420935, 42610311875, 42882483310, 43153935240, 43424667665, 43694680586, 43963974001, 44232547911,
  44500402316, 44767537216, 45033952612, 45299648503, 45564624889, 45828881771, 46092419148, 46355237022, 46617335390, 46878714254,
  47139373613, 47399313468, 47658533818, 47917034664, 48174816006, 48431877844, 48688220177, 48943843007, 49198746332, 49452930153,
  49706394470, 49959139283, 50211164592, 50462470397, 50713056698, 50962923494, 51212070786, 51460498575, 51708206859, 51955195639,
  52201464915, 52447014687, 52691844955, 52935955719, 53179346978, 53422018733, 53663970984, 53905203732, 54145716974, 54385510712,
  54624584945, 54862939674, 55100574898, 55337490618, 55573686833, 55809163543, 56043920748, 56277958448, 56511276644, 56743875334,
  56975754519, 57206914198, 57437354372, 57667075041, 57896076204, 58124357861, 58351920013, 58578762659, 58804885799, 59030289433,
  59254973562, 59478938183, 59702183298, 59924708907, 60146515009, 60367601604, 60587968693, 60807616275, 61026544350, 61244752918,
  61462241979, 61679011534, 61895061581, 62110392120, 62325003152, 62538894677, 62752066694, 62964519204, 63176252206, 63387265701,
  63597559688, 63807134168, 64015989140, 64224124606, 64431540563, 64638237013, 64844213955, 65049471390, 65254009318, 65457827738,
  65660926651, 65863306057, 66064965956, 66265906348, 66466127233, 66665628612, 66864410485, 67062472851, 67259815711, 67456439065,
  67652342913, 67847527255, 68041992092, 68235737424, 68428763251, 68621069573, 68812656390, 69003523703, 69193671512, 69383099817,
  69571808620, 69759797919, 69947067715, 70133618008, 70319448798, 70504560086, 70688951872, 70872624157, 71055576940, 71237810222,
  71419324003, 71600118283, 71780193063, 71959548343, 72138184124, 72316100404, 72493297184, 72669774464, 72845532245, 73020570526,
  73194889308, 73368488591, 73541368375, 73713528660, 73884969446, 74055690733, 74225692521, 74394974809, 74563537598, 74731380889,
  74898504679, 75064908970, 75230593761, 75395559052, 75559804843, 75723331133, 75886137923, 76048225212, 76209592999, 76370241285,
  76530170069, 76689379350, 76847869128, 77005639403, 77162690175, 77319021442, 77474633206, 77629525464, 77783698216, 77937151462,
  78089885202, 78241899435, 78393194160, 78543769377, 78693625085, 78842761284, 78991177973, 79138875152, 79285852820, 79432110976,
  79577649620, 79722468752, 79866568370, 80009948475, 80152609067, 80294550143, 80435771704, 80576273750, 80716056280, 80855119293,
  80993462789, 81131086768, 81267991230, 81404176174, 81539641600, 81674387508, 81808413897, 81941720768, 82074308120, 82206175953,
  82337324267, 82467753063, 82597462340, 82726452098, 82854722339, 82982273060, 83109104263, 83235215949, 83360608117, 83485280768,
  83609233903, 83732467522, 83854981626, 83976776215, 84097851290, 84218206852, 84337842901, 84456759439, 84574956466, 84692433983,
  84809191992, 84925230493, 85040549488, 85155148978, 85269028964, 85382189447, 85494630429, 85606351911, 85717353894, 85827636381,
  85937199371, 86046042867, 86154166870, 86261571382, 86368256404, 86474221938, 86579467985, 86683994547, 86787801626, 86890889223,
  86993257339, 87094905976, 87195835136, 87296044819, 87395535027, 87494305762, 87592357024, 87689688814, 87786301134, 87882193984,
  87977367364, 88071821275, 88165555718, 88258570693, 88350866200, 88442442238, 88533298808, 88623435909, 88712853540, 88801551701,
  88889530390, 88976789608, 89063329351, 89149149619, 89234250410, 89318631723, 89402293555, 89485235905, 89567458770, 89648962148,
  89729746037, 89809810434, 89889155337, 89967780742, 90045686647, 90122873049, 90199339945, 90275087332, 90350115207, 90424423566,
  90498012406, 90570881724, 90643031517, 90714461781, 90785172513, 90855163710, 90924435369, 90992987486, 91060820058, 91127933082,
  91194326555, 91260000474, 91324954836, 91389189639, 91452704880, 91515500556, 91577576664, 91638933203, 91699570170, 91759487563,
  91818685381, 91877163622, 91934922284, 91991961367, 92048280869, 92103880790, 92158761129, 92212921885, 92266363059, 92319084650,
  92371086659, 92422369087, 92472931935, 92522775204, 92571898895, 92620303010, 92667987551, 92714952520, 92761197920, 92806723753,
  92851530023, 92895616733, 92938983887, 92981631488, 93023559541, 93064768051, 93105257022, 93145026459, 93184076368, 93222406754,
  93260017623, 93296908981, 93333080834, 93368533189, 93403266052, 93437279430, 93470573331, 93503147761, 93535002729, 93566138241,
  93596554306, 93626250931, 93655228124, 93683485893, 93711024247, 93737843193, 93763942739, 93789322894, 93813983665, 93837925061,
  93861147089, 93883649757, 93905433073, 93926497044, 93946841677, 93966466979, 93985372957, 94003559616, 94021026963, 94037775003,
  94053803741, 94069113181, 94083703327, 94097574183, 94110725750, 94123158031, 94134871026, 94145864735, 94156139157, 94165694290,
  94174530131, 94182646675, 94190043917, 94196721850, 94202680464, 94207919750, 94212439696, 94216240287, 94219321509, 94221683346,
  94223325779, 94224248791, 94224452361, 94223936470, 94222701096, 94220746219, 94218071816, 94214677865, 94210564344, 94205731230,
  94200178501, 94193906134, 94186914107, 94179202399, 94170770987, 94161619851, 94151748970, 94141158324, 94129847894, 94117817661,
  94105067607, 94091597716, 94077407971, 94062498357, 94046868861, 94030519469, 94013450169, 93995660951, 93977151805, 93957922723,
  93937973698, 93917304725, 93895915798, 93873806915, 93850978074, 93827429275, 93803160519, 93778171808, 93752463146, 93726034540,
  93698885996, 93671017523, 93642429131, 93613120832, 93583092639, 93552344566, 93520876630, 93488688848, 93455781240, 93422153825,
  93387806626, 93352739666, 93316952970, 93280446563, 93243220473, 93205274728, 93166609357, 93127224391, 93087119861, 93046295800,
  93004752242, 92962489221, 92919506772, 92875804931, 92831383736, 92786243223, 92740383431, 92693804399, 92646506165, 92598488769,
  92549752250, 92500296648, 92450122004, 92399228357, 92347615747, 92295284214, 92242233796, 92188464533, 92133976463, 92078769625,
  92022844055, 91966199789, 91908836863, 91850755310, 91791955164, 91732436456, 91672199216, 91611243473, 91549569253, 91487176580,
  91424065477, 91360235964, 91295688059, 91230421777, 91164437130, 91097734127, 91030312774, 90962173074, 90893315025, 90823738624,
  90753443860, 90682430721, 90610699189, 90538249241, 90465080849, 90391193981, 90316588597, 90241264653, 90165222097, 90088460872,
  90010980913, 89932782148, 89853864497, 89774227871, 89693872174, 89612797299, 89531003131, 89448489543, 89365256397, 89281303545,
  89196630825, 89111238064, 89025125072, 88938291645, 88850737563, 88762462588, 88673466499, 88583749094, 88493310189, 88402149615,
  88310267220, 88217662867, 88124336441, 88030287835, 87935516960, 87840023738, 87743808108, 87646870021, 87549209442, 87450826349,
  87351720731, 87251892592, 87151341944, 87050068813, 86948073235, 86845355256, 86741914933, 86637752332, 86532867530, 86427260611,
  86320931669, 86213880806, 86106108132, 85997613764, 85888397828, 85778460455, 85667801783, 85556421957, 85444321127, 85331499449,
  85217957085, 85103694200, 84988710964, 84873007551, 84756584139, 84639440910, 84521578054, 84402995772, 84283694268, 84163673746,
  84042934412, 83921476472, 83799300133, 83676405600, 83552793078, 83428462777, 83303414904, 83177649667, 83051167268, 82923967909,
  82796051787, 82667419096, 82538070028, 82408004770, 82277223505, 82145726412, 82013513663, 81880585427, 81746941866, 81612583137,
  81477509389, 81341720768, 81205217412, 81067999454, 80930067016, 80791420211, 80652059144, 80511983909, 80371194592, 80229691267,
  80087473996, 79944542831, 79800897813, 79656538969, 79511466313, 79365679846, 79219179556, 79071965416, 78924037385, 78775395405,
  78626039402, 78475969284, 78325184942, 78173686249, 78021473059, 77868545206, 77714902505, 77560544748, 77405471706, 77249683127,
  77093178736, 76935958233, 76778021291, 76619367560, 76459996660, 76299908182, 76139101689, 75977576712, 75815332751, 75652369273,
  75488685708, 75324281450, 75159155854, 74993308236, 74826737868, 74659443980, 74491425753, 74322682324, 74153212776, 73983016137,
  73812091378, 73640437411, 73468053082, 73294937168, 73121088373, 72946505323, 72771186559, 72595130529, 72418335583, 72240799959,
  72062521774, 71883499014, 71703729509, 71523210914, 71341940674, 71159920912, 70977153796, 70793641375, 70609385534, 70424388206,
  70238651287, 70052177356, 69864967632, 69677023939, 69488348070, 69298941775, 69108806769, 68917944729, 68726357295, 68534046070,
  68341012574, 68147258335, 67952784842, 67757593549, 67561685870, 67365063182, 67167726774, 66969677950, 66770917971, 66571448062,
  66371269408, 66170383106, 65968790264, 65766491951, 65563489197, 65359782992, 65155374287, 64950263993, 64744452979, 64537942022,
  64330731913, 64122823399, 63914217189, 63704913947, 63494914298, 63284219499, 63072831323, 62860750134, 62647976368, 62434510302,
  62220352168, 62005502271, 61789960751, 61573727705, 61356803912, 61139189368, 60920884021, 60701887771, 60482200470, 60261821920,
  60040751873, 59818990163, 59596536439, 59373390298, 59149551282, 58925019021, 58699792948, 58473872442, 58247256967, 58019945786,
  57791938545, 57563234532, 57333832824, 57103732436, 56872932318, 56641431356, 56409228528, 56176322587, 55942712211, 55708396010,
  55473372521, 55237640378, 55001197965, 54764043586, 54526175465, 54287592008, 54048291407, 53808271366, 53567529918, 53326064910,
  53083873917, 52840954733, 52597304705, 52352921474, 52107802127, 51861943936, 51615343972, 51367999169, 51119906363, 50871062226,
  50621463260, 50371105851, 50119986228, 49868100461, 49615444468, 49362013951, 49107804612, 48852811763, 48597030504, 48340455718,
  48083082050, 47824903893, 47565915377, 47306110344, 47045482331, 46784024547, 46521729934, 46258590936, 45994599578, 45729747433,
  45464025572, 45197424514, 44929934171, 44661543775, 44392241827, 44122015911, 43850852619, 43578737401, 43305654361, 43031586012,
  42756512913, 42480413220, 42203262022, 41925029622, 41646321574, 41367145799, 41087488920, 40807331952, 40526682836, 40245538691,
  39963990213, 39681863101, 39399237642, 39116110823, 38832479592, 38548340853, 38263691469, 37978528256, 37692847991, 37406641497,
  37119911362, 36832654218, 36544866647, 36256545182, 35967686304, 35678280250, 35388329593, 35097830652, 34806779700, 34515172931,
  34223000021, 33930263531, 33636959495, 33343083859, 33048632514, 32753601285, 32457985928, 32161782127, 31864978569, 31567577726,
  31269575059, 30970965951, 30671745701, 30371909528, 30071540338, 29770706509, 29469226703, 29167110532, 28864337717, 28560902758,
  28256815441, 27952054679, 27646614678, 27340584556, 27033863120, 26726444189, 26418321487, 26109488576, 25799938901, 25489665785,
  25178679525, 24866955958, 24554487963, 24241268223, 23927307295, 23612579497, 23297077040, 22980810632, 22663753335, 22345954342,
  22027366794, 21707962435, 21387732260, 21066666991, 20744757132, 20422013792, 20098406062, 19773923659, 19448556043, 19122292333,
  18795143841, 18467076553, 18138078612, 17808137830, 17477275949, 17145463819, 16812636056, 16478833210, 16144028808, 15808185735,
  15471329850, 15133400993, 14794434588, 14454356240, 14113187150, 13770898526, 13427469545, 13082884297, 12737118508, 12390146703,
  12041949984, 11692504716, 11341786399, 10989771309, 10636427135, 10281749841, 9925684096, 9568198071, 9209258208, 8848828772,
  8486871570, 8123346821, 7758210970, 7391418592, 7022920348, 6652674792, 6280610060, 5906664354, 5530770645, 5152855411,
  4772837963, 4390629875, 4006132587, 3619240538, 3229822633, 2837737907, 2442824258, 2044892100, 1643718912, 1239033034,
  830502688, 417707407, 0]

private def c169_out : List Nat :=
[0, 346316393, 691996851, 1037041091, 1381448832, 1725219794, 2068353696, 2410850259, 2752709204, 3093930254,
  3434513131, 3774457559, 4113763261, 4452429963, 4790457390, 5127845268, 5464593325, 5800701287, 6136168884, 6470995844,
  6805181897, 7138726773, 7471630203, 7803891919, 8135511654, 8466489140, 8796824112, 9126516304, 9455565451, 9783971289,
  10111733555, 10438851986, 10765326320, 11091156296, 11416341653, 11740882131, 12064777471, 12388027415, 12710631704, 13032590081,
  13353902290, 13674568075, 13994587181, 14313959353, 14632684337, 14950761881, 15268191731, 15584973637, 15901107347, 16216592610,
  16531429177, 16845616799, 17159155228, 17472044216, 17784283516, 18095872882, 18406812068, 18717100829, 19026738921, 19335726100,
  19644062123, 19951746748, 20258779733, 20565160838, 20870889822, 21175966445, 21480390469, 21784161656, 22087279767, 22389744566,
  22691555817, 22992713284, 23293216732, 23593065927, 23892260635, 24190800624, 24488685661, 24785915514, 25082489953, 25378408747,
  25673671667, 25968278483, 26262228968, 26555522893, 26848160032, 27140140158, 27431463046, 27722128471, 28012136208, 28301486034,
  28590177725, 28878211059, 29165585815, 29452301771, 29738358707, 30023756403, 30308494639, 30592573198, 30875991861, 31158750411,
  31440848632, 31722286308, 32003063223, 32283179163, 32562633914, 32841427262, 33119558995, 33397028900, 33673836766, 33949982383,
  34225465540, 34500286028, 34774443637, 35047938160, 35320769389, 35592937117, 35864441137, 36135281244, 36405457233, 36674968899,
  36943816039, 37211998449, 37479515926, 37746368269, 38012555276, 38278076747, 38542932481, 38807122280, 39070645944, 39333503275,
  39595694075, 39857218147, 40118075295, 40378265323, 40637788036, 40896643240, 41154830740, 41412350343, 41669201857, 41925385089,
  42180899847, 42435745941, 42689923180, 42943431375, 43196270336, 43448439875, 43699939804, 43950769935, 44200930082, 44450420058,
  44699239678, 44947388757, 45194867110, 45441674553, 45687810903, 45933275977, 46178069593, 46422191570, 46665641726, 46908419881,
  47150525855, 47391959469, 47632720543, 47872808900, 48112224362, 48350966752, 48589035893, 48826431610, 49063153727, 49299202069,
  49534576462, 49769276732, 50003302706, 50236654211, 50469331075, 50701333127, 50932660195, 51163312109, 51393288700, 51622589798,
  51851215234, 52079164840, 52306438448, 52533035891, 52758957002, 52984201615, 53208769565, 53432660687, 53655874816, 53878411788,
  54100271440, 54321453609, 54541958133, 54761784850, 54980933599, 55199404219, 55417196550, 55634310432, 55850745706, 56066502214,
  56281579798, 56495978300, 56709697564, 56922737433, 57135097751, 57346778363, 57557779114, 57768099850, 57977740417, 58186700661,
  58394980431, 58602579574, 58809497938, 59015735373, 59221291728, 59426166853, 59630360599, 59833872816, 60036703357, 60238852073,
  60440318817, 60641103442, 60841205802, 61040625752, 61239363146, 61437417839, 61634789687, 61831478547, 62027484275, 62222806729,
  62417445767, 62611401247, 62804673028, 62997260970, 63189164932, 63380384775, 63570920360, 63760771549, 63949938203, 64138420185,
  64326217359, 64513329587, 64699756734, 64885498664, 65070555242, 65254926333, 65438611804, 65621611521, 65803925351, 65985553161,
  66166494819, 66346750194, 66526319154, 66705201568, 66883397307, 67060906240, 67237728238, 67413863172, 67589310913, 67764071333,
  67938144304, 68111529699, 68284227391, 68456237254, 68627559161, 68798192987, 68968138606, 69137395893, 69305964723, 69473844972,
  69641036517, 69807539233, 69973352998, 70138477688, 70302913181, 70466659355, 70629716089, 70792083260, 70953760748, 71114748432,
  71275046192, 71434653908, 71593571460, 71751798729, 71909335596, 72066181942, 72222337649, 72377802600, 72532576677, 72686659763,
  72840051742, 72992752497, 73144761912, 73296079872, 73446706262, 73596640967, 73745883873, 73894434866, 74042293832, 74189460658,
  74335935232, 74481717441, 74626807174, 74771204319, 74914908765, 75057920402, 75200239119, 75341864807, 75482797357, 75623036660,
  75762582607, 75901435091, 76039594004, 76177059240, 76313830692, 76449908254, 76585291820, 76719981285, 76853976545, 76987277496,
  77119884034, 77251796057, 77383013461, 77513536144, 77643364005, 77772496943, 77900934857, 78028677647, 78155725214, 78282077458,
  78407734281, 78532695584, 78656961270, 78780531242, 78903405403, 79025583657, 79147065909, 79267852064, 79387942027, 79507335703,
  79626033000, 79744033824, 79861338082, 79977945683, 80093856534, 80209070545, 80323587624, 80437407682, 80550530629, 80662956375,
  80774684831, 80885715909, 80996049521, 81105685580, 81214623998, 81322864688, 81430407564, 81537252540, 81643399530, 81748848449,
  81853599212, 81957651735, 82061005933, 82163661722, 82265619019, 82366877740, 82467437802, 82567299122, 82666461618, 82764925207,
  82862689807, 82959755335, 83056121710, 83151788850, 83246756673, 83341025097, 83434594040, 83527463421, 83619633158, 83711103170,
  83801873374, 83891943689, 83981314032, 84069984321, 84157954474, 84245224407, 84331794038, 84417663282, 84502832056, 84587300275,
  84671067854, 84754134707, 84836500748, 84918165892, 84999130052, 85079393142, 85158955075, 85237815765, 85315975125, 85393433069,
  85470189510, 85546244362, 85621597538, 85696248953, 85770198522, 85843446159, 85915991780, 85987835300, 86058976635, 86129415701,
  86199152415, 86268186695, 86336518459, 86404147626, 86471074115, 86537297846, 86602818740, 86667636718, 86731751702, 86795163615,
  86857872381, 86919877924, 86981180169, 87041779043, 87101674473, 87160866386, 87219354711, 87277139378, 87334220317, 87390597459,
  87446270737, 87501240084, 87555505434, 87609066723, 87661923887, 87714076863, 87765525589, 87816270005, 87866310050, 87915645666,
  87964276795, 88012203380, 88059425365, 88105942694, 88151755314, 88196863171, 88241266214, 88284964390, 88327957650, 88370245943,
  88411829220, 88452707434, 88492880537, 88532348483, 88571111225, 88609168719, 88646520920, 88683167785, 88719109270, 88754345333,
  88788875932, 88822701026, 88855820573, 88888234534, 88919942868, 88950945535, 88981242496, 89010833712, 89039719144, 89067898754,
  89095372502, 89122140351, 89148202262, 89173558197, 89198208117, 89222151984, 89245389758, 89267921401, 89289746873, 89310866135,
  89331279146, 89350985865, 89369986251, 89388280262, 89405867855, 89422748986, 89438923611, 89454391683, 89469153156, 89483207981,
  89496556110, 89509197491, 89521132071, 89532359797, 89542880613, 89552694461, 89561801281, 89570201011, 89577893587, 89584878942,
  89591157006, 89596727708, 89601590972, 89605746720, 89609194870, 89611935337, 89613968033, 89615292864, 89615909733, 89615818539,
  89615019175, 89613511530, 89611295487, 89608370923, 89604737709, 89600395709, 89595344781, 89589584774, 89583115528, 89575936898,
  89568048753, 89559450978, 89550143469, 89540126136, 89529398900, 89517961693, 89505814460, 89492957156, 89479389748, 89465112213,
  89450124539, 89434426724, 89418018777, 89400900718, 89383072575, 89364534386, 89345286199, 89325328072, 89304660071, 89283282270,
  89261194754, 89238397615, 89214890954, 89190674882, 89165749517, 89140114984, 89113771418, 89086718959, 89058957756, 89030487964,
  89001309745, 88971423269, 88940828710, 88909526251, 88877516080, 88844798391, 88811373385, 88777241267, 88742402249, 88706856549,
  88670604389, 88633645996, 88595981603, 88557611446, 88518535771, 88478754823, 88438268852, 88397078114, 88355182866, 88312583371,
  88269279896, 88225272710, 88180562085, 88135148298, 88089031628, 88042212356, 87994690767, 87946467148, 87897541788, 87847914979,
  87797587014, 87746558188, 87694828798, 87642399143, 87589269522, 87535440237, 87480911589, 87425683881, 87369757417, 87313132501,
  87255809437, 87197788530, 87139070085, 87079654406, 87019541798, 86958732564, 86897227008, 86835025432, 86772128140, 86708535442,
  86644247644, 86579265052, 86513587970, 86447216698, 86380151534, 86312392775, 86243940713, 86174795641, 86104957849, 86034427623,
  85963205245, 85891290993, 85818685141, 85745387959, 85671399712, 85596720661, 85521351062, 85445291166, 85368541219, 85291101461,
  85212972127, 85134153445, 85054645639, 84974448927, 84893563521, 84811989627, 84729727442, 84646777157, 84563138955, 84478813011,
  84393799492, 84308098557, 84221710356, 84134635029, 84046872708, 83958423516, 83869287566, 83779464959, 83688955788, 83597760135,
  83505878070, 83413309651, 83320054926, 83226113928, 83131486680, 83036173191, 82940173456, 82843487456, 82746115158, 82648056515,
  82549311463, 82449879923, 82349761801, 82248956983, 82147465340, 82045286724, 81942420967, 81838867884, 81734627267, 81629698890,
  81524082504, 81417777837, 81310784594, 81203102455, 81094731074, 80985670080, 80875919072, 80765477620, 80654345265, 80542521514,
  80430005843, 80316797690, 80202896458, 80088301508, 79973012160, 79857027690, 79740347326, 79622970247, 79504895575, 79386122374,
  79266649646, 79146476321, 79025601254, 78904023214, 78781740874, 78658752797, 78535057414, 78410656604, 78285552591, 78159747746,
  78033243868, 77906042734, 77778146075, 77649555625, 77520273098, 77390300186, 77259638561, 77128289846, 76996255669, 76863537639,
  76730137341, 76596056341, 76461296155, 76325858252, 76189744134, 76052955336, 75915493262, 75777359268, 75638554798, 75499081248,
  75358940020, 75218132637, 75076660401, 74934524563, 74791726383, 74648267156, 74504148098, 74359370403, 74213935244, 74067843772,
  73921097116, 73773696414, 73625642781, 73476937281, 73327580955, 73177574853, 73026920004, 72875617478, 72723668257, 72571073208,
  72417833237, 72263949229, 72109422601, 71954253729, 71798443463, 71641992629, 71484902031, 71327172449, 71168804640, 71009799338,
  70850157254, 70689879039, 70528965357, 70367416848, 70205234127, 70042417785, 69878968389, 69714886445, 69550172471, 69384826960,
  69218850380, 69052243174, 68885005721, 68717138413, 68548641617, 68379515672, 68209760892, 68039377564, 67868365948, 67696726277,
  67524458716, 67351563444, 67178040611, 67003890339, 66829112722, 66653707824, 66477676201, 66301018808, 66123735523, 65945826282,
  65767290899, 65588129159, 65408340904, 65227925854, 65046883696, 64865214645, 64682918316, 64499994291, 64316442117, 64132261304,
  63947451328, 63762011628, 63575941706, 63389240925, 63201908610, 63013944045, 62825346583, 62636115427, 62446249739, 62255748749,
  62064611533, 61872837463, 61680425637, 61487374991, 61293684415, 61099352750, 60904378787, 60708761391, 60512499249, 60315590997,
  60118035215, 59919830428, 59720975236, 59521468046, 59321307204, 59120490993, 58919017837, 58716885994, 58514093347, 58310638030,
  58106518033, 57901731137, 57696275290, 57490148094, 57283347377, 57075870538, 56867715117, 56658878498, 56449357957, 56239150693,
  56028253776, 55816664143, 55604378637, 55391393981, 55177706770, 54963313479, 54748210414, 54532393877, 54315859864, 54098604207,
  53880622564, 53661910405, 53442463002, 53222275419, 53001342490, 52779658811, 52557218717, 52334016331, 52110045383, 51885299276,
  51659771052, 51433453360, 51206338413, 50978417944, 50749683151, 50520124657, 50289732362, 50058495388, 49826401957, 49593439234,
  49359593134, 49124848035, 48889186424, 48652588360, 48415029810, 48177081719, 47938803926, 47700223677, 47461246551, 47221870745,
  46982090170, 46741907251, 46501320129, 46260326924, 46018925735, 45777110255, 45534882935, 45292241814, 45049184911, 44805710224,
  44561811207, 44317481231, 44072727338, 43827556655, 43581948571, 43335896227, 43089416170, 42842501509, 42595154783, 42347397682,
  42099194429, 41850537881, 41601430530, 41351879803, 41101873495, 40851409176, 40600484378, 40349096623, 40097243391, 39844927237,
  39592145611, 39338890760, 39085160028, 38830956003, 38576275997, 38321127929, 38065498418, 37809368476, 37552746043, 37295628234,
  37038105743, 36780004266, 36521404086, 36262302188, 36002695517, 35742580974, 35481955418, 35220815664, 34959158483, 34696974697,
  34434266889, 34171031688, 33907265673, 33642965374, 33378127267, 33112741587, 32846810902, 32580331527, 32313299733, 32045711707,
  31777557124, 31508838539, 31239551983, 30969693397, 30699258668, 30428243616, 30156643993, 29884455479, 29611666755, 29338280289,
  29064291538, 28789695878, 28514488604, 28238664929, 27962307755, 27685485453, 27408016680, 27129911042, 26851148254, 26571722811,
  26291644493, 26010892206, 25729460149, 25447437434, 25164722860, 24881310240, 24597193291, 24312365568, 24026820508, 23740551426,
  23453568611, 23165847893, 22877382142, 22588164033, 22298204111, 22007476688, 21715973964, 21423706638, 21130647762, 20836846518,
  20542256037, 20246848052, 19950613547, 19653543232, 19355627598, 19056877743, 18757262743, 18456772303, 18155395868, 17853122544,
  17549963627, 17245885087, 16940875052, 16634921316, 16328045604, 16020218748, 15711375345, 15401555925, 15090733993, 14778872413,
  14465997022, 14152047636, 13837059654, 13520958654, 13203765810, 12885452301, 12565997274, 12245384787, 11923590532, 11600588995,
  11276361242, 10950883597, 10624131517, 10296081231, 9966700380, 9635984873, 9303879324, 8970351842, 8635368803, 8298894401,
  7960890364, 7621316827, 7280130142, 6937284780, 6592731291, 6246428102, 5898303209, 5548294656, 5196335235, 4842351220,
  4486261685, 4127977929, 3767401066, 3404425144, 3038918591, 2670739846, 2299726038, 1925686558, 1548397454, 1167584916,
  782913584, 393955830, 0]

private def c170_m0 : List Nat :=
[0, 312137887, 623671794, 934601665, 1244927442, 1554649069, 1863766489, 2172279646, 2480188483, 2787492944,
  3094192973, 3400288514, 3705779512, 4010665910, 4314947653, 4618624686, 4921696953, 5224164399, 5526026970, 5827284610,
  6127937265, 6427984880, 6727427401, 7026264773, 7324496942, 7622123854, 7919145456, 8215561693, 8511372512, 8806577860,
  9101177683, 9395171928, 9688560542, 9981343471, 10273520664, 10565092067, 10856057628, 11146417294, 11436171014, 11725318735,
  12013860405, 12301795972, 12589125385, 12875848592, 13161965542, 13447476183, 13732380464, 14016678335, 14300369744, 14583454640,
  14865932973, 15147804693, 15429069749, 15709728091, 15989779669, 16269224433, 16548062333, 16826293320, 17103917344, 17380934356,
  17657344306, 17933147146, 18208342826, 18482931298, 18756912513, 19030286423, 19303052980, 19575212135, 19846763840, 20117708047,
  20388044709, 20657773777, 20926895205, 21195408945, 21463314950, 21730613173, 21997303567, 22263386086, 22528860682, 22793727310,
  23057985923, 23321636475, 23584678921, 23847113214, 24108939309, 24370157161, 24630766724, 24890767953, 25150160803, 25408945230,
  25667121188, 25924688634, 26181647523, 26437997811, 26693739454, 26948872408, 27203396629, 27457312074, 27710618700, 27963316464,
  28215405323, 28466885234, 28717756154, 28968018041, 29217670853, 29466714548, 29715149084, 29962974420, 30210190513, 30456797323,
  30702794808, 30948182928, 31192961642, 31437130909, 31680690689, 31923640941, 32165981626, 32407712704, 32648834135, 32889345880,
  33129247899, 33368540154, 33607222606, 33845295216, 34082757945, 34319610756, 34555853610, 34791486470, 35026509297, 35260922055,
  35494724706, 35727917213, 35960499539, 36192471648, 36423833503, 36654585067, 36884726305, 37114257181, 37343177659, 37571487704,
  37799187280, 38026276353, 38252754887, 38478622848, 38703880201, 38928526913, 39152562949, 39375988275, 39598802857, 39821006663,
  40042599658, 40263581810, 40483953086, 40703713453, 40922862879, 41141401331, 41359328777, 41576645185, 41793350524, 42009444762,
  42224927867, 42439799809, 42654060556, 42867710077, 43080748342, 43293175321, 43504990982, 43716195296, 43926788233, 44136769763,
  44346139856, 44554898483, 44763045614, 44970581220, 45177505272, 45383817741, 45589518598, 45794607815, 45999085363, 46202951213,
  46406205337, 46608847707, 46810878294, 47012297071, 47213104010, 47413299083, 47612882262, 47811853519, 48010212827, 48207960159,
  48405095487, 48601618784, 48797530023, 48992829177, 49187516218, 49381591120, 49575053857, 49767904401, 49960142726, 50151768805,
  50342782612, 50533184121, 50722973306, 50912150141, 51100714599, 51288666655, 51476006283, 51662733458, 51848848154, 52034350345,
  52219240007, 52403517114, 52587181641, 52770233564, 52952672857, 53134499497, 53315713458, 53496314717, 53676303249, 53855679031,
  54034442038, 54212592247, 54390129635, 54567054178, 54743365853, 54919064637, 55094150508, 55268623443, 55442483419, 55615730415,
  55788364408, 55960385377, 56131793300, 56302588155, 56472769922, 56642338579, 56811294106, 56979636483, 57147365689, 57314481704,
  57480984509, 57646874084, 57812150409, 57976813466, 58140863236, 58304299700, 58467122840, 58629332639, 58790929078, 58951912140,
  59112281808, 59272038065, 59431180895, 59589710281, 59747626207, 59904928657, 60061617616, 60217693069, 60373155001, 60528003397,
  60682238243, 60835859526, 60988867231, 61141261345, 61293041855, 61444208749, 61594762014, 61744701638, 61894027609, 62042739916,
  62190838548, 62338323493, 62485194742, 62631452284, 62777096109, 62922126208, 63066542571, 63210345190, 63353534056, 63496109161,
  63638070497, 63779418056, 63920151831, 64060271815, 64199778001, 64338670383, 64476948954, 64614613709, 64751664642, 64888101749,
  65023925024, 65159134462, 65293730060, 65427711813, 65561079717, 65693833769, 65825973965, 65957500303, 66088412780, 66218711393,
  66348396140, 66477467019, 66605924028, 66733767166, 66860996431, 66987611822, 67113613337, 67239000976, 67363774739, 67487934625,
  67611480633, 67734412764, 67856731017, 67978435392, 68099525889, 68220002509, 68339865252, 68459114118, 68577749108, 68695770222,
  68813177461, 68929970825, 69046150314, 69161715929, 69276667671, 69391005540, 69504729535, 69617839657, 69730335906, 69842218282,
  69953486785, 70064141414, 70174182168, 70283609046, 70392422047, 70500621169, 70608206410, 70715177768, 70821535241, 70927278825,
  71032408516, 71136924311, 71240826205, 71344114192, 71446788267, 71548848423, 71650294653, 71751126949, 71851345303, 71950949705,
  72049940146, 72148316615, 72246079103, 72343227598, 72439762090, 72535682568, 72630989020, 72725681434, 72819759800, 72913224105,
  73006074338, 73098310487, 73189932541, 73280940489, 73371334320, 73461114022, 73550279585, 73638830998, 73726768251, 73814091335,
  73900800240, 73986894957, 74072375477, 74157241792, 74241493894, 74325131777, 74408155433, 74490564857, 74572360043, 74653540986,
  74734107682, 74814060127, 74893398319, 74972122255, 75050231934, 75127727354, 75204608516, 75280875420, 75356528068, 75431566462,
  75505990605, 75579800501, 75652996154, 75725577570, 75797544755, 75868897716, 75939636461, 76009760999, 76079271340, 76148167494,
  76216449472, 76284117287, 76351170952, 76417610481, 76483435888, 76548647190, 76613244403, 76677227544, 76740596632, 76803351686,
  76865492726, 76927019774, 76987932850, 77048231978, 77107917181, 77166988483, 77225445910, 77283289487, 77340519241, 77397135200,
  77453137392, 77508525846, 77563300591, 77617461659, 77671009080, 77723942887, 77776263112, 77827969789, 77879062951, 77929542634,
  77979408873, 78028661704, 78077301163, 78125327288, 78172740117, 78219539688, 78265726040, 78311299212, 78356259244, 78400606176,
  78444340050, 78487460906, 78529968786, 78571863731, 78613145783, 78653814985, 78693871379, 78733315008, 78772145914, 78810364141,
  78847969731, 78884962727, 78921343172, 78957111108, 78992266579, 79026809627, 79060740294, 79094058623, 79126764655, 79158858432,
  79190339995, 79221209384, 79251466640, 79281111802, 79310144909, 79338565999, 79366375110, 79393572279, 79420157542, 79446130933,
  79471492487, 79496242237, 79520380215, 79543906451, 79566820975, 79589123815, 79610814998, 79631894549, 79652362492, 79672218848,
  79691463638, 79710096881, 79728118593, 79745528789, 79762327481, 79778514680, 79794090393, 79809054627, 79823407384, 79837148665,
  79850278467, 79862796785, 79874703612, 79885998936, 79896682742, 79906755012, 79916215725, 79925064856, 79933302375, 79940928249,
  79947942441, 79954344909, 79960135606, 79965314481, 79969881478, 79973836535, 79977179584, 79979910552, 79982029359, 79983535919,
  79984430140, 79984711920, 79984381152, 79983437720, 79981881498, 79979712352, 79976930156, 79973534794, 79969526161, 79964904164,
  79959668719, 79953819749, 79947357187, 79940280973, 79932591054, 79924287387, 79915369935, 79905838670, 79895693569, 79884934618,
  79873561809, 79861575142, 79848974622, 79835760261, 79821932078, 79807490099, 79792434354, 79776764879, 79760481718, 79743584918,
  79726074533, 79707950623, 79689213254, 79669862496, 79649898424, 79629321118, 79608130662, 79586327145, 79563910661, 79540881306,
  79517239182, 79492984393, 79468117049, 79442637262, 79416545148, 79389840827, 79362524421, 79334596057, 79306055863, 79276903972,
  79247140518, 79216765637, 79185779471, 79154182163, 79121973856, 79089154696, 79055724831, 79021684410, 78987033586, 78951772511,
  78915901339, 78879420226, 78842329329, 78804628805, 78766318813, 78727399513, 78687871064, 78647733626, 78606987360, 78565632426,
  78523668985, 78481097198, 78437917225, 78394129225, 78349733359, 78304729785, 78259118661, 78212900144, 78166074390, 78118641553,
  78070601787, 78021955244, 77972702074, 77922842426, 77872376445, 77821304276, 77769626065, 77717341960, 77664452106, 77610956645,
  77556855716, 77502149455, 77446837994, 77390921461, 77334399981, 77277273676, 77219542665, 77161207063, 77102266978, 77042722515,
  76982573773, 76921820846, 76860463823, 76798502788, 76735937818, 76672768984, 76608996352, 76544619982, 76479639926, 76414056231,
  76347868936, 76281078076, 76213683678, 76145685762, 76077084340, 76007879415, 75938070982, 75867659029, 75796643533, 75725024465,
  75652801783, 75579975438, 75506545371, 75432511513, 75357873784, 75282632093, 75206786339, 75130336411, 75053282185, 74975623525,
  74897360283, 74818492297, 74739019394, 74658941387, 74578258074, 74496969240, 74415074655, 74332574074, 74249467236, 74165753864,
  74081433665, 73996506328, 73910971524, 73824828906, 73738078108, 73650718745, 73562750410, 73474172677, 73384985098, 73295187202,
  73204778494, 73113758454, 73022126536, 72929882169, 72837024753, 72743553659, 72649468227, 72554767766, 72459451551, 72363518822,
  72266968782, 72169800594, 72072013379, 71973606215, 71874578133, 71774928112, 71674655079, 71573757901, 71472235383, 71370086261,
  71267309194, 71163902757, 71059865430, 70955195585, 70849891461, 70743954509, 70637386159, 70530188186, 70422362514, 70313910501,
  70204833487, 70095132767, 69984809643, 69873865398, 69762301298, 69650118589, 69537318472, 69423902157, 69309870835, 69195225677,
  69079967837, 68964098422, 68847618495, 68730529154, 68612831532, 68494526634, 68375615418, 68256098936, 68135978191, 68015254196,
  67893928086, 67772000778, 67649473143, 67526346060, 67402620446, 67278297143, 67153376973, 67027860737, 66901749219, 66775043182,
  66647743401, 66519850629, 66391365572, 66262288914, 66132621351, 66002363559, 65871516257, 65740080080, 65608055549, 65475443227,
  65342243658, 65208457917, 65074086045, 64939128556, 64803585945, 64667458683, 64530747223, 64393451995, 64255573408, 64117111850,
  63978067653, 63838441161, 63698232697, 63557442562, 63416071035, 63274118373, 63131584773, 62988470446, 62844775580, 62700500341,
  62555644872, 62410209252, 62264193576, 62117597916, 61970422318, 61822666805, 61674331374, 61525415998, 61375920624, 61225845134,
  61075189424, 60923953363, 60772136796, 60619739540, 60466761384, 60313202608, 60159063891, 60004344841, 59849045126, 59693164296,
  59536701871, 59379657432, 59222030439, 59063820319, 58905027028, 58745649927, 58585688343, 58425141572, 58264008875, 58102289479,
  57939982576, 57777087424, 57613603142, 57449528813, 57284863483, 57119606264, 56953756124, 56787311989, 56620272856, 56452637569,
  56284405267, 56115574820, 55946144938, 55776114285, 55605481478, 55434245087, 55262403755, 55089955952, 54916900095, 54743234550,
  54568957627, 54394067713, 54218563004, 54042441637, 53865701689, 53688341375, 53510358749, 53331751492, 53152517537, 52972654674,
  52792160486, 52611032723, 52429268795, 52246866334, 52063822550, 51880134792, 51695800256, 51510816032, 51325179133, 51138886447,
  50951934730, 50764320645, 50576040736, 50387091423, 50197469008, 50007169623, 49816189399, 49624524164, 49432169584, 49239121151,
  49045374175, 48850923766, 48655764830, 48459892046, 48263299855, 48065982442, 47867933781, 47669147457, 47469616728, 47269334498,
  47068293279, 46866485149, 46663901713, 46460534042, 46256372637, 46051407282, 45845626986, 45639019867, 45431572990, 45223272179,
  45014101732, 44804044065, 44593079183, 44381183022, 44168899060, 43956225557, 43743222352, 43529916691, 43316214153, 43102112934,
  42887606947, 42672698616, 42457386082, 42241667464, 42025540863, 41808999971, 41592047239, 41374680706, 41156898391, 40938698292,
  40720073863, 40501018475, 40281539170, 40061643075, 39841309579, 39620531823, 39399326354, 39177686281, 38955614143, 38733131629,
  38510202964, 38286821004, 38062988241, 37838712102, 37613980382, 37388790651, 37163140441, 36937027274, 36710448630, 36483407064,
  36255900026, 36027919763, 35799463619, 35570534182, 35341128763, 35111255283, 34880900359, 34650045005, 34418697159, 34186853938,
  33954606035, 33721779146, 33488453554, 33254626244, 33020294161, 32785454206, 32550103238, 32314238072, 32077855479, 31840946280,
  31603513060, 31365552447, 31127061020, 30888035308, 30648471789, 30408360696, 30167704599, 29926499812, 29684742606, 29442429168,
  29199549173, 28956105176, 28712093208, 28467509209, 28222349067, 27976608603, 27730283568, 27483369642, 27235855506, 26987743628,
  26739029465, 26489708393, 26239775707, 25989226620, 25738144033, 25486596319, 25234402134, 24981571084, 24728082884, 24473932028,
  24219128298, 23963650598, 23707493129, 23450745001, 23193305015, 22935166983, 22676324622, 22416771487, 22156501015, 21895506521,
  21633798294, 21371352164, 21108161000, 20844217478, 20579532144, 20314079309, 20047851173, 19780858435, 19513074146, 19244547490,
  18975231597, 18705098200, 18434138282, 18162342554, 17889701508, 17616226241, 17341885829, 17066669977, 16790568130, 16513569394,
  16235685064, 15956881112, 15677145665, 15396466517, 15114865393, 14832313124, 14548744309, 14264199476, 13978652132, 13692065140,
  13404464337, 13115789539, 12826076145, 12535249733, 12243331477, 11950292556, 11656112117, 11360774217, 11064254549, 10766527600,
  10467574434, 10167371376, 9865893884, 9563118186, 9259011922, 8953571003, 8646740042, 8338487148, 8028778697, 7717578883,
  7404849434, 7090550484, 6774638386, 6457067612, 6137788711, 5816760110, 5493909805, 5169175840, 4842491007, 4513781580,
  4182966633, 3849957465, 3514655189, 3176953855, 2836721890, 2493817732, 2148078511, 1799313619, 1447299103, 1091761153,
  732364409, 368681243, 0]

private def c170_out : List Nat :=
[0, 307985625, 615371800, 922158504, 1228345715, 1533933411, 1838921570, 2143310171, 2447099193, 2750288614,
  3052878413, 3354868569, 3656259060, 3957049865, 4257240963, 4556832333, 4855823954, 5154215805, 5452007865, 5749200113,
  6045792529, 6341785091, 6637177779, 6931970572, 7226163450, 7519756392, 7812749377, 8105142385, 8396935396, 8688128389,
  8978721344, 9268714241, 9558107059, 9846899778, 10135092379, 10422684841, 10709677144, 10996069268, 11281861193, 11567052899,
  11851644366, 12135635575, 12419026505, 12701817137, 12984007452, 13265597430, 13546587051, 13826976295, 14106765144, 14385953577,
  14664541576, 14942529121, 15219916192, 15496702771, 15772888838, 16048474374, 16323459360, 16597843777, 16871627606, 17144810828,
  17417393424, 17689375375, 17960756662, 18231537267, 18501717171, 18771296355, 19040274800, 19308652488, 19576429400, 19843605518,
  20110180824, 20376155299, 20641528925, 20906301683, 21170473556, 21434044525, 21697014572, 21959383679, 22221151828, 22482319001,
  22742885180, 23002850347, 23262214485, 23520977576, 23779139602, 24036700546, 24293660390, 24550019117, 24805776709, 25060933149,
  25315488420, 25569442504, 25822795385, 26075547045, 26327697467, 26579246635, 26830194531, 27080541139, 27330286442, 27579430424,
  27827973068, 28075914357, 28323254275, 28569992805, 28816129932, 29061665639, 29306599910, 29550932729, 29794664080, 30037793947,
  30280322315, 30522249167, 30763574488, 31004298263, 31244420476, 31483941112, 31722860155, 31961177590, 32198893402, 32436007577,
  32672520099, 32908430953, 33143740125, 33378447599, 33612553362, 33846057399, 34078959695, 34311260236, 34542959008, 34774055997,
  35004551189, 35234444569, 35463736124, 35692425841, 35920513705, 36147999704, 36374883823, 36601166049, 36826846369, 37051924770,
  37276401239, 37500275763, 37723548329, 37946218924, 38168287535, 38389754150, 38610618756, 38830881341, 39050541892, 39269600397,
  39488056844, 39705911221, 39923163516, 40139813717, 40355861813, 40571307791, 40786151640, 41000393348, 41214032904, 41427070296,
  41639505513, 41851338544, 42062569377, 42273198001, 42483224406, 42692648580, 42901470512, 43109690191, 43317307607, 43524322749,
  43730735605, 43936546166, 44141754420, 44346360357, 44550363967, 44753765239, 44956564162, 45158760726, 45360354920, 45561346734,
  45761736157, 45961523179, 46160707789, 46359289977, 46557269732, 46754647044, 46951421902, 47147594296, 47343164215, 47538131648,
  47732496585, 47926259016, 48119418930, 48311976316, 48503931163, 48695283461, 48886033199, 49076180367, 49265724954, 49454666949,
  49643006342, 49830743121, 50017877277, 50204408798, 50390337673, 50575663892, 50760387445, 50944508320, 51128026507, 51310941995,
  51493254773, 51674964831, 51856072158, 52036576744, 52216478578, 52395777649, 52574473947, 52752567461, 52930058181, 53106946097,
  53283231198, 53458913474, 53633992914, 53808469509, 53982343248, 54155614122, 54328282120, 54500347232, 54671809449, 54842668761,
  55012925158, 55182578631, 55351629170, 55520076766, 55687921410, 55855163092, 56021801804, 56187837536, 56353270280, 56518100027,
  56682326769, 56845950497, 57008971203, 57171388879, 57333203517, 57494415109, 57655023647, 57815029124, 57974431532, 58133230864,
  58291427113, 58449020273, 58606010336, 58762397296, 58918181146, 59073361881, 59227939494, 59381913980, 59535285332, 59688053546,
  59840218616, 59991780537, 60142739304, 60293094913, 60442847359, 60591996637, 60740542744, 60888485675, 61035825427, 61182561997,
  61328695381, 61474225576, 61619152580, 61763476390, 61907197003, 62050314417, 62192828630, 62334739640, 62476047446, 62616752046,
  62756853439, 62896351624, 63035246600, 63173538367, 63311226924, 63448312271, 63584794408, 63720673335, 63855949052, 63990621561,
  64124690861, 64258156954, 64391019841, 64523279523, 64654936001, 64785989278, 64916439354, 65046286232, 65175529914, 65304170401,
  65432207697, 65559641803, 65686472722, 65812700457, 65938325010, 66063346384, 66187764582, 66311579608, 66434791464, 66557400153,
  66679405678, 66800808043, 66921607250, 67041803303, 67161396205, 67280385960, 67398772570, 67516556039, 67633736369, 67750313564,
  67866287626, 67981658559, 68096426365, 68210591046, 68324152605, 68437111044, 68549466365, 68661218570, 68772367660, 68882913637,
  68992856502, 69102196256, 69210932899, 69319066431, 69426596852, 69533524161, 69639848356, 69745569437, 69850687401, 69955202245,
  70059113966, 70162422561, 70265128025, 70367230353, 70468729538, 70569625575, 70669918455, 70769608171, 70868694713, 70967178072,
  71065058237, 71162335198, 71259008944, 71355079463, 71450546743, 71545410771, 71639671535, 71733329022, 71826383220, 71918834115,
  72010681693, 72101925942, 72192566848, 72282604398, 72372038579, 72460869377, 72549096780, 72636720775, 72723741349, 72810158489,
  72895972184, 72981182421, 73065789189, 73149792477, 73233192274, 73315988570, 73398181355, 73479770619, 73560756353, 73641138549,
  73720917198, 73800092293, 73878663828, 73956631796, 74033996191, 74110757008, 74186914243, 74262467891, 74337417950, 74411764417,
  74485507290, 74558646569, 74631182252, 74703114340, 74774442835, 74845167737, 74915289050, 74984806777, 75053720921, 75122031488,
  75189738483, 75256841912, 75323341783, 75389238103, 75454530881, 75519220126, 75583305848, 75646788059, 75709666770, 75771941994,
  75833613743, 75894682032, 75955146876, 76015008290, 76074266290, 76132920893, 76190972117, 76248419981, 76305264503, 76361505703,
  76417143602, 76472178221, 76526609581, 76580437706, 76633662618, 76686284341, 76738302899, 76789718317, 76840530620, 76890739835,
  76940345988, 76989349106, 77037749217, 77085546350, 77132740533, 77179331795, 77225320166, 77270705676, 77315488355, 77359668234,
  77403245343, 77446219715, 77488591381, 77530360372, 77571526721, 77612090460, 77652051621, 77691410236, 77730166338, 77768319959,
  77805871132, 77842819888, 77879166260, 77914910280, 77950051980, 77984591392, 78018528547, 78051863476, 78084596209, 78116726777,
  78148255210, 78179181537, 78209505786, 78239227985, 78268348162, 78296866344, 78324782556, 78352096823, 78378809169, 78404919617,
  78430428189, 78455334906, 78479639787, 78503342851, 78526444116, 78548943596, 78570841306, 78592137259, 78612831466, 78632923936,
  78652414676, 78671303693, 78689590990, 78707276568, 78724360427, 78740842564, 78756722974, 78772001650, 78786678581, 78800753754,
  78814227153, 78827098760, 78839368553, 78851036507, 78862102594, 78872566782, 78882429036, 78891689317, 78900347582, 78908403783,
  78915857869, 78922709784, 78928959468, 78934606854, 78939651872, 78944094446, 78947934494, 78951171928, 78953806654, 78955838572,
  78957267574, 78958093545, 78958316362, 78957935894, 78956952001, 78955364534, 78953173352, 78950378324, 78946979329, 78942976259,
  78938369014, 78933157502, 78927341640, 78920921351, 78913896568, 78906267230, 78898033284, 78889194685, 78879751395, 78869703382,
  78859050621, 78847793095, 78835930793, 78823463710, 78810391847, 78796715211, 78782433816, 78767547681, 78752056831, 78735961296,
  78719261111, 78701956319, 78684046968, 78665533109, 78646414799, 78626692099, 78606365075, 78585433798, 78563898341, 78541758784,
  78519015208, 78495667700, 78471716350, 78447161251, 78422002500, 78396240197, 78369874445, 78342905352, 78315333027, 78287157582,
  78258379132, 78228997794, 78199013690, 78168426942, 78137237674, 78105446013, 78073052086, 78040056023, 78006457955, 77972258015,
  77937456337, 77902053057, 77866048311, 77829442236, 77792234970, 77754426652, 77716017422, 77677007419, 77637396783, 77597185654,
  77556374172, 77514962477, 77472950709, 77430339007, 77387127509, 77343316353, 77298905676, 77253895614, 77208286303, 77162077876,
  77115270465, 77067864201, 77019859214, 76971255630, 76922053575, 76872253172, 76821854545, 76770857821, 76719263125, 76667070577,
  76614280296, 76560892395, 76506906985, 76452324173, 76397144062, 76341366754, 76284992346, 76228020931, 76170452597, 76112287427,
  76053525499, 75994166885, 75934211653, 75873659864, 75812511575, 75750766836, 75688425691, 75625488178, 75561954328, 75497824167,
  75433097712, 75367774977, 75301855967, 75235340681, 75168229109, 75100521233, 75032217027, 74963316456, 74893819478, 74823726040,
  74753036081, 74681749529, 74609866304, 74537386315, 74464309461, 74390635629, 74316364698, 74241496535, 74166030995, 74089967920,
  74013307141, 73936048475, 73858191727, 73779736688, 73700683137, 73621030836, 73540779534, 73459928965, 73378478847, 73296428881,
  73213778753, 73130528131, 73046676665, 72962223987, 72877169710, 72791513427, 72705254711, 72618393115, 72530928169, 72442859382,
  72354186237, 72264908193, 72175024685, 72084535119, 71993438875, 71901735302, 71809423720, 71716503418, 71622973649, 71528833633,
  71434082552, 71338719548, 71242743722, 71146154131, 71048949784, 70951129641, 70852692608, 70753637532, 70653963197, 70553668318,
  70452751534, 70351211400, 70249046376, 70146254813, 70042834929, 69938788140, 69834115842, 69728819775, 69622901829, 69516363328,
  69409205577, 69301429837, 69193037377, 69084029447, 68974407279, 68864172086, 68753325037, 68641867308, 68529800058, 68417124426,
  68303841534, 68189952457, 68075458227, 67960359909, 67844658605, 67728355289, 67611450889, 67493946425, 67375842870, 67257141207,
  67137842540, 67017947757, 66897457697, 66776373211, 66654695187, 66532424436, 66409561751, 66286107905, 66162063652, 66037429727,
  65912206876, 65786395825, 65659997250, 65533011808, 65405440167, 65277282976, 65148540925, 65019214623, 64889304563, 64758811282,
  64627735297, 64496077654, 64363838370, 64231017932, 64097616808, 63963635444, 63829074265, 63693933677, 63558214063, 63421915786,
  63285039151, 63147584479, 63009552067, 62870942191, 62731755105, 62591991041, 62451650172, 62310732685, 62169238745, 62027168492,
  61884522045, 61741299461, 61597500811, 61453126142, 61308175478, 61162648818, 61016546137, 60869867384, 60722612484, 60574781296,
  60426373693, 60277389523, 60127828608, 59977690742, 59826975694, 59675683720, 59523815478, 59371370555, 59218348597, 59064749133,
  58910571662, 58755815743, 58600480815, 58444566284, 58288072086, 58130997561, 57973342017, 57815104728, 57656284935, 57496881845,
  57336894630, 57176322528, 57015164638, 56853420024, 56691087712, 56528166795, 56364656221, 56200554897, 56035861801, 55870575758,
  55704695889, 55538221044, 55371149915, 55203481147, 55035213339, 54866345043, 54696874883, 54526801311, 54356122727, 54184837477,
  54012943855, 53840440230, 53667324780, 53493595626, 53319250826, 53144288578, 52968706919, 52792503513, 52615676276, 52438222981,
  52260141194, 52081428650, 51902082740, 51722101082, 51541480867, 51360219430, 51178313950, 50995761500, 50812559078, 50628703556,
  50444191673, 50259020078, 50073185299, 49886683740, 49699511687, 49511665258, 49323140568, 49133933431, 48944039496, 48753454241,
  48562172961, 48370190751, 48177502503, 47984102880, 47789986310, 47595146963, 47399578798, 47203275386, 47006229972, 46808435445,
  46609884302, 46410568608, 46210479953, 46009609396, 45807947423, 45605483804, 45402207536, 45198106723, 44993168416, 44787378427,
  44580721039, 44373178656, 44164731269, 43955354802, 43745590534, 43535436725, 43324953214, 43114167246, 42902984401, 42691402876,
  42479416582, 42267027945, 42054235105, 41841036181, 41627429274, 41413408075, 41198975036, 40984128197, 40768865575, 40553185169,
  40337080434, 40120544739, 39903585128, 39686208727, 39468394924, 39250136861, 39031451086, 38812330706, 38592778261, 38372815441,
  38152406470, 37931544204, 37710231134, 37488474689, 37266262663, 37043592626, 36820462109, 36596868636, 36372809686, 36148287813,
  35923300469, 35697839900, 35471903450, 35245493707, 35018607982, 34791254196, 34563418966, 34335083306, 34106255154, 33876931627,
  33647203417, 33416896221, 33186090322, 32954782706, 32722970316, 32490650055, 32257818781, 32024473309, 31790610410, 31556220905,
  31321307378, 31085866458, 30849894725, 30613388707, 30376344881, 30138753482, 29900617078, 29661931984, 29422694471, 29182900727,
  28942540425, 28701616121, 28460123846, 28218059541, 27975419093, 27732198322, 27488392981, 27243998749, 26999004306, 26753412121,
  26507217651, 26260416273, 26013003280, 25764973887, 25516410994, 25267382974, 25017708482, 24767397125, 24516428619, 24264797457,
  24012513420, 23759555414, 23505917639, 23251689205, 22996768913, 22741150575, 22484827908, 22227794467, 21970043689, 21711568888,
  21452380355, 21192453918, 20931782448, 20670358620, 20408192980, 20145259838, 19881551396, 19617078351, 19351813756, 19085806794,
  18819010594, 18551396891, 18282956667, 18013680633, 17743559281, 17472603708, 17200782989, 16928086830, 16654504677, 16380025634,
  16104660998, 15828376739, 15551160985, 15273001531, 14993920101, 14713887526, 14432838405, 14150813266, 13867785615, 13583718317,
  13298637208, 13012482103, 12725288402, 12436981683, 12147583120, 11857063892, 11565403146, 11272584940, 10978584966, 10683377711,
  10386944239, 10089260875, 9790303076, 9490047072, 9188460502, 8885539277, 8581228009, 8275494808, 7968306050, 7659625929,
  7349416173, 7037636917, 6724244513, 6409193433, 6092434225, 5773925317, 5453594706, 5131380434, 4807215295, 4481025561,
  4152730308, 3822240833, 3489458251, 3154276610, 2816564339, 2476179875, 2132960348, 1786715150, 1437220327, 1084202071,
  727325021, 366161549, 0]

private def c171_out : List Nat :=
[0, 306664932, 612733073, 918204402, 1223078900, 1527356547, 1831037323, 2134121209, 2436608184, 2738498229,
  3039791325, 3340487452, 3640586590, 3940088720, 4238993823, 4537301879, 4835012869, 5132126773, 5428643573, 5724563249,
  6019885782, 6314611153, 6608739343, 6902270333, 7195204104, 7487540637, 7779279914, 8070421915, 8360966622, 8650914016,
  8940264078, 9229016790, 9517172133, 9804730089, 10091690639, 10378053764, 10663819446, 10948987667, 11233558408, 11517531651,
  11800907378, 12083685571, 12365866211, 12647449280, 12928434760, 13208822633, 13488612881, 13767805486, 14046400430, 14324397696,
  14601797265, 14878599119, 15154803241, 15430409613, 15705418217, 15979829036, 16253642052, 16526857247, 16799474604, 17071494105,
  17342915733, 17613739470, 17883965299, 18153593203, 18422623164, 18691055165, 18958889189, 19226125219, 19492763238, 19758803228,
  20024245173, 20289089055, 20553334858, 20816982565, 21080032159, 21342483623, 21604336940, 21865592094, 22126249068, 22386307845,
  22645768409, 22904630744, 23162894833, 23420560660, 23677628208, 23934097461, 24189968403, 24445241018, 24699915290, 24953991202,
  25207468739, 25460347885, 25712628623, 25964310938, 26215394815, 26465880237, 26715767190, 26965055657, 27213745623, 27461837073,
  27709329991, 27956224362, 28202520171, 28448217402, 28693316041, 28937816072, 29181717481, 29425020253, 29667724373, 29909829826,
  30151336598, 30392244674, 30632554039, 30872264680, 31111376581, 31349889729, 31587804109, 31825119708, 32061836511, 32297954504,
  32533473674, 32768394006, 33002715487, 33236438103, 33469561841, 33702086688, 33934012630, 34165339653, 34396067745, 34626196892,
  34855727081, 35084658300, 35312990535, 35540723774, 35767858004, 35994393212, 36220329386, 36445666513, 36670404581, 36894543577,
  37118083490, 37341024307, 37563366016, 37785108605, 38006252063, 38226796377, 38446741536, 38666087528, 38884834342, 39102981966,
  39320530388, 39537479598, 39753829583, 39969580333, 40184731837, 40399284083, 40613237061, 40826590759, 41039345167, 41251500273,
  41463056067, 41674012539, 41884369677, 42094127471, 42303285910, 42511844984, 42719804683, 42927164995, 43133925911, 43340087420,
  43545649511, 43750612175, 43954975400, 44158739177, 44361903495, 44564468344, 44766433714, 44967799594, 45168565974, 45368732844,
  45568300193, 45767268011, 45965636287, 46163405012, 46360574174, 46557143763, 46753113769, 46948484181, 47143254989, 47337426182,
  47530997749, 47723969680, 47916341964, 48108114591, 48299287550, 48489860830, 48679834420, 48869208310, 49057982489, 49246156946,
  49433731670, 49620706651, 49807081877, 49992857338, 50178033023, 50362608921, 50546585022, 50729961314, 50912737787, 51094914429,
  51276491230, 51457468179, 51637845266, 51817622479, 51996799808, 52175377242, 52353354771, 52530732384, 52707510070, 52883687819,
  53059265620, 53234243463, 53408621337, 53582399232, 53755577137, 53928155043, 54100132939, 54271510815, 54442288662, 54612466469,
  54782044227, 54951021925, 55119399554, 55287177105, 55454354568, 55620931934, 55786909194, 55952286338, 56117063357, 56281240243,
  56444816987, 56607793580, 56770170014, 56931946280, 57093122370, 57253698276, 57413673990, 57573049504, 57731824811, 57889999903,
  58047574773, 58204549414, 58360923818, 58516697979, 58671871890, 58826445545, 58980418937, 59133792060, 59286564908, 59438737475,
  59590309756, 59741281745, 59891653437, 60041424827, 60190595910, 60339166681, 60487137136, 60634507270, 60781277079, 60927446560,
  61073015708, 61217984520, 61362352993, 61506121123, 61649288907, 61791856343, 61933823428, 62075190160, 62215956536, 62356122554,
  62495688212, 62634653509, 62773018443, 62910783013, 63047947218, 63184511056, 63320474527, 63455837630, 63590600365, 63724762731,
  63858324729, 63991286358, 64123647618, 64255408509, 64386569032, 64517129188, 64647088976, 64776448398, 64905207455, 65033366147,
  65160924476, 65287882442, 65414240047, 65539997292, 65665154178, 65789710707, 65913666880, 66037022699, 66159778165, 66281933280,
  66403488045, 66524442461, 66644796530, 66764550253, 66883703632, 67002256668, 67120209362, 67237561715, 67354313728, 67470465402,
  67586016738, 67700967736, 67815318396, 67929068719, 68042218704, 68154768352, 68266717661, 68378066631, 68488815261, 68598963549,
  68708511493, 68817459091, 68925806340, 69033553238, 69140699780, 69247245963, 69353191782, 69458537232, 69563282306, 69667426999,
  69770971303, 69873915211, 69976258714, 70078001802, 70179144465, 70279686692, 70379628472, 70478969792, 70577710640, 70675851002,
  70773390865, 70870330215, 70966669037, 71062407317, 71157545040, 71252082191, 71346018754, 71439354715, 71532090058, 71624224768,
  71715758829, 71806692226, 71897024943, 71986756965, 72075888278, 72164418866, 72252348715, 72339677811, 72426406139, 72512533685,
  72598060436, 72682986379, 72767311501, 72851035790, 72934159234, 73016681821, 73098603541, 73179924383, 73260644337, 73340763393,
  73420281543, 73499198778, 73577515091, 73655230475, 73732344923, 73808858429, 73884770988, 73960082596, 74034793248, 74108902942,
  74182411675, 74255319445, 74327626251, 74399332093, 74470436971, 74540940886, 74610843840, 74680145835, 74748846875, 74816946964,
  74884446106, 74951344307, 75017641574, 75083337913, 75148433332, 75212927840, 75276821446, 75340114159, 75402805991, 75464896953,
  75526387057, 75587276316, 75647564743, 75707252353, 75766339161, 75824825182, 75882710433, 75939994930, 75996678691, 76052761735,
  76108244080, 76163125746, 76217406753, 76271087121, 76324166872, 76376646027, 76428524609, 76479802641, 76530480146, 76580557148,
  76630033672, 76678909742, 76727185384, 76774860623, 76821935486, 76868409999, 76914284189, 76959558083, 77004231709, 77048305094,
  77091778266, 77134651253, 77176924083, 77218596784, 77259669385, 77300141914, 77340014400, 77379286871, 77417959355, 77456031880,
  77493504475, 77530377167, 77566649984, 77602322953, 77637396100, 77671869453, 77705743038, 77739016880, 77771691005, 77803765437,
  77835240200, 77866115317, 77896390811, 77926066703, 77955143015, 77983619766, 78011496976, 78038774662, 78065452841, 78091531529,
  78117010741, 78141890489, 78166170785, 78189851640, 78212933062, 78235415059, 78257297635, 78278580795, 78299264540, 78319348871,
  78338833785, 78357719277, 78376005342, 78393691970, 78410779150, 78427266868, 78443155108, 78458443851, 78473133074, 78487222752,
  78500712857, 78513603357, 78525894217, 78537585399, 78548676860, 78559168554, 78569060430, 78578352435, 78587044509, 78595136588,
  78602628604, 78609520484, 78615812149, 78621503514, 78626594489, 78631084978, 78634974878, 78638264078, 78640952462, 78643039906,
  78644526276, 78645411430, 78645695218, 78645377497, 78644458134, 78642937005, 78640813996, 78638089006, 78634761940, 78630832713,
  78626301247, 78621167471, 78615431323, 78609092748, 78602151698, 78594608132, 78586462016, 78577713323, 78568362032, 78558408130,
  78547851609, 78536692468, 78524930711, 78512566349, 78499599399, 78486029882, 78471857825, 78457083261, 78441706229, 78425726772,
  78409144940, 78391960786, 78374174369, 78355785752, 78336795001, 78317202189, 78297007390, 78276210684, 78254812154, 78232811887,
  78210209974, 78187006508, 78163201586, 78138795308, 78113787778, 78088179102, 78061969390, 78035158754, 78007747308, 77979735168,
  77951122456, 77921909293, 77892095803, 77861682110, 77830668341, 77799054625, 77766841092, 77734027873, 77700615101, 77666602910,
  77631991435, 77596780811, 77560971175, 77524562664, 77487555415, 77449949566, 77411745255, 77372942620, 77333541798, 77293542928,
  77252946146, 77211751590, 77169959396, 77127569699, 77084582634, 77040998334, 76996816933, 76952038561, 76906663348, 76860691422,
  76814122910, 76766957936, 76719196623, 76670839091, 76621885461, 76572335858, 76522190403, 76471449214, 76420112406, 76368180090,
  76315652375, 76262529364, 76208811157, 76154497853, 76099589546, 76044086326, 75987988278, 75931295483, 75874008015, 75816125944,
  75757649334, 75698578245, 75638912730, 75578652836, 75517798604, 75456350070, 75394307263, 75331670205, 75268438911, 75204613392,
  75140193651, 75075179684, 75009571478, 74943369014, 74876572263, 74809181188, 74741195744, 74672615876, 74603441521, 74533672606,
  74463309048, 74392350754, 74320797621, 74248649536, 74175906375, 74102568004, 74028634275, 73954105030, 73878980098, 73803259296,
  73726942428, 73650029284, 73572519641, 73494413261, 73415709892, 73336409268, 73256511106, 73176015109, 73094920961, 73013228330,
  72930936867, 72848046205, 72764555957, 72680465717, 72595775059, 72510483537, 72424590683, 72338096006, 72250998992, 72163299102,
  72074995773, 71986088414, 71896576408, 71806459107, 71715735835, 71624405883, 71532468509, 71439922938, 71346768355, 71253003909,
  71158628706, 71063641808, 70968042232, 70871828944, 70775000858, 70677556829, 70579495649, 70480816043, 70381516661, 70281596069,
  70181052738, 70079885033, 69978091187, 69875672605, 69772630672, 69668966755, 69564682564, 69459779957, 69354260230, 69248124661,
  69141374483, 69034010938, 68926035249, 68817448621, 68708252241, 68598447252, 68488034805, 68377016032, 68265392048, 68153163949,
  68040332786, 67926899565, 67812865328, 67698231153, 67582997990, 67467166744, 67350738411, 67233713941, 67116094294, 66997880551,
  66879073577, 66759674190, 66639683218, 66519101528, 66397929910, 66276169136, 66153819958, 66030883110, 65907359306, 65783249272,
  65658553714, 65533273289, 65407408634, 65280960397, 65153929208, 65026315739, 64898120580, 64769344206, 64639987135, 64510049867,
  64379533428, 64248437819, 64116763510, 63984510952, 63851680574, 63718272786, 63584287976, 63449726511, 63314588738, 63178874947,
  63042585442, 62905720506, 62768280400, 62630265363, 62491675612, 62352511305, 62212772616, 62072459695, 61931572669, 61790111643,
  61648076660, 61505467779, 61362285034, 61218528436, 61074197971, 60929293602, 60783815267, 60637762878, 60491136282, 60343935342,
  60196159894, 60047809749, 59898884690, 59749384476, 59599309349, 59448659952, 59297435863, 59145636718, 58993262037, 58840311310,
  58686784088, 58532679801, 58377997849, 58222738155, 58066900053, 57910482842, 57753485790, 57595908132, 57437749068, 57279007764,
  57119683451, 56959775223, 56799282138, 56638203217, 56476537547, 56314284071, 56151441693, 55988009385, 55823985968, 55659370558,
  55494162001, 55328358986, 55161960155, 54994964104, 54827369383, 54659174614, 54490378247, 54320978681, 54150974262, 53980363282,
  53809144109, 53637314922, 53464873841, 53291818926, 53118148374, 52943860224, 52768952142, 52593422046, 52417267711, 52240486708,
  52063076773, 51885035303, 51706359918, 51527047815, 51347096334, 51166502659, 50985263871, 50803376973, 50620838845, 50437646235,
  50253795799, 50069284076, 49884107479, 49698262305, 49511744682, 49324550738, 49136676299, 48948117029, 48758868421, 48568925785,
  48378284234, 48186938677, 47994883798, 47802114044, 47608623608, 47414406471, 47219456230, 47023766157, 46827329169, 46630137795,
  46432184133, 46233459810, 46033955922, 45833662999, 45632570855, 45430668538, 45227944206, 45024384973, 44819976717, 44614703798,
  44408548707, 44201491536, 43993508332, 43785139058, 43576381983, 43367235367, 43157759049, 42947980275, 42737804624, 42527230293,
  42316251193, 42104869749, 41893084102, 41680892372, 41468292658, 41255278653, 41041852808, 40828013162, 40613757734, 40399084522,
  40183986980, 39968458479, 39752506061, 39536136853, 39319330244, 39102079375, 38884400794, 38666287608, 38447742357, 38228786731,
  38009384954, 37789529881, 37569224005, 37348474753, 37127269921, 36905607078, 36683483755, 36460897475, 36237845718, 36014331039,
  35790350889, 35565897514, 35340968258, 35115565709, 34889687178, 34663340585, 34436512549, 34209184082, 33981363124, 33753046790,
  33524325774, 33295025772, 33065227067, 32834926645, 32604121449, 32372808382, 32140984302, 31908646024, 31675790318, 31442408007,
  31208501674, 30974067948, 30739103408, 30503604584, 30267567952, 30030983747, 29793854537, 29556176637, 29317946318, 29079159768,
  28839806660, 28599889550, 28359404469, 28118347358, 27876714104, 27634500527, 27391702379, 27148315340, 26904328091, 26659743100,
  26414555824, 26168761639, 25922355840, 25675333640, 25427777941, 25179757114, 24931089816, 24681785653, 24431824341, 24181200373,
  23929923530, 23677972718, 23425342137, 23172120897, 22918207798, 22663596654, 22408281180, 22152254932, 21895511347, 21638043740,
  21379862400, 21120943157, 20861278881, 20600862247, 20339703801, 20077777853, 19815076604, 19551610753, 19287353352, 19022353583,
  18756564577, 18489958067, 18222525037, 17954256197, 17685142038, 17415193658, 17144380133, 16872691168, 16600116208, 16326644359,
  16052286917, 15777009852, 15500801292, 15223649032, 14945574796, 14666549415, 14386507488, 14105489543, 13823469086, 13540408982,
  13256335066, 12971187155, 12685000648, 12397701123, 12109309754, 11819797720, 11529144168, 11237333156, 10944340376, 10650140314,
  10354714036, 10058037866, 9760087261, 9460838450, 9160259074, 8858345043, 8555040969, 8250314962, 7944133398, 7636460471,
  7327257909, 7016485847, 6704100637, 6390056751, 6074304737, 5756803023, 5437479606, 5116272528, 4793114582, 4467932042,
  4140643982, 3811161701, 3479386313, 3145211866, 2808506788, 2469129518, 2126917185, 1781679181, 1433191552, 1081180489,
  725310633, 365154355, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1022 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 892 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 119104023 120027310 1000000 tailC_130_1024 892 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 849238060622 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    849238060622 * 923287 ^ 300 ≤ 34 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 34 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1022, (runPrimalTours 1022 130 1024 300 (gsInitList180 1022)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1022) (b := 130) (epsP := 1024) (s_sub_b := 892) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 119104023) (bp := 120027310) (p := 923287) (q := 1000000)
    (D := 1000000000) (A := 849238060622) (B := 34) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 1022 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 853) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 1022 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 852) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1022 170 44000 7 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 852) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1022 170 44000 21 c169_out = c170_out := by
  have ha0 : runPrimalTours 1022 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1022 170 44000 21 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 1022 170 44000 t c169_out) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 1022 170 44000 14 7 c169_out).trans
        ((congrArg (runPrimalTours 1022 170 44000 7) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1022 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 851) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1022 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1022 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 304833704 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1022 W14_D_FIN W14_EPS_172 (runCone 1022 w14OuterCone c171_out) = 304833704 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 304833704 D24 (88197811 * 88197811) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1022 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1022 1022 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1022 1022 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1022, (gsSchedUQ24_180 1022 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1022 w14OuterStages = (runPrimalTours 1022 171 W14_EPS_172 3 (runPrimalTours 1022 170 W14_EPS_172 21 (runPrimalTours 1022 169 W14_EPS_172 3 (runPrimalTours 1022 130 W14_EPS_PRE 300 (gsInitList180 1022))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1022 w14OuterStages = (runPrimalTours 1022 171 44000 3 (runPrimalTours 1022 170 44000 21 (runPrimalTours 1022 169 44000 3 (runPrimalTours 1022 130 1024 300 (gsInitList180 1022))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1022, (runPrimalTours 1022 169 44000 3 (runPrimalTours 1022 130 1024 300 (gsInitList180 1022))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 1022, (runPrimalTours 1022 170 44000 21 (runPrimalTours 1022 169 44000 3 (runPrimalTours 1022 130 1024 300 (gsInitList180 1022)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1022 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1022) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1022) (le_refl 1022)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1022) (le_refl 1022)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 304833704 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1022 W14_D_FIN W14_EPS_172
            (runCone 1022 w14OuterCone (gsSchedUQ24_180 1022 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1022 W14_D_FIN W14_EPS_172 (runCone 1022 w14OuterCone c171_out) := hmono_n
      _ = 304833704 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((304833704 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((88197811 * 88197811 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
