import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1011` Hermite Multiplier (`gamma = 79726223 / 10000 = 7972.622300`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x17 -> 171x6` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `301444389` (`gamma_exact = 7972.416003 <= 7972.622300`).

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
def W14_GAMMA_NUM : Nat := 79726223
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 17 W14_EPS_172
  , .primal 171 6 W14_EPS_172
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
[0, 2551146880, 5097241984, 7638285312, 10174276864, 12705216640, 15231104640, 17751940864, 20267725312, 22778457984,
  25284138880, 27784768000, 30280345344, 32770870912, 35256344704, 37736766720, 40212136960, 42682455424, 45147722112, 47607937024,
  50063100160, 52513211520, 54958271104, 57398278912, 59833234944, 62263139200, 64687991680, 67107792384, 69522541312, 71932238464,
  74336883840, 76736477440, 79131019264, 81520509312, 83904947584, 86284334080, 88658668800, 91027951744, 93392182912, 95751362304,
  98105489920, 100454565760, 102798589824, 105137562112, 107471482624, 109800351360, 112124168320, 114442933504, 116756646912, 119065308544,
  121368918400, 123667476480, 125960982784, 128249437312, 130532840064, 132811191040, 135084490240, 137352737664, 139615933312, 141874077184,
  144127169280, 146375209600, 148618198144, 150856134912, 153089019904, 155316853120, 157539634560, 159757364224, 161970042112, 164177668224,
  166380242560, 168577765120, 170770235904, 172957654912, 175140022144, 177317337600, 179489601280, 181656813184, 183818973312, 185976081664,
  188128138240, 190275143040, 192417096064, 194553997312, 196685846784, 198812644480, 200934390400, 203051084544, 205162726912, 207269317504,
  209370856320, 211467343360, 213558778624, 215645162112, 217726493824, 219802773760, 221874001920, 223940178304, 226001302912, 228057375744,
  230108396800, 232154366080, 234195283584, 236231149312, 238261963264, 240287725440, 242308435840, 244324094464, 246334701312, 248340256384,
  250340759680, 252336211200, 254326610944, 256311958912, 258292255104, 260267499520, 262237692160, 264202833024, 266162922112, 268117959424,
  270067944960, 272012878720, 273952760704, 275887590912, 277817369344, 279742096000, 281661770880, 283576393984, 285485965312, 287390484864,
  289289952640, 291184368640, 293073732864, 294958045312, 296837305984, 298711514880, 300580672000, 302444777344, 304303830912, 306157832704,
  308006782720, 309850680960, 311689527424, 313523322112, 315352065024, 317175756160, 318994395520, 320807983104, 322616518912, 324420002944,
  326218435200, 328011815680, 329800144384, 331583421312, 333361646464, 335134819840, 336902941440, 338666011264, 340424029312, 342176995584,
  343924910080, 345667772800, 347405583744, 349138342912, 350866050304, 352588705920, 354306309760, 356018861824, 357726362112, 359428810624,
  361126207360, 362818552320, 364505845504, 366188086912, 367865276544, 369537414400, 371204500480, 372866534784, 374523517312, 376175448064,
  377822327040, 379464154240, 381100929664, 382732653312, 384359325184, 385980945280, 387597513600, 389209030144, 390815494912, 392416907904,
  394013269120, 395604578560, 397190836224, 398772042112, 400348196224, 401919298560, 403485349120, 405046347904, 406602294912, 408153190144,
  409699033600, 411239825280, 412775565184, 414306253312, 415831889664, 417352474240, 418868007040, 420378488064, 421883917312, 423384294784,
  424879620480, 426369894400, 427855116544, 429335286912, 430810405504, 432280472320, 433745487360, 435205450624, 436660362112, 438110221824,
  439555029760, 440994785920, 442429490304, 443859142912, 445283743744, 446703292800, 448117790080, 449527235584, 450931629312, 452330971264,
  453725261440, 455114499840, 456498686464, 457877821312, 459251904384, 460620935680, 461984915200, 463343842944, 464697718912, 466046543104,
  467390315520, 468729036160, 470062705024, 471391322112, 472714887424, 474033400960, 475346862720, 476655272704, 477958630912, 479256937344,
  480550192000, 481838394880, 483121545984, 484399645312, 485672692864, 486940688640, 488203632640, 489461524864, 490714365312, 491962153984,
  493204890880, 494442576000, 495675209344, 496902790912, 498125320704, 499342798720, 500555224960, 501762599424, 502964922112, 504162193024,
  505354412160, 506541579520, 507723695104, 508900758912, 510072770944, 511239731200, 512401639680, 513558496384, 514710301312, 515857054464,
  516998755840, 518135405440, 519267003264, 520393549312, 521515043584, 522631486080, 523742876800, 524849215744, 525950502912, 527046738304,
  528137921920, 529224053760, 530305133824, 531381162112, 532452138624, 533518063360, 534578936320, 535634757504, 536685526912, 537731244544,
  538771910400, 539807524480, 540838086784, 541863597312, 542884056064, 543899463040, 544909818240, 545915121664, 546915373312, 547910573184,
  548900721280, 549885817600, 550865862144, 551840854912, 552810795904, 553775685120, 554735522560, 555690308224, 556640042112, 557584724224,
  558524354560, 559458933120, 560388459904, 561312934912, 562232358144, 563146729600, 564056049280, 564960317184, 565859533312, 566753697664,
  567642810240, 568526871040, 569405880064, 570279837312, 571148742784, 572012596480, 572871398400, 573725148544, 574573846912, 575417493504,
  576256088320, 577089631360, 577918122624, 578741562112, 579559949824, 580373285760, 581181569920, 581984802304, 582782982912, 583576111744,
  584364188800, 585147214080, 585925187584, 586698109312, 587465979264, 588228797440, 588986563840, 589739278464, 590486941312, 591229552384,
  591967111680, 592699619200, 593427074944, 594149478912, 594866831104, 595579131520, 596286380160, 596988577024, 597685722112, 598377815424,
  599064856960, 599746846720, 600423784704, 601095670912, 601762505344, 602424288000, 603081018880, 603732697984, 604379325312, 605020900864,
  605657424640, 606288896640, 606915316864, 607536685312, 608153001984, 608764266880, 609370480000, 609971641344, 610567750912, 611158808704,
  611744814720, 612325768960, 612901671424, 613472522112, 614038321024, 614599068160, 615154763520, 615705407104, 616250998912, 616791538944,
  617327027200, 617857463680, 618382848384, 618903181312, 619418462464, 619928691840, 620433869440, 620933995264, 621429069312, 621919091584,
  622404062080, 622883980800, 623358847744, 623828662912, 624293426304, 624753137920, 625207797760, 625657405824, 626101962112, 626541466624,
  626975919360, 627405320320, 627829669504, 628248966912, 628663212544, 629072406400, 629476548480, 629875638784, 630269677312, 630658664064,
  631042599040, 631421482240, 631795313664, 632164093312, 632527821184, 632886497280, 633240121600, 633588694144, 633932214912, 634270683904,
  634604101120, 634932466560, 635255780224, 635574042112, 635887252224, 636195410560, 636498517120, 636796571904, 637089574912, 637377526144,
  637660425600, 637938273280, 638211069184, 638478813312, 638741505664, 638999146240, 639251735040, 639499272064, 639741757312, 639979190784,
  640211572480, 640438902400, 640661180544, 640878406912, 641090581504, 641297704320, 641499775360, 641696794624, 641888762112, 642075677824,
  642257541760, 642434353920, 642606114304, 642772822912, 642934479744, 643091084800, 643242638080, 643389139584, 643530589312, 643666987264,
  643798333440, 643924627840, 644045870464, 644162061312, 644273200384, 644379287680, 644480323200, 644576306944, 644667238912, 644753119104,
  644833947520, 644909724160, 644980449024, 645046122112, 645106743424, 645162312960, 645212830720, 645258296704, 645298710912, 645334073344,
  645364384000, 645389642880, 645409849984, 645425005312, 645435108864, 645440160640, 645440160640, 645435108864, 645425005312, 645409849984,
  645389642880, 645364384000, 645334073344, 645298710912, 645258296704, 645212830720, 645162312960, 645106743424, 645046122112, 644980449024,
  644909724160, 644833947520, 644753119104, 644667238912, 644576306944, 644480323200, 644379287680, 644273200384, 644162061312, 644045870464,
  643924627840, 643798333440, 643666987264, 643530589312, 643389139584, 643242638080, 643091084800, 642934479744, 642772822912, 642606114304,
  642434353920, 642257541760, 642075677824, 641888762112, 641696794624, 641499775360, 641297704320, 641090581504, 640878406912, 640661180544,
  640438902400, 640211572480, 639979190784, 639741757312, 639499272064, 639251735040, 638999146240, 638741505664, 638478813312, 638211069184,
  637938273280, 637660425600, 637377526144, 637089574912, 636796571904, 636498517120, 636195410560, 635887252224, 635574042112, 635255780224,
  634932466560, 634604101120, 634270683904, 633932214912, 633588694144, 633240121600, 632886497280, 632527821184, 632164093312, 631795313664,
  631421482240, 631042599040, 630658664064, 630269677312, 629875638784, 629476548480, 629072406400, 628663212544, 628248966912, 627829669504,
  627405320320, 626975919360, 626541466624, 626101962112, 625657405824, 625207797760, 624753137920, 624293426304, 623828662912, 623358847744,
  622883980800, 622404062080, 621919091584, 621429069312, 620933995264, 620433869440, 619928691840, 619418462464, 618903181312, 618382848384,
  617857463680, 617327027200, 616791538944, 616250998912, 615705407104, 615154763520, 614599068160, 614038321024, 613472522112, 612901671424,
  612325768960, 611744814720, 611158808704, 610567750912, 609971641344, 609370480000, 608764266880, 608153001984, 607536685312, 606915316864,
  606288896640, 605657424640, 605020900864, 604379325312, 603732697984, 603081018880, 602424288000, 601762505344, 601095670912, 600423784704,
  599746846720, 599064856960, 598377815424, 597685722112, 596988577024, 596286380160, 595579131520, 594866831104, 594149478912, 593427074944,
  592699619200, 591967111680, 591229552384, 590486941312, 589739278464, 588986563840, 588228797440, 587465979264, 586698109312, 585925187584,
  585147214080, 584364188800, 583576111744, 582782982912, 581984802304, 581181569920, 580373285760, 579559949824, 578741562112, 577918122624,
  577089631360, 576256088320, 575417493504, 574573846912, 573725148544, 572871398400, 572012596480, 571148742784, 570279837312, 569405880064,
  568526871040, 567642810240, 566753697664, 565859533312, 564960317184, 564056049280, 563146729600, 562232358144, 561312934912, 560388459904,
  559458933120, 558524354560, 557584724224, 556640042112, 555690308224, 554735522560, 553775685120, 552810795904, 551840854912, 550865862144,
  549885817600, 548900721280, 547910573184, 546915373312, 545915121664, 544909818240, 543899463040, 542884056064, 541863597312, 540838086784,
  539807524480, 538771910400, 537731244544, 536685526912, 535634757504, 534578936320, 533518063360, 532452138624, 531381162112, 530305133824,
  529224053760, 528137921920, 527046738304, 525950502912, 524849215744, 523742876800, 522631486080, 521515043584, 520393549312, 519267003264,
  518135405440, 516998755840, 515857054464, 514710301312, 513558496384, 512401639680, 511239731200, 510072770944, 508900758912, 507723695104,
  506541579520, 505354412160, 504162193024, 502964922112, 501762599424, 500555224960, 499342798720, 498125320704, 496902790912, 495675209344,
  494442576000, 493204890880, 491962153984, 490714365312, 489461524864, 488203632640, 486940688640, 485672692864, 484399645312, 483121545984,
  481838394880, 480550192000, 479256937344, 477958630912, 476655272704, 475346862720, 474033400960, 472714887424, 471391322112, 470062705024,
  468729036160, 467390315520, 466046543104, 464697718912, 463343842944, 461984915200, 460620935680, 459251904384, 457877821312, 456498686464,
  455114499840, 453725261440, 452330971264, 450931629312, 449527235584, 448117790080, 446703292800, 445283743744, 443859142912, 442429490304,
  440994785920, 439555029760, 438110221824, 436660362112, 435205450624, 433745487360, 432280472320, 430810405504, 429335286912, 427855116544,
  426369894400, 424879620480, 423384294784, 421883917312, 420378488064, 418868007040, 417352474240, 415831889664, 414306253312, 412775565184,
  411239825280, 409699033600, 408153190144, 406602294912, 405046347904, 403485349120, 401919298560, 400348196224, 398772042112, 397190836224,
  395604578560, 394013269120, 392416907904, 390815494912, 389209030144, 387597513600, 385980945280, 384359325184, 382732653312, 381100929664,
  379464154240, 377822327040, 376175448064, 374523517312, 372866534784, 371204500480, 369537414400, 367865276544, 366188086912, 364505845504,
  362818552320, 361126207360, 359428810624, 357726362112, 356018861824, 354306309760, 352588705920, 350866050304, 349138342912, 347405583744,
  345667772800, 343924910080, 342176995584, 340424029312, 338666011264, 336902941440, 335134819840, 333361646464, 331583421312, 329800144384,
  328011815680, 326218435200, 324420002944, 322616518912, 320807983104, 318994395520, 317175756160, 315352065024, 313523322112, 311689527424,
  309850680960, 308006782720, 306157832704, 304303830912, 302444777344, 300580672000, 298711514880, 296837305984, 294958045312, 293073732864,
  291184368640, 289289952640, 287390484864, 285485965312, 283576393984, 281661770880, 279742096000, 277817369344, 275887590912, 273952760704,
  272012878720, 270067944960, 268117959424, 266162922112, 264202833024, 262237692160, 260267499520, 258292255104, 256311958912, 254326610944,
  252336211200, 250340759680, 248340256384, 246334701312, 244324094464, 242308435840, 240287725440, 238261963264, 236231149312, 234195283584,
  232154366080, 230108396800, 228057375744, 226001302912, 223940178304, 221874001920, 219802773760, 217726493824, 215645162112, 213558778624,
  211467343360, 209370856320, 207269317504, 205162726912, 203051084544, 200934390400, 198812644480, 196685846784, 194553997312, 192417096064,
  190275143040, 188128138240, 185976081664, 183818973312, 181656813184, 179489601280, 177317337600, 175140022144, 172957654912, 170770235904,
  168577765120, 166380242560, 164177668224, 161970042112, 159757364224, 157539634560, 155316853120, 153089019904, 150856134912, 148618198144,
  146375209600, 144127169280, 141874077184, 139615933312, 137352737664, 135084490240, 132811191040, 130532840064, 128249437312, 125960982784,
  123667476480, 121368918400, 119065308544, 116756646912, 114442933504, 112124168320, 109800351360, 107471482624, 105137562112, 102798589824,
  100454565760, 98105489920, 95751362304, 93392182912, 91027951744, 88658668800, 86284334080, 83904947584, 81520509312, 79131019264,
  76736477440, 74336883840, 71932238464, 69522541312, 67107792384, 64687991680, 62263139200, 59833234944, 57398278912, 54958271104,
  52513211520, 50063100160, 47607937024, 45147722112, 42682455424, 40212136960, 37736766720, 35256344704, 32770870912, 30280345344,
  27784768000, 25284138880, 22778457984, 20267725312, 17751940864, 15231104640, 12705216640, 10174276864, 7638285312, 5097241984,
  2551146880, 0]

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
[0, 363914415, 727109325, 1089584730, 1451340630, 1812377025, 2172693915, 2532291300, 2891169180, 3249327554,
  3606766423, 3963485787, 4319485646, 4674766000, 5029326849, 5383168193, 5736290032, 6088692366, 6440375195, 6791338519,
  7141582338, 7491106652, 7839911461, 8187996765, 8535362564, 8882008858, 9227935647, 9573142931, 9917630710, 10261398984,
  10604447753, 10946777017, 11288386776, 11629277030, 11969447779, 12308899023, 12647630762, 12985642996, 13322935725, 13659508949,
  13995362668, 14330496882, 14664911592, 14998606797, 15331582497, 15663838692, 15995375382, 16326192567, 16656290247, 16985668422,
  17314327092, 17642266257, 17969485917, 18295986073, 18621766724, 18946827870, 19271169511, 19594791647, 19917694278, 20239877404,
  20561341025, 20882085141, 21202109752, 21521414858, 21840000459, 22157866555, 22475013146, 22791440232, 23107147813, 23422135889,
  23736404460, 24049953525, 24362783085, 24674893140, 24986283690, 25296954735, 25606906275, 25916138309, 26224650838, 26532443862,
  26839517381, 27145871394, 27451505902, 27756420905, 28060616402, 28364092394, 28666848881, 28968885862, 29270203338, 29570801309,
  29870679774, 30169838734, 30468278188, 30765998137, 31062998580, 31359279518, 31654840950, 31949682877, 32243805298, 32537208214,
  32829891624, 33121855529, 33413099928, 33703624822, 33993430210, 34282516093, 34570882470, 34858529342, 35145456708, 35431664569,
  35717152925, 36001921775, 36285971120, 36569300959, 36851911293, 37133802122, 37414973445, 37695425263, 37975157576, 38254170384,
  38532463686, 38810037483, 39086891775, 39363026562, 39638441844, 39913137621, 40187113893, 40460370660, 40732907922, 41004725679,
  41275823932, 41546202680, 41815861923, 42084801661, 42353021895, 42620522624, 42887303849, 43153365569, 43418707785, 43683330496,
  43947233703, 44210417406, 44472881604, 44734626298, 44995651488, 45255957174, 45515543355, 45774410032, 46032557205, 46289984874,
  46546693039, 46802681700, 47057950857, 47312500510, 47566330659, 47819441304, 48071832445, 48323504081, 48574456213, 48824688841,
  49074201965, 49322995585, 49571069701, 49818424313, 50065059420, 50310975023, 50556171122, 50800647716, 51044404806, 51287442391,
  51529760472, 51771359048, 52012238120, 52252397687, 52491837749, 52730558306, 52968559358, 53205840905, 53442402947, 53678245484,
  53913368516, 54147772042, 54381456063, 54614420578, 54846665588, 55078191092, 55308997090, 55539083582, 55768450568, 55997098048,
  56225026022, 56452234489, 56678723450, 56904492904, 57129542852, 57353873293, 57577484227, 57800375654, 58022547574, 58243999987,
  58464732893, 58684746292, 58904040184, 59122614568, 59340469445, 59557604814, 59774020676, 59989717031, 60204693878, 60418951218,
  60632489050, 60845307374, 61057406191, 61268785500, 61479445302, 61689385597, 61898606384, 62107107664, 62314889437, 62521951702,
  62728294460, 62933917711, 63138821455, 63343005693, 63546470424, 63749215648, 63951241366, 64152547578, 64353134284, 64553001484,
  64752149178, 64950577367, 65148286051, 65345275230, 65541544904, 65737095074, 65931925739, 66126036900, 66319428558, 66512100712,
  66704053363, 66895286511, 67085800156, 67275594299, 67464668939, 67653024078, 67840659715, 68027575850, 68213772484, 68399249617,
  68584007250, 68768045382, 68951364014, 69133963146, 69315842778, 69497002910, 69677443543, 69857164676, 70036166310, 70214448444,
  70392011079, 70568854215, 70744977852, 70920381990, 71095066629, 71269031769, 71442277410, 71614803551, 71786610193, 71957697336,
  72128064979, 72297713122, 72466641765, 72634850908, 72802340551, 72969110693, 73135161334, 73300492474, 73465104112, 73628996248,
  73792168881, 73954622012, 74116355639, 74277369763, 74437664383, 74597239498, 74756095108, 74914231213, 75071647812, 75228344904,
  75384322489, 75539580566, 75694119135, 75847938195, 76001037746, 76153417787, 76305078318, 76456019338, 76606240847, 76755742843,
  76904525327, 77052588298, 77199931755, 77346555698, 77492460126, 77637645039, 77782110437, 77925856319, 78068882684, 78211189533,
  78352776865, 78493644679, 78633792975, 78773221753, 78911931013, 79049920755, 79187190978, 79323741682, 79459572868, 79594684535,
  79729076683, 79862749312, 79995702422, 80127936014, 80259450088, 80390244644, 80520319682, 80649675203, 80778311207, 80906227694,
  81033424665, 81159902121, 81285660062, 81410698489, 81535017403, 81658616805, 81781496695, 81903657074, 82025097944, 82145819305,
  82265821159, 82385103506, 82503666348, 82621509686, 82738633521, 82855037855, 82970722689, 83085688024, 83199933862, 83313460204,
  83426267052, 83538354407, 83649722271, 83760370645, 83870299531, 83979508931, 84087998846, 84195769277, 84302820226, 84409151695,
  84514763685, 84619656197, 84723829233, 84827282794, 84930016881, 85032031495, 85133326638, 85233902310, 85333758512, 85432895244,
  85531312508, 85629010303, 85725988630, 85822247489, 85917786879, 86012606801, 86106707254, 86200088237, 86292749750, 86384691791,
  86475914360, 86566417455, 86656201075, 86745265218, 86833609883, 86921235068, 87008140770, 87094326988, 87179793719, 87264540960,
  87348568710, 87431876965, 87514465723, 87596334981, 87677484735, 87757914983, 87837625722, 87916616949, 87994888660, 88072440852,
  88149273522, 88225386667, 88300780284, 88375454369, 88449408918, 88522643929, 88595159398, 88666955323, 88738031700, 88808388526,
  88878025798, 88946943513, 89015141668, 89082620261, 89149379289, 89215418750, 89280738641, 89345338960, 89409219706, 89472380876,
  89534822469, 89596544484, 89657546919, 89717829773, 89777393046, 89836236737, 89894360845, 89951765371, 90008450315, 90064415677,
  90119661457, 90174187657, 90227994278, 90281081321, 90333448788, 90385096681, 90436025002, 90486233754, 90535722939, 90584492561,
  90632542623, 90679873129, 90726484083, 90772375489, 90817547351, 90861999674, 90905732463, 90948745724, 90991039462, 91032613683,
  91073468393, 91113603598, 91153019305, 91191715520, 91229692251, 91266949504, 91303487287, 91339305607, 91374404471, 91408783888,
  91442443865, 91475384410, 91507605531, 91539107237, 91569889535, 91599952433, 91629295940, 91657920063, 91685824811, 91713010191,
  91739476211, 91765222879, 91790250202, 91814558187, 91838146841, 91861016171, 91883166183, 91904596882, 91925308274, 91945300364,
  91964573157, 91983126656, 92000960864, 92018075784, 92034471417, 92050147764, 92065104825, 92079342599, 92092861084, 92105660277,
  92117740174, 92129100768, 92139742053, 92149664020, 92158866658, 92167349956, 92175113900, 92182158474, 92188483663, 92194089449,
  92198975813, 92203142736, 92206590197, 92209318176, 92211326651, 92212615600, 92213185001, 92213034832, 92212165070, 92210575693,
  92208266678, 92205238004, 92201489648, 92197021589, 92191833805, 92185926276, 92179298982, 92171951904, 92163885023, 92155098322,
  92145591783, 92135365390, 92124419129, 92112752985, 92100366945, 92087260998, 92073435132, 92058889339, 92043623610, 92027637938,
  92010932317, 91993506743, 91975361212, 91956495723, 91936910276, 91916604872, 91895579513, 91873834204, 91851368950, 91828183758,
  91804278637, 91779653597, 91754308650, 91728243809, 91701459088, 91673954504, 91645730074, 91616785818, 91587121756, 91556737909,
  91525634301, 91493810957, 91461267902, 91428005164, 91394022771, 91359320752, 91323899138, 91287757960, 91250897251, 91213317045,
  91175017376, 91135998279, 91096259791, 91055801948, 91014624788, 90972728348, 90930112668, 90886777786, 90842723742, 90797950575,
  90752458326, 90706247034, 90659316739, 90611667481, 90563299300, 90514212235, 90464406324, 90413881607, 90362638121, 90310675903,
  90257994989, 90204595415, 90150477214, 90095640420, 90040085064, 89983811176, 89926818785, 89869107917, 89810678596, 89751530845,
  89691664684, 89631080131, 89569777201, 89507755906, 89445016255, 89381558254, 89317381906, 89252487210, 89186874161, 89120542750,
  89053492963, 88985724783, 88917238187, 88848033147, 88778109631, 88707467599, 88636107007, 88564027803, 88491229930, 88417713323,
  88343477910, 88268523611, 88192850337, 88116457992, 88039346469, 87961515653, 87882965417, 87803695623, 87723706123, 87642996756,
  87561567347, 87479417707, 87396547632, 87312956902, 87228645279, 87143612542, 87057858489, 86971382936, 86884185714, 86796266671,
  86707625670, 86618262596, 86528177343, 86437369820, 86345839951, 86253587673, 86160612939, 86066915713, 85972495972, 85877353707,
  85781488920, 85684901625, 85587591846, 85489559620, 85390804993, 85291328022, 85191128774, 85090207324, 84988563757, 84886198167,
  84783110656, 84679301334, 84574770319, 84469517735, 84363543714, 84256848394, 84149431920, 84041294442, 83932436117, 83822857105,
  83712557572, 83601537688, 83489797627, 83377337567, 83264157690, 83150258186, 83035639256, 82920301104, 82804243934, 82687467953,
  82569973365, 82451760378, 82332829197, 82213180027, 82092813078, 81971728558, 81849926673, 81727407627, 81604171620, 81480218850,
  81355549511, 81230163795, 81104061889, 80977243977, 80849710236, 80721460840, 80592495956, 80462815747, 80332420370, 80201309974,
  80069484705, 79936944702, 79803690096, 79669721010, 79535037557, 79399639842, 79263527959, 79126701994, 78989162021, 78850908103,
  78711940291, 78572258625, 78431863133, 78290753829, 78148930714, 78006393776, 77863142989, 77719178311, 77574499683, 77429107032,
  77283000266, 77136179276, 76988643935, 76840394097, 76691429596, 76541750247, 76391355842, 76240246152, 76088420925, 75935879886,
  75782622735, 75628649146, 75473958768, 75318551220, 75162426094, 75005582953, 74848021328, 74689740720, 74530740594, 74371020381,
  74210579475, 74049417231, 73887532965, 73724925949, 73561595413, 73397540539, 73232760462, 73067254266, 72901020979, 72734059572,
  72566368957, 72397947980, 72228795418, 72058909975, 71888290277, 71716934865, 71544842187, 71372010593, 71198438321, 71024123490,
  70849064082, 70673257929, 70496702686, 70319395798, 70141339388, 69962535625, 69782986556, 69602694067, 69421660091, 69239886524,
  69057375945, 68874129573, 68690149234, 68505436717, 68319993774, 68133822120, 67946923432, 67759299350, 67570951477, 67381881333,
  67192090446, 67001580306, 66810352365, 66618408038, 66425748702, 66232375648, 66038290176, 65843493550, 65647986993, 65451771691,
  65254848741, 65057219251, 64858884290, 64659844888, 64460102035, 64259656682, 64058509740, 63856662078, 63654114474, 63450867717,
  63246922555, 63042279697, 62836939808, 62630903511, 62424172064, 62216747240, 62008629403, 61799818990, 61590316276, 61380121494,
  61169234949, 60957656782, 60745387088, 60532426647, 60318775455, 60104433460, 59889400563, 59673676614, 59457261416, 59240154722,
  59022356364, 58803865992, 58584683203, 58364807540, 58144238631, 57922975911, 57701018757, 57478366634, 57255018805, 57030974916,
  56806234255, 56580795899, 56354658863, 56127822097, 55900284487, 55672045012, 55443102423, 55213455399, 54983102550, 54752042413,
  54520273622, 54287794561, 54054603534, 53820698766, 53586078661, 53350741412, 53114684724, 52877906629, 52640404973, 52402177332,
  52163221500, 51923534824, 51683114945, 51441958950, 51200064111, 50957427499, 50714046048, 50469916594, 50225035809, 49979400196,
  49733006139, 49485849868, 49237927453, 48989234812, 48739767647, 48489521660, 48238492163, 47986674257, 47734062823, 47480652507,
  47226437702, 46971412539, 46715570858, 46458906197, 46201411765, 45943080504, 45683904858, 45423876852, 45162988059, 44901229550,
  44638591844, 44375064853, 44110637809, 43845299214, 43579036650, 43311836710, 43043684845, 42774565157, 42504460160, 42233350413,
  41961214072, 41688026226, 41413757179, 41139012483, 40863800061, 40588106534, 40311912918, 40035227154, 39758046361, 39480461235,
  39202297475, 38923635368, 38644471901, 38364804022, 38084628636, 37803942604, 37522742745, 37241025832, 36958782690, 36676015907,
  36392722115, 36108897896, 35824539783, 35539644257, 35254201555, 34968214250, 34681678661, 34394591062, 34106947645, 33818738087,
  33529964949, 33240624266, 32950711982, 32660223989, 32369156112, 32077504107, 31785263659, 31492423453, 31198985962, 30904946648,
  30610300892, 30315043995, 30019171174, 29722765336, 29425894859, 29128378405, 28830225586, 28531416123, 28231944516, 27931820552,
  27631023143, 27329546495, 27027479725, 26724721641, 26421266062, 26117106712, 25812237154, 25506650831, 25200341067, 24893318159,
  24585557944, 24277053301, 23967796914, 23657799338, 23347034893, 23035495788, 22723192732, 22410098787, 22096263146, 21781638950,
  21466197943, 21149931120, 20832829203, 20514882696, 20196102709, 19876458331, 19555939281, 19234535017, 18912234660, 18589049520,
  18264945584, 17939910996, 17613933567, 17287035038, 16959186260, 16630321850, 16300482357, 15969641307, 15637761586, 15304869053,
  14970903548, 14635900495, 14299785499, 13962579761, 13624254489, 13284788860, 12944166965, 12602364530, 12259356077, 11915122710,
  11569640794, 11222885829, 10874834091, 10525453269, 10174739327, 9822636934, 9469114261, 9114137750, 8757671667, 8399677817,
  8040116420, 7678943922, 7316114896, 6951580005, 6585297801, 6217196422, 5847214068, 5475283711, 5101331830, 4725277735,
  4347033000, 3966499064, 3583570367, 3198115814, 2809994441, 2419044144, 2025075338, 1627865503, 1227142977, 822575983,
  413744054, 0]

private def eVec130 : List Nat :=
[0, 3805594, 7607949, 11407030, 15202803, 18995233, 22784285, 26569926, 30352121, 34130835,
  37906035, 41677687, 45445756, 49210209, 52971012, 56728130, 60481530, 64231179, 67977042, 71719086,
  75457277, 79191583, 82921969, 86648402, 90370850, 94089279, 97803655, 101513946, 105220118, 108922140,
  112619977, 116313598, 120002969, 123688057, 127368831, 131045258, 134717305, 138384940, 142048131, 145706845,
  149361050, 153010714, 156655806, 160296293, 163932143, 167563325, 171189807, 174811556, 178428543, 182040735,
  185648100, 189250608, 192848227, 196440925, 200028673, 203611438, 207189190, 210761897, 214329530, 217892057,
  221449447, 225001670, 228548696, 232090494, 235627033, 239158284, 242684215, 246204798, 249720002, 253229796,
  256734151, 260233038, 263726426, 267214286, 270696588, 274173302, 277644400, 281109852, 284569628, 288023700,
  291472038, 294914613, 298351397, 301782360, 305207474, 308626710, 312040039, 315447433, 318848863, 322244301,
  325633719, 329017089, 332394381, 335765569, 339130625, 342489520, 345842227, 349188717, 352528964, 355862940,
  359190617, 362511968, 365826966, 369135584, 372437794, 375733569, 379022882, 382305708, 385582018, 388851786,
  392114986, 395371590, 398621574, 401864909, 405101571, 408331533, 411554768, 414771251, 417980956, 421183857,
  424379929, 427569145, 430751481, 433926910, 437095408, 440256949, 443411508, 446559059, 449699579, 452833042,
  455959422, 459078696, 462190839, 465295826, 468393633, 471484235, 474567608, 477643728, 480712571, 483774112,
  486828329, 489875196, 492914691, 495946790, 498971469, 501988704, 504998473, 508000752, 510995517, 513982747,
  516962418, 519934506, 522898990, 525855846, 528805051, 531746585, 534680423, 537606543, 540524925, 543435544,
  546338379, 549233409, 552120611, 554999963, 557871445, 560735034, 563590709, 566438448, 569278230, 572110035,
  574933841, 577749626, 580557371, 583357054, 586148654, 588932152, 591707526, 594474756, 597233822, 599984703,
  602727380, 605461832, 608188040, 610905983, 613615642, 616316997, 619010029, 621694719, 624371046, 627038992,
  629698538, 632349664, 634992352, 637626583, 640252338, 642869598, 645478344, 648078560, 650670225, 653253322,
  655827833, 658393739, 660951023, 663499666, 666039652, 668570962, 671093579, 673607485, 676112663, 678609096,
  681096767, 683575658, 686045753, 688507035, 690959487, 693403092, 695837834, 698263696, 700680662, 703088717,
  705487843, 707878024, 710259245, 712631490, 714994743, 717348989, 719694212, 722030396, 724357526, 726675588,
  728984565, 731284443, 733575207, 735856842, 738129333, 740392666, 742646827, 744891800, 747127572, 749354128,
  751571454, 753779536, 755978361, 758167914, 760348182, 762519152, 764680809, 766833140, 768976133, 771109773,
  773234048, 775348945, 777454451, 779550554, 781637240, 783714496, 785782312, 787840673, 789889568, 791928986,
  793958912, 795979337, 797990248, 799991632, 801983480, 803965778, 805938516, 807901682, 809855265, 811799255,
  813733639, 815658407, 817573548, 819479052, 821374908, 823261105, 825137633, 827004482, 828861642, 830709102,
  832546852, 834374883, 836193185, 838001748, 839800563, 841589620, 843368909, 845138422, 846898150, 848648083,
  850388212, 852118529, 853839025, 855549691, 857250518, 858941499, 860622625, 862293888, 863955279, 865606791,
  867248415, 868880145, 870501971, 872113887, 873715886, 875307959, 876890100, 878462301, 880024555, 881576855,
  883119195, 884651568, 886173966, 887686384, 889188815, 890681252, 892163690, 893636122, 895098543, 896550945,
  897993324, 899425674, 900847989, 902260264, 903662492, 905054670, 906436791, 907808851, 909170844, 910522766,
  911864612, 913196377, 914518057, 915829646, 917131142, 918422538, 919703833, 920975020, 922236096, 923487058,
  924727902, 925958623, 927179219, 928389686, 929590020, 930780218, 931960278, 933130196, 934289969, 935439594,
  936579069, 937708391, 938827557, 939936565, 941035412, 942124098, 943202618, 944270971, 945329156, 946377171,
  947415013, 948442681, 949460174, 950467489, 951464627, 952451586, 953428363, 954394960, 955351374, 956297604,
  957233651, 958159513, 959075189, 959980680, 960875986, 961761105, 962636038, 963500784, 964355345, 965199719,
  966033908, 966857911, 967671729, 968475363, 969268813, 970052081, 970825166, 971588070, 972340794, 973083340,
  973815707, 974537899, 975249916, 975951759, 976643431, 977324933, 977996267, 978657435, 979308439, 979949282,
  980579964, 981200490, 981810861, 982411079, 983001148, 983581070, 984150848, 984710485, 985259984, 985799347,
  986328579, 986847683, 987356662, 987855519, 988344258, 988822884, 989291399, 989749807, 990198113, 990636321,
  991064434, 991482458, 991890396, 992288254, 992676034, 993053744, 993421386, 993778966, 994126489, 994463960,
  994791384, 995108767, 995416113, 995713428, 996000719, 996277989, 996545245, 996802494, 997049740, 997286990,
  997514250, 997731526, 997938824, 998136151, 998323513, 998500917, 998668370, 998825878, 998973448, 999111087,
  999238802, 999356600, 999464489, 999562475, 999650567, 999728771, 999797095, 999855547, 999904135, 999942866,
  999971748, 999990790, 1000000000, 999999385, 999988955, 999968717, 999938679, 999898852, 999849242, 999789859,
  999720712, 999641810, 999553161, 999454774, 999346660, 999228827, 999101284, 998964041, 998817107, 998660493,
  998494207, 998318259, 998132660, 997937419, 997732546, 997518051, 997293945, 997060237, 996816939, 996564060,
  996301611, 996029602, 995748045, 995456950, 995156327, 994846188, 994526543, 994197405, 993858783, 993510689,
  993153134, 992786130, 992409689, 992023821, 991628538, 991223852, 990809775, 990386319, 989953496, 989511317,
  989059795, 988598942, 988128771, 987649293, 987160522, 986662469, 986155148, 985638571, 985112751, 984577701,
  984033433, 983479962, 982917299, 982345459, 981764455, 981174299, 980575006, 979966590, 979349063, 978722439,
  978086733, 977441958, 976788128, 976125258, 975453361, 974772452, 974082545, 973383655, 972675795, 971958981,
  971233228, 970498549, 969754960, 969002476, 968241111, 967470881, 966691801, 965903885, 965107150, 964301611,
  963487283, 962664182, 961832322, 960991721, 960142393, 959284355, 958417622, 957542211, 956658137, 955765416,
  954864065, 953954099, 953035537, 952108392, 951172683, 950228425, 949275636, 948314331, 947344528, 946366243,
  945379494, 944384297, 943380669, 942368627, 941348188, 940319370, 939282190, 938236665, 937182812, 936120650,
  935050194, 933971464, 932884476, 931789248, 930685798, 929574143, 928454303, 927326293, 926190133, 925045840,
  923893432, 922732927, 921564345, 920387701, 919203016, 918010307, 916809593, 915600891, 914384221, 913159601,
  911927050, 910686585, 909438225, 908181990, 906917898, 905645968, 904366218, 903078667, 901783334, 900480239,
  899169399, 897850834, 896524563, 895190605, 893848980, 892499705, 891142801, 889778286, 888406180, 887026502,
  885639271, 884244507, 882842229, 881432456, 880015208, 878590504, 877158364, 875718808, 874271856, 872817527,
  871355843, 869886822, 868410487, 866926857, 865435953, 863937797, 862432408, 860919808, 859400018, 857873060,
  856338954, 854797722, 853249386, 851693967, 850131487, 848561968, 846985431, 845401899, 843811394, 842213937,
  840609551, 838998258, 837380081, 835755041, 834123162, 832484466, 830838975, 829186711, 827527699, 825861960,
  824189517, 822510393, 820824611, 819132193, 817433164, 815727545, 814015359, 812296631, 810571382, 808839637,
  807101417, 805356747, 803605650, 801848148, 800084266, 798314026, 796537452, 794754566, 792965393, 791169956,
  789368278, 787560382, 785746292, 783926032, 782099624, 780267092, 778428459, 776583750, 774732986, 772876192,
  771013392, 769144608, 767269864, 765389183, 763502588, 761610104, 759711754, 757807560, 755897546, 753981736,
  752060152, 750132819, 748199759, 746260995, 744316552, 742366452, 740410718, 738449373, 736482441, 734509946,
  732531909, 730548354, 728559304, 726564782, 724564812, 722559415, 720548616, 718532436, 716510899, 714484028,
  712451846, 710414374, 708371637, 706323656, 704270455, 702212055, 700148480, 698079753, 696005894, 693926928,
  691842877, 689753762, 687659606, 685560432, 683456262, 681347117, 679233021, 677113994, 674990060, 672861241,
  670727557, 668589032, 666445687, 664297543, 662144623, 659986949, 657824541, 655657422, 653485613, 651309136,
  649128012, 646942262, 644751908, 642556972, 640357487, 638153491, 635945016, 633732098, 631514770, 629293067,
  627067023, 624836670, 622602042, 620363171, 618120091, 615872834, 613621432, 611365916, 609106319, 606842671,
  604575005, 602303350, 600027738, 597748198, 595464762, 593177460, 590886320, 588591372, 586292646, 583990171,
  581683976, 579374089, 577060538, 574743352, 572422559, 570098187, 567770263, 565438814, 563103867, 560765450,
  558423589, 556078310, 553729641, 551377606, 549022233, 546663545, 544301570, 541936332, 539567857, 537196168,
  534821292, 532443253, 530062074, 527677780, 525290395, 522899943, 520506448, 518109932, 515710419, 513307932,
  510902494, 508494128, 506082856, 503668701, 501251684, 498831828, 496409154, 493983685, 491555441, 489124444,
  486690716, 484254277, 481815148, 479373350, 476928903, 474481828, 472032145, 469579873, 467125034, 464667646,
  462207730, 459745304, 457280388, 454813002, 452343163, 449870892, 447396206, 444919125, 442439666, 439957849,
  437473691, 434987209, 432498423, 430007350, 427514007, 425018412, 422520581, 420020534, 417518285, 415013854,
  412507255, 409998506, 407487623, 404974623, 402459522, 399942336, 397423082, 394901775, 392378430, 389853064,
  387325693, 384796331, 382264994, 379731697, 377196455, 374659283, 372120196, 369579209, 367036336, 364491592,
  361944992, 359396549, 356846277, 354294191, 351740305, 349184633, 346627187, 344067983, 341507033, 338944351,
  336379950, 333813844, 331246046, 328678248, 326110450, 323542652, 320974854, 318407056, 315839258, 313271460,
  310703662, 308135864, 305568066, 303000268, 300432470, 297864672, 295296874, 292729076, 290161278, 287593480,
  285025682, 282457884, 279890086, 277322288, 274754490, 272186692, 269618894, 267051096, 264483297, 261915498,
  259347699, 256779900, 254212101, 251644302, 249076503, 246508704, 243940905, 241373106, 238805307, 236237508,
  233669709, 231101910, 228534111, 225966312, 223398513, 220830714, 218262915, 215695116, 213127317, 210559518,
  207991719, 205423920, 202856121, 200288322, 197720523, 195152724, 192584925, 190017126, 187449327, 184881528,
  182313729, 179745930, 177178131, 174610332, 172042533, 169474734, 166906935, 164339136, 161771337, 159203538,
  156635739, 154067940, 151500141, 148932342, 146364543, 143796744, 141228945, 138661146, 136093347, 133525548,
  130957749, 128389950, 125822151, 123254352, 120686553, 118118754, 115550955, 112983156, 110415357, 107847558,
  105279759, 102711960, 100144161, 97576362, 95008563, 92440764, 89872965, 87305166, 84737367, 82169568,
  79601769, 77033970, 74466171, 71898372, 69330573, 66762774, 64194975, 61627176, 59059377, 56491578,
  53923779, 51355980, 48788181, 46220382, 43652583, 41084784, 38516985, 35949186, 33381387, 30813588,
  28245789, 25677990, 23110191, 20542392, 17974593, 15406794, 12838995, 10271196, 7703397, 5135598,
  2567799, 0]

private def u130 : List Nat :=
[0, 363914416, 727109326, 1089584731, 1451340631, 1812377026, 2172693916, 2532291301, 2891169181, 3249327555,
  3606766424, 3963485788, 4319485647, 4674766001, 5029326851, 5383168195, 5736290034, 6088692368, 6440375197, 6791338521,
  7141582340, 7491106654, 7839911463, 8187996767, 8535362566, 8882008860, 9227935649, 9573142934, 9917630713, 10261398987,
  10604447756, 10946777020, 11288386779, 11629277033, 11969447782, 12308899026, 12647630765, 12985642999, 13322935728, 13659508952,
  13995362671, 14330496886, 14664911596, 14998606801, 15331582501, 15663838696, 15995375386, 16326192571, 16656290251, 16985668426,
  17314327096, 17642266261, 17969485921, 18295986077, 18621766729, 18946827875, 19271169516, 19594791652, 19917694283, 20239877409,
  20561341030, 20882085146, 21202109757, 21521414863, 21840000464, 22157866560, 22475013151, 22791440237, 23107147818, 23422135895,
  23736404466, 24049953531, 24362783091, 24674893146, 24986283696, 25296954741, 25606906281, 25916138315, 26224650844, 26532443868,
  26839517387, 27145871400, 27451505908, 27756420912, 28060616409, 28364092401, 28666848888, 28968885869, 29270203345, 29570801316,
  29870679781, 30169838741, 30468278195, 30765998144, 31062998587, 31359279525, 31654840957, 31949682884, 32243805306, 32537208222,
  32829891632, 33121855537, 33413099936, 33703624830, 33993430218, 34282516101, 34570882478, 34858529350, 35145456716, 35431664577,
  35717152933, 36001921783, 36285971128, 36569300968, 36851911302, 37133802131, 37414973454, 37695425272, 37975157585, 38254170393,
  38532463695, 38810037492, 39086891784, 39363026571, 39638441853, 39913137630, 40187113902, 40460370669, 40732907931, 41004725689,
  41275823942, 41546202690, 41815861933, 42084801671, 42353021905, 42620522634, 42887303859, 43153365579, 43418707795, 43683330506,
  43947233713, 44210417416, 44472881614, 44734626308, 44995651498, 45255957185, 45515543366, 45774410043, 46032557216, 46289984885,
  46546693050, 46802681711, 47057950868, 47312500521, 47566330670, 47819441315, 48071832456, 48323504092, 48574456224, 48824688852,
  49074201976, 49322995596, 49571069713, 49818424325, 50065059432, 50310975035, 50556171134, 50800647728, 51044404818, 51287442403,
  51529760484, 51771359060, 52012238132, 52252397699, 52491837761, 52730558318, 52968559370, 53205840917, 53442402959, 53678245496,
  53913368529, 54147772055, 54381456076, 54614420591, 54846665601, 55078191105, 55308997103, 55539083595, 55768450581, 55997098061,
  56225026035, 56452234502, 56678723463, 56904492917, 57129542865, 57353873306, 57577484240, 57800375667, 58022547588, 58244000001,
  58464732907, 58684746306, 58904040198, 59122614582, 59340469459, 59557604828, 59774020690, 59989717045, 60204693892, 60418951232,
  60632489064, 60845307388, 61057406205, 61268785514, 61479445316, 61689385611, 61898606398, 62107107678, 62314889452, 62521951717,
  62728294475, 62933917726, 63138821470, 63343005708, 63546470439, 63749215663, 63951241381, 64152547593, 64353134299, 64553001499,
  64752149193, 64950577382, 65148286066, 65345275245, 65541544919, 65737095089, 65931925754, 66126036915, 66319428573, 66512100727,
  66704053379, 66895286527, 67085800172, 67275594315, 67464668955, 67653024094, 67840659731, 68027575866, 68213772500, 68399249633,
  68584007266, 68768045398, 68951364030, 69133963162, 69315842794, 69497002926, 69677443559, 69857164692, 70036166326, 70214448460,
  70392011095, 70568854231, 70744977868, 70920382006, 71095066646, 71269031786, 71442277427, 71614803568, 71786610210, 71957697353,
  72128064996, 72297713139, 72466641782, 72634850925, 72802340568, 72969110710, 73135161351, 73300492491, 73465104129, 73628996265,
  73792168898, 73954622029, 74116355656, 74277369780, 74437664400, 74597239515, 74756095125, 74914231230, 75071647829, 75228344921,
  75384322507, 75539580584, 75694119153, 75847938213, 76001037764, 76153417805, 76305078336, 76456019356, 76606240865, 76755742861,
  76904525345, 77052588316, 77199931773, 77346555716, 77492460144, 77637645057, 77782110455, 77925856337, 78068882702, 78211189551,
  78352776883, 78493644697, 78633792993, 78773221771, 78911931031, 79049920773, 79187190996, 79323741700, 79459572886, 79594684553,
  79729076701, 79862749330, 79995702441, 80127936033, 80259450107, 80390244663, 80520319701, 80649675222, 80778311226, 80906227713,
  81033424684, 81159902140, 81285660081, 81410698508, 81535017422, 81658616824, 81781496714, 81903657093, 82025097963, 82145819324,
  82265821178, 82385103525, 82503666367, 82621509705, 82738633540, 82855037874, 82970722708, 83085688043, 83199933881, 83313460223,
  83426267071, 83538354426, 83649722290, 83760370664, 83870299550, 83979508950, 84087998865, 84195769296, 84302820245, 84409151714,
  84514763704, 84619656216, 84723829252, 84827282814, 84930016901, 85032031515, 85133326658, 85233902330, 85333758532, 85432895264,
  85531312528, 85629010323, 85725988650, 85822247509, 85917786899, 86012606821, 86106707274, 86200088257, 86292749770, 86384691811,
  86475914380, 86566417475, 86656201095, 86745265238, 86833609903, 86921235088, 87008140790, 87094327008, 87179793739, 87264540980,
  87348568730, 87431876985, 87514465743, 87596335001, 87677484755, 87757915003, 87837625742, 87916616969, 87994888680, 88072440872,
  88149273542, 88225386687, 88300780304, 88375454389, 88449408938, 88522643949, 88595159418, 88666955343, 88738031720, 88808388546,
  88878025818, 88946943533, 89015141688, 89082620281, 89149379309, 89215418770, 89280738661, 89345338980, 89409219726, 89472380896,
  89534822489, 89596544504, 89657546939, 89717829793, 89777393066, 89836236757, 89894360865, 89951765391, 90008450335, 90064415697,
  90119661477, 90174187677, 90227994298, 90281081341, 90333448808, 90385096701, 90436025022, 90486233774, 90535722959, 90584492581,
  90632542643, 90679873149, 90726484103, 90772375509, 90817547371, 90861999694, 90905732483, 90948745744, 90991039482, 91032613703,
  91073468413, 91113603618, 91153019325, 91191715540, 91229692271, 91266949524, 91303487307, 91339305627, 91374404491, 91408783908,
  91442443885, 91475384430, 91507605551, 91539107257, 91569889555, 91599952453, 91629295960, 91657920083, 91685824831, 91713010211,
  91739476231, 91765222899, 91790250222, 91814558207, 91838146861, 91861016191, 91883166203, 91904596902, 91925308294, 91945300384,
  91964573177, 91983126676, 92000960884, 92018075804, 92034471437, 92050147784, 92065104845, 92079342619, 92092861104, 92105660297,
  92117740194, 92129100788, 92139742073, 92149664040, 92158866678, 92167349976, 92175113920, 92182158494, 92188483683, 92194089469,
  92198975833, 92203142756, 92206590217, 92209318196, 92211326671, 92212615620, 92213185021, 92213034852, 92212165090, 92210575713,
  92208266698, 92205238024, 92201489668, 92197021609, 92191833825, 92185926296, 92179299002, 92171951924, 92163885043, 92155098342,
  92145591803, 92135365410, 92124419149, 92112753005, 92100366965, 92087261018, 92073435152, 92058889359, 92043623630, 92027637958,
  92010932337, 91993506763, 91975361232, 91956495743, 91936910296, 91916604892, 91895579533, 91873834224, 91851368970, 91828183778,
  91804278657, 91779653617, 91754308670, 91728243829, 91701459108, 91673954524, 91645730094, 91616785838, 91587121776, 91556737929,
  91525634321, 91493810977, 91461267922, 91428005184, 91394022791, 91359320772, 91323899158, 91287757980, 91250897271, 91213317065,
  91175017396, 91135998299, 91096259811, 91055801968, 91014624808, 90972728368, 90930112687, 90886777805, 90842723761, 90797950594,
  90752458345, 90706247053, 90659316758, 90611667500, 90563299319, 90514212254, 90464406343, 90413881626, 90362638140, 90310675922,
  90257995008, 90204595434, 90150477233, 90095640439, 90040085083, 89983811195, 89926818804, 89869107936, 89810678615, 89751530864,
  89691664703, 89631080150, 89569777220, 89507755925, 89445016274, 89381558273, 89317381925, 89252487229, 89186874180, 89120542769,
  89053492982, 88985724802, 88917238206, 88848033166, 88778109650, 88707467618, 88636107026, 88564027822, 88491229949, 88417713342,
  88343477928, 88268523629, 88192850355, 88116458010, 88039346487, 87961515671, 87882965435, 87803695641, 87723706141, 87642996774,
  87561567365, 87479417725, 87396547650, 87312956920, 87228645297, 87143612560, 87057858507, 86971382954, 86884185732, 86796266689,
  86707625688, 86618262614, 86528177361, 86437369838, 86345839969, 86253587691, 86160612957, 86066915731, 85972495990, 85877353725,
  85781488938, 85684901643, 85587591864, 85489559638, 85390805011, 85291328039, 85191128791, 85090207341, 84988563774, 84886198184,
  84783110673, 84679301351, 84574770336, 84469517752, 84363543731, 84256848411, 84149431937, 84041294459, 83932436134, 83822857122,
  83712557589, 83601537705, 83489797644, 83377337584, 83264157707, 83150258203, 83035639273, 82920301121, 82804243951, 82687467970,
  82569973382, 82451760395, 82332829214, 82213180044, 82092813095, 81971728574, 81849926689, 81727407643, 81604171636, 81480218866,
  81355549527, 81230163811, 81104061905, 80977243993, 80849710252, 80721460856, 80592495972, 80462815763, 80332420386, 80201309990,
  80069484721, 79936944718, 79803690112, 79669721026, 79535037573, 79399639858, 79263527975, 79126702010, 78989162037, 78850908119,
  78711940307, 78572258641, 78431863148, 78290753844, 78148930729, 78006393791, 77863143004, 77719178326, 77574499698, 77429107047,
  77283000281, 77136179291, 76988643950, 76840394112, 76691429611, 76541750262, 76391355857, 76240246167, 76088420940, 75935879901,
  75782622750, 75628649161, 75473958783, 75318551235, 75162426109, 75005582968, 74848021343, 74689740734, 74530740608, 74371020395,
  74210579489, 74049417245, 73887532979, 73724925963, 73561595427, 73397540553, 73232760476, 73067254280, 72901020993, 72734059586,
  72566368971, 72397947994, 72228795432, 72058909989, 71888290291, 71716934879, 71544842201, 71372010607, 71198438335, 71024123504,
  70849064095, 70673257942, 70496702699, 70319395811, 70141339401, 69962535638, 69782986569, 69602694080, 69421660104, 69239886537,
  69057375958, 68874129586, 68690149247, 68505436730, 68319993787, 68133822133, 67946923445, 67759299363, 67570951490, 67381881346,
  67192090459, 67001580319, 66810352378, 66618408050, 66425748714, 66232375660, 66038290188, 65843493562, 65647987005, 65451771703,
  65254848753, 65057219263, 64858884302, 64659844900, 64460102047, 64259656694, 64058509752, 63856662090, 63654114486, 63450867729,
  63246922567, 63042279709, 62836939820, 62630903523, 62424172075, 62216747251, 62008629414, 61799819001, 61590316287, 61380121505,
  61169234960, 60957656793, 60745387099, 60532426658, 60318775466, 60104433471, 59889400574, 59673676625, 59457261427, 59240154733,
  59022356375, 58803866003, 58584683214, 58364807551, 58144238642, 57922975921, 57701018767, 57478366644, 57255018815, 57030974926,
  56806234265, 56580795909, 56354658873, 56127822107, 55900284497, 55672045022, 55443102433, 55213455409, 54983102560, 54752042423,
  54520273632, 54287794571, 54054603544, 53820698776, 53586078671, 53350741421, 53114684733, 52877906638, 52640404982, 52402177341,
  52163221509, 51923534833, 51683114954, 51441958959, 51200064120, 50957427508, 50714046057, 50469916603, 50225035818, 49979400205,
  49733006148, 49485849877, 49237927462, 48989234821, 48739767656, 48489521668, 48238492171, 47986674265, 47734062831, 47480652515,
  47226437710, 46971412547, 46715570866, 46458906205, 46201411773, 45943080512, 45683904866, 45423876860, 45162988067, 44901229558,
  44638591852, 44375064861, 44110637817, 43845299222, 43579036658, 43311836717, 43043684852, 42774565164, 42504460167, 42233350420,
  41961214079, 41688026233, 41413757186, 41139012490, 40863800068, 40588106541, 40311912925, 40035227161, 39758046368, 39480461242,
  39202297482, 38923635375, 38644471908, 38364804029, 38084628643, 37803942610, 37522742751, 37241025838, 36958782696, 36676015913,
  36392722121, 36108897902, 35824539789, 35539644263, 35254201561, 34968214256, 34681678667, 34394591068, 34106947651, 33818738093,
  33529964955, 33240624272, 32950711988, 32660223995, 32369156117, 32077504112, 31785263664, 31492423458, 31198985967, 30904946653,
  30610300897, 30315044000, 30019171179, 29722765341, 29425894864, 29128378410, 28830225591, 28531416128, 28231944521, 27931820557,
  27631023148, 27329546500, 27027479730, 26724721646, 26421266066, 26117106716, 25812237158, 25506650835, 25200341071, 24893318163,
  24585557948, 24277053305, 23967796918, 23657799342, 23347034897, 23035495792, 22723192736, 22410098791, 22096263150, 21781638954,
  21466197947, 21149931124, 20832829207, 20514882699, 20196102712, 19876458334, 19555939284, 19234535020, 18912234663, 18589049523,
  18264945587, 17939910999, 17613933570, 17287035041, 16959186263, 16630321853, 16300482360, 15969641310, 15637761589, 15304869056,
  14970903551, 14635900498, 14299785502, 13962579763, 13624254491, 13284788862, 12944166967, 12602364532, 12259356079, 11915122712,
  11569640796, 11222885831, 10874834093, 10525453271, 10174739329, 9822636936, 9469114263, 9114137752, 8757671669, 8399677819,
  8040116422, 7678943924, 7316114897, 6951580006, 6585297802, 6217196423, 5847214069, 5475283712, 5101331831, 4725277736,
  4347033001, 3966499065, 3583570368, 3198115815, 2809994442, 2419044145, 2025075339, 1627865504, 1227142978, 822575984,
  413744055, 0]

private def c169_out : List Nat :=
[0, 342365187, 684094439, 1025187474, 1365644010, 1705463766, 2044646463, 2383191821, 2721099562, 3058369407,
  3395001079, 3730994302, 4066348800, 4401064298, 4735140521, 5068577196, 5401374049, 5733530808, 6065047202, 6395922959,
  6726157809, 7055751483, 7384703711, 7713014225, 8040682758, 8367709043, 8694092814, 9019833805, 9344931752, 9669386390,
  9993197456, 10316364687, 10638887822, 10960766598, 11282000756, 11602590035, 11922534176, 12241832921, 12560486011, 12878493189,
  13195854199, 13512568785, 13828636692, 14144057665, 14458831450, 14772957795, 15086436447, 15399267154, 15711449665, 16022983729,
  16333869097, 16644105520, 16953692750, 17262630539, 17570918639, 17878556805, 18185544791, 18491882351, 18797569242, 19102605220,
  19406990042, 19710723465, 20013805248, 20316235150, 20618012931, 20919138351, 21219611172, 21519431155, 21818598062, 22117111656,
  22414971701, 22712177962, 23008730204, 23304628192, 23599871693, 23894460474, 24188394302, 24481672946, 24774296175, 25066263759,
  25357575468, 25648231073, 25938230346, 26227573059, 26516258986, 26804287900, 27091659575, 27378373786, 27664430309, 27949828920,
  28234569396, 28518651515, 28802075055, 29084839795, 29366945515, 29648391995, 29929179015, 30209306357, 30488773804, 30767581138,
  31045728142, 31323214601, 31600040300, 31876205024, 32151708558, 32426550690, 32700731207, 32974249897, 33247106549, 33519300951,
  33790832894, 34061702168, 34331908565, 34601451876, 34870331894, 35138548411, 35406101222, 35672990120, 35939214901, 36204775360,
  36469671294, 36733902499, 36997468773, 37260369914, 37522605720, 37784175991, 38045080527, 38305319128, 38564891596, 38823797732,
  39082037339, 39339610220, 39596516178, 39852755017, 40108326543, 40363230560, 40617466875, 40871035294, 41123935625, 41376167675,
  41627731253, 41878626168, 42128852229, 42378409247, 42627297032, 42875515396, 43123064150, 43369943107, 43616152080, 43861690883,
  44106559330, 44350757236, 44594284416, 44837140686, 45079325863, 45320839764, 45561682207, 45801853010, 46041351991, 46280178971,
  46518333769, 46755816205, 46992626101, 47228763279, 47464227560, 47699018768, 47933136725, 48166581256, 48399352185, 48631449338,
  48862872539, 49093621615, 49323696393, 49553096700, 49781822364, 50009873213, 50237249076, 50463949782, 50689975162, 50915325046,
  51139999266, 51363997653, 51587320039, 51809966257, 52031936140, 52253229523, 52473846240, 52693786125, 52913049015, 53131634745,
  53349543153, 53566774075, 53783327349, 53999202813, 54214400307, 54428919670, 54642760741, 54855923361, 55068407372, 55280212614,
  55491338930, 55701786163, 55911554156, 56120642753, 56329051798, 56536781136, 56743830612, 56950200073, 57155889364, 57360898333,
  57565226828, 57768874696, 57971841787, 58174127949, 58375733033, 58576656888, 58776899366, 58976460317, 59175339594, 59373537049,
  59571052535, 59767885906, 59964037015, 60159505718, 60354291869, 60548395324, 60741815939, 60934553570, 61126608075, 61317979311,
  61508667137, 61698671411, 61887991993, 62076628742, 62264581518, 62451850183, 62638434597, 62824334622, 63009550120, 63194080954,
  63377926987, 63561088082, 63743564104, 63925354917, 64106460386, 64286880377, 64466614756, 64645663388, 64824026141, 65001702882,
  65178693478, 65354997797, 65530615708, 65705547080, 65879791782, 66053349683, 66226220653, 66398404563, 66569901284, 66740710687,
  66910832643, 67080267024, 67249013702, 67417072550, 67584443441, 67751126249, 67917120847, 68082427109, 68247044910, 68410974124,
  68574214627, 68736766295, 68898629003, 69059802628, 69220287047, 69380082136, 69539187774, 69697603838, 69855330206, 70012366757,
  70168713371, 70324369926, 70479336303, 70633612382, 70787198044, 70940093169, 71092297640, 71243811338, 71394634146, 71544765946,
  71694206622, 71842956057, 71991014135, 72138380741, 72285055760, 72431039078, 72576330580, 72720930153, 72864837683, 73008053058,
  73150576165, 73292406893, 73433545131, 73573990767, 73713743692, 73852803795, 73991170968, 74128845101, 74265826086, 74402113815,
  74537708181, 74672609077, 74806816396, 74940330033, 75073149883, 75205275840, 75336707801, 75467445661, 75597489318, 75726838668,
  75855493610, 75983454041, 76110719861, 76237290968, 76363167263, 76488348646, 76612835018, 76736626280, 76859722334, 76982123082,
  77103828427, 77224838273, 77345152524, 77464771083, 77583693856, 77701920748, 77819451665, 77936286513, 78052425199, 78167867630,
  78282613714, 78396663359, 78510016473, 78622672965, 78734632745, 78845895722, 78956461807, 79066330910, 79175502942, 79283977815,
  79391755440, 79498835729, 79605218594, 79710903948, 79815891704, 79920181775, 80023774075, 80126668517, 80228865015, 80330363483,
  80431163835, 80531265985, 80630669848, 80729375339, 80827382373, 80924690864, 81021300726, 81117211875, 81212424225, 81306937691,
  81400752188, 81493867629, 81586283929, 81678001002, 81769018761, 81859337120, 81948955991, 82037875287, 82126094920, 82213614801,
  82300434842, 82386554953, 82471975045, 82556695028, 82640714812, 82724034308, 82806653425, 82888572074, 82969790165, 83050307608,
  83130124313, 83209240191, 83287655153, 83365369110, 83442381974, 83518693657, 83594304071, 83669213128, 83743420742, 83816926827,
  83889731297, 83961834067, 84033235053, 84103934170, 84173931336, 84243226468, 84311819484, 84379710303, 84446898845, 84513385031,
  84579168782, 84644250020, 84708628668, 84772304650, 84835277891, 84897548316, 84959115852, 85019980427, 85080141969, 85139600407,
  85198355671, 85256407693, 85313756405, 85370401741, 85426343634, 85481582020, 85536116835, 85589948017, 85643075503, 85695499233,
  85747219147, 85798235186, 85848547292, 85898155409, 85947059480, 85995259450, 86042755264, 86089546870, 86135634215, 86181017247,
  86225695915, 86269670169, 86312939960, 86355505239, 86397365959, 86438522072, 86478973532, 86518720293, 86557762309, 86596099537,
  86633731932, 86670659450, 86706882048, 86742399684, 86777212315, 86811319899, 86844722394, 86877419759, 86909411953, 86940698935,
  86971280663, 87001157097, 87030328196, 87058793918, 87086554222, 87113609067, 87139958412, 87165602214, 87190540431, 87214773021,
  87238299940, 87261121144, 87283236588, 87304646227, 87325350015, 87345347904, 87364639847, 87383225794, 87401105694, 87418279496,
  87434747146, 87450508589, 87465563769, 87479912628, 87493555105, 87506491138, 87518720663, 87530243613, 87541059919, 87551169509,
  87560572309, 87569268241, 87577257225, 87584539176, 87591114008, 87596981629, 87602141944, 87606594853, 87610340253, 87613378034,
  87615708084, 87617330283, 87618244505, 87618450620, 87617948490, 87616737970, 87614818907, 87612191140, 87608854521, 87604808916,
  87600054208, 87594590292, 87588417075, 87581534476, 87573942425, 87565640864, 87556629747, 87546909038, 87536478712, 87525338755,
  87513489164, 87500929945, 87487661115, 87473682701, 87458994739, 87443597275, 87427490364, 87410674071, 87393148468, 87374913637,
  87355969669, 87336316662, 87315954725, 87294883975, 87273104535, 87250616537, 87227420120, 87203515430, 87178902620, 87153581851,
  87127553290, 87100817111, 87073373493, 87045222623, 87016364693, 86986799901, 86956528452, 86925550555, 86893866425, 86861476284,
  86828380357, 86794578874, 86760072070, 86724860188, 86688943472, 86652322170, 86614996536, 86576966826, 86538233300, 86498796223,
  86458655863, 86417812491, 86376266381, 86334017810, 86291067058, 86247414407, 86203060143, 86158004554, 86112247929, 86065790559,
  86018632738, 85970774762, 85922216927, 85872959531, 85823002873, 85772347253, 85720992973, 85668940335, 85616189640, 85562741192,
  85508595294, 85453752249, 85398212359, 85341975928, 85285043257, 85227414648, 85169090401, 85110070820, 85050356211, 84989946881,
  84928843133, 84867045268, 84804553586, 84741368384, 84677489956, 84612918593, 84547654587, 84481698226, 84415049793, 84347709570,
  84279677833, 84210954854, 84141540902, 84071436241, 84000641130, 83929155823, 83856980569, 83784115613, 83710561194, 83636317545,
  83561384893, 83485763460, 83409453462, 83332455111, 83254768610, 83176394155, 83097331936, 83017582133, 82937144921, 82856020466,
  82774208924, 82691710444, 82608525165, 82524653218, 82440094724, 82354849794, 82268918528, 82182301018, 82094997344, 82007007575,
  81918331768, 81828969969, 81738922210, 81648188512, 81556768882, 81464663315, 81371871790, 81278394273, 81184230715, 81089381052,
  80993845203, 80897623072, 80800714544, 80703119489, 80604837757, 80505869180, 80406213570, 80305870719, 80204840399, 80103122359,
  80000716327, 79897622006, 79793839075, 79689367187, 79584205969, 79478355019, 79371813907, 79264582171, 79156659318, 79048044822,
  78938738120, 78828738613, 78718045661, 78606658584, 78494576656, 78381799104, 78268325105, 78154153780, 78039284193, 77923715343,
  77807446160, 77690475498, 77572802124, 77454424710, 77335341818, 77215551878, 77095056768, 76973858709, 76851960072, 76729362653,
  76606068228, 76482078527, 76357395283, 76232020207, 76105954991, 75979201304, 75851760769, 75723635013, 75594825642, 75465334240,
  75335162372, 75204311553, 75072783250, 74940578964, 74807700228, 74674148445, 74539924969, 74405031243, 74269468662, 74133238627,
  73996342659, 73858782059, 73720558077, 73581671971, 73442125035, 73301918484, 73161053511, 73019531287, 72877352962, 72734519663,
  72591032528, 72446892670, 72302101152, 72156659014, 72010567305, 71863827052, 71716439323, 71568405101, 71419725250, 71270400676,
  71120432263, 70969821426, 70818568540, 70666674454, 70514139993, 70360965959, 70207153131, 70052702266, 69897614097, 69741889332,
  69585528623, 69428532632, 69270901997, 69112637333, 68953739229, 68794208252, 68634044906, 68473249709, 68311823152, 68149765703,
  67987077803, 67823759831, 67659812177, 67495235206, 67330029258, 67164194645, 66997731653, 66830640541, 66662921542, 66494574819,
  66325600550, 66155998884, 65985769942, 65814913817, 65643430573, 65471320764, 65298585345, 65125224193, 64951237242, 64776624306,
  64601385168, 64425519670, 64249027531, 64071908437, 63894162602, 63715789640, 63536789133, 63357160625, 63176903628, 62996017615,
  62814502024, 62632356357, 62449579976, 62266172205, 62082132328, 61897459696, 61712153511, 61526212935, 61339637197, 61152425372,
  60964576831, 60776090672, 60586965830, 60397201193, 60206795602, 60015747848, 59824056794, 59631721127, 59438739482, 59245110438,
  59050832519, 58855904324, 58660324260, 58464090672, 58267201843, 58069656194, 57871451985, 57672587096, 57473059662, 57272867672,
  57072008905, 56870481309, 56668282486, 56465410262, 56261862036, 56057635347, 55852727579, 55647136007, 55440857828, 55233890113,
  55026229798, 54817873725, 54608818616, 54399061066, 54188597549, 53977424370, 53765537830, 53552933926, 53339608488, 53125557174,
  52910775453, 52695258597, 52479001668, 52261999500, 52044246689, 51825737568, 51606466260, 51386426495, 51165611675, 50944014842,
  50721628644, 50498445292, 50274456520, 50049653525, 49824026929, 49597566632, 49370261755, 49142100520, 48913070091, 48683156382,
  48452343771, 48220614744, 47987949360, 47754323585, 47520308269, 47285963251, 47051315777, 46816271426, 46580828395, 46344980595,
  46108730451, 45872076104, 45635015674, 45397547260, 45159664555, 44921370010, 44682661664, 44443537536, 44203995624, 43964029382,
  43723632181, 43482811063, 43241573155, 42999897846, 42757778277, 42515230996, 42272249110, 42028835159, 41785010833, 41540740356,
  41296016583, 41050842007, 40805224055, 40559150523, 40312618980, 40065626957, 39818171977, 39570251520, 39321868141, 39073019291,
  38823697216, 38573899260, 38323628010, 38072880779, 37821665486, 37569968750, 37317771583, 37065081925, 36811896891, 36558307175,
  36304138473, 36049471068, 35794301946, 35538628050, 35282446283, 35025753503, 34768546525, 34510822119, 34252571108, 33993796075,
  33734493649, 33474660409, 33214292885, 32953387553, 32691934648, 32429936738, 32167390138, 31904291119, 31640635869, 31376414061,
  31111628251, 30846274470, 30580348659, 30313846705, 30046764428, 29779097580, 29510841841, 29241985892, 28972532201, 28702476225,
  28431813340, 28160538841, 27888647941, 27616223542, 27343334015, 27069798017, 26795625154, 26520795142, 26245302474, 25969156931,
  25692337419, 25414838138, 25136748198, 24857966399, 24578486555, 24298302381, 24017407433, 23735795148, 23453458841, 23170408801,
  22886620858, 22602087882, 22316802548, 22030775402, 21743980754, 21456410805, 21168076254, 20878950153, 20589081684, 20298423978,
  20006948768, 19714647038, 19421509498, 19127526639, 18832709559, 18537027334, 18240469669, 17943026009, 17644685460, 17345459318,
  17045313553, 16744236293, 16442215333, 16139272397, 15835378316, 15530467689, 15224581044, 14917691887, 14609763083, 14300820467,
  13990803856, 13679748649, 13367580424, 13054320355, 12739939621, 12424417369, 12107737657, 11789876177, 11470807415, 11150512437,
  10828967567, 10506148262, 10182030751, 9856582675, 9529799944, 9201627170, 8872032463, 8540982199, 8208440572, 7874369310,
  7538728548, 7201474638, 6862562052, 6521941338, 6179570924, 5835378806, 5489303028, 5141276382, 4791225142, 4439068382,
  4084717401, 3728073313, 3369030166, 3007456388, 2643210418, 2276129385, 1906022681, 1532666352, 1155786589, 775048033,
  390023055, 0]

private def c170_m0 : List Nat :=
[0, 308482849, 616361983, 923637347, 1230308886, 1536376546, 1841840273, 2146700012, 2450955709, 2754607310,
  3057654761, 3360098008, 3661936998, 3963171677, 4263801992, 4563827890, 4863249317, 5162066221, 5460278548, 5757886246,
  6054889262, 6351287544, 6647081040, 6942269697, 7236853463, 7530832286, 7824206115, 8116974898, 8409138583, 8700697119,
  8991650454, 9281998538, 9571741319, 9860878746, 10149410769, 10437337337, 10724658399, 11011373906, 11297483807, 11582988051,
  11867886589, 12152179371, 12435866347, 12718947468, 13001422684, 13283291946, 13564555205, 13845212412, 14125263517, 14404708472,
  14683547229, 14961779739, 15239405953, 15516425824, 15792839303, 16068646342, 16343846894, 16618440911, 16892428345, 17165809149,
  17438583276, 17710750678, 17982311309, 18253265122, 18523612070, 18793352107, 19062485186, 19331011262, 19598930288, 19866242218,
  20132947006, 20399044607, 20664534976, 20929418067, 21193693835, 21457362235, 21720423222, 21982876751, 22244722778, 22505961258,
  22766592148, 23026615403, 23286030979, 23544838833, 23803038921, 24060631200, 24317615627, 24573992158, 24829760751, 25084921362,
  25339473950, 25593418472, 25846754885, 26099483148, 26351603219, 26603115056, 26854018618, 27104313863, 27354000750, 27603079238,
  27851549287, 28099410856, 28346663904, 28593308391, 28839344277, 29084771522, 29329590087, 29573799932, 29817401017, 30060393304,
  30302776754, 30544551327, 30785716986, 31026273691, 31266221405, 31505560090, 31744289708, 31982410221, 32219921592, 32456823783,
  32693116758, 32928800480, 33163874912, 33398340017, 33632195760, 33865442104, 34098079014, 34330106453, 34561524387, 34792332780,
  35022531597, 35252120803, 35481100363, 35709470243, 35937230409, 36164380826, 36390921461, 36616852280, 36842173249, 37066884335,
  37290985505, 37514476726, 37737357965, 37959629189, 38181290366, 38402341464, 38622782451, 38842613295, 39061833964, 39280444427,
  39498444652, 39715834608, 39932614264, 40148783590, 40364342555, 40579291128, 40793629279, 41007356978, 41220474195, 41432980900,
  41644877063, 41856162654, 42066837645, 42276902006, 42486355707, 42695198720, 42903431016, 43111052566, 43318063341, 43524463313,
  43730252453, 43935430733, 44139998125, 44343954600, 44547300131, 44750034689, 44952158247, 45153670777, 45354572251, 45554862641,
  45754541920, 45953610061, 46152067036, 46349912818, 46547147380, 46743770694, 46939782734, 47135183473, 47329972884, 47524150941,
  47717717616, 47910672884, 48103016718, 48294749091, 48485869978, 48676379352, 48866277188, 49055563459, 49244238140, 49432301205,
  49619752629, 49806592387, 49992820453, 50178436802, 50363441410, 50547834251, 50731615301, 50914784535, 51097341929, 51279287459,
  51460621100, 51641342829, 51821452622, 52000950456, 52179836307, 52358110152, 52535771968, 52712821732, 52889259421, 53065085013,
  53240298486, 53414899818, 53588888987, 53762265971, 53935030749, 54107183300, 54278723603, 54449651637, 54619967382, 54789670817,
  54958761923, 55127240679, 55295107067, 55462361066, 55629002658, 55795031824, 55960448546, 56125252805, 56289444584, 56453023864,
  56615990628, 56778344860, 56940086542, 57101215657, 57261732190, 57421636124, 57580927444, 57739606134, 57897672179, 58055125564,
  58211966275, 58368194297, 58523809617, 58678812221, 58833202095, 58986979227, 59140143604, 59292695213, 59444634043, 59595960081,
  59746673317, 59896773739, 60046261336, 60195136098, 60343398014, 60491047075, 60638083271, 60784506593, 60930317032, 61075514580,
  61220099228, 61364070968, 61507429792, 61650175693, 61792308664, 61933828698, 62074735789, 62215029930, 62354711116, 62493779341,
  62632234599, 62770076886, 62907306197, 63043922527, 63179925872, 63315316228, 63450093591, 63584257957, 63717809324, 63850747688,
  63983073047, 64114785398, 64245884739, 64376371067, 64506244381, 64635504678, 64764151957, 64892186217, 65019607457, 65146415675,
  65272610870, 65398193042, 65523162189, 65647518311, 65771261408, 65894391479, 66016908523, 66138812540, 66260103530, 66380781492,
  66500846426, 66620298332, 66739137209, 66857363057, 66974975875, 67091975663, 67208362420, 67324136145, 67439296837, 67553844495,
  67667779117, 67781100702, 67893809248, 68005904753, 68117387214, 68228256629, 68338512994, 68448156306, 68557186561, 68665603754,
  68773407880, 68880598934, 68987176910, 69093141800, 69198493598, 69303232295, 69407357882, 69510870350, 69613769689, 69716055888,
  69817728937, 69918788824, 70019235537, 70119069065, 70218289396, 70316896517, 70414890416, 70512271080, 70609038497, 70705192654,
  70800733539, 70895661139, 70989975442, 71083676436, 71176764109, 71269238449, 71361099445, 71452347086, 71542981361, 71633002259,
  71722409771, 71811203887, 71899384597, 71986951893, 72073905767, 72160246211, 72245973218, 72331086782, 72415586897, 72499473557,
  72582746758, 72665406496, 72747452768, 72828885571, 72909704903, 72989910763, 73069503151, 73148482067, 73226847512, 73304599488,
  73381737998, 73458263045, 73534174634, 73609472770, 73684157459, 73758228708, 73831686524, 73904530916, 73976761894, 74048379468,
  74119383649, 74189774449, 74259551881, 74328715959, 74397266697, 74465204111, 74532528217, 74599239033, 74665336576, 74730820866,
  74795691922, 74859949765, 74923594417, 74986625900, 75049044237, 75110849452, 75172041570, 75232620616, 75292586617, 75351939600,
  75410679593, 75468806624, 75526320723, 75583221920, 75639510246, 75695185733, 75750248412, 75804698317, 75858535481, 75911759938,
  75964371723, 76016370872, 76067757420, 76118531405, 76168692863, 76218241832, 76267178351, 76315502458, 76363214192, 76410313593,
  76456800700, 76502675554, 76547938195, 76592588664, 76636627002, 76680053251, 76722867451, 76765069645, 76806659873, 76847638178,
  76888004601, 76927759184, 76966901968, 77005432995, 77043352306, 77080659943, 77117355946, 77153440355, 77188913211, 77223774554,
  77258024423, 77291662857, 77324689895, 77357105574, 77388909931, 77420103002, 77450684823, 77480655429, 77510014853, 77538763128,
  77566900286, 77594426357, 77621341371, 77647645356, 77673338339, 77698420346, 77722891400, 77746751524, 77770000739, 77792639063,
  77814666514, 77836083107, 77856888856, 77877083771, 77896667862, 77915641136, 77934003596, 77951755245, 77968896081, 77985426101,
  78001345299, 78016653665, 78031351187, 78045437849, 78058913631, 78071778511, 78084032462, 78095675453, 78106707450, 78117128415,
  78126938304, 78136137069, 78144724658, 78152701012, 78160066069, 78166819760, 78172962010, 78178492738, 78183411857, 78187719273,
  78191414884, 78194498580, 78196970244, 78198829750, 78200076961, 78200711750, 78200734001, 78200143606, 78198940471, 78197124511,
  78194695648, 78191653813, 78187998944, 78183730989, 78178849901, 78173355643, 78167248185, 78160527503, 78153193581, 78145246411,
  78136685990, 78127512323, 78117725420, 78107325298, 78096311982, 78084685500, 78072445888, 78059593187, 78046127443, 78032048709,
  78017357044, 78002052511, 77986135180, 77969605124, 77952462421, 77934707154, 77916339411, 77897359283, 77877766866, 77857562260,
  77836745568, 77815316898, 77793276361, 77770624071, 77747360146, 77723484707, 77698997880, 77673899792, 77648190573, 77621870355,
  77594939274, 77567397471, 77539245086, 77510482261, 77481109140, 77451125870, 77420532600, 77389329479, 77357516659, 77325094292,
  77292062533, 77258421536, 77224171458, 77189312456, 77153844687, 77117768310, 77081083484, 77043790367, 77005889119, 76967379899,
  76928262866, 76888538178, 76848205994, 76807266472, 76765719769, 76723566041, 76680805444, 76637438133, 76593464260, 76548883978,
  76503697437, 76457904785, 76411506169, 76364501734, 76316891623, 76268675979, 76219854950, 76170428679, 76120397307, 76069760971,
  76018519806, 75966673942, 75914223505, 75861168619, 75807509405, 75753245980, 75698378456, 75642906942, 75586831540, 75530152348,
  75472869458, 75414982958, 75356492930, 75297399450, 75237702587, 75177402406, 75116498965, 75054992315, 74992882501, 74930169561,
  74866853527, 74802934426, 74738412276, 74673287087, 74607558861, 74541227592, 74474293266, 74406755859, 74338615340, 74269871666,
  74200524786, 74130574640, 74060021156, 73988864254, 73917103841, 73844739815, 73771772063, 73698200459, 73624024867, 73549245136,
  73473861104, 73397872596, 73321279422, 73244081381, 73166278255, 73087869813, 73008855808, 72929235978, 72849010045, 72768177714,
  72686738672, 72604692589, 72522039117, 72438777888, 72354908516, 72270430593, 72185343691, 72099647360, 72013341128, 71926424498,
  71838896949, 71750757935, 71662006882, 71572643189, 71482666225, 71392075329, 71300869809, 71209048938, 71116611955, 71023558061,
  70929886418, 70835596146, 70740686321, 70645155972, 70549004078, 70452229564, 70354831296, 70256808077, 70158158642, 70058881648,
  69958975669, 69858439184, 69757270564, 69655468046, 69553033078, 69449967089, 69346271851, 69241949286, 69137000750, 69031427581,
  68925231071, 68818412520, 68710973210, 68602914404, 68494237346, 68384943235, 68275033279, 68164508666, 68053370566, 67941620131,
  67829258466, 67716286631, 67602705723, 67488516872, 67373721081, 67258319308, 67142312601, 67025701962, 66908488402, 66790673053,
  66672256832, 66553240606, 66433625253, 66313411689, 66192600753, 66071193265, 65949190025, 65826591814, 65703399394, 65579613538,
  65455234998, 65330264477, 65204702657, 65078550233, 64951807880, 64824476314, 64696556169, 64568047963, 64438952259, 64309269598,
  64179001053, 64048146665, 63916706945, 63784682386, 63652073459, 63518880614, 63385104279, 63250744863, 63115802751, 62980278273,
  62844171773, 62707483572, 62570213969, 62432363241, 62293931644, 62154919373, 62015326638, 61875153625, 61734400499, 61593067400,
  61451154407, 61308661614, 61165589090, 61021936880, 60877705005, 60732893462, 60587502221, 60441531229, 60294980365, 60147849524,
  60000138575, 59851847360, 59702975695, 59553523368, 59403490657, 59252878239, 59101685722, 58949912772, 58797558938, 58644623739,
  58491106754, 58337007441, 58182325226, 58027060064, 57871211315, 57714778305, 57557760327, 57400156642, 57241966476, 57083189019,
  56923823528, 56763869121, 56603324879, 56442189847, 56280463136, 56118143712, 55955230501, 55791722499, 55627618548, 55462917786,
  55297619082, 55131721144, 54965222635, 54798122171, 54630418321, 54462109727, 54293194857, 54123672128, 53953539904, 53782796494,
  53611440284, 53439469469, 53266882185, 53093676507, 52919850650, 52745402666, 52570330236, 52394631291, 52218303620, 52041344806,
  51863752597, 51685524402, 51506657852, 51327150156, 51146998662, 50966200565, 50784752954, 50602652840, 50419897111, 50236482521,
  50052405733, 49867663291, 49682251612, 49496166998, 49309405579, 49121963486, 48933836547, 48745020425, 48555510613, 48365302418,
  48174390950, 47982771114, 47790437588, 47597384813, 47403606972, 47209098038, 47013851596, 46817860903, 46621118862, 46423617983,
  46225350344, 46026307548, 45826480667, 45625860200, 45424435930, 45222196866, 45019131124, 44815225769, 44610466625, 44404837987,
  44198322272, 43990899483, 43782545556, 43573803828, 43364672559, 43155211588, 42945448160, 42735287855, 42524728870, 42313765116,
  42102399019, 41890628719, 41678452335, 41465867967, 41252869308, 41039458809, 40825634510, 40611394428, 40396736562, 40181654367,
  39966141212, 39750204141, 39533850280, 39317059017, 39099823494, 38882160259, 38664062419, 38445532514, 38226592234, 38007205803,
  37787366077, 37567075547, 37346341642, 37125152156, 36903504659, 36681396682, 36458825748, 36235789338, 36012290005, 35788325201,
  35563887172, 35338973262, 35113586059, 34887722874, 34661391628, 34434578938, 34207265817, 33979460205, 33751159218, 33522453548,
  33293168892, 33063385533, 32833100457, 32602310607, 32371012886, 32139204152, 31906881220, 31674040860, 31440673895, 31206782908,
  30972364528, 30737415334, 30501931856, 30265910570, 30029341711, 29792227847, 29554565293, 29316350320, 29077579116, 28838241354,
  28598339590, 28357869855, 28116828090, 27875210182, 27633011951, 27390229150, 27146857458, 26902885555, 26658315910, 26413143980,
  26167365141, 25920974688, 25673967835, 25426427482, 25178422002, 24929770050, 24680481233, 24430535267, 24179926645, 23928665148,
  23676729682, 23424114447, 23170908553, 22917010801, 22662415003, 22407114876, 22151103975, 21894375736, 21636923475, 21378757482,
  21119853585, 20860204655, 20599803367, 20338660267, 20076749665, 19814063762, 19550613257, 19286371202, 19021386779, 18755613119,
  18489021955, 18221604271, 17953350777, 17684251965, 17414318932, 17143520753, 16871847134, 16599287521, 16325831018, 16051488922,
  15776227203, 15500033989, 15222897075, 14944838185, 14665828150, 14385801569, 14104798970, 13822793859, 13539749101, 13255690531,
  12970557966, 12684386805, 12397102626, 12108726603, 11819229915, 11528591709, 11236796043, 10943818609, 10649633894, 10354222962,
  10057562138, 9759626879, 9460393415, 9159829385, 8857930700, 8554641972, 8249931311, 7943765093, 7636107512, 7326920296,
  7016163580, 6703793716, 6389765176, 6074028508, 5756542140, 5437234069, 5116042337, 4792899737, 4467732543, 4140459829,
  3810992894, 3479232852, 3145073751, 2808384019, 2469022095, 2126825108, 1781602450, 1433130167, 1081134451, 725279941,
  365139009, 0]

private def c170_out : List Nat :=
[0, 306304026, 612006764, 917108179, 1221608235, 1525506896, 1828804126, 2131499890, 2433594152, 2735086877,
  3035978029, 3336267574, 3635955476, 3935041700, 4233526211, 4531408974, 4828689954, 5125369117, 5421446428, 5716921852,
  6011795355, 6306066902, 6599736459, 6892803992, 7185269467, 7477132850, 7768394106, 8059053202, 8349110104, 8638564778,
  8927417191, 9215667309, 9503315098, 9790360525, 10076803557, 10362644161, 10647882303, 10932517950, 11216551069, 11499981628,
  11782809593, 12065034932, 12346657612, 12627677600, 12908094864, 13187909372, 13467121091, 13745729989, 14023736034, 14301139194,
  14577939437, 14854136731, 15129731044, 15404722344, 15679110600, 15952895780, 16226077853, 16498656787, 16770632551, 17042005114,
  17312774445, 17582940513, 17852503287, 18121462736, 18389818829, 18657571536, 18924720826, 19191266669, 19457209034, 19722547891,
  19987283210, 20251414961, 20514943114, 20777867639, 21040188507, 21301905688, 21563019152, 21823528870, 22083434812, 22342736949,
  22601435252, 22859529693, 23117020242, 23373906870, 23630189549, 23885868250, 24140942945, 24395413605, 24649280202, 24902542708,
  25155201095, 25407255335, 25658705401, 25909551264, 26159792897, 26409430273, 26658463365, 26906892145, 27154716586, 27401936661,
  27648552344, 27894563608, 28139970426, 28384772772, 28628970619, 28872563942, 29115552714, 29357936910, 29599716503, 29840891468,
  30081461780, 30321427413, 30560788342, 30799544542, 31037695988, 31275242655, 31512184518, 31748521553, 31984253735, 32219381040,
  32453903444, 32687820922, 32921133451, 33153841008, 33385943568, 33617441108, 33848333605, 34078621035, 34308303376, 34537380604,
  34765852697, 34993719632, 35220981387, 35447637939, 35673689266, 35899135346, 36123976157, 36348211677, 36571841885, 36794866759,
  37017286277, 37239100418, 37460309161, 37680912485, 37900910369, 38120302792, 38339089734, 38557271174, 38774847091, 38991817465,
  39208182276, 39423941504, 39639095129, 39853643132, 40067585492, 40280922190, 40493653206, 40705778521, 40917298115, 41128211970,
  41338520066, 41548222384, 41757318905, 41965809610, 42173694480, 42380973496, 42587646640, 42793713893, 42999175237, 43204030653,
  43408280122, 43611923626, 43814961147, 44017392666, 44219218165, 44420437625, 44621051029, 44821058358, 45020459594, 45219254718,
  45417443713, 45615026560, 45812003242, 46008373740, 46204138036, 46399296112, 46593847951, 46787793534, 46981132844, 47173865863,
  47365992572, 47557512955, 47748426993, 47938734669, 48128435965, 48317530863, 48506019346, 48693901397, 48881176998, 49067846131,
  49253908780, 49439364927, 49624214555, 49808457647, 49992094186, 50175124155, 50357547537, 50539364316, 50720574475, 50901177997,
  51081174866, 51260565065, 51439348578, 51617525389, 51795095482, 51972058841, 52148415450, 52324165294, 52499308357, 52673844624,
  52847774079, 53021096708, 53193812495, 53365921425, 53537423484, 53708318658, 53878606932, 54048288292, 54217362724, 54385830214,
  54553690748, 54720944313, 54887590896, 55053630483, 55219063062, 55383888620, 55548107145, 55711718624, 55874723045, 56037120396,
  56198910666, 56360093843, 56520669916, 56680638874, 56840000706, 56998755401, 57156902950, 57314443342, 57471376567, 57627702616,
  57783421479, 57938533147, 58093037611, 58246934863, 58400224894, 58552907696, 58704983262, 58856451583, 59007312652, 59157566462,
  59307213006, 59456252277, 59604684269, 59752508976, 59899726392, 60046336512, 60192339330, 60337734841, 60482523040, 60626703922,
  60770277483, 60913243719, 61055602626, 61197354200, 61338498438, 61479035337, 61618964894, 61758287107, 61897001972, 62035109488,
  62172609653, 62309502464, 62445787921, 62581466022, 62716536766, 62851000151, 62984856177, 63118104844, 63250746151, 63382780098,
  63514206685, 63645025912, 63775237779, 63904842287, 64033839436, 64162229227, 64290011660, 64417186737, 64543754459, 64669714826,
  64795067840, 64919813502, 65043951814, 65167482776, 65290406390, 65412722658, 65534431581, 65655533160, 65776027396, 65895914291,
  66015193846, 66133866062, 66251930941, 66369388483, 66486238689, 66602481560, 66718117096, 66833145298, 66947566166, 67061379699,
  67174585898, 67287184761, 67399176288, 67510560477, 67621337327, 67731506836, 67841069001, 67950023819, 68058371287, 68166111401,
  68273244156, 68379769547, 68485687568, 68590998213, 68695701475, 68799797346, 68903285817, 69006166879, 69108440521, 69210106733,
  69311165504, 69411616823, 69511460678, 69610697057, 69709325947, 69807347336, 69904761211, 70001567559, 70097766366, 70193357620,
  70288341308, 70382717416, 70476485932, 70569646842, 70662200134, 70754145795, 70845483813, 70936214175, 71026336870, 71115851886,
  71204759212, 71293058837, 71380750750, 71467834941, 71554311401, 71640180121, 71725441092, 71810094306, 71894139755, 71977577432,
  72060407331, 72142629447, 72224243773, 72305250306, 72385649041, 72465439976, 72544623108, 72623198435, 72701165955, 72778525669,
  72855277577, 72931421680, 73006957980, 73081886479, 73156207182, 73229920092, 73303025214, 73375522554, 73447412119, 73518693916,
  73589367954, 73659434241, 73728892788, 73797743605, 73865986703, 73933622095, 74000649794, 74067069814, 74132882170, 74198086877,
  74262683952, 74326673411, 74390055273, 74452829556, 74514996280, 74576555465, 74637507132, 74697851303, 74757588000, 74816717247,
  74875239067, 74933153485, 74990460527, 75047160218, 75103252585, 75158737655, 75213615456, 75267886017, 75321549366, 75374605534,
  75427054551, 75478896448, 75530131256, 75580759007, 75630779734, 75680193469, 75729000246, 75777200099, 75824793062, 75871779170,
  75918158457, 75963930959, 76009096711, 76053655748, 76097608107, 76140953823, 76183692933, 76225825473, 76267351479, 76308270987,
  76348584033, 76388290654, 76427390886, 76465884764, 76503772324, 76541053602, 76577728633, 76613797451, 76649260091, 76684116587,
  76718366972, 76752011279, 76785049541, 76817481789, 76849308054, 76880528367, 76911142756, 76941151251, 76970553878, 76999350665,
  77027541636, 77055126816, 77082106228, 77108479894, 77134247834, 77159410067, 77183966610, 77207917480, 77231262690, 77254002253,
  77276136179, 77297664477, 77318587154, 77338904213, 77358615657, 77377721486, 77396221697, 77414116285, 77431405242, 77448088558,
  77464166219, 77479638208, 77494504506, 77508765090, 77522419933, 77535469005, 77547912273, 77559749698, 77570981239, 77581606850,
  77591626480, 77601040074, 77609847571, 77618048907, 77625644010, 77632632805, 77639015209, 77644791133, 77649960483, 77654523157,
  77658479045, 77661828030, 77664569987, 77666704782, 77668232270, 77669152317, 77669464798, 77669169598, 77668266615, 77666755754,
  77664636930, 77661910065, 77658575090, 77654631943, 77650080570, 77644920924, 77639152966, 77632776664, 77625791994, 77618198937,
  77609997483, 77601187627, 77591769370, 77581742720, 77571107692, 77559864307, 77548012589, 77535552571, 77522484290, 77508807789,
  77494523117, 77479630328, 77464129481, 77448020641, 77431303876, 77413979259, 77396046867, 77377506783, 77358359092, 77338603884,
  77318241252, 77297271294, 77275694111, 77253509807, 77230718490, 77207320271, 77183315264, 77158703586, 77133485358, 77107660702,
  77081229742, 77054192609, 77026549432, 76998300344, 76969445478, 76939984970, 76909918957, 76879247579, 76847970977, 76816089293,
  76783602670, 76750511252, 76716815185, 76682514615, 76647609688, 76612100553, 76575987357, 76539270248, 76501949374, 76464024883,
  76425496924, 76386365644, 76346631190, 76306293709, 76265353348, 76223810252, 76181664565, 76138916430, 76095565990, 76051613385,
  76007058754, 75961902235, 75916143963, 75869784072, 75822822694, 75775259961, 75727096008, 75678330968, 75628964971, 75578998142,
  75528430605, 75477262478, 75425493877, 75373124913, 75320155697, 75266586334, 75212416926, 75157647569, 75102278354, 75046309368,
  74989740692, 74932572401, 74874804567, 74816437253, 74757470519, 74697904417, 74637738994, 74576974289, 74515610336, 74453647162,
  74391084788, 74327923229, 74264162491, 74199802573, 74134843466, 74069285152, 74003127605, 73936370791, 73869014666, 73801059177,
  73732504261, 73663349846, 73593595850, 73523242181, 73452288734, 73380735397, 73308582045, 73235828540, 73162474734, 73088520467,
  73013965564, 72938809838, 72863053089, 72786695104, 72709735654, 72632174497, 72554011374, 72475246012, 72395878121, 72315907395,
  72235333510, 72154156125, 72072374881, 71989989398, 71906999279, 71823404104, 71739203435, 71654396811, 71568983747, 71482963736,
  71396336246, 71309100719, 71221256571, 71132803189, 71043739931, 70954066125, 70863781068, 70772884022, 70681374215, 70589250837,
  70496513038, 70403159928, 70309190572, 70214603988, 70119399143, 70023574951, 69927130268, 69830063886, 69732374528, 69634060842,
  69535121390, 69435554640, 69335358951, 69234532551, 69133076869, 69030993315, 68928283642, 68824949755, 68720992991, 68616414669,
  68511216064, 68405398458, 68298963114, 68191911278, 68084244176, 67975962990, 67867068910, 67757563107, 67647446733, 67536720923,
  67425386766, 67313445305, 67200897618, 67087744820, 66973987898, 66859627792, 66744665534, 66629102110, 66512938514, 66396175863,
  66278815056, 66160856946, 66042302394, 65923152301, 65803407490, 65683068765, 65562136911, 65440612693, 65318496858, 65195790164,
  65072493347, 64948607096, 64824132078, 64699068972, 64573418438, 64447181178, 64320357812, 64192948843, 64064954819, 63936376268,
  63807214248, 63677468785, 63547140377, 63416229502, 63284736618, 63152662160, 63020006543, 62886770162, 62752953388, 62618556539,
  62483579944, 62348023911, 62211888726, 62075174652, 61937881932, 61800010748, 61661561298, 61522533755, 61382928270, 61242744971,
  61101983924, 60960645210, 60818728886, 60676234984, 60533163514, 60389514459, 60245287778, 60100483404, 59955101206, 59809141066,
  59662602840, 59515486360, 59367791429, 59219517824, 59070665810, 58921236054, 58771228152, 58620641758, 58469476410, 58317731615,
  58165406941, 58012501835, 57859015712, 57704948516, 57550299595, 57395068265, 57239253809, 57082855475, 56925872479, 56768304001,
  56610149287, 56451407444, 56292077543, 56132158619, 55971649772, 55810549958, 55648858092, 55486573159, 55323693992, 55160219720,
  54996149200, 54831481131, 54666214166, 54500346912, 54333877927, 54166805844, 53999129121, 53830846165, 53661955330, 53492454917,
  53322343302, 53151618670, 52980279148, 52808322802, 52635747837, 52462552297, 52288733853, 52114290428, 51939219801, 51763519545,
  51587187401, 51410220768, 51232617269, 51054374103, 50875488611, 50695957978, 50515779285, 50334949535, 50153465606, 49971324245,
  49788522106, 49605055724, 49420921509, 49236115753, 49050634580, 48864474112, 48677630168, 48490098404, 48301874304, 48112953167,
  47923330096, 47732999988, 47541957513, 47350197104, 47157712937, 46964498976, 46770548799, 46575855656, 46380412441, 46184211658,
  45987245377, 45789505194, 45590982172, 45391666805, 45191548867, 44990617360, 44788860393, 44586265024, 44382817069, 44178500818,
  43973298679, 43767190649, 43560152656, 43352726862, 43144911527, 42936766490, 42728318997, 42519474626, 42310231575, 42100583756,
  41890533593, 41680079227, 41469218777, 41257950344, 41046267619, 40834173054, 40621664689, 40408740541, 40195398609, 39981632348,
  39767435128, 39552813991, 39337776064, 39122300736, 38906381148, 38690033847, 38473251942, 38256037971, 38038413625, 37820343128,
  37601819336, 37382844741, 37163426770, 36943553218, 36723221655, 36502429613, 36281174614, 36059454138, 35837270739, 35614621869,
  35391499774, 35167901798, 34943830529, 34719283278, 34494267966, 34268771210, 34042774024, 33816284346, 33589299293, 33361909557,
  33133940835, 32905473411, 32676504269, 32447030354, 32217048567, 31986555767, 31755548769, 31524024344, 31291973313, 31059398261,
  30826295816, 30592662557, 30358495013, 30123789662, 29888536737, 29652738807, 29416392188, 29179493149, 28942037879, 28704016051,
  28465430221, 28226276421, 27986550590, 27746248616, 27505366320, 27263899453, 27021843695, 26779187727, 26535934017, 26292078022,
  26047615118, 25802540600, 25556849681, 25310625262, 25063935716, 24816599698, 24568626816, 24319996784, 24070704096, 23820758533,
  23570139001, 23318839700, 23066949740, 22814367922, 22561088058, 22307103865, 22052408898, 21796996594, 21540860267, 21284010208,
  21026422246, 20768089250, 20509003896, 20249176730, 19988582063, 19727212095, 19465077525, 19202151404, 18938482916, 18674025191,
  18408749962, 18142648212, 17875710652, 17607927774, 17339310675, 17069828431, 16799470747, 16528227068, 16256086499, 15983060337,
  15709114553, 15434237274, 15158416294, 14881673338, 14603979237, 14325268590, 14045581925, 13764892749, 13483163925, 13200421290,
  12916604659, 12631749432, 12345781188, 12058721099, 11770540346, 11481218074, 11190738342, 10899076842, 10606208061, 10312113063,
  10016768173, 9720148849, 9422231319, 9122983223, 8822400472, 8520427678, 8217032952, 7912182668, 7605841022, 7297969740,
  6988528958, 6677475028, 6364762422, 6050341689, 5734171256, 5416179119, 5096303322, 4774476657, 4450625398, 4124668619,
  3796517619, 3466073511, 3133230344, 2797856547, 2459810557, 2118929504, 1775022780, 1427866431, 1077186649, 722648073,
  363823075, 0]

private def c171_out : List Nat :=
[0, 303235652, 605874597, 907916815, 1209362287, 1510210993, 1810462914, 2110118030, 2409176322, 2707637771,
  3005502357, 3302770061, 3599440864, 3895514747, 4190991690, 4485871674, 4780154681, 5073840691, 5366929685, 5659421644,
  5951316549, 6242614382, 6533315123, 6823418754, 7112925255, 7401834608, 7690146795, 7977861796, 8264979593, 8551500167,
  8837423500, 9122749573, 9407478367, 9691609865, 9975144047, 10258080895, 10540420391, 10822162516, 11103307253, 11383854582,
  11663804486, 11943156946, 12221911945, 12500069464, 12777629485, 13054591989, 13330956959, 13606724377, 13881894225, 14156466485,
  14430441139, 14703818169, 14976597558, 15248779288, 15520363341, 15791349699, 16061738345, 16331529261, 16600722429, 16869317832,
  17137315453, 17404715274, 17671517278, 17937721448, 18203327766, 18468336215, 18732746778, 18996559437, 19259774176, 19522390978,
  19784409825, 20045830701, 20306653589, 20566878472, 20826505333, 21085534155, 21343964922, 21601797618, 21859032225, 22115668727,
  22371707108, 22627147352, 22881989442, 23136233362, 23389879095, 23642926626, 23895375939, 24147227017, 24398479845, 24649134407,
  24899190687, 25148648669, 25397508338, 25645769678, 25893432673, 26140497308, 26386963568, 26632831438, 26878100902, 27122771945,
  27366844552, 27610318708, 27853194398, 28095471607, 28337150321, 28578230525, 28818712204, 29058595344, 29297879930, 29536565948,
  29774653384, 30012142223, 30249032451, 30485324055, 30721017020, 30956111332, 31190606978, 31424503944, 31657802216, 31890501781,
  32122602626, 32354104737, 32585008100, 32815312703, 33045018532, 33274125575, 33502633818, 33730543249, 33957853855, 34184565623,
  34410678540, 34636192594, 34861107772, 35085424062, 35309141452, 35532259930, 35754779483, 35976700099, 36198021767, 36418744474,
  36638868209, 36858392959, 37077318713, 37295645460, 37513373187, 37730501884, 37947031539, 38162962140, 38378293676, 38593026136,
  38807159508, 39020693781, 39233628944, 39445964986, 39657701896, 39868839663, 40079378276, 40289317724, 40498657996, 40707399081,
  40915540968, 41123083646, 41330027105, 41536371333, 41742116320, 41947262054, 42151808525, 42355755722, 42559103633, 42761852248,
  42964001556, 43165551546, 43366502207, 43566853528, 43766605498, 43965758105, 44164311339, 44362265188, 44559619642, 44756374689,
  44952530318, 45148086518, 45343043277, 45537400585, 45731158430, 45924316800, 46116875685, 46308835073, 46500194953, 46690955314,
  46881116144, 47070677432, 47259639167, 47448001337, 47635763931, 47822926938, 48009490347, 48195454146, 48380818324, 48565582870,
  48749747773, 48933313021, 49116278604, 49298644510, 49480410728, 49661577248, 49842144058, 50022111148, 50201478506, 50380246122,
  50558413985, 50735982085, 50912950411, 51089318952, 51265087698, 51440256639, 51614825765, 51788795065, 51962164529, 52134934148,
  52307103911, 52478673809, 52649643832, 52820013971, 52989784216, 53158954558, 53327524988, 53495495496, 53662866074, 53829636714,
  53995807406, 54161378142, 54326348914, 54490719714, 54654490534, 54817661366, 54980232202, 55142203035, 55303573857, 55464344661,
  55624515440, 55784086188, 55943056898, 56101427563, 56259198177, 56416368734, 56572939227, 56728909652, 56884280002, 57039050273,
  57193220459, 57346790555, 57499760556, 57652130458, 57803900257, 57955069948, 58105639528, 58255608992, 58404978337, 58553747560,
  58701916657, 58849485626, 58996454464, 59142823168, 59288591736, 59433760166, 59578328456, 59722296604, 59865664608, 60008432467,
  60150600180, 60292167746, 60433135164, 60573502433, 60713269553, 60852436524, 60991003345, 61128970017, 61266336539, 61403102912,
  61539269137, 61674835214, 61809801144, 61944166928, 62077932567, 62211098062, 62343663415, 62475628627, 62606993699, 62737758634,
  62867923432, 62997488096, 63126452627, 63254817028, 63382581300, 63509745445, 63636309465, 63762273363, 63887637140, 64012400798,
  64136564340, 64260127767, 64383091081, 64505454284, 64627217378, 64748380365, 64868943246, 64988906023, 65108268697, 65227031270,
  65345193742, 65462756114, 65579718387, 65696080561, 65811842636, 65927004612, 66041566489, 66155528266, 66268889942, 66381651515,
  66493812983, 66605374344, 66716335596, 66826696735, 66936457757, 67045618658, 67154179432, 67262140075, 67369500579, 67476260938,
  67582421144, 67687981189, 67792941063, 67897300756, 68001060257, 68104219555, 68206778638, 68308737494, 68410096110, 68510854473,
  68611012570, 68710570386, 68809527909, 68907885124, 69005642016, 69102798572, 69199354777, 69295310617, 69390666077, 69485421143,
  69579575801, 69673130036, 69766083835, 69858437184, 69950190069, 70041342477, 70131894395, 70221845811, 70311196712, 70399947086,
  70488096921, 70575646207, 70662594933, 70748943088, 70834690663, 70919837648, 71004384035, 71088329815, 71171674981, 71254419526,
  71336563444, 71418106729, 71499049376, 71579391380, 71659132737, 71738273444, 71816813499, 71894752900, 71972091646, 72048829736,
  72124967171, 72200503952, 72275440081, 72349775560, 72423510392, 72496644582, 72569178135, 72641111056, 72712443351, 72783175028,
  72853306094, 72922836558, 72991766430, 73060095719, 73127824437, 73194952595, 73261480205, 73327407281, 73392733837, 73457459887,
  73521585446, 73585110531, 73648035158, 73710359345, 73772083110, 73833206472, 73893729450, 73953652065, 74012974337, 74071696288,
  74129817939, 74187339313, 74244260434, 74300581325, 74356302011, 74411422517, 74465942868, 74519863090, 74573183210, 74625903254,
  74678023251, 74729543228, 74780463213, 74830783235, 74880503324, 74929623508, 74978143818, 75026064283, 75073384934, 75120105801,
  75166226915, 75211748307, 75256670007, 75300992047, 75344714457, 75387837268, 75430360512, 75472284219, 75513608420, 75554333145,
  75594458425, 75633984290, 75672910769, 75711237893, 75748965690, 75786094189, 75822623418, 75858553405, 75893884177, 75928615761,
  75962748182, 75996281465, 76029215635, 76061550715, 76093286727, 76124423693, 76154961633, 76184900567, 76214240512, 76242981486,
  76271123504, 76298666580, 76325610727, 76351955956, 76377702277, 76402849697, 76427398223, 76451347858, 76474698605, 76497450464,
  76519603433, 76541157508, 76562112682, 76582468946, 76602226289, 76621384696, 76639944151, 76657904633, 76675266120, 76692028585,
  76708191999, 76723756329, 76738721539, 76753087588, 76766854433, 76780022025, 76792590312, 76804559237, 76815928739, 76826698751,
  76836869201, 76846440013, 76855411105, 76863782388, 76871553768, 76878725144, 76885296408, 76891267445, 76896638133, 76901408340,
  76905577927, 76909146744, 76912114651, 76914481517, 76916247219, 76917411646, 76917974697, 76917936280, 76917296311, 76916054714,
  76914211420, 76911766368, 76908719504, 76905070782, 76900820162, 76895967611, 76890513104, 76884456622, 76877798152, 76870537688,
  76862675229, 76854210781, 76845144357, 76835475973, 76825205652, 76814333423, 76802859319, 76790783379, 76778105649, 76764826178,
  76750945022, 76736462239, 76721377893, 76705692051, 76689404786, 76672516175, 76655026297, 76636935235, 76618243077, 76598949915,
  76579055842, 76558560956, 76537465358, 76515769151, 76493472443, 76470575344, 76447077966, 76422980423, 76398282832, 76372985315,
  76347087994, 76320590991, 76293494432, 76265798445, 76237503158, 76208608701, 76179115206, 76149022805, 76118331633, 76087041824,
  76055153514, 76022666840, 75989581938, 75955898946, 75921618001, 75886739242, 75851262806, 75815188831, 75778517455, 75741248814,
  75703383046, 75664920286, 75625860670, 75586204332, 75545951405, 75505102022, 75463656314, 75421614410, 75378976437, 75335742522,
  75291912789, 75247487361, 75202466357, 75156849898, 75110638108, 75063831108, 75016429015, 74968431944, 74919840006, 74870653308,
  74820871953, 74770496041, 74719525670, 74667960934, 74615801922, 74563048719, 74509701404, 74455760051, 74401224729, 74346095502,
  74290372429, 74234055562, 74177144948, 74119640628, 74061542636, 74002851000, 73943565741, 73883686875, 73823214410, 73762148350,
  73700488689, 73638235414, 73575388505, 73511947931, 73447913656, 73383285633, 73318063807, 73252248113, 73185838477, 73118834816,
  73051237036, 72983045033, 72914258693, 72844877891, 72774902491, 72704332346, 72633167295, 72561407168, 72489051779, 72416100932,
  72342554416, 72268412007, 72193673466, 72118338540, 72042406962, 71965878448, 71888752698, 71811029397, 71732708212, 71653788792,
  71574270769, 71494153755, 71413437343, 71332121106, 71250204597, 71167687346, 71084568862, 71000848629, 70916526108, 70831600734,
  70746071915, 70659939032, 70573201437, 70485858451, 70397909365, 70309353437, 70220189889, 70130417906, 70040036634, 69949045179,
  69857442603, 69765227920, 69672400096, 69578958042, 69484900613, 69390226600, 69294934726, 69199023640, 69102491906, 69005337995,
  68907560269, 68809156962, 68710129474, 68610479188, 68510207467, 68409316018, 68307806696, 68205680793, 68102939584, 67999584300,
  67895616179, 67791036441, 67685846288, 67580046904, 67473639429, 67366625010, 67259004777, 67150779842, 67041951297, 66932520191,
  66822487527, 66711854345, 66600621718, 66488790595, 66376361877, 66263336558, 66149715585, 66035499914, 65920690624, 65805288577,
  65689294589, 65572709484, 65455534127, 65337769306, 65219415789, 65100474326, 64980945648, 64860830467, 64740129506, 64618843468,
  64496973007, 64374518758, 64251481367, 64127861461, 64003659709, 63878876698, 63753512901, 63627568834, 63501044994, 63373942405,
  63246261065, 63118001443, 62989163986, 62859749121, 62729757255, 62599188774, 62468044043, 62336323406, 62204027151, 62071155580,
  61937708974, 61803687590, 61669091666, 61533921417, 61398176999, 61261858582, 61124966314, 60987500321, 60849460705, 60710847508,
  60571660785, 60431900569, 60291566869, 60150659669, 60009178929, 59867124584, 59724496545, 59581294657, 59437518781, 59293168751,
  59148244375, 59002745435, 58856671687, 58710023372, 58562801130, 58415004538, 58266633229, 58117686721, 57968164503, 57818066124,
  57667391012, 57516138564, 57364308702, 57211900757, 57058914028, 56905347780, 56751201246, 56596473624, 56441164078, 56285271838,
  56128795996, 55971735607, 55814089691, 55655857334, 55497037476, 55337629020, 55177630936, 55017042043, 54855861455, 54694088017,
  54531720415, 54368757291, 54205197239, 54041038806, 53876280613, 53710921109, 53544958690, 53378391701, 53211218432, 53043437250,
  52875046332, 52706043797, 52536427702, 52366196244, 52195347459, 52023879013, 51851788822, 51679074659, 51505734093, 51331764858,
  51157164350, 50981930188, 50806059568, 50629549827, 50452398148, 50274601611, 50096157217, 49917061845, 49737312241, 49556905060,
  49375836839, 49194103990, 49011702808, 48828629420, 48644879953, 48460450231, 48275335917, 48089532502, 47903035295, 47715839408,
  47527939748, 47339330998, 47150007604, 46959963756, 46769193435, 46577690237, 46385447432, 46192457936, 45998714276, 45804208550,
  45608932382, 45412876868, 45216032536, 45018389200, 44819935906, 44620660810, 44420551025, 44219592428, 44017769379, 43815064366,
  43611457481, 43406924768, 43202005986, 42996699403, 42791003279, 42584977453, 42378649171, 42171924011, 41964800171, 41757271563,
  41549340611, 41341005456, 41132264217, 40923114995, 40713551482, 40503576129, 40293186975, 40082382038, 39871159317, 39659512267,
  39447434258, 39234932332, 39022013616, 38808657499, 38594857122, 38380629032, 38165966338, 37950871579, 37735366444, 37519415158,
  37303010577, 37086155193, 36868856433, 36651102092, 36432889740, 36214216909, 35995081121, 35775479856, 35555415669, 35334886010,
  35113883126, 34892404361, 34670452303, 34448024263, 34225128162, 34001750617, 33777872642, 33553502175, 33328636333, 33103365808,
  32877516297, 32651168084, 32424318153, 32196963449, 31969100873, 31740727284, 31511839497, 31282434283, 31052502463, 30822046622,
  30591063388, 30359549340, 30127501007, 29894914867, 29661781153, 29428102435, 29193875027, 28959095199, 28723759140, 28487856524,
  28251389905, 28014355316, 27776748696, 27538565933, 27299802848, 27060455192, 26820518645, 26579981888, 26338847389, 26097110605,
  25854766912, 25611811605, 25368239897, 25124134689, 24879564354, 24634347547, 24388493876, 24141983055, 23894809578, 23646983226,
  23398482905, 23149302815, 22899532066, 22649069459, 22397908806, 22146043824, 21893468068, 21640174975, 21386157860, 21131427012,
  20875958261, 20619744476, 20362778333, 20105070378, 19846594922, 19587344165, 19327328806, 19066521896, 18804972619, 18542634105,
  18279478087, 18015495548, 17750677199, 17485013532, 17218515644, 16951152611, 16682914138, 16413789670, 16143768313, 15872861362,
  15601034789, 15328276721, 15054574952, 14779951207, 14504376317, 14227784881, 13950217427, 13671647462, 13392037849, 13111414425,
  12829717006, 12546980991, 12263131958, 11978191081, 11692129539, 11404926478, 11116565957, 10827023668, 10536274098, 10244298311,
  9951072632, 9656572519, 9360774200, 9063645315, 8765181775, 8465328192, 8164052677, 7861321604, 7557099169, 7251347098,
  6944025527, 6635090808, 6324497413, 6012195891, 5698144669, 5382271743, 5064515157, 4744807703, 4423075655, 4099238087,
  3773206298, 3444881401, 3114157445, 2780902859, 2444976080, 2106214238, 1764426725, 1419389587, 1070829016, 718409651,
  361703864, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1011 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 881 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118894527 119816190 1000000 tailC_130_1024 881 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 832387124538 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    832387124538 * 921663 ^ 300 ≤ 20 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 20 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1011, (runPrimalTours 1011 130 1024 300 (gsInitList180 1011)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1011) (b := 130) (epsP := 1024) (s_sub_b := 881) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118894527) (bp := 119816190) (p := 921663) (q := 1000000)
    (D := 1000000000) (A := 832387124538) (B := 20) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 1011 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 842) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 1011 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 841) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1011 170 44000 3 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 841) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1011 170 44000 17 c169_out = c170_out := by
  have ha0 : runPrimalTours 1011 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1011 170 44000 17 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 1011 170 44000 t c169_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 1011 170 44000 14 3 c169_out).trans
        ((congrArg (runPrimalTours 1011 170 44000 3) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1011 171 44000 6 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 840) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1011 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1011 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 301444389 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1011 W14_D_FIN W14_EPS_172 (runCone 1011 w14OuterCone c171_out) = 301444389 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 301444389 D24 (79726223 * 79726223) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1011 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1011 1011 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1011 1011 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1011, (gsSchedUQ24_180 1011 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1011 w14OuterStages = (runPrimalTours 1011 171 W14_EPS_172 6 (runPrimalTours 1011 170 W14_EPS_172 17 (runPrimalTours 1011 169 W14_EPS_172 3 (runPrimalTours 1011 130 W14_EPS_PRE 300 (gsInitList180 1011))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1011 w14OuterStages = (runPrimalTours 1011 171 44000 6 (runPrimalTours 1011 170 44000 17 (runPrimalTours 1011 169 44000 3 (runPrimalTours 1011 130 1024 300 (gsInitList180 1011))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1011, (runPrimalTours 1011 169 44000 3 (runPrimalTours 1011 130 1024 300 (gsInitList180 1011))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 1011, (runPrimalTours 1011 170 44000 17 (runPrimalTours 1011 169 44000 3 (runPrimalTours 1011 130 1024 300 (gsInitList180 1011)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1011 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1011) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1011) (le_refl 1011)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1011) (le_refl 1011)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 301444389 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1011 W14_D_FIN W14_EPS_172
            (runCone 1011 w14OuterCone (gsSchedUQ24_180 1011 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1011 W14_D_FIN W14_EPS_172 (runCone 1011 w14OuterCone c171_out) := hmono_n
      _ = 301444389 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((301444389 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((79726223 * 79726223 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
