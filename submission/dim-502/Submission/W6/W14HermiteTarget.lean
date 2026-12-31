import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 502` Hermite Multiplier (`gamma = 872870 / 10000 = 87.287000`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 171x6 -> 172x23` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `149960772` (`gamma_exact = 87.285056 <= 87.287000`).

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
def W14_GAMMA_NUM : Nat := 872870
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 171 6 W14_EPS_172
  , .primal 172 23 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨172, 172, W14_EPS_172⟩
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
[0, 1265469888, 2525888000, 3781254336, 5031568896, 6276831680, 7517042688, 8752201920, 9982309376, 11207365056,
  12427368960, 13642321088, 14852221440, 16057070016, 17256866816, 18451611840, 19641305088, 20825946560, 22005536256, 23180074176,
  24349560320, 25513994688, 26673377280, 27827708096, 28976987136, 30121214400, 31260389888, 32394513600, 33523585536, 34647605696,
  35766574080, 36880490688, 37989355520, 39093168576, 40191929856, 41285639360, 42374297088, 43457903040, 44536457216, 45609959616,
  46678410240, 47741809088, 48800156160, 49853451456, 50901694976, 51944886720, 52983026688, 54016114880, 55044151296, 56067135936,
  57085068800, 58097949888, 59105779200, 60108556736, 61106282496, 62098956480, 63086578688, 64069149120, 65046667776, 66019134656,
  66986549760, 67948913088, 68906224640, 69858484416, 70805692416, 71747848640, 72684953088, 73617005760, 74544006656, 75465955776,
  76382853120, 77294698688, 78201492480, 79103234496, 79999924736, 80891563200, 81778149888, 82659684800, 83536167936, 84407599296,
  85273978880, 86135306688, 86991582720, 87842806976, 88688979456, 89530100160, 90366169088, 91197186240, 92023151616, 92844065216,
  93659927040, 94470737088, 95276495360, 96077201856, 96872856576, 97663459520, 98449010688, 99229510080, 100004957696, 100775353536,
  101540697600, 102300989888, 103056230400, 103806419136, 104551556096, 105291641280, 106026674688, 106756656320, 107481586176, 108201464256,
  108916290560, 109626065088, 110330787840, 111030458816, 111725078016, 112414645440, 113099161088, 113778624960, 114453037056, 115122397376,
  115786705920, 116445962688, 117100167680, 117749320896, 118393422336, 119032472000, 119666469888, 120295416000, 120919310336, 121538152896,
  122151943680, 122760682688, 123364369920, 123963005376, 124556589056, 125145120960, 125728601088, 126307029440, 126880406016, 127448730816,
  128012003840, 128570225088, 129123394560, 129671512256, 130214578176, 130752592320, 131285554688, 131813465280, 132336324096, 132854131136,
  133366886400, 133874589888, 134377241600, 134874841536, 135367389696, 135854886080, 136337330688, 136814723520, 137287064576, 137754353856,
  138216591360, 138673777088, 139125911040, 139572993216, 140015023616, 140452002240, 140883929088, 141310804160, 141732627456, 142149398976,
  142561118720, 142967786688, 143369402880, 143765967296, 144157479936, 144543940800, 144925349888, 145301707200, 145673012736, 146039266496,
  146400468480, 146756618688, 147107717120, 147453763776, 147794758656, 148130701760, 148461593088, 148787432640, 149108220416, 149423956416,
  149734640640, 150040273088, 150340853760, 150636382656, 150926859776, 151212285120, 151492658688, 151767980480, 152038250496, 152303468736,
  152563635200, 152818749888, 153068812800, 153313823936, 153553783296, 153788690880, 154018546688, 154243350720, 154463102976, 154677803456,
  154887452160, 155092049088, 155291594240, 155486087616, 155675529216, 155859919040, 156039257088, 156213543360, 156382777856, 156546960576,
  156706091520, 156860170688, 157009198080, 157153173696, 157292097536, 157425969600, 157554789888, 157678558400, 157797275136, 157910940096,
  158019553280, 158123114688, 158221624320, 158315082176, 158403488256, 158486842560, 158565145088, 158638395840, 158706594816, 158769742016,
  158827837440, 158880881088, 158928872960, 158971813056, 159009701376, 159042537920, 159070322688, 159093055680, 159110736896, 159123366336,
  159130944000, 159133469888, 159130944000, 159123366336, 159110736896, 159093055680, 159070322688, 159042537920, 159009701376, 158971813056,
  158928872960, 158880881088, 158827837440, 158769742016, 158706594816, 158638395840, 158565145088, 158486842560, 158403488256, 158315082176,
  158221624320, 158123114688, 158019553280, 157910940096, 157797275136, 157678558400, 157554789888, 157425969600, 157292097536, 157153173696,
  157009198080, 156860170688, 156706091520, 156546960576, 156382777856, 156213543360, 156039257088, 155859919040, 155675529216, 155486087616,
  155291594240, 155092049088, 154887452160, 154677803456, 154463102976, 154243350720, 154018546688, 153788690880, 153553783296, 153313823936,
  153068812800, 152818749888, 152563635200, 152303468736, 152038250496, 151767980480, 151492658688, 151212285120, 150926859776, 150636382656,
  150340853760, 150040273088, 149734640640, 149423956416, 149108220416, 148787432640, 148461593088, 148130701760, 147794758656, 147453763776,
  147107717120, 146756618688, 146400468480, 146039266496, 145673012736, 145301707200, 144925349888, 144543940800, 144157479936, 143765967296,
  143369402880, 142967786688, 142561118720, 142149398976, 141732627456, 141310804160, 140883929088, 140452002240, 140015023616, 139572993216,
  139125911040, 138673777088, 138216591360, 137754353856, 137287064576, 136814723520, 136337330688, 135854886080, 135367389696, 134874841536,
  134377241600, 133874589888, 133366886400, 132854131136, 132336324096, 131813465280, 131285554688, 130752592320, 130214578176, 129671512256,
  129123394560, 128570225088, 128012003840, 127448730816, 126880406016, 126307029440, 125728601088, 125145120960, 124556589056, 123963005376,
  123364369920, 122760682688, 122151943680, 121538152896, 120919310336, 120295416000, 119666469888, 119032472000, 118393422336, 117749320896,
  117100167680, 116445962688, 115786705920, 115122397376, 114453037056, 113778624960, 113099161088, 112414645440, 111725078016, 111030458816,
  110330787840, 109626065088, 108916290560, 108201464256, 107481586176, 106756656320, 106026674688, 105291641280, 104551556096, 103806419136,
  103056230400, 102300989888, 101540697600, 100775353536, 100004957696, 99229510080, 98449010688, 97663459520, 96872856576, 96077201856,
  95276495360, 94470737088, 93659927040, 92844065216, 92023151616, 91197186240, 90366169088, 89530100160, 88688979456, 87842806976,
  86991582720, 86135306688, 85273978880, 84407599296, 83536167936, 82659684800, 81778149888, 80891563200, 79999924736, 79103234496,
  78201492480, 77294698688, 76382853120, 75465955776, 74544006656, 73617005760, 72684953088, 71747848640, 70805692416, 69858484416,
  68906224640, 67948913088, 66986549760, 66019134656, 65046667776, 64069149120, 63086578688, 62098956480, 61106282496, 60108556736,
  59105779200, 58097949888, 57085068800, 56067135936, 55044151296, 54016114880, 52983026688, 51944886720, 50901694976, 49853451456,
  48800156160, 47741809088, 46678410240, 45609959616, 44536457216, 43457903040, 42374297088, 41285639360, 40191929856, 39093168576,
  37989355520, 36880490688, 35766574080, 34647605696, 33523585536, 32394513600, 31260389888, 30121214400, 28976987136, 27827708096,
  26673377280, 25513994688, 24349560320, 23180074176, 22005536256, 20825946560, 19641305088, 18451611840, 17256866816, 16057070016,
  14852221440, 13642321088, 12427368960, 11207365056, 9982309376, 8752201920, 7517042688, 6276831680, 5031568896, 3781254336,
  2525888000, 1265469888, 0]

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
[0, 181377391, 362035122, 541973172, 721191518, 899690140, 1077469017, 1254528129, 1430867457, 1606486982,
  1781386686, 1955566553, 2129026566, 2301766710, 2473786972, 2645087338, 2815667796, 2985528336, 3154668948, 3323089624,
  3490790357, 3657771142, 3824031973, 3989572848, 4154393765, 4318494724, 4481875726, 4644536773, 4806477870, 4967699022,
  5128200236, 5287981521, 5447042887, 5605384345, 5763005909, 5919907594, 6076089416, 6231551392, 6386293541, 6540315884,
  6693618443, 6846201241, 6998064303, 7149207654, 7299631322, 7449335335, 7598319722, 7746584514, 7894129742, 8040955439,
  8187061639, 8332448376, 8477115685, 8621063602, 8764292165, 8906801410, 9048591376, 9189662102, 9330013626, 9469645988,
  9608559227, 9746753384, 9884228498, 10020984609, 10157021757, 10292339981, 10426939321, 10560819816, 10693981504, 10826424423,
  10958148611, 11089154103, 11219440935, 11349009140, 11477858752, 11605989802, 11733402320, 11860096335, 11986071873, 12111328958,
  12235867613, 12359687858, 12482789711, 12605173187, 12726838298, 12847785053, 12968013458, 13087523516, 13206315226, 13324388582,
  13441743576, 13558380195, 13674298421, 13789498231, 13903979597, 14017742486, 14130786860, 14243112674, 14354719876, 14465608409,
  14575778208, 14685229201, 14793961308, 14901974440, 15009268501, 15115843384, 15221698973, 15326835142, 15431251754, 15534948660,
  15637925699, 15740182696, 15841719462, 15942535793, 16042631469, 16142006251, 16240659920, 16338592273, 16435803126, 16532292310,
  16628059673, 16723105078, 16817428409, 16911029561, 17003908443, 17096064979, 17187499107, 17278210778, 17368199957, 17457466622,
  17546010763, 17633832382, 17720931492, 17807308119, 17892962299, 17977894078, 18062103513, 18145590670, 18228355626, 18310398465,
  18391719281, 18472318176, 18552195260, 18631350650, 18709784471, 18787496855, 18864487941, 18940757873, 19016306801, 19091134881,
  19165242275, 19238629148, 19311295670, 19383242015, 19454468361, 19524974890, 19594761791, 19663829267, 19732177521, 19799806757,
  19866717181, 19932908999, 19998382417, 20063137642, 20127174878, 20190494335, 20253096221, 20314980742, 20376148101, 20436598500,
  20496332136, 20555349203, 20613649893, 20671234393, 20728102886, 20784255550, 20839692559, 20894414081, 20948420278, 21001711307,
  21054287317, 21106148454, 21157294857, 21207726657, 21257443977, 21306446930, 21354735620, 21402310143, 21449170584, 21495317017,
  21540749504, 21585468097, 21629472837, 21672763751, 21715340853, 21757204143, 21798353610, 21838789229, 21878510956, 21917518734,
  21955812489, 21993392128, 22030257544, 22066408608, 22101845176, 22136567081, 22170574137, 22203866138, 22236442854, 22268304033,
  22299449400, 22329878655, 22359591472, 22388587499, 22416866357, 22444427637, 22471270901, 22497395682, 22522801479, 22547487759,
  22571453952, 22594699452, 22617223614, 22639025753, 22660105143, 22680461013, 22700092545, 22718998874, 22737179083, 22754632202,
  22771357201, 22787352992, 22802618421, 22817152265, 22830953228, 22844019936, 22856350930, 22867944658, 22878799469, 22888913603,
  22898285177, 22906912175, 22914792427, 22921923590, 22928303108, 22933933104, 22938815746, 22942953082, 22946346999, 22948999429,
  22950912268, 22952088095, 22952528129, 22952234195, 22951208083, 22949451546, 22946966297, 22943754015, 22939816339, 22935154872,
  22929771134, 22923666652, 22916842917, 22909301382, 22901043461, 22892070531, 22882383882, 22871984816, 22860874595, 22849054444,
  22836525548, 22823289004, 22809345920, 22794697365, 22779344369, 22763287922, 22746528975, 22729068438, 22710907182, 22692045984,
  22672485633, 22652226877, 22631270424, 22609616940, 22587267049, 22564222008, 22540483590, 22516052159, 22490928151, 22465111843,
  22438603467, 22411403328, 22383511567, 22354928279, 22325654244, 22295689458, 22265033869, 22233687377, 22201649834, 22168921042,
  22135500753, 22101388801, 22066584835, 22031088451, 21994899194, 21958016691, 21920440376, 21882169628, 21843203911, 21803542488,
  21763185005, 21722130750, 21680378800, 21637928170, 21594777810, 21550926606, 21506373537, 21461117354, 21415156736, 21368490293,
  21321116562, 21273034177, 21224241522, 21174736901, 21124518538, 21073584839, 21021933996, 20969563713, 20916472024, 20862656774,
  20808115539, 20752846112, 20696845842, 20640112369, 20582642780, 20524434346, 20465484140, 20405789095, 20345346047, 20284151668,
  20222202461, 20159494810, 20096024944, 20031788935, 19966782700, 19901001941, 19834442360, 19767099268, 19698967767, 19630042739,
  19560318829, 19489790430, 19418451673, 19346296398, 19273318143, 19199510117, 19124865262, 19049376022, 18973034422, 18895832035,
  18817759932, 18738808632, 18658968047, 18578227409, 18496575220, 18413999062, 18330485528, 18246020068, 18160586786, 18074168195,
  17986744854, 17898294919, 17808793479, 17718210837, 17627152547, 17535626531, 17443619410, 17351112200, 17258112842, 17164618455,
  17070719735, 16976242381, 16881266680, 16785789619, 16689808146, 16593319165, 16496319539, 16398806085, 16300775578, 16202218842,
  16103138465, 16003531078, 15903393265, 15802721558, 15701512438, 15599756142, 15497455243, 15394606060, 15291204867, 15187247855,
  15082724703, 14977637970, 14871983692, 14765757814, 14658956227, 14551574755, 14443609156, 14335055113, 14225901313, 14116150228,
  14005797320, 13894837970, 13783267478, 13671081063, 13558361631, 13445177560, 13331347512, 13216881099, 13101758042, 12985972840,
  12869535281, 12752424277, 12634634035, 12516253671, 12397181993, 12277412820, 12156939876, 12035756723, 11913856806, 11791233448,
  11667896946, 11543823137, 11419004900, 11293434919, 11167123749, 11040045709, 10912193010, 10783576360, 10654168821, 10524019586,
  10393081796, 10261327195, 10128746778, 9995331267, 9861071166, 9725977585, 9590019613, 9453186968, 9315469110, 9176855158,
  9037356424, 8896938894, 8755590711, 8613299687, 8470087564, 8325925192, 8180747188, 8034594100, 7887439456, 7739246141,
  7590040014, 7439760915, 7288444268, 7136015678, 6982496345, 6827857479, 6672078256, 6515142766, 6357026736, 6197704689,
  6037157727, 5875362216, 5712293657, 5547928325, 5382233909, 5215206373, 5046790386, 4876954119, 4705664014, 4532884337,
  4358576893, 4182701902, 4005215809, 3826073189, 3645224703, 3462628905, 3278213931, 3091917983, 2903674032, 2713408556,
  2521040866, 2326482537, 2129635007, 1930392716, 1728624569, 1524189601, 1316925710, 1106643310, 893119880, 676083760,
  455203172, 230057649, 0]

private def eVec130 : List Nat :=
[0, 9296645, 18560389, 27790960, 36988086, 46151500, 55280935, 64376128, 73436817, 82462744,
  91453652, 100409288, 109329400, 118213740, 127062060, 135874117, 144649669, 153388478, 162090305, 170754918,
  179382085, 187971576, 196523165, 205036628, 213511742, 221948289, 230346051, 238704815, 247024367, 255304500,
  263545007, 271745681, 279906323, 288026731, 296106710, 304146064, 312144602, 320102133, 328018471, 335893430,
  343726829, 351518487, 359268227, 366975873, 374641254, 382264199, 389844539, 397382111, 404876749, 412328295,
  419736590, 427101477, 434422803, 441700418, 448934171, 456123918, 463269513, 470370815, 477427684, 484439984,
  491407578, 498330336, 505208126, 512040820, 518828294, 525570422, 532267084, 538918162, 545523538, 552083097,
  558596728, 565064320, 571485766, 577860959, 584189797, 590472177, 596708000, 602897170, 609039591, 615135170,
  621183817, 627185444, 633139962, 639047289, 644907341, 650720038, 656485302, 662203057, 667873227, 673495742,
  679070530, 684597523, 690076655, 695507862, 700891082, 706226252, 711513316, 716752217, 721942899, 727085310,
  732179399, 737225117, 742222417, 747171252, 752071580, 756923360, 761726549, 766481112, 771187011, 775844212,
  780452681, 785012389, 789523304, 793985401, 798398652, 802763034, 807078525, 811345108, 815562768, 819731493,
  823851276, 827922111, 831943995, 835916929, 839840917, 843715964, 847542080, 851319276, 855047567, 858726970,
  862357505, 865939195, 869472064, 872956139, 876391452, 879778033, 883115919, 886405145, 889645752, 892837780,
  895981275, 899076281, 902122848, 905121026, 908070866, 910972425, 913825758, 916630923, 919387982, 922096997,
  924758032, 927371153, 929936428, 932453928, 934923723, 937345886, 939720494, 942047622, 944327349, 946559754,
  948744919, 950882927, 952973862, 955017811, 957014860, 958965100, 960868620, 962725511, 964535867, 966299782,
  968017352, 969688674, 971313846, 972892967, 974426138, 975913461, 977355038, 978750974, 980101375, 981406345,
  982665993, 983880427, 985049756, 986174091, 987253543, 988288224, 989278248, 990223728, 991124780, 991981520,
  992794064, 993562529, 994287035, 994967700, 995604644, 996197988, 996747853, 997254362, 997717637, 998137801,
  998514979, 998849296, 999140877, 999389847, 999596334, 999760465, 999882368, 999962170, 1000000000, 999995988,
  999950264, 999862958, 999734200, 999564122, 999352856, 999100533, 998807286, 998473248, 998098552, 997683331,
  997227720, 996731852, 996195863, 995619887, 995004060, 994348516, 993653393, 992918825, 992144949, 991331902,
  990479820, 989588840, 988659100, 987690736, 986683886, 985638689, 984555281, 983433802, 982274388, 981077178,
  979842311, 978569926, 977260159, 975913152, 974529041, 973108113, 971650651, 970156935, 968627246, 967061858,
  965461048, 963825087, 962154246, 960448793, 958708995, 956935115, 955127416, 953286158, 951411599, 949503995,
  947563601, 945590668, 943585447, 941548187, 939479133, 937378531, 935246623, 933083649, 930889850, 928665461,
  926410719, 924125856, 921811105, 919466695, 917092854, 914689810, 912257785, 909797005, 907307689, 904790057,
  902244327, 899670715, 897069436, 894440702, 891784725, 889101714, 886391876, 883655420, 880892548, 878103466,
  875288373, 872447470, 869580956, 866689027, 863771880, 860829708, 857862703, 854871057, 851854959, 848814598,
  845750160, 842661829, 839549791, 836414227, 833255318, 830073244, 826868184, 823640313, 820389807, 817116841,
  813821587, 810504216, 807164900, 803803806, 800421102, 797016955, 793591528, 790144987, 786677493, 783189208,
  779680292, 776150902, 772601197, 769031334, 765441466, 761831748, 758202333, 754553372, 750885015, 747197412,
  743490711, 739765059, 736020600, 732257481, 728475845, 724675834, 720857589, 717021250, 713166958, 709294850,
  705405062, 701497732, 697572993, 693630980, 689671826, 685695663, 681702621, 677692830, 673666420, 669623517,
  665564249, 661488742, 657397121, 653289509, 649166029, 645026804, 640871955, 636701602, 632515864, 628314860,
  624098706, 619867521, 615621418, 611360513, 607084920, 602794751, 598490120, 594171136, 589837911, 585490554,
  581129174, 576753879, 572364775, 567961970, 563559165, 559156360, 554753555, 550350750, 545947944, 541545138,
  537142332, 532739526, 528336720, 523933914, 519531108, 515128302, 510725496, 506322690, 501919884, 497517078,
  493114272, 488711466, 484308660, 479905854, 475503048, 471100242, 466697436, 462294630, 457891824, 453489018,
  449086212, 444683406, 440280600, 435877794, 431474988, 427072182, 422669376, 418266570, 413863764, 409460958,
  405058152, 400655346, 396252540, 391849734, 387446928, 383044122, 378641316, 374238510, 369835704, 365432898,
  361030092, 356627286, 352224480, 347821674, 343418868, 339016062, 334613256, 330210450, 325807644, 321404838,
  317002032, 312599226, 308196420, 303793614, 299390808, 294988002, 290585196, 286182390, 281779584, 277376778,
  272973972, 268571166, 264168360, 259765554, 255362748, 250959942, 246557136, 242154330, 237751524, 233348718,
  228945912, 224543106, 220140300, 215737494, 211334688, 206931882, 202529076, 198126270, 193723464, 189320658,
  184917852, 180515046, 176112240, 171709434, 167306628, 162903822, 158501016, 154098210, 149695404, 145292598,
  140889792, 136486986, 132084180, 127681374, 123278568, 118875762, 114472956, 110070150, 105667344, 101264538,
  96861732, 92458926, 88056120, 83653314, 79250508, 74847702, 70444896, 66042090, 61639284, 57236478,
  52833672, 48430866, 44028060, 39625254, 35222448, 30819642, 26416836, 22014030, 17611224, 13208418,
  8805612, 4402806, 0]

private def u130 : List Nat :=
[0, 181377392, 362035123, 541973173, 721191519, 899690141, 1077469018, 1254528130, 1430867458, 1606486983,
  1781386687, 1955566554, 2129026567, 2301766711, 2473786973, 2645087339, 2815667797, 2985528337, 3154668949, 3323089625,
  3490790358, 3657771143, 3824031974, 3989572849, 4154393766, 4318494725, 4481875727, 4644536774, 4806477871, 4967699023,
  5128200237, 5287981522, 5447042888, 5605384346, 5763005910, 5919907595, 6076089417, 6231551393, 6386293542, 6540315885,
  6693618444, 6846201242, 6998064304, 7149207655, 7299631323, 7449335336, 7598319723, 7746584515, 7894129743, 8040955440,
  8187061640, 8332448377, 8477115686, 8621063603, 8764292166, 8906801411, 9048591377, 9189662103, 9330013627, 9469645989,
  9608559228, 9746753385, 9884228499, 10020984610, 10157021758, 10292339982, 10426939322, 10560819817, 10693981505, 10826424424,
  10958148612, 11089154104, 11219440936, 11349009141, 11477858753, 11605989803, 11733402321, 11860096336, 11986071874, 12111328959,
  12235867614, 12359687859, 12482789712, 12605173188, 12726838299, 12847785054, 12968013459, 13087523517, 13206315227, 13324388583,
  13441743577, 13558380196, 13674298422, 13789498232, 13903979598, 14017742487, 14130786861, 14243112675, 14354719877, 14465608410,
  14575778209, 14685229202, 14793961309, 14901974441, 15009268502, 15115843385, 15221698974, 15326835143, 15431251755, 15534948661,
  15637925700, 15740182697, 15841719463, 15942535794, 16042631470, 16142006252, 16240659921, 16338592274, 16435803127, 16532292311,
  16628059674, 16723105079, 16817428410, 16911029562, 17003908444, 17096064980, 17187499108, 17278210779, 17368199958, 17457466623,
  17546010764, 17633832383, 17720931493, 17807308120, 17892962300, 17977894079, 18062103514, 18145590671, 18228355627, 18310398466,
  18391719282, 18472318177, 18552195261, 18631350651, 18709784472, 18787496856, 18864487942, 18940757874, 19016306802, 19091134882,
  19165242276, 19238629149, 19311295671, 19383242016, 19454468362, 19524974891, 19594761792, 19663829268, 19732177522, 19799806758,
  19866717182, 19932909000, 19998382418, 20063137643, 20127174879, 20190494336, 20253096222, 20314980743, 20376148102, 20436598501,
  20496332137, 20555349204, 20613649894, 20671234394, 20728102887, 20784255551, 20839692560, 20894414082, 20948420279, 21001711308,
  21054287318, 21106148455, 21157294858, 21207726658, 21257443978, 21306446931, 21354735621, 21402310144, 21449170585, 21495317018,
  21540749505, 21585468098, 21629472838, 21672763752, 21715340854, 21757204144, 21798353611, 21838789230, 21878510957, 21917518735,
  21955812490, 21993392129, 22030257545, 22066408609, 22101845177, 22136567082, 22170574138, 22203866139, 22236442855, 22268304034,
  22299449401, 22329878656, 22359591473, 22388587500, 22416866358, 22444427638, 22471270902, 22497395683, 22522801480, 22547487760,
  22571453953, 22594699453, 22617223615, 22639025754, 22660105144, 22680461014, 22700092546, 22718998875, 22737179084, 22754632203,
  22771357202, 22787352993, 22802618422, 22817152266, 22830953229, 22844019937, 22856350931, 22867944659, 22878799470, 22888913604,
  22898285178, 22906912176, 22914792428, 22921923591, 22928303109, 22933933105, 22938815747, 22942953083, 22946347000, 22948999430,
  22950912269, 22952088096, 22952528130, 22952234196, 22951208084, 22949451547, 22946966298, 22943754016, 22939816340, 22935154873,
  22929771135, 22923666653, 22916842918, 22909301383, 22901043462, 22892070532, 22882383883, 22871984817, 22860874596, 22849054445,
  22836525549, 22823289005, 22809345921, 22794697366, 22779344370, 22763287923, 22746528976, 22729068439, 22710907183, 22692045985,
  22672485634, 22652226878, 22631270425, 22609616941, 22587267050, 22564222009, 22540483591, 22516052160, 22490928152, 22465111844,
  22438603468, 22411403329, 22383511568, 22354928280, 22325654245, 22295689459, 22265033870, 22233687378, 22201649835, 22168921043,
  22135500754, 22101388802, 22066584836, 22031088452, 21994899195, 21958016692, 21920440377, 21882169629, 21843203912, 21803542489,
  21763185006, 21722130751, 21680378801, 21637928171, 21594777811, 21550926607, 21506373538, 21461117355, 21415156737, 21368490294,
  21321116563, 21273034178, 21224241523, 21174736902, 21124518539, 21073584840, 21021933997, 20969563714, 20916472025, 20862656775,
  20808115540, 20752846113, 20696845843, 20640112370, 20582642781, 20524434347, 20465484141, 20405789096, 20345346048, 20284151669,
  20222202462, 20159494811, 20096024945, 20031788936, 19966782701, 19901001942, 19834442361, 19767099269, 19698967768, 19630042740,
  19560318830, 19489790431, 19418451674, 19346296399, 19273318144, 19199510118, 19124865263, 19049376023, 18973034423, 18895832036,
  18817759933, 18738808633, 18658968048, 18578227410, 18496575221, 18413999063, 18330485529, 18246020069, 18160586787, 18074168196,
  17986744855, 17898294920, 17808793480, 17718210838, 17627152548, 17535626532, 17443619411, 17351112201, 17258112843, 17164618456,
  17070719736, 16976242382, 16881266681, 16785789620, 16689808147, 16593319166, 16496319540, 16398806086, 16300775579, 16202218843,
  16103138466, 16003531079, 15903393266, 15802721559, 15701512439, 15599756143, 15497455244, 15394606061, 15291204868, 15187247856,
  15082724704, 14977637971, 14871983693, 14765757815, 14658956228, 14551574756, 14443609157, 14335055114, 14225901314, 14116150229,
  14005797321, 13894837971, 13783267479, 13671081064, 13558361632, 13445177561, 13331347513, 13216881100, 13101758043, 12985972841,
  12869535282, 12752424278, 12634634036, 12516253672, 12397181994, 12277412821, 12156939877, 12035756724, 11913856807, 11791233449,
  11667896947, 11543823138, 11419004901, 11293434920, 11167123750, 11040045710, 10912193011, 10783576361, 10654168822, 10524019587,
  10393081797, 10261327196, 10128746779, 9995331268, 9861071167, 9725977586, 9590019614, 9453186969, 9315469111, 9176855159,
  9037356425, 8896938895, 8755590712, 8613299688, 8470087565, 8325925193, 8180747189, 8034594101, 7887439457, 7739246142,
  7590040015, 7439760916, 7288444269, 7136015679, 6982496346, 6827857480, 6672078257, 6515142767, 6357026737, 6197704690,
  6037157728, 5875362217, 5712293658, 5547928326, 5382233910, 5215206374, 5046790387, 4876954120, 4705664015, 4532884338,
  4358576894, 4182701903, 4005215810, 3826073190, 3645224704, 3462628906, 3278213932, 3091917984, 2903674033, 2713408557,
  2521040867, 2326482538, 2129635008, 1930392717, 1728624570, 1524189602, 1316925711, 1106643311, 893119881, 676083761,
  455203173, 230057650, 0]

private def c171_out : List Nat :=
[0, 151944047, 303285105, 454023081, 604157890, 753689455, 902617705, 1050942579, 1198664020, 1345781980,
  1492296418, 1638207298, 1783514591, 1928218274, 2072318332, 2215814754, 2358707536, 2500996679, 2642682191, 2783764085,
  2924242380, 3064117100, 3203388274, 3342055936, 3480120125, 3617580884, 3754438261, 3890692307, 4026343078, 4161390635,
  4295835041, 4429676364, 4562914676, 4695550052, 4827582570, 4959012312, 5089839364, 5220063813, 5349685750, 5478705268,
  5607122466, 5734937442, 5862150297, 5988761135, 6114770061, 6240177181, 6364982606, 6489186445, 6612788812, 6735789820,
  6858189584, 6979988220, 7101185845, 7221782577, 7341778536, 7461173840, 7579968610, 7698162966, 7815757028, 7932750917,
  8049144753, 8164938656, 8280132746, 8394727143, 8508721965, 8622117330, 8734913356, 8847110158, 8958707852, 9069706551,
  9180106367, 9289907411, 9399109791, 9507713615, 9615718990, 9723126027, 9829934835, 9936145519, 10041758182, 10146772922,
  10251189836, 10355009016, 10458230550, 10560854526, 10662881027, 10764310132, 10865141915, 10965376446, 11065013789, 11164054005,
  11262497148, 11360343267, 11457592406, 11554244604, 11650299892, 11745758298, 11840619841, 11934884535, 12028552387, 12121623399,
  12214097567, 12305974879, 12397255315, 12487938848, 12578025441, 12667515051, 12756407626, 12844703105, 12932401418, 13019502485,
  13106006217, 13191912516, 13277221272, 13361932367, 13446045671, 13529561044, 13612478334, 13694797378, 13776518000, 13857640011,
  13938163211, 14018087385, 14097412307, 14176137734, 14254263411, 14331789067, 14408714416, 14485039156, 14560762969, 14635885519,
  14710406454, 14784325403, 14857641977, 14930355767, 15002466345, 15073973261, 15144876045, 15215174205, 15284867223, 15353954560,
  15422435649, 15490309899, 15557576689, 15624235371, 15690285267, 15755725667, 15820555828, 15884774973, 15948382287, 16011376917,
  16073757968, 16135524503, 16196675537, 16257210036, 16317126913, 16376425023, 16435103159, 16493160045, 16550594330, 16607404581,
  16663589269, 16719146759, 16774075286, 16828376270, 16882051112, 16935101197, 16987528250, 17039334146, 17090520196, 17141087693,
  17191037888, 17240372038, 17289091382, 17337197140, 17384690515, 17431572665, 17477844756, 17523507936, 17568563334, 17613012061,
  17656855184, 17700093724, 17742728738, 17784761317, 17826192427, 17867022987, 17907254007, 17946886453, 17985921298, 18024359637,
  18062202349, 18099450266, 18136104231, 18172165124, 18207633749, 18242510891, 18276797317, 18310493773, 18343600988, 18376119700,
  18408050629, 18439394444, 18470151797, 18500323348, 18529909741, 18558911660, 18587329707, 18615164371, 18642416183, 18669085654,
  18695173824, 18720680706, 18745606782, 18769952516, 18793718349, 18816904703, 18839511978, 18861540553, 18882990787, 18903862982,
  18924157455, 18943874499, 18963014387, 18981577370, 18999563676, 19016973476, 19033806954, 19050064271, 19065745567, 19080850957,
  19095380495, 19109334251, 19122712271, 19135514576, 19147741164, 19159392008, 19170467056, 19180966232, 19190889393, 19200236413,
  19209007138, 19217201390, 19224818962, 19231859623, 19238323627, 19244211625, 19249523206, 19254258016, 19258415585, 19261995414,
  19264997063, 19267419972, 19269263550, 19270527731, 19271211857, 19271315239, 19270837153, 19269776844, 19268133521, 19265906359,
  19263094600, 19259697346, 19255713665, 19251142586, 19245983206, 19240234477, 19233895312, 19226964692, 19219441447, 19211324702,
  19202613311, 19193305972, 19183401336, 19172898008, 19161794546, 19150089581, 19137781572, 19124868925, 19111349995, 19097223083,
  19082486565, 19067138628, 19051177400, 19034600950, 19017407483, 18999595045, 18981161311, 18962104207, 18942421516, 18922110816,
  18901169851, 18879596027, 18857386970, 18834539887, 18811052123, 18786920872, 18762143221, 18736716181, 18710636640, 18683901352,
  18656506982, 18628450075, 18599727052, 18570334217, 18540267706, 18509523653, 18478097892, 18445986094, 18413183759, 18379686204,
  18345488549, 18310585710, 18274972377, 18238643005, 18201591793, 18163812730, 18125299418, 18086045137, 18046042810, 18005284973,
  17963763731, 17921470716, 17878397032, 17834533214, 17789869084, 17744393696, 17698095214, 17650960758, 17602976213, 17554125945,
  17504392451, 17453755829, 17402192132, 17350242365, 17297904797, 17245177688, 17192120877, 17138761610, 17085005466, 17030850642,
  16976291049, 16921329112, 16865962972, 16810190749, 16754010542, 16697416044, 16640409706, 16582989568, 16525153647, 16466899942,
  16408221907, 16349112913, 16289580003, 16229630302, 16169243200, 16108411838, 16047152764, 15985459085, 15923333341, 15860797222,
  15797814952, 15734379387, 15670493018, 15606163274, 15541377949, 15476134613, 15410430797, 15344264024, 15277631775, 15210536603,
  15142975960, 15074942092, 15006432343, 14937449301, 14867990277, 14798063191, 14727654662, 14656745702, 14585344251, 14513447425,
  14441145916, 14368265421, 14294886223, 14221005308, 14146619619, 14071726059, 13996321486, 13920402715, 13843966516, 13767003712,
  13689516886, 13611502667, 13532957634, 13453878317, 13374261192, 13294096494, 13213386791, 13132128398, 13050317586, 12967950543,
  12885016942, 12801519339, 12717453765, 12632816161, 12547602414, 12461808344, 12375429704, 12288462172, 12200894430, 12112728946,
  12023961177, 11934586499, 11844600207, 11753997515, 11662861323, 11571260003, 11479012212, 11386127556, 11292585751, 11198381290,
  11103523954, 11007992649, 10911781575, 10814979842, 10717486250, 10619294613, 10520398646, 10420791906, 10320467828, 10219419728,
  10117657895, 10015158159, 9911913390, 9807916263, 9703177324, 9597670883, 9491389141, 9384342797, 9276504903, 9167924641,
  9058555142, 8948368139, 8837354616, 8725505283, 8612810631, 8499281758, 8384887740, 8269618282, 8153462829, 8036410487,
  7918472552, 7799614994, 7679825941, 7559093188, 7437438459, 7314832585, 7191210165, 7066611727, 6941010777, 6814370180,
  6686715771, 6557987367, 6428220367, 6297340349, 6165368487, 6032275960, 5898041915, 5762650410, 5626077137, 5488296583,
  5349289812, 5209033149, 5067502051, 4924672747, 4780512878, 4635018354, 4488133787, 4339827287, 4190065230, 4038811810,
  3886028755, 3731676200, 3575710497, 3418086118, 3258753611, 3097671404, 2934767494, 2769979923, 2603241484, 2434478451,
  2263609898, 2090547124, 1915191243, 1737436303, 1557150732, 1374192969, 1188400143, 999581646, 807513524, 611921968,
  412471619, 208734848, 0]

private def c172_m0 : List Nat :=
[0, 149961282, 299328441, 448101435, 596280229, 743864794, 890855107, 1037251153, 1183052921, 1328260406,
  1472873610, 1616892540, 1760317208, 1903147631, 2045383833, 2187025841, 2328073688, 2468527413, 2608387060, 2747652676,
  2886324313, 3024402028, 3161885881, 3298775937, 3435072264, 3570774933, 3705884020, 3840399603, 3974321765, 4107650591,
  4240386169, 4372528591, 4504077951, 4635034347, 4765397878, 4895168646, 5024346756, 5152932314, 5280925431, 5408326218,
  5535134787, 5661351252, 5786975729, 5912008336, 6036449191, 6160298414, 6283556127, 6406222451, 6528297508, 6649781423,
  6770674319, 6890976321, 7010687553, 7129808141, 7248338210, 7366277884, 7483627289, 7600386548, 7716555786, 7832135126,
  7947124691, 8061524602, 8175334980, 8288555945, 8401187615, 8513230108, 8624683539, 8735548022, 8845823669, 8955510590,
  9064608893, 9173118683, 9281040068, 9388373157, 9495118056, 9601274868, 9706843693, 9811824627, 9916217763, 10020023190,
  10123240992, 10225871254, 10327914054, 10429369466, 10530237560, 10630518401, 10730212049, 10829318557, 10927837975, 11025770346,
  11123115708, 11219874093, 11316045527, 11411630030, 11506627615, 11601038288, 11694862050, 11788098895, 11880748812, 11972811780,
  12064287773, 12155176754, 12245478679, 12335193497, 12424321147, 12512861559, 12600814654, 12688180344, 12774958531, 12861149108,
  12946751956, 13031766947, 13116193942, 13200032792, 13283283335, 13365945398, 13448018796, 13529503331, 13610398792, 13690704955,
  13770421583, 13849548424, 13928085213, 14006031669, 14083387495, 14160152380, 14236325996, 14311907998, 14386898023, 14461295690,
  14535100600, 14608312334, 14680930454, 14752954501, 14824383996, 14895218435, 14965457293, 15035100020, 15104146040, 15172594753,
  15240445529, 15307697711, 15374350612, 15440403514, 15505855666, 15570706282, 15634954540, 15698599579, 15761640498, 15824076351,
  15885906148, 15947128848, 16007743359, 16067748530, 16127143149, 16185925937, 16244095539, 16301650519, 16358589348, 16414910389,
  16470611877, 16525695180, 16580161647, 16634012610, 16687249382, 16739873618, 16791887120, 16843291132, 16894086879, 16944275544,
  16993858318, 17042836374, 17091210866, 17138982931, 17186153663, 17232724164, 17278695518, 17324068791, 17368845031, 17413025242,
  17456610384, 17499601451, 17541999475, 17583805361, 17625019968, 17665644247, 17705679104, 17745125453, 17783984330, 17822256557,
  17859942909, 17897044171, 17933561168, 17969494647, 18004845338, 18039613953, 18073801183, 18107407703, 18140434198, 18172881333,
  18204749726, 18236039974, 18266752688, 18296888457, 18326447915, 18355431613, 18383839989, 18411673525, 18438932683, 18465618449,
  18491730791, 18517270143, 18542236920, 18566631516, 18590454305, 18613705640, 18636385854, 18658495259, 18680034112, 18701002684,
  18721401224, 18741229960, 18760489099, 18779178825, 18797299266, 18814850562, 18831832833, 18848246175, 18864090662, 18879366307,
  18894073139, 18908211162, 18921780357, 18934780682, 18947212071, 18959074432, 18970367651, 18981091546, 18991245952, 19000830679,
  19009845510, 19018290202, 19026164487, 19033468579, 19040203089, 19046367570, 19051961633, 19056984775, 19061436461, 19065316219,
  19068623455, 19071357546, 19073518389, 19075105296, 19076117544, 19076554380, 19076415017, 19075698634, 19074404376, 19072531454,
  19070078942, 19067045878, 19063431263, 19059234165, 19054453509, 19049088180, 19043137132, 19036599168, 19029473384, 19021758609,
  19013453515, 19004556728, 18995066829, 18984982352, 18974301904, 18963023919, 18951146782, 18938668825, 18925588327, 18911903643,
  18897612938, 18882714320, 18867205836, 18851085673, 18834351856, 18817002043, 18799034141, 18780445915, 18761234927, 18741398903,
  18720935234, 18699841530, 18678114983, 18655752924, 18632752533, 18609110884, 18584824976, 18559891684, 18534307752, 18508069835,
  18481174468, 18453618063, 18425396916, 18396507157, 18366944912, 18336706010, 18305786118, 18274180733, 18241885169, 18208894546,
  18175203780, 18140807562, 18105700351, 18069876349, 18033329552, 17996053570, 17958041691, 17919286851, 17879781599, 17839518056,
  17798487874, 17756682178, 17714091529, 17670705778, 17626514011, 17581504431, 17535664202, 17488979261, 17441434033, 17393011085,
  17343690599, 17293448735, 17242822506, 17191810208, 17140410109, 17088620469, 17036501127, 16984079329, 16931260653, 16878043297,
  16824421173, 16770396705, 16715968034, 16661133279, 16605890541, 16550233511, 16494164641, 16437681971, 16380783518, 16323467281,
  16265726715, 16207555190, 16148959748, 16089947516, 16030497883, 15970603990, 15910282384, 15849526174, 15788337898, 15726739247,
  15664694445, 15602196348, 15539247448, 15475855172, 15412007315, 15347701447, 15282935100, 15217705796, 15152011015, 15085853311,
  15019230136, 14952133736, 14884561455, 14816515881, 14747994325, 14679004708, 14609533647, 14539562156, 14469098173, 14398138815,
  14326774774, 14254831747, 14182390018, 14109446571, 14035998351, 13962042259, 13887575154, 13812593851, 13737095121, 13661069785,
  13584520428, 13507443678, 13429836114, 13351694265, 13273014609, 13193787379, 13114015144, 13033694219, 12952820875, 12871391300,
  12789395167, 12706835032, 12623706927, 12540006791, 12455730512, 12370873911, 12285432739, 12199402676, 12112772402, 12025544387,
  11937714087, 11849276878, 11760228055, 11670562831, 11580364107, 11489700256, 11398389933, 11306442746, 11213838409, 11120571416,
  11026651548, 10932057711, 10836784105, 10740919840, 10644363717, 10547109548, 10449151050, 10350481778, 10251095169, 10150984537,
  10050160173, 9948597906, 9846290605, 9743230946, 9639429475, 9534860503, 9429516230, 9323407354, 9216506928, 9108864135,
  9000432104, 8891182570, 8781106515, 8670194650, 8558437467, 8445846063, 8332389514, 8218057525, 8102839541, 7986724667,
  7869724200, 7751804110, 7632952525, 7513157240, 7392439979, 7270771573, 7148086621, 7024425651, 6899762170, 6774059041,
  6647342101, 6519551165, 6390721633, 6260779084, 6129744690, 5997589632, 5864293055, 5729839018, 5594203213, 5457360127,
  5319290824, 5179971629, 5039377999, 4897486164, 4754263763, 4609706707, 4463759608, 4316390577, 4167565988, 4017250037,
  3865404450, 3711989363, 3556961128, 3400274217, 3241879179, 3081734441, 2919767999, 2755917897, 2590116927, 2422291363,
  2252360279, 2080234974, 1905816561, 1728999089, 1549650987, 1367630692, 1182775334, 994894305, 803763651, 609109564,
  410596683, 207797380, 0]

private def c172_out : List Nat :=
[0, 149960774, 299327427, 448099918, 596278211, 743862277, 890852094, 1037247646, 1183048922, 1328255918,
  1472868636, 1616887082, 1760311269, 1903141214, 2045376940, 2187018475, 2328065851, 2468519108, 2608378289, 2747643442,
  2886314619, 3024391876, 3161875274, 3298764877, 3435060754, 3570762976, 3705871618, 3840386759, 3974308482, 4107636871,
  4240372016, 4372514007, 4504062939, 4635018909, 4765382017, 4895152365, 5024330057, 5152915200, 5280907905, 5408308282,
  5535116444, 5661332505, 5786956581, 5911988789, 6036429248, 6160278078, 6283535400, 6406201336, 6528276008, 6649759540,
  6770652056, 6890953681, 7010664540, 7129784757, 7248314457, 7366253766, 7483602808, 7600361707, 7716530588, 7832109573,
  7947098786, 8061498348, 8175308380, 8288529002, 8401160332, 8513202487, 8624655583, 8735519734, 8845795051, 8955481645,
  9064579624, 9173089093, 9281010159, 9388342932, 9495087518, 9601244020, 9706812538, 9811793168, 9916186003, 10019991131,
  10123208637, 10225838605, 10327881114, 10429336239, 10530204049, 10630484608, 10730177976, 10829284208, 10927803352, 11025735452,
  11123080546, 11219838666, 11316009838, 11411594081, 11506591409, 11601001828, 11694825339, 11788061936, 11880711607, 11972774332,
  12064250084, 12155138827, 12245440518, 12335155104, 12424282524, 12512822709, 12600775580, 12688141049, 12774919018, 12861109379,
  12946712014, 13031726795, 13116153583, 13199992229, 13283242570, 13365904434, 13447977636, 13529461977, 13610357247, 13690663222,
  13770379664, 13849506323, 13928042932, 14005989210, 14083344862, 14160109575, 14236283022, 14311864857, 14386854718, 14461252224,
  14535056975, 14608268553, 14680886520, 14752910417, 14824339764, 14895174058, 14965412773, 15035055360, 15104101243, 15172549821,
  15240400465, 15307652518, 15374305293, 15440358071, 15505810102, 15570660599, 15634908741, 15698553666, 15761594474, 15824030219,
  15885859910, 15947082507, 16007696917, 16067701990, 16127096514, 16185879209, 16244048721, 16301603613, 16358542356, 16414863314,
  16470564722, 16525647947, 16580114339, 16633965229, 16687201931, 16739826099, 16791839536, 16843243485, 16894039172, 16944227780,
  16993810499, 17042788502, 17091162943, 17138934960, 17186105646, 17232676103, 17278647416, 17324020650, 17368796853, 17412977029,
  17456562138, 17499553176, 17541951172, 17583757032, 17624971616, 17665595874, 17705630712, 17745077045, 17783935908, 17822208123,
  17859894465, 17896995720, 17933512711, 17969446187, 18004796877, 18039565492, 18073752725, 18107359250, 18140385751, 18172832895,
  18204701298, 18235991559, 18266704287, 18296840073, 18326399550, 18355383269, 18383791668, 18411625229, 18438884413, 18465570208,
  18491682580, 18517221964, 18542188775, 18566583407, 18590406233, 18613657607, 18636337862, 18658447310, 18679986208, 18700954827,
  18721353416, 18741182203, 18760441394, 18779131174, 18797251671, 18814803025, 18831785355, 18848198758, 18864043308, 18879319018,
  18894025916, 18908164007, 18921733272, 18934733669, 18947165131, 18959027567, 18970320861, 18981044834, 18991199319, 19000784127,
  19009799040, 19018243816, 19026118186, 19033422365, 19040156964, 19046321535, 19051915690, 19056938925, 19061390706, 19065270560,
  19068577894, 19071312084, 19073473028, 19075060037, 19076072389, 19076509330, 19076370073, 19075653798, 19074359650, 19072486839,
  19070034439, 19067001489, 19063386989, 19059190008, 19054409470, 19049044260, 19043093332, 19036555490, 19029429830, 19021715180,
  19013410212, 19004513553, 18995023783, 18984939437, 18974259120, 18962981268, 18951104265, 18938626444, 18925546083, 18911861537,
  18897570971, 18882672493, 18867164151, 18851044131, 18834310458, 18816960791, 18798993036, 18780404958, 18761194119, 18741358246,
  18720894728, 18699801176, 18678074783, 18655712879, 18632712644, 18609071152, 18584785402, 18559852269, 18534268498, 18508030743,
  18481135539, 18453579298, 18425358317, 18396468724, 18366906647, 18336667914, 18305748192, 18274142978, 18241847586, 18208857136,
  18175166544, 18140770502, 18105663467, 18069839643, 18033293024, 17996017221, 17958005522, 17919250863, 17879745793, 17839482433,
  17798452435, 17756646924, 17714056461, 17670670897, 17626479318, 17581469928, 17535629890, 17488945140, 17441400104, 17392977349,
  17343657057, 17293415388, 17242789354, 17191777251, 17140377347, 17088587902, 17036468755, 16984047152, 16931228671, 16878011510,
  16824389581, 16770365308, 16715936832, 16661102272, 16605859729, 16550202894, 16494134219, 16437651744, 16380753486, 16323437444,
  16265697073, 16207525743, 16148930496, 16089918459, 16030469021, 15970575323, 15910253912, 15849497897, 15788309816, 15726711360,
  15664666753, 15602168851, 15539220146, 15475828065, 15411980403, 15347674730, 15282908578, 15217679469, 15151984883, 15085827374,
  15019204394, 14952108189, 14884536103, 14816490724, 14747969363, 14678979941, 14609509075, 14539537779, 14469073991, 14398114828,
  14326750982, 14254808150, 14182366616, 14109423364, 14035975339, 13962019442, 13887552532, 13812571424, 13737072889, 13661047748,
  13584498586, 13507422031, 13429814662, 13351673008, 13272993547, 13193766512, 13113994472, 13033673743, 12952800594, 12871371214,
  12789375276, 12706815336, 12623687426, 12539987485, 12455711401, 12370854995, 12285414018, 12199384150, 12112754071, 12025526251,
  11937696146, 11849259132, 11760210504, 11670545475, 11580346946, 11489683290, 11398373162, 11306426170, 11213822028, 11120555230,
  11026635557, 10932041915, 10836768504, 10740904434, 10644348506, 10547094532, 10449136229, 10350467152, 10251080738, 10150970301,
  10050146132, 9948584060, 9846276954, 9743217490, 9639416214, 9534847437, 9429503359, 9323394678, 9216494447, 9108851849,
  9000420014, 8891170675, 8781094815, 8670183145, 8558426157, 8445834948, 8332378594, 8218046800, 8102829011, 7986714332,
  7869714060, 7751794165, 7632942775, 7513147685, 7392430619, 7270762408, 7148077651, 7024416876, 6899753590, 6774050656,
  6647333911, 6519543170, 6390713833, 6260771479, 6129737280, 5997582417, 5864286035, 5729832193, 5594196583, 5457353692,
  5319284584, 5179965584, 5039372149, 4897480509, 4754258303, 4609701442, 4463754538, 4316385702, 4167561308, 4017245552,
  3865400160, 3711985268, 3556957228, 3400270512, 3241875669, 3081731126, 2919764879, 2755914972, 2590114197, 2422288828,
  2252357939, 2080232829, 1905814611, 1728997334, 1549649427, 1367629327, 1182774164, 994893330, 803762871, 609108979,
  410596293, 207797185, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 502 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 372 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 92049885 92763450 1000000 tailC_130_1024 372 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 235170988456 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    235170988456 * 713565 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 502, (runPrimalTours 502 130 1024 80 (gsInitList180 502)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 502) (b := 130) (epsP := 1024) (s_sub_b := 372) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 92049885) (bp := 92763450) (p := 713565) (q := 1000000)
    (D := 1000000000) (A := 235170988456) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 502 171 44000 6 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 331) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 502 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 330) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 502 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 330) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 502 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 502 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 502 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 502 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 502 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 502 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 502 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 502 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 149960772 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 502 W14_D_FIN W14_EPS_172 (runCone 502 w14OuterCone c172_out) = 149960772 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 149960772 D24 (872870 * 872870) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 502 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 502 502 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 502 502 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 502, (gsSchedUQ24_180 502 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 502 w14OuterStages = (runPrimalTours 502 172 W14_EPS_172 23 (runPrimalTours 502 171 W14_EPS_172 6 (runPrimalTours 502 130 W14_EPS_PRE 80 (gsInitList180 502)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 502 w14OuterStages = (runPrimalTours 502 172 44000 23 (runPrimalTours 502 171 44000 6 (runPrimalTours 502 130 1024 80 (gsInitList180 502)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 502, (runPrimalTours 502 171 44000 6 (runPrimalTours 502 130 1024 80 (gsInitList180 502))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 502 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 502) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 502) (le_refl 502)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 502) (le_refl 502)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 149960772 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 502 W14_D_FIN W14_EPS_172
            (runCone 502 w14OuterCone (gsSchedUQ24_180 502 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 502 W14_D_FIN W14_EPS_172 (runCone 502 w14OuterCone c172_out) := hmono_n
      _ = 149960772 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((149960772 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((872870 * 872870 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
