import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 469` Hermite Multiplier (`gamma = 653432 / 10000 = 65.343200`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 171x4 -> 172x22` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `140245875` (`gamma_exact = 65.343161 <= 65.343200`).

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
def W14_GAMMA_NUM : Nat := 653432
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 171 4 W14_EPS_172
  , .primal 172 22 W14_EPS_172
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
[0, 1182115584, 2359179392, 3531191424, 4698151680, 5860060160, 7016916864, 8168721792, 9315474944, 10457176320,
  11593825920, 12725423744, 13851969792, 14973464064, 16089906560, 17201297280, 18307636224, 19408923392, 20505158784, 21596342400,
  22682474240, 23763554304, 24839582592, 25910559104, 26976483840, 28037356800, 29093177984, 30143947392, 31189665024, 32230330880,
  33265944960, 34296507264, 35322017792, 36342476544, 37357883520, 38368238720, 39373542144, 40373793792, 41368993664, 42359141760,
  43344238080, 44324282624, 45299275392, 46269216384, 47234105600, 48193943040, 49148728704, 50098462592, 51043144704, 51982775040,
  52917353600, 53846880384, 54771355392, 55690778624, 56605150080, 57514469760, 58418737664, 59317953792, 60212118144, 61101230720,
  61985291520, 62864300544, 63738257792, 64607163264, 65471016960, 66329818880, 67183569024, 68032267392, 68875913984, 69714508800,
  70548051840, 71376543104, 72199982592, 73018370304, 73831706240, 74639990400, 75443222784, 76241403392, 77034532224, 77822609280,
  78605634560, 79383608064, 80156529792, 80924399744, 81687217920, 82444984320, 83197698944, 83945361792, 84687972864, 85425532160,
  86158039680, 86885495424, 87607899392, 88325251584, 89037552000, 89744800640, 90446997504, 91144142592, 91836235904, 92523277440,
  93205267200, 93882205184, 94554091392, 95220925824, 95882708480, 96539439360, 97191118464, 97837745792, 98479321344, 99115845120,
  99747317120, 100373737344, 100995105792, 101611422464, 102222687360, 102828900480, 103430061824, 104026171392, 104617229184, 105203235200,
  105784189440, 106360091904, 106930942592, 107496741504, 108057488640, 108613184000, 109163827584, 109709419392, 110249959424, 110785447680,
  111315884160, 111841268864, 112361601792, 112876882944, 113387112320, 113892289920, 114392415744, 114887489792, 115377512064, 115862482560,
  116342401280, 116817268224, 117287083392, 117751846784, 118211558400, 118666218240, 119115826304, 119560382592, 119999887104, 120434339840,
  120863740800, 121288089984, 121707387392, 122121633024, 122530826880, 122934968960, 123334059264, 123728097792, 124117084544, 124501019520,
  124879902720, 125253734144, 125622513792, 125986241664, 126344917760, 126698542080, 127047114624, 127390635392, 127729104384, 128062521600,
  128390887040, 128714200704, 129032462592, 129345672704, 129653831040, 129956937600, 130254992384, 130547995392, 130835946624, 131118846080,
  131396693760, 131669489664, 131937233792, 132199926144, 132457566720, 132710155520, 132957692544, 133200177792, 133437611264, 133669992960,
  133897322880, 134119601024, 134336827392, 134549001984, 134756124800, 134958195840, 135155215104, 135347182592, 135534098304, 135715962240,
  135892774400, 136064534784, 136231243392, 136392900224, 136549505280, 136701058560, 136847560064, 136989009792, 137125407744, 137256753920,
  137383048320, 137504290944, 137620481792, 137731620864, 137837708160, 137938743680, 138034727424, 138125659392, 138211539584, 138292368000,
  138368144640, 138438869504, 138504542592, 138565163904, 138620733440, 138671251200, 138716717184, 138757131392, 138792493824, 138822804480,
  138848063360, 138868270464, 138883425792, 138893529344, 138898581120, 138898581120, 138893529344, 138883425792, 138868270464, 138848063360,
  138822804480, 138792493824, 138757131392, 138716717184, 138671251200, 138620733440, 138565163904, 138504542592, 138438869504, 138368144640,
  138292368000, 138211539584, 138125659392, 138034727424, 137938743680, 137837708160, 137731620864, 137620481792, 137504290944, 137383048320,
  137256753920, 137125407744, 136989009792, 136847560064, 136701058560, 136549505280, 136392900224, 136231243392, 136064534784, 135892774400,
  135715962240, 135534098304, 135347182592, 135155215104, 134958195840, 134756124800, 134549001984, 134336827392, 134119601024, 133897322880,
  133669992960, 133437611264, 133200177792, 132957692544, 132710155520, 132457566720, 132199926144, 131937233792, 131669489664, 131396693760,
  131118846080, 130835946624, 130547995392, 130254992384, 129956937600, 129653831040, 129345672704, 129032462592, 128714200704, 128390887040,
  128062521600, 127729104384, 127390635392, 127047114624, 126698542080, 126344917760, 125986241664, 125622513792, 125253734144, 124879902720,
  124501019520, 124117084544, 123728097792, 123334059264, 122934968960, 122530826880, 122121633024, 121707387392, 121288089984, 120863740800,
  120434339840, 119999887104, 119560382592, 119115826304, 118666218240, 118211558400, 117751846784, 117287083392, 116817268224, 116342401280,
  115862482560, 115377512064, 114887489792, 114392415744, 113892289920, 113387112320, 112876882944, 112361601792, 111841268864, 111315884160,
  110785447680, 110249959424, 109709419392, 109163827584, 108613184000, 108057488640, 107496741504, 106930942592, 106360091904, 105784189440,
  105203235200, 104617229184, 104026171392, 103430061824, 102828900480, 102222687360, 101611422464, 100995105792, 100373737344, 99747317120,
  99115845120, 98479321344, 97837745792, 97191118464, 96539439360, 95882708480, 95220925824, 94554091392, 93882205184, 93205267200,
  92523277440, 91836235904, 91144142592, 90446997504, 89744800640, 89037552000, 88325251584, 87607899392, 86885495424, 86158039680,
  85425532160, 84687972864, 83945361792, 83197698944, 82444984320, 81687217920, 80924399744, 80156529792, 79383608064, 78605634560,
  77822609280, 77034532224, 76241403392, 75443222784, 74639990400, 73831706240, 73018370304, 72199982592, 71376543104, 70548051840,
  69714508800, 68875913984, 68032267392, 67183569024, 66329818880, 65471016960, 64607163264, 63738257792, 62864300544, 61985291520,
  61101230720, 60212118144, 59317953792, 58418737664, 57514469760, 56605150080, 55690778624, 54771355392, 53846880384, 52917353600,
  51982775040, 51043144704, 50098462592, 49148728704, 48193943040, 47234105600, 46269216384, 45299275392, 44324282624, 43344238080,
  42359141760, 41368993664, 40373793792, 39373542144, 38368238720, 37357883520, 36342476544, 35322017792, 34296507264, 33265944960,
  32230330880, 31189665024, 30143947392, 29093177984, 28037356800, 26976483840, 25910559104, 24839582592, 23763554304, 22682474240,
  21596342400, 20505158784, 19408923392, 18307636224, 17201297280, 16089906560, 14973464064, 13851969792, 12725423744, 11593825920,
  10457176320, 9315474944, 8168721792, 7016916864, 5860060160, 4698151680, 3531191424, 2359179392, 1182115584, 0]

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
[0, 169573343, 338426807, 506560408, 673974163, 840668091, 1006642213, 1171896551, 1336431128, 1500245969,
  1663341099, 1825716546, 1987372338, 2148308504, 2308525075, 2468022082, 2626799558, 2784857537, 2942196053, 3098815141,
  3254714837, 3409895178, 3564356202, 3718097947, 3871120451, 4023423754, 4175007895, 4325872913, 4476018849, 4625445742,
  4774153632, 4922142559, 5069412562, 5215963681, 5361795955, 5506909422, 5651304120, 5794980087, 5937937358, 6080175968,
  6221695952, 6362497343, 6502580172, 6641944469, 6780590263, 6918517579, 7055726443, 7192216877, 7327988901, 7463042533,
  7597377788, 7730994678, 7863893212, 7996073396, 8127535233, 8258278722, 8388303857, 8517610630, 8646199028, 8774069033,
  8901220622, 9027653767, 9153368435, 9278364588, 9402642181, 9526201162, 9649041474, 9771163052, 9892565824, 10013249710,
  10133214621, 10252460461, 10370987123, 10488794491, 10605882439, 10722250830, 10837899515, 10952828333, 11067037109, 11180525654,
  11293293764, 11405341219, 11516667780, 11627273228, 11737157360, 11846319992, 11954760955, 12062480097, 12169477281, 12275752391,
  12381305322, 12486135983, 12590244298, 12693630205, 12796293655, 12898234613, 12999453057, 13099948977, 13199722375, 13298773264,
  13397101670, 13494707628, 13591591186, 13687752400, 13783191336, 13877908071, 13971902689, 14065175284, 14157725958, 14249554821,
  14340661990, 14431047590, 14520711753, 14609654618, 14697876329, 14785377036, 14872156895, 14958216068, 15043554720, 15128173021,
  15212071145, 15295249270, 15377707578, 15459446258, 15540465513, 15620765546, 15700346561, 15779208764, 15857352361, 15934777558,
  16011484562, 16087473577, 16162744813, 16237298478, 16311134778, 16384253916, 16456656094, 16528341508, 16599310354, 16669562823,
  16739099102, 16807919374, 16876023817, 16943412605, 17010085906, 17076043882, 17141286690, 17205814479, 17269627395, 17332725577,
  17395109156, 17456778255, 17517732987, 17577973456, 17637499758, 17696311978, 17754410190, 17811794456, 17868464828, 17924421347,
  17979664040, 18034192921, 18088007990, 18141109236, 18193496634, 18245170140, 18296129697, 18346375231, 18395906649, 18444723844,
  18492826687, 18540215034, 18586888718, 18632847553, 18678091333, 18722619828, 18766432786, 18809529932, 18851910966, 18893575562,
  18934523368, 18974754005, 19014267064, 19053062107, 19091138667, 19128496243, 19165134302, 19201052274, 19236249553, 19270725494,
  19304479412, 19337510581, 19369818230, 19401401541, 19432259649, 19462391637, 19491796535, 19520473313, 19548420883, 19575638091,
  19602123714, 19627876456, 19652894943, 19677177716, 19700723223, 19723529813, 19745595726, 19766919079, 19787497856, 19807329887,
  19826412829, 19844744126, 19862325901, 19879160322, 19895249437, 19910595133, 19925199342, 19939063960, 19952191566, 19964583379,
  19976241224, 19987166891, 19997362133, 20006828663, 20015568160, 20023582263, 20030872575, 20037440616, 20043287913, 20048415957,
  20052826201, 20056520059, 20059498908, 20061764038, 20063316751, 20064158309, 20064289937, 20063712820, 20062428055, 20060436750,
  20057739974, 20054338757, 20050234089, 20045426921, 20039918163, 20033708686, 20026799267, 20019190695, 20010883718, 20001879044,
  19992177339, 19981779227, 19970685965, 19958899326, 19946419674, 19933247445, 19919382916, 19904826319, 19889577959, 19873637977,
  19857006468, 19839684212, 19821671205, 19802967395, 19783572682, 19763486918, 19742709905, 19721241395, 19699081222, 19676229035,
  19652684430, 19628446952, 19603516228, 19577891692, 19551572723, 19524558785, 19496849141, 19468443437, 19439340961, 19409540790,
  19379041939, 19347843358, 19315943933, 19283342643, 19250038239, 19216029400, 19181314736, 19145892784, 19109762178, 19072921302,
  19035368460, 18997101876, 18958119956, 18918420892, 18878002388, 18836862478, 18794999007, 18752409551, 18709091903, 18665043412,
  18620261718, 18574743908, 18528487253, 18481488826, 18433745560, 18385254291, 18336011691, 18286014263, 18235258391, 18183740304,
  18131456074, 18078401618, 18024572638, 17969964836, 17914573523, 17858393801, 17801420552, 17743648421, 17685071801, 17625684823,
  17565481327, 17504454851, 17442598604, 17379905528, 17316368067, 17251978246, 17186727638, 17120607314, 17053607793, 16985718987,
  16916930128, 16847229718, 16776605339, 16705043584, 16632529903, 16559048400, 16484581588, 16409110026, 16332611870, 16255062209,
  16176431346, 16097324835, 16017750598, 15937695256, 15857139825, 15776092246, 15694549638, 15612602697, 15530077122, 15447053200,
  15363527918, 15279498224, 15194961022, 15109913175, 15024351500, 14938272772, 14851667815, 14764539217, 14676883609, 14588697575,
  14499977647, 14410720306, 14320915789, 14230566669, 14139669265, 14048219851, 13956214618, 13863643245, 13770508291, 13676805792,
  13582531693, 13487681885, 13392252192, 13296238372, 13199636108, 13102434087, 13004634781, 12906233652, 12807226081, 12707607368,
  12607372732, 12506605079, 12405372787, 12303494518, 12200979884, 12097808606, 11993975183, 11889489403, 11784330178, 11678491715,
  11572063130, 11464943231, 11357125837, 11248604672, 11139373298, 11029425160, 10918753581, 10807368858, 10695246828, 10582380370,
  10468762168, 10354402777, 10239276516, 10123375596, 10006710725, 9889254965, 9771057509, 9652071498, 9532268676, 9411640038,
  9290176306, 9167867984, 9044726182, 8920719989, 8795839123, 8670073044, 8543410871, 8415863916, 8287398165, 8158001761,
  8027662516, 7896402172, 7764191579, 7630965354, 7496764045, 7361561180, 7225319644, 7088065296, 6949737976, 6810373108,
  6669896297, 6528328743, 6385641656, 6241814212, 6096830501, 5950666250, 5803295982, 5654700799, 5504857067, 5353740287,
  5201326734, 5047584097, 4892508340, 4736044132, 4578159644, 4418821318, 4257993420, 4095637755, 3931714543, 3766180229,
  3598989388, 3430092681, 3259448662, 3086985467, 2912641298, 2736349126, 2558035429, 2377619518, 2195012968, 2010117217,
  1822826705, 1633010337, 1440527148, 1245215036, 1046884415, 845312764, 640228423, 431299614, 218105870, 0]

private def eVec130 : List Nat :=
[0, 10212507, 20383427, 30512440, 40599225, 50643470, 60644863, 70603095, 80517863, 90388865,
  100215803, 109998384, 119736317, 129429313, 139077089, 148679364, 158235862, 167746306, 177210428, 186627960,
  195998637, 205322200, 214598390, 223826954, 233007640, 242140203, 251224396, 260259980, 269246717, 278184372,
  287072714, 295911516, 304700552, 313439601, 322128445, 330766868, 339354659, 347891609, 356377512, 364812166,
  373195371, 381526930, 389806652, 398034345, 406209822, 414332900, 422403398, 430421137, 438385943, 446297644,
  454156070, 461961056, 469712439, 477410059, 485053759, 492643384, 500178783, 507659808, 515086312, 522458154,
  529775194, 537037293, 544244319, 551396140, 558492626, 565533652, 572519096, 579448835, 586322753, 593140735,
  599902668, 606608442, 613257950, 619851089, 626387756, 632867851, 639291279, 645657945, 651967758, 658220629,
  664416471, 670555200, 676636736, 682661000, 688627921, 694537431, 700389467, 706183969, 711920884, 717600160,
  723221751, 728785616, 734291716, 739740018, 745130490, 750463107, 755737847, 760954691, 766113624, 771214635,
  776257715, 781242862, 786170074, 791039354, 795850708, 800604146, 805299681, 809937329, 814517109, 819039043,
  823503157, 827909479, 832258040, 836548876, 840782023, 844957522, 849075414, 853135747, 857138568, 861083929,
  864971883, 868802486, 872575797, 876291877, 879950790, 883552603, 887097382, 890585201, 894016130, 897390247,
  900707627, 903968352, 907172502, 910320162, 913411418, 916446357, 919425070, 922347649, 925214187, 928024780,
  930779526, 933478524, 936121876, 938709683, 941242051, 943719087, 946140897, 948507591, 950819282, 953076080,
  955278101, 957425461, 959518275, 961556664, 963540746, 965470643, 967346479, 969168376, 970936461, 972650859,
  974311700, 975919110, 977473222, 978974166, 980422075, 981817082, 983159322, 984448931, 985686046, 986870803,
  988003343, 989083805, 990112330, 991089058, 992014134, 992887699, 993709898, 994480877, 995200781, 995869757,
  996487952, 997055514, 997572592, 998039336, 998455897, 998822424, 999139070, 999405986, 999623326, 999791244,
  999909892, 999979426, 1000000000, 999971771, 999894894, 999769525, 999595823, 999373945, 999104047, 998786290,
  998420831, 998007830, 997547446, 997039839, 996485170, 995883599, 995235286, 994540394, 993799083, 993011515,
  992177853, 991298258, 990373084, 989402681, 988387398, 987327579, 986223568, 985075703, 983884323, 982649762,
  981372353, 980052424, 978690304, 977286316, 975840782, 974354023, 972826355, 971258094, 969649550, 968001034,
  966312855, 964585315, 962818720, 961013368, 959169558, 957287586, 955367746, 953410328, 951415622, 949383915,
  947315490, 945210632, 943069619, 940892731, 938680242, 936432428, 934149559, 931831905, 929479734, 927093311,
  924672900, 922218762, 919731158, 917210343, 914656574, 912070103, 909451184, 906800065, 904116993, 901402216,
  898655976, 895878515, 893070075, 890230892, 887361205, 884461246, 881531249, 878571446, 875582065, 872563334,
  869515478, 866438723, 863333289, 860199399, 857037269, 853847119, 850629163, 847383615, 844110687, 840810591,
  837483534, 834129725, 830749370, 827342671, 823909833, 820451056, 816966540, 813456482, 809921080, 806360528,
  802775019, 799164746, 795529898, 791870666, 788187237, 784479796, 780748529, 776993619, 773215247, 769413594,
  765588840, 761741161, 757870735, 753977735, 750062337, 746124712, 742165031, 738183464, 734180179, 730155343,
  726109122, 722041681, 717953182, 713843788, 709713660, 705562956, 701391836, 697200455, 692988971, 688757538,
  684506309, 680235436, 675945071, 671635364, 667306463, 662958515, 658591668, 654206067, 649801857, 645379179,
  640938177, 636478991, 632001761, 627506626, 622993723, 618463190, 613915162, 609349774, 604767159, 600167449,
  595550777, 590934105, 586317433, 581700761, 577084089, 572467417, 567850745, 563234073, 558617401, 554000729,
  549384057, 544767385, 540150713, 535534041, 530917369, 526300697, 521684025, 517067353, 512450681, 507834009,
  503217337, 498600665, 493983993, 489367321, 484750649, 480133977, 475517305, 470900633, 466283961, 461667289,
  457050617, 452433945, 447817273, 443200601, 438583929, 433967257, 429350585, 424733913, 420117241, 415500569,
  410883897, 406267224, 401650551, 397033878, 392417205, 387800532, 383183859, 378567186, 373950513, 369333840,
  364717167, 360100494, 355483821, 350867148, 346250475, 341633802, 337017129, 332400456, 327783783, 323167110,
  318550437, 313933764, 309317091, 304700418, 300083745, 295467072, 290850399, 286233726, 281617053, 277000380,
  272383707, 267767034, 263150361, 258533688, 253917015, 249300342, 244683669, 240066996, 235450323, 230833650,
  226216977, 221600304, 216983631, 212366958, 207750285, 203133612, 198516939, 193900266, 189283593, 184666920,
  180050247, 175433574, 170816901, 166200228, 161583555, 156966882, 152350209, 147733536, 143116863, 138500190,
  133883517, 129266844, 124650171, 120033498, 115416825, 110800152, 106183479, 101566806, 96950133, 92333460,
  87716787, 83100114, 78483441, 73866768, 69250095, 64633422, 60016749, 55400076, 50783403, 46166730,
  41550057, 36933384, 32316711, 27700038, 23083365, 18466692, 13850019, 9233346, 4616673, 0]

private def u130 : List Nat :=
[0, 169573344, 338426808, 506560409, 673974164, 840668092, 1006642215, 1171896553, 1336431130, 1500245971,
  1663341101, 1825716548, 1987372341, 2148308507, 2308525078, 2468022085, 2626799561, 2784857540, 2942196057, 3098815145,
  3254714841, 3409895182, 3564356206, 3718097951, 3871120455, 4023423759, 4175007900, 4325872918, 4476018854, 4625445747,
  4774153637, 4922142565, 5069412568, 5215963687, 5361795961, 5506909428, 5651304126, 5794980093, 5937937365, 6080175975,
  6221695959, 6362497350, 6502580179, 6641944476, 6780590270, 6918517587, 7055726451, 7192216885, 7327988909, 7463042541,
  7597377796, 7730994686, 7863893220, 7996073405, 8127535242, 8258278731, 8388303866, 8517610639, 8646199037, 8774069042,
  8901220632, 9027653777, 9153368445, 9278364598, 9402642191, 9526201172, 9649041484, 9771163062, 9892565834, 10013249721,
  10133214632, 10252460472, 10370987134, 10488794502, 10605882450, 10722250841, 10837899526, 10952828344, 11067037121, 11180525666,
  11293293776, 11405341231, 11516667792, 11627273240, 11737157372, 11846320004, 11954760967, 12062480110, 12169477294, 12275752404,
  12381305335, 12486135996, 12590244311, 12693630218, 12796293668, 12898234626, 12999453070, 13099948990, 13199722389, 13298773278,
  13397101684, 13494707642, 13591591200, 13687752414, 13783191350, 13877908085, 13971902703, 14065175298, 14157725972, 14249554835,
  14340662004, 14431047605, 14520711768, 14609654633, 14697876344, 14785377051, 14872156910, 14958216083, 15043554735, 15128173036,
  15212071160, 15295249285, 15377707593, 15459446273, 15540465528, 15620765562, 15700346577, 15779208780, 15857352377, 15934777574,
  16011484578, 16087473593, 16162744829, 16237298494, 16311134794, 16384253932, 16456656110, 16528341524, 16599310370, 16669562839,
  16739099118, 16807919390, 16876023833, 16943412621, 17010085923, 17076043899, 17141286707, 17205814496, 17269627412, 17332725594,
  17395109173, 17456778272, 17517733004, 17577973473, 17637499775, 17696311995, 17754410207, 17811794473, 17868464845, 17924421364,
  17979664057, 18034192938, 18088008007, 18141109253, 18193496651, 18245170157, 18296129714, 18346375248, 18395906666, 18444723861,
  18492826704, 18540215051, 18586888735, 18632847570, 18678091350, 18722619845, 18766432803, 18809529949, 18851910983, 18893575579,
  18934523385, 18974754022, 19014267081, 19053062124, 19091138684, 19128496260, 19165134319, 19201052291, 19236249570, 19270725511,
  19304479429, 19337510598, 19369818247, 19401401558, 19432259666, 19462391654, 19491796552, 19520473330, 19548420900, 19575638108,
  19602123731, 19627876473, 19652894960, 19677177733, 19700723240, 19723529830, 19745595743, 19766919096, 19787497873, 19807329904,
  19826412846, 19844744143, 19862325918, 19879160339, 19895249454, 19910595150, 19925199359, 19939063977, 19952191583, 19964583396,
  19976241241, 19987166908, 19997362150, 20006828680, 20015568177, 20023582280, 20030872592, 20037440633, 20043287930, 20048415974,
  20052826218, 20056520076, 20059498925, 20061764055, 20063316768, 20064158326, 20064289954, 20063712837, 20062428072, 20060436767,
  20057739991, 20054338774, 20050234106, 20045426937, 20039918179, 20033708702, 20026799283, 20019190711, 20010883734, 20001879060,
  19992177355, 19981779243, 19970685981, 19958899342, 19946419690, 19933247461, 19919382932, 19904826335, 19889577975, 19873637993,
  19857006484, 19839684228, 19821671221, 19802967411, 19783572698, 19763486934, 19742709920, 19721241410, 19699081237, 19676229050,
  19652684445, 19628446967, 19603516243, 19577891707, 19551572738, 19524558800, 19496849156, 19468443452, 19439340976, 19409540805,
  19379041954, 19347843373, 19315943948, 19283342658, 19250038254, 19216029414, 19181314750, 19145892798, 19109762192, 19072921316,
  19035368474, 18997101890, 18958119970, 18918420906, 18878002402, 18836862492, 18794999021, 18752409565, 18709091917, 18665043426,
  18620261732, 18574743921, 18528487266, 18481488839, 18433745573, 18385254304, 18336011704, 18286014276, 18235258404, 18183740317,
  18131456087, 18078401631, 18024572651, 17969964849, 17914573536, 17858393813, 17801420564, 17743648433, 17685071813, 17625684835,
  17565481339, 17504454863, 17442598616, 17379905540, 17316368079, 17251978258, 17186727650, 17120607326, 17053607805, 16985718998,
  16916930139, 16847229729, 16776605350, 16705043595, 16632529914, 16559048411, 16484581599, 16409110037, 16332611881, 16255062220,
  16176431357, 16097324846, 16017750608, 15937695266, 15857139835, 15776092256, 15694549648, 15612602707, 15530077132, 15447053210,
  15363527928, 15279498234, 15194961032, 15109913185, 15024351510, 14938272781, 14851667824, 14764539226, 14676883618, 14588697584,
  14499977656, 14410720315, 14320915798, 14230566678, 14139669274, 14048219860, 13956214627, 13863643254, 13770508299, 13676805800,
  13582531701, 13487681893, 13392252200, 13296238380, 13199636116, 13102434095, 13004634789, 12906233660, 12807226089, 12707607376,
  12607372739, 12506605086, 12405372794, 12303494525, 12200979891, 12097808613, 11993975190, 11889489410, 11784330185, 11678491722,
  11572063137, 11464943238, 11357125844, 11248604678, 11139373304, 11029425166, 10918753587, 10807368864, 10695246834, 10582380376,
  10468762174, 10354402783, 10239276522, 10123375602, 10006710731, 9889254971, 9771057514, 9652071503, 9532268681, 9411640043,
  9290176311, 9167867989, 9044726187, 8920719994, 8795839128, 8670073049, 8543410876, 8415863921, 8287398170, 8158001765,
  8027662520, 7896402176, 7764191583, 7630965358, 7496764049, 7361561184, 7225319648, 7088065300, 6949737980, 6810373112,
  6669896301, 6528328746, 6385641659, 6241814215, 6096830504, 5950666253, 5803295985, 5654700802, 5504857070, 5353740290,
  5201326737, 5047584100, 4892508343, 4736044135, 4578159646, 4418821320, 4257993422, 4095637757, 3931714545, 3766180231,
  3598989390, 3430092683, 3259448664, 3086985469, 2912641300, 2736349128, 2558035431, 2377619519, 2195012969, 2010117218,
  1822826706, 1633010338, 1440527149, 1245215037, 1046884416, 845312765, 640228424, 431299615, 218105871, 0]

private def c171_out : List Nat :=
[0, 143900178, 287187924, 429863278, 571926283, 713376986, 854215438, 994441695, 1134055814, 1273057856,
  1411447885, 1549225967, 1686392172, 1822946571, 1958889239, 2094220253, 2228939691, 2363047634, 2496544166, 2629429370,
  2761703333, 2893366143, 3024417889, 3154858660, 3284688548, 3413907646, 3542516046, 3670513841, 3797901125, 3924677993,
  4050844539, 4176400857, 4301347042, 4425683188, 4549409389, 4672525738, 4795032328, 4916929250, 5038216594, 5158894450,
  5278962907, 5398422054, 5517271984, 5635512789, 5753144558, 5870167378, 5986581333, 6102386504, 6217582968, 6332170801,
  6446150077, 6559520867, 6672283238, 6784437252, 6895982968, 7006920440, 7117249718, 7226970847, 7336083868, 7444588816,
  7552485721, 7659774607, 7766455495, 7872528397, 7977993321, 8082850269, 8187099237, 8290740216, 8393773190, 8496198135,
  8598015019, 8699223804, 8799824444, 8899816884, 8999201061, 9097976903, 9196144330, 9293703252, 9390653570, 9486995176,
  9582727951, 9677851766, 9772366483, 9866271950, 9959568007, 10052254480, 10144331183, 10235797919, 10326654476, 10416900632,
  10506536148, 10595560773, 10683974241, 10771776271, 10858966566, 10945544814, 11031510686, 11116863835, 11201603897, 11285730490,
  11369243212, 11452141642, 11534425339, 11616093841, 11697146663, 11777583297, 11857403212, 11936605851, 12015190631, 12093156942,
  12170504146, 12247231575, 12323338529, 12398824277, 12473688051, 12547929049, 12621546429, 12694539308, 12766906761, 12838647815,
  12909761448, 12980246586, 13050102097, 13119326787, 13187919393, 13255878578, 13323202923, 13389890913, 13455940927, 13521351213,
  13586123255, 13650258518, 13713758447, 13776624830, 13838859603, 13900464139, 13961439791, 14021787871, 14081509695, 14140606562,
  14199079752, 14256930527, 14314160103, 14370769705, 14426760539, 14482133791, 14536890630, 14591032179, 14644559517, 14697473756,
  14749776044, 14801467402, 14852548804, 14903021316, 14952885958, 15002143757, 15050795863, 15098843208, 15146286679, 15193127170,
  15239365615, 15285002870, 15330039773, 15374477141, 15418315773, 15461556449, 15504199958, 15546247070, 15587698506, 15628554966,
  15668817162, 15708485786, 15747561571, 15786045169, 15823937117, 15861237994, 15897948360, 15934069302, 15969600881, 16004543627,
  16038898049, 16072664636, 16105843856, 16138436155, 16170441958, 16201861670, 16232695638, 16262944223, 16292607764, 16321686579,
  16350180962, 16378091186, 16405417465, 16432160027, 16458319077, 16483894796, 16508887343, 16533296815, 16557123323, 16580366956,
  16603027776, 16625105823, 16646601111, 16667513629, 16687843342, 16707590148, 16726753960, 16745334665, 16763332124, 16780746172,
  16797576615, 16813823746, 16829488256, 16844569772, 16859067979, 16872982446, 16886312710, 16899058370, 16911218904, 16922793758,
  16933782903, 16944185718, 16954001550, 16963229712, 16971869485, 16979920114, 16987380811, 16994250852, 17000529376, 17006215485,
  17011308244, 17015806784, 17019710092, 17023017115, 17025726869, 17027838218, 17029350319, 17030262062, 17030572177, 17030279349,
  17029382215, 17027879367, 17025769468, 17023051009, 17019722429, 17015782115, 17011228399, 17006059690, 17000274206, 16993870106,
  16986845490, 16979198594, 16970927496, 16962029901, 16952503765, 16942346901, 16931556917, 16920131588, 16908068348, 16895364854,
  16882018341, 16868026185, 16853385607, 16838093725, 16822147578, 16805544081, 16788280018, 16770352082, 16751756845, 16732490757,
  16712550149, 16691931185, 16670630027, 16648642535, 16625964407, 16602591171, 16578518169, 16553740549, 16528253253, 16502050997,
  16475128263, 16447479275, 16419098048, 16389978211, 16360113067, 16329495567, 16298118270, 16265973307, 16233052335, 16199346483,
  16164846310, 16129541663, 16093421620, 16056474370, 16018687056, 15980045587, 15940534353, 15900135875, 15858830274, 15816593627,
  15773970910, 15730960393, 15687560334, 15643830573, 15599798356, 15555369262, 15510541488, 15465308945, 15419674058, 15373634968,
  15327189795, 15280336638, 15233069190, 15185389902, 15137296814, 15088787943, 15039861288, 14990510304, 14940728360, 14890522500,
  14839899849, 14788839797, 14737335485, 14685403461, 14633036832, 14580238138, 14527029069, 14473373849, 14419265334, 14364706015,
  14309703321, 14254245046, 14198328760, 14141951994, 14085112271, 14027807072, 13970038950, 13911805357, 13853098539, 13793915840,
  13734259848, 13674127874, 13613527838, 13552446359, 13490864449, 13428790048, 13366220272, 13303245813, 13239692368, 13175640220,
  13111086355, 13046027716, 12980461206, 12914383683, 12847791962, 12780682813, 12713047059, 12644887283, 12576200114, 12506982131,
  12437229864, 12366939789, 12296102141, 12224719488, 12152788145, 12080304383, 12007264390, 11933657839, 11859487286, 11784748762,
  11709438208, 11633551511, 11557084491, 11480032901, 11402392419, 11324151727, 11245313293, 11165872574, 11085824946, 11005165704,
  10923890062, 10842080920, 10759806650, 10676885909, 10593328303, 10509113548, 10424236137, 10338705851, 10252501596, 10165617572,
  10078142889, 9989976348, 9901111761, 9811542844, 9721263154, 9630266126, 9538545076, 9446110293, 9352937607, 9259019888,
  9164349811, 9068937922, 8972758531, 8875803839, 8778084545, 8679573701, 8580320489, 8480278040, 8379418087, 8277731614,
  8175209331, 8071841729, 7967639907, 7862572939, 7756630531, 7649802128, 7542076836, 7433465951, 7323935443, 7213473440,
  7102067737, 6989740058, 6876461234, 6762165864, 6646894476, 6530620576, 6413307029, 6294979670, 6175578316, 6055138366,
  5933585398, 5810940586, 5687175109, 5562268114, 5436203659, 5308957436, 5180503932, 5050824211, 4919894598, 4787690550,
  4654188296, 4519355477, 4383188003, 4245630486, 4106651036, 3966216029, 3824289659, 3680833654, 3535808149, 3389169496,
  3240872167, 3090866710, 2939111553, 2785534693, 2630074172, 2472662783, 2313226800, 2151685297, 1987949573, 1821920742,
  1653492852, 1482534331, 1308903618, 1132437842, 952946395, 770205323, 583940818, 393817519, 199407798, 0]

private def c172_m0 : List Nat :=
[0, 140246123, 279899485, 418960190, 557428344, 695304059, 832587445, 969278614, 1105377681, 1240884762,
  1375799973, 1510123434, 1643855264, 1776995585, 1909544518, 2041502187, 2172868714, 2303644224, 2433828841, 2563422690,
  2692425896, 2820838584, 2948660879, 3075892905, 3202534788, 3328586651, 3454048617, 3578920809, 3703203348, 3826896356,
  3949999952, 4072514255, 4194439382, 4315775448, 4436522567, 4556680852, 4676250412, 4795231355, 4913623787, 5031427815,
  5148643548, 5265271092, 5381310551, 5496762024, 5611625608, 5725901395, 5839589474, 5952689930, 6065202847, 6177128303,
  6288466373, 6399217126, 6509380628, 6618956937, 6727946108, 6836348190, 6944163227, 7051391256, 7158032309, 7264086412,
  7369553585, 7474433842, 7578727189, 7682433626, 7785553147, 7888085741, 7990031388, 8091390060, 8192161722, 8292346330,
  8391943831, 8490954166, 8589377264, 8687213047, 8784461426, 8881122303, 8977195571, 9072681111, 9167578795, 9261888485,
  9355610031, 9448743272, 9541288034, 9633244132, 9724611368, 9815389531, 9905578397, 9995177730, 10084187277, 10172606773,
  10260435937, 10347674473, 10434322069, 10520378397, 10605843112, 10690715851, 10774996234, 10858683861, 10941778314, 11024279154,
  11106185922, 11187498139, 11268215301, 11348336883, 11427862335, 11506791082, 11585122523, 11662856028, 11739990941, 11816526574,
  11892462209, 11967797095, 12042530446, 12116661440, 12190189217, 12263112874, 12335431467, 12407144005, 12478249447, 12548746701,
  12618634616, 12687911981, 12756577515, 12824629865, 12892067594, 12958889173, 13025092965, 13090677206, 13155643262, 13219992484,
  13283726203, 13346845732, 13409352726, 13471248987, 13532535759, 13593214267, 13653285695, 13712751233, 13771612053, 13829869310,
  13887524142, 13944577642, 14001030912, 14056885036, 14112141079, 14166800091, 14220863075, 14274330990, 14327204832, 14379485632,
  14431174295, 14482271680, 14532778738, 14582696375, 14632025505, 14680767164, 14728922174, 14776491310, 14823475357, 14869875140,
  14915691406, 14960924885, 15005576288, 15049646308, 15093135619, 15136044905, 15178374832, 15220126018, 15261299060, 15301894568,
  15341913133, 15381355388, 15420221884, 15458513059, 15496229394, 15533371352, 15569939919, 15605935063, 15641357218, 15676206799,
  15710484199, 15744189793, 15777323934, 15809886955, 15841879168, 15873300830, 15904152211, 15934433561, 15964145108, 15993287059,
  16021859598, 16049862852, 16077296962, 16104162048, 16130458206, 16156185509, 16181343971, 16205933620, 16229954461, 16253406476,
  16276289622, 16298603832, 16320349015, 16341525056, 16362131774, 16382169004, 16401636555, 16420534211, 16438861729, 16456618840,
  16473805759, 16490423097, 16506470407, 16521947300, 16536853272, 16551187789, 16564950378, 16578140446, 16590757369, 16602801046,
  16614270787, 16625165870, 16635485541, 16645229014, 16654395468, 16662984048, 16670993964, 16678424290, 16685274065, 16691542290,
  16697228033, 16702330218, 16706847730, 16710779524, 16714124403, 16716881462, 16719049531, 16720627282, 16721613341, 16722006288,
  16721804658, 16721007057, 16719611920, 16717617632, 16715022524, 16711824876, 16708023041, 16703615186, 16698599419, 16692973787,
  16686736476, 16679885512, 16672418552, 16664333504, 16655628132, 16646299999, 16636346831, 16625766018, 16614555170, 16602711480,
  16590232279, 16577114746, 16563355955, 16548952906, 16533902473, 16518201402, 16501846345, 16484833839, 16467160296, 16448822012,
  16429815115, 16410135733, 16389779695, 16368742667, 16347020146, 16324607447, 16301499690, 16277691790, 16253178439, 16227954095,
  16202012961, 16175349031, 16147955917, 16119826906, 16090954935, 16061332552, 16030951879, 15999804568, 15967881743, 15935173965,
  15901671086, 15867362191, 15832235484, 15796278129, 15759476061, 15721813707, 15683273634, 15643836023, 15603477034, 15562733681,
  15521604258, 15480087034, 15438180269, 15395943802, 15353404879, 15310469079, 15267134599, 15223395350, 15179253757, 15134707961,
  15089756082, 15044396219, 14998622065, 14952436071, 14905836276, 14858820699, 14811387338, 14763529647, 14715240997, 14666528430,
  14617399073, 14567832315, 14517821297, 14467382566, 14416509231, 14365203831, 14313488056, 14261326129, 14208710907, 14155644882,
  14102135481, 14048170499, 13993747507, 13938864035, 13883517606, 13827705700, 13771430872, 13714690572, 13657477047, 13599787642,
  13541624943, 13482986263, 13423879521, 13364291336, 13304202720, 13243621613, 13182545130, 13121063965, 13059003814, 12996444960,
  12933384388, 12869819043, 12805745826, 12741161596, 12676063169, 12610447314, 12544304854, 12477638372, 12410444497, 12342719808,
  12274460835, 12205664054, 12136319700, 12066430341, 11995992292, 11925001824, 11853455124, 11781341867, 11708664608, 11635419378,
  11561602118, 11487208715, 11412234989, 11336676692, 11260529504, 11183782106, 11106436966, 11028489541, 10949935207, 10870769259,
  10790986910, 10710671062, 10629890086, 10548462639, 10466398327, 10383676866, 10300292749, 10216255757, 10131544796, 10046154066,
  9960172677, 9873499429, 9786128135, 9698052512, 9609266115, 9519762381, 9429534625, 9338593136, 9246913744, 9154489319,
  9061312536, 8967393940, 8872707843, 8777246445, 8681020445, 8584002895, 8486242977, 8387693822, 8288327163, 8188133984,
  8087104995, 7985230687, 7882522158, 7778948484, 7674499370, 7569164261, 7462932263, 7355814672, 7247777458, 7138808749,
  7028896340, 6918061954, 6806276424, 6693474347, 6579696253, 6464915647, 6349095393, 6232261328, 6114353268, 5995406612,
  5875346938, 5754195420, 5631923237, 5508509536, 5383938375, 5258185446, 5131225235, 5003038808, 4873602489, 4742891735,
  4610882775, 4477543250, 4342869070, 4206804847, 4069318691, 3930376978, 3789943902, 3647981191, 3504448980, 3359303621,
  3212499585, 3063987422, 2913725559, 2761641992, 2607674765, 2451756670, 2293813981, 2133765772, 1971523342, 1806987805,
  1640053209, 1470587982, 1298450563, 1123478081, 945479928, 764232150, 579460938, 390830932, 197914504, 0]

private def c172_out : List Nat :=
[0, 140245876, 279898992, 418959453, 557427364, 695302837, 832585982, 969276912, 1105375742, 1240882587,
  1375797564, 1510120792, 1643852391, 1776992482, 1909541186, 2041498627, 2172864928, 2303640213, 2433824607, 2563418234,
  2692421219, 2820833688, 2948655765, 3075887575, 3202529243, 3328580892, 3454042646, 3578914627, 3703196958, 3826889759,
  3949993149, 4072507247, 4194432171, 4315768036, 4436514955, 4556673041, 4676242404, 4795223151, 4913615389, 5031419224,
  5148634766, 5265262121, 5381301392, 5496752679, 5611616078, 5725891681, 5839579578, 5952679853, 6065192590, 6177117868,
  6288455761, 6399206339, 6509369667, 6618945804, 6727934804, 6836336717, 6944151586, 7051379449, 7158020338, 7264074278,
  7369541290, 7474421386, 7578714574, 7682420853, 7785540219, 7888072659, 7990018153, 8091376674, 8192148186, 8292332645,
  8391930000, 8490940189, 8589363143, 8687198783, 8784447021, 8881107759, 8977180889, 9072666293, 9167563843, 9261873400,
  9355594814, 9448727924, 9541272557, 9633228528, 9724595638, 9815373677, 9905562421, 9995161632, 10084171060, 10172590438,
  10260419485, 10347657906, 10434305388, 10520361604, 10605826208, 10690698838, 10774979113, 10858666633, 10941760981, 11024261717,
  11106168383, 11187480499, 11268197562, 11348319047, 11427844403, 11506773055, 11585104402, 11662837815, 11739972637, 11816508181,
  11892443728, 11967778528, 12042511795, 12116642706, 12190170401, 12263093978, 12335412492, 12407124952, 12478230318, 12548727497,
  12618615339, 12687892632, 12756558096, 12824610377, 12892048039, 12958869552, 13025073280, 13090657457, 13155623452, 13219972613,
  13283706273, 13346825745, 13409332683, 13471228889, 13532515607, 13593194063, 13653265440, 13712730928, 13771591700, 13829848911,
  13887503697, 13944557153, 14001010380, 14056864462, 14112120465, 14166779437, 14220842383, 14274310262, 14327184069, 14379464835,
  14431153465, 14482250818, 14532757846, 14582675453, 14632004555, 14680746187, 14728901171, 14776470282, 14823454306, 14869854066,
  14915670311, 14960903770, 15005555155, 15049625157, 15093114451, 15136023722, 15178353635, 15220104808, 15261277838, 15301873336,
  15341891891, 15381334137, 15420200625, 15458491793, 15496208123, 15533350077, 15569918641, 15605913783, 15641335937, 15676185517,
  15710462918, 15744168514, 15777302658, 15809865683, 15841857901, 15873279569, 15904130957, 15934412315, 15964123871, 15993265832,
  16021838382, 16049841648, 16077275772, 16104140872, 16130437045, 16156164364, 16181322843, 16205912510, 16229933370, 16253385404,
  16276268570, 16298582801, 16320328006, 16341504070, 16362110812, 16382148067, 16401615644, 16420513327, 16438840873, 16456598013,
  16473784962, 16490402330, 16506449671, 16521926596, 16536832601, 16551167152, 16564929776, 16578119879, 16590736839, 16602780553,
  16614250332, 16625145454, 16635465165, 16645208678, 16654375173, 16662963795, 16670973754, 16678404124, 16685253944, 16691522214,
  16697208003, 16702310235, 16706827795, 16710759637, 16714104565, 16716861674, 16719029794, 16720607596, 16721593707, 16721986707,
  16721785130, 16720987583, 16719592501, 16717598268, 16715003217, 16711805626, 16708003849, 16703596053, 16698580345, 16692954773,
  16686717522, 16679866619, 16672399721, 16664314736, 16655609428, 16646281359, 16636328256, 16625747508, 16614536726, 16602693102,
  16590213968, 16577096503, 16563337781, 16548934801, 16533884438, 16518183437, 16501828452, 16484816018, 16467142547, 16448804336,
  16429797513, 16410118206, 16389762243, 16368725291, 16347002846, 16324590224, 16301482544, 16277674722, 16253161449, 16227937184,
  16201996130, 16175332281, 16147939248, 16119810319, 16090938430, 16061316130, 16030935540, 15999788312, 15967865571, 15935157878,
  15901655084, 15867346275, 15832219654, 15796262386, 15759460406, 15721798140, 15683258155, 15643820633, 15603461734, 15562718470,
  15521589137, 15480072003, 15438165328, 15395928951, 15353390118, 15310454407, 15267120016, 15223380857, 15179239354, 15134693648,
  15089741858, 15044382085, 14998608020, 14952422115, 14905822410, 14858806922, 14811373650, 14763516049, 14715227488, 14666515011,
  14617385744, 14567819075, 14517808147, 14467369506, 14416496261, 14365190950, 14313475264, 14261313427, 14208698295, 14155632360,
  14102123049, 14048158157, 13993735254, 13938851872, 13883505533, 13827693717, 13771418978, 13714678768, 13657465333, 13599776017,
  13541613408, 13482974817, 13423868165, 13364280069, 13304191543, 13243610525, 13182534132, 13121053056, 13058992994, 12996434230,
  12933373748, 12869808492, 12805735365, 12741151225, 12676052887, 12610437122, 12544294751, 12477628359, 12410434573, 12342709974,
  12274451090, 12205654398, 12136310133, 12066420863, 11995982903, 11924992524, 11853445914, 11781332746, 11708655576, 11635410436,
  11561593265, 11487199951, 11412226314, 11336668107, 11260521009, 11183773700, 11106428650, 11028481315, 10949927071, 10870761213,
  10790978954, 10710663195, 10629882309, 10548454951, 10466390729, 10383669357, 10300285329, 10216248426, 10131537554, 10046146913,
  9960165613, 9873492455, 9786121251, 9698045718, 9609259411, 9519755767, 9429528100, 9338586701, 9246907398, 9154483062,
  9061306368, 8967387862, 8872701855, 8777240547, 8681014636, 8583997175, 8486237347, 8387688281, 8288321712, 8188128622,
  8087099722, 7985225504, 7882517065, 7778943480, 7674494455, 7569159436, 7462927527, 7355810025, 7247772900, 7138804280,
  7028891960, 6918057664, 6806272223, 6693470236, 6579692231, 6464911715, 6349091551, 6232257576, 6114349605, 5995403038,
  5875343454, 5754192025, 5631919932, 5508506320, 5383935248, 5258182408, 5131222287, 5003035949, 4873599719, 4742889054,
  4610880184, 4477540748, 4342866657, 4206802523, 4069316456, 3930374832, 3789941845, 3647979223, 3504447101, 3359301831,
  3212497885, 3063985811, 2913724038, 2761640561, 2607673423, 2451755418, 2293812818, 2133764699, 1971522359, 1806986911,
  1640052404, 1470587267, 1298449937, 1123477544, 945479480, 764231791, 579460669, 390830753, 197914415, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 469 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 339 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 87521340 88199800 1000000 tailC_130_1024 339 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 208810481921 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    208810481921 * 678460 ^ 60 ≤ 17 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 17 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 469, (runPrimalTours 469 130 1024 60 (gsInitList180 469)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 469) (b := 130) (epsP := 1024) (s_sub_b := 339) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 87521340) (bp := 88199800) (p := 678460) (q := 1000000)
    (D := 1000000000) (A := 208810481921) (B := 17) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 469 171 44000 4 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 298) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 469 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 297) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 469 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 297) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 469 172 44000 22 c171_out = c172_out := by
  have ha0 : runPrimalTours 469 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 469 172 44000 22 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 469 172 44000 t c171_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 469 172 44000 14 8 c171_out).trans
        ((congrArg (runPrimalTours 469 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 469 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 469 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 140245875 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 469 W14_D_FIN W14_EPS_172 (runCone 469 w14OuterCone c172_out) = 140245875 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 140245875 D24 (653432 * 653432) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 469 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 469 469 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 469 469 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 469, (gsSchedUQ24_180 469 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 469 w14OuterStages = (runPrimalTours 469 172 W14_EPS_172 22 (runPrimalTours 469 171 W14_EPS_172 4 (runPrimalTours 469 130 W14_EPS_PRE 60 (gsInitList180 469)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 469 w14OuterStages = (runPrimalTours 469 172 44000 22 (runPrimalTours 469 171 44000 4 (runPrimalTours 469 130 1024 60 (gsInitList180 469)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 469, (runPrimalTours 469 171 44000 4 (runPrimalTours 469 130 1024 60 (gsInitList180 469))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 469 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 469) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 469) (le_refl 469)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 469) (le_refl 469)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 140245875 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 469 W14_D_FIN W14_EPS_172
            (runCone 469 w14OuterCone (gsSchedUQ24_180 469 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 469 W14_D_FIN W14_EPS_172 (runCone 469 w14OuterCone c172_out) := hmono_n
      _ = 140245875 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((140245875 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((653432 * 653432 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
