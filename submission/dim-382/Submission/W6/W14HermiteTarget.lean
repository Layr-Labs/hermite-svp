import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 382` Hermite Multiplier (`gamma = 30953591 / 1000000 = 30.953591`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x15` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `115174772` (`gamma_exact = 30.953178 <= 30.953591`).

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
def W14_GAMMA_NUM : Nat := 30953591
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 15 W14_EPS_172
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
[0, 962363328, 1919674880, 2871934656, 3819142656, 4761298880, 5698403328, 6630456000, 7557456896, 8479406016,
  9396303360, 10308148928, 11214942720, 12116684736, 13013374976, 13905013440, 14791600128, 15673135040, 16549618176, 17421049536,
  18287429120, 19148756928, 20005032960, 20856257216, 21702429696, 22543550400, 23379619328, 24210636480, 25036601856, 25857515456,
  26673377280, 27484187328, 28289945600, 29090652096, 29886306816, 30676909760, 31462460928, 32242960320, 33018407936, 33788803776,
  34554147840, 35314440128, 36069680640, 36819869376, 37565006336, 38305091520, 39040124928, 39770106560, 40495036416, 41214914496,
  41929740800, 42639515328, 43344238080, 44043909056, 44738528256, 45428095680, 46112611328, 46792075200, 47466487296, 48135847616,
  48800156160, 49459412928, 50113617920, 50762771136, 51406872576, 52045922240, 52679920128, 53308866240, 53932760576, 54551603136,
  55165393920, 55774132928, 56377820160, 56976455616, 57570039296, 58158571200, 58742051328, 59320479680, 59893856256, 60462181056,
  61025454080, 61583675328, 62136844800, 62684962496, 63228028416, 63766042560, 64299004928, 64826915520, 65349774336, 65867581376,
  66380336640, 66888040128, 67390691840, 67888291776, 68380839936, 68868336320, 69350780928, 69828173760, 70300514816, 70767804096,
  71230041600, 71687227328, 72139361280, 72586443456, 73028473856, 73465452480, 73897379328, 74324254400, 74746077696, 75162849216,
  75574568960, 75981236928, 76382853120, 76779417536, 77170930176, 77557391040, 77938800128, 78315157440, 78686462976, 79052716736,
  79413918720, 79770068928, 80121167360, 80467214016, 80808208896, 81144152000, 81475043328, 81800882880, 82121670656, 82437406656,
  82748090880, 83053723328, 83354304000, 83649832896, 83940310016, 84225735360, 84506108928, 84781430720, 85051700736, 85316918976,
  85577085440, 85832200128, 86082263040, 86327274176, 86567233536, 86802141120, 87031996928, 87256800960, 87476553216, 87691253696,
  87900902400, 88105499328, 88305044480, 88499537856, 88688979456, 88873369280, 89052707328, 89226993600, 89396228096, 89560410816,
  89719541760, 89873620928, 90022648320, 90166623936, 90305547776, 90439419840, 90568240128, 90692008640, 90810725376, 90924390336,
  91033003520, 91136564928, 91235074560, 91328532416, 91416938496, 91500292800, 91578595328, 91651846080, 91720045056, 91783192256,
  91841287680, 91894331328, 91942323200, 91985263296, 92023151616, 92055988160, 92083772928, 92106505920, 92124187136, 92136816576,
  92144394240, 92146920128, 92144394240, 92136816576, 92124187136, 92106505920, 92083772928, 92055988160, 92023151616, 91985263296,
  91942323200, 91894331328, 91841287680, 91783192256, 91720045056, 91651846080, 91578595328, 91500292800, 91416938496, 91328532416,
  91235074560, 91136564928, 91033003520, 90924390336, 90810725376, 90692008640, 90568240128, 90439419840, 90305547776, 90166623936,
  90022648320, 89873620928, 89719541760, 89560410816, 89396228096, 89226993600, 89052707328, 88873369280, 88688979456, 88499537856,
  88305044480, 88105499328, 87900902400, 87691253696, 87476553216, 87256800960, 87031996928, 86802141120, 86567233536, 86327274176,
  86082263040, 85832200128, 85577085440, 85316918976, 85051700736, 84781430720, 84506108928, 84225735360, 83940310016, 83649832896,
  83354304000, 83053723328, 82748090880, 82437406656, 82121670656, 81800882880, 81475043328, 81144152000, 80808208896, 80467214016,
  80121167360, 79770068928, 79413918720, 79052716736, 78686462976, 78315157440, 77938800128, 77557391040, 77170930176, 76779417536,
  76382853120, 75981236928, 75574568960, 75162849216, 74746077696, 74324254400, 73897379328, 73465452480, 73028473856, 72586443456,
  72139361280, 71687227328, 71230041600, 70767804096, 70300514816, 69828173760, 69350780928, 68868336320, 68380839936, 67888291776,
  67390691840, 66888040128, 66380336640, 65867581376, 65349774336, 64826915520, 64299004928, 63766042560, 63228028416, 62684962496,
  62136844800, 61583675328, 61025454080, 60462181056, 59893856256, 59320479680, 58742051328, 58158571200, 57570039296, 56976455616,
  56377820160, 55774132928, 55165393920, 54551603136, 53932760576, 53308866240, 52679920128, 52045922240, 51406872576, 50762771136,
  50113617920, 49459412928, 48800156160, 48135847616, 47466487296, 46792075200, 46112611328, 45428095680, 44738528256, 44043909056,
  43344238080, 42639515328, 41929740800, 41214914496, 40495036416, 39770106560, 39040124928, 38305091520, 37565006336, 36819869376,
  36069680640, 35314440128, 34554147840, 33788803776, 33018407936, 32242960320, 31462460928, 30676909760, 29886306816, 29090652096,
  28289945600, 27484187328, 26673377280, 25857515456, 25036601856, 24210636480, 23379619328, 22543550400, 21702429696, 20856257216,
  20005032960, 19148756928, 18287429120, 17421049536, 16549618176, 15673135040, 14791600128, 13905013440, 13013374976, 12116684736,
  11214942720, 10308148928, 9396303360, 8479406016, 7557456896, 6630456000, 5698403328, 4761298880, 3819142656, 2871934656,
  1919674880, 962363328, 0]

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
[0, 138574357, 276426640, 413556744, 549964578, 685650066, 820613146, 954853769, 1088371900, 1221167517,
  1353240610, 1484591181, 1615219243, 1745124822, 1874307954, 2002768685, 2130507072, 2257523181, 2383817089, 2509388880,
  2634238648, 2758366495, 2881772531, 3004456873, 3126419646, 3247660982, 3368181020, 3487979904, 3607057784, 3725414816,
  3843051162, 3959966987, 4076162461, 4191637758, 4306393056, 4420428537, 4533744391, 4646340819, 4758218025, 4869376213,
  4979815589, 5089536359, 5198538730, 5306822907, 5414389095, 5521237504, 5627368342, 5732781815, 5837478126, 5941457477,
  6044720065, 6147266084, 6249095726, 6350209178, 6450606623, 6550288239, 6649254200, 6747504674, 6845039823, 6941859804,
  7037964766, 7133354855, 7228030210, 7321990962, 7415237234, 7507769139, 7599586781, 7690690256, 7781079649, 7870755034,
  7959716473, 8047964018, 8135497710, 8222317576, 8308423630, 8393815872, 8478494291, 8562458862, 8645709541, 8728246271,
  8810068978, 8891177569, 8971571937, 9051251953, 9130217473, 9208468330, 9286004338, 9362825291, 9438930959, 9514321090,
  9588995409, 9662953616, 9736195385, 9808720364, 9880528174, 9951618406, 10021990622, 10091644355, 10160579104, 10228794336,
  10296289481, 10363063933, 10429117047, 10494448138, 10559056480, 10622941302, 10686101786, 10748537067, 10810246228, 10871228299,
  10931482250, 10991006993, 11049801374, 11107864170, 11165194085, 11221789745, 11277649691, 11332772371, 11387156134, 11440799220,
  11493699746, 11545855696, 11597264900, 11647925015, 11697833485, 11746992433, 11795404027, 11843070315, 11889993184, 11936174566,
  11981616357, 12026321136, 12070290122, 12113525140, 12156027980, 12197800395, 12238844098, 12279160768, 12318752044, 12357619529,
  12395764743, 12433189214, 12469894431, 12505881848, 12541152879, 12575708901, 12609551204, 12642681090, 12675099821, 12706808622,
  12737808678, 12768101086, 12797686954, 12826567351, 12854743307, 12882215812, 12908985817, 12935054233, 12960421929, 12985089683,
  13009058284, 13032328480, 13054900979, 13076776447, 13097955508, 13118439419, 13138229953, 13157327474, 13175732418, 13193445062,
  13210465638, 13226794451, 13242431642, 13257377306, 13271632223, 13285196389, 13298069752, 13310252212, 13321743621, 13332543781,
  13342652444, 13352069444, 13360794430, 13368826998, 13376166693, 13382813142, 13388765779, 13394023983, 13398587218, 13402454747,
  13405626216, 13408100913, 13409877915, 13410956237, 13411334829, 13411012577, 13409988460, 13408261229, 13405829563, 13402692072,
  13398847293, 13394293860, 13389030157, 13383054488, 13376365077, 13368960330, 13360838439, 13351997108, 13342434371, 13332148073,
  13321135790, 13309395315, 13296923997, 13283719476, 13269778839, 13255099357, 13239678103, 13223512010, 13206597914, 13188932487,
  13170512232, 13151333533, 13131392619, 13110685562, 13089208279, 13066956472, 13043925843, 13020111703, 12995509154, 12970113078,
  12943918120, 12916918673, 12889108868, 12860482545, 12831033242, 12800754168, 12769638265, 12737677977, 12704865329, 12671191894,
  12636648743, 12601226395, 12564914762, 12527703076, 12489579839, 12450532633, 12410548051, 12369611543, 12327707213, 12284817574,
  12240923185, 12196002202, 12150029714, 12102976024, 12055446686, 12007449622, 11958971453, 11909993195, 11860522789, 11810557354,
  11760187586, 11709239184, 11657792435, 11605844326, 11553391805, 11500431776, 11446961102, 11392976600, 11338475045, 11283447261,
  11227895836, 11171817402, 11115208541, 11058065786, 11000385618, 10942158274, 10883386327, 10824066096, 10764193855, 10703765795,
  10642771595, 10581213814, 10519088488, 10456391562, 10393118927, 10329266408, 10264829761, 10199804670, 10134179822, 10067957689,
  10001133733, 9933703335, 9865661795, 9797004332, 9727813852, 9658158733, 9587857637, 9516920176, 9445326071, 9373069821,
  9300161214, 9226579162, 9152317872, 9077466460, 9001923734, 8925683513, 8848739521, 8771085320, 8692714355, 8613619949,
  8533812399, 8453267542, 8371978257, 8289937228, 8207155010, 8123605922, 8039282175, 7954194477, 7868315890, 7781695607,
  7694286769, 7606061120, 7517009655, 7427123096, 7336391947, 7244827318, 7152398298, 7059094605, 6964905699, 6869820699,
  6773850917, 6676962339, 6579143108, 6480381036, 6380697865, 6280064445, 6178415393, 6075791257, 5972165565, 5867501202,
  5761824027, 5655073880, 5547286185, 5438386547, 5328396167, 5217286253, 5105035982, 4991629444, 4877042366, 4761249271,
  4644231262, 4525964704, 4406425097, 4285588717, 4163423253, 4039924669, 3915037634, 3788730319, 3660969166, 3531718441,
  3400939949, 3268593910, 3134636769, 2999023101, 2861703567, 2722636721, 2581750699, 2438983703, 2294268704, 2147532180,
  1998693442, 1847664065, 1694345487, 1538632148, 1380392953, 1219486937, 1055751998, 888998550, 719004072, 545496904,
  368145268, 186528697, 0]

private def eVec130 : List Nat :=
[0, 13725972, 27365820, 40919031, 54385107, 67763560, 81053918, 94255718, 107368513, 120391865,
  133325349, 146168552, 158921073, 171582523, 184152523, 196630705, 209016713, 221310203, 233510839, 245618298,
  257632267, 269552442, 281378531, 293110250, 304747327, 316289498, 327736511, 339088122, 350344095, 361504205,
  372568237, 383535983, 394407244, 405181832, 415859565, 426440271, 436923786, 447309953, 457598626, 467789665,
  477882938, 487878322, 497775699, 507574961, 517276008, 526878746, 536383087, 545788953, 555096271, 564304976,
  573415010, 582426319, 591338860, 600152594, 608867488, 617483517, 626000660, 634418906, 642738245, 650958676,
  659080205, 667102841, 675026600, 682851504, 690577580, 698204860, 705733381, 713163188, 720494328, 727726855,
  734860827, 741896308, 748833364, 755672071, 762412505, 769054748, 775598887, 782045014, 788393224, 794643618,
  800796299, 806851376, 812808962, 818669173, 824432130, 830097957, 835666783, 841138740, 846513964, 851792593,
  856974772, 862060647, 867050367, 871944087, 876741962, 881444153, 886050824, 890562139, 894978270, 899299388,
  903525669, 907657291, 911694436, 915637287, 919486032, 923240860, 926901963, 930469535, 933943775, 937324882,
  940613059, 943808509, 946911441, 949922063, 952840587, 955667227, 958402199, 961045720, 963598012, 966059295,
  968429795, 970709737, 972899350, 974998863, 977008507, 978928975, 980760952, 982505118, 984162150, 985732717,
  987217485, 988617113, 989932257, 991163566, 992311686, 993377256, 994360911, 995263281, 996084992, 996826664,
  997488913, 998072349, 998577579, 999005205, 999355823, 999630026, 999828402, 999951534, 1000000000, 999974375,
  999875230, 999703129, 999458634, 999142301, 998754684, 998296330, 997767784, 997169585, 996502270, 995766370,
  994962412, 994090921, 993152416, 992147411, 991076420, 989939948, 988738501, 987472577, 986142674, 984749282,
  983292890, 981773983, 980193043, 978550545, 976846963, 975082768, 973258426, 971374399, 969431146, 967429123,
  965368782, 963250572, 961074938, 958842322, 956553161, 954207891, 951806943, 949350746, 946839725, 944274302,
  941654894, 938981917, 936255784, 933476903, 930645680, 927762517, 924827814, 921841968, 918805372, 915718416,
  912581488, 909394972, 906159249, 902874699, 899541696, 896160614, 892731822, 889255687, 885732573, 882162842,
  878546853, 874884961, 871177519, 867424878, 863627385, 859785385, 855899221, 851969233, 847995757, 843979129,
  839919679, 835817738, 831673632, 827487686, 823260221, 818991557, 814682011, 810331897, 805941527, 801511212,
  797041257, 792531969, 787983650, 783396599, 778771115, 774107494, 769406029, 764667011, 759890729, 755077469,
  750227516, 745341152, 740418658, 735460311, 730466387, 725437160, 720372900, 715273879, 710140363, 704972617,
  699770905, 694535488, 689266626, 683964576, 678662526, 673360476, 668058426, 662756375, 657454324, 652152273,
  646850222, 641548171, 636246120, 630944069, 625642018, 620339967, 615037916, 609735865, 604433814, 599131763,
  593829712, 588527661, 583225610, 577923559, 572621508, 567319457, 562017406, 556715355, 551413304, 546111253,
  540809202, 535507151, 530205100, 524903049, 519600998, 514298947, 508996896, 503694845, 498392794, 493090743,
  487788692, 482486641, 477184590, 471882539, 466580488, 461278437, 455976386, 450674335, 445372284, 440070233,
  434768182, 429466131, 424164080, 418862029, 413559978, 408257927, 402955876, 397653825, 392351774, 387049723,
  381747672, 376445621, 371143570, 365841519, 360539468, 355237417, 349935366, 344633315, 339331264, 334029213,
  328727162, 323425111, 318123060, 312821009, 307518958, 302216907, 296914856, 291612805, 286310754, 281008703,
  275706652, 270404601, 265102550, 259800499, 254498448, 249196397, 243894346, 238592295, 233290244, 227988193,
  222686142, 217384091, 212082040, 206779989, 201477938, 196175887, 190873836, 185571785, 180269734, 174967683,
  169665632, 164363581, 159061530, 153759479, 148457428, 143155377, 137853326, 132551275, 127249224, 121947173,
  116645122, 111343071, 106041020, 100738969, 95436918, 90134867, 84832816, 79530765, 74228714, 68926663,
  63624612, 58322561, 53020510, 47718459, 42416408, 37114357, 31812306, 26510255, 21208204, 15906153,
  10604102, 5302051, 0]

private def u130 : List Nat :=
[0, 138574358, 276426641, 413556745, 549964579, 685650067, 820613147, 954853770, 1088371901, 1221167518,
  1353240612, 1484591183, 1615219245, 1745124824, 1874307956, 2002768687, 2130507074, 2257523183, 2383817091, 2509388882,
  2634238651, 2758366498, 2881772534, 3004456876, 3126419649, 3247660985, 3368181023, 3487979907, 3607057787, 3725414819,
  3843051165, 3959966991, 4076162465, 4191637762, 4306393060, 4420428541, 4533744395, 4646340823, 4758218029, 4869376217,
  4979815593, 5089536363, 5198538734, 5306822912, 5414389100, 5521237509, 5627368347, 5732781820, 5837478131, 5941457482,
  6044720070, 6147266089, 6249095731, 6350209183, 6450606628, 6550288244, 6649254206, 6747504680, 6845039829, 6941859810,
  7037964772, 7133354861, 7228030216, 7321990968, 7415237240, 7507769145, 7599586787, 7690690262, 7781079655, 7870755040,
  7959716479, 8047964024, 8135497716, 8222317583, 8308423637, 8393815879, 8478494298, 8562458869, 8645709548, 8728246278,
  8810068985, 8891177576, 8971571944, 9051251960, 9130217480, 9208468337, 9286004345, 9362825298, 9438930966, 9514321097,
  9588995416, 9662953623, 9736195392, 9808720371, 9880528182, 9951618414, 10021990630, 10091644363, 10160579112, 10228794344,
  10296289489, 10363063941, 10429117055, 10494448146, 10559056488, 10622941310, 10686101794, 10748537075, 10810246236, 10871228307,
  10931482258, 10991007001, 11049801382, 11107864178, 11165194093, 11221789753, 11277649699, 11332772379, 11387156142, 11440799228,
  11493699754, 11545855704, 11597264908, 11647925023, 11697833493, 11746992441, 11795404035, 11843070323, 11889993192, 11936174574,
  11981616365, 12026321144, 12070290130, 12113525148, 12156027988, 12197800403, 12238844106, 12279160776, 12318752052, 12357619537,
  12395764751, 12433189222, 12469894439, 12505881856, 12541152887, 12575708909, 12609551212, 12642681098, 12675099829, 12706808630,
  12737808686, 12768101094, 12797686962, 12826567359, 12854743315, 12882215820, 12908985825, 12935054241, 12960421937, 12985089691,
  13009058292, 13032328488, 13054900987, 13076776455, 13097955516, 13118439427, 13138229961, 13157327482, 13175732426, 13193445070,
  13210465646, 13226794459, 13242431650, 13257377314, 13271632231, 13285196397, 13298069760, 13310252220, 13321743629, 13332543789,
  13342652452, 13352069452, 13360794438, 13368827006, 13376166701, 13382813150, 13388765787, 13394023991, 13398587226, 13402454755,
  13405626224, 13408100921, 13409877923, 13410956245, 13411334837, 13411012585, 13409988468, 13408261237, 13405829571, 13402692080,
  13398847301, 13394293868, 13389030165, 13383054496, 13376365085, 13368960338, 13360838447, 13351997116, 13342434379, 13332148081,
  13321135798, 13309395322, 13296924004, 13283719483, 13269778846, 13255099364, 13239678110, 13223512017, 13206597921, 13188932494,
  13170512239, 13151333540, 13131392626, 13110685569, 13089208286, 13066956479, 13043925850, 13020111710, 12995509161, 12970113085,
  12943918127, 12916918680, 12889108875, 12860482552, 12831033249, 12800754175, 12769638272, 12737677984, 12704865336, 12671191901,
  12636648750, 12601226401, 12564914768, 12527703082, 12489579845, 12450532639, 12410548057, 12369611549, 12327707219, 12284817580,
  12240923191, 12196002208, 12150029720, 12102976030, 12055446692, 12007449628, 11958971459, 11909993201, 11860522795, 11810557360,
  11760187592, 11709239190, 11657792441, 11605844332, 11553391811, 11500431781, 11446961107, 11392976605, 11338475050, 11283447266,
  11227895841, 11171817407, 11115208546, 11058065791, 11000385623, 10942158279, 10883386332, 10824066101, 10764193860, 10703765800,
  10642771600, 10581213819, 10519088493, 10456391567, 10393118932, 10329266413, 10264829766, 10199804675, 10134179826, 10067957693,
  10001133737, 9933703339, 9865661799, 9797004336, 9727813856, 9658158737, 9587857641, 9516920180, 9445326075, 9373069825,
  9300161218, 9226579166, 9152317876, 9077466464, 9001923738, 8925683517, 8848739525, 8771085324, 8692714359, 8613619953,
  8533812403, 8453267546, 8371978260, 8289937231, 8207155013, 8123605925, 8039282178, 7954194480, 7868315893, 7781695610,
  7694286772, 7606061123, 7517009658, 7427123099, 7336391950, 7244827321, 7152398301, 7059094608, 6964905702, 6869820702,
  6773850920, 6676962342, 6579143111, 6480381039, 6380697868, 6280064447, 6178415395, 6075791259, 5972165567, 5867501204,
  5761824029, 5655073882, 5547286187, 5438386549, 5328396169, 5217286255, 5105035984, 4991629446, 4877042368, 4761249273,
  4644231264, 4525964706, 4406425099, 4285588719, 4163423255, 4039924671, 3915037636, 3788730321, 3660969168, 3531718442,
  3400939950, 3268593911, 3134636770, 2999023102, 2861703568, 2722636722, 2581750700, 2438983704, 2294268705, 2147532181,
  1998693443, 1847664066, 1694345488, 1538632149, 1380392954, 1219486938, 1055751999, 888998551, 719004073, 545496905,
  368145269, 186528698, 0]

private def c172_m0 : List Nat :=
[0, 115174788, 229759526, 343753934, 457157715, 569970557, 682192133, 793822097, 904860086, 1015305720,
  1125158600, 1234418307, 1343084402, 1451156427, 1558633902, 1665516324, 1771803167, 1877493881, 1982587892, 2087084597,
  2190983368, 2294283548, 2396984450, 2499085355, 2600585512, 2701484136, 2801780404, 2901473456, 3000562390, 3099046261,
  3196924078, 3294194801, 3390857337, 3486910535, 3582353184, 3677184004, 3771401641, 3865004658, 3957991526, 4050360609,
  4142110142, 4233241492, 4323756008, 4413655022, 4502939848, 4591612140, 4679673701, 4767125774, 4853969584, 4940206315,
  5025837157, 5110863283, 5195285847, 5279105987, 5362324796, 5444943376, 5526962811, 5608384167, 5689208492, 5769436790,
  5849070021, 5928109180, 6006555298, 6084409280, 6161671985, 6238344364, 6314427323, 6389921777, 6464828761, 6539149097,
  6612883560, 6686032935, 6758598046, 6830579642, 6901978452, 6972795187, 7043030540, 7112685185, 7181759806, 7250255069,
  7318171592, 7385509973, 7452270821, 7518454726, 7584062322, 7649094160, 7713550678, 7777432357, 7840739660, 7903473573,
  7965634064, 8027221567, 8088236496, 8148679246, 8208550190, 8267849682, 8326578055, 8384735621, 8442322637, 8499339374,
  8555786080, 8611662984, 8666970293, 8721708191, 8775876805, 8829476276, 8882506723, 8934968243, 8986860909, 9038184735,
  9088939749, 9139125956, 9188743337, 9237791850, 9286271428, 9334181980, 9381523391, 9428295480, 9474498081, 9520131004,
  9565194033, 9609686925, 9653609411, 9696961706, 9739744420, 9781957107, 9823599377, 9864670727, 9905170623, 9945098592,
  9984454041, 10023236346, 10061445405, 10099080529, 10136140996, 10172626052, 10208534910, 10243866749, 10278620715, 10312796018,
  10346391733, 10379406897, 10411840511, 10443691644, 10474959220, 10505642124, 10535739310, 10565249582, 10594172035, 10622505499,
  10650248645, 10677400099, 10703958443, 10729922210, 10755290007, 10780060268, 10804231378, 10827801670, 10850769422, 10873132988,
  10894890535, 10916040170, 10936579941, 10956508033, 10975822473, 10994520918, 11012601275, 11030061309, 11046898582, 11063110821,
  11078695415, 11093649975, 11107971693, 11121657901, 11134705778, 11147112398, 11158874760, 11169989739, 11180454080, 11190264436,
  11199417343, 11207909214, 11215736344, 11222894862, 11229380896, 11235190274, 11240318663, 11244761560, 11248514279, 11251571940,
  11253929459, 11255581527, 11256522603, 11256746889, 11256248380, 11255020687, 11253057098, 11250350550, 11246893591, 11242678342,
  11237696455, 11231939055, 11225396703, 11218059249, 11209915780, 11200954500, 11191162572, 11180525932, 11169029006, 11156654361,
  11143382179, 11129188620, 11114610696, 11099646703, 11084294909, 11068553574, 11052482537, 11036109043, 11019338672, 11002169621,
  10984595801, 10966619638, 10948239272, 10929452822, 10910258389, 10890649664, 10870629099, 10850194734, 10829344586, 10808076654,
  10786384393, 10764261172, 10741714035, 10718750108, 10695348779, 10671503190, 10647229889, 10622521983, 10597382012, 10571831666,
  10545835169, 10519385377, 10492484781, 10465140810, 10437341258, 10409083695, 10380365652, 10351184652, 10321538176, 10291428777,
  10260853907, 10229805812, 10198281836, 10166284567, 10133811316, 10100870004, 10067447248, 10033524062, 9999108384, 9964197331,
  9928881595, 9892986873, 9856593448, 9819698306, 9782298390, 9744390603, 9705971803, 9667038805, 9627588379, 9587611348,
  9547110295, 9506081849, 9464522589, 9422429045, 9379797693, 9336618768, 9292894838, 9248622218, 9203797179, 9158415909,
  9112468081, 9065956251, 9018876450, 8971224619, 8922996645, 8874188348, 8824795481, 8774813723, 8724231754, 8673052043,
  8621270047, 8568881142, 8515880623, 8462263704, 8408113285, 8353497739, 8298235721, 8242336838, 8185780806, 8128562118,
  8070690555, 8012145023, 7952919722, 7893103762, 7832595944, 7771390080, 7709479887, 7646858920, 7583520616, 7519458289,
  7454682230, 7389168267, 7322909271, 7255897917, 7188144751, 7119624083, 7050328114, 6980267543, 6909415422, 6837820934,
  6765437208, 6692235979, 6618208229, 6543344669, 6467635791, 6391092692, 6313684447, 6235400762, 6156231083, 6076164514,
  5995212352, 5913340567, 5830537287, 5746790307, 5662121351, 5576501250, 5489864603, 5402251938, 5313636761, 5223981937,
  5133313301, 5041570670, 4948789443, 4854895198, 4759909109, 4663802355, 4566554083, 4468148351, 4368560851, 4267766070,
  4165745072, 4062474182, 3957928857, 3852085327, 3744911231, 3636402480, 3526503686, 3415182959, 3302406675, 3188139028,
  3072341746, 2954974964, 2835995034, 2715356428, 2593009694, 2468913260, 2342995123, 2215193325, 2085440659, 1953663399,
  1819780620, 1683703619, 1545333511, 1404564344, 1261264547, 1115292557, 966485504, 814652780, 659570431, 500964649,
  338500073, 171749075, 0]

private def c172_out : List Nat :=
[0, 115174777, 229759504, 343753901, 457157671, 569970503, 682192068, 793822022, 904860001, 1015305625,
  1125158495, 1234418192, 1343084277, 1451156292, 1558633757, 1665516169, 1771803003, 1877493708, 1982587709, 2087084405,
  2190983167, 2294283338, 2396984231, 2499085127, 2600585276, 2701483891, 2801780151, 2901473194, 3000562119, 3099045981,
  3196923790, 3294194505, 3390857033, 3486910223, 3582352864, 3677183676, 3771401305, 3865004315, 3957991176, 4050360252,
  4142109777, 4233241120, 4323755629, 4413654636, 4502939455, 4591611740, 4679673294, 4767125360, 4853969164, 4940205889,
  5025836725, 5110862844, 5195285402, 5279105536, 5362324339, 5444942913, 5526962342, 5608383692, 5689208012, 5769436305,
  5849069531, 5928108685, 6006554798, 6084408775, 6161671475, 6238343849, 6314426803, 6389921252, 6464828231, 6539148562,
  6612883020, 6686032391, 6758597498, 6830579090, 6901977896, 6972794627, 7043029976, 7112684617, 7181759234, 7250254494,
  7318171013, 7385509390, 7452270234, 7518454136, 7584061728, 7649093562, 7713550077, 7777431753, 7840739053, 7903472963,
  7965633451, 8027220951, 8088235877, 8148678624, 8208549566, 8267849056, 8326577427, 8384734991, 8442322005, 8499338739,
  8555785443, 8611662345, 8666969651, 8721707547, 8775876159, 8829475628, 8882506073, 8934967591, 8986860256, 9038184081,
  9088939094, 9139125300, 9188742680, 9237791191, 9286270767, 9334181318, 9381522727, 9428294814, 9474497414, 9520130336,
  9565193364, 9609686255, 9653608740, 9696961034, 9739743747, 9781956433, 9823598703, 9864670052, 9905169948, 9945097917,
  9984453365, 10023235669, 10061444728, 10099079851, 10136140317, 10172625373, 10208534231, 10243866070, 10278620036, 10312795339,
  10346391054, 10379406218, 10411839833, 10443690966, 10474958542, 10505641446, 10535738633, 10565248905, 10594171359, 10622504823,
  10650247969, 10677399424, 10703957768, 10729921536, 10755289333, 10780059595, 10804230706, 10827800999, 10850768752, 10873132319,
  10894889867, 10916039503, 10936579275, 10956507368, 10975821809, 10994520255, 11012600614, 11030060650, 11046897925, 11063110166,
  11078694762, 11093649324, 11107971044, 11121657254, 11134705132, 11147111754, 11158874118, 11169989099, 11180453442, 11190263800,
  11199416709, 11207908582, 11215735714, 11222894234, 11229380270, 11235189650, 11240318041, 11244760940, 11248513661, 11251571324,
  11253928845, 11255580916, 11256521995, 11256746284, 11256247778, 11255020088, 11253056502, 11250349956, 11246892999, 11242677753,
  11237695868, 11231938471, 11225396121, 11218058670, 11209915204, 11200953927, 11191162002, 11180525365, 11169028442, 11156653800,
  11143381621, 11129188065, 11114610144, 11099646154, 11084294363, 11068553031, 11052481997, 11036108507, 11019338139, 11002169091,
  10984595275, 10966619115, 10948238752, 10929452305, 10910257875, 10890649153, 10870628591, 10850194229, 10829344084, 10808076155,
  10786383897, 10764260680, 10741713546, 10718749622, 10695348297, 10671502712, 10647229414, 10622521512, 10597381544, 10571831201,
  10545834707, 10519384918, 10492484326, 10465140358, 10437340809, 10409083249, 10380365210, 10351184214, 10321537741, 10291428345,
  10260853478, 10229805386, 10198281413, 10166284147, 10133810899, 10100869590, 10067446837, 10033523654, 9999107979, 9964196929,
  9928881196, 9892986477, 9856593056, 9819697917, 9782298005, 9744390221, 9705971424, 9667038429, 9627588007, 9587610979,
  9547109930, 9506081488, 9464522232, 9422428691, 9379797343, 9336618421, 9292894494, 9248621878, 9203796842, 9158415575,
  9112467750, 9065955923, 9018876126, 8971224298, 8922996327, 8874188034, 8824795170, 8774813415, 8724231449, 8673051742,
  8621269750, 8568880849, 8515880334, 8462263418, 8408113002, 8353497459, 8298235444, 8242336565, 8185780536, 8128561851,
  8070690291, 8012144762, 7952919464, 7893103507, 7832595692, 7771389831, 7709479641, 7646858677, 7583520376, 7519458052,
  7454681996, 7389168037, 7322909044, 7255897693, 7188144530, 7119623866, 7050327901, 6980267333, 6909415215, 6837820730,
  6765437008, 6692235782, 6618208035, 6543344478, 6467635603, 6391092507, 6313684266, 6235400585, 6156230909, 6076164343,
  5995212184, 5913340402, 5830537125, 5746790148, 5662121195, 5576501097, 5489864453, 5402251791, 5313636618, 5223981797,
  5133313165, 5041570537, 4948789313, 4854895072, 4759908986, 4663802236, 4566553967, 4468148238, 4368560741, 4267765963,
  4165744968, 4062474081, 3957928759, 3852085232, 3744911139, 3636402391, 3526503600, 3415182877, 3302406596, 3188138953,
  3072341674, 2954974895, 2835994968, 2715356365, 2593009635, 2468913205, 2342995071, 2215193277, 2085440615, 1953663359,
  1819780583, 1683703586, 1545333481, 1404564317, 1261264523, 1115292536, 966485486, 814652765, 659570419, 500964640,
  338500067, 171749072, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 382 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 252 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 71373378 71926660 1000000 tailC_130_1024 252 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 146327266751 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    146327266751 * 553282 ^ 40 ≤ 8 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 8 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 382, (runPrimalTours 382 130 1024 40 (gsInitList180 382)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 382) (b := 130) (epsP := 1024) (s_sub_b := 252) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 71373378) (bp := 71926660) (p := 553282) (q := 1000000)
    (D := 1000000000) (A := 146327266751) (B := 8) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 382 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 210) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 382 172 44000 1 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 210) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 382 172 44000 15 u130 = c172_out := by
  have ha0 : runPrimalTours 382 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 382 172 44000 15 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 382 172 44000 t u130) (show (15 : Nat) = 14 + 1 from rfl)).trans
      ((runPrimalTours_add 382 172 44000 14 1 u130).trans
        ((congrArg (runPrimalTours 382 172 44000 1) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 382 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 382 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 115174772 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 382 W14_D_FIN W14_EPS_172 (runCone 382 w14OuterCone c172_out) = 115174772 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 115174772 D24 (30953591 * 30953591) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 382 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 382 382 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 382 382 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 382, (gsSchedUQ24_180 382 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 382 w14OuterStages = (runPrimalTours 382 172 W14_EPS_172 15 (runPrimalTours 382 130 W14_EPS_PRE 40 (gsInitList180 382))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 382 w14OuterStages = (runPrimalTours 382 172 44000 15 (runPrimalTours 382 130 1024 40 (gsInitList180 382))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 15 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 382 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 382) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 382) (le_refl 382)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 382) (le_refl 382)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 115174772 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 382 W14_D_FIN W14_EPS_172
            (runCone 382 w14OuterCone (gsSchedUQ24_180 382 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 382 W14_D_FIN W14_EPS_172 (runCone 382 w14OuterCone c172_out) := hmono_n
      _ = 115174772 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((115174772 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((30953591 * 30953591 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
