import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 505` Hermite Multiplier (`gamma = 896182 / 10000 = 89.618200`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 171x6 -> 172x23` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `150844901` (`gamma_exact = 89.615507 <= 89.618200`).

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
def W14_GAMMA_NUM : Nat := 896182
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
[0, 1273047552, 2541043328, 3803987328, 5061879552, 6314720000, 7562508672, 8805245568, 10042930688, 11275564032,
  12503145600, 13725675392, 14943153408, 16155579648, 17362954112, 18565276800, 19762547712, 20954766848, 22141934208, 23324049792,
  24501113600, 25673125632, 26840085888, 28001994368, 29158851072, 30310656000, 31457409152, 32599110528, 33735760128, 34867357952,
  35993904000, 37115398272, 38231840768, 39343231488, 40449570432, 41550857600, 42647092992, 43738276608, 44824408448, 45905488512,
  46981516800, 48052493312, 49118418048, 50179291008, 51235112192, 52285881600, 53331599232, 54372265088, 55407879168, 56438441472,
  57463952000, 58484410752, 59499817728, 60510172928, 61515476352, 62515728000, 63510927872, 64501075968, 65486172288, 66466216832,
  67441209600, 68411150592, 69376039808, 70335877248, 71290662912, 72240396800, 73185078912, 74124709248, 75059287808, 75988814592,
  76913289600, 77832712832, 78747084288, 79656403968, 80560671872, 81459888000, 82354052352, 83243164928, 84127225728, 85006234752,
  85880192000, 86749097472, 87612951168, 88471753088, 89325503232, 90174201600, 91017848192, 91856443008, 92689986048, 93518477312,
  94341916800, 95160304512, 95973640448, 96781924608, 97585156992, 98383337600, 99176466432, 99964543488, 100747568768, 101525542272,
  102298464000, 103066333952, 103829152128, 104586918528, 105339633152, 106087296000, 106829907072, 107567466368, 108299973888, 109027429632,
  109749833600, 110467185792, 111179486208, 111886734848, 112588931712, 113286076800, 113978170112, 114665211648, 115347201408, 116024139392,
  116696025600, 117362860032, 118024642688, 118681373568, 119333052672, 119979680000, 120621255552, 121257779328, 121889251328, 122515671552,
  123137040000, 123753356672, 124364621568, 124970834688, 125571996032, 126168105600, 126759163392, 127345169408, 127926123648, 128502026112,
  129072876800, 129638675712, 130199422848, 130755118208, 131305761792, 131851353600, 132391893632, 132927381888, 133457818368, 133983203072,
  134503536000, 135018817152, 135529046528, 136034224128, 136534349952, 137029424000, 137519446272, 138004416768, 138484335488, 138959202432,
  139429017600, 139893780992, 140353492608, 140808152448, 141257760512, 141702316800, 142141821312, 142576274048, 143005675008, 143430024192,
  143849321600, 144263567232, 144672761088, 145076903168, 145475993472, 145870032000, 146259018752, 146642953728, 147021836928, 147395668352,
  147764448000, 148128175872, 148486851968, 148840476288, 149189048832, 149532569600, 149871038592, 150204455808, 150532821248, 150856134912,
  151174396800, 151487606912, 151795765248, 152098871808, 152396926592, 152689929600, 152977880832, 153260780288, 153538627968, 153811423872,
  154079168000, 154341860352, 154599500928, 154852089728, 155099626752, 155342112000, 155579545472, 155811927168, 156039257088, 156261535232,
  156478761600, 156690936192, 156898059008, 157100130048, 157297149312, 157489116800, 157676032512, 157857896448, 158034708608, 158206468992,
  158373177600, 158534834432, 158691439488, 158842992768, 158989494272, 159130944000, 159267341952, 159398688128, 159524982528, 159646225152,
  159762416000, 159873555072, 159979642368, 160080677888, 160176661632, 160267593600, 160353473792, 160434302208, 160510078848, 160580803712,
  160646476800, 160707098112, 160762667648, 160813185408, 160858651392, 160899065600, 160934428032, 160964738688, 160989997568, 161010204672,
  161025360000, 161035463552, 161040515328, 161040515328, 161035463552, 161025360000, 161010204672, 160989997568, 160964738688, 160934428032,
  160899065600, 160858651392, 160813185408, 160762667648, 160707098112, 160646476800, 160580803712, 160510078848, 160434302208, 160353473792,
  160267593600, 160176661632, 160080677888, 159979642368, 159873555072, 159762416000, 159646225152, 159524982528, 159398688128, 159267341952,
  159130944000, 158989494272, 158842992768, 158691439488, 158534834432, 158373177600, 158206468992, 158034708608, 157857896448, 157676032512,
  157489116800, 157297149312, 157100130048, 156898059008, 156690936192, 156478761600, 156261535232, 156039257088, 155811927168, 155579545472,
  155342112000, 155099626752, 154852089728, 154599500928, 154341860352, 154079168000, 153811423872, 153538627968, 153260780288, 152977880832,
  152689929600, 152396926592, 152098871808, 151795765248, 151487606912, 151174396800, 150856134912, 150532821248, 150204455808, 149871038592,
  149532569600, 149189048832, 148840476288, 148486851968, 148128175872, 147764448000, 147395668352, 147021836928, 146642953728, 146259018752,
  145870032000, 145475993472, 145076903168, 144672761088, 144263567232, 143849321600, 143430024192, 143005675008, 142576274048, 142141821312,
  141702316800, 141257760512, 140808152448, 140353492608, 139893780992, 139429017600, 138959202432, 138484335488, 138004416768, 137519446272,
  137029424000, 136534349952, 136034224128, 135529046528, 135018817152, 134503536000, 133983203072, 133457818368, 132927381888, 132391893632,
  131851353600, 131305761792, 130755118208, 130199422848, 129638675712, 129072876800, 128502026112, 127926123648, 127345169408, 126759163392,
  126168105600, 125571996032, 124970834688, 124364621568, 123753356672, 123137040000, 122515671552, 121889251328, 121257779328, 120621255552,
  119979680000, 119333052672, 118681373568, 118024642688, 117362860032, 116696025600, 116024139392, 115347201408, 114665211648, 113978170112,
  113286076800, 112588931712, 111886734848, 111179486208, 110467185792, 109749833600, 109027429632, 108299973888, 107567466368, 106829907072,
  106087296000, 105339633152, 104586918528, 103829152128, 103066333952, 102298464000, 101525542272, 100747568768, 99964543488, 99176466432,
  98383337600, 97585156992, 96781924608, 95973640448, 95160304512, 94341916800, 93518477312, 92689986048, 91856443008, 91017848192,
  90174201600, 89325503232, 88471753088, 87612951168, 86749097472, 85880192000, 85006234752, 84127225728, 83243164928, 82354052352,
  81459888000, 80560671872, 79656403968, 78747084288, 77832712832, 76913289600, 75988814592, 75059287808, 74124709248, 73185078912,
  72240396800, 71290662912, 70335877248, 69376039808, 68411150592, 67441209600, 66466216832, 65486172288, 64501075968, 63510927872,
  62515728000, 61515476352, 60510172928, 59499817728, 58484410752, 57463952000, 56438441472, 55407879168, 54372265088, 53331599232,
  52285881600, 51235112192, 50179291008, 49118418048, 48052493312, 46981516800, 45905488512, 44824408448, 43738276608, 42647092992,
  41550857600, 40449570432, 39343231488, 38231840768, 37115398272, 35993904000, 34867357952, 33735760128, 32599110528, 31457409152,
  30310656000, 29158851072, 28001994368, 26840085888, 25673125632, 24501113600, 23324049792, 22141934208, 20954766848, 19762547712,
  18565276800, 17362954112, 16155579648, 14943153408, 13725675392, 12503145600, 11275564032, 10042930688, 8805245568, 7562508672,
  6314720000, 5061879552, 3803987328, 2541043328, 1273047552, 0]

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
[0, 182450197, 364180801, 545191790, 725483142, 905054834, 1083906844, 1262039151, 1439451734, 1616144572,
  1792117645, 1967370933, 2141904419, 2315718084, 2488811911, 2661185885, 2832839990, 3003774212, 3173988539, 3343482958,
  3512257459, 3680312032, 3847646669, 4014261363, 4180156108, 4345330900, 4509785736, 4673520614, 4836535534, 4998830496,
  5160405504, 5321260561, 5481395673, 5640810847, 5799506092, 5957481418, 6114736837, 6271272362, 6427088008, 6582183790,
  6736559727, 6890215837, 7043152141, 7195368661, 7346865420, 7497642442, 7647699754, 7797037382, 7945655355, 8093553702,
  8240732454, 8387191643, 8532931301, 8677951461, 8822252158, 8965833427, 9108695305, 9250837828, 9392261034, 9532964961,
  9672949647, 9812215132, 9950761454, 10088588654, 10225696771, 10362085845, 10497755916, 10632707024, 10766939209, 10900452510,
  11033246966, 11165322615, 11296679495, 11427317643, 11557237096, 11686437888, 11814920054, 11942683626, 12069728637, 12196055116,
  12321663091, 12446552589, 12570723635, 12694176251, 12816910457, 12938926270, 13060223706, 13180802777, 13300663492, 13419805858,
  13538229876, 13655935546, 13772922863, 13889191818, 14004742397, 14119574583, 14233688353, 14347083680, 14459760530, 14571718864,
  14682958638, 14793479801, 14903282295, 15012366055, 15120731008, 15228377075, 15335304168, 15441512189, 15547001033, 15651770583,
  15755820713, 15859151286, 15961762153, 16063653152, 16164824109, 16265274835, 16365005127, 16464014764, 16562303507, 16659871136,
  16756717450, 16852842264, 16948245409, 17042926733, 17136886099, 17230123391, 17322638504, 17414431347, 17505501844, 17595849933,
  17685475565, 17774378705, 17862559331, 17950017433, 18036753012, 18122766083, 18208056671, 18292624811, 18376470550, 18459593945,
  18541995063, 18623673979, 18704630778, 18784865554, 18864378410, 18943169454, 19021238805, 19098586587, 19175212932, 19251117978,
  19326301870, 19400764759, 19474506800, 19547528154, 19619828987, 19691409469, 19762269774, 19832410081, 19901830571, 19970531433,
  20038512870, 20105775084, 20172318281, 20238142666, 20303248445, 20367635824, 20431305009, 20494256206, 20556489624, 20618005471,
  20678803953, 20738885273, 20798249632, 20856897228, 20914828255, 20972042905, 21028541366, 21084323820, 21139390445, 21193741415,
  21247376898, 21300297056, 21352502045, 21403992015, 21454767112, 21504827475, 21554173236, 21602804517, 21650721431, 21697924082,
  21744412566, 21790186967, 21835247360, 21879593808, 21923226362, 21966145062, 22008349936, 22049840998, 22090618249, 22130681677,
  22170031257, 22208666945, 22246588684, 22283796399, 22320289999, 22356069375, 22391134400, 22425484929, 22459120795, 22492041812,
  22524247773, 22555738449, 22586513589, 22616572917, 22645916132, 22674542910, 22702452898, 22729645716, 22756120957, 22781878182,
  22806916924, 22831236682, 22854836922, 22877717075, 22899876535, 22921314658, 22942030758, 22962024109, 22981293939, 22999839432,
  23017659722, 23034753892, 23051120971, 23066759931, 23081669682, 23095849071, 23109296875, 23122011799, 23133992468, 23145237422,
  23155745111, 23165513883, 23174541977, 23182827512, 23190368471, 23197162684, 23203207807, 23208501285, 23213045242, 23216841845,
  23219893142, 23222201019, 23223767410, 23224594210, 23224683998, 23224037992, 23222658019, 23220545868, 23217703291, 23214132003,
  23209833681, 23204809966, 23199062460, 23192592682, 23185402161, 23177492387, 23168864812, 23159520851, 23149461881, 23138689193,
  23127204088, 23115007828, 23102101637, 23088486701, 23074164117, 23059134993, 23043400399, 23026961364, 23009818878, 22991973892,
  22973427316, 22954180021, 22934232783, 22913586392, 22892241597, 22870199105, 22847459582, 22824023652, 22799892571, 22775068113,
  22749550643, 22723340596, 22696438249, 22668843833, 22640557654, 22611579853, 22581910525, 22551550451, 22520499626, 22488757998,
  22456325467, 22423201885, 22389387054, 22354880726, 22319682735, 22283792729, 22247210306, 22209935009, 22171966467, 22133304113,
  22093947325, 22053895569, 22013148106, 21971704583, 21929564289, 21886726300, 21843189630, 21798953230, 21754015986, 21708376878,
  21662034655, 21614987998, 21567235516, 21518775745, 21469607320, 21419728625, 21369137964, 21317833562, 21265813823, 21213076941,
  21159620619, 21105442891, 21050541602, 20994914327, 20938558861, 20881472551, 20823653038, 20765097409, 20705802936, 20645766690,
  20584985606, 20523456518, 20461176100, 20398140854, 20334347163, 20269791258, 20204469209, 20138376935, 20071510136, 20003864516,
  19935435385, 19866217845, 19796206777, 19725396827, 19653782389, 19581357592, 19508116277, 19434051983, 19359157918, 19283427024,
  19206851744, 19129424105, 19051135678, 18971977535, 18891940196, 18811013572, 18729186894, 18646448665, 18562786467, 18478186894,
  18392635395, 18306116073, 18218611443, 18130102062, 18040566087, 17949978608, 17858309927, 17766165597, 17673553542, 17580460382,
  17486867132, 17392781734, 17298201308, 17203216548, 17107653155, 17011591414, 16915028314, 16817960801, 16720385781, 16622300115,
  16523700622, 16424584075, 16324941300, 16224774883, 16124081457, 16022857604, 15921099858, 15818804698, 15715962363, 15612575425,
  15508640202, 15404152969, 15299109918, 15193500727, 15087327955, 14980587638, 14873275720, 14765388093, 14656920582, 14547868943,
  14438228861, 14327989021, 14217151896, 14105712948, 13993667559, 13881011028, 13767738574, 13653933103, 13539662993, 13424746905,
  13309194452, 13192985355, 13076114114, 12958590516, 12840393473, 12721517191, 12602050788, 12481893070, 12361037857, 12239478873,
  12117209681, 11994223725, 11870514327, 11746091785, 11620931937, 11495027661, 11368371641, 11240974431, 11112810352, 10983871613,
  10854168923, 10723675344, 10592440069, 10460416239, 10327575599, 10193909142, 10059407592, 9924061452, 9787881832, 9650837820,
  9512919136, 9374115238, 9234415247, 9093830474, 8952326904, 8809892682, 8666515619, 8522217457, 8376969045, 8230705002,
  8083465875, 7935225191, 7785945836, 7635653670, 7484288532, 7331885846, 7178371216, 7023765844, 6868040938, 6711175675,
  6553154146, 6393952077, 6233543990, 6071910989, 5909029439, 5744874841, 5579423469, 5412643014, 5244529438, 5075027411,
  4904105104, 4731728959, 4557863242, 4382469758, 4205508728, 4026936596, 3846707937, 3664773412, 3481091575, 3295590562,
  3108208574, 2918878583, 2727527068, 2534073339, 2338428970, 2140495401, 1940167070, 1737312883, 1531791876, 1323441945,
  1112073506, 897464037, 679341878, 457375250, 231143688, 0]

private def eVec130 : List Nat :=
[0, 9221010, 18409790, 27566070, 36689584, 45780068, 54837259, 63860897, 72850726, 81806489,
  90727934, 99614811, 108466872, 117283871, 126065565, 134811713, 143522076, 152196418, 160834506, 169436109,
  178000996, 186528942, 195019724, 203473118, 211888905, 220266870, 228606797, 236908473, 245171691, 253396242,
  261581921, 269728526, 277835857, 285903716, 293931908, 301920240, 309868521, 317776565, 325644184, 333471195,
  341257419, 349002675, 356706788, 364369584, 371990892, 379570542, 387108368, 394604206, 402057893, 409469270,
  416838178, 424164465, 431447975, 438688560, 445886070, 453040361, 460151288, 467218711, 474242489, 481222488,
  488158571, 495050608, 501898467, 508702022, 515461147, 522175718, 528845614, 535470717, 542050910, 548586079,
  555076110, 561520894, 567920323, 574274291, 580582695, 586845432, 593062403, 599233511, 605358660, 611437758,
  617470713, 623457436, 629397841, 635291841, 641139354, 646940300, 652694599, 658402175, 664062952, 669676858,
  675243821, 680763773, 686236647, 691662377, 697040900, 702372155, 707656082, 712892624, 718081726, 723223333,
  728317393, 733363858, 738362677, 743313805, 748217197, 753072811, 757880604, 762640539, 767352577, 772016683,
  776632823, 781200963, 785721075, 790193128, 794617096, 798992952, 803320674, 807600239, 811831626, 816014818,
  820149800, 824236562, 828275095, 832265394, 836207456, 840101283, 843946877, 847744245, 851493396, 855194341,
  858847096, 862451676, 866008102, 869516396, 872976583, 876388688, 879752743, 883068779, 886336831, 889556934,
  892729128, 895853455, 898929956, 901958679, 904939670, 907872979, 910758658, 913596761, 916387344, 919130464,
  921826181, 924474556, 927075654, 929629539, 932136278, 934595940, 937008596, 939374318, 941693180, 943965258,
  946190627, 948369368, 950501561, 952587287, 954626630, 956619674, 958566506, 960467213, 962321885, 964130612,
  965893485, 967610597, 969282043, 970907919, 972488321, 974023347, 975513096, 976957669, 978357167, 979711693,
  981021350, 982286243, 983506479, 984682163, 985813403, 986900309, 987942991, 988941558, 989896122, 990806796,
  991673693, 992496928, 993276616, 994012871, 994705812, 995355555, 995962218, 996525922, 997046784, 997524926,
  997960468, 998353532, 998704242, 999012718, 999279086, 999503469, 999685992, 999826781, 999925960, 999983658,
  1000000000, 999975114, 999909128, 999802171, 999654370, 999465857, 999236759, 998967208, 998657333, 998307267,
  997917139, 997487082, 997017228, 996507709, 995958658, 995370207, 994742490, 994075640, 993369791, 992625078,
  991841634, 991019595, 990159094, 989260267, 988323248, 987348174, 986335180, 985284401, 984195974, 983070034,
  981906717, 980706160, 979468499, 978193871, 976882411, 975534258, 974149547, 972728416, 971271143, 969778009,
  968249287, 966685253, 965086178, 963452331, 961783979, 960081389, 958344823, 956574544, 954770809, 952933877,
  951064003, 949161440, 947226441, 945259253, 943260125, 941229303, 939167031, 937073549, 934949100, 932793919,
  930608245, 928392311, 926146351, 923870595, 921565273, 919230611, 916866836, 914474172, 912052840, 909603062,
  907125056, 904619040, 902085228, 899523834, 896935071, 894319150, 891676279, 889006665, 886310514, 883588031,
  880839418, 878064875, 875264603, 872438799, 869587660, 866711380, 863810154, 860884172, 857933625, 854958703,
  851959592, 848936479, 845889548, 842818983, 839724966, 836607676, 833467293, 830303995, 827117958, 823909356,
  820678363, 817425152, 814149893, 810852757, 807533910, 804193521, 800831755, 797448776, 794044748, 790619833,
  787174190, 783707981, 780221362, 776714491, 773187523, 769640614, 766073917, 762487583, 758881764, 755256610,
  751612270, 747948890, 744266619, 740565600, 736845978, 733107896, 729351496, 725576920, 721784306, 717973794,
  714145522, 710299625, 706436240, 702555501, 698657541, 694742494, 690810490, 686861659, 682896132, 678914037,
  674915501, 670900651, 666869612, 662822509, 658759465, 654680602, 650586044, 646475909, 642350319, 638209392,
  634053246, 629881997, 625695763, 621494659, 617278798, 613048295, 608803262, 604543811, 600270052, 595982096,
  591680052, 587364029, 583034133, 578690472, 574333152, 569962277, 565577952, 561193627, 556809302, 552424977,
  548040652, 543656327, 539272002, 534887677, 530503352, 526119027, 521734702, 517350377, 512966052, 508581727,
  504197402, 499813077, 495428752, 491044427, 486660102, 482275777, 477891452, 473507127, 469122802, 464738477,
  460354152, 455969827, 451585502, 447201177, 442816852, 438432527, 434048202, 429663877, 425279552, 420895227,
  416510902, 412126577, 407742252, 403357927, 398973602, 394589277, 390204952, 385820627, 381436302, 377051977,
  372667652, 368283327, 363899002, 359514677, 355130352, 350746027, 346361702, 341977377, 337593052, 333208727,
  328824402, 324440077, 320055752, 315671427, 311287102, 306902777, 302518452, 298134127, 293749802, 289365477,
  284981152, 280596827, 276212502, 271828177, 267443852, 263059527, 258675202, 254290877, 249906552, 245522227,
  241137902, 236753577, 232369252, 227984927, 223600602, 219216277, 214831952, 210447627, 206063302, 201678977,
  197294652, 192910327, 188526002, 184141677, 179757352, 175373027, 170988702, 166604377, 162220052, 157835727,
  153451402, 149067077, 144682752, 140298427, 135914102, 131529777, 127145452, 122761127, 118376802, 113992476,
  109608150, 105223824, 100839498, 96455172, 92070846, 87686520, 83302194, 78917868, 74533542, 70149216,
  65764890, 61380564, 56996238, 52611912, 48227586, 43843260, 39458934, 35074608, 30690282, 26305956,
  21921630, 17537304, 13152978, 8768652, 4384326, 0]

private def u130 : List Nat :=
[0, 182450198, 364180802, 545191791, 725483143, 905054835, 1083906845, 1262039152, 1439451735, 1616144573,
  1792117646, 1967370934, 2141904420, 2315718085, 2488811912, 2661185886, 2832839991, 3003774213, 3173988540, 3343482959,
  3512257460, 3680312033, 3847646670, 4014261364, 4180156109, 4345330901, 4509785737, 4673520615, 4836535535, 4998830497,
  5160405505, 5321260562, 5481395674, 5640810848, 5799506093, 5957481419, 6114736838, 6271272363, 6427088009, 6582183791,
  6736559728, 6890215838, 7043152142, 7195368662, 7346865421, 7497642443, 7647699755, 7797037383, 7945655356, 8093553703,
  8240732455, 8387191644, 8532931302, 8677951462, 8822252159, 8965833428, 9108695306, 9250837829, 9392261035, 9532964962,
  9672949648, 9812215133, 9950761455, 10088588655, 10225696772, 10362085846, 10497755917, 10632707025, 10766939210, 10900452511,
  11033246967, 11165322616, 11296679496, 11427317644, 11557237097, 11686437889, 11814920055, 11942683627, 12069728638, 12196055117,
  12321663092, 12446552590, 12570723636, 12694176252, 12816910458, 12938926271, 13060223707, 13180802778, 13300663493, 13419805859,
  13538229877, 13655935547, 13772922864, 13889191819, 14004742398, 14119574584, 14233688354, 14347083681, 14459760531, 14571718865,
  14682958639, 14793479802, 14903282296, 15012366056, 15120731009, 15228377076, 15335304169, 15441512190, 15547001034, 15651770584,
  15755820714, 15859151287, 15961762154, 16063653153, 16164824110, 16265274836, 16365005128, 16464014765, 16562303508, 16659871137,
  16756717451, 16852842265, 16948245410, 17042926734, 17136886100, 17230123392, 17322638505, 17414431348, 17505501845, 17595849934,
  17685475566, 17774378706, 17862559332, 17950017434, 18036753013, 18122766084, 18208056672, 18292624812, 18376470551, 18459593946,
  18541995064, 18623673980, 18704630779, 18784865555, 18864378411, 18943169455, 19021238806, 19098586588, 19175212933, 19251117979,
  19326301871, 19400764760, 19474506801, 19547528155, 19619828988, 19691409470, 19762269775, 19832410082, 19901830572, 19970531434,
  20038512871, 20105775085, 20172318282, 20238142667, 20303248446, 20367635825, 20431305010, 20494256207, 20556489625, 20618005472,
  20678803954, 20738885274, 20798249633, 20856897229, 20914828256, 20972042906, 21028541367, 21084323821, 21139390446, 21193741416,
  21247376899, 21300297057, 21352502046, 21403992016, 21454767113, 21504827476, 21554173237, 21602804518, 21650721432, 21697924083,
  21744412567, 21790186968, 21835247361, 21879593809, 21923226363, 21966145063, 22008349937, 22049840999, 22090618250, 22130681678,
  22170031258, 22208666946, 22246588685, 22283796400, 22320290000, 22356069376, 22391134401, 22425484930, 22459120796, 22492041813,
  22524247774, 22555738450, 22586513590, 22616572918, 22645916133, 22674542911, 22702452899, 22729645717, 22756120958, 22781878183,
  22806916925, 22831236683, 22854836923, 22877717076, 22899876536, 22921314659, 22942030759, 22962024110, 22981293940, 22999839433,
  23017659723, 23034753893, 23051120972, 23066759932, 23081669683, 23095849072, 23109296876, 23122011800, 23133992469, 23145237423,
  23155745112, 23165513884, 23174541978, 23182827513, 23190368472, 23197162685, 23203207808, 23208501286, 23213045243, 23216841846,
  23219893143, 23222201020, 23223767411, 23224594211, 23224683999, 23224037993, 23222658020, 23220545869, 23217703292, 23214132004,
  23209833682, 23204809967, 23199062461, 23192592683, 23185402162, 23177492388, 23168864813, 23159520852, 23149461882, 23138689194,
  23127204089, 23115007829, 23102101638, 23088486702, 23074164118, 23059134994, 23043400400, 23026961365, 23009818879, 22991973893,
  22973427317, 22954180022, 22934232784, 22913586393, 22892241598, 22870199106, 22847459583, 22824023653, 22799892572, 22775068114,
  22749550644, 22723340597, 22696438250, 22668843834, 22640557655, 22611579854, 22581910526, 22551550452, 22520499627, 22488757999,
  22456325468, 22423201886, 22389387055, 22354880727, 22319682736, 22283792730, 22247210307, 22209935010, 22171966468, 22133304114,
  22093947326, 22053895570, 22013148107, 21971704584, 21929564290, 21886726301, 21843189631, 21798953231, 21754015987, 21708376879,
  21662034656, 21614987999, 21567235517, 21518775746, 21469607321, 21419728626, 21369137965, 21317833563, 21265813824, 21213076942,
  21159620620, 21105442892, 21050541603, 20994914328, 20938558862, 20881472552, 20823653039, 20765097410, 20705802937, 20645766691,
  20584985607, 20523456519, 20461176101, 20398140855, 20334347164, 20269791259, 20204469210, 20138376936, 20071510137, 20003864517,
  19935435386, 19866217846, 19796206778, 19725396828, 19653782390, 19581357593, 19508116278, 19434051984, 19359157919, 19283427025,
  19206851745, 19129424106, 19051135679, 18971977536, 18891940197, 18811013573, 18729186895, 18646448666, 18562786468, 18478186895,
  18392635396, 18306116074, 18218611444, 18130102063, 18040566088, 17949978609, 17858309928, 17766165598, 17673553543, 17580460383,
  17486867133, 17392781735, 17298201309, 17203216549, 17107653156, 17011591415, 16915028315, 16817960802, 16720385782, 16622300116,
  16523700623, 16424584076, 16324941301, 16224774884, 16124081458, 16022857605, 15921099859, 15818804699, 15715962364, 15612575426,
  15508640203, 15404152970, 15299109919, 15193500728, 15087327956, 14980587639, 14873275721, 14765388094, 14656920583, 14547868944,
  14438228862, 14327989022, 14217151897, 14105712949, 13993667560, 13881011029, 13767738575, 13653933104, 13539662994, 13424746906,
  13309194453, 13192985356, 13076114115, 12958590517, 12840393474, 12721517192, 12602050789, 12481893071, 12361037858, 12239478874,
  12117209682, 11994223726, 11870514328, 11746091786, 11620931938, 11495027662, 11368371642, 11240974432, 11112810353, 10983871614,
  10854168924, 10723675345, 10592440070, 10460416240, 10327575600, 10193909143, 10059407593, 9924061453, 9787881833, 9650837821,
  9512919137, 9374115239, 9234415248, 9093830475, 8952326905, 8809892683, 8666515620, 8522217458, 8376969046, 8230705003,
  8083465876, 7935225192, 7785945837, 7635653671, 7484288533, 7331885847, 7178371217, 7023765845, 6868040939, 6711175676,
  6553154147, 6393952078, 6233543991, 6071910990, 5909029440, 5744874842, 5579423470, 5412643015, 5244529439, 5075027412,
  4904105105, 4731728960, 4557863243, 4382469759, 4205508729, 4026936597, 3846707938, 3664773413, 3481091576, 3295590563,
  3108208575, 2918878584, 2727527069, 2534073340, 2338428971, 2140495402, 1940167071, 1737312884, 1531791877, 1323441946,
  1112073507, 897464038, 679341879, 457375251, 231143689, 0]

private def c171_out : List Nat :=
[0, 152895585, 305188195, 456877714, 607964033, 758447052, 908326678, 1057602826, 1206275419, 1354344386,
  1501809665, 1648671201, 1794928945, 1940582855, 2085632896, 2230079040, 2373921264, 2517159552, 2659793893, 2801824283,
  2943250724, 3084073223, 3224291794, 3363906456, 3502917233, 3641324155, 3779127255, 3916326572, 4052922150, 4188914036,
  4324302283, 4459086947, 4593268087, 4726845769, 4859820060, 4992191032, 5123958760, 5255123323, 5385684803, 5515643285,
  5644998858, 5773751613, 5901901643, 6029449047, 6156393924, 6282736375, 6408476504, 6533614416, 6658150219, 6782084022,
  6905415937, 7028146076, 7150274553, 7271801483, 7392726984, 7513051172, 7632774166, 7751896086, 7870417051, 7988337181,
  8105656597, 8222375420, 8338493771, 8454011771, 8568929540, 8683247199, 8796964867, 8910082663, 9022600706, 9134519114,
  9245838003, 9356557489, 9466677686, 9576198706, 9685120660, 9793443657, 9901167805, 10008293212, 10114819990, 10220748247,
  10326078090, 10430809621, 10534942940, 10638478144, 10741415325, 10843754572, 10945495973, 11046639612, 11147185569, 11247133918,
  11346484730, 11445238069, 11543393996, 11640952566, 11737913830, 11834277831, 11930044608, 12025214194, 12119786617, 12213761896,
  12307140046, 12399921075, 12492104986, 12583691775, 12674681430, 12765073932, 12854869254, 12944067361, 13032668210, 13120671749,
  13208077918, 13294886647, 13381097857, 13466711460, 13551727358, 13636145443, 13719965596, 13803187688, 13885811581, 13967837122,
  14049264148, 14130092485, 14210321945, 14289952327, 14368983418, 14447414992, 14525246807, 14602478608, 14679110125, 14755141073,
  14830571150, 14905400039, 14979627405, 15053252896, 15126276142, 15198696755, 15270514326, 15341728427, 15412338610, 15482344406,
  15551745322, 15620540842, 15688730426, 15756313509, 15823289500, 15889657780, 15955417700, 16020568583, 16085109720, 16149040369,
  16212359753, 16275067058, 16337161432, 16398641981, 16459507767, 16519757807, 16579391068, 16638406462, 16696802846, 16754579013,
  16811733688, 16868265521, 16924173078, 16979454833, 17034109151, 17088134266, 17141531601, 17194302559, 17246448525, 17297971226,
  17348872537, 17399153772, 17448816226, 17497861150, 17546289802, 17594103423, 17641303234, 17687890439, 17733866198, 17779231679,
  17823988030, 17868136382, 17911677847, 17954613493, 17996944342, 18038671452, 18079795917, 18120318703, 18160240730, 18199563010,
  18238286509, 18276412202, 18313941186, 18350874340, 18387212498, 18422956504, 18458107239, 18492665508, 18526632097, 18560007774,
  18592793287, 18624989366, 18656596750, 18687616159, 18718048265, 18747893720, 18777153186, 18805827306, 18833916767, 18861422172,
  18888344010, 18914682814, 18940439096, 18965613896, 18990207229, 19014219579, 19037651410, 19060503164, 19082775264, 19104468111,
  19125582085, 19146117546, 19166074798, 19185454157, 19204255918, 19222480356, 19240127721, 19257198244, 19273692096, 19289609461,
  19304950503, 19319715361, 19333904152, 19347516931, 19360553769, 19373014712, 19384899783, 19396208981, 19406942279, 19417099627,
  19426680949, 19435686103, 19444114963, 19451967378, 19459243169, 19465942132, 19472064035, 19477609133, 19482578079, 19486970461,
  19490785928, 19494024009, 19496684207, 19498766082, 19500269076, 19501192598, 19501536583, 19501300374, 19500483282, 19499084585,
  19497103528, 19494539321, 19491391141, 19487658228, 19483339687, 19478434586, 19472941955, 19466860892, 19460190350, 19452929242,
  19445076550, 19436631105, 19427592032, 19417958187, 19407728268, 19396900927, 19385474769, 19373448354, 19360820313, 19347589105,
  19333753137, 19319310766, 19304260292, 19288600093, 19272328356, 19255443210, 19237942724, 19219825105, 19201088399, 19181730282,
  19161748680, 19141141377, 19119905952, 19098040149, 19075541374, 19052407255, 19028634999, 19004221953, 18979165310, 18953462158,
  18927109509, 18900104251, 18872443140, 18844122840, 18815139897, 18785490734, 18755171654, 18724178794, 18692508290, 18660155975,
  18627117521, 18593388429, 18558964015, 18523839401, 18488009504, 18451469014, 18414212387, 18376233821, 18337527307, 18298086448,
  18257904523, 18216974457, 18175288785, 18132839613, 18089618575, 18045616774, 18000824747, 17955232316, 17908828534, 17861601567,
  17813538535, 17764625324, 17714846301, 17664183962, 17612618407, 17560125689, 17507246902, 17453980314, 17400324185, 17346338354,
  17292050066, 17237364901, 17182281056, 17126792442, 17070901484, 17014606323, 16957905079, 16900795851, 16843272332, 16785336973,
  16726987814, 16668222872, 16609040146, 16549433091, 16489395076, 16428933145, 16368054424, 16306738301, 16244977918, 16182789823,
  16120167123, 16057112358, 15993647218, 15929735927, 15865371341, 15800555951, 15735297186, 15669582840, 15603410483, 15536777646,
  15469681852, 15402120582, 15334096389, 15265606725, 15196643836, 15127205066, 15057293003, 14986904958, 14916048852, 14844711302,
  14772873321, 14700542849, 14627717002, 14554486472, 14480676956, 14406368737, 14331558801, 14256244091, 14180421510, 14104087916,
  14027240124, 13949874904, 13871983079, 13793567232, 13714623992, 13635149938, 13555141600, 13474595454, 13393501735, 13311863011,
  13229675597, 13146935764, 13063639700, 12979777078, 12895350454, 12810355859, 12724789234, 12638646466, 12551923375, 12464615714,
  12376719161, 12288222398, 12199127893, 12109431103, 12019127404, 11928212091, 11836680378, 11744615165, 11652084825, 11558908013,
  11465094336, 11370623510, 11275490028, 11179703671, 11083243345, 10986103250, 10888372496, 10789949884, 10690829226, 10591004238,
  10490468477, 10389215378, 10287238257, 10184547403, 10081118646, 9976944856, 9872018708, 9766350748, 9659915286, 9552704523,
  9444729158, 9335962243, 9226452960, 9116154440, 9005038416, 8893095872, 8780317518, 8666693846, 8552235953, 8436912914,
  8320714435, 8203629961, 8085648598, 7966781642, 7846995063, 7726276989, 7604615215, 7482031465, 7358496570, 7233945129,
  7108417670, 6981887699, 6854318081, 6725734651, 6596077226, 6465381205, 6333572166, 6200671283, 6066649735, 5931486669,
  5795166143, 5657663849, 5518954274, 5379018482, 5237832798, 5095372679, 4951614355, 4806525465, 4660101920, 4512288332,
  4363052811, 4212361733, 4060179292, 3906467216, 3751185640, 3594290916, 3435737516, 3275475988, 3113464760, 2949631829,
  2783915237, 2616247777, 2446555723, 2274758149, 2100766354, 1924481452, 1745797491, 1564582899, 1380696115, 1193974268,
  1004226750, 811229607, 614709031, 414329661, 209663869, 0]

private def c172_m0 : List Nat :=
[0, 150845483, 301097009, 450754516, 599817948, 748287256, 896162399, 1043443341, 1190130054, 1336222515,
  1481720708, 1626624623, 1770934255, 1914649605, 2057770681, 2200297494, 2342230063, 2483568410, 2624312563, 2764462554,
  2904018423, 3042980213, 3181347972, 3319121752, 3456301610, 3592887605, 3728879803, 3864278271, 3999083081, 4133294308,
  4266912032, 4399936334, 4532367300, 4664205018, 4795449579, 4926101078, 5056159612, 5185625281, 5314498187, 5442778434,
  5570466128, 5697561381, 5824064304, 5949975008, 6075293608, 6200020220, 6324154961, 6447697950, 6570649307, 6693009153,
  6814777610, 6935954800, 7056540847, 7176535875, 7295940008, 7414753372, 7532976091, 7650608290, 7767650094, 7884101628,
  7999963017, 8115234384, 8229915853, 8344007546, 8457509585, 8570422091, 8682745183, 8794478980, 8905623599, 9016179156,
  9126145764, 9235523536, 9344312581, 9452513008, 9560124923, 9667148432, 9773583644, 9879430666, 9984689600, 10089360547,
  10193443603, 10296938861, 10399846409, 10502166332, 10603898714, 10705043634, 10805601166, 10905571380, 11004954340, 11103750106,
  11201958732, 11299580268, 11396614757, 11493062236, 11588922738, 11684196288, 11778882907, 11872982607, 11966495396, 12059421273,
  12151760233, 12243512264, 12334677346, 12425255452, 12515246546, 12604650584, 12693467514, 12781697276, 12869339800, 12956395007,
  13042862808, 13128743106, 13214035793, 13298740751, 13382857851, 13466386955, 13549327914, 13631680566, 13713444737, 13794620243,
  13875206885, 13955204453, 14034612722, 14113431456, 14191660403, 14269299297, 14346347858, 14422805789, 14498672779, 14573948499,
  14648632604, 14722724732, 14796224502, 14869131515, 14941445352, 15013165574, 15084291723, 15154823319, 15224759859, 15294100818,
  15362845645, 15430993766, 15498544578, 15565497454, 15631851735, 15697606735, 15762761736, 15827315986, 15891268700, 15954619055,
  16017366191, 16079509206, 16141047155, 16201979048, 16262303844, 16322020450, 16381127716, 16439624430, 16497509312, 16554781008,
  16611438082, 16667479004, 16722902138, 16777705719, 16831891114, 16885459673, 16938412728, 16990751592, 17042477919, 17093593512,
  17144099614, 17193997451, 17243288206, 17291973070, 17340053215, 17387529796, 17434403950, 17480676771, 17526349360, 17571422801,
  17615898161, 17659776488, 17703058786, 17745746014, 17787839168, 17829339278, 17870247249, 17910563941, 17950290305, 17989427247,
  18027975681, 18065936643, 18103310954, 18140099390, 18176302736, 18211921816, 18246957378, 18281410152, 18315280849, 18348570162,
  18381278764, 18413407340, 18444956557, 18475927031, 18506319360, 18536134154, 18565372004, 18594033542, 18622119320, 18649629776,
  18676565391, 18702926628, 18728714473, 18753928894, 18778570325, 18802639180, 18826135854, 18849060720, 18871414132, 18893196423,
  18914407905, 18935048835, 18955119484, 18974620100, 18993550912, 19011912127, 19029703929, 19046926445, 19063579817, 19079664163,
  19095179580, 19110126141, 19124503860, 19138312766, 19151552863, 19164224132, 19176326531, 19187859993, 19198824427, 19209219718,
  19219045685, 19228302163, 19236988962, 19245105865, 19252652629, 19259628985, 19266035148, 19271871729, 19277138281, 19281834415,
  19285959627, 19289513384, 19292495212, 19294904518, 19296740678, 19298003591, 19298692567, 19298806884, 19298345789, 19297308494,
  19295694179, 19293501990, 19290731136, 19287380692, 19283449696, 19278937149, 19273842119, 19268163530, 19261900268, 19255051287,
  19247615389, 19239591672, 19230978964, 19221775936, 19211981215, 19201593382, 19190610971, 19179032588, 19166856669, 19154081598,
  19140705707, 19126727274, 19112144654, 19096956013, 19081159459, 19064753040, 19047734941, 19030103188, 19011855439, 18992989601,
  18973503439, 18953394514, 18932660554, 18911298948, 18889307307, 18866682822, 18843422826, 18819524497, 18794984910, 18769801064,
  18743969834, 18717487964, 18690352108, 18662558802, 18634104459, 18604985374, 18575197676, 18544737492, 18513600651, 18481782820,
  18449279495, 18416085992, 18382197429, 18347608723, 18312314565, 18276309414, 18239587472, 18202142734, 18163968811, 18125058991,
  18085406210, 18045003017, 18003841533, 17961913410, 17919209773, 17875721183, 17831437490, 17786347781, 17740440259, 17693702088,
  17646119205, 17597676035, 17548355145, 17498136717, 17446996910, 17395472739, 17343562498, 17291264456, 17238576873, 17185559588,
  17132239847, 17078523229, 17024407931, 16969887864, 16914965453, 16859638839, 16803906142, 16747765461, 16691210489, 16634243677,
  16576863064, 16519066669, 16460852490, 16402213981, 16343144513, 16283651128, 16223740953, 16163393377, 16102601541, 16041381992,
  15979727839, 15917641621, 15855145028, 15792202283, 15728806243, 15664959400, 15600669181, 15535923381, 15470719571, 15405055281,
  15338928034, 15272335310, 15205279664, 15137758546, 15069764204, 15001293981, 14932350464, 14862930966, 14793043406, 14722674403,
  14651804969, 14580443044, 14508585743, 14436323760, 14363482791, 14290143119, 14216301730, 14141955567, 14067101532, 13991736484,
  13915857239, 13839460566, 13762537288, 13685089988, 13607115295, 13528609788, 13449569997, 13369992398, 13289867226, 13209197049,
  13127978182, 13046206896, 12963879378, 12880985303, 12797527226, 12713501178, 12628903100, 12543728879, 12457974335, 12371635220,
  12284707214, 12197178998, 12109053040, 12020324797, 11930989645, 11841042879, 11750479712, 11659383046, 11567821252, 11475612987,
  11382767857, 11289265578, 11195100643, 11100282833, 11004791054, 10908619506, 10811857299, 10714403233, 10616251121, 10517394680,
  10417827465, 10317542913, 10216534339, 10114812032, 10012351822, 9909146579, 9805188978, 9700489564, 9595022649, 9488780433,
  9381773615, 9273975247, 9165434511, 9056104538, 8945957061, 8834983064, 8723173257, 8610518131, 8497028784, 8382674292,
  8267444360, 8151328433, 8034315617, 7916417208, 7797599176, 7677849649, 7557156422, 7435541218, 7312974870, 7189391975,
  7064833063, 6939271639, 6812670567, 6685055684, 6556366806, 6426639332, 6295798840, 6163866504, 6030813503, 5896618984,
  5761267005, 5624733258, 5486992229, 5348024984, 5207807847, 5066316275, 4923526497, 4779406154, 4633951156, 4487106115,
  4338839141, 4189116610, 4037902716, 3885159187, 3730846158, 3574919981, 3417335127, 3258042146, 3096999465, 2934135080,
  2769387035, 2602688122, 2433964615, 2263135588, 2090112340, 1914795985, 1737080571, 1556834526, 1373916289, 1188162989,
  999384018, 807355422, 611803392, 412392568, 208695322, 0]

private def c172_out : List Nat :=
[0, 150844903, 301095852, 450752785, 599815646, 748284386, 896158963, 1043439342, 1190125495, 1336217399,
  1481715038, 1626618401, 1770927484, 1914642288, 2057762821, 2200289094, 2342221125, 2483558937, 2624302558, 2764452021,
  2904007365, 3042968633, 3181335873, 3319109137, 3456288481, 3592873966, 3728865656, 3864263619, 3999067927, 4133278656,
  4266895884, 4399919693, 4532350169, 4664187400, 4795431477, 4926082495, 5056140551, 5185605745, 5314478179, 5442757958,
  5570445187, 5697539978, 5824042442, 5949952690, 6075270838, 6199997001, 6324131296, 6447673842, 6570624759, 6692984168,
  6814752190, 6935928949, 7056514568, 7176509171, 7295912883, 7414725828, 7532948131, 7650579918, 7767621313, 7884072441,
  7999933427, 8115204394, 8229885466, 8343976765, 8457478413, 8570390531, 8682713239, 8794446655, 8905590897, 9016146079,
  9126112316, 9235489720, 9344278400, 9452478465, 9560090021, 9667113174, 9773548033, 9879394705, 9984653293, 10089323897,
  10193406613, 10296901534, 10399808749, 10502128342, 10603860397, 10705004993, 10805562204, 10905532100, 11004914746, 11103710201,
  11201918519, 11299539749, 11396573936, 11493021117, 11588881323, 11684154581, 11778840910, 11872940324, 11966452829, 12059378426,
  12151717109, 12243468866, 12334633678, 12425211517, 12515202347, 12604606124, 12693422796, 12781652303, 12869294575, 12956349533,
  13042817088, 13128697143, 13213989590, 13298694312, 13382811179, 13466340053, 13549280785, 13631633213, 13713397163, 13794572451,
  13875158878, 13955156234, 14034564295, 14113382824, 14191611569, 14269250264, 14346298628, 14422756366, 14498623166, 14573898699,
  14648582620, 14722674567, 14796174159, 14869080996, 14941394661, 15013114714, 15084240697, 15154772130, 15224708510, 15294049312,
  15362793985, 15430941954, 15498492618, 15565445348, 15631799487, 15697554348, 15762709212, 15827263329, 15891215913, 15954566141,
  16017313153, 16079456047, 16140993878, 16201925655, 16262250338, 16321966834, 16381073993, 16439570603, 16497455384, 16554726982,
  16611383961, 16667424791, 16722847835, 16777651329, 16831836640, 16885405118, 16938358094, 16990696882, 17042423136, 17093538659,
  17144044694, 17193942467, 17243233161, 17291917966, 17339998055, 17387474582, 17434348685, 17480621457, 17526294001, 17571367400,
  17615842720, 17659721009, 17703003271, 17745690467, 17787783591, 17829283674, 17870191620, 17910508290, 17950234634, 17989371558,
  18027919977, 18065880926, 18103255227, 18140043655, 18176246996, 18211866073, 18246901635, 18281354411, 18315225112, 18348514431,
  18381223042, 18413351629, 18444900859, 18475871348, 18506263695, 18536078509, 18565316381, 18593977944, 18622063749, 18649574234,
  18676509881, 18702871151, 18728659032, 18753873490, 18778514960, 18802583857, 18826080575, 18849005487, 18871358947, 18893141288,
  18914352822, 18934993806, 18955064511, 18974565186, 18993496059, 19011857336, 19029649202, 19046871785, 19063525225, 19079609641,
  19095125130, 19110071766, 19124449562, 19138258546, 19151498723, 19164170074, 19176272557, 19187806105, 19198770627, 19209166007,
  19218992066, 19228248637, 19236935531, 19245052530, 19252599392, 19259575848, 19265982113, 19271818798, 19277085455, 19281781696,
  19285907017, 19289460884, 19292442824, 19294852244, 19296688520, 19297951550, 19298640645, 19298755083, 19298294110, 19297256939,
  19295642750, 19293450688, 19290679963, 19287329649, 19283398785, 19278886371, 19273791476, 19268113024, 19261849900, 19255001058,
  19247565302, 19239541728, 19230929164, 19221726282, 19211931709, 19201544025, 19190561765, 19178983534, 19166807768, 19154032851,
  19140657116, 19126678841, 19112096381, 19096907901, 19081111509, 19064705253, 19047687319, 19030055732, 19011808151, 18992942482,
  18973456490, 18953347737, 18932613950, 18911252518, 18889261052, 18866636744, 18843376926, 18819478777, 18794939371, 18769755707,
  18743924660, 18717442975, 18690307306, 18662514188, 18634060033, 18604941138, 18575153631, 18544693640, 18513556993, 18481739357,
  18449236229, 18416042923, 18382154559, 18347566053, 18312272096, 18276267147, 18239545409, 18202100876, 18163927159, 18125017546,
  18085364973, 18044961989, 18003800715, 17961872803, 17919169378, 17875681001, 17831397523, 17786308030, 17740400725, 17693662773,
  17646080109, 17597637159, 17548316490, 17498098284, 17446958701, 17395434753, 17343524736, 17291226918, 17238539559, 17185522498,
  17132202981, 17078486586, 17024371511, 16969851667, 16914929480, 16859603090, 16803870616, 16747730159, 16691175410, 16634208821,
  16576828432, 16519032260, 16460818304, 16402180019, 16343110774, 16283617613, 16223707662, 16163360309, 16102568697, 16041349372,
  15979695443, 15917609448, 15855113078, 15792170557, 15728774741, 15664928122, 15600638127, 15535892551, 15470688964, 15405024898,
  15338897875, 15272305375, 15205249952, 15137729058, 15069734939, 15001264939, 14932321646, 14862902371, 14793015035, 14722646255,
  14651777045, 14580415343, 14508558266, 14436296506, 14363455760, 14290116312, 14216275146, 14141929206, 14067075395, 13991710571,
  13915831549, 13839435100, 13762512045, 13685064969, 13607090499, 13528585216, 13449545648, 13369968272, 13289843323, 13209173369,
  13127954725, 13046183662, 12963856368, 12880962516, 12797504662, 12713478838, 12628880983, 12543706985, 12457952664, 12371613773,
  12284685991, 12197157998, 12109032264, 12020304244, 11930969316, 11841022774, 11750459831, 11659363388, 11567801818, 11475593776,
  11382748870, 11289246814, 11195082102, 11100264515, 11004772959, 10908601634, 10811839650, 10714385808, 10616233920, 10517377703,
  10417810712, 10317526384, 10216518033, 10114795950, 10012335963, 9909130943, 9805173565, 9700474375, 9595007684, 9488765692,
  9381759097, 9273960952, 9165420440, 9056090690, 8945943437, 8834969663, 8723160079, 8610505177, 8497016054, 8382661785,
  8267432076, 8151316373, 8034303780, 7916405594, 7797587785, 7677838481, 7557145477, 7435530497, 7312964372, 7189381701,
  7064823012, 6939261812, 6812660964, 6685046305, 6556357650, 6426630399, 6295790131, 6163858018, 6030805241, 5896610945,
  5761259189, 5624725665, 5486984860, 5348017838, 5207800924, 5066309575, 4923520021, 4779399901, 4633945126, 4487100308,
  4338833557, 4189111249, 4037897578, 3885154272, 3730841466, 3574915512, 3417330882, 3258038124, 3096995666, 2934131505,
  2769383683, 2602684994, 2433961710, 2263132907, 2090109883, 1914793751, 1737078560, 1556832739, 1373914725, 1188161648,
  999382900, 807354527, 611802721, 412392121, 208695099, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 505 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 375 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 92427081 93143570 1000000 tailC_130_1024 375 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 237642881483 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    237642881483 * 716489 ^ 80 ≤ 1 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 505, (runPrimalTours 505 130 1024 80 (gsInitList180 505)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 505) (b := 130) (epsP := 1024) (s_sub_b := 375) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 92427081) (bp := 93143570) (p := 716489) (q := 1000000)
    (D := 1000000000) (A := 237642881483) (B := 1) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 505 171 44000 6 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 334) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 505 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 333) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 505 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 333) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 505 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 505 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 505 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 505 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 505 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 505 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 505 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 505 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 150844901 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 505 W14_D_FIN W14_EPS_172 (runCone 505 w14OuterCone c172_out) = 150844901 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 150844901 D24 (896182 * 896182) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 505 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 505 505 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 505 505 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 505, (gsSchedUQ24_180 505 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 505 w14OuterStages = (runPrimalTours 505 172 W14_EPS_172 23 (runPrimalTours 505 171 W14_EPS_172 6 (runPrimalTours 505 130 W14_EPS_PRE 80 (gsInitList180 505)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 505 w14OuterStages = (runPrimalTours 505 172 44000 23 (runPrimalTours 505 171 44000 6 (runPrimalTours 505 130 1024 80 (gsInitList180 505)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 505, (runPrimalTours 505 171 44000 6 (runPrimalTours 505 130 1024 80 (gsInitList180 505))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 505 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 505) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 505) (le_refl 505)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 505) (le_refl 505)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 150844901 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 505 W14_D_FIN W14_EPS_172
            (runCone 505 w14OuterCone (gsSchedUQ24_180 505 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 505 W14_D_FIN W14_EPS_172 (runCone 505 w14OuterCone c172_out) := hmono_n
      _ = 150844901 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((150844901 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((896182 * 896182 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
