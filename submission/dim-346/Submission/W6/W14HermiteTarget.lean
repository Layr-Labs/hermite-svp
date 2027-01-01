import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 346` Hermite Multiplier (`gamma = 22520644 / 1000000 = 22.520644`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x13` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `104503009` (`gamma_exact = 22.520643 <= 22.520644`).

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
def W14_GAMMA_NUM : Nat := 22520644
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 13 W14_EPS_172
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
[0, 871431360, 1737810944, 2599138752, 3455414784, 4306639040, 5152811520, 5993932224, 6830001152, 7661018304,
  8486983680, 9307897280, 10123759104, 10934569152, 11740327424, 12541033920, 13336688640, 14127291584, 14912842752, 15693342144,
  16468789760, 17239185600, 18004529664, 18764821952, 19520062464, 20270251200, 21015388160, 21755473344, 22490506752, 23220488384,
  23945418240, 24665296320, 25380122624, 26089897152, 26794619904, 27494290880, 28188910080, 28878477504, 29562993152, 30242457024,
  30916869120, 31586229440, 32250537984, 32909794752, 33563999744, 34213152960, 34857254400, 35496304064, 36130301952, 36759248064,
  37383142400, 38001984960, 38615775744, 39224514752, 39828201984, 40426837440, 41020421120, 41608953024, 42192433152, 42770861504,
  43344238080, 43912562880, 44475835904, 45034057152, 45587226624, 46135344320, 46678410240, 47216424384, 47749386752, 48277297344,
  48800156160, 49317963200, 49830718464, 50338421952, 50841073664, 51338673600, 51831221760, 52318718144, 52801162752, 53278555584,
  53750896640, 54218185920, 54680423424, 55137609152, 55589743104, 56036825280, 56478855680, 56915834304, 57347761152, 57774636224,
  58196459520, 58613231040, 59024950784, 59431618752, 59833234944, 60229799360, 60621312000, 61007772864, 61389181952, 61765539264,
  62136844800, 62503098560, 62864300544, 63220450752, 63571549184, 63917595840, 64258590720, 64594533824, 64925425152, 65251264704,
  65572052480, 65887788480, 66198472704, 66504105152, 66804685824, 67100214720, 67390691840, 67676117184, 67956490752, 68231812544,
  68502082560, 68767300800, 69027467264, 69282581952, 69532644864, 69777656000, 70017615360, 70252522944, 70482378752, 70707182784,
  70926935040, 71141635520, 71351284224, 71555881152, 71755426304, 71949919680, 72139361280, 72323751104, 72503089152, 72677375424,
  72846609920, 73010792640, 73169923584, 73324002752, 73473030144, 73617005760, 73755929600, 73889801664, 74018621952, 74142390464,
  74261107200, 74374772160, 74483385344, 74586946752, 74685456384, 74778914240, 74867320320, 74950674624, 75028977152, 75102227904,
  75170426880, 75233574080, 75291669504, 75344713152, 75392705024, 75435645120, 75473533440, 75506369984, 75534154752, 75556887744,
  75574568960, 75587198400, 75594776064, 75597301952, 75594776064, 75587198400, 75574568960, 75556887744, 75534154752, 75506369984,
  75473533440, 75435645120, 75392705024, 75344713152, 75291669504, 75233574080, 75170426880, 75102227904, 75028977152, 74950674624,
  74867320320, 74778914240, 74685456384, 74586946752, 74483385344, 74374772160, 74261107200, 74142390464, 74018621952, 73889801664,
  73755929600, 73617005760, 73473030144, 73324002752, 73169923584, 73010792640, 72846609920, 72677375424, 72503089152, 72323751104,
  72139361280, 71949919680, 71755426304, 71555881152, 71351284224, 71141635520, 70926935040, 70707182784, 70482378752, 70252522944,
  70017615360, 69777656000, 69532644864, 69282581952, 69027467264, 68767300800, 68502082560, 68231812544, 67956490752, 67676117184,
  67390691840, 67100214720, 66804685824, 66504105152, 66198472704, 65887788480, 65572052480, 65251264704, 64925425152, 64594533824,
  64258590720, 63917595840, 63571549184, 63220450752, 62864300544, 62503098560, 62136844800, 61765539264, 61389181952, 61007772864,
  60621312000, 60229799360, 59833234944, 59431618752, 59024950784, 58613231040, 58196459520, 57774636224, 57347761152, 56915834304,
  56478855680, 56036825280, 55589743104, 55137609152, 54680423424, 54218185920, 53750896640, 53278555584, 52801162752, 52318718144,
  51831221760, 51338673600, 50841073664, 50338421952, 49830718464, 49317963200, 48800156160, 48277297344, 47749386752, 47216424384,
  46678410240, 46135344320, 45587226624, 45034057152, 44475835904, 43912562880, 43344238080, 42770861504, 42192433152, 41608953024,
  41020421120, 40426837440, 39828201984, 39224514752, 38615775744, 38001984960, 37383142400, 36759248064, 36130301952, 35496304064,
  34857254400, 34213152960, 33563999744, 32909794752, 32250537984, 31586229440, 30916869120, 30242457024, 29562993152, 28878477504,
  28188910080, 27494290880, 26794619904, 26089897152, 25380122624, 24665296320, 23945418240, 23220488384, 22490506752, 21755473344,
  21015388160, 20270251200, 19520062464, 18764821952, 18004529664, 17239185600, 16468789760, 15693342144, 14912842752, 14127291584,
  13336688640, 12541033920, 11740327424, 10934569152, 10123759104, 9307897280, 8486983680, 7661018304, 6830001152, 5993932224,
  5152811520, 4306639040, 3455414784, 2599138752, 1737810944, 871431360, 0]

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
[0, 125699736, 250680249, 374941745, 498484429, 621308507, 743414185, 864801669, 985471165, 1105422882,
  1224657028, 1343173808, 1460973427, 1578056085, 1694421980, 1810071306, 1925004255, 2039221015, 2152721768, 2265506692,
  2377575961, 2488929743, 2599568200, 2709491488, 2818699757, 2927193153, 3034971815, 3142035875, 3248385454, 3354020667,
  3458941617, 3563148400, 3666641100, 3769419792, 3871484539, 3972835392, 4073472391, 4173395564, 4272604925, 4371100475,
  4468882202, 4565950080, 4662304067, 4757944105, 4852870119, 4947082018, 5040579693, 5133363017, 5225431845, 5316786010,
  5407425326, 5497349586, 5586558561, 5675052000, 5762829627, 5849891141, 5936236218, 6021864505, 6106775622, 6190969162,
  6274444686, 6357201727, 6439239784, 6520558323, 6601156775, 6681034534, 6760190955, 6838625354, 6916337004, 6993325133,
  7069588925, 7145127514, 7219939983, 7294025361, 7367382620, 7440010670, 7511908358, 7583074461, 7653507684, 7723206652,
  7792169905, 7860395893, 7927882964, 7994629357, 8060633191, 8125892449, 8190404961, 8254168383, 8317180160, 8379442416,
  8440957318, 8501726914, 8561753090, 8621037780, 8679582879, 8737390966, 8794463259, 8850801585, 8906407733, 8961283455,
  9015430466, 9068850443, 9121545027, 9173515820, 9224764341, 9275292119, 9325100644, 9374191368, 9422565706, 9470225035,
  9517170646, 9563403840, 9608925879, 9653737987, 9697841350, 9741237065, 9783926240, 9825909944, 9867189208, 9907765021,
  9947638334, 9986810057, 10025281061, 10063052122, 10100124030, 10136497534, 10172173341, 10207152117, 10241434486, 10275021704,
  10307915545, 10340116374, 10371624626, 10402440577, 10432564460, 10461996580, 10490737078, 10518786049, 10546144274, 10572811747,
  10598788418, 10624074186, 10648668903, 10672572371, 10695784342, 10718304650, 10740132943, 10761268819, 10781711821, 10801461578,
  10820517523, 10838879034, 10856545577, 10873516413, 10889791189, 10905369194, 10920249504, 10934431133, 10947913032, 10960694087,
  10972773278, 10984149354, 10994820996, 11004786813, 11014045341, 11022595215, 11030434819, 11037562457, 11043976354, 11049674914,
  11054656331, 11058918308, 11062458879, 11065275888, 11067366912, 11068729745, 11069361734, 11069260520, 11068423190, 11066847016,
  11064529069, 11061466284, 11057655495, 11053093376, 11047776428, 11041701036, 11034863430, 11027259680, 11018885705, 11009737205,
  10999809884, 10989099052, 10977599811, 10965307042, 10952215391, 10938319252, 10923612754, 10908089738, 10891743743, 10874567977,
  10856555382, 10837698401, 10817989061, 10797418933, 10775979089, 10753660049, 10730451724, 10706343345, 10681323415, 10655379516,
  10628498242, 10600665042, 10571864019, 10542077687, 10511286605, 10479468929, 10446599748, 10412649366, 10378223335, 10343329579,
  10307954717, 10272079766, 10235712667, 10198850540, 10161584079, 10123738985, 10085395543, 10046550742, 10007201528, 9967344807,
  9926977440, 9886096246, 9844697998, 9802773522, 9760325404, 9717350277, 9673844723, 9629805276, 9585228415, 9540104379,
  9494435739, 9448218815, 9401449881, 9354125129, 9306234237, 9257779764, 9208757746, 9159164127, 9108994799, 9058245587,
  9006912247, 8954990464, 8902468923, 8849350097, 8795629448, 8741302358, 8686364126, 8630809971, 8574722799, 8518170988,
  8460973199, 8403139045, 8344648247, 8285495305, 8225690006, 8165211262, 8104053279, 8042305174, 7979865755, 7916728841,
  7852888156, 7788337263, 7723069606, 7657078507, 7590374264, 7522932715, 7454746738, 7385809017, 7316130106, 7245684326,
  7174463886, 7102479495, 7029704215, 6956187239, 6881881708, 6806759366, 6730811208, 6654027957, 6576400116, 6497938795,
  6418613082, 6338412697, 6257327098, 6175345406, 6092478931, 6008693660, 5923977737, 5838318973, 5751739110, 5664208997,
  5575663252, 5486142424, 5395620039, 5304058983, 5211485116, 5117838277, 5023153890, 4927357559, 4830470486, 4732463879,
  4633316915, 4533013685, 4431529915, 4328840127, 4224925425, 4119762174, 4013325874, 3905592801, 3796530645, 3686135368,
  3574351640, 3461147632, 3346489786, 3230342368, 3112667183, 2993424451, 2872570618, 2750060258, 2625844032, 2499880493,
  2372097779, 2242434090, 2110822398, 1977189182, 1841453752, 1703527682, 1563312411, 1420702379, 1275566491, 1127763783,
  977132151, 823482011, 666590841, 506186981, 341938652, 173425389, 0]

private def eVec130 : List Nat :=
[0, 15905602, 31689452, 47351051, 62889918, 78305583, 93597593, 108765509, 123808906, 138727371,
  153520508, 168187931, 182729270, 197144168, 211432278, 225593271, 239626825, 253532633, 267310403, 280959849,
  294480703, 307872704, 321135606, 334269173, 347273180, 360147413, 372891670, 385505759, 397989499, 410342719,
  422565259, 434656969, 446617709, 458447348, 470145766, 481712852, 493148506, 504452634, 515625154, 526665992,
  537575083, 548352372, 558997811, 569511360, 579892990, 590142678, 600260411, 610246181, 620099992, 629821852,
  639411779, 648869798, 658195941, 667390248, 676452765, 685383546, 694182653, 702850152, 711386118, 719790632,
  728063783, 736205663, 744216373, 752096021, 759844718, 767462583, 774949741, 782306322, 789532463, 796628306,
  803593997, 810429690, 817135543, 823711719, 830158387, 836475720, 842663898, 848723103, 854653524, 860455355,
  866128792, 871674039, 877091302, 882380792, 887542725, 892577321, 897484804, 902265401, 906919345, 911447610,
  915851162, 920130962, 924287961, 928323103, 932237326, 936031561, 939706730, 943263749, 946703526, 950026965,
  953234959, 956328396, 959308159, 962175121, 964930150, 967574107, 970107846, 972532216, 974848057, 977056205,
  979157487, 981152727, 983042738, 984828332, 986510311, 988089473, 989566607, 990942500, 992217929, 993393668,
  994470484, 995449136, 996330381, 997114968, 997803641, 998397136, 998896186, 999301519, 999613854, 999833906,
  999962387, 1000000000, 999947444, 999805413, 999574595, 999255674, 998849326, 998356224, 997777036, 997112424,
  996363045, 995529551, 994612588, 993612801, 992530824, 991367291, 990122828, 988798059, 987393601, 985910067,
  984348066, 982708200, 980991069, 979197268, 977327386, 975382008, 973361715, 971267083, 969098684, 966857086,
  964542852, 962156540, 959698704, 957169896, 954570661, 951901540, 949163071, 946355789, 943480221, 940536894,
  937526328, 934449041, 931305546, 928096352, 924821965, 921482886, 918079613, 914612640, 911082456, 907489548,
  903834398, 900117485, 896339285, 892500268, 888600903, 884641653, 880622980, 876545340, 872409187, 868214971,
  863963139, 859654134, 855288396, 850866361, 846388462, 841855129, 837266788, 832623863, 827926773, 823175936,
  818371764, 813514667, 808605054, 803643327, 798629888, 793565134, 788449461, 783283259, 778066918, 772800823,
  767485358, 762120901, 756707830, 751246518, 745737337, 740180655, 734576837, 728926246, 723275655, 717625064,
  711974473, 706323882, 700673291, 695022700, 689372109, 683721518, 678070927, 672420336, 666769745, 661119154,
  655468563, 649817972, 644167381, 638516790, 632866199, 627215608, 621565017, 615914426, 610263835, 604613244,
  598962653, 593312062, 587661471, 582010880, 576360289, 570709698, 565059107, 559408516, 553757925, 548107334,
  542456743, 536806152, 531155561, 525504970, 519854379, 514203788, 508553197, 502902606, 497252015, 491601424,
  485950833, 480300242, 474649651, 468999060, 463348469, 457697878, 452047287, 446396696, 440746105, 435095514,
  429444923, 423794332, 418143741, 412493150, 406842559, 401191968, 395541377, 389890786, 384240195, 378589604,
  372939013, 367288422, 361637831, 355987240, 350336649, 344686058, 339035467, 333384876, 327734285, 322083694,
  316433103, 310782512, 305131921, 299481330, 293830739, 288180148, 282529557, 276878966, 271228375, 265577784,
  259927193, 254276602, 248626011, 242975420, 237324829, 231674238, 226023647, 220373056, 214722465, 209071874,
  203421283, 197770692, 192120101, 186469510, 180818919, 175168328, 169517737, 163867146, 158216555, 152565964,
  146915373, 141264782, 135614191, 129963600, 124313009, 118662418, 113011827, 107361236, 101710645, 96060054,
  90409463, 84758872, 79108281, 73457690, 67807099, 62156508, 56505917, 50855326, 45204735, 39554144,
  33903552, 28252960, 22602368, 16951776, 11301184, 5650592, 0]

private def u130 : List Nat :=
[0, 125699737, 250680250, 374941746, 498484430, 621308508, 743414186, 864801670, 985471166, 1105422883,
  1224657029, 1343173809, 1460973428, 1578056086, 1694421981, 1810071307, 1925004256, 2039221016, 2152721769, 2265506693,
  2377575962, 2488929744, 2599568201, 2709491489, 2818699758, 2927193154, 3034971816, 3142035876, 3248385455, 3354020668,
  3458941618, 3563148401, 3666641101, 3769419793, 3871484540, 3972835393, 4073472392, 4173395565, 4272604926, 4371100476,
  4468882203, 4565950081, 4662304068, 4757944106, 4852870120, 4947082019, 5040579694, 5133363018, 5225431846, 5316786011,
  5407425327, 5497349587, 5586558562, 5675052001, 5762829628, 5849891142, 5936236219, 6021864506, 6106775623, 6190969163,
  6274444687, 6357201728, 6439239785, 6520558324, 6601156776, 6681034535, 6760190956, 6838625355, 6916337005, 6993325134,
  7069588926, 7145127515, 7219939984, 7294025362, 7367382621, 7440010671, 7511908359, 7583074462, 7653507685, 7723206653,
  7792169906, 7860395894, 7927882965, 7994629358, 8060633192, 8125892450, 8190404962, 8254168384, 8317180161, 8379442417,
  8440957319, 8501726915, 8561753091, 8621037781, 8679582880, 8737390967, 8794463260, 8850801586, 8906407734, 8961283456,
  9015430467, 9068850444, 9121545028, 9173515821, 9224764342, 9275292120, 9325100645, 9374191369, 9422565707, 9470225036,
  9517170647, 9563403841, 9608925880, 9653737988, 9697841351, 9741237066, 9783926241, 9825909945, 9867189209, 9907765022,
  9947638335, 9986810058, 10025281062, 10063052123, 10100124031, 10136497535, 10172173342, 10207152118, 10241434487, 10275021705,
  10307915546, 10340116375, 10371624627, 10402440578, 10432564461, 10461996581, 10490737079, 10518786050, 10546144275, 10572811748,
  10598788419, 10624074187, 10648668904, 10672572372, 10695784343, 10718304651, 10740132944, 10761268820, 10781711822, 10801461579,
  10820517524, 10838879035, 10856545578, 10873516414, 10889791190, 10905369195, 10920249505, 10934431134, 10947913033, 10960694088,
  10972773279, 10984149355, 10994820997, 11004786814, 11014045342, 11022595216, 11030434820, 11037562458, 11043976355, 11049674915,
  11054656332, 11058918309, 11062458880, 11065275889, 11067366913, 11068729746, 11069361735, 11069260521, 11068423191, 11066847017,
  11064529070, 11061466285, 11057655496, 11053093377, 11047776429, 11041701037, 11034863431, 11027259681, 11018885706, 11009737206,
  10999809885, 10989099053, 10977599812, 10965307043, 10952215392, 10938319253, 10923612755, 10908089739, 10891743744, 10874567978,
  10856555383, 10837698402, 10817989062, 10797418934, 10775979090, 10753660050, 10730451725, 10706343346, 10681323416, 10655379517,
  10628498243, 10600665043, 10571864020, 10542077688, 10511286606, 10479468930, 10446599749, 10412649367, 10378223336, 10343329580,
  10307954718, 10272079767, 10235712668, 10198850541, 10161584080, 10123738986, 10085395544, 10046550743, 10007201529, 9967344808,
  9926977441, 9886096247, 9844697999, 9802773523, 9760325405, 9717350278, 9673844724, 9629805277, 9585228416, 9540104380,
  9494435740, 9448218816, 9401449882, 9354125130, 9306234238, 9257779765, 9208757747, 9159164128, 9108994800, 9058245588,
  9006912248, 8954990465, 8902468924, 8849350098, 8795629449, 8741302359, 8686364127, 8630809972, 8574722800, 8518170989,
  8460973200, 8403139046, 8344648248, 8285495306, 8225690007, 8165211263, 8104053280, 8042305175, 7979865756, 7916728842,
  7852888157, 7788337264, 7723069607, 7657078508, 7590374265, 7522932716, 7454746739, 7385809018, 7316130107, 7245684327,
  7174463887, 7102479496, 7029704216, 6956187240, 6881881709, 6806759367, 6730811209, 6654027958, 6576400117, 6497938796,
  6418613083, 6338412698, 6257327099, 6175345407, 6092478932, 6008693661, 5923977738, 5838318974, 5751739111, 5664208998,
  5575663253, 5486142425, 5395620040, 5304058984, 5211485117, 5117838278, 5023153891, 4927357560, 4830470487, 4732463880,
  4633316916, 4533013686, 4431529916, 4328840128, 4224925426, 4119762175, 4013325875, 3905592802, 3796530646, 3686135369,
  3574351641, 3461147633, 3346489787, 3230342369, 3112667184, 2993424452, 2872570619, 2750060259, 2625844033, 2499880494,
  2372097780, 2242434091, 2110822399, 1977189183, 1841453753, 1703527683, 1563312412, 1420702380, 1275566492, 1127763784,
  977132152, 823482012, 666590842, 506186982, 341938653, 173425390, 0]

private def c172_out : List Nat :=
[0, 104503011, 208389873, 311658950, 414308477, 516339821, 617754332, 718553341, 818738162, 918310449,
  1017272005, 1115624073, 1213367878, 1310504604, 1407035441, 1502961562, 1598284122, 1693004257, 1787123062, 1880641638,
  1973561069, 2065882421, 2157606742, 2248735037, 2339268265, 2429207421, 2518553536, 2607307515, 2695470217, 2783042593,
  2870025549, 2956420000, 3042226981, 3127447314, 3212081774, 3296131147, 3379596256, 3462477850, 3544776658, 3626493391,
  3707628742, 3788183385, 3868158005, 3947553267, 4026369789, 4104608168, 4182269014, 4259352918, 4335860513, 4411792350,
  4487148867, 4561930546, 4636137848, 4709771761, 4782832251, 4855319754, 4927234683, 4998577433, 5069348377, 5139547869,
  5209176242, 5278233808, 5346720824, 5414637561, 5481984268, 5548761173, 5614968482, 5680606380, 5745674995, 5810174467,
  5874104915, 5937466436, 6000259104, 6062482932, 6124137948, 6185224157, 6245741540, 6305690054, 6365069634, 6423880188,
  6482121600, 6539793690, 6596896293, 6653429218, 6709392249, 6764785143, 6819607631, 6873859928, 6927542645, 6980655334,
  7033197607, 7085168960, 7136568859, 7187396831, 7237652283, 7287334591, 7336443653, 7384978780, 7432939250, 7480324309,
  7527133170, 7573365013, 7619018983, 7664094290, 7708590008, 7752505176, 7795838794, 7838589931, 7880757511, 7922340419,
  7963337609, 8003747885, 8043570342, 8082803810, 8121446960, 8159498419, 8196956767, 8233820538, 8270088339, 8305758605,
  8340829720, 8375300017, 8409167774, 8442431345, 8475088897, 8507138537, 8538578313, 8569406410, 8599620855, 8629219305,
  8658199667, 8686559707, 8714296986, 8741409230, 8767893830, 8793748396, 8818970120, 8843556334, 8867504216, 8890810842,
  8913473210, 8935488195, 8956852542, 8977562904, 8997615817, 9017007694, 9035734830, 9053793355, 9071179395, 9087888779,
  9103917174, 9119260077, 9133912803, 9147870470, 9161127995, 9173680070, 9185521153, 9196645446, 9207046944, 9216719258,
  9225655676, 9233849135, 9241292183, 9247976941, 9253895061, 9259037668, 9263395323, 9266957876, 9269714415, 9271653142,
  9272761221, 9273024588, 9272427670, 9270953033, 9268580859, 9265287307, 9261609391, 9257545405, 9253093618, 9248252290,
  9243081260, 9237607774, 9231737411, 9225468368, 9218794556, 9211718400, 9204238041, 9196351599, 9188057173, 9179348456,
  9170227899, 9160693541, 9150743401, 9140375477, 9129583223, 9118360010, 9106712880, 9094648960, 9082147639, 9069202058,
  9055828764, 9042020866, 9027780903, 9013130565, 8998034075, 8982484290, 8966483702, 8950039738, 8933140193, 8915782638,
  8897964603, 8879683611, 8860937142, 8841727751, 8822052888, 8801904800, 8781280832, 8760183570, 8738610327, 8716569022,
  8694046274, 8671023095, 8647507425, 8623496379, 8599080651, 8574085937, 8548592520, 8522597385, 8496097477, 8469089697,
  8441570904, 8413537914, 8384987496, 8355910473, 8326309428, 8296180990, 8265521738, 8234328202, 8202596858, 8170317941,
  8137494019, 8104121407, 8070196376, 8035715113, 8000667293, 7965055471, 7928875678, 7892123855, 7854795889, 7816887600,
  7778394740, 7739312989, 7699631028, 7659351325, 7618469337, 7576980440, 7534879929, 7492163017, 7448912606, 7405197067,
  7360835057, 7315836182, 7270180158, 7223861478, 7176889923, 7129244399, 7080919106, 7032003154, 6982395343, 6932089486,
  6881079300, 6829358340, 6776920043, 6723757724, 6669881672, 6615267717, 6559908729, 6503797383, 6446944224, 6389323564,
  6330927603, 6271767040, 6211814927, 6151120446, 6089636728, 6027335506, 5964207764, 5900244212, 5835435341, 5769792249,
  5703284012, 5635900335, 5567630663, 5498464102, 5428411948, 5357440171, 5285536899, 5212689927, 5138920978, 5064200885,
  4988464245, 4911751588, 4834036419, 4755281602, 4675512974, 4594670351, 4512789132, 4429794895, 4345708814, 4260502068,
  4174153804, 4086648080, 3997960588, 3908065814, 3816944824, 3724573942, 3630928625, 3535985102, 3439711014, 3342102271,
  3243103485, 3142682766, 3040806490, 2937438851, 2832541577, 2726074803, 2617994881, 2508256282, 2396809556, 2283613130,
  2168595000, 2051693210, 1932840552, 1811963300, 1688980528, 1563803535, 1436333435, 1306464276, 1174064486, 1038992504,
  901085459, 760152743, 615970402, 468264627, 316700058, 160849067, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 346 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 216 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 62388270 62871900 1000000 tailC_130_1024 216 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 123527936719 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    123527936719 * 483630 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 346, (runPrimalTours 346 130 1024 40 (gsInitList180 346)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 346) (b := 130) (epsP := 1024) (s_sub_b := 216) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 62388270) (bp := 62871900) (p := 483630) (q := 1000000)
    (D := 1000000000) (A := 123527936719) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 346 172 44000 13 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 174) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 346 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 346 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 104503009 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 346 W14_D_FIN W14_EPS_172 (runCone 346 w14OuterCone c172_out) = 104503009 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 104503009 D24 (22520644 * 22520644) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 346 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 346 346 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 346 346 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 346, (gsSchedUQ24_180 346 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 346 w14OuterStages = (runPrimalTours 346 172 W14_EPS_172 13 (runPrimalTours 346 130 W14_EPS_PRE 40 (gsInitList180 346))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 346 w14OuterStages = (runPrimalTours 346 172 44000 13 (runPrimalTours 346 130 1024 40 (gsInitList180 346))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 13 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 346 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 346) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 346) (le_refl 346)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 346) (le_refl 346)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 104503009 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 346 W14_D_FIN W14_EPS_172
            (runCone 346 w14OuterCone (gsSchedUQ24_180 346 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 346 W14_D_FIN W14_EPS_172 (runCone 346 w14OuterCone c172_out) := hmono_n
      _ = 104503009 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((104503009 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((22520644 * 22520644 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
