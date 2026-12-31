import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 551` Hermite Multiplier (`gamma = 1338723 / 10000 = 133.872300`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x5 -> 171x3 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `164311967` (`gamma_exact = 133.871209 <= 133.872300`).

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
def W14_GAMMA_NUM : Nat := 1338723
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 170 5 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 23 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨343, 172, W14_EPS_172⟩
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
[0, 1389238400, 2773425024, 4152559872, 5526642944, 6895674240, 8259653760, 9618581504, 10972457472, 12321281664,
  13665054080, 15003774720, 16337443584, 17666060672, 18989625984, 20308139520, 21621601280, 22930011264, 24233369472, 25531675904,
  26824930560, 28113133440, 29396284544, 30674383872, 31947431424, 33215427200, 34478371200, 35736263424, 36989103872, 38236892544,
  39479629440, 40717314560, 41949947904, 43177529472, 44400059264, 45617537280, 46829963520, 48037337984, 49239660672, 50436931584,
  51629150720, 52816318080, 53998433664, 55175497472, 56347509504, 57514469760, 58676378240, 59833234944, 60985039872, 62131793024,
  63273494400, 64410144000, 65541741824, 66668287872, 67789782144, 68906224640, 70017615360, 71123954304, 72225241472, 73321476864,
  74412660480, 75498792320, 76579872384, 77655900672, 78726877184, 79792801920, 80853674880, 81909496064, 82960265472, 84005983104,
  85046648960, 86082263040, 87112825344, 88138335872, 89158794624, 90174201600, 91184556800, 92189860224, 93190111872, 94185311744,
  95175459840, 96160556160, 97140600704, 98115593472, 99085534464, 100050423680, 101010261120, 101965046784, 102914780672, 103859462784,
  104799093120, 105733671680, 106663198464, 107587673472, 108507096704, 109421468160, 110330787840, 111235055744, 112134271872, 113028436224,
  113917548800, 114801609600, 115680618624, 116554575872, 117423481344, 118287335040, 119146136960, 119999887104, 120848585472, 121692232064,
  122530826880, 123364369920, 124192861184, 125016300672, 125834688384, 126648024320, 127456308480, 128259540864, 129057721472, 129850850304,
  130638927360, 131421952640, 132199926144, 132972847872, 133740717824, 134503536000, 135261302400, 136014017024, 136761679872, 137504290944,
  138241850240, 138974357760, 139701813504, 140424217472, 141141569664, 141853870080, 142561118720, 143263315584, 143960460672, 144652553984,
  145339595520, 146021585280, 146698523264, 147370409472, 148037243904, 148699026560, 149355757440, 150007436544, 150654063872, 151295639424,
  151932163200, 152563635200, 153190055424, 153811423872, 154427740544, 155039005440, 155645218560, 156246379904, 156842489472, 157433547264,
  158019553280, 158600507520, 159176409984, 159747260672, 160313059584, 160873806720, 161429502080, 161980145664, 162525737472, 163066277504,
  163601765760, 164132202240, 164657586944, 165177919872, 165693201024, 166203430400, 166708608000, 167208733824, 167703807872, 168193830144,
  168678800640, 169158719360, 169633586304, 170103401472, 170568164864, 171027876480, 171482536320, 171932144384, 172376700672, 172816205184,
  173250657920, 173680058880, 174104408064, 174523705472, 174937951104, 175347144960, 175751287040, 176150377344, 176544415872, 176933402624,
  177317337600, 177696220800, 178070052224, 178438831872, 178802559744, 179161235840, 179514860160, 179863432704, 180206953472, 180545422464,
  180878839680, 181207205120, 181530518784, 181848780672, 182161990784, 182470149120, 182773255680, 183071310464, 183364313472, 183652264704,
  183935164160, 184213011840, 184485807744, 184753551872, 185016244224, 185273884800, 185526473600, 185774010624, 186016495872, 186253929344,
  186486311040, 186713640960, 186935919104, 187153145472, 187365320064, 187572442880, 187774513920, 187971533184, 188163500672, 188350416384,
  188532280320, 188709092480, 188880852864, 189047561472, 189209218304, 189365823360, 189517376640, 189663878144, 189805327872, 189941725824,
  190073072000, 190199366400, 190320609024, 190436799872, 190547938944, 190654026240, 190755061760, 190851045504, 190941977472, 191027857664,
  191108686080, 191184462720, 191255187584, 191320860672, 191381481984, 191437051520, 191487569280, 191533035264, 191573449472, 191608811904,
  191639122560, 191664381440, 191684588544, 191699743872, 191709847424, 191714899200, 191714899200, 191709847424, 191699743872, 191684588544,
  191664381440, 191639122560, 191608811904, 191573449472, 191533035264, 191487569280, 191437051520, 191381481984, 191320860672, 191255187584,
  191184462720, 191108686080, 191027857664, 190941977472, 190851045504, 190755061760, 190654026240, 190547938944, 190436799872, 190320609024,
  190199366400, 190073072000, 189941725824, 189805327872, 189663878144, 189517376640, 189365823360, 189209218304, 189047561472, 188880852864,
  188709092480, 188532280320, 188350416384, 188163500672, 187971533184, 187774513920, 187572442880, 187365320064, 187153145472, 186935919104,
  186713640960, 186486311040, 186253929344, 186016495872, 185774010624, 185526473600, 185273884800, 185016244224, 184753551872, 184485807744,
  184213011840, 183935164160, 183652264704, 183364313472, 183071310464, 182773255680, 182470149120, 182161990784, 181848780672, 181530518784,
  181207205120, 180878839680, 180545422464, 180206953472, 179863432704, 179514860160, 179161235840, 178802559744, 178438831872, 178070052224,
  177696220800, 177317337600, 176933402624, 176544415872, 176150377344, 175751287040, 175347144960, 174937951104, 174523705472, 174104408064,
  173680058880, 173250657920, 172816205184, 172376700672, 171932144384, 171482536320, 171027876480, 170568164864, 170103401472, 169633586304,
  169158719360, 168678800640, 168193830144, 167703807872, 167208733824, 166708608000, 166203430400, 165693201024, 165177919872, 164657586944,
  164132202240, 163601765760, 163066277504, 162525737472, 161980145664, 161429502080, 160873806720, 160313059584, 159747260672, 159176409984,
  158600507520, 158019553280, 157433547264, 156842489472, 156246379904, 155645218560, 155039005440, 154427740544, 153811423872, 153190055424,
  152563635200, 151932163200, 151295639424, 150654063872, 150007436544, 149355757440, 148699026560, 148037243904, 147370409472, 146698523264,
  146021585280, 145339595520, 144652553984, 143960460672, 143263315584, 142561118720, 141853870080, 141141569664, 140424217472, 139701813504,
  138974357760, 138241850240, 137504290944, 136761679872, 136014017024, 135261302400, 134503536000, 133740717824, 132972847872, 132199926144,
  131421952640, 130638927360, 129850850304, 129057721472, 128259540864, 127456308480, 126648024320, 125834688384, 125016300672, 124192861184,
  123364369920, 122530826880, 121692232064, 120848585472, 119999887104, 119146136960, 118287335040, 117423481344, 116554575872, 115680618624,
  114801609600, 113917548800, 113028436224, 112134271872, 111235055744, 110330787840, 109421468160, 108507096704, 107587673472, 106663198464,
  105733671680, 104799093120, 103859462784, 102914780672, 101965046784, 101010261120, 100050423680, 99085534464, 98115593472, 97140600704,
  96160556160, 95175459840, 94185311744, 93190111872, 92189860224, 91184556800, 90174201600, 89158794624, 88138335872, 87112825344,
  86082263040, 85046648960, 84005983104, 82960265472, 81909496064, 80853674880, 79792801920, 78726877184, 77655900672, 76579872384,
  75498792320, 74412660480, 73321476864, 72225241472, 71123954304, 70017615360, 68906224640, 67789782144, 66668287872, 65541741824,
  64410144000, 63273494400, 62131793024, 60985039872, 59833234944, 58676378240, 57514469760, 56347509504, 55175497472, 53998433664,
  52816318080, 51629150720, 50436931584, 49239660672, 48037337984, 46829963520, 45617537280, 44400059264, 43177529472, 41949947904,
  40717314560, 39479629440, 38236892544, 36989103872, 35736263424, 34478371200, 33215427200, 31947431424, 30674383872, 29396284544,
  28113133440, 26824930560, 25531675904, 24233369472, 22930011264, 21621601280, 20308139520, 18989625984, 17666060672, 16337443584,
  15003774720, 13665054080, 12321281664, 10972457472, 9618581504, 8259653760, 6895674240, 5526642944, 4152559872, 2773425024,
  1389238400, 0]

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
[0, 198897794, 397076164, 594535118, 791274664, 987294811, 1182595566, 1377176938, 1571038934, 1764181563,
  1956604832, 2148308748, 2339293319, 2529558552, 2719104454, 2907931032, 3096038292, 3283426240, 3470094881, 3656044220,
  3841274261, 4025785008, 4209576464, 4392648632, 4575001513, 4756635108, 4937549418, 5117744441, 5297220175, 5475976617,
  5654013762, 5831331605, 6007930138, 6183809353, 6358969239, 6533409785, 6707130977, 6880132800, 7052415237, 7223978271,
  7394821883, 7564946054, 7734350763, 7903035990, 8071001713, 8238247910, 8404774560, 8570581639, 8735669126, 8900036997,
  9063685231, 9226613805, 9388822697, 9550311886, 9711081351, 9871131071, 10030461026, 10189071196, 10346961564, 10504132111,
  10660582820, 10816313676, 10971324663, 11125615767, 11279186976, 11432038277, 11584169660, 11735581115, 11886272634, 12036244210,
  12185495837, 12334027511, 12481839229, 12628930989, 12775302791, 12920954635, 13065886525, 13210098464, 13353590458, 13496362515,
  13638414642, 13779746850, 13920359151, 14060251558, 14199424086, 14337876750, 14475609569, 14612622561, 14748915747, 14884489149,
  15019342790, 15153476694, 15286890888, 15419585398, 15551560253, 15682815482, 15813351116, 15943167187, 16072263727, 16200640769,
  16328298348, 16455236499, 16581455259, 16706954664, 16831734752, 16955795561, 17079137129, 17201759496, 17323662700, 17444846782,
  17565311781, 17685057737, 17804084691, 17922392681, 18039981748, 18156851931, 18273003269, 18388435800, 18503149562, 18617144592,
  18730420927, 18842978601, 18954817649, 19065938103, 19176339996, 19286023357, 19394988214, 19503234594, 19610762522, 19717572020,
  19823663108, 19929035803, 20033690121, 20137626074, 20240843672, 20343342920, 20445123820, 20546186372, 20646530571, 20746156408,
  20845063869, 20943252937, 21040723589, 21137475798, 21233509530, 21328824747, 21423421403, 21517299448, 21610458824, 21702899466,
  21794621301, 21885624250, 21975908225, 22065473128, 22154318854, 22242445286, 22329852298, 22416539753, 22502507502, 22587755383,
  22672283222, 22756090830, 22839178004, 22921544523, 23003190148, 23084114659, 23164317855, 23243799551, 23322559578, 23400597784,
  23477914032, 23554508206, 23630380201, 23705529926, 23779957305, 23853662276, 23926644790, 23998904812, 24070442320, 24141257304,
  24211349765, 24280719718, 24349367188, 24417292210, 24484494831, 24550975108, 24616733108, 24681768906, 24746082587, 24809674245,
  24872543983, 24934691909, 24996118142, 25056822806, 25116806033, 25176067961, 25234608735, 25292428506, 25349527429, 25405905665,
  25461563380, 25516500744, 25570717931, 25624215120, 25676992492, 25729050236, 25780388555, 25831007651, 25880907730, 25930088997,
  25978551658, 26026295919, 26073321986, 26119630065, 26165220365, 26210093094, 26254248458, 26297686660, 26340407901, 26382412379,
  26423700289, 26464271821, 26504127164, 26543266500, 26581690007, 26619397859, 26656390224, 26692667264, 26728229135, 26763075987,
  26797207966, 26830625212, 26863327855, 26895316018, 26926589814, 26957149347, 26986994713, 27016125996, 27044543271, 27072246601,
  27099236037, 27125511619, 27151073375, 27175921319, 27200055452, 27223475762, 27246182224, 27268174794, 27289453415, 27310018012,
  27329868494, 27349004752, 27367426659, 27385134070, 27402126818, 27418404717, 27433967560, 27448815118, 27462947140, 27476363350,
  27489063448, 27501047108, 27512313978, 27522863678, 27532695801, 27541809908, 27550205532, 27557882172, 27564839294, 27571076329,
  27576592671, 27581387676, 27585460658, 27588810891, 27591437603, 27593339978, 27594517150, 27594968202, 27594692163, 27593688005,
  27591954638, 27589490909, 27586295595, 27582367401, 27577704952, 27572306788, 27566171359, 27559297013, 27551681989, 27543324406,
  27534222247, 27524373342, 27513775347, 27502425707, 27490326546, 27477480031, 27463888210, 27449552969, 27434476242, 27418659924,
  27402106594, 27384817470, 27366794379, 27348039110, 27328553415, 27308339009, 27287397569, 27265730736, 27243340112, 27220227217,
  27196393578, 27171840686, 27146569993, 27120582914, 27093880826, 27066465020, 27038336797, 27009497419, 26979948110, 26949690056,
  26918724354, 26887052112, 26854674400, 26821592247, 26787806643, 26753318539, 26718128845, 26682238432, 26645648076, 26608358567,
  26570370654, 26531685044, 26492302403, 26452223355, 26411449157, 26369981581, 26327820993, 26284967828, 26241422363, 26197184829,
  26152255532, 26106634613, 26060322167, 26013318975, 25965625032, 25917240286, 25868164637, 25818397937, 25767939988, 25716790542,
  25664949433, 25612416310, 25559190769, 25505272354, 25450660694, 25395355222, 25339355316, 25282660442, 25225269861, 25167183220,
  25108399808, 25048918701, 24988738913, 24927859395, 24866279033, 24803996807, 24741011466, 24677321691, 24612926091, 24547823202,
  24482011660, 24415489847, 24348256069, 24280308549, 24211645692, 24142265692, 24072166252, 24001345406, 23929800999, 23857530607,
  23784532023, 23710802595, 23636339965, 23561141218, 23485203627, 23408524264, 23331100062, 23252927856, 23174004320, 23094325956,
  23013889147, 22932690124, 22850724957, 22767989565, 22684479648, 22600190910, 22515118661, 22429258003, 22342603817, 22255150749,
  22166893193, 22077825278, 21987940845, 21897233433, 21805696250, 21713322238, 21620103840, 21526033083, 21431101539, 21335300279,
  21238619822, 21141050080, 21042580284, 20943198937, 20842893621, 20741650930, 20639456313, 20536293873, 20432146125, 20326993626,
  20220814533, 20113583936, 20005272137, 19896484690, 19787229517, 19677493239, 19567256871, 19456528356, 19345304812, 19233676935,
  19121470424, 19008765565, 18895559347, 18781848716, 18667630578, 18552901794, 18437659183, 18321899518, 18205613625, 18088804090,
  17971467546, 17853600575, 17735199711, 17616261433, 17496775980, 17376745924, 17256167583, 17135037232, 17013351063, 16891098754,
  16768282864, 16644899429, 16520944393, 16396413648, 16271303019, 16145608263, 16019325063, 15892442105, 15764961862, 15636879797,
  15508191290, 15378891641, 15248976069, 15118527480, 14987614252, 14856055046, 14723859475, 14591007260, 14457492901, 14323326185,
  14188486024, 14052966624, 13916857103, 13780056267, 13642557936, 13504355834, 13365443524, 13225814450, 13085461934, 12944396274,
  12802593308, 12660045914, 12516746776, 12372706448, 12227899251, 12082317395, 11935971587, 11788834890, 11640956497, 11492289549,
  11342805791, 11192496217, 11041351549, 10889362291, 10736539553, 10582852423, 10428290621, 10272843605, 10116500496, 9959272605,
  9801125917, 9642048577, 9482028396, 9321087116, 9159195587, 8996288426, 8832406181, 8667522380, 8501599907, 8334664623,
  8166656367, 7997610563, 7827452815, 7656204325, 7483836301, 7310327920, 7135663273, 6959818086, 6782766882, 6604490763,
  6424966095, 6244168379, 6062073889, 5878650316, 5693893622, 5507748477, 5320183053, 5131163790, 4940654955, 4748618353,
  4555014205, 4359798955, 4162927178, 3964349535, 3764024580, 3561880449, 3357855343, 3151882235, 2943887602, 2733790755,
  2521503268, 2306926581, 2089955132, 1870457827, 1648293702, 1423300653, 1195289096, 964036509, 729271232, 490661486,
  247786806, 0]

private def eVec130 : List Nat :=
[0, 8192259, 16360593, 24504794, 32624650, 40719954, 48790499, 56836081, 64856497, 72851543,
  80821019, 88764725, 96682465, 104574041, 112439259, 120277925, 128089847, 135874834, 143632698, 151363250,
  159066303, 166741675, 174389179, 182008636, 189599864, 197162685, 204696920, 212202393, 219678930, 227126357,
  234544503, 241933198, 249292271, 256621556, 263920886, 271190098, 278429027, 285637512, 292815393, 299962510,
  307078708, 314163829, 321217720, 328240227, 335231200, 342190488, 349117944, 356013421, 362876773, 369707857,
  376506532, 383272655, 390006089, 396706696, 403374339, 410008886, 416610203, 423178159, 429712624, 436213471,
  442680573, 449113805, 455513045, 461878169, 468209059, 474505596, 480767662, 486995143, 493187925, 499345895,
  505468944, 511556962, 517609841, 523627476, 529609763, 535556599, 541467882, 547343514, 553183396, 558987432,
  564755527, 570487588, 576183523, 581843242, 587466657, 593053680, 598604226, 604118211, 609595552, 615036169,
  620439982, 625806914, 631136888, 636429829, 641685664, 646904322, 652085732, 657229825, 662336535, 667405794,
  672437540, 677431709, 682388240, 687307073, 692188149, 697031412, 701836806, 706604277, 711333772, 716025241,
  720678633, 725293900, 729870995, 734409872, 738910488, 743372799, 747796764, 752182343, 756529498, 760838191,
  765108386, 769340049, 773533146, 777687646, 781803518, 785880732, 789919261, 793919078, 797880157, 801802476,
  805686010, 809530738, 813336640, 817103698, 820831893, 824521208, 828171630, 831783142, 835355734, 838889392,
  842384108, 845839870, 849256673, 852634507, 855973369, 859273253, 862534157, 865756077, 868939013, 872082964,
  875187933, 878253921, 881280932, 884268970, 887218041, 890128151, 892999309, 895831522, 898624802, 901379158,
  904094603, 906771149, 909408812, 912007605, 914567545, 917088649, 919570939, 922014436, 924419163, 926785148,
  929112418, 931401002, 933650933, 935862243, 938034968, 940169144, 942264811, 944322008, 946340778, 948321164,
  950263211, 952166966, 954032477, 955859794, 957648969, 959400054, 961113103, 962788173, 964425320, 966024602,
  967586080, 969109814, 970595867, 972044303, 973455186, 974828583, 976164560, 977463187, 978724533, 979948670,
  981135668, 982285600, 983398542, 984474569, 985513755, 986516179, 987481919, 988411054, 989303664, 990159830,
  990979635, 991763160, 992510490, 993221709, 993896903, 994536159, 995139562, 995707201, 996239165, 996735543,
  997196424, 997621901, 998012064, 998367006, 998686820, 998971598, 999221436, 999436428, 999616669, 999762256,
  999873285, 999949854, 999992059, 1000000000, 999973775, 999913483, 999819224, 999691098, 999529207, 999333650,
  999104530, 998841950, 998546010, 998216815, 997854467, 997459070, 997030729, 996569546, 996075628, 995549079,
  994990004, 994398510, 993774702, 993118686, 992430569, 991710457, 990958458, 990174680, 989359229, 988512213,
  987633741, 986723920, 985782859, 984810666, 983807451, 982773321, 981708387, 980612757, 979486541, 978329848,
  977142788, 975925471, 974678006, 973400504, 972093074, 970755826, 969388872, 967992320, 966566282, 965110868,
  963626188, 962112353, 960569473, 958997659, 957397021, 955767670, 954109716, 952423270, 950708443, 948965345,
  947194087, 945394778, 943567531, 941712454, 939829762, 937919668, 935982382, 934018113, 932027070, 930009457,
  927965480, 925895341, 923799241, 921677381, 919529957, 917357168, 915159207, 912936269, 910688546, 908416228,
  906119505, 903798564, 901453592, 899084773, 896692291, 894276329, 891837065, 889374681, 886889353, 884381258,
  881850572, 879297467, 876722117, 874124693, 871505364, 868864299, 866201665, 863517629, 860812353, 858086003,
  855338740, 852570725, 849782118, 846973077, 844143759, 841294320, 838424916, 835535698, 832626821, 829698435,
  826750690, 823783736, 820797719, 817792787, 814769086, 811726758, 808665948, 805586799, 802489450, 799374042,
  796240714, 793089604, 789920849, 786734584, 783530943, 780310062, 777072071, 773817104, 770545290, 767256758,
  763951639, 760630059, 757292144, 753938021, 750567815, 747181648, 743779644, 740361924, 736928610, 733479821,
  730015676, 726536294, 723041792, 719532286, 716007891, 712468722, 708914892, 705346516, 701763703, 698166566,
  694555214, 690929757, 687290303, 683636961, 679969836, 676289035, 672594663, 668886825, 665165624, 661431163,
  657683543, 653922867, 650149234, 646362744, 642563497, 638751589, 634927120, 631090184, 627240878, 623379298,
  619505538, 615619691, 611721850, 607812108, 603890556, 599957285, 596012385, 592055946, 588088056, 584108804,
  580118277, 576116561, 572103743, 568079908, 564045140, 559999525, 555943145, 551876083, 547798421, 543710242,
  539611625, 535502651, 531383400, 527264149, 523144898, 519025647, 514906396, 510787145, 506667894, 502548643,
  498429392, 494310141, 490190890, 486071639, 481952388, 477833137, 473713886, 469594635, 465475384, 461356133,
  457236882, 453117631, 448998380, 444879129, 440759878, 436640627, 432521376, 428402125, 424282874, 420163623,
  416044372, 411925121, 407805870, 403686619, 399567368, 395448117, 391328866, 387209615, 383090364, 378971113,
  374851862, 370732611, 366613360, 362494109, 358374858, 354255607, 350136356, 346017105, 341897854, 337778603,
  333659352, 329540101, 325420850, 321301599, 317182348, 313063097, 308943846, 304824595, 300705344, 296586093,
  292466842, 288347591, 284228340, 280109089, 275989838, 271870587, 267751336, 263632085, 259512834, 255393583,
  251274332, 247155081, 243035830, 238916579, 234797328, 230678077, 226558826, 222439575, 218320324, 214201073,
  210081822, 205962571, 201843320, 197724069, 193604818, 189485567, 185366316, 181247065, 177127814, 173008563,
  168889312, 164770061, 160650810, 156531559, 152412308, 148293057, 144173806, 140054555, 135935304, 131816053,
  127696802, 123577551, 119458300, 115339049, 111219798, 107100547, 102981296, 98862045, 94742794, 90623543,
  86504292, 82385040, 78265788, 74146536, 70027284, 65908032, 61788780, 57669528, 53550276, 49431024,
  45311772, 41192520, 37073268, 32954016, 28834764, 24715512, 20596260, 16477008, 12357756, 8238504,
  4119252, 0]

private def u130 : List Nat :=
[0, 198897795, 397076165, 594535119, 791274665, 987294812, 1182595567, 1377176939, 1571038935, 1764181564,
  1956604833, 2148308749, 2339293320, 2529558553, 2719104455, 2907931033, 3096038293, 3283426241, 3470094882, 3656044221,
  3841274262, 4025785009, 4209576465, 4392648633, 4575001514, 4756635109, 4937549419, 5117744442, 5297220176, 5475976618,
  5654013763, 5831331606, 6007930139, 6183809354, 6358969240, 6533409786, 6707130978, 6880132801, 7052415238, 7223978272,
  7394821884, 7564946055, 7734350764, 7903035991, 8071001714, 8238247911, 8404774561, 8570581640, 8735669127, 8900036998,
  9063685232, 9226613806, 9388822698, 9550311887, 9711081352, 9871131072, 10030461027, 10189071197, 10346961565, 10504132112,
  10660582821, 10816313677, 10971324664, 11125615768, 11279186977, 11432038278, 11584169661, 11735581116, 11886272635, 12036244211,
  12185495838, 12334027512, 12481839230, 12628930990, 12775302792, 12920954636, 13065886526, 13210098465, 13353590459, 13496362516,
  13638414643, 13779746851, 13920359152, 14060251559, 14199424087, 14337876751, 14475609570, 14612622562, 14748915748, 14884489150,
  15019342791, 15153476695, 15286890889, 15419585399, 15551560254, 15682815483, 15813351117, 15943167188, 16072263728, 16200640770,
  16328298349, 16455236500, 16581455260, 16706954665, 16831734753, 16955795562, 17079137130, 17201759497, 17323662701, 17444846783,
  17565311782, 17685057738, 17804084692, 17922392682, 18039981749, 18156851932, 18273003270, 18388435801, 18503149563, 18617144593,
  18730420928, 18842978602, 18954817650, 19065938104, 19176339997, 19286023358, 19394988215, 19503234595, 19610762523, 19717572021,
  19823663109, 19929035804, 20033690122, 20137626075, 20240843673, 20343342921, 20445123821, 20546186373, 20646530572, 20746156409,
  20845063870, 20943252938, 21040723590, 21137475799, 21233509531, 21328824748, 21423421404, 21517299449, 21610458825, 21702899467,
  21794621302, 21885624251, 21975908226, 22065473129, 22154318855, 22242445287, 22329852299, 22416539754, 22502507503, 22587755384,
  22672283223, 22756090831, 22839178005, 22921544524, 23003190149, 23084114660, 23164317856, 23243799552, 23322559579, 23400597785,
  23477914033, 23554508207, 23630380202, 23705529927, 23779957306, 23853662277, 23926644791, 23998904813, 24070442321, 24141257305,
  24211349766, 24280719719, 24349367189, 24417292211, 24484494832, 24550975109, 24616733109, 24681768907, 24746082588, 24809674246,
  24872543984, 24934691910, 24996118143, 25056822807, 25116806034, 25176067962, 25234608736, 25292428507, 25349527430, 25405905666,
  25461563381, 25516500745, 25570717932, 25624215121, 25676992493, 25729050237, 25780388556, 25831007652, 25880907731, 25930088998,
  25978551659, 26026295920, 26073321987, 26119630066, 26165220366, 26210093095, 26254248459, 26297686661, 26340407902, 26382412380,
  26423700290, 26464271822, 26504127165, 26543266501, 26581690008, 26619397860, 26656390225, 26692667265, 26728229136, 26763075988,
  26797207967, 26830625213, 26863327856, 26895316019, 26926589815, 26957149348, 26986994714, 27016125997, 27044543272, 27072246602,
  27099236038, 27125511620, 27151073376, 27175921320, 27200055453, 27223475763, 27246182225, 27268174795, 27289453416, 27310018013,
  27329868495, 27349004753, 27367426660, 27385134071, 27402126819, 27418404718, 27433967561, 27448815119, 27462947141, 27476363351,
  27489063449, 27501047109, 27512313979, 27522863679, 27532695802, 27541809909, 27550205533, 27557882173, 27564839295, 27571076330,
  27576592672, 27581387677, 27585460659, 27588810892, 27591437604, 27593339979, 27594517151, 27594968203, 27594692164, 27593688006,
  27591954639, 27589490910, 27586295596, 27582367402, 27577704953, 27572306789, 27566171360, 27559297014, 27551681990, 27543324407,
  27534222248, 27524373343, 27513775348, 27502425708, 27490326547, 27477480032, 27463888211, 27449552970, 27434476243, 27418659925,
  27402106595, 27384817471, 27366794380, 27348039111, 27328553416, 27308339010, 27287397570, 27265730737, 27243340113, 27220227218,
  27196393579, 27171840687, 27146569994, 27120582915, 27093880827, 27066465021, 27038336798, 27009497420, 26979948111, 26949690057,
  26918724355, 26887052113, 26854674401, 26821592248, 26787806644, 26753318540, 26718128846, 26682238433, 26645648077, 26608358568,
  26570370655, 26531685045, 26492302404, 26452223356, 26411449158, 26369981582, 26327820994, 26284967829, 26241422364, 26197184830,
  26152255533, 26106634614, 26060322168, 26013318976, 25965625033, 25917240287, 25868164638, 25818397938, 25767939989, 25716790543,
  25664949434, 25612416311, 25559190770, 25505272355, 25450660695, 25395355223, 25339355317, 25282660443, 25225269862, 25167183221,
  25108399809, 25048918702, 24988738914, 24927859396, 24866279034, 24803996808, 24741011467, 24677321692, 24612926092, 24547823203,
  24482011661, 24415489848, 24348256070, 24280308550, 24211645693, 24142265693, 24072166253, 24001345407, 23929801000, 23857530608,
  23784532024, 23710802596, 23636339966, 23561141219, 23485203628, 23408524265, 23331100063, 23252927857, 23174004321, 23094325957,
  23013889148, 22932690125, 22850724958, 22767989566, 22684479649, 22600190911, 22515118662, 22429258004, 22342603818, 22255150750,
  22166893194, 22077825279, 21987940846, 21897233434, 21805696251, 21713322239, 21620103841, 21526033084, 21431101540, 21335300280,
  21238619823, 21141050081, 21042580285, 20943198938, 20842893622, 20741650931, 20639456314, 20536293874, 20432146126, 20326993627,
  20220814534, 20113583937, 20005272138, 19896484691, 19787229518, 19677493240, 19567256872, 19456528357, 19345304813, 19233676936,
  19121470425, 19008765566, 18895559348, 18781848717, 18667630579, 18552901795, 18437659184, 18321899519, 18205613626, 18088804091,
  17971467547, 17853600576, 17735199712, 17616261434, 17496775981, 17376745925, 17256167584, 17135037233, 17013351064, 16891098755,
  16768282865, 16644899430, 16520944394, 16396413649, 16271303020, 16145608264, 16019325064, 15892442106, 15764961863, 15636879798,
  15508191291, 15378891642, 15248976070, 15118527481, 14987614253, 14856055047, 14723859476, 14591007261, 14457492902, 14323326186,
  14188486025, 14052966625, 13916857104, 13780056268, 13642557937, 13504355835, 13365443525, 13225814451, 13085461935, 12944396275,
  12802593309, 12660045915, 12516746777, 12372706449, 12227899252, 12082317396, 11935971588, 11788834891, 11640956498, 11492289550,
  11342805792, 11192496218, 11041351550, 10889362292, 10736539554, 10582852424, 10428290622, 10272843606, 10116500497, 9959272606,
  9801125918, 9642048578, 9482028397, 9321087117, 9159195588, 8996288427, 8832406182, 8667522381, 8501599908, 8334664624,
  8166656368, 7997610564, 7827452816, 7656204326, 7483836302, 7310327921, 7135663274, 6959818087, 6782766883, 6604490764,
  6424966096, 6244168380, 6062073890, 5878650317, 5693893623, 5507748478, 5320183054, 5131163791, 4940654956, 4748618354,
  4555014206, 4359798956, 4162927179, 3964349536, 3764024581, 3561880450, 3357855344, 3151882236, 2943887603, 2733790756,
  2521503269, 2306926582, 2089955133, 1870457828, 1648293703, 1423300654, 1195289097, 964036510, 729271233, 490661487,
  247786807, 0]

private def c170_out : List Nat :=
[0, 169983472, 339354462, 508112889, 676258672, 843791728, 1010711975, 1177019328, 1342713703, 1507795015,
  1672263176, 1836118099, 1999359694, 2161987871, 2324002538, 2485403601, 2646190965, 2806364533, 2965924206, 3124869883,
  3283201461, 3440918835, 3598021896, 3754510534, 3910384636, 4065644087, 4220288767, 4374318554, 4527733322, 4680532943,
  4832717283, 4984286206, 5135239571, 5285577232, 5435299040, 5584404840, 5732894471, 5880767768, 6028024560, 6174664668,
  6320687909, 6466094091, 6610883014, 6755054472, 6898608249, 7041544138, 7183861945, 7325561486, 7466642592, 7607105102,
  7746948865, 7886173739, 8024779592, 8162766301, 8300133750, 8436881834, 8573010455, 8708519523, 8843408957, 8977678684,
  9111328639, 9244358764, 9376769008, 9508559328, 9639729688, 9770280059, 9900210419, 10029520752, 10158211049, 10286281307,
  10413731532, 10540561734, 10666771929, 10792362140, 10917332395, 11041682727, 11165413174, 11288523780, 11411014594, 11532885669,
  11654137063, 11774768839, 11894781063, 12014173808, 12132947148, 12251101163, 12368635937, 12485551558, 12601848116, 12717525705,
  12832584423, 12947024373, 13060845659, 13174048387, 13286632667, 13398598610, 13509946332, 13620675949, 13730787580, 13840281346,
  13949157371, 14057415779, 14165056696, 14272080251, 14378486572, 14484275790, 14589448037, 14694003445, 14797942147, 14901264277,
  15003969969, 15106059358, 15207532578, 15308389765, 15408631053, 15508256576, 15607266469, 15705660865, 15803439898, 15900603699,
  15997152399, 16093086129, 16188405017, 16283109191, 16377198776, 16470673899, 16563534691, 16655781281, 16747413794, 16838432353,
  16928837077, 17018628084, 17107805487, 17196369397, 17284319922, 17371657168, 17458381237, 17544492225, 17629990224, 17714875323,
  17799147604, 17882807145, 17965854020, 18048288296, 18130110035, 18211319294, 18291916124, 18371900570, 18451272670, 18530032456,
  18608179956, 18685715190, 18762638172, 18838948908, 18914647396, 18989733626, 19064207580, 19138069233, 19211318549, 19283955485,
  19355979987, 19427391994, 19498191433, 19568378222, 19637952269, 19706913471, 19775261715, 19842996876, 19910118818, 19976627392,
  20042522437, 20107803779, 20172471231, 20236524593, 20299963651, 20362788176, 20424997925, 20486592639, 20547572043, 20607935846,
  20667683740, 20726815400, 20785330482, 20843228623, 20900509442, 20957172537, 21013217486, 21068643845, 21123451148, 21177638905,
  21231206602, 21284153699, 21336479630, 21388183801, 21439265589, 21489724341, 21539559373, 21588769967, 21637355370, 21685314792,
  21732647404, 21779352335, 21825428671, 21870875450, 21915691661, 21959876239, 22003428061, 22046345940, 22088628620, 22130274771,
  22171282978, 22211651730, 22251379409, 22290464265, 22328907797, 22366711487, 22403877159, 22440406787, 22476301778, 22511563520,
  22546193356, 22580192638, 22613562696, 22646304843, 22678420373, 22709910535, 22740776585, 22771019760, 22800641279, 22829642340,
  22858024097, 22885787658, 22912934166, 22939464799, 22965380607, 22990682593, 23015371852, 23039449432, 23062916389, 23085773901,
  23108022929, 23129664385, 23150699192, 23171128310, 23190952623, 23210172993, 23228790265, 23246805263, 23264218791, 23281031665,
  23297244680, 23312858580, 23327874091, 23342291948, 23356112868, 23369337608, 23381966843, 23394001133, 23405441080, 23416287266,
  23426540803, 23436201772, 23445270725, 23453748194, 23461634688, 23468930696, 23475636686, 23481753103, 23487280372, 23492218861,
  23496568951, 23500331000, 23503505346, 23506092302, 23508092160, 23509505153, 23510331527, 23510571505, 23510225287, 23509293049,
  23507774906, 23505670986, 23502981394, 23499706211, 23495845492, 23491399268, 23486367544, 23480750300, 23474547450, 23467758922,
  23460384619, 23452424417, 23443878164, 23434745681, 23425027279, 23414723669, 23403834490, 23392359440, 23380298100, 23367650021,
  23354414813, 23340591966, 23326180938, 23311181715, 23295593686, 23279416209, 23262648609, 23245290175, 23227340164, 23208797796,
  23189662357, 23169932996, 23149608823, 23128688912, 23107172403, 23085058291, 23062345531, 23039033147, 23015120010, 22990605286,
  22965487872, 22939766505, 22913439875, 22886506625, 22858965352, 22830814725, 22802053240, 22772679340, 22742691416, 22712087804,
  22680866916, 22649026974, 22616566140, 22583482515, 22549774339, 22515439691, 22480476276, 22444882052, 22408654832, 22371792225,
  22334292004, 22296151602, 22257368676, 22217940458, 22177864321, 22137137484, 22095757060, 22053720086, 22011023471, 21967663995,
  21923638343, 21878943082, 21833574654, 21787529382, 21740803421, 21693392924, 21645293741, 21596501559, 21547011892, 21496820071,
  21445921227, 21394310288, 21341981953, 21288930685, 21235150689, 21180635959, 21125380101, 21069376394, 21012617762, 20955096736,
  20896805416, 20837735425, 20777877855, 20717223227, 20655761343, 20593481233, 20530371033, 20466417828, 20401607462, 20335924250,
  20269350628, 20201866620, 20133448180, 20064641939, 19995446157, 19925920673, 19856092733, 19785867916, 19715244418, 19644216152,
  19572785542, 19500950729, 19428709832, 19356060952, 19282997781, 19209522770, 19135633958, 19061329364, 18986606985, 18911460277,
  18835882610, 18759881026, 18683462652, 18606606877, 18529306842, 18451579094, 18373416742, 18294822325, 18215817532, 18136366588,
  18056462349, 17976107307, 17895308889, 17814054890, 17732342880, 17650170391, 17567534945, 17484434022, 17400870177, 17316840860,
  17232338318, 17147359895, 17061908179, 16975980481, 16889584722, 16802707519, 16715329886, 16627459761, 16539094261, 16450324079,
  16360974911, 16271127040, 16180777451, 16089923089, 15998560855, 15906687608, 15814300163, 15721395291, 15627963813, 15534008314,
  15439525422, 15344511716, 15248963725, 15152877927, 15056244555, 14959066179, 14861339113, 14763059628, 14664223911, 14564821637,
  14464855361, 14364321114, 14263214836, 14161532415, 14059269672, 13956422358, 13852986153, 13748949738, 13644315581, 13539079139,
  13433235788, 13326780823, 13219709457, 13112104591, 13004034598, 12895318133, 12785964804, 12675954325, 12565281190, 12453955180,
  12341955201, 12229275453, 12116005046, 12002042781, 11887382470, 11772017830, 11655942416, 11539149665, 11421632892, 11303402386,
  11184433977, 11064720534, 10944254733, 10823047120, 10701072006, 10578321591, 10454806574, 10330500006, 10205451071, 10079612899,
  9952957223, 9825475026, 9697157019, 9567993694, 9437996148, 9307133457, 9175395326, 9042771200, 8909250185, 8774843576,
  8639517345, 8503259619, 8366058192, 8227934789, 8088860241, 7948769147, 7807702035, 7665632412, 7522523141, 7378400059,
  7233202982, 7086967309, 6939618618, 6791178083, 6641616883, 6490914164, 6339053985, 6186012038, 6031762810, 5876287365,
  5719562028, 5561562257, 5402264280, 5241635737, 5079672539, 4916319299, 4751544126, 4585313395, 4417591302, 4248339573,
  4077518344, 3905083967, 3730990914, 3555189734, 3377638854, 3198266270, 3017010026, 2833802914, 2648571208, 2461233982,
  2271702535, 2079877980, 1885654366, 1688900122, 1489473685, 1287212185, 1081925014, 873388219, 661327990, 445408967,
  225203522, 0]

private def c171_out : List Nat :=
[0, 166189752, 331781625, 496775598, 661171647, 824969749, 988169877, 1150772004, 1312776100, 1474182134,
  1634990073, 1795199881, 1954811521, 2113824953, 2272240135, 2430057023, 2587275569, 2743895723, 2899917433, 3055340642,
  3210165292, 3364391321, 3518018664, 3671047251, 3823477009, 3975307862, 4126539729, 4277172526, 4427206162, 4576640544,
  4725475573, 4873711144, 5021347148, 5168383469, 5314819986, 5460656572, 5605893092, 5750529405, 5894565362, 6038000806,
  6180835571, 6323069483, 6464702376, 6605734094, 6746164489, 6885993425, 7025220778, 7163846432, 7301870279, 7439292220,
  7576112163, 7712330024, 7847945727, 7982959203, 8117370391, 8251179236, 8384385692, 8516989718, 8648991281, 8780390354,
  8911186917, 9041380955, 9170972460, 9299961430, 9428347868, 9556131783, 9683313191, 9809892112, 9935868573, 10061242605,
  10186014246, 10310183537, 10433750524, 10556715258, 10679077794, 10800838191, 10921996513, 11042552828, 11162507206, 11281859723,
  11400610457, 11518759491, 11636306910, 11753252803, 11869597262, 11985340383, 12100482263, 12215023003, 12328962705, 12442301478,
  12555039429, 12667176669, 12778713309, 12889649463, 12999985248, 13109720781, 13218856181, 13327391569, 13435327066, 13542662795,
  13649398881, 13755535448, 13861072621, 13966010527, 14070349293, 14174089045, 14277229911, 14379772018, 14481715493, 14583060463,
  14683807054, 14783955393, 14883505605, 14982457815, 15080812147, 15178568724, 15275727667, 15372289098, 15468253135, 15563619895,
  15658389494, 15752562046, 15846137663, 15939116458, 16031498546, 16123284040, 16214473051, 16305065685, 16395062046, 16484462233,
  16573266343, 16661474469, 16749086701, 16836103127, 16922523830, 17008348887, 17093578371, 17178212351, 17262250889, 17345694044,
  17428541868, 17510794407, 17592451703, 17673513791, 17753980700, 17833852452, 17913129064, 17991810546, 18069896902, 18147388130,
  18224284220, 18300585155, 18376290909, 18451401448, 18525916730, 18599836705, 18673161314, 18745890488, 18818024149, 18889562209,
  18960504572, 19030851129, 19100601763, 19169756346, 19238314739, 19306276790, 19373642337, 19440411205, 19506583207, 19572158143,
  19637135799, 19701515948, 19765298350, 19828482749, 19891068874, 19953056440, 20014445145, 20075234671, 20135424684, 20195014830,
  20254004739, 20312394022, 20370182269, 20427369052, 20483953922, 20539936408, 20595316017, 20650092232, 20704264512, 20757832291,
  20810794976, 20863151947, 20914902555, 20966046120, 21016581932, 21066509248, 21115827289, 21164535239, 21212632245, 21260117411,
  21306989798, 21353248421, 21398892244, 21443920179, 21488331080, 21532123739, 21575296878, 21617849145, 21659779105, 21701085229,
  21741765879, 21781819289, 21821246869, 21860050010, 21898230087, 21935788815, 21972728059, 22009049121, 22044753284, 22079841789,
  22114315883, 22148176796, 22181425738, 22214063903, 22246092440, 22277512505, 22308325237, 22338531756, 22368133164, 22397130518,
  22425524830, 22453317148, 22480508555, 22507100007, 22533092414, 22558486779, 22583284057, 22607485213, 22631091334, 22654103290,
  22676521905, 22698348013, 22719582486, 22740226119, 22760279689, 22779743954, 22798619653, 22816907505, 22834608241, 22851722573,
  22868251162, 22884194651, 22899553694, 22914328925, 22928521021, 22942130577, 22955158072, 22967604031, 22979468957, 22990753882,
  23001458812, 23011584222, 23021130567, 23030098281, 23038487779, 23046299453, 23053533675, 23060190797, 23066271113, 23071774933,
  23076702543, 23081054209, 23084830175, 23088030662, 23090655833, 23092705866, 23094180915, 23095081113, 23095406568, 23095157328,
  23094333455, 23092934989, 23090961944, 23088414312, 23085292059, 23081595126, 23077323431, 23072476824, 23067055173, 23061058318,
  23054486073, 23047338227, 23039614541, 23031315262, 23022441037, 23012991447, 23002966133, 22992364619, 22981186399, 22969431027,
  22957097938, 22944186534, 22930696744, 22916627903, 22901979316, 22886750255, 22870939957, 22854547626, 22837572433, 22820013611,
  22801870259, 22783141438, 22763826172, 22743923552, 22723432525, 22702351998, 22680680947, 22658418197, 22635562866, 22612113805,
  22588069704, 22563429210, 22538190923, 22512353395, 22485915253, 22458874949, 22431230885, 22402981411, 22374124822, 22344659489,
  22314583595, 22283895263, 22252592555, 22220673673, 22188136658, 22154979180, 22121199159, 22086794374, 22051762398, 22016100971,
  21979807492, 21942879585, 21905314450, 21867109429, 21828261711, 21788768378, 21748626437, 21707832770, 21666384129, 21624277172,
  21581508440, 21538074351, 21493971203, 21449195128, 21403742257, 21357608418, 21310789278, 21263280333, 21215076895, 21166174081,
  21116566802, 21066249744, 21015217357, 20963463836, 20910983167, 20857768948, 20803814453, 20749112603, 20693655929, 20637436531,
  20580446039, 20522675552, 20464115601, 20404756005, 20344585813, 20283593185, 20221765238, 20159087852, 20095545391, 20031120347,
  19965792814, 19899538842, 19832898801, 19765870959, 19698453576, 19630706491, 19562656949, 19494210530, 19425365431, 19356115563,
  19286463352, 19216406938, 19145944440, 19075073959, 19003789186, 18932092573, 18859982160, 18787455964, 18714511984, 18641143675,
  18567344406, 18493121221, 18418481246, 18343403869, 18267882232, 18191932883, 18115548929, 18038732910, 17961506516, 17883833971,
  17805708131, 17727131488, 17648111469, 17568635869, 17488702258, 17408308167, 17327451120, 17246128596, 17164343149, 17082092231,
  16999368088, 16916168064, 16832494747, 16748345448, 16663728088, 16578629284, 16493030050, 16406938324, 16320351223, 16233359439,
  16145788669, 16057719197, 15969148007, 15880072043, 15790488208, 15700393360, 15609784314, 15518657841, 15427004762, 15334827661,
  15242123167, 15148887860, 15055118268, 14960810868, 14865955895, 14770555917, 14674607249, 14578106162, 14481048844, 14383424968,
  14285237090, 14186481242, 14087153363, 13987249341, 13886764996, 13785696081, 13684038275, 13581780258, 13478924499, 13375466455,
  13271401503, 13166724937, 13061431970, 12955605503, 12849313909, 12742375843, 12634800913, 12526568833, 12417674097, 12308126486,
  12197904906, 12087003557, 11975511549, 11863327683, 11750445771, 11636859530, 11522562515, 11407548163, 11291809788, 11175357681,
  11058167670, 10940232626, 10821545224, 10702116010, 10581919295, 10460947279, 10339210660, 10216682491, 10093411955, 9969352181,
  9844474904, 9718771106, 9592231498, 9464846572, 9336627425, 9207543132, 9077583399, 8946737672, 8814995055, 8682366845,
  8548819012, 8414339684, 8278916656, 8142571652, 8005275503, 7866962808, 7727674095, 7587382870, 7446051998, 7303707315,
  7160288636, 7015831361, 6870261068, 6723598931, 6575816130, 6426891810, 6276810030, 6125546482, 5973075653, 5819378607,
  5664431669, 5508210296, 5350690718, 5191840574, 5031655775, 4870080933, 4707084158, 4542631826, 4376688131, 4209214801,
  4040171971, 3869515993, 3697201339, 3523178557, 3347406075, 3169811890, 2990334044, 2808905331, 2625452023, 2439893196,
  2252140147, 2062093991, 1869648776, 1674672931, 1477024893, 1276541792, 1073033020, 866274623, 655992793, 441852169,
  223425123, 0]

private def c172_m0 : List Nat :=
[0, 164314076, 328037390, 491169942, 653711728, 815662744, 977022982, 1137792433, 1297971085, 1457558925,
  1616555936, 1774962099, 1932777393, 2090001793, 2246635272, 2402677800, 2558129343, 2712989864, 2867259323, 3020937676,
  3174024875, 3326520869, 3478425603, 3629739016, 3780461045, 3930591620, 4080130668, 4229078110, 4377433862, 4525197834,
  4672369931, 4818950051, 4964938086, 5110333921, 5255137434, 5399348496, 5542966968, 5685992704, 5828425548, 5970265353,
  6111511980, 6252165300, 6392225191, 6531691542, 6670564253, 6808843231, 6946528393, 7083619661, 7220116965, 7356020242,
  7491329437, 7626044502, 7760165394, 7893692078, 8026624526, 8158962715, 8290706628, 8421856256, 8552411594, 8682372643,
  8811739410, 8940511908, 9068690154, 9196274171, 9323263986, 9449659633, 9575461151, 9700668583, 9825281976, 9949301383,
  10072726860, 10195558468, 10317796271, 10439440337, 10560490738, 10680947549, 10800810849, 10920080720, 11038757247, 11156840519,
  11274330627, 11391227666, 11507531732, 11623242926, 11738361350, 11852887108, 11966820306, 12080161056, 12192909468, 12305065654,
  12416629729, 12527601809, 12637982011, 12747770453, 12856967256, 12965572541, 13073586429, 13181009043, 13287840507, 13394080945,
  13499730481, 13604789240, 13709257347, 13813134927, 13916422105, 14019119006, 14121225754, 14222742473, 14323669287, 14424006318,
  14523753687, 14622911516, 14721479925, 14819459031, 14916848953, 15013649805, 15109861701, 15205484754, 15300519073, 15394964767,
  15488821941, 15582090702, 15674771159, 15766863419, 15858367585, 15949283756, 16039612029, 16129352497, 16218505248, 16307070367,
  16395047938, 16482438040, 16569240747, 16655456129, 16741084250, 16826125170, 16910578943, 16994445619, 17077725241, 17160417847,
  17242523468, 17324042131, 17404973855, 17485318654, 17565076534, 17644247496, 17722831534, 17800828636, 17878238783, 17955061947,
  18031298092, 18106947174, 18182009142, 18256483934, 18330371481, 18403671705, 18476384516, 18548509817, 18620047501, 18690997449,
  18761359533, 18831133614, 18900319543, 18968917158, 19036926286, 19104346742, 19171178328, 19237420833, 19303074033, 19368137691,
  19432611556, 19496495361, 19559788826, 19622491655, 19684603536, 19746124141, 19807053125, 19867390125, 19927134760, 19986286631,
  20044845320, 20102810388, 20160181377, 20216957806, 20273139173, 20328724952, 20383714593, 20438107521, 20491903135, 20545100806,
  20597699876, 20649699659, 20701099436, 20751898456, 20802095934, 20851691047, 20900682935, 20949070695, 20996853384, 21044030010,
  21090599533, 21136560860, 21181912840, 21226654262, 21270783846, 21314300239, 21357202003, 21399487609, 21441155421, 21482203674,
  21522633735, 21562446954, 21601644663, 21640228175, 21678199145, 21715559375, 21752310108, 21788452571, 21823987946, 21858917424,
  21893242177, 21926963360, 21960082111, 21992599523, 22024516698, 22055834720, 22086554655, 22116677551, 22146204413, 22175136200,
  22203473907, 22231218565, 22258371079, 22284932309, 22310903206, 22336284675, 22361077631, 22385283110, 22408901933, 22431934876,
  22454382724, 22476246301, 22497526355, 22518223616, 22538338795, 22557872585, 22576825660, 22595198704, 22612992384, 22630207316,
  22646844099, 22662903342, 22678385636, 22693291614, 22707621827, 22721376713, 22734556754, 22747162412, 22759194674, 22770653507,
  22781539345, 22791852603, 22801593676, 22810762937, 22819360739, 22827387416, 22834843279, 22841728586, 22848043607, 22853788592,
  22858963769, 22863569344, 22867605502, 22871072370, 22873970089, 22876298779, 22878058535, 22879249432, 22879871483, 22879924716,
  22879409136, 22878324725, 22876671440, 22874449214, 22871657956, 22868297551, 22864367819, 22859868594, 22854799685, 22849160877,
  22842951926, 22836172564, 22828823005, 22820903860, 22812414682, 22803355083, 22793724558, 22783522574, 22772748658, 22761402216,
  22749482625, 22736989783, 22723923001, 22710281557, 22696064697, 22681271634, 22665901547, 22649953582, 22633426949, 22616320723,
  22598633941, 22580365605, 22561514783, 22542080399, 22522061338, 22501456555, 22480264852, 22458485326, 22436116806, 22413157963,
  22389607425, 22365463771, 22340725536, 22315391326, 22289459577, 22262928672, 22235796944, 22208062672, 22179724210, 22150779724,
  22121227322, 22091065052, 22060291099, 22028903489, 21996899880, 21964278179, 21931036151, 21897171358, 21862681526, 21827564045,
  21791816526, 21755436162, 21718420283, 21680766069, 21642470594, 21603530857, 21563943733, 21523705967, 21482814213, 21441265006,
  21399054758, 21356179766, 21312636158, 21268420062, 21223527306, 21177953558, 21131694314, 21084744888, 21037100400, 20988755767,
  20939705680, 20889944597, 20839466720, 20788266045, 20736336182, 20683670420, 20630261695, 20576102555, 20521185122, 20465501047,
  20409041456, 20351796909, 20293757257, 20234911587, 20175248102, 20114753966, 20053415115, 19991215975, 19928139113, 19864164710,
  19799268927, 19733988779, 19668322562, 19602268544, 19535824985, 19469051724, 19401976006, 19334503411, 19266632136, 19198356092,
  19129677705, 19060595115, 18991106441, 18921209783, 18850898834, 18780176045, 18709039456, 18637487084, 18565516928, 18493122443,
  18420296998, 18347047637, 18273381486, 18199277933, 18124730120, 18049754595, 17974344465, 17898502270, 17822249700, 17745550979,
  17668398963, 17590796143, 17512749948, 17434248172, 17355288385, 17275868118, 17195984894, 17115636194, 17034824571, 16953547477,
  16871797158, 16789570958, 16706871465, 16623695990, 16540052454, 16455927474, 16371302063, 16286184161, 16200570884, 16114552924,
  16027955978, 15940860329, 15853262963, 15765160823, 15676550812, 15587429788, 15497794566, 15407641916, 15316962661, 15225759384,
  15134028714, 15041767230, 14948971462, 14855637886, 14761756737, 14667330583, 14572355739, 14476828476, 14380744982, 14284094930,
  14186880876, 14089098851, 13990744796, 13891814598, 13792304077, 13692208986, 13591525004, 13490240811, 13388358876, 13285874656,
  13182783527, 13079080784, 12974761641, 12869908998, 12764591228, 12658626986, 12552025879, 12444767623, 12336846711, 12228272924,
  12119025168, 12009097643, 11898579459, 11787369417, 11675461329, 11562848912, 11449525721, 11335485193, 11220720642, 11105242359,
  10989026172, 10872064952, 10754351374, 10635895984, 10516673092, 10396674899, 10275912104, 10154357759, 10032061047, 9908975097,
  9785071644, 9660341670, 9534775886, 9408364784, 9281119461, 9153008992, 9024023083, 8894151180, 8763382387, 8631728001,
  8499153992, 8365648488, 8231199284, 8095828104, 7959505779, 7822166908, 7683852019, 7544534618, 7404177570, 7262806710,
  7120361855, 6976878404, 6832281935, 6686593622, 6539784644, 6391834148, 6242726192, 6092436468, 5940939463, 5788216241,
  5634243127, 5478995578, 5322449824, 5164573504, 5005362529, 4844761511, 4682738560, 4519260052, 4354290181, 4187790675,
  4019721669, 3850039515, 3678698685, 3505649727, 3330851069, 3154230708, 2975726686, 2795271796, 2612792312, 2428207308,
  2241428083, 2052355751, 1860884360, 1666882339, 1470208125, 1270698848, 1068163900, 862379327, 653071321, 439904521,
  222451299, 0]

private def c172_out : List Nat :=
[0, 164311986, 328033219, 491163698, 653703419, 815652378, 977010567, 1137777978, 1297954599, 1457540416,
  1616535413, 1774939570, 1932752867, 2089975279, 2246606778, 2402647334, 2558096914, 2712955481, 2867222995, 3020899412,
  3173984684, 3326478760, 3478381584, 3629693097, 3780413234, 3930541927, 4080079102, 4229024680, 4377378577, 4525140703,
  4672310963, 4818889256, 4964875473, 5110269500, 5255071214, 5399280486, 5542897178, 5685921143, 5828352226, 5970190279,
  6111435164, 6252086751, 6392144919, 6531609556, 6670480563, 6808757847, 6946441324, 7083530917, 7220026556, 7355928178,
  7491235728, 7625949157, 7760068423, 7893593491, 8026524332, 8158860924, 8290603251, 8421751302, 8552305073, 8682264565,
  8811629786, 8940400747, 9068577466, 9196159966, 9323148275, 9449542425, 9575342456, 9700548411, 9825160338, 9949178289,
  10072602320, 10195432492, 10317668869, 10439311519, 10560360514, 10680815929, 10800677843, 10919946339, 11038621501, 11156703418,
  11274192181, 11391087885, 11507390627, 11623100507, 11738217627, 11852742091, 11966674005, 12080013481, 12192760630, 12304915563,
  12416478395, 12527449242, 12637828221, 12747615451, 12856811052, 12965415145, 13073427852, 13180849295, 13287679598, 13393918885,
  13499567280, 13604624909, 13709091896, 13812968366, 13916254444, 14018950255, 14121055924, 14222571574, 14323497329, 14423833311,
  14523579642, 14622736443, 14721303834, 14819281933, 14916670857, 15013470722, 15109681641, 15205303727, 15300337089, 15394781836,
  15488638074, 15581905909, 15674585450, 15766676804, 15858180074, 15949095360, 16039422757, 16129162359, 16218314255, 16306878529,
  16394855265, 16482244541, 16569046433, 16655261009, 16740888335, 16825928470, 16910381468, 16994247379, 17077526246, 17160218106,
  17242322992, 17323840930, 17404771939, 17485116032, 17564873217, 17644043493, 17722626855, 17800623291, 17878032782, 17954855299,
  18031090807, 18106739263, 18181800614, 18256274799, 18330161749, 18403461385, 18476173618, 18548298351, 18619835476, 18690784875,
  18761146420, 18830919972, 18900105381, 18968702486, 19036711114, 19104131079, 19170962183, 19237204216, 19302856954, 19367920160,
  19432393582, 19496276954, 19559569995, 19622272409, 19684383885, 19745904094, 19806832692, 19867169315, 19926913583, 19986065097,
  20044623438, 20102588167, 20159958826, 20216734935, 20272915991, 20328501468, 20383490816, 20437883461, 20491678800, 20544876206,
  20597475020, 20649474556, 20700874095, 20751672887, 20801870145, 20851465048, 20900456734, 20948844302, 20996626807, 21043803258,
  21090372615, 21136333785, 21181685618, 21226426902, 21270556357, 21314072629, 21356974281, 21399259784, 21440927502, 21481975670,
  21522405655, 21562218806, 21601416455, 21639999916, 21677970843, 21715331039, 21752081747, 21788224193, 21823759559, 21858689036,
  21893013797, 21926734997, 21959853772, 21992371216, 22024288432, 22055606503, 22086326495, 22116449456, 22145976390, 22174908257,
  22203246052, 22230990806, 22258143424, 22284704765, 22310675780, 22336057375, 22360850465, 22385056085, 22408675057, 22431708156,
  22454156167, 22476019915, 22497300147, 22517997593, 22538112965, 22557646954, 22576600235, 22594973493, 22612767393, 22629982553,
  22646619570, 22662679054, 22678161596, 22693067828, 22707398303, 22721153458, 22734333774, 22746939714, 22758972264, 22770431392,
  22781317532, 22791631098, 22801372485, 22810542066, 22819140195, 22827167205, 22834623408, 22841509061, 22847824435, 22853569779,
  22858745321, 22863351267, 22867387802, 22870855053, 22873753161, 22876082246, 22877842403, 22879033707, 22879656171, 22879709823,
  22879194668, 22878110687, 22876457838, 22874236054, 22871445244, 22868085292, 22864156018, 22859657257, 22854588818, 22848950485,
  22842742015, 22835963139, 22828614072, 22820695424, 22812206749, 22803147657, 22793517645, 22783316179, 22772542786, 22761196873,
  22749277816, 22736785513, 22723719275, 22710078380, 22695862074, 22681069570, 22665700048, 22649752653, 22633226595, 22616120948,
  22598434750, 22580167003, 22561316774, 22541882988, 22521864531, 22501260356, 22480069266, 22458290358, 22435922460, 22412964244,
  22389414337, 22365271319, 22340533724, 22315200159, 22289269059, 22262738808, 22235607739, 22207874130, 22179536335, 22150592521,
  22121040795, 22090879205, 22060105936, 22028719015, 21996716099, 21964095095, 21930853768, 21896989680, 21862500558, 21827383791,
  21791636991, 21755257349, 21718242196, 21680588712, 21642293971, 21603354972, 21563768590, 21523531570, 21482640566, 21441092112,
  21398882622, 21356008391, 21312465549, 21268250222, 21223358239, 21177785267, 21131526803, 21084578161, 21036934461, 20988590619,
  20939541327, 20889781042, 20839303968, 20788104099, 20736175046, 20683510097, 20630102188, 20575943868, 20521027258, 20465344010,
  20408885249, 20351641536, 20293602722, 20234757893, 20175095252, 20114601963, 20053263963, 19991065677, 19927989672, 19864016130,
  19799121211, 19733841927, 19668176573, 19602123418, 19535680722, 19468908324, 19401833470, 19334361739, 19266491328, 19198216148,
  19129538624, 19060456897, 18990969087, 18921073293, 18850763208, 18780041283, 18708905557, 18637354049, 18565384757, 18492991135,
  18420166554, 18346918057, 18273252769, 18199150080, 18124603131, 18049628470, 17974219204, 17898377873, 17822126167, 17745428310,
  17668277157, 17590675201, 17512629869, 17434128957, 17355170034, 17275750631, 17195868271, 17115520434, 17034709675, 16953433445,
  16871683990, 16789458654, 16706760025, 16623585414, 16539942741, 16455818625, 16371194078, 16286077040, 16200464627, 16114447531,
  16027851449, 15940756664, 15853160162, 15765058886, 15676449739, 15587329579, 15497695221, 15407543435, 15316865044, 15225662631,
  15133932825, 15041672205, 14948877301, 14855544589, 14761664304, 14667239014, 14572265034, 14476738635, 14380656005, 14284006817,
  14186793627, 14089012466, 13990659275, 13891729941, 13792220284, 13692126057, 13591442938, 13490159609, 13388278538, 13285795182,
  13182704917, 13079003038, 12974684759, 12869832980, 12764516073, 12658552695, 12551952452, 12444695060, 12336775012, 12228202089,
  12118955197, 12009028536, 11898511216, 11787302037, 11675394813, 11562783259, 11449460932, 11335421267, 11220657580, 11105180160,
  10988964837, 10872004481, 10754291767, 10635837241, 10516615213, 10396617884, 10275855953, 10154302472, 10032006623, 9908921537,
  9785018947, 9660289837, 9534724917, 9408314678, 9281070218, 9152960613, 9023975568, 8894104528, 8763336599, 8631683077,
  8499109932, 8365605292, 8231156952, 8095786636, 7959465175, 7822127168, 7683813143, 7544496606, 7404140422, 7262770426,
  7120326435, 6976843848, 6832248243, 6686560794, 6539752680, 6391803048, 6242695956, 6092407096, 5940910954, 5788188596,
  5634216346, 5478969661, 5322424770, 5164549314, 5005339203, 4844739049, 4682716962, 4519239318, 4354270311, 4187771669,
  4019703527, 3850022237, 3678682271, 3505634177, 3330836383, 3154216886, 2975713728, 2795259702, 2612781082, 2428196942,
  2241418581, 2052347113, 1860876586, 1666875428, 1470202078, 1270693665, 1068159581, 862375872, 653068729, 439902793,
  222450435, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 551 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 421 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 97594047 98350590 1000000 tailC_130_1024 421 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 277101666517 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    277101666517 * 756543 ^ 100 ≤ 1 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 551, (runPrimalTours 551 130 1024 100 (gsInitList180 551)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 551) (b := 130) (epsP := 1024) (s_sub_b := 421) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 97594047) (bp := 98350590) (p := 756543) (q := 1000000)
    (D := 1000000000) (A := 277101666517) (B := 1) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 551 170 44000 5 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 381) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 551 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 380) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 551 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 379) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 551 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 379) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 551 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 551 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 551 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 551 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 551 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 551 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 551 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 551 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 164311967 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 551 W14_D_FIN W14_EPS_172 (runCone 551 w14OuterCone c172_out) = 164311967 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 164311967 D24 (1338723 * 1338723) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 551 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 551 551 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 551 551 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 551, (gsSchedUQ24_180 551 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 551 w14OuterStages = (runPrimalTours 551 172 W14_EPS_172 23 (runPrimalTours 551 171 W14_EPS_172 3 (runPrimalTours 551 170 W14_EPS_172 5 (runPrimalTours 551 130 W14_EPS_PRE 100 (gsInitList180 551))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 551 w14OuterStages = (runPrimalTours 551 172 44000 23 (runPrimalTours 551 171 44000 3 (runPrimalTours 551 170 44000 5 (runPrimalTours 551 130 1024 100 (gsInitList180 551))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 551, (runPrimalTours 551 170 44000 5 (runPrimalTours 551 130 1024 100 (gsInitList180 551))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  have h2 : ∀ r ≤ 551, (runPrimalTours 551 171 44000 3 (runPrimalTours 551 170 44000 5 (runPrimalTours 551 130 1024 100 (gsInitList180 551)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 551 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 551) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 551) (le_refl 551)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 551) (le_refl 551)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 164311967 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 551 W14_D_FIN W14_EPS_172
            (runCone 551 w14OuterCone (gsSchedUQ24_180 551 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 551 W14_D_FIN W14_EPS_172 (runCone 551 w14OuterCone c172_out) := hmono_n
      _ = 164311967 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((164311967 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1338723 * 1338723 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
