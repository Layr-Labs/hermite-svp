import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 547` Hermite Multiplier (`gamma = 1292922 / 10000 = 129.292200`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 169x2 -> 170x3 -> 171x3 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `163144009` (`gamma_exact = 129.291604 <= 129.292200`).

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
def W14_GAMMA_NUM : Nat := 1292922
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 169 2 W14_EPS_172
  , .primal 170 3 W14_EPS_172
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
[0, 1379134848, 2753217920, 4122249216, 5486228736, 6845156480, 8199032448, 9547856640, 10891629056, 12230349696,
  13564018560, 14892635648, 16216200960, 17534714496, 18848176256, 20156586240, 21459944448, 22758250880, 24051505536, 25339708416,
  26622859520, 27900958848, 29174006400, 30442002176, 31704946176, 32962838400, 34215678848, 35463467520, 36706204416, 37943889536,
  39176522880, 40404104448, 41626634240, 42844112256, 44056538496, 45263912960, 46466235648, 47663506560, 48855725696, 50042893056,
  51225008640, 52402072448, 53574084480, 54741044736, 55902953216, 57059809920, 58211614848, 59358368000, 60500069376, 61636718976,
  62768316800, 63894862848, 65016357120, 66132799616, 67244190336, 68350529280, 69451816448, 70548051840, 71639235456, 72725367296,
  73806447360, 74882475648, 75953452160, 77019376896, 78080249856, 79136071040, 80186840448, 81232558080, 82273223936, 83308838016,
  84339400320, 85364910848, 86385369600, 87400776576, 88411131776, 89416435200, 90416686848, 91411886720, 92402034816, 93387131136,
  94367175680, 95342168448, 96312109440, 97276998656, 98236836096, 99191621760, 100141355648, 101086037760, 102025668096, 102960246656,
  103889773440, 104814248448, 105733671680, 106648043136, 107557362816, 108461630720, 109360846848, 110255011200, 111144123776, 112028184576,
  112907193600, 113781150848, 114650056320, 115513910016, 116372711936, 117226462080, 118075160448, 118918807040, 119757401856, 120590944896,
  121419436160, 122242875648, 123061263360, 123874599296, 124682883456, 125486115840, 126284296448, 127077425280, 127865502336, 128648527616,
  129426501120, 130199422848, 130967292800, 131730110976, 132487877376, 133240592000, 133988254848, 134730865920, 135468425216, 136200932736,
  136928388480, 137650792448, 138368144640, 139080445056, 139787693696, 140489890560, 141187035648, 141879128960, 142566170496, 143248160256,
  143925098240, 144596984448, 145263818880, 145925601536, 146582332416, 147234011520, 147880638848, 148522214400, 149158738176, 149790210176,
  150416630400, 151037998848, 151654315520, 152265580416, 152871793536, 153472954880, 154069064448, 154660122240, 155246128256, 155827082496,
  156402984960, 156973835648, 157539634560, 158100381696, 158656077056, 159206720640, 159752312448, 160292852480, 160828340736, 161358777216,
  161884161920, 162404494848, 162919776000, 163430005376, 163935182976, 164435308800, 164930382848, 165420405120, 165905375616, 166385294336,
  166860161280, 167329976448, 167794739840, 168254451456, 168709111296, 169158719360, 169603275648, 170042780160, 170477232896, 170906633856,
  171330983040, 171750280448, 172164526080, 172573719936, 172977862016, 173376952320, 173770990848, 174159977600, 174543912576, 174922795776,
  175296627200, 175665406848, 176029134720, 176387810816, 176741435136, 177090007680, 177433528448, 177771997440, 178105414656, 178433780096,
  178757093760, 179075355648, 179388565760, 179696724096, 179999830656, 180297885440, 180590888448, 180878839680, 181161739136, 181439586816,
  181712382720, 181980126848, 182242819200, 182500459776, 182753048576, 183000585600, 183243070848, 183480504320, 183712886016, 183940215936,
  184162494080, 184379720448, 184591895040, 184799017856, 185001088896, 185198108160, 185390075648, 185576991360, 185758855296, 185935667456,
  186107427840, 186274136448, 186435793280, 186592398336, 186743951616, 186890453120, 187031902848, 187168300800, 187299646976, 187425941376,
  187547184000, 187663374848, 187774513920, 187880601216, 187981636736, 188077620480, 188168552448, 188254432640, 188335261056, 188411037696,
  188481762560, 188547435648, 188608056960, 188663626496, 188714144256, 188759610240, 188800024448, 188835386880, 188865697536, 188890956416,
  188911163520, 188926318848, 188936422400, 188941474176, 188941474176, 188936422400, 188926318848, 188911163520, 188890956416, 188865697536,
  188835386880, 188800024448, 188759610240, 188714144256, 188663626496, 188608056960, 188547435648, 188481762560, 188411037696, 188335261056,
  188254432640, 188168552448, 188077620480, 187981636736, 187880601216, 187774513920, 187663374848, 187547184000, 187425941376, 187299646976,
  187168300800, 187031902848, 186890453120, 186743951616, 186592398336, 186435793280, 186274136448, 186107427840, 185935667456, 185758855296,
  185576991360, 185390075648, 185198108160, 185001088896, 184799017856, 184591895040, 184379720448, 184162494080, 183940215936, 183712886016,
  183480504320, 183243070848, 183000585600, 182753048576, 182500459776, 182242819200, 181980126848, 181712382720, 181439586816, 181161739136,
  180878839680, 180590888448, 180297885440, 179999830656, 179696724096, 179388565760, 179075355648, 178757093760, 178433780096, 178105414656,
  177771997440, 177433528448, 177090007680, 176741435136, 176387810816, 176029134720, 175665406848, 175296627200, 174922795776, 174543912576,
  174159977600, 173770990848, 173376952320, 172977862016, 172573719936, 172164526080, 171750280448, 171330983040, 170906633856, 170477232896,
  170042780160, 169603275648, 169158719360, 168709111296, 168254451456, 167794739840, 167329976448, 166860161280, 166385294336, 165905375616,
  165420405120, 164930382848, 164435308800, 163935182976, 163430005376, 162919776000, 162404494848, 161884161920, 161358777216, 160828340736,
  160292852480, 159752312448, 159206720640, 158656077056, 158100381696, 157539634560, 156973835648, 156402984960, 155827082496, 155246128256,
  154660122240, 154069064448, 153472954880, 152871793536, 152265580416, 151654315520, 151037998848, 150416630400, 149790210176, 149158738176,
  148522214400, 147880638848, 147234011520, 146582332416, 145925601536, 145263818880, 144596984448, 143925098240, 143248160256, 142566170496,
  141879128960, 141187035648, 140489890560, 139787693696, 139080445056, 138368144640, 137650792448, 136928388480, 136200932736, 135468425216,
  134730865920, 133988254848, 133240592000, 132487877376, 131730110976, 130967292800, 130199422848, 129426501120, 128648527616, 127865502336,
  127077425280, 126284296448, 125486115840, 124682883456, 123874599296, 123061263360, 122242875648, 121419436160, 120590944896, 119757401856,
  118918807040, 118075160448, 117226462080, 116372711936, 115513910016, 114650056320, 113781150848, 112907193600, 112028184576, 111144123776,
  110255011200, 109360846848, 108461630720, 107557362816, 106648043136, 105733671680, 104814248448, 103889773440, 102960246656, 102025668096,
  101086037760, 100141355648, 99191621760, 98236836096, 97276998656, 96312109440, 95342168448, 94367175680, 93387131136, 92402034816,
  91411886720, 90416686848, 89416435200, 88411131776, 87400776576, 86385369600, 85364910848, 84339400320, 83308838016, 82273223936,
  81232558080, 80186840448, 79136071040, 78080249856, 77019376896, 75953452160, 74882475648, 73806447360, 72725367296, 71639235456,
  70548051840, 69451816448, 68350529280, 67244190336, 66132799616, 65016357120, 63894862848, 62768316800, 61636718976, 60500069376,
  59358368000, 58211614848, 57059809920, 55902953216, 54741044736, 53574084480, 52402072448, 51225008640, 50042893056, 48855725696,
  47663506560, 46466235648, 45263912960, 44056538496, 42844112256, 41626634240, 40404104448, 39176522880, 37943889536, 36706204416,
  35463467520, 34215678848, 32962838400, 31704946176, 30442002176, 29174006400, 27900958848, 26622859520, 25339708416, 24051505536,
  22758250880, 21459944448, 20156586240, 18848176256, 17534714496, 16216200960, 14892635648, 13564018560, 12230349696, 10891629056,
  9547856640, 8199032448, 6845156480, 5486228736, 4122249216, 2753217920, 1379134848, 0]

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
[0, 197466718, 394214045, 590241988, 785550556, 980139756, 1174009596, 1367160084, 1559591227, 1751303032,
  1942295506, 2132568656, 2322122488, 2510957007, 2699072219, 2886468129, 3073144742, 3259102061, 3444340089, 3628858829,
  3812658282, 3995738449, 4178099330, 4359740924, 4540663229, 4720866242, 4900349959, 5079114373, 5257159478, 5434485265,
  5611091723, 5786978841, 5962146604, 6136594998, 6310324007, 6483333613, 6655623797, 6827194540, 6998045821, 7168177620,
  7337589915, 7506282684, 7674255905, 7841509556, 8008043614, 8173858057, 8338952862, 8503328007, 8666983471, 8829919232,
  8992135268, 9153631559, 9314408085, 9474464827, 9633801766, 9792418884, 9950316165, 10107493592, 10263951151, 10419688827,
  10574706607, 10729004480, 10882582434, 11035440461, 11187578552, 11338996700, 11489694899, 11639673145, 11788931434, 11937469765,
  12085288138, 12232386554, 12378765015, 12524423526, 12669362092, 12813580720, 12957079419, 13099858199, 13241917072, 13383256051,
  13523875150, 13663774386, 13802953776, 13941413340, 14079153098, 14216173071, 14352473283, 14488053759, 14622914524, 14757055606,
  14890477033, 15023178834, 15155161040, 15286423682, 15416966793, 15546790407, 15675894558, 15804279281, 15931944612, 16058890589,
  16185117248, 16310624628, 16435412768, 16559481706, 16682831482, 16805462135, 16927373706, 17048566234, 17169039759, 17288794321,
  17407829960, 17526146715, 17643744624, 17760623727, 17876784061, 17992225663, 18106948569, 18220952815, 18334238434, 18446805460,
  18558653924, 18669783856, 18780195285, 18889888237, 18998862736, 19107118805, 19214656464, 19321475731, 19427576621, 19532959146,
  19637623315, 19741569134, 19844796606, 19947305730, 20049096501, 20150168910, 20250522943, 20350158583, 20449075807, 20547274587,
  20644754891, 20741516679, 20837559907, 20932884523, 21027490470, 21121377683, 21214546090, 21306995611, 21398726157, 21489737632,
  21580029929, 21669602933, 21758456517, 21846590543, 21934004863, 22020699316, 22106673727, 22191927907, 22276461652, 22360274742,
  22443366939, 22525738022, 22607387789, 22688316056, 22768522654, 22848007431, 22926770250, 23004810996, 23082129563, 23158725860,
  23234599811, 23309751353, 23384180439, 23457887033, 23530871112, 23603132667, 23674671700, 23745488225, 23815582266, 23884953860,
  23953603053, 24021529902, 24088734474, 24155216844, 24220977097, 24286015327, 24350331636, 24413926134, 24476798939, 24538950175,
  24600379974, 24661088474, 24721075820, 24780342162, 24838887657, 24896712465, 24953816752, 25010200688, 25065864447, 25120808207,
  25175032150, 25228536466, 25281321356, 25333387024, 25384733674, 25435361513, 25485270745, 25534461578, 25582934217, 25630688867,
  25677725738, 25724045038, 25769646973, 25814531747, 25858699560, 25902150610, 25944885091, 25986903195, 26028205109, 26068791017,
  26108661096, 26147815520, 26186254456, 26223978067, 26260986510, 26297279934, 26332858485, 26367722302, 26401871516, 26435306250,
  26468026617, 26500032722, 26531324659, 26561902514, 26591766361, 26620916263, 26649352271, 26677074425, 26704082753, 26730377269,
  26755957974, 26780824856, 26804977889, 26828417031, 26851142223, 26873153392, 26894450446, 26915033276, 26934901755, 26954055737,
  26972495056, 26990219527, 27007228942, 27023523072, 27039101665, 27053964446, 27068111115, 27081541346, 27094254788, 27106251060,
  27117529754, 27128090433, 27137932628, 27147055840, 27155459534, 27163143141, 27170106055, 27176347631, 27181867185, 27186663989,
  27190737273, 27194086219, 27196709962, 27198607586, 27199778119, 27200220532, 27199933737, 27198916580, 27197167838, 27194686215,
  27191470337, 27187518745, 27182829887, 27177402113, 27171233661, 27164322650, 27156667062, 27148264729, 27139113306, 27129210238,
  27118557648, 27107157705, 27095012456, 27082123787, 27068493631, 27054123884, 27039017125, 27023174573, 27006598054, 26989289357,
  26971250234, 26952482400, 26932987532, 26912767270, 26891823217, 26870156893, 26847769826, 26824663506, 26800839385, 26776298878,
  26751043362, 26725074128, 26698392476, 26670999670, 26642896933, 26614085451, 26584566321, 26554340651, 26523409510, 26491773928,
  26459434895, 26426393362, 26392650240, 26358206398, 26323062614, 26287219677, 26250678335, 26213439297, 26175503228, 26136870751,
  26097543124, 26057522120, 26016808103, 25975401510, 25933302616, 25890511654, 25847028929, 25802854582, 25757988708, 25712432087,
  25666184715, 25619246540, 25571617463, 25523297334, 25474285956, 25424583082, 25374188544, 25323101992, 25271323023, 25218851180,
  25165686091, 25111827191, 25057273857, 25002025554, 24946081545, 24889441476, 24832104635, 24774070099, 24715336883, 24655903937,
  24595770147, 24534934492, 24473395723, 24411152519, 24348203490, 24284547173, 24220182202, 24155106961, 24089319754, 24022818806,
  23955602521, 23887669092, 23819016224, 23749641949, 23679544113, 23608720292, 23537168280, 23464885424, 23391869365, 23318117190,
  23243626171, 23168393379, 23092415748, 23015690114, 22938213149, 22859981356, 22780991119, 22701238668, 22620720073, 22539431252,
  22457367907, 22374525740, 22290900063, 22206485977, 22121278363, 22035271867, 21948460882, 21860839539, 21772401678, 21683140837,
  21593050225, 21502122784, 21410350958, 21317726772, 21224241799, 21129887110, 21034653224, 20938530053, 20841506829, 20743572054,
  20644713310, 20544917190, 20444169145, 20342453277, 20239752100, 20136046173, 20031313652, 19925529626, 19818664399, 19711323523,
  19603514921, 19495225214, 19386435418, 19277153474, 19167376501, 19057195195, 18946435255, 18835176968, 18723417321, 18611153262,
  18498381696, 18385099484, 18271303445, 18156990352, 18042151030, 17926788067, 17810898095, 17694477696, 17577523403, 17460031697,
  17341992815, 17223409330, 17104277561, 16984593782, 16864354185, 16743548447, 16622179129, 16500242266, 16377733802, 16254649629,
  16130985572, 16006737387, 15881900759, 15756464373, 15630430702, 15503795208, 15376553272, 15248700195, 15120231194, 14991229176,
  14861762519, 14731649885, 14600900886, 14469495243, 14337427456, 14204707312, 14071313723, 13937240895, 13802577945, 13667223681,
  13531171922, 13394416392, 13256950654, 13118768151, 12979862207, 12840243119, 12699886724, 12558785901, 12416933334, 12274339578,
  12130978953, 11986843668, 11841944432, 11696254307, 11549822486, 11402602110, 11254564923, 11105701920, 10956003823, 10805461136,
  10654084969, 10501844411, 10348729181, 10194728737, 10039832200, 9884050880, 9727350764, 9569719996, 9411146387, 9251651678,
  9091206720, 8929746130, 8767310457, 8603873227, 8439397326, 8273908613, 8107346928, 7939747695, 7771036519, 7601234601,
  7430313149, 7258251340, 7085033265, 6910634650, 6735030017, 6558200470, 6380122374, 6200771229, 6020123311, 5838146309,
  5654836187, 5470137614, 5284018761, 5096446070, 4907383807, 4716793777, 4524636200, 4330867522, 4135442316, 3938311245,
  3739432861, 3538735302, 3336156768, 3131630231, 2925082170, 2716431895, 2505590980, 2292460864, 2076935987, 1858885254,
  1638167701, 1414621224, 1188056238, 958250223, 724931517, 487768343, 246340234, 0]

private def eVec130 : List Nat :=
[0, 8272915, 16521309, 24744965, 32943671, 41117215, 49265385, 57387972, 65484769, 73555569,
  81600169, 89618364, 97609952, 105574734, 113512511, 121423086, 129306262, 137161845, 144989643, 152789464,
  160561118, 168304417, 176019175, 183705205, 191362324, 198990349, 206589101, 214158398, 221698064, 229207922,
  236687797, 244137515, 251556905, 258945796, 266304020, 273631408, 280927796, 288193018, 295426912, 302629317,
  309800073, 316939022, 324046008, 331120875, 338163471, 345173643, 352151242, 359096120, 366008128, 372887122,
  379732959, 386545495, 393324592, 400070109, 406781910, 413459860, 420103824, 426713670, 433289268, 439830489,
  446337204, 452809289, 459246620, 465649074, 472016530, 478348869, 484645974, 490907728, 497134019, 503324732,
  509479757, 515598985, 521682308, 527729619, 533740816, 539715794, 545654452, 551556692, 557422415, 563251524,
  569043926, 574799526, 580518233, 586199959, 591844613, 597452109, 603022363, 608555291, 614050811, 619508842,
  624929305, 630312124, 635657222, 640964526, 646233962, 651465460, 656658951, 661814365, 666931638, 672010703,
  677051498, 682053960, 687018030, 691943647, 696830756, 701679299, 706489222, 711260472, 715992999, 720686751,
  725341680, 729957739, 734534882, 739073065, 743572245, 748032380, 752453431, 756835358, 761178125, 765481695,
  769746034, 773971109, 778156887, 782303340, 786410437, 790478150, 794506454, 798495323, 802444733, 806354662,
  810225089, 814055994, 817847358, 821599165, 825311396, 828984040, 832617080, 836210506, 839764306, 843278470,
  846752990, 850187858, 853583068, 856938615, 860254495, 863530705, 866767245, 869964113, 873121311, 876238840,
  879316703, 882354906, 885353452, 888312348, 891231603, 894111224, 896951222, 899751606, 902512390, 905233585,
  907915207, 910557270, 913159793, 915722797, 918246303, 920730336, 923174922, 925580089, 927945867, 930272289,
  932559388, 934807199, 937015760, 939185111, 941315291, 943406343, 945458312, 947471244, 949445185, 951380185,
  953276295, 955133566, 956952052, 958731808, 960472891, 962175358, 963839270, 965464686, 967051668, 968600281,
  970110588, 971582656, 973016552, 974412344, 975770101, 977089896, 978371799, 979615884, 980822225, 981990898,
  983121978, 984215544, 985271673, 986290445, 987271941, 988216243, 989123432, 989993591, 990826807, 991623162,
  992382744, 993105639, 993791935, 994441721, 995055086, 995632120, 996172914, 996677559, 997146149, 997578776,
  997975534, 998336517, 998661821, 998951541, 999205775, 999424618, 999608169, 999756526, 999869788, 999948054,
  999991425, 1000000000, 999973881, 999913169, 999817966, 999688375, 999524499, 999326441, 999094305, 998828195,
  998528215, 998194472, 997827070, 997426116, 996991715, 996523974, 996022999, 995488899, 994921781, 994321752,
  993688921, 993023396, 992325286, 991594699, 990831745, 990036534, 989209175, 988349778, 987458453, 986535310,
  985580460, 984594014, 983576083, 982526777, 981446207, 980334486, 979191724, 978018033, 976813526, 975578312,
  974312506, 973016218, 971689560, 970332646, 968945587, 967528495, 966081483, 964604663, 963098148, 961562051,
  959996483, 958401558, 956777387, 955124084, 953441761, 951730531, 949990505, 948221798, 946424521, 944598786,
  942744813, 940862818, 938953018, 937015626, 935050854, 933058914, 931040013, 928994360, 926922160, 924823618,
  922698935, 920548314, 918371953, 916170051, 913942804, 911690407, 909413054, 907110936, 904784245, 902433168,
  900057894, 897658608, 895235496, 892788741, 890318525, 887825027, 885308428, 882768905, 880206633, 877621789,
  875014546, 872385076, 869733550, 867060138, 864365008, 861648327, 858910261, 856150974, 853370630, 850569391,
  847747418, 844904869, 842041903, 839158678, 836255348, 833332070, 830388995, 827426277, 824444067, 821442514,
  818421767, 815381974, 812323282, 809245835, 806149779, 803035256, 799902408, 796751376, 793582300, 790395320,
  787190572, 783968193, 780728319, 777471085, 774196624, 770905068, 767596550, 764271199, 760929145, 757570516,
  754195441, 750804045, 747396454, 743972793, 740533185, 737077753, 733606619, 730119903, 726617726, 723100205,
  719567460, 716019607, 712456763, 708879043, 705286561, 701679431, 698057766, 694421677, 690771275, 687106671,
  683427973, 679735291, 676028731, 672308401, 668574406, 664826851, 661065841, 657291479, 653503869, 649703111,
  645889307, 642062558, 638222962, 634370620, 630505628, 626628084, 622738085, 618835726, 614921103, 610994310,
  607055440, 603104587, 599141843, 595167298, 591181044, 587183171, 583173769, 579152925, 575120729, 571077266,
  567022625, 562956890, 558880148, 554792483, 550693979, 546584719, 542464787, 538334263, 534193231, 530052199,
  525911167, 521770135, 517629103, 513488071, 509347039, 505206007, 501064975, 496923943, 492782911, 488641879,
  484500847, 480359815, 476218783, 472077751, 467936719, 463795687, 459654655, 455513623, 451372591, 447231559,
  443090527, 438949495, 434808463, 430667431, 426526399, 422385366, 418244333, 414103300, 409962267, 405821234,
  401680201, 397539168, 393398135, 389257102, 385116069, 380975036, 376834003, 372692970, 368551937, 364410904,
  360269871, 356128838, 351987805, 347846772, 343705739, 339564706, 335423673, 331282640, 327141607, 323000574,
  318859541, 314718508, 310577475, 306436442, 302295409, 298154376, 294013343, 289872310, 285731277, 281590244,
  277449211, 273308178, 269167145, 265026112, 260885079, 256744046, 252603013, 248461980, 244320947, 240179914,
  236038881, 231897848, 227756815, 223615782, 219474749, 215333716, 211192683, 207051650, 202910617, 198769584,
  194628551, 190487518, 186346485, 182205452, 178064419, 173923386, 169782353, 165641320, 161500287, 157359254,
  153218221, 149077188, 144936155, 140795122, 136654089, 132513056, 128372023, 124230990, 120089957, 115948924,
  111807891, 107666858, 103525825, 99384792, 95243759, 91102726, 86961693, 82820660, 78679627, 74538594,
  70397561, 66256528, 62115495, 57974462, 53833429, 49692396, 45551363, 41410330, 37269297, 33128264,
  28987231, 24846198, 20705165, 16564132, 12423099, 8282066, 4141033, 0]

private def u130 : List Nat :=
[0, 197466719, 394214046, 590241989, 785550558, 980139758, 1174009598, 1367160087, 1559591230, 1751303035,
  1942295510, 2132568660, 2322122492, 2510957012, 2699072224, 2886468134, 3073144748, 3259102067, 3444340095, 3628858836,
  3812658289, 3995738456, 4178099338, 4359740932, 4540663237, 4720866250, 4900349968, 5079114382, 5257159487, 5434485275,
  5611091733, 5786978851, 5962146615, 6136595009, 6310324018, 6483333624, 6655623809, 6827194552, 6998045833, 7168177633,
  7337589928, 7506282697, 7674255918, 7841509570, 8008043628, 8173858071, 8338952877, 8503328022, 8666983486, 8829919247,
  8992135284, 9153631575, 9314408101, 9474464844, 9633801783, 9792418901, 9950316182, 10107493610, 10263951169, 10419688845,
  10574706625, 10729004499, 10882582453, 11035440480, 11187578571, 11338996720, 11489694919, 11639673165, 11788931454, 11937469786,
  12085288159, 12232386575, 12378765036, 12524423548, 12669362114, 12813580742, 12957079441, 13099858222, 13241917095, 13383256074,
  13523875173, 13663774409, 13802953800, 13941413364, 14079153122, 14216173095, 14352473308, 14488053784, 14622914549, 14757055631,
  14890477058, 15023178860, 15155161066, 15286423708, 15416966819, 15546790434, 15675894585, 15804279308, 15931944639, 16058890616,
  16185117276, 16310624656, 16435412796, 16559481734, 16682831510, 16805462164, 16927373735, 17048566263, 17169039788, 17288794350,
  17407829990, 17526146745, 17643744654, 17760623757, 17876784091, 17992225693, 18106948600, 18220952846, 18334238465, 18446805491,
  18558653955, 18669783887, 18780195317, 18889888269, 18998862768, 19107118837, 19214656496, 19321475763, 19427576654, 19532959179,
  19637623348, 19741569167, 19844796639, 19947305763, 20049096535, 20150168944, 20250522977, 20350158617, 20449075841, 20547274621,
  20644754925, 20741516714, 20837559942, 20932884558, 21027490505, 21121377718, 21214546125, 21306995646, 21398726192, 21489737668,
  21580029965, 21669602969, 21758456553, 21846590579, 21934004899, 22020699352, 22106673763, 22191927943, 22276461689, 22360274779,
  22443366976, 22525738059, 22607387826, 22688316093, 22768522691, 22848007468, 22926770287, 23004811034, 23082129601, 23158725898,
  23234599849, 23309751391, 23384180477, 23457887071, 23530871150, 23603132705, 23674671738, 23745488263, 23815582304, 23884953899,
  23953603092, 24021529941, 24088734513, 24155216883, 24220977136, 24286015366, 24350331675, 24413926173, 24476798978, 24538950214,
  24600380013, 24661088513, 24721075859, 24780342201, 24838887697, 24896712505, 24953816792, 25010200728, 25065864487, 25120808247,
  25175032190, 25228536506, 25281321396, 25333387064, 25384733714, 25435361553, 25485270785, 25534461618, 25582934257, 25630688907,
  25677725778, 25724045078, 25769647013, 25814531787, 25858699600, 25902150650, 25944885131, 25986903235, 26028205149, 26068791057,
  26108661136, 26147815560, 26186254496, 26223978107, 26260986550, 26297279974, 26332858525, 26367722342, 26401871556, 26435306290,
  26468026657, 26500032762, 26531324699, 26561902554, 26591766401, 26620916303, 26649352311, 26677074465, 26704082793, 26730377309,
  26755958014, 26780824896, 26804977929, 26828417071, 26851142263, 26873153432, 26894450486, 26915033316, 26934901795, 26954055777,
  26972495096, 26990219567, 27007228982, 27023523112, 27039101705, 27053964486, 27068111155, 27081541386, 27094254828, 27106251100,
  27117529794, 27128090473, 27137932668, 27147055880, 27155459574, 27163143181, 27170106095, 27176347671, 27181867225, 27186664029,
  27190737312, 27194086258, 27196710001, 27198607625, 27199778158, 27200220571, 27199933776, 27198916619, 27197167877, 27194686254,
  27191470376, 27187518784, 27182829926, 27177402152, 27171233700, 27164322689, 27156667100, 27148264767, 27139113344, 27129210276,
  27118557686, 27107157743, 27095012494, 27082123825, 27068493669, 27054123922, 27039017163, 27023174611, 27006598092, 26989289394,
  26971250271, 26952482437, 26932987569, 26912767307, 26891823254, 26870156930, 26847769863, 26824663543, 26800839422, 26776298915,
  26751043399, 26725074164, 26698392512, 26670999706, 26642896969, 26614085487, 26584566357, 26554340687, 26523409546, 26491773964,
  26459434931, 26426393397, 26392650275, 26358206433, 26323062649, 26287219712, 26250678370, 26213439332, 26175503263, 26136870786,
  26097543158, 26057522154, 26016808137, 25975401544, 25933302650, 25890511688, 25847028963, 25802854616, 25757988741, 25712432120,
  25666184748, 25619246573, 25571617496, 25523297367, 25474285989, 25424583115, 25374188576, 25323102024, 25271323055, 25218851212,
  25165686123, 25111827223, 25057273889, 25002025586, 24946081576, 24889441507, 24832104666, 24774070130, 24715336914, 24655903968,
  24595770178, 24534934523, 24473395753, 24411152549, 24348203520, 24284547203, 24220182232, 24155106991, 24089319784, 24022818835,
  23955602550, 23887669121, 23819016253, 23749641978, 23679544142, 23608720321, 23537168308, 23464885452, 23391869393, 23318117218,
  23243626199, 23168393407, 23092415776, 23015690141, 22938213176, 22859981383, 22780991146, 22701238695, 22620720100, 22539431278,
  22457367933, 22374525766, 22290900089, 22206486003, 22121278389, 22035271893, 21948460907, 21860839564, 21772401703, 21683140862,
  21593050250, 21502122809, 21410350982, 21317726796, 21224241823, 21129887134, 21034653248, 20938530077, 20841506853, 20743572077,
  20644713333, 20544917213, 20444169168, 20342453300, 20239752123, 20136046195, 20031313674, 19925529648, 19818664421, 19711323545,
  19603514943, 19495225235, 19386435439, 19277153495, 19167376522, 19057195216, 18946435276, 18835176988, 18723417341, 18611153282,
  18498381716, 18385099504, 18271303465, 18156990371, 18042151049, 17926788086, 17810898114, 17694477715, 17577523422, 17460031715,
  17341992833, 17223409348, 17104277579, 16984593800, 16864354203, 16743548464, 16622179146, 16500242283, 16377733819, 16254649646,
  16130985589, 16006737403, 15881900775, 15756464389, 15630430718, 15503795224, 15376553288, 15248700210, 15120231209, 14991229191,
  14861762534, 14731649900, 14600900901, 14469495257, 14337427470, 14204707326, 14071313737, 13937240909, 13802577959, 13667223694,
  13531171935, 13394416405, 13256950667, 13118768164, 12979862220, 12840243131, 12699886736, 12558785913, 12416933346, 12274339590,
  12130978965, 11986843679, 11841944443, 11696254318, 11549822497, 11402602121, 11254564934, 11105701930, 10956003833, 10805461146,
  10654084979, 10501844421, 10348729191, 10194728746, 10039832209, 9884050889, 9727350773, 9569720005, 9411146396, 9251651686,
  9091206728, 8929746138, 8767310465, 8603873235, 8439397334, 8273908620, 8107346935, 7939747702, 7771036526, 7601234608,
  7430313156, 7258251346, 7085033271, 6910634656, 6735030023, 6558200476, 6380122380, 6200771234, 6020123316, 5838146314,
  5654836192, 5470137619, 5284018766, 5096446074, 4907383811, 4716793781, 4524636204, 4330867526, 4135442320, 3938311248,
  3739432864, 3538735305, 3336156771, 3131630234, 2925082173, 2716431897, 2505590982, 2292460866, 2076935989, 1858885256,
  1638167703, 1414621225, 1188056239, 958250224, 724931518, 487768344, 246340235, 0]

private def c169_out : List Nat :=
[0, 180949066, 361254163, 540914981, 719931212, 898302551, 1076028694, 1253109340, 1429544188, 1605332941,
  1780475304, 1954970982, 2128819683, 2302021117, 2474574996, 2646481032, 2817738941, 2988348440, 3158309248, 3327621084,
  3496283671, 3664296731, 3831659990, 3998373174, 4164436011, 4329848231, 4494609564, 4658719742, 4822178498, 4984985566,
  5147140683, 5308643584, 5469494008, 5629691692, 5789236377, 5948127803, 6106365710, 6263949841, 6420879938, 6577155743,
  6732777000, 6887743453, 7042054845, 7195710921, 7348711425, 7501056101, 7652744693, 7803776945, 7954152601, 8103871404,
  8252933097, 8401337421, 8549084118, 8696172928, 8842603591, 8988375845, 9133489427, 9277944072, 9421739514, 9564875485,
  9707351716, 9849167934, 9990323866, 10130819234, 10270653760, 10409827161, 10548339153, 10686189446, 10823377749, 10959903765,
  11095767195, 11230967734, 11365505073, 11499378898, 11632588889, 11765134721, 11897016062, 12028232574, 12158783911, 12288669720,
  12417889639, 12546443296, 12674330311, 12801550313, 12928102944, 13053987856, 13179204711, 13303753181, 13427632948, 13550843707,
  13673385160, 13795257019, 13916459004, 14036990844, 14156852279, 14276043056, 14394562930, 14512411666, 14629589035, 14746094818,
  14861928801, 14977090780, 15091580557, 15205397941, 15318542748, 15431014800, 15542813926, 15653939962, 15764392748, 15874172132,
  15983277966, 16091710108, 16199468422, 16306552775, 16412963041, 16518699097, 16623760826, 16728148114, 16831860851, 16934898931,
  17037262252, 17138950715, 17239964225, 17340302692, 17439966035, 17538954175, 17637267035, 17734904540, 17831866616, 17928153191,
  18023764193, 18118699552, 18212959201, 18306543074, 18399451104, 18491683224, 18583239367, 18674119466, 18764323452, 18853851256,
  18942702807, 19030878034, 19118376863, 19205199218, 19291345023, 19376814197, 19461606658, 19545722321, 19629161100, 19711922905,
  19794007644, 19875415219, 19956145529, 20036198467, 20115573923, 20194271781, 20272291920, 20349634213, 20426298526, 20502284721,
  20577592652, 20652222167, 20726173105, 20799445299, 20872038575, 20943952749, 21015187628, 21085743011, 21155618687, 21224814435,
  21293330023, 21361165209, 21428319740, 21494793350, 21560585762, 21625696686, 21690125818, 21753872840, 21816937421, 21879319214,
  21941017856, 22002032968, 22062364154, 22122011000, 22180973074, 22239249924, 22296841079, 22353746045, 22409964308, 22465495328,
  22520338542, 22574493361, 22627959169, 22680735322, 22732821146, 22784215936, 22834918954, 22884929425, 22934246539, 22982869444,
  23030797247, 23078029009, 23124563743, 23170400410, 23215537914, 23259975097, 23303710734, 23346743525, 23389072087, 23430694944,
  23471610512, 23511817080, 23551316537, 23590111117, 23628203201, 23665594597, 23702287093, 23738282428, 23773582348, 23808188575,
  23842102811, 23875326737, 23907861986, 23939710196, 23970872984, 24001351945, 24031148654, 24060264637, 24088701371, 24116460368,
  24143543171, 24169951194, 24195685801, 24220748445, 24245140531, 24268863470, 24291918793, 24314307811, 24336031784, 24357091980,
  24377489703, 24397226178, 24416302606, 24434720169, 24452480026, 24469583315, 24486031181, 24501824748, 24516965088, 24531453250,
  24545290292, 24558477251, 24571015204, 24582905142, 24594147939, 24604744510, 24614695747, 24624003074, 24632666876, 24640688009,
  24648067308, 24654805583, 24660903622, 24666362190, 24671182029, 24675363856, 24678908330, 24681816122, 24684087878, 24685724221,
  24686725750, 24687093038, 24686826599, 24685926957, 24684394612, 24682230040, 24679433690, 24676005948, 24671947213, 24667257858,
  24661938229, 24655988647, 24649409405, 24642200770, 24634362982, 24625896212, 24616800645, 24607076438, 24596723719, 24585742589,
  24574133118, 24561895868, 24549031801, 24535540801, 24521422809, 24506677646, 24491305103, 24475305029, 24458677149, 24441421155,
  24423537269, 24405025113, 24385884273, 24366114303, 24345714719, 24324685002, 24303024596, 24280733010, 24257809613, 24234253734,
  24210064664, 24185241761, 24159784233, 24133691249, 24106962044, 24079595699, 24051591591, 24022948824, 23993666339, 23963743032,
  23933177748, 23901969285, 23870116512, 23837618122, 23804472755, 23770678997, 23736235378, 23701140503, 23665392783, 23628990570,
  23591932153, 23554215959, 23515840252, 23476802920, 23437102102, 23396735792, 23355701776, 23313998007, 23271622092, 23228571863,
  23184844724, 23140438220, 23095349740, 23049576564, 23003115895, 22955964808, 22908120245, 22859579054, 22810337961, 22760393566,
  22709742349, 22658380619, 22606304683, 22553510543, 22499994034, 22445750817, 22390776368, 22335065963, 22278614670, 22221417327,
  22163468534, 22104762631, 22045293744, 21985055608, 21924041629, 21862244855, 21799657937, 21736273093, 21672082060, 21607076039,
  21541245658, 21474580820, 21407070652, 21338703379, 21269466170, 21199344944, 21128324083, 21056386077, 20983510990, 20909674792,
  20835449053, 20760893612, 20686035714, 20610780939, 20535127484, 20459069260, 20382608693, 20305743923, 20228473069, 20150794231,
  20072701102, 19994196133, 19915277364, 19835942812, 19756190476, 19676013811, 19595406186, 19514374645, 19432926314, 19351040581,
  19268710588, 19185952883, 19102760573, 19019136198, 18935101448, 18850620547, 18765686351, 18680301351, 18594472976, 18508189020,
  18421447053, 18334244606, 18246579202, 18158448322, 18069854519, 17980795245, 17891262746, 17801254366, 17710772693, 17619815038,
  17528389322, 17436482162, 17344074571, 17251174489, 17157779032, 17063978892, 16969599766, 16874721937, 16779342391, 16683458071,
  16587065880, 16490162676, 16392745274, 16294810444, 16196349009, 16097363552, 15997850702, 15897807038, 15797229090, 15696113334,
  15594450005, 15492241671, 15389484647, 15286175204, 15182309530, 15077877298, 14972881064, 14867316859, 14761180624, 14654468246,
  14547175545, 14439298274, 14330832111, 14221765738, 14112101623, 14001835223, 13890961914, 13779476991, 13667375668, 13554740845,
  13441640895, 13327894473, 13213511186, 13098470750, 12982767658, 12866411691, 12749381755, 12631672050, 12513371686, 12394379464,
  12274689196, 12154294598, 12033189227, 11911366518, 11788819787, 11665559323, 11541560956, 11416817556, 11291321798, 11165084228,
  11038079156, 10910298783, 10781753808, 10652417283, 10522338390, 10391470260, 10259784626, 10127272472, 9993924508, 9859731226,
  9724703723, 9588811074, 9452042985, 9314388901, 9175837928, 9036401362, 8896045173, 8754757489, 8612526105, 8469372745,
  8325268240, 8180147189, 8034050120, 7886950539, 7738811311, 7589658271, 7439431236, 7288165605, 7135786956, 6982316463,
  6827725305, 6671992629, 6515102493, 6357030589, 6197751404, 6037246002, 5875490708, 5712460979, 5548133045, 5382474545,
  5215481390, 5047098192, 4877293061, 4706032373, 4533280322, 4358998636, 4183147450, 4005683116, 3826560106, 3645728968,
  3463148130, 3278745589, 3092459387, 2904222317, 2713960653, 2521593469, 2327032064, 2130177552, 1930923981, 1729139779,
  1524683385, 1317391928, 1107074800, 893508047, 676417861, 455468881, 230233479, 0]

private def c170_out : List Nat :=
[0, 168818238, 337023797, 504616588, 671596521, 837963505, 1003717448, 1168858256, 1333385835, 1497300089,
  1660600921, 1823288232, 1985361922, 2146821888, 2307668026, 2467900230, 2627518391, 2786522400, 2944912143, 3102687504,
  3259848366, 3416394607, 3572326104, 3727642729, 3882344352, 4036430838, 4189902051, 4342757848, 4494998083, 4646622607,
  4797631264, 4948023895, 5097800335, 5246960413, 5395503953, 5543430773, 5690740684, 5837433490, 5983508986, 6128966961,
  6273807195, 6418029477, 6561633607, 6704619397, 6846986674, 6988735272, 7129865036, 7270375821, 7410267490, 7549539915,
  7688192977, 7826226566, 7963640581, 8100434928, 8236609522, 8372164286, 8507099151, 8641414055, 8775108944, 8908183771,
  9040638497, 9172473089, 9303687522, 9434281776, 9564255838, 9693609703, 9822343373, 9950456855, 10077950162, 10204823313,
  10331076333, 10456709252, 10581722106, 10706114935, 10829887785, 10953040707, 11075573755, 11197486989, 11318780474, 11439454278,
  11559508474, 11678943139, 11797758354, 11915954204, 12033530777, 12150488164, 12266826461, 12382545768, 12497646187, 12612127821,
  12725990778, 12839235168, 12951861103, 13063868697, 13175258067, 13286029333, 13396182615, 13505718036, 13614635720, 13722935793,
  13830618382, 13937683616, 14044131625, 14149962538, 14255176487, 14359773604, 14463754022, 14567117873, 14669865290, 14771996406,
  14873511355, 14974410269, 15074693280, 15174360521, 15273412123, 15371848217, 15469668932, 15566874397, 15663464739, 15759440083,
  15854800554, 15949546278, 16043677384, 16137193999, 16230096248, 16322384252, 16414058130, 16505117997, 16595563966, 16685396145,
  16774614643, 16863219564, 16951211008, 17038589071, 17125353844, 17211505414, 17297043863, 17381969268, 17466281701, 17549981229,
  17633067913, 17715541808, 17797402965, 17878651428, 17959287234, 18039310415, 18118720997, 18197519000, 18275704437, 18353277313,
  18430237626, 18506585364, 18582320510, 18657443037, 18731952909, 18805850082, 18879134501, 18951806105, 19023864820, 19095310564,
  19166143244, 19236362757, 19305968989, 19374961815, 19443341098, 19511106689, 19578258426, 19644796135, 19710719629, 19776028707,
  19840723154, 19904802742, 19968267226, 20031116348, 20093349832, 20154967388, 20215968706, 20276353461, 20336121310, 20395271889,
  20453804817, 20511719691, 20569016090, 20625693569, 20681751662, 20737189879, 20792007705, 20846204601, 20899780000, 20952733308,
  21005063903, 21056771131, 21107854308, 21158312716, 21208145602, 21257352176, 21305931609, 21353883030, 21401205525, 21447898132,
  21493959840, 21539389584, 21584186240, 21628348623, 21671875476, 21714765470, 21757017188, 21798629121, 21839599651, 21879927027,
  21919612751, 21958658306, 21997065519, 22034836365, 22071972253, 22108474573, 22144344671, 22179583899, 22214193591, 22248175060,
  22281529603, 22314258470, 22346362919, 22377844189, 22408703500, 22438942053, 22468561003, 22497561460, 22525944569, 22553711509,
  22580863332, 22607401043, 22633325739, 22658638469, 22683340291, 22707432385, 22730915713, 22753791189, 22776059737, 22797722320,
  22818779822, 22839233108, 22859083024, 22878330395, 22896976028, 22915020740, 22932465327, 22949310536, 22965557093, 22981205735,
  22996257180, 23010712188, 23024571435, 23037835481, 23050504931, 23062580369, 23074062908, 23084952630, 23095250088, 23104955816,
  23114070324, 23122594103, 23130527622, 23137871329, 23144625649, 23150790951, 23156367618, 23161356010, 23165756465, 23169569299,
  23172794805, 23175433216, 23177484780, 23178949722, 23179828243, 23180120520, 23179826669, 23178946821, 23177481081, 23175429531,
  23172792228, 23169569203, 23165760464, 23161365991, 23156385700, 23150819521, 23144667357, 23137929085, 23130604555, 23122693589,
  23114196499, 23105113997, 23095445723, 23085191377, 23074350541, 23062922767, 23050907667, 23038304732, 23025113420, 23011333718,
  22996965018, 22982006678, 22966458023, 22950318345, 22933586901, 22916262913, 22898345668, 22879834315, 22860727966, 22841025696,
  22820726646, 22799829812, 22778334150, 22756238685, 22733542289, 22710244130, 22686343105, 22661837952, 22636727362, 22611009980,
  22584684404, 22557749303, 22530203174, 22502044462, 22473271558, 22443882799, 22413876599, 22383251180, 22352004705, 22320135277,
  22287641136, 22254520362, 22220770661, 22186389992, 22151376170, 22115726803, 22079439666, 22042512193, 22004942041, 21966726444,
  21927862775, 21888348255, 21848179998, 21807355040, 21765870293, 21723722536, 21680908456, 21637424621, 21593267473, 21548433337,
  21502918368, 21456718720, 21409830244, 21362248628, 21313969386, 21264987850, 21215299153, 21164898222, 21113779758, 21061938225,
  21009367828, 20956062563, 20902016036, 20847221527, 20791671961, 20735359869, 20678277352, 20620416034, 20561767008, 20502320795,
  20442067198, 20380995248, 20319093082, 20256347786, 20192745203, 20128269651, 20062903566, 19996626972, 19929415824, 19861816875,
  19793828385, 19725510193, 19656889545, 19587872020, 19518455814, 19448634840, 19378411522, 19307784001, 19236750396, 19165308808,
  19093452929, 19021185210, 18948503690, 18875406388, 18801891302, 18727951886, 18653581511, 18578787219, 18503576137, 18427927654,
  18351834911, 18275314455, 18198359395, 18120972270, 18043174769, 17964931117, 17886234170, 17807086420, 17727495294, 17647448587,
  17566943869, 17485978672, 17404550518, 17322656887, 17240300334, 17157478309, 17074183059, 16990411928, 16906167504, 16821447098,
  16736258631, 16650588720, 16564418379, 16477755546, 16390597338, 16303034448, 16214892572, 16126251993, 16037109696, 15947462626,
  15857307684, 15766641729, 15675461576, 15583763996, 15491539810, 15398791603, 15305516003, 15211709589, 15117368891, 15022490385,
  14927064305, 14831093221, 14734573447, 14637501254, 14539872829, 14441677847, 14342918863, 14243591908, 14143692922, 14043217793,
  13942162342, 13840522320, 13738293407, 13635464284, 13532037419, 13428008269, 13323372210, 13218124537, 13112260463, 13005862889,
  12899000188, 12791491016, 12683344979, 12574541792, 12465075949, 12354957232, 12244164545, 12132692089, 12020628974, 11907874001,
  11794420982, 11680263634, 11565395512, 11449810053, 11333500572, 11216477358, 11098716241, 10980210090, 10860951581, 10740951260,
  10620183438, 10498640315, 10376332590, 10253233314, 10129391671, 10004760791, 9879312407, 9753037502, 9625926787, 9497970754,
  9369180500, 9239525101, 9108994262, 8977577428, 8845263705, 8712064388, 8577945449, 8442895015, 8306900880, 8169984769,
  8032117513, 7893233711, 7753373891, 7612511560, 7470609581, 7327693791, 7183704006, 7038675625, 6892534226, 6745300983,
  6596947075, 6447451649, 6296798762, 6144964107, 5991922171, 5837654018, 5682135973, 5525343494, 5367252809, 5207831558,
  5047075652, 4884929704, 4721361823, 4556338385, 4389823584, 4221779148, 4052165211, 3880938126, 3708052365, 3533458477,
  3357114889, 3178949597, 2998900645, 2816900825, 2632876411, 2446746477, 2258422322, 2067805059, 1874788738, 1679241786,
  1481022641, 1279968433, 1075888554, 868559051, 657706114, 442994383, 223996230, 0]

private def c171_out : List Nat :=
[0, 164993785, 329389712, 493187752, 656387874, 818990047, 980994237, 1142400408, 1303208522, 1463418538,
  1623030413, 1782044103, 1940459559, 2098276731, 2255495566, 2412116007, 2568137994, 2723561465, 2878386354, 3032612591,
  3186240103, 3339268812, 3491698637, 3643529493, 3794761289, 3945393931, 4095427319, 4244861348, 4393695908, 4541930883,
  4689566152, 4836601585, 4983037049, 5128872401, 5274107491, 5418742162, 5562776248, 5706209574, 5849041973, 5991273288,
  6132903372, 6273932088, 6414359311, 6554184924, 6693408819, 6832030896, 6970051062, 7107469234, 7244285334, 7380499293,
  7516111050, 7651120549, 7785527743, 7919332592, 8052535061, 8185135123, 8317132757, 8448527947, 8579320686, 8709510970,
  8839098803, 8968084193, 9096467155, 9224247709, 9351425881, 9478001702, 9603975209, 9729346443, 9854115449, 9978282278,
  10101846984, 10224809627, 10347170269, 10468928977, 10590085823, 10710640880, 10830594227, 10949945946, 11068696122, 11186844843,
  11304392201, 11421338291, 11537683210, 11653427058, 11768569938, 11883111957, 11997053222, 12110393843, 12223133932, 12335273602,
  12446812969, 12557752150, 12668091264, 12777830430, 12886969771, 12995509408, 13103449466, 13210790068, 13317531340, 13423673408,
  13529216397, 13634160435, 13738505648, 13842252163, 13945400107, 14047949606, 14149900786, 14251253774, 14352008694, 14452165671,
  14551724828, 14650686288, 14749050173, 14846816603, 14943985696, 15040557569, 15136532337, 15231910114, 15326691012, 15420875143,
  15514462622, 15607453562, 15699848072, 15791646260, 15882848228, 15973454076, 16063463899, 16152877790, 16241695840, 16329918136,
  16417544760, 16504575790, 16591011298, 16676851352, 16762096015, 16846745344, 16930799391, 17014258203, 17097121821, 17179390280,
  17261063608, 17342141828, 17422624956, 17502513001, 17581805967, 17660503852, 17738606646, 17816114330, 17893026879, 17969344259,
  18045066428, 18120193335, 18194724920, 18268661115, 18342001841, 18414747011, 18486896527, 18558450281, 18629408155, 18699770020,
  18769535738, 18838705157, 18907278114, 18975254434, 19042633929, 19109416399, 19175601630, 19241189395, 19306179453, 19370571548,
  19434365410, 19497560752, 19560157273, 19622154655, 19683552562, 19744350641, 19804548522, 19864145814, 19923142109, 19981536978,
  20039329971, 20096520617, 20153108423, 20209092872, 20264473423, 20319249509, 20373420537, 20426985887, 20479944909, 20532296924,
  20584041222, 20635177058, 20685703654, 20735620194, 20784925824, 20833619649, 20881700729, 20929168078, 20976020661, 21022257389,
  21067877116, 21112878633, 21157260663, 21201021854, 21244160770, 21286675882, 21328565552, 21369828013, 21410464675, 21450476931,
  21489866153, 21528634057, 21566782508, 21604312807, 21641226238, 21677524041, 21713207463, 21748277733, 21782736063, 21816583645,
  21849821628, 21882451168, 21914473404, 21945889456, 21976700425, 22006907369, 22036511299, 22065513263, 22093914344, 22121715498,
  22148917635, 22175521757, 22201528820, 22226939788, 22251755748, 22275977570, 22299606077, 22322642103, 22345086521, 22366940125,
  22388203692, 22408877980, 22428963728, 22448461655, 22467372491, 22485696948, 22503435688, 22520589353, 22537158596, 22553144052,
  22568546398, 22583366228, 22597604022, 22611260303, 22624335576, 22636830871, 22648746195, 22660082022, 22670838808, 22681016987,
  22690616972, 22699639156, 22708083912, 22715951590, 22723242485, 22729956906, 22736095140, 22741657452, 22746644086, 22751055263,
  22754891146, 22758151913, 22760837718, 22762948692, 22764484945, 22765446524, 22765833492, 22765645887, 22764883725, 22763546996,
  22761635666, 22759149677, 22756088946, 22752453324, 22748242677, 22743456846, 22738095646, 22732158864, 22725646262, 22718558087,
  22710894985, 22702656538, 22693842386, 22684452052, 22674485031, 22663940878, 22652819026, 22641118878, 22628840362, 22615982814,
  22602545539, 22588527807, 22573928857, 22558747892, 22542984082, 22526636662, 22509704729, 22492187345, 22474083533, 22455392385,
  22436112847, 22416243826, 22395784299, 22374733089, 22353089315, 22330851827, 22308019317, 22284590430, 22260563766, 22235937878,
  22210711392, 22184882760, 22158450384, 22131412614, 22103767745, 22075514149, 22046650007, 22017173442, 21987082517, 21956375433,
  21925050232, 21893104583, 21860536407, 21827343481, 21793523380, 21759073842, 21723992268, 21688276280, 21651923079, 21614930007,
  21577294251, 21539012895, 21500082946, 21460501285, 21420264663, 21379369740, 21337813056, 21295591029, 21252699957, 21209135972,
  21164895204, 21119973482, 21074366472, 21028069671, 20981078390, 20933387746, 20884992650, 20835887788, 20786067611, 20735526313,
  20684257879, 20632255908, 20579513674, 20526024098, 20471779710, 20416772611, 20360994430, 20304436266, 20247088651, 20188941403,
  20129983571, 20070203316, 20009587753, 19948122764, 19885792711, 19822580087, 19758464986, 19693423458, 19627995860, 19562180461,
  19495975521, 19429440879, 19362603781, 19295369806, 19227737151, 19159699727, 19091259959, 19022415988, 18953165934, 18883507896,
  18813435567, 18742951398, 18672053428, 18600739676, 18529008140, 18456852274, 18384265449, 18311254707, 18237827175, 18163962242,
  18089653049, 18014916143, 17939744633, 17864141058, 17788127107, 17711667005, 17634753608, 17557389408, 17479581832, 17401318675,
  17322597507, 17243415860, 17163771256, 17083661175, 17003088172, 16922049697, 16840537997, 16758550416, 16676089542, 16593152687,
  16509747770, 16425861410, 16341474619, 16256595337, 16171220679, 16085441339, 15999083013, 15912225984, 15824867237, 15737003717,
  15648632325, 15559749920, 15470353317, 15380439287, 15289998651, 15199033994, 15107541944, 15015519080, 14922961932, 14829866976,
  14736224446, 14642036912, 14547300688, 14452012045, 14356167170, 14259755738, 14162780304, 14065236899, 13967121464, 13868429886,
  13769157985, 13669301513, 13568856150, 13467810577, 13366167262, 13263921662, 13161069153, 13057605030, 12953524506, 12848910482,
  12743831331, 12638105709, 12531743222, 12424723585, 12317041292, 12208706125, 12099696988, 11990008082, 11879728517, 11768757094,
  11657087625, 11544713827, 11431629255, 11317827346, 11203301415, 11088061751, 10972084184, 10855361584, 10737886625, 10619669854,
  10500685582, 10380926009, 10260401834, 10139086109, 10017028016, 9894180686, 9770515852, 9646024497, 9520697333, 9394524850,
  9267518146, 9139646297, 9010899008, 8881265724, 8750735551, 8619319785, 8486984396, 8353717512, 8219506927, 8084374366,
  7948290661, 7811190409, 7673114139, 7534035358, 7393916929, 7252784689, 7110578454, 6967333623, 6822975774, 6677526081,
  6530955723, 6383243847, 6234374510, 6084323405, 5933065019, 5780580416, 5626845921, 5471836992, 5315529857, 5157892156,
  4998919800, 4838557402, 4676773071, 4513533183, 4348801932, 4182541046, 4014710659, 3845267124, 3674164913, 3501354575,
  3326794537, 3150412795, 2972147393, 2791931123, 2609690259, 2425343875, 2238803270, 2049969557, 1858736786, 1664973384,
  1468537789, 1269267132, 1066970803, 861424850, 652355463, 439427282, 222212679, 0]

private def c172_m0 : List Nat :=
[0, 163145885, 325700994, 487665317, 649038842, 809821556, 970013442, 1129614481, 1288624652, 1447043930,
  1604872288, 1762109695, 1918756118, 2074811521, 2230275863, 2385149100, 2539431184, 2693122064, 2846221684, 2998729985,
  3150646902, 3301972367, 3452706306, 3602848640, 3752399285, 3901358151, 4049725143, 4197500159, 4344683091, 4491273824,
  4637272236, 4782678198, 4927491571, 5071712209, 5215339956, 5358374665, 5500816198, 5642664424, 5783919222, 5924580481,
  6064648101, 6204121990, 6343002063, 6481288243, 6618980460, 6756078652, 6892582763, 7028492744, 7163808554, 7298530157,
  7432657525, 7566190635, 7699129471, 7831474022, 7963224284, 8094380258, 8224941952, 8354909378, 8484282553, 8613061499,
  8741246245, 8868836824, 8995833275, 9122235641, 9248043969, 9373258312, 9497878726, 9621905272, 9745338014, 9868177020,
  9990422362, 10112074115, 10233132358, 10353597174, 10473468647, 10592746866, 10711431922, 10829523910, 10947022927, 11063929072,
  11180242448, 11295963159, 11411091311, 11525627016, 11639570384, 11752921528, 11865680562, 11977847602, 12089422765, 12200406169,
  12310797935, 12420598184, 12529807037, 12638424617, 12746451048, 12853886454, 12960730959, 13066984688, 13172647766, 13277720319,
  13382202471, 13486094346, 13589396070, 13692107766, 13794229557, 13895761567, 13996703916, 14097056726, 14196820117, 14295994207,
  14394579113, 14492574950, 14589981833, 14686799873, 14783029180, 14878669863, 14973722027, 15068185779, 15162061229, 15255348482,
  15348047642, 15440158809, 15531682079, 15622617544, 15712965294, 15802725413, 15891897985, 15980483089, 16068480799, 16155891185,
  16242714311, 16328950237, 16414599017, 16499660701, 16584135332, 16668022948, 16751323580, 16834037255, 16916163992, 16997703805,
  17078656701, 17159022679, 17238801734, 17317993854, 17396599020, 17474617204, 17552048370, 17628892474, 17705149465, 17780819281,
  17855901853, 17930397103, 18004304941, 18077625270, 18150357983, 18222502961, 18294060076, 18365029189, 18435410151, 18505202800,
  18574406963, 18643022455, 18711049077, 18778486620, 18845334859, 18911593557, 18977262462, 19042341309, 19106829817, 19170727689,
  19234034614, 19296750264, 19358874294, 19420406341, 19481346025, 19541692946, 19601446685, 19660606804, 19719172845, 19777144327,
  19834520748, 19891301582, 19947486279, 20003074264, 20058064935, 20112457664, 20166251794, 20219446637, 20272041475, 20324035557,
  20375428098, 20426218275, 20476405227, 20525988053, 20574965808, 20623337501, 20671102092, 20718258488, 20764805539, 20810742032,
  20856066688, 20900778154, 20944874992, 20988355673, 21031218561, 21073461891, 21115087030, 21156095328, 21196488116, 21236266708,
  21275432758, 21313988069, 21351933885, 21389271431, 21426001890, 21462126453, 21497646292, 21532562562, 21566876400, 21600588900,
  21633701164, 21666214276, 21698129302, 21729447290, 21760169244, 21790296124, 21819828925, 21848768678, 21877116288, 21904872614,
  21932038608, 21958615175, 21984603229, 22010003807, 22034817730, 22059045774, 22082688723, 22105747402, 22128222559, 22150114924,
  22171425208, 22192154103, 22212302283, 22231870433, 22250859219, 22269269259, 22287101150, 22304355502, 22321032905, 22337133993,
  22352659317, 22367609315, 22381984468, 22395785239, 22409012614, 22421666561, 22433747514, 22445255888, 22456192077, 22466556455,
  22476349375, 22485571170, 22494222152, 22502302579, 22509812720, 22516752826, 22523123124, 22528923821, 22534155102, 22538817093,
  22542909936, 22546433750, 22549388631, 22551774653, 22553591830, 22554840190, 22555519738, 22555630454, 22555172297, 22554145200,
  22552549072, 22550383797, 22547649195, 22544345101, 22540471324, 22536027648, 22531013830, 22525429601, 22519275176, 22512551166,
  22505257123, 22497392659, 22488957270, 22479950423, 22470371644, 22460220340, 22449495887, 22438198184, 22426326541, 22413880236,
  22400858516, 22387260594, 22373085649, 22358332826, 22343001336, 22327090252, 22310598613, 22293525420, 22275869742, 22257630502,
  22238806586, 22219396948, 22199400391, 22178816012, 22157642639, 22135878944, 22113523553, 22090575048, 22067031962, 22042892902,
  22018156302, 21992820547, 21966883970, 21940344849, 21913201538, 21885452204, 21857094954, 21828127836, 21798549036, 21768356580,
  21737548125, 21706121578, 21674074705, 21641405067, 21608110391, 21574188067, 21539635705, 21504450497, 21468629775, 21432170718,
  21395070401, 21357325823, 21318933858, 21279891251, 21240194656, 21199840609, 21158825522, 21117145691, 21074797244, 21031776310,
  20988078716, 20943700130, 20898636048, 20852881785, 20806432461, 20759282991, 20711428068, 20662862149, 20613579437, 20563573927,
  20512839230, 20461368634, 20409155075, 20356191102, 20302468836, 20247979929, 20192715506, 20136666127, 20079821644, 20022171143,
  19963702827, 19904403860, 19844260179, 19783256209, 19721374517, 19658595285, 19594894673, 19530809696, 19466338650, 19401479803,
  19336231415, 19270653325, 19204772778, 19138495354, 19071819250, 19004738377, 18937255161, 18869367742, 18801074239, 18732372753,
  18663256975, 18593729357, 18523787939, 18453430738, 18382655753, 18311456439, 18239826165, 18167771975, 18095300995, 18022392613,
  17949039971, 17875259617, 17801044658, 17726397634, 17651340235, 17575836685, 17499879840, 17423472192, 17346621168, 17269314563,
  17191549947, 17113324851, 17034636799, 16955483270, 16875866818, 16795784895, 16715229747, 16634198718, 16552694396, 16470714092,
  16388265727, 16305335918, 16221905679, 16137982948, 16053564842, 15968742053, 15883340278, 15797439800, 15711037605, 15624130636,
  15536715796, 15448789943, 15360349892, 15271392414, 15181908330, 15091900224, 15001364725, 14910298413, 14818697816, 14726559411,
  14633873433, 14540642450, 14446862777, 14352530685, 14257642362, 14162187481, 14066168598, 13969581744, 13872422860, 13774687833,
  13676372483, 13577472563, 13477983752, 13377894730, 13277207966, 13175918917, 13074022960, 12971515389, 12868391417, 12764733945,
  12660611346, 12555842275, 12450436340, 12344373255, 12237647514, 12130268898, 12022216313, 11913483959, 11804160946, 11694146075,
  11583433158, 11472015912, 11359887892, 11247042535, 11133473155, 11019190043, 10904169027, 10788402978, 10671884571, 10554624352,
  10436596631, 10317793610, 10198225986, 10077866812, 9956765271, 9834874492, 9712166210, 9588631407, 9464260794, 9339044863,
  9212994711, 9086079413, 8958288675, 8829611943, 8700038321, 8569579106, 8438200268, 8305889935, 8172635902, 8038459893,
  7903332739, 7767189039, 7630069321, 7491947091, 7352785214, 7212609526, 7071359842, 6929071562, 6785670264, 6641177122,
  6495563315, 6348807990, 6200895205, 6051800652, 5901498818, 5749970767, 5597192824, 5443140446, 5287789863, 5131108714,
  4973092910, 4813687063, 4652859283, 4490575946, 4326801246, 4161496911, 3994623076, 3826136093, 3655990434, 3484136647,
  3310533160, 3135107970, 2957799119, 2778539401, 2597255088, 2413865256, 2228281202, 2040404041, 1850127821, 1657320971,
  1461841928, 1263527822, 1062188045, 857598643, 649485808, 437514179, 221256128, 0]

private def c172_out : List Nat :=
[0, 163144025, 325697281, 487659758, 649031445, 809812328, 970002391, 1129601615, 1288609978, 1447027456,
  1604854022, 1762089645, 1918734292, 2074787926, 2230250507, 2385121990, 2539402329, 2693091472, 2846189363, 2998695943,
  3150611147, 3301934907, 3452667148, 3602807793, 3752356757, 3901313950, 4049679277, 4197452636, 4344633920, 4491223013,
  4637219794, 4782624133, 4927435892, 5071654924, 5215281074, 5358314194, 5500754146, 5642600800, 5783854035, 5924513739,
  6064579813, 6204052164, 6342930708, 6481215368, 6618906074, 6756002763, 6892505380, 7028413876, 7163728209, 7298448344,
  7432574253, 7566105912, 7699043306, 7831386425, 7963135264, 8094289824, 8224850112, 8354816141, 8484187928, 8612965495,
  8741148871, 8868738089, 8995733188, 9122134211, 9247941205, 9373154223, 9497773321, 9621798560, 9745230004, 9868067721,
  9990311783, 10111962266, 10233019248, 10353482811, 10473353041, 10592630026, 10711313857, 10829404629, 10946902439, 11063807387,
  11180119575, 11295839107, 11410966089, 11525500633, 11639442849, 11752792850, 11865550750, 11977716665, 12089290712, 12200273010,
  12310663679, 12420462840, 12529670615, 12638287126, 12746312497, 12853746852, 12960590315, 13066843012, 13172505067, 13277576605,
  13382057752, 13485948632, 13589249369, 13691960088, 13794080911, 13895611961, 13996553360, 14096905229, 14196667688, 14295840855,
  14394424847, 14492419780, 14589825768, 14686642922, 14782871353, 14878511168, 14973562474, 15068025377, 15161899987, 15255186409,
  15347884747, 15439995101, 15531517567, 15622452238, 15712799202, 15802558544, 15891730348, 15980314693, 16068311653, 16155721298,
  16242543693, 16328778897, 16414426964, 16499487943, 16583961878, 16667848807, 16751148762, 16833861768, 16915987846, 16997527008,
  17078479262, 17158844607, 17238623038, 17317814543, 17396419103, 17474436689, 17551867267, 17628710792, 17704967212, 17780636466,
  17855718485, 17930213190, 18004120493, 18077440295, 18150172490, 18222316959, 18293873573, 18364842194, 18435222673, 18505014847,
  18574218544, 18642833578, 18710859752, 18778296855, 18845144662, 18911402937, 18977071428, 19042149869, 19106637980, 19170535464,
  19233842009, 19296557288, 19358680955, 19420212648, 19481151985, 19541498568, 19601251978, 19660411777, 19718977505, 19776948683,
  19834324808, 19891105355, 19947289773, 20002877487, 20057867896, 20112260371, 20166054255, 20219248861, 20271843470, 20323837331,
  20375229659, 20426019631, 20476206387, 20525789025, 20574766600, 20623138121, 20670902548, 20718058788, 20764605691, 20810542045,
  20855866570, 20900577912, 20944674634, 20988155207, 21031017995, 21073261233, 21114886288, 21155894509, 21196287229, 21236065760,
  21275231757, 21313787023, 21351732801, 21389070317, 21425800754, 21461925302, 21497445133, 21532361403, 21566675248, 21600387763,
  21633500049, 21666013190, 21697928252, 21729246283, 21759968287, 21790095224, 21819628090, 21848567914, 21876915602, 21904672013,
  21931838099, 21958414765, 21984402925, 22009803615, 22034617657, 22058845826, 22082488908, 22105547726, 22128023029, 22149915546,
  22171225988, 22191955048, 22212103400, 22231671728, 22250660699, 22269070929, 22286903017, 22304157572, 22320835184, 22336936487,
  22352462032, 22367412257, 22381787644, 22395588655, 22408816276, 22421470475, 22433551686, 22445060323, 22455996781, 22466361433,
  22476154633, 22485376714, 22494027988, 22502108712, 22509619157, 22516559572, 22522930184, 22528731201, 22533962807, 22538625129,
  22542718308, 22546242464, 22549197692, 22551584067, 22553401602, 22554650325, 22555330241, 22555441331, 22554983553, 22553956840,
  22552361101, 22550196220, 22547462017, 22544158327, 22540284959, 22535841697, 22530828298, 22525244493, 22519090497, 22512366920,
  22505073316, 22497209296, 22488774355, 22479767961, 22470189639, 22460038797, 22449314811, 22438017579, 22426146412, 22413700588,
  22400679353, 22387081920, 22372907469, 22358155145, 22342824158, 22326913582, 22310422456, 22293349780, 22275694623, 22257455909,
  22238632523, 22219223419, 22199227400, 22178643563, 22157470737, 22135707593, 22113352757, 22090404811, 22066862288, 22042723795,
  22017987767, 21992652588, 21966716590, 21940178052, 21913035329, 21885286586, 21856929931, 21827963412, 21798385215, 21768193365,
  21737385521, 21705959589, 21673913334, 21641244318, 21607950268, 21574028573, 21539476844, 21504292273, 21468472192, 21432013779,
  21394914110, 21357170183, 21318778873, 21279736925, 21240040992, 21199687610, 21158673192, 21116994033, 21074646262, 21031626007,
  20987929096, 20943551196, 20898487804, 20852734234, 20806285606, 20759136836, 20711282615, 20662717402, 20613435400, 20563430603,
  20512696622, 20461226745, 20409013908, 20356050660, 20302329122, 20247840946, 20192577257, 20136528616, 20079684873, 20022035116,
  19963567547, 19904269330, 19844126401, 19783123187, 19721242254, 19658463784, 19594763936, 19530679724, 19466209442, 19401351359,
  19336103735, 19270526409, 19204646627, 19138369968, 19071694629, 19004614521, 18937132069, 18869245414, 18800952676, 18732251954,
  18663136941, 18593610088, 18523669434, 18453312998, 18382538778, 18311340228, 18239710719, 18167657293, 18095187077, 18022279460,
  17948927583, 17875147993, 17800933799, 17726287540, 17651230905, 17575728119, 17499772038, 17423365154, 17346514894, 17269209053,
  17191445201, 17113220870, 17034533582, 16955380817, 16875765130, 16795683971, 16715129587, 16634099322, 16552595764, 16470616225,
  16388168624, 16305239580, 16221810105, 16137888139, 16053470797, 15968648773, 15883247763, 15797348050, 15710946619, 15624040415,
  15536626339, 15448701250, 15360261963, 15271305249, 15181821930, 15091814589, 15001279855, 14910214307, 14818614475, 14726476835,
  14633791622, 14540561404, 14446782496, 14352451169, 14257563610, 14162109494, 14066091376, 13969505287, 13872347168, 13774612906,
  13676298321, 13577399165, 13477911118, 13377822861, 13277136862, 13175848578, 13073953385, 12971446578, 12868323370, 12764666662,
  12660544827, 12555776521, 12450371350, 12344309029, 12237584053, 12130206202, 12022154382, 11913422792, 11804100544, 11694086437,
  11583374284, 11471957802, 11359830546, 11246985953, 11133417338, 11019134990, 10904114739, 10788349455, 10671831813, 10554572358,
  10436545402, 10317743145, 10198176286, 10077817877, 9956717100, 9834827086, 9712119568, 9588585530, 9464215682, 9339000515,
  9212951127, 9086036594, 8958246621, 8829570653, 8699997796, 8569539346, 8438161273, 8305851705, 8172598436, 8038423191,
  7903296802, 7767153866, 7630034912, 7491913447, 7352752334, 7212577410, 7071328491, 6929040976, 6785640443, 6641148066,
  6495535024, 6348780464, 6200868444, 6051774656, 5901473586, 5749946300, 5597169122, 5443117509, 5287767690, 5131087306,
  4973072266, 4813667184, 4652840169, 4490557597, 4326783662, 4161480092, 3994607021, 3826120803, 3655975908, 3484122886,
  3310520164, 3135095738, 2957787652, 2778528698, 2597245150, 2413856082, 2228272793, 2040396397, 1850120942, 1657314856,
  1461836577, 1263523236, 1062184223, 857595586, 649483515, 437512650, 221255363, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 547 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 417 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 97187052 97940440 1000000 tailC_130_1024 417 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 273553631184 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    273553631184 * 753388 ^ 80 ≤ 40 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 40 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 547, (runPrimalTours 547 130 1024 80 (gsInitList180 547)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 547) (b := 130) (epsP := 1024) (s_sub_b := 417) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 97187052) (bp := 97940440) (p := 753388) (q := 1000000)
    (D := 1000000000) (A := 273553631184) (B := 40) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 547 169 44000 2 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 378) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 547 170 44000 3 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 377) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 547 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 376) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 547 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 375) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 547 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 375) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 547 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 547 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 547 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 547 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 547 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 547 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 547 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 547 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 163144009 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 547 W14_D_FIN W14_EPS_172 (runCone 547 w14OuterCone c172_out) = 163144009 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 163144009 D24 (1292922 * 1292922) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 547 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 547 547 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 547 547 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 547, (gsSchedUQ24_180 547 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 547 w14OuterStages = (runPrimalTours 547 172 W14_EPS_172 23 (runPrimalTours 547 171 W14_EPS_172 3 (runPrimalTours 547 170 W14_EPS_172 3 (runPrimalTours 547 169 W14_EPS_172 2 (runPrimalTours 547 130 W14_EPS_PRE 80 (gsInitList180 547)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 547 w14OuterStages = (runPrimalTours 547 172 44000 23 (runPrimalTours 547 171 44000 3 (runPrimalTours 547 170 44000 3 (runPrimalTours 547 169 44000 2 (runPrimalTours 547 130 1024 80 (gsInitList180 547)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 547, (runPrimalTours 547 169 44000 2 (runPrimalTours 547 130 1024 80 (gsInitList180 547))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h_stage0_le r hr
  have h2 : ∀ r ≤ 547, (runPrimalTours 547 170 44000 3 (runPrimalTours 547 169 44000 2 (runPrimalTours 547 130 1024 80 (gsInitList180 547)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  have h3 : ∀ r ≤ 547, (runPrimalTours 547 171 44000 3 (runPrimalTours 547 170 44000 3 (runPrimalTours 547 169 44000 2 (runPrimalTours 547 130 1024 80 (gsInitList180 547))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 547 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 547) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 547) (le_refl 547)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 547) (le_refl 547)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 163144009 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 547 W14_D_FIN W14_EPS_172
            (runCone 547 w14OuterCone (gsSchedUQ24_180 547 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 547 W14_D_FIN W14_EPS_172 (runCone 547 w14OuterCone c172_out) := hmono_n
      _ = 163144009 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((163144009 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1292922 * 1292922 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
