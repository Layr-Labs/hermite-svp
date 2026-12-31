import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 571` Hermite Multiplier (`gamma = 1593433 / 10000 = 159.343300`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x4 -> 170x3 -> 171x3 -> 172x21` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `170156563` (`gamma_exact = 159.343261 <= 159.343300`).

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
def W14_GAMMA_NUM : Nat := 1593433
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 4 W14_EPS_172
  , .primal 170 3 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 21 W14_EPS_172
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
[0, 1439756160, 2874460544, 4304113152, 5728713984, 7148263040, 8562760320, 9972205824, 11376599552, 12775941504,
  14170231680, 15559470080, 16943656704, 18322791552, 19696874624, 21065905920, 22429885440, 23788813184, 25142689152, 26491513344,
  27835285760, 29174006400, 30507675264, 31836292352, 33159857664, 34478371200, 35791832960, 37100242944, 38403601152, 39701907584,
  40995162240, 42283365120, 43566516224, 44844615552, 46117663104, 47385658880, 48648602880, 49906495104, 51159335552, 52407124224,
  53649861120, 54887546240, 56120179584, 57347761152, 58570290944, 59787768960, 61000195200, 62207569664, 63409892352, 64607163264,
  65799382400, 66986549760, 68168665344, 69345729152, 70517741184, 71684701440, 72846609920, 74003466624, 75155271552, 76302024704,
  77443726080, 78580375680, 79711973504, 80838519552, 81960013824, 83076456320, 84187847040, 85294185984, 86395473152, 87491708544,
  88582892160, 89669024000, 90750104064, 91826132352, 92897108864, 93963033600, 95023906560, 96079727744, 97130497152, 98176214784,
  99216880640, 100252494720, 101283057024, 102308567552, 103329026304, 104344433280, 105354788480, 106360091904, 107360343552, 108355543424,
  109345691520, 110330787840, 111310832384, 112285825152, 113255766144, 114220655360, 115180492800, 116135278464, 117085012352, 118029694464,
  118969324800, 119903903360, 120833430144, 121757905152, 122677328384, 123591699840, 124501019520, 125405287424, 126304503552, 127198667904,
  128087780480, 128971841280, 129850850304, 130724807552, 131593713024, 132457566720, 133316368640, 134170118784, 135018817152, 135862463744,
  136701058560, 137534601600, 138363092864, 139186532352, 140004920064, 140818256000, 141626540160, 142429772544, 143227953152, 144021081984,
  144809159040, 145592184320, 146370157824, 147143079552, 147910949504, 148673767680, 149431534080, 150184248704, 150931911552, 151674522624,
  152412081920, 153144589440, 153872045184, 154594449152, 155311801344, 156024101760, 156731350400, 157433547264, 158130692352, 158822785664,
  159509827200, 160191816960, 160868754944, 161540641152, 162207475584, 162869258240, 163525989120, 164177668224, 164824295552, 165465871104,
  166102394880, 166733866880, 167360287104, 167981655552, 168597972224, 169209237120, 169815450240, 170416611584, 171012721152, 171603778944,
  172189784960, 172770739200, 173346641664, 173917492352, 174483291264, 175044038400, 175599733760, 176150377344, 176695969152, 177236509184,
  177771997440, 178302433920, 178827818624, 179348151552, 179863432704, 180373662080, 180878839680, 181378965504, 181874039552, 182364061824,
  182849032320, 183328951040, 183803817984, 184273633152, 184738396544, 185198108160, 185652768000, 186102376064, 186546932352, 186986436864,
  187420889600, 187850290560, 188274639744, 188693937152, 189108182784, 189517376640, 189921518720, 190320609024, 190714647552, 191103634304,
  191487569280, 191866452480, 192240283904, 192609063552, 192972791424, 193331467520, 193685091840, 194033664384, 194377185152, 194715654144,
  195049071360, 195377436800, 195700750464, 196019012352, 196332222464, 196640380800, 196943487360, 197241542144, 197534545152, 197822496384,
  198105395840, 198383243520, 198656039424, 198923783552, 199186475904, 199444116480, 199696705280, 199944242304, 200186727552, 200424161024,
  200656542720, 200883872640, 201106150784, 201323377152, 201535551744, 201742674560, 201944745600, 202141764864, 202333732352, 202520648064,
  202702512000, 202879324160, 203051084544, 203217793152, 203379449984, 203536055040, 203687608320, 203834109824, 203975559552, 204111957504,
  204243303680, 204369598080, 204490840704, 204607031552, 204718170624, 204824257920, 204925293440, 205021277184, 205112209152, 205198089344,
  205278917760, 205354694400, 205425419264, 205491092352, 205551713664, 205607283200, 205657800960, 205703266944, 205743681152, 205779043584,
  205809354240, 205834613120, 205854820224, 205869975552, 205880079104, 205885130880, 205885130880, 205880079104, 205869975552, 205854820224,
  205834613120, 205809354240, 205779043584, 205743681152, 205703266944, 205657800960, 205607283200, 205551713664, 205491092352, 205425419264,
  205354694400, 205278917760, 205198089344, 205112209152, 205021277184, 204925293440, 204824257920, 204718170624, 204607031552, 204490840704,
  204369598080, 204243303680, 204111957504, 203975559552, 203834109824, 203687608320, 203536055040, 203379449984, 203217793152, 203051084544,
  202879324160, 202702512000, 202520648064, 202333732352, 202141764864, 201944745600, 201742674560, 201535551744, 201323377152, 201106150784,
  200883872640, 200656542720, 200424161024, 200186727552, 199944242304, 199696705280, 199444116480, 199186475904, 198923783552, 198656039424,
  198383243520, 198105395840, 197822496384, 197534545152, 197241542144, 196943487360, 196640380800, 196332222464, 196019012352, 195700750464,
  195377436800, 195049071360, 194715654144, 194377185152, 194033664384, 193685091840, 193331467520, 192972791424, 192609063552, 192240283904,
  191866452480, 191487569280, 191103634304, 190714647552, 190320609024, 189921518720, 189517376640, 189108182784, 188693937152, 188274639744,
  187850290560, 187420889600, 186986436864, 186546932352, 186102376064, 185652768000, 185198108160, 184738396544, 184273633152, 183803817984,
  183328951040, 182849032320, 182364061824, 181874039552, 181378965504, 180878839680, 180373662080, 179863432704, 179348151552, 178827818624,
  178302433920, 177771997440, 177236509184, 176695969152, 176150377344, 175599733760, 175044038400, 174483291264, 173917492352, 173346641664,
  172770739200, 172189784960, 171603778944, 171012721152, 170416611584, 169815450240, 169209237120, 168597972224, 167981655552, 167360287104,
  166733866880, 166102394880, 165465871104, 164824295552, 164177668224, 163525989120, 162869258240, 162207475584, 161540641152, 160868754944,
  160191816960, 159509827200, 158822785664, 158130692352, 157433547264, 156731350400, 156024101760, 155311801344, 154594449152, 153872045184,
  153144589440, 152412081920, 151674522624, 150931911552, 150184248704, 149431534080, 148673767680, 147910949504, 147143079552, 146370157824,
  145592184320, 144809159040, 144021081984, 143227953152, 142429772544, 141626540160, 140818256000, 140004920064, 139186532352, 138363092864,
  137534601600, 136701058560, 135862463744, 135018817152, 134170118784, 133316368640, 132457566720, 131593713024, 130724807552, 129850850304,
  128971841280, 128087780480, 127198667904, 126304503552, 125405287424, 124501019520, 123591699840, 122677328384, 121757905152, 120833430144,
  119903903360, 118969324800, 118029694464, 117085012352, 116135278464, 115180492800, 114220655360, 113255766144, 112285825152, 111310832384,
  110330787840, 109345691520, 108355543424, 107360343552, 106360091904, 105354788480, 104344433280, 103329026304, 102308567552, 101283057024,
  100252494720, 99216880640, 98176214784, 97130497152, 96079727744, 95023906560, 93963033600, 92897108864, 91826132352, 90750104064,
  89669024000, 88582892160, 87491708544, 86395473152, 85294185984, 84187847040, 83076456320, 81960013824, 80838519552, 79711973504,
  78580375680, 77443726080, 76302024704, 75155271552, 74003466624, 72846609920, 71684701440, 70517741184, 69345729152, 68168665344,
  66986549760, 65799382400, 64607163264, 63409892352, 62207569664, 61000195200, 59787768960, 58570290944, 57347761152, 56120179584,
  54887546240, 53649861120, 52407124224, 51159335552, 49906495104, 48648602880, 47385658880, 46117663104, 44844615552, 43566516224,
  42283365120, 40995162240, 39701907584, 38403601152, 37100242944, 35791832960, 34478371200, 33159857664, 31836292352, 30507675264,
  29174006400, 27835285760, 26491513344, 25142689152, 23788813184, 22429885440, 21065905920, 19696874624, 18322791552, 16943656704,
  15559470080, 14170231680, 12775941504, 11376599552, 9972205824, 8562760320, 7148263040, 5728713984, 4304113152, 2874460544,
  1439756160, 0]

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
[0, 206056500, 411393448, 616010848, 819908704, 1023087021, 1225545805, 1427285060, 1628304792, 1828605007,
  2028185711, 2227046910, 2425188611, 2622610820, 2819313545, 3015296792, 3210560569, 3405104883, 3598929742, 3792035153,
  3984421124, 4176087663, 4367034779, 4557262479, 4746770771, 4935559663, 5123629164, 5310979281, 5497610023, 5683521397,
  5868713411, 6053186073, 6236939390, 6419973369, 6602288017, 6783883341, 6964759347, 7144916040, 7324353426, 7503071510,
  7681070297, 7858349790, 8034909992, 8210750906, 8385872533, 8560274874, 8733957929, 8906921697, 9079166176, 9250691363,
  9421497254, 9591583842, 9760951121, 9929599082, 10097527714, 10264737006, 10431226944, 10596997512, 10762048695, 10926380475,
  11089992833, 11252885750, 11415059205, 11576513178, 11737247647, 11897262590, 12056557985, 12215133810, 12372990042, 12530126659,
  12686543638, 12842240958, 12997218596, 13151476531, 13305014741, 13457833206, 13609931906, 13761310822, 13911969935, 14061909228,
  14211128683, 14359628284, 14507408017, 14654467867, 14800807821, 14946427868, 15091327996, 15235508197, 15378968462, 15521708784,
  15663729157, 15805029577, 15945610040, 16085470546, 16224611093, 16363031683, 16500732319, 16637713004, 16773973744, 16909514546,
  17044335419, 17178436373, 17311817420, 17444478573, 17576419846, 17707641256, 17838142820, 17967924558, 18096986490, 18225328637,
  18352951024, 18479853674, 18606036614, 18731499870, 18856243471, 18980267446, 19103571826, 19226156642, 19348021927, 19469167715,
  19589594040, 19709300937, 19828288443, 19946556594, 20064105428, 20180934982, 20297045296, 20412436408, 20527108358, 20641061186,
  20754294931, 20866809633, 20978605332, 21089682068, 21200039881, 21309678810, 21418598893, 21526800170, 21634282678, 21741046454,
  21847091534, 21952417954, 22057025748, 22160914948, 22264085586, 22366537692, 22468271295, 22569286421, 22669583094, 22769161337,
  22868021170, 22966162611, 23063585675, 23160290374, 23256276717, 23351544710, 23446094356, 23539925654, 23633038599, 23725433182,
  23817109389, 23908067203, 23998306601, 24087827555, 24176630033, 24264713995, 24352079397, 24438726187, 24524654308, 24609863695,
  24694354276, 24778125971, 24861178692, 24943512341, 25025126812, 25106021990, 25186197748, 25265653949, 25344390443, 25422407070,
  25499703655, 25576280009, 25652135928, 25727271192, 25801685563, 25875378820, 25948350761, 26020601202, 26092129975, 26162936926,
  26233021920, 26302384840, 26371025581, 26438944052, 26506140177, 26572613893, 26638365153, 26703393921, 26767700174, 26831283903,
  26894145110, 26956283809, 27017700024, 27078393792, 27138365159, 27197614182, 27256140928, 27313945472, 27371027899, 27427388303,
  27483026786, 27537943458, 27592138437, 27645611847, 27698363820, 27750394494, 27801704014, 27852292530, 27902160199, 27951307181,
  27999733642, 28047439752, 28094425685, 28140691620, 28186237737, 28231064227, 28275171291, 28318559133, 28361227958, 28403177971,
  28444409378, 28484922385, 28524717198, 28563794023, 28602153069, 28639794543, 28676718652, 28712925600, 28748415587, 28783188811,
  28817245466, 28850585744, 28883209832, 28915117914, 28946310167, 28976786765, 29006547876, 29035593661, 29063924278, 29091539876,
  29118440601, 29144626592, 29170097980, 29194854888, 29218897429, 29242225708, 29264839819, 29286739848, 29307925869, 29328397945,
  29348156127, 29367200455, 29385530957, 29403147647, 29420050526, 29436239582, 29451714789, 29466476105, 29480523471, 29493856814,
  29506476042, 29518381046, 29529571699, 29540047855, 29549809349, 29558855994, 29567187583, 29574803887, 29581704654, 29587889609,
  29593358452, 29598110857, 29602146473, 29605464919, 29608065787, 29609948640, 29611113009, 29611558395, 29611284263, 29610290044,
  29608575132, 29606138882, 29602980610, 29599099588, 29594495046, 29589166166, 29583112083, 29576331881, 29568824588, 29560589176,
  29551624555, 29541929572, 29531503004, 29520343556, 29508449853, 29495820435, 29482453752, 29468348152, 29453501874, 29437913037,
  29421579623, 29404499464, 29386670215, 29368089321, 29348758906, 29328681137, 29307858062, 29286291567, 29263983585, 29240936013,
  29217151429, 29192631051, 29167376706, 29141390183, 29114673234, 29087227574, 29059054880, 29030156792, 29000534913, 28970190763,
  28939125870, 28907341724, 28874839777, 28841621444, 28807688102, 28773041042, 28737681564, 28701610932, 28664830369, 28627341061,
  28589144105, 28550240609, 28510631642, 28470318234, 28429301376, 28387582017, 28345161069, 28302039402, 28258217792, 28213697029,
  28168477862, 28122560998, 28075947103, 28028636800, 27980631347, 27931932517, 27882540674, 27832456255, 27781679535, 27730210747,
  27678050196, 27625198023, 27571654323, 27517419876, 27462494678, 27406878677, 27350571774, 27293573819, 27235884615, 27177503915,
  27118431551, 27058667173, 26998210378, 26937060709, 26875217794, 26812681068, 26749449908, 26685523779, 26620901944, 26555584049,
  26489569382, 26422857020, 26355445978, 26287335206, 26218523590, 26149010109, 26078793514, 26007872485, 25936245631, 25863911488,
  25790868691, 25717115624, 25642650591, 25567471817, 25491577706, 25414966451, 25337635757, 25259583657, 25180807995, 25101306348,
  25021076510, 24940115828, 24858421943, 24775991942, 24692823097, 24608912479, 24524257023, 24438853563, 24352698773, 24265789154,
  24178121091, 24089690814, 24000494393, 23910527746, 23819786575, 23728266583, 23635963080, 23542871168, 23448985728, 23354301406,
  23258812595, 23162513426, 23065397739, 22967459072, 22868690634, 22769085367, 22668635715, 22567333704, 22465170905, 22362138390,
  22258226678, 22153425682, 22047724632, 21941112031, 21833575461, 21725101516, 21615675645, 21505281951, 21393902948, 21281519195,
  21168108848, 21053646996, 20938103943, 20822085241, 20705598814, 20588631281, 20471163659, 20353203889, 20234749090, 20115889958,
  19996452193, 19876516080, 19756078607, 19635136722, 19513687330, 19391727292, 19269253427, 19146262508, 19022745360, 18898704571,
  18774136773, 18649038548, 18523406429, 18397236897, 18270520189, 18143258878, 18015449283, 17887087678, 17758170255, 17628686692,
  17498639548, 17368024859, 17236838569, 17105076570, 16972734687, 16839808676, 16706294222, 16572180010, 16437468513, 16302155193,
  16166235431, 16029704528, 15892557701, 15754877857, 15616733375, 15477942915, 15338516090, 15198432621, 15057687008, 14916289038,
  14774217623, 14631466969, 14488126193, 14344094103, 14199364518, 14053931162, 13907787598, 13760927270, 13613343500, 13465046586,
  13316012366, 13166233718, 13015703325, 12864431743, 12712393292, 12559580181, 12406003119, 12251635168, 12096525521, 11940627319,
  11783912306, 11626371477, 11467995555, 11308775042, 11148721049, 10987802665, 10826009609, 10663331339, 10499756976, 10335297830,
  10169919888, 10003611294, 9836359859, 9668187325, 9499064541, 9328926125, 9157812626, 8985697570, 8812543843, 8638377304,
  8463137793, 8286860735, 8109471733, 7930991989, 7751392711, 7570653076, 7388757175, 7205680734, 7021398275, 6835890902,
  6649134980, 6461106009, 6271780265, 6081125437, 5889137489, 5695761090, 5500964411, 5304713894, 5106973805, 4907705949,
  4706870546, 4504424042, 4300321010, 4094512113, 3886955903, 3677580518, 3466324158, 3253119795, 3037893908, 2820565807,
  2601047066, 2379239124, 2155036421, 1928307862, 1698912483, 1466688180, 1231445368, 992961527, 750964995, 505123995,
  255018060, 0]

private def eVec130 : List Nat :=
[0, 7810624, 15600039, 23368055, 31114483, 38839133, 46541820, 54222357, 61880559, 69516242,
  77129226, 84719327, 92286368, 99830168, 107350551, 114847340, 122320361, 129769439, 137194403, 144595080,
  151971301, 159322897, 166649701, 173951546, 181228266, 188479699, 195705681, 202906051, 210080649, 217229316,
  224351894, 231448227, 238518159, 245561536, 252578207, 259568018, 266530821, 273466465, 280374804, 287255690,
  294108978, 300934524, 307732186, 314501822, 321243290, 327956453, 334641173, 341297311, 347924735, 354523308,
  361092898, 367633373, 374144604, 380626459, 387078813, 393501537, 399894506, 406257595, 412590683, 418893646,
  425166364, 431408719, 437620591, 443801864, 449952424, 456072154, 462160943, 468218680, 474245253, 480240553,
  486204474, 492136909, 498037752, 503906900, 509744251, 515549704, 521323158, 527064516, 532773680, 538450555,
  544095046, 549707059, 555286505, 560833291, 566347329, 571828531, 577276810, 582692083, 588074264, 593423271,
  598739024, 604021443, 609270448, 614485964, 619667914, 624816224, 629930821, 635011633, 640058589, 645071621,
  650050660, 654995640, 659906496, 664783164, 669625581, 674433686, 679207419, 683946721, 688651535, 693321804,
  697957474, 702558491, 707124803, 711656359, 716153109, 720615004, 725041998, 729434044, 733791097, 738113114,
  742400053, 746651872, 750868533, 755049995, 759196222, 763307178, 767382827, 771423137, 775428074, 779397606,
  783331705, 787230340, 791093484, 794921111, 798713194, 802469710, 806190635, 809875948, 813525626, 817139651,
  820718004, 824260667, 827767625, 831238860, 834674360, 838074112, 841438102, 844766321, 848058758, 851315405,
  854536253, 857721297, 860870530, 863983948, 867061547, 870103325, 873109280, 876079412, 879013721, 881912209,
  884774878, 887601732, 890392774, 893148012, 895867450, 898551097, 901198960, 903811050, 906387375, 908927948,
  911432780, 913901884, 916335274, 918732965, 921094973, 923421314, 925712005, 927967065, 930186514, 932370370,
  934518656, 936631392, 938708602, 940750308, 942756535, 944727310, 946662659, 948562612, 950427201, 952256456,
  954050414, 955809109, 957532580, 959220863, 960874001, 962492035, 964075008, 965622964, 967135950, 968614013,
  970057201, 971465565, 972839156, 974178027, 975482231, 976751824, 977986862, 979187401, 980353502, 981485223,
  982582625, 983645771, 984674724, 985669547, 986630305, 987557066, 988449896, 989308862, 990134035, 990925484,
  991683281, 992407496, 993098204, 993755476, 994379389, 994970017, 995527436, 996051723, 996542957, 997001214,
  997426575, 997819120, 998178929, 998506083, 998800665, 999062758, 999292444, 999489807, 999654933, 999787906,
  999888813, 999957739, 999994772, 1000000000, 999973510, 999915391, 999825732, 999704623, 999552153, 999368414,
  999153497, 998907492, 998630493, 998322590, 997983878, 997614449, 997214397, 996783815, 996322799, 995831442,
  995309840, 994758088, 994176281, 993564517, 992922890, 992251498, 991550437, 990819805, 990059699, 989270216,
  988451454, 987603512, 986726488, 985820481, 984885588, 983921910, 982929544, 981908592, 980859151, 979781322,
  978675205, 977540899, 976378504, 975188121, 973969850, 972723792, 971450046, 970148714, 968819897, 967463695,
  966080208, 964669539, 963231788, 961767056, 960275444, 958757053, 957211985, 955640341, 954042222, 952417730,
  950766965, 949090028, 947387022, 945658047, 943903205, 942122597, 940316323, 938484486, 936627186, 934744525,
  932836603, 930903521, 928945381, 926962283, 924954419, 922921980, 920865154, 918784130, 916679093, 914550229,
  912397720, 910221748, 908022494, 905800137, 903554854, 901286823, 898996217, 896683211, 894347977, 891990686,
  889611508, 887210610, 884788160, 882344325, 879879267, 877393151, 874886139, 872358391, 869810066, 867241324,
  864652321, 862043213, 859414154, 856765299, 854096799, 851408805, 848701468, 845974936, 843229357, 840464878,
  837681643, 834879797, 832059484, 829220845, 826364021, 823489152, 820596377, 817685834, 814757659, 811811988,
  808848956, 805868696, 802871340, 799857021, 796825868, 793778012, 790713580, 787632700, 784535499, 781422102,
  778292634, 775147218, 771985977, 768809033, 765616507, 762408518, 759185186, 755946628, 752692961, 749424302,
  746140767, 742842469, 739529522, 736202039, 732860131, 729503910, 726133486, 722748967, 719350463, 715938081,
  712511927, 709072108, 705618729, 702151894, 698671706, 695178268, 691671683, 688152051, 684619473, 681074048,
  677515875, 673945052, 670361676, 666765845, 663157653, 659537196, 655904569, 652259864, 648603175, 644934594,
  641254213, 637562121, 633858410, 630143169, 626416486, 622678449, 618929146, 615168664, 611397087, 607614503,
  603820994, 600016647, 596201543, 592375765, 588539396, 584692517, 580835209, 576967553, 573089627, 569201511,
  565303283, 561395021, 557476802, 553548703, 549610799, 545663167, 541705880, 537739014, 533762642, 529776837,
  525781671, 521777217, 517763547, 513749877, 509736207, 505722537, 501708867, 497695197, 493681527, 489667857,
  485654187, 481640517, 477626847, 473613177, 469599507, 465585836, 461572165, 457558494, 453544823, 449531152,
  445517481, 441503810, 437490139, 433476468, 429462797, 425449126, 421435455, 417421784, 413408113, 409394442,
  405380771, 401367100, 397353429, 393339758, 389326087, 385312416, 381298745, 377285074, 373271403, 369257732,
  365244061, 361230390, 357216719, 353203048, 349189377, 345175706, 341162035, 337148364, 333134693, 329121022,
  325107351, 321093680, 317080009, 313066338, 309052667, 305038996, 301025325, 297011654, 292997983, 288984312,
  284970641, 280956970, 276943299, 272929628, 268915957, 264902286, 260888615, 256874944, 252861273, 248847602,
  244833931, 240820260, 236806589, 232792918, 228779247, 224765576, 220751905, 216738234, 212724563, 208710892,
  204697221, 200683550, 196669879, 192656208, 188642537, 184628866, 180615195, 176601524, 172587853, 168574182,
  164560511, 160546840, 156533169, 152519498, 148505827, 144492156, 140478485, 136464814, 132451143, 128437472,
  124423801, 120410130, 116396459, 112382788, 108369117, 104355446, 100341775, 96328104, 92314433, 88300762,
  84287091, 80273420, 76259749, 72246078, 68232407, 64218736, 60205065, 56191394, 52177723, 48164052,
  44150381, 40136710, 36123039, 32109368, 28095697, 24082026, 20068355, 16054684, 12041013, 8027342,
  4013671, 0]

private def u130 : List Nat :=
[0, 206056501, 411393449, 616010849, 819908705, 1023087022, 1225545806, 1427285061, 1628304793, 1828605008,
  2028185712, 2227046911, 2425188612, 2622610821, 2819313546, 3015296793, 3210560570, 3405104884, 3598929743, 3792035154,
  3984421125, 4176087664, 4367034780, 4557262480, 4746770772, 4935559664, 5123629165, 5310979282, 5497610024, 5683521398,
  5868713412, 6053186074, 6236939391, 6419973370, 6602288018, 6783883342, 6964759348, 7144916041, 7324353427, 7503071511,
  7681070298, 7858349791, 8034909993, 8210750907, 8385872534, 8560274875, 8733957930, 8906921698, 9079166177, 9250691364,
  9421497255, 9591583843, 9760951122, 9929599083, 10097527715, 10264737007, 10431226945, 10596997513, 10762048696, 10926380476,
  11089992834, 11252885751, 11415059206, 11576513179, 11737247648, 11897262591, 12056557986, 12215133811, 12372990043, 12530126660,
  12686543639, 12842240959, 12997218597, 13151476533, 13305014743, 13457833208, 13609931908, 13761310824, 13911969937, 14061909230,
  14211128685, 14359628286, 14507408019, 14654467869, 14800807823, 14946427870, 15091327998, 15235508199, 15378968464, 15521708786,
  15663729159, 15805029579, 15945610042, 16085470548, 16224611095, 16363031685, 16500732321, 16637713006, 16773973746, 16909514548,
  17044335421, 17178436375, 17311817422, 17444478575, 17576419848, 17707641258, 17838142822, 17967924560, 18096986492, 18225328639,
  18352951026, 18479853676, 18606036616, 18731499872, 18856243473, 18980267448, 19103571828, 19226156644, 19348021929, 19469167717,
  19589594042, 19709300939, 19828288445, 19946556596, 20064105430, 20180934984, 20297045298, 20412436410, 20527108360, 20641061188,
  20754294933, 20866809635, 20978605334, 21089682070, 21200039883, 21309678812, 21418598895, 21526800172, 21634282680, 21741046456,
  21847091536, 21952417956, 22057025750, 22160914950, 22264085588, 22366537694, 22468271297, 22569286423, 22669583096, 22769161339,
  22868021172, 22966162613, 23063585677, 23160290376, 23256276719, 23351544712, 23446094358, 23539925656, 23633038601, 23725433184,
  23817109391, 23908067205, 23998306603, 24087827557, 24176630035, 24264713997, 24352079399, 24438726189, 24524654310, 24609863697,
  24694354278, 24778125973, 24861178694, 24943512343, 25025126814, 25106021992, 25186197750, 25265653951, 25344390445, 25422407072,
  25499703657, 25576280011, 25652135930, 25727271194, 25801685565, 25875378822, 25948350763, 26020601204, 26092129977, 26162936928,
  26233021922, 26302384842, 26371025583, 26438944054, 26506140179, 26572613895, 26638365155, 26703393923, 26767700176, 26831283905,
  26894145112, 26956283811, 27017700026, 27078393794, 27138365161, 27197614184, 27256140930, 27313945474, 27371027901, 27427388305,
  27483026788, 27537943460, 27592138439, 27645611849, 27698363822, 27750394496, 27801704016, 27852292532, 27902160201, 27951307183,
  27999733644, 28047439754, 28094425687, 28140691622, 28186237739, 28231064229, 28275171293, 28318559135, 28361227960, 28403177973,
  28444409380, 28484922387, 28524717200, 28563794025, 28602153071, 28639794545, 28676718654, 28712925602, 28748415589, 28783188813,
  28817245468, 28850585746, 28883209834, 28915117916, 28946310169, 28976786767, 29006547878, 29035593663, 29063924280, 29091539878,
  29118440603, 29144626594, 29170097982, 29194854890, 29218897431, 29242225710, 29264839821, 29286739850, 29307925871, 29328397947,
  29348156129, 29367200457, 29385530959, 29403147649, 29420050528, 29436239584, 29451714791, 29466476107, 29480523473, 29493856816,
  29506476044, 29518381048, 29529571701, 29540047857, 29549809351, 29558855996, 29567187585, 29574803889, 29581704656, 29587889611,
  29593358454, 29598110859, 29602146475, 29605464921, 29608065789, 29609948642, 29611113011, 29611558397, 29611284265, 29610290046,
  29608575134, 29606138884, 29602980612, 29599099590, 29594495048, 29589166168, 29583112085, 29576331883, 29568824590, 29560589178,
  29551624557, 29541929574, 29531503006, 29520343558, 29508449855, 29495820437, 29482453754, 29468348154, 29453501876, 29437913039,
  29421579625, 29404499466, 29386670217, 29368089323, 29348758908, 29328681139, 29307858064, 29286291569, 29263983587, 29240936015,
  29217151431, 29192631053, 29167376708, 29141390185, 29114673236, 29087227576, 29059054882, 29030156794, 29000534915, 28970190765,
  28939125872, 28907341726, 28874839779, 28841621446, 28807688104, 28773041044, 28737681566, 28701610934, 28664830371, 28627341063,
  28589144107, 28550240611, 28510631644, 28470318236, 28429301378, 28387582019, 28345161071, 28302039404, 28258217794, 28213697031,
  28168477864, 28122561000, 28075947105, 28028636802, 27980631349, 27931932519, 27882540676, 27832456257, 27781679537, 27730210749,
  27678050198, 27625198025, 27571654325, 27517419878, 27462494680, 27406878679, 27350571776, 27293573821, 27235884617, 27177503917,
  27118431553, 27058667175, 26998210380, 26937060711, 26875217796, 26812681070, 26749449910, 26685523781, 26620901946, 26555584051,
  26489569384, 26422857022, 26355445980, 26287335208, 26218523592, 26149010111, 26078793516, 26007872487, 25936245633, 25863911490,
  25790868693, 25717115626, 25642650593, 25567471819, 25491577708, 25414966453, 25337635759, 25259583659, 25180807997, 25101306350,
  25021076512, 24940115830, 24858421945, 24775991944, 24692823099, 24608912481, 24524257025, 24438853565, 24352698775, 24265789156,
  24178121093, 24089690816, 24000494395, 23910527748, 23819786577, 23728266585, 23635963082, 23542871170, 23448985730, 23354301408,
  23258812597, 23162513428, 23065397741, 22967459074, 22868690636, 22769085369, 22668635717, 22567333706, 22465170907, 22362138392,
  22258226680, 22153425684, 22047724634, 21941112033, 21833575463, 21725101518, 21615675647, 21505281953, 21393902950, 21281519197,
  21168108850, 21053646998, 20938103945, 20822085243, 20705598816, 20588631283, 20471163661, 20353203890, 20234749091, 20115889959,
  19996452194, 19876516081, 19756078608, 19635136723, 19513687331, 19391727293, 19269253428, 19146262509, 19022745361, 18898704572,
  18774136774, 18649038549, 18523406430, 18397236898, 18270520190, 18143258879, 18015449284, 17887087679, 17758170256, 17628686693,
  17498639549, 17368024860, 17236838570, 17105076571, 16972734688, 16839808677, 16706294223, 16572180011, 16437468514, 16302155194,
  16166235432, 16029704529, 15892557702, 15754877858, 15616733376, 15477942916, 15338516091, 15198432622, 15057687009, 14916289039,
  14774217624, 14631466970, 14488126194, 14344094104, 14199364519, 14053931163, 13907787599, 13760927271, 13613343501, 13465046587,
  13316012367, 13166233719, 13015703326, 12864431744, 12712393293, 12559580182, 12406003120, 12251635169, 12096525522, 11940627320,
  11783912307, 11626371478, 11467995556, 11308775043, 11148721050, 10987802666, 10826009610, 10663331340, 10499756977, 10335297831,
  10169919889, 10003611295, 9836359860, 9668187326, 9499064542, 9328926126, 9157812627, 8985697571, 8812543844, 8638377305,
  8463137794, 8286860736, 8109471734, 7930991990, 7751392712, 7570653077, 7388757176, 7205680735, 7021398276, 6835890903,
  6649134981, 6461106010, 6271780266, 6081125438, 5889137490, 5695761091, 5500964412, 5304713895, 5106973806, 4907705950,
  4706870547, 4504424043, 4300321011, 4094512114, 3886955904, 3677580519, 3466324159, 3253119796, 3037893909, 2820565808,
  2601047067, 2379239125, 2155036422, 1928307863, 1698912484, 1466688181, 1231445369, 992961528, 750964996, 505123996,
  255018061, 0]

private def c169_out : List Nat :=
[0, 180355392, 360083965, 539185574, 717660078, 895507335, 1072727204, 1249319547, 1425284227, 1600621106,
  1775330048, 1949410919, 2122863584, 2295687910, 2467883765, 2639451017, 2810389535, 2980699188, 3150379846, 3319431380,
  3487853660, 3655646558, 3822809945, 3989343693, 4155247674, 4320521760, 4485165822, 4649179732, 4812563362, 4975316583,
  5137439267, 5298931283, 5459792502, 5620022793, 5779622025, 5938590066, 6096926783, 6254632042, 6411705709, 6568147646,
  6723957716, 6879135781, 7033681699, 7187595328, 7340876524, 7493525141, 7645541031, 7796924043, 7947674025, 8097790821,
  8247274272, 8396124218, 8544340494, 8691922932, 8838871361, 8985185607, 9130865490, 9275910827, 9420321431, 9564097108,
  9707237662, 9849742889, 9991612580, 10132846519, 10273444485, 10413406248, 10552731571, 10691420209, 10829471927, 10966886504,
  11103663734, 11239803421, 11375305381, 11510169439, 11644395431, 11777983203, 11910932610, 12043243518, 12174915802, 12305949347,
  12436344046, 12566099803, 12695216528, 12823694142, 12951532574, 13078731760, 13205291646, 13331212184, 13456493336, 13581135069,
  13705137359, 13828500190, 13951223554, 14073307449, 14194751880, 14315556858, 14435722402, 14555248537, 14674135293, 14792382706,
  14909990819, 15026959680, 15143289342, 15258979864, 15374031310, 15488443749, 15602217255, 15715351907, 15827847788, 15939704987,
  16050923596, 16161503712, 16271445434, 16380748870, 16489414127, 16597441317, 16704830554, 16811581957, 16917695648, 17023171751,
  17128010393, 17232211704, 17335775816, 17438702865, 17540992987, 17642646321, 17743663008, 17844043191, 17943787014, 18042894623,
  18141366165, 18239201788, 18336401642, 18432965876, 18528894642, 18624188090, 18718846372, 18812869641, 18906258048, 18999011746,
  19091130886, 19182615620, 19273466098, 19363682471, 19453264888, 19542213497, 19630528446, 19718209883, 19805257962, 19891672834,
  19977454647, 20062603548, 20147119680, 20231003185, 20314254200, 20396872861, 20478859302, 20560213654, 20640936044, 20721026595,
  20800485426, 20879312651, 20957508381, 21035072721, 21112005772, 21188307629, 21263978383, 21339018119, 21413426916, 21487204848,
  21560351982, 21632868380, 21704754099, 21776009190, 21846633696, 21916627653, 21985991090, 22054724028, 22122826479, 22190298449,
  22257139934, 22323350921, 22388931388, 22453881305, 22518200632, 22581889318, 22644947303, 22707374516, 22769170877, 22830336293,
  22890870660, 22950773862, 23010045770, 23068686243, 23126695127, 23184072255, 23240817446, 23296930503, 23352411216, 23407259359,
  23461474690, 23515056951, 23568005868, 23620321147, 23672002478, 23723049532, 23773461960, 23823239392, 23872381440, 23920887692,
  23968757715, 24015991051, 24062587219, 24108545711, 24153865994, 24198547505, 24242589654, 24285991819, 24328753347, 24370873552,
  24412351711, 24453187066, 24493378818, 24532926126, 24571828106, 24610083826, 24647692303, 24684652500, 24720963322, 24756623610,
  24791632136, 24825987595, 24859688596, 24892733654, 24925121174, 24956849427, 24987920009, 25018334860, 25048096071, 25077205161,
  25105663630, 25133472933, 25160634530, 25187149862, 25213020350, 25238247396, 25262832355, 25286776590, 25310081444, 25332748240,
  25354778281, 25376172824, 25396933080, 25417060293, 25436555743, 25455420580, 25473655906, 25491262916, 25508242756, 25524596580,
  25540325665, 25555431067, 25569913794, 25583774863, 25597015329, 25609636169, 25621638339, 25633022775, 25643790393, 25653942088,
  25663478766, 25672401312, 25680710559, 25688407320, 25695492419, 25701966659, 25707830885, 25713085858, 25717732222, 25721770663,
  25725201848, 25728026975, 25730246205, 25731860171, 25732869487, 25733274743, 25733076509, 25732275332, 25730871737, 25728866227,
  25726259247, 25723051256, 25719242689, 25714833959, 25709825456, 25704217547, 25698010538, 25691204750, 25683800478, 25675797996,
  25667197552, 25657999331, 25648203534, 25637810335, 25626819885, 25615232309, 25603047706, 25590266149, 25576887687, 25562912300,
  25548339983, 25533170704, 25517404405, 25501040999, 25484080372, 25466522901, 25448369366, 25429619468, 25410272967, 25390329506,
  25369788695, 25348650206, 25326913588, 25304578357, 25281644561, 25258111647, 25233979031, 25209246093, 25183912179, 25157976601,
  25131438635, 25104297622, 25076552764, 25048203226, 25019248134, 24989686682, 24959517916, 24928740842, 24897354535, 24865357917,
  24832750206, 24799530348, 24765697127, 24731249283, 24696185507, 24660504441, 24624204802, 24587285131, 24549743917, 24511579594,
  24472790543, 24433375220, 24393331890, 24352658756, 24311353961, 24269415788, 24226842356, 24183631409, 24139780944, 24095288813,
  24050152661, 24004370300, 23957939199, 23910857051, 23863121122, 23814728820, 23765677398, 23715964002, 23665585699, 23614539432,
  23562822009, 23510430146, 23457360437, 23403609353, 23349173244, 23294048290, 23238230669, 23181716255, 23124500757, 23066579711,
  23007948468, 22948602178, 22888535786, 22827744007, 22766221319, 22703961939, 22640959873, 22577208737, 22512701817, 22447432041,
  22381391944, 22314573625, 22246968705, 22178568270, 22109362832, 22039342180, 21968495326, 21896810383, 21824274407, 21750873205,
  21676591048, 21601410315, 21525310960, 21448268845, 21370837189, 21293075831, 21215012016, 21136551324, 21057691952, 20978427811,
  20898761327, 20818690640, 20738213869, 20657329114, 20576030068, 20494319182, 20412194496, 20329654027, 20246695774, 20163313192,
  20079499650, 19995262192, 19910607944, 19825516294, 19739980384, 19654016762, 19567618535, 19480788243, 19393547576, 19305860758,
  19217720645, 19129129728, 19040095436, 18950605563, 18860657679, 18770249315, 18679377994, 18588041197, 18496241477, 18403976286,
  18311237870, 18218023573, 18124335983, 18030172411, 17935540778, 17840427701, 17744814193, 17648708194, 17552106820, 17455100763,
  17357515720, 17259431974, 17160846511, 17061756274, 16962158166, 16862049045, 16761425726, 16660284979, 16558617627, 16456426253,
  16353707486, 16250457905, 16146674040, 16042352367, 15937483121, 15832068870, 15726105929, 15619590569, 15512518978, 15404880829,
  15296678678, 15187908556, 15078566404, 14968648109, 14858149491, 14747066303, 14635394224, 14523121934, 14410251902, 14296779585,
  14182700359, 14068009519, 13952702279, 13836861539, 13720555672, 13603603333, 13486014129, 13367767776, 13248858767, 13129296883,
  13009061030, 12888145408, 12766639127, 12644440988, 12521544803, 12397944289, 12273633001, 12148604375, 12022851727, 11896385346,
  11769181062, 11641231745, 11512530070, 11383086583, 11252875594, 11121889304, 10990138412, 10857595970, 10724311160, 10590237113,
  10455345562, 10319627491, 10183073610, 10045674411, 9907440991, 9768342425, 9628368419, 9487508419, 9345751529, 9203109046,
  9059546940, 8915053339, 8769616038, 8623256761, 8475946339, 8327619371, 8178316385, 8028010887, 7876665742, 7724306785,
  7570873833, 7416402285, 7260817719, 7104141309, 6946344234, 6787405641, 6627309588, 6466031767, 6303546665, 6139835346,
  5974874135, 5808638489, 5641104638, 5472240221, 5302041149, 5130452034, 4957440986, 4782974381, 4607016413, 4429528810,
  4250471707, 4069801456, 3887472529, 3703435474, 3517648719, 3330040261, 3140548142, 2949105155, 2755637574, 2560064473,
  2362297151, 2162236722, 1959777234, 1754787115, 1547124804, 1336627430, 1123104385, 906331715, 686035612, 461880715,
  233439396, 0]

private def c170_out : List Nat :=
[0, 173906542, 347208566, 519906049, 691998968, 863487300, 1034371023, 1204650113, 1374324548, 1543394305,
  1711859361, 1879719693, 2046975277, 2213626089, 2379672105, 2545113300, 2709949650, 2874181128, 3037807708, 3200829363,
  3363246065, 3525057786, 3686264496, 3846866165, 4006862761, 4166254251, 4325040602, 4483221779, 4640797745, 4797768462,
  4954133891, 5109893991, 5265048719, 5419598030, 5573541878, 5726880214, 5879612988, 6031740147, 6183261636, 6334177397,
  6484487370, 6634191492, 6783289698, 6931781918, 7079668081, 7226948111, 7373621930, 7519689455, 7665150600, 7810005276,
  7954253388, 8097894838, 8240929522, 8383357333, 8525178157, 8666391876, 8806998367, 8946997499, 9086389136, 9225173136,
  9363349349, 9500917617, 9637877775, 9774229649, 9909973056, 10045107822, 10179633784, 10313550789, 10446858698, 10579557380,
  10711646712, 10843126581, 10973996882, 11104257519, 11233908403, 11362949453, 11491380596, 11619201768, 11746412911, 11873013974,
  11999004915, 12124385698, 12249156294, 12373316680, 12496866840, 12619806765, 12742136451, 12863855902, 12984965125, 13105464136,
  13225352957, 13344631614, 13463300140, 13581358572, 13698806953, 13815645330, 13931873755, 14047492285, 14162500981, 14276899909,
  14390689138, 14503868742, 14616438799, 14728399391, 14839750602, 14950492522, 15060625243, 15170148861, 15279063475, 15387369187,
  15495066101, 15602154327, 15708633974, 15814505155, 15919767985, 16024422581, 16128469062, 16231907549, 16334738165, 16436961034,
  16538576282, 16639584037, 16739984427, 16839777582, 16938963633, 17037542711, 17135514948, 17232880478, 17329639433, 17425791946,
  17521338152, 17616278184, 17710612175, 17804340258, 17897462566, 17989979231, 18081890385, 18173196158, 18263896680, 18353992079,
  18443482483, 18532368017, 18620648806, 18708324972, 18795396635, 18881863917, 18967726944, 19052985837, 19137640716, 19221691698,
  19305138895, 19387982417, 19470222371, 19551858858, 19632891981, 19713321836, 19793148517, 19872372111, 19950992703, 20029010371,
  20106425188, 20183237223, 20259446540, 20335053196, 20410057243, 20484458727, 20558257688, 20631454160, 20704048171, 20776039741,
  20847428887, 20918215617, 20988399933, 21057981828, 21126961288, 21195338291, 21263112806, 21330284794, 21396854208, 21462820990,
  21528185073, 21592946382, 21657104831, 21720660324, 21783612754, 21845962004, 21907707947, 21968850442, 22029389339, 22089324474,
  22148655670, 22207382739, 22265505478, 22323023672, 22379937091, 22436245489, 22491948608, 22547046172, 22601537890, 22655423455,
  22708702542, 22761374809, 22813439895, 22864897421, 22915746989, 22965988179, 23015620551, 23064643645, 23113056976, 23160860037,
  23208052296, 23254633195, 23300602151, 23345958551, 23390701754, 23434831088, 23478345851, 23521245306, 23563528682, 23605195170,
  23646243922, 23686674049, 23726484617, 23765674645, 23804243103, 23842188906, 23879510912, 23916207914, 23952278638, 23987721734,
  24022535766, 24056719204, 24090270410, 24123187614, 24155472264, 24187125790, 24218149964, 24248546710, 24278317383, 24307463321,
  24335985819, 24363886176, 24391165675, 24417825579, 24443867133, 24469291537, 24494099999, 24518293708, 24541873834, 24564841529,
  24587197900, 24608944008, 24630080948, 24650609853, 24670531726, 24689847525, 24708558298, 24726665049, 24744168788, 24761070649,
  24777371548, 24793072354, 24808173945, 24822677237, 24836583070, 24849892264, 24862605621, 24874723921, 24886247928, 24897178413,
  24907516131, 24917261784, 24926416056, 24934979641, 24942953214, 24950337492, 24957133110, 24963340587, 24968960486, 24973993349,
  24978440248, 24982301225, 24985576792, 24988267442, 24990373647, 24991895857, 24992834501, 24993189987, 24992962702, 24992152976,
  24990761153, 24988787555, 24986232481, 24983096209, 24979378994, 24975081033, 24970202536, 24964743690, 24958704659, 24952085584,
  24944886545, 24937107636, 24928748926, 24919810461, 24910292263, 24900194328, 24889516627, 24878259107, 24866421648, 24854004146,
  24841006469, 24827428460, 24813269935, 24798530683, 24783210982, 24767311510, 24750831875, 24733771744, 24716130665, 24697908158,
  24679103802, 24659717056, 24639747347, 24619194629, 24598058263, 24576337575, 24554031859, 24531140376, 24507662352, 24483596978,
  24458943511, 24433701069, 24407868734, 24381445551, 24354430632, 24326822943, 24298621410, 24269825028, 24240432641, 24210443387,
  24179856135, 24148669594, 24116882427, 24084493251, 24051500635, 24017903220, 23983699476, 23948887819, 23913466614, 23877434171,
  23840788875, 23803528922, 23765652449, 23727157530, 23688042381, 23648305054, 23607943230, 23566954841, 23525337676, 23483089318,
  23440207516, 23396689679, 23352533438, 23307736002, 23262294720, 23216206787, 23169469292, 23122079247, 23074033540, 23025328925,
  22975962066, 22925929506, 22875227663, 22823852839, 22771801165, 22719068772, 22665651487, 22611544975, 22556744728, 22501246054,
  22445044064, 22388133662, 22330509526, 22272166098, 22213097561, 22153297889, 22092760666, 22031479150, 21969446244, 21906654458,
  21843095871, 21778762086, 21713644175, 21647732638, 21581017257, 21513487042, 21445130109, 21375933523, 21305883108, 21234963160,
  21163156096, 21090441919, 21016796565, 20942763411, 20868340715, 20793588317, 20718533463, 20643081732, 20567231321, 20490976141,
  20414318617, 20337256890, 20259789080, 20181913286, 20103623201, 20024921276, 19945805551, 19866274043, 19786324751, 19705951130,
  19625146549, 19543918052, 19462272764, 19380190075, 19297663126, 19214708465, 19131319199, 19047497868, 18963266162, 18878588305,
  18793457153, 18707875197, 18621849866, 18535368954, 18448430031, 18361030628, 18273168268, 18184840432, 18096049673, 18006793443,
  17917063988, 17826858652, 17736180023, 17645025412, 17553402739, 17461298623, 17368694076, 17275597038, 17182004625, 17088007529,
  16993431447, 16898356662, 16802780160, 16706698884, 16610109737, 16513009577, 16415395219, 16317263433, 16218605042, 16119422629,
  16019712823, 15919472203, 15818697299, 15717384587, 15615524302, 15513119012, 15410165032, 15306658633, 15202596003, 15097966815,
  14992773625, 14887012464, 14780679273, 14673769939, 14566280282, 14458206055, 14349542936, 14240279607, 14130418536, 14019955180,
  13908884915, 13797203036, 13684904757, 13572072978, 13458776071, 13344832693, 13230252450, 13115015058, 12999115010, 12882562087,
  12765335195, 12647428534, 12528931214, 12409742035, 12289854811, 12169263257, 12047960930, 11925941265, 11803197578, 11679740158,
  11555544835, 11430604479, 11304911765, 11178477239, 11051275211, 10923297882, 10794555951, 10665022470, 10534746621, 10403681535,
  10271798945, 10139089835, 10005544915, 9871154676, 9735930216, 9599840611, 9462875566, 9325024526, 9186276597, 9046643075,
  8906089930, 8764605290, 8622176950, 8478826634, 8334525173, 8189207166, 8042913141, 7895616604, 7747280420, 7597930424,
  7447506433, 7296043846, 7143468241, 6989800792, 6835012678, 6679083046, 6521995954, 6363727094, 6204250953, 6043548595,
  5881596345, 5718369660, 5553844769, 5387989313, 5220799202, 5052219048, 4882216961, 4710759317, 4537810310, 4363331668,
  4187283526, 4009622236, 3830302270, 3649274176, 3466496382, 3281896885, 3095413727, 2906979701, 2716521081, 2523956941,
  2329198580, 2132147112, 1932696585, 1730715427, 1526062077, 1318573664, 1108059580, 894295871, 677008729, 455862793,
  230430435, 0]

private def c171_out : List Nat :=
[0, 171692056, 342787599, 513286635, 683189170, 852495209, 1021204757, 1189317819, 1356834399, 1523754500,
  1690078125, 1855805277, 2020935957, 2185470166, 2349407904, 2512749170, 2675493963, 2837642279, 2999194115, 3160149465,
  3320508323, 3480270681, 3639436531, 3798005862, 3955978662, 4113354917, 4270134613, 4426317732, 4581904255, 4736894162,
  4891287429, 5045084032, 5198283943, 5350887132, 5502893568, 5654303215, 5805116037, 5955331993, 6104951040, 6253973132,
  6402398220, 6550226251, 6697457168, 6844090912, 6990127419, 7135566622, 7280408449, 7424652823, 7568299664, 7711348886,
  7853800399, 7995654108, 8136909911, 8277567701, 8417627365, 8557088784, 8695951831, 8834216373, 8971882269, 9108949370,
  9245417518, 9381286546, 9516556296, 9651226619, 9785297374, 9918768433, 10051639678, 10183911000, 10315582298, 10446653479,
  10577124458, 10706995157, 10836265505, 10964935441, 11093004908, 11220473858, 11347342250, 11473610049, 11599277226, 11724343761,
  11848809637, 11972674845, 12095939382, 12218603250, 12340666458, 12462129019, 12582990952, 12703252283, 12822913042, 12941973265,
  13060432993, 13178292270, 13295551147, 13412209678, 13528267922, 13643725942, 13758583804, 13872841579, 13986499341, 14099557169,
  14212015144, 14323873350, 14435131876, 14545790814, 14655850258, 14765310306, 14874171057, 14982432615, 15090095084, 15197158574,
  15303623195, 15409489059, 15514756279, 15619424972, 15723495254, 15826967245, 15929841066, 16032116838, 16133794684, 16234874728,
  16335357095, 16435241911, 16534529303, 16633219397, 16731312321, 16828808203, 16925707170, 17022009350, 17117714871, 17212823859,
  17307336442, 17401252746, 17494572897, 17587297020, 17679425238, 17770957675, 17861894453, 17952235691, 18041981508, 18131132022,
  18219687347, 18307647597, 18395012884, 18481783319, 18567959018, 18653540093, 18738526654, 18822918806, 18906716652, 18989920291,
  19072529819, 19154545326, 19235966903, 19316794636, 19397028607, 19476668892, 19555715563, 19634168686, 19712028323, 19789294531,
  19865967361, 19942046858, 20017533061, 20092426004, 20166725714, 20240432212, 20313545513, 20386065625, 20457992550, 20529326284,
  20600066815, 20670214124, 20739768183, 20808728956, 20877096399, 20944870460, 21012051077, 21078638179, 21144631686, 21210031508,
  21274837546, 21339049689, 21402667817, 21465691800, 21528121496, 21589956751, 21651197400, 21711843266, 21771894159, 21831349876,
  21890210200, 21948474903, 22006143740, 22063216453, 22119692769, 22175572399, 22230855039, 22285540367, 22339628046, 22393117720,
  22446009016, 22498301541, 22549994883, 22601088610, 22651582270, 22701475389, 22750767470, 22799457994, 22847546416, 22895032167,
  22941914651, 22988193244, 23033867294, 23078936118, 23123399002, 23167255200, 23210503929, 23253144371, 23295175668, 23336596921,
  23377407187, 23417605478, 23457190755, 23496161926, 23534517841, 23572257288, 23609378986, 23645881579, 23681763629, 23717023602,
  23751659858, 23785670626, 23819057306, 23851821280, 23883963912, 23915486906, 23946392118, 23976680840, 24006354345, 24035413864,
  24063860635, 24091695877, 24118920792, 24145536563, 24171544329, 24196945238, 24221740419, 24245930982, 24269518020, 24292502581,
  24314885668, 24336668319, 24357851609, 24378436484, 24398423846, 24417814688, 24436609957, 24454810609, 24472417721, 24489432155,
  24505854727, 24521686261, 24536927621, 24551579594, 24565642948, 24579118433, 24592006779, 24604308697, 24616024910, 24627156121,
  24637702983, 24647666131, 24657046211, 24665843849, 24674059713, 24681694391, 24688748355, 24695222120, 24701116183, 24706431567,
  24711168271, 24715326762, 24718907487, 24721910873, 24724337327, 24726187234, 24727460959, 24728158845, 24728281180, 24727828266,
  24726800382, 24725197787, 24723020717, 24720269386, 24716943951, 24713044581, 24708571424, 24703524606, 24697904228, 24691710331,
  24684942971, 24677602180, 24669687966, 24661200313, 24652139181, 24642504505, 24632296195, 24621514096, 24610158068, 24598227945,
  24585723535, 24572644620, 24558990955, 24544762781, 24529960738, 24514584401, 24498633404, 24482107265, 24465005472, 24447327573,
  24429072997, 24410241140, 24390831924, 24370844679, 24350278704, 24329133264, 24307407591, 24285100884, 24262212306, 24238741086,
  24214686316, 24190047052, 24164822312, 24139011182, 24112612603, 24085625476, 24058048772, 24029881310, 24001122203, 23971770295,
  23941824272, 23911282776, 23880144401, 23848407694, 23816071275, 23783133592, 23749593042, 23715447969, 23680696664, 23645337492,
  23609368631, 23572788199, 23535594253, 23497784990, 23459358445, 23420312284, 23380644423, 23340352634, 23299434487, 23257887715,
  23215709714, 23172898102, 23129450076, 23085362972, 23040633973, 22995260158, 22949238529, 22902565964, 22855239209, 22807254919,
  22758609629, 22709299753, 22659321585, 22608671252, 22557344880, 22505338293, 22452647154, 22399266954, 22345193001, 22290420407,
  22234944079, 22178758700, 22121858715, 22064238315, 22005891480, 21946811806, 21886992562, 21826426665, 21765106641, 21703024588,
  21640172130, 21576540363, 21512119814, 21446900297, 21380870857, 21314019652, 21246333793, 21177799158, 21108400105, 21038119123,
  20966936303, 20894827691, 20822333009, 20749450526, 20676178502, 20602576776, 20528672594, 20454371535, 20379671796, 20304567288,
  20229060436, 20153149381, 20076832243, 20000107121, 19922967708, 19845416455, 19767451401, 19689070565, 19610271945, 19531048995,
  19451395086, 19371317260, 19290822644, 19209890627, 19128514350, 19046710361, 18964471767, 18881801108, 18798720074, 18715192889,
  18631212408, 18546781124, 18461906464, 18376576224, 18290787973, 18204539242, 18117827554, 18030650389, 17943010302, 17854904744,
  17766325961, 17677271297, 17587743340, 17497739401, 17407267400, 17316313956, 17224860081, 17132913715, 17040471974, 16947625550,
  16854200140, 16760276027, 16665850197, 16570919593, 16475481118, 16379531630, 16283067944, 16186086830, 16088579111, 15990547370,
  15891988236, 15792898288, 15693274056, 15593112016, 15492402403, 15391147785, 15289344477, 15186988750, 15084076792, 14980598276,
  14876555758, 14771945269, 14666762750, 14561004088, 14454665103, 14347741547, 14240229100, 14132116443, 14023406044, 13914093360,
  13804173767, 13693642560, 13582494952, 13470813845, 13358667610, 13245874904, 13132445333, 13018358613, 12903609237, 12788206986,
  12672130766, 12555374777, 12438028129, 12319989622, 12201253070, 12081812188, 11961660532, 11840791539, 11719198524, 11596891776,
  11473847125, 11350057441, 11225515399, 11100231545, 10974180189, 10847353532, 10719762273, 10591379464, 10462254287, 10332339873,
  10201607955, 10070049517, 9937655269, 9804415702, 9670341914, 9535402981, 9399588608, 9262888240, 9125290983, 8986808133,
  8847405660, 8707071692, 8565794024, 8423594380, 8280443591, 8136276256, 7991132903, 7844987038, 7697801526, 7549602202,
  7400328883, 7250016968, 7098592035, 6946075258, 6792437816, 6637658856, 6481722436, 6324604248, 6166278778, 6006727092,
  5845925514, 5683849501, 5520475282, 5355770498, 5189731059, 5022301577, 4853450162, 4683143190, 4511344855, 4338016885,
  4163119415, 3986608797, 3808439503, 3628562081, 3446934959, 3263486134, 3078153648, 2890870294, 2701562346, 2510148878,
  2316541189, 2120640393, 1922340538, 1721510052, 1518007374, 1311669633, 1102306221, 889693184, 673556713, 453561449,
  229279763, 0]

private def c172_m0 : List Nat :=
[0, 170159437, 339727846, 508705250, 677091670, 844887127, 1012091640, 1178705229, 1344727913, 1510159709,
  1675000634, 1839250703, 2002909931, 2165978332, 2328455919, 2490342702, 2651638692, 2812343897, 2972458324, 3131981979,
  3290914866, 3449256988, 3607008345, 3764168936, 3920738758, 4076717806, 4232106073, 4386903550, 4541110225, 4694726084,
  4847751111, 5000185287, 5152028590, 5303280996, 5453942478, 5604013005, 5753492544, 5902381057, 6050678505, 6198384844,
  6345500026, 6492023999, 6637956708, 6783298094, 6928048092, 7072206633, 7215773643, 7358749044, 7501132751, 7642924675,
  7784124720, 7924732785, 8064748762, 8204172535, 8343003983, 8481242976, 8618889376, 8755943037, 8892403802, 9028271525,
  9163546067, 9298227298, 9432315097, 9565809352, 9698709964, 9831016840, 9962729896, 10093849054, 10224374245, 10354305406,
  10483642482, 10612385424, 10740534190, 10868088745, 10995049060, 11121415112, 11247186886, 11372364371, 11496947562, 11620936461,
  11744331075, 11867131416, 11989337502, 12110949355, 12231967004, 12352390481, 12472219825, 12591455080, 12710096293, 12828143517,
  12945596807, 13062456225, 13178721834, 13294393703, 13409471903, 13523956510, 13637847603, 13751145263, 13863849577, 13975960632,
  14087478520, 14198403335, 14308735174, 14418474138, 14527620328, 14636173849, 14744134807, 14851503313, 14958279478, 15064463414,
  15170055236, 15275055059, 15379463001, 15483279180, 15586503716, 15689136731, 15791178346, 15892628684, 15993487868, 16093756023,
  16193433273, 16292519742, 16391015556, 16488920840, 16586235719, 16682960317, 16779094759, 16874639169, 16969593670, 17063958385,
  17157733436, 17250918943, 17343515027, 17435521805, 17526939395, 17617767913, 17708007472, 17797658184, 17886720159, 17975193506,
  18063078330, 18150374738, 18237082839, 18323202739, 18408734542, 18493678347, 18578034251, 18661802347, 18744982723, 18827575464,
  18909580654, 18990998371, 19071828690, 19152071681, 19231727409, 19310795932, 19389277306, 19467171579, 19544478795, 19621198992,
  19697332201, 19772878449, 19847837755, 19922210133, 19995995589, 20069194124, 20141805732, 20213830401, 20285268112, 20356118837,
  20426382540, 20496059177, 20565148697, 20633651039, 20701566133, 20768893900, 20835634252, 20901787091, 20967352309, 21032329789,
  21096719402, 21160521009, 21223734461, 21286359596, 21348396241, 21409844211, 21470703308, 21530973321, 21590654027, 21649745188,
  21708246553, 21766157855, 21823478815, 21880209136, 21936348506, 21991896597, 22046853064, 22101217544, 22154989657, 22208169003,
  22260755164, 22312747702, 22364146158, 22414950051, 22465158879, 22514772117, 22563789214, 22612209595, 22660032659, 22707257778,
  22753884293, 22799911518, 22845338735, 22890165192, 22934390104, 22978012649, 23021031966, 23063447153, 23105257265, 23146461312,
  23187058253, 23227046996, 23266426390, 23305195223, 23343352216, 23380896014, 23417825181, 23454138188, 23489833398, 23524909046,
  23559366500, 23593207110, 23626432207, 23659043104, 23691041456, 23722429066, 23753207177, 23783377015, 23812939763, 23841896611,
  23870248732, 23897997281, 23925143395, 23951688168, 23977632702, 24002978081, 24027725370, 24051875618, 24075429829, 24098388963,
  24120754015, 24142526016, 24163705871, 24184294440, 24204292673, 24223701476, 24242521764, 24260754572, 24278400723, 24295460991,
  24311936162, 24327827060, 24343134433, 24357859011, 24372001505, 24385562608, 24398542993, 24410943346, 24422764332, 24434006569,
  24444670654, 24454757198, 24464266790, 24473200064, 24481557572, 24489339751, 24496547083, 24503180030, 24509239579, 24514725697,
  24519638819, 24523979359, 24527747711, 24530944249, 24533569327, 24535623278, 24537106413, 24538018990, 24538361280, 24538133532,
  24537335974, 24535968812, 24534032231, 24531526359, 24528451336, 24524807282, 24520594293, 24515812443, 24510461745, 24504542227,
  24498053895, 24490996729, 24483370688, 24475175704, 24466411687, 24457078521, 24447176026, 24436704037, 24425662363, 24414050787,
  24401869067, 24389116934, 24375794603, 24361902685, 24347440732, 24332408356, 24316805053, 24300630289, 24283883591, 24266564366,
  24248671991, 24230206363, 24211166793, 24191552560, 24171362910, 24150597055, 24129254175, 24107333416, 24084833988, 24061754964,
  24038095383, 24013854247, 23989030623, 23963623436, 23937631571, 23911053982, 23883889472, 23856137138, 23827795808, 23798864154,
  23769340803, 23739224336, 23708513286, 23677206260, 23645301693, 23612797969, 23579693421, 23545986327, 23511675042, 23476757732,
  23441232504, 23405097407, 23368350626, 23330990187, 23293013748, 23254419215, 23215204354, 23175366727, 23134904060, 23093813743,
  23052093387, 23009740184, 22966751465, 22923124410, 22878856093, 22833943513, 22788383545, 22742172933, 22695308332, 22647786277,
  22599603180, 22550755338, 22501238879, 22451049931, 22400184322, 22348637719, 22296405619, 22243483337, 22189865992, 22135548500,
  22080525553, 22024791609, 21968340870, 21911167332, 21853264605, 21794625978, 21735244386, 21675112379, 21614222078, 21552565134,
  21490132673, 21426915255, 21362902731, 21298084188, 21232447829, 21165980818, 21098669091, 21030497074, 20961447334, 20891500052,
  20820631389, 20749378361, 20677739264, 20605712366, 20533295927, 20460549786, 20387501188, 20314055713, 20240211558, 20165962634,
  20091311367, 20016255897, 19940794343, 19864924806, 19788640977, 19711945308, 19634835839, 19557310587, 19479367551, 19401000186,
  19322201861, 19242979620, 19163340589, 19083264156, 19002743463, 18921795058, 18840412048, 18758596973, 18676371523, 18593699922,
  18510575026, 18426999327, 18342980252, 18258505596, 18173572929, 18088179782, 18002323679, 17916002099, 17829217596, 17741967622,
  17654244423, 17566045343, 17477372970, 17388224615, 17298608199, 17208510339, 17117912049, 17026821267, 16935235110, 16843244270,
  16750674444, 16657605916, 16564035670, 16469960650, 16375377759, 16280283855, 16184675753, 16088550224, 15991898089, 15894721932,
  15797018382, 15698784019, 15600015371, 15500708915, 15400854886, 15300455852, 15199508128, 15098007985, 14995951611, 14893328679,
  14790141745, 14686386841, 14582059906, 14477156828, 14371673427, 14265605456, 14158948594, 14051691521, 13943836706, 13835379606,
  13726315598, 13616639976, 13506347953, 13395522430, 13284231780, 13172294658, 13059720672, 12946489536, 12832595744, 12718049077,
  12602828441, 12486928036, 12370436972, 12253254050, 12135373082, 12016787785, 11897491714, 11777478306, 11656740875, 11535289712,
  11413100645, 11290166545, 11166480087, 11042051817, 10916856046, 10790884974, 10664149299, 10536622074, 10408352482, 10279293652,
  10149417319, 10018714465, 9887175801, 9754791819, 9621573616, 9487490267, 9352531478, 9216686695, 9079945022, 8942317756,
  8803770867, 8664292483, 8523870399, 8382526339, 8240231134, 8096919383, 7952631614, 7807341334, 7661011406, 7513667667,
  7365249932, 7215793601, 7065224252, 6913563059, 6760781202, 6606857826, 6451776990, 6295514386, 6138044501, 5979348399,
  5819402405, 5658181976, 5495663342, 5331814142, 5166630287, 5000056389, 4832060558, 4662609170, 4491666419, 4319194033,
  4145152147, 3969497113, 3792183403, 3613161565, 3432390027, 3249796786, 3065319884, 2878892115, 2690439751, 2499881868,
  2307129763, 2112084551, 1914640280, 1714665379, 1512018285, 1306536128, 1098028300, 886270847, 670989961, 451850281,
  228424179, 0]

private def c172_out : List Nat :=
[0, 170156650, 339722282, 508696919, 677080583, 844873294, 1012075072, 1178685936, 1344705905, 1510134996,
  1674973227, 1839220613, 2002877169, 2165942909, 2328417845, 2490301988, 2651595348, 2812297935, 2972409755, 3131930814,
  3290861116, 3449200663, 3606949457, 3764107496, 3920674777, 4076651296, 4232037045, 4386832015, 4541036194, 4694649569,
  4847672124, 5000103839, 5151944693, 5303194661, 5453853717, 5603921830, 5753398966, 5902285089, 6050580158, 6198284129,
  6345396955, 6491918585, 6637848963, 6783188029, 6927935719, 7072091964, 7215656691, 7358629820, 7501011268, 7642800945,
  7783998756, 7924604599, 8064618366, 8204039942, 8342869205, 8481106025, 8618750265, 8755801778, 8892260408, 9028126008,
  9163398439, 9298077572, 9432163285, 9565655467, 9698554018, 9830858846, 9962569867, 10093687003, 10224210184, 10354139348,
  10483474440, 10612215410, 10740362217, 10867914826, 10994873208, 11121237340, 11247007207, 11372182798, 11496764108, 11620751139,
  11744143897, 11866942396, 11989146652, 12110756689, 12231772534, 12352194220, 12472021787, 12591255277, 12709894739, 12827940224,
  12945391789, 13062249494, 13178513404, 13294183586, 13409260113, 13523743060, 13637632505, 13750928531, 13863631223, 13975740670,
  14087256963, 14198180196, 14308510467, 14418247875, 14527392523, 14635944514, 14743903955, 14851270958, 14958045633, 15064228092,
  15169818450, 15274816822, 15379223326, 15483038080, 15586261205, 15688892821, 15790933050, 15892382015, 15993239840, 16093506648,
  16193182564, 16292267713, 16390762220, 16488666210, 16585979808, 16682703138, 16778836325, 16874379493, 16969332766, 17063696265,
  17157470113, 17250654431, 17343249338, 17435254952, 17526671391, 17617498771, 17707737205, 17797386805, 17886447681, 17974919941,
  18062803691, 18150099038, 18236806091, 18322924956, 18408455737, 18493398533, 18577753441, 18661520553, 18744699958, 18827291741,
  18909295985, 18990712770, 19071542169, 19151784253, 19231439086, 19310506728, 19388987232, 19466880648, 19544187020, 19620906385,
  19697038775, 19772584217, 19847542730, 19921914327, 19995699015, 20068896794, 20141507658, 20213531596, 20284968588, 20355818606,
  20426081615, 20495757571, 20564846421, 20633348106, 20701262555, 20768589690, 20835329422, 20901481653, 20967046276, 21032023172,
  21096412213, 21160213261, 21223426166, 21286050767, 21348086890, 21409534350, 21470392949, 21530662476, 21590342707, 21649433406,
  21707934320, 21765845184, 21823165717, 21879895623, 21936034590, 21991582290, 22046538378, 22100902491, 22154674249, 22207853252,
  22260439081, 22312431299, 22363829446, 22414633042, 22464841585, 22514454549, 22563471384, 22611891515, 22659714340, 22706939231,
  22753565531, 22799592552, 22845019576, 22889845852, 22934070594, 22977692980, 23020712149, 23063127200, 23104937187, 23146141120,
  23186737959, 23226726610, 23266105924, 23304874688, 23343031623, 23380575375, 23417504507, 23453817489, 23489512686, 23524588332,
  23559045795, 23592886424, 23626111551, 23658722489, 23690720893, 23722108565, 23752886749, 23783056670, 23812619512, 23841576464,
  23869928700, 23897677374, 23924823623, 23951368541, 23977313230, 24002658774, 24027406238, 24051556671, 24075111077, 24098070416,
  24120435683, 24142207908, 24163387996, 24183976808, 24203975294, 24223384359, 24242204918, 24260438007, 24278084448, 24295145016,
  24311620496, 24327511712, 24342819412, 24357544326, 24371687165, 24385248621, 24398229369, 24410630093, 24422451459, 24433694084,
  24444358567, 24454445517, 24463955524, 24472889221, 24481247160, 24489029779, 24496237559, 24502870963, 24508930976, 24514417567,
  24519331170, 24523672199, 24527441048, 24530638092, 24533263683, 24535318155, 24536801820, 24537714934, 24538057769, 24537830573,
  24537033575, 24535666981, 24533730976, 24531225687, 24528151255, 24524507799, 24520295415, 24515514178, 24510164100, 24504245210,
  24497757513, 24490700990, 24483075598, 24474881271, 24466117918, 24456785423, 24446883606, 24436412302, 24425371319, 24413760442,
  24401579428, 24388828007, 24375506395, 24361615202, 24347153981, 24332122344, 24316519787, 24300345776, 24283599837, 24266281378,
  24248389775, 24229924926, 24210886141, 24191272699, 24171083846, 24150318795, 24128976725, 24107056782, 24084558176, 24061479981,
  24037821235, 24013580939, 23988758162, 23963351827, 23937360820, 23910784095, 23883620456, 23855868998, 23827528550, 23798597784,
  23769075327, 23738959759, 23708249614, 23676943498, 23645039847, 23612537045, 23579433424, 23545727263, 23511416916, 23476500550,
  23440976272, 23404842130, 23368096309, 23330736835, 23292761366, 23254167809, 23214953929, 23175117288, 23134655613, 23093566293,
  23051846939, 23009494743, 22966507036, 22922880998, 22878613703, 22833702150, 22788143214, 22741933639, 22695070080, 22647549071,
  22599367026, 22550520240, 22501004842, 22450816960, 22399952422, 22348406894, 22296175874, 22243254676, 22189638420, 22135322021,
  22080300172, 22024567331, 21968117700, 21910945274, 21853043664, 21794406158, 21735025692, 21674894814, 21614005646, 21552349840,
  21489918521, 21426702250, 21362690877, 21297873489, 21232238290, 21165772443, 21098461884, 21030291039, 20961242475, 20891296374,
  20820428895, 20749177051, 20677539138, 20605513424, 20533098169, 20460353212, 20387305799, 20313861508, 20240018537, 20165770798,
  20091120715, 20016066429, 19940606059, 19864737706, 19788455061, 19711760576, 19634652291, 19557128223, 19479186371, 19400820190,
  19322023050, 19242801993, 19163164146, 19083088898, 19002569390, 18921622169, 18840240344, 18758426453, 18676202187, 18593531770,
  18510408058, 18426833543, 18342815652, 18258342180, 18173410697, 18088018735, 18002163816, 17915843420, 17829060101, 17741811311,
  17654089296, 17565891400, 17477220211, 17388073040, 17298457808, 17208361132, 17117764026, 17026674428, 16935089455, 16843099799,
  16750531157, 16657463813, 16563894751, 16469820916, 16375239209, 16280146489, 16184539571, 16088415226, 15991764275, 15894589303,
  15796886938, 15698653759, 15599886295, 15500581024, 15400728179, 15300330329, 15199383790, 15097884831, 14995829641, 14893207893,
  14790022143, 14686268423, 14581942672, 14477040778, 14371558562, 14265491775, 14158836097, 14051580209, 13943726579, 13835270664,
  13726207840, 13616533402, 13506242563, 13395418224, 13284128758, 13172192820, 13059620018, 12946390066, 12832497458, 12717951975,
  12602732523, 12486833302, 12370343422, 12253161684, 12135281900, 12016697787, 11897402900, 11777390676, 11656654429, 11535204450,
  11413016568, 11290083652, 11166398378, 11041971292, 10916776705, 10790806817, 10664072327, 10536546286, 10408277878, 10279220233,
  10149345084, 10018643414, 9887105934, 9754723136, 9621506117, 9487423953, 9352466349, 9216622750, 9079882261, 8942256179,
  8803710475, 8664233275, 8523812375, 8382469499, 8240175478, 8096864911, 7952578326, 7807289230, 7660960486, 7513617931,
  7365201380, 7215746233, 7065178069, 6913518060, 6760737387, 6606815195, 6451735543, 6295474123, 6138005422, 5979310504,
  5819365694, 5658146449, 5495628999, 5331780983, 5166598312, 5000025598, 4832030952, 4662580748, 4491639182, 4319167980,
  4145127278, 3969473428, 3792160902, 3613140249, 3432369896, 3249777839, 3065302122, 2878875537, 2690424358, 2499867659,
  2307116739, 2112072711, 1914629624, 1714655907, 1512009997, 1306529024, 1098022380, 886266111, 670986409, 451847913,
  228422995, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 571 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 441 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 99522339 100293830 1000000 tailC_130_1024 441 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 295175688292 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    295175688292 * 771491 ^ 100 ≤ 2 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 571, (runPrimalTours 571 130 1024 100 (gsInitList180 571)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 571) (b := 130) (epsP := 1024) (s_sub_b := 441) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 99522339) (bp := 100293830) (p := 771491) (q := 1000000)
    (D := 1000000000) (A := 295175688292) (B := 2) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 571 169 44000 4 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 402) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 571 170 44000 3 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 401) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 571 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 400) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 571 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 399) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 571 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 399) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 571 172 44000 21 c171_out = c172_out := by
  have ha0 : runPrimalTours 571 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 571 172 44000 21 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 571 172 44000 t c171_out) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 571 172 44000 14 7 c171_out).trans
        ((congrArg (runPrimalTours 571 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 571 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 571 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 170156563 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 571 W14_D_FIN W14_EPS_172 (runCone 571 w14OuterCone c172_out) = 170156563 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 170156563 D24 (1593433 * 1593433) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 571 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 571 571 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 571 571 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 571, (gsSchedUQ24_180 571 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 571 w14OuterStages = (runPrimalTours 571 172 W14_EPS_172 21 (runPrimalTours 571 171 W14_EPS_172 3 (runPrimalTours 571 170 W14_EPS_172 3 (runPrimalTours 571 169 W14_EPS_172 4 (runPrimalTours 571 130 W14_EPS_PRE 100 (gsInitList180 571)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 571 w14OuterStages = (runPrimalTours 571 172 44000 21 (runPrimalTours 571 171 44000 3 (runPrimalTours 571 170 44000 3 (runPrimalTours 571 169 44000 4 (runPrimalTours 571 130 1024 100 (gsInitList180 571)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 571, (runPrimalTours 571 169 44000 4 (runPrimalTours 571 130 1024 100 (gsInitList180 571))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h_stage0_le r hr
  have h2 : ∀ r ≤ 571, (runPrimalTours 571 170 44000 3 (runPrimalTours 571 169 44000 4 (runPrimalTours 571 130 1024 100 (gsInitList180 571)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  have h3 : ∀ r ≤ 571, (runPrimalTours 571 171 44000 3 (runPrimalTours 571 170 44000 3 (runPrimalTours 571 169 44000 4 (runPrimalTours 571 130 1024 100 (gsInitList180 571))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 571 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 571) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 571) (le_refl 571)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 571) (le_refl 571)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 170156563 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 571 W14_D_FIN W14_EPS_172
            (runCone 571 w14OuterCone (gsSchedUQ24_180 571 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 571 W14_D_FIN W14_EPS_172 (runCone 571 w14OuterCone c172_out) := hmono_n
      _ = 170156563 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((170156563 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1593433 * 1593433 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
