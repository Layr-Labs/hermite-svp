import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 527` Hermite Multiplier (`gamma = 1086324 / 10000 = 108.632400`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x6 -> 171x2 -> 172x24` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `157302130` (`gamma_exact = 108.632301 <= 108.632400`).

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
def W14_GAMMA_NUM : Nat := 1086324
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 6 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 24 W14_EPS_172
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
[0, 1328617088, 2652182400, 3970695936, 5284157696, 6592567680, 7895925888, 9194232320, 10487486976, 11775689856,
  13058840960, 14336940288, 15609987840, 16877983616, 18140927616, 19398819840, 20651660288, 21899448960, 23142185856, 24379870976,
  25612504320, 26840085888, 28062615680, 29280093696, 30492519936, 31699894400, 32902217088, 34099488000, 35291707136, 36478874496,
  37660990080, 38838053888, 40010065920, 41177026176, 42338934656, 43495791360, 44647596288, 45794349440, 46936050816, 48072700416,
  49204298240, 50330844288, 51452338560, 52568781056, 53680171776, 54786510720, 55887797888, 56984033280, 58075216896, 59161348736,
  60242428800, 61318457088, 62389433600, 63455358336, 64516231296, 65572052480, 66622821888, 67668539520, 68709205376, 69744819456,
  70775381760, 71800892288, 72821351040, 73836758016, 74847113216, 75852416640, 76852668288, 77847868160, 78838016256, 79823112576,
  80803157120, 81778149888, 82748090880, 83712980096, 84672817536, 85627603200, 86577337088, 87522019200, 88461649536, 89396228096,
  90325754880, 91250229888, 92169653120, 93084024576, 93993344256, 94897612160, 95796828288, 96690992640, 97580105216, 98464166016,
  99343175040, 100217132288, 101086037760, 101949891456, 102808693376, 103662443520, 104511141888, 105354788480, 106193383296, 107026926336,
  107855417600, 108678857088, 109497244800, 110310580736, 111118864896, 111922097280, 112720277888, 113513406720, 114301483776, 115084509056,
  115862482560, 116635404288, 117403274240, 118166092416, 118923858816, 119676573440, 120424236288, 121166847360, 121904406656, 122636914176,
  123364369920, 124086773888, 124804126080, 125516426496, 126223675136, 126925872000, 127623017088, 128315110400, 129002151936, 129684141696,
  130361079680, 131032965888, 131699800320, 132361582976, 133018313856, 133669992960, 134316620288, 134958195840, 135594719616, 136226191616,
  136852611840, 137473980288, 138090296960, 138701561856, 139307774976, 139908936320, 140505045888, 141096103680, 141682109696, 142263063936,
  142838966400, 143409817088, 143975616000, 144536363136, 145092058496, 145642702080, 146188293888, 146728833920, 147264322176, 147794758656,
  148320143360, 148840476288, 149355757440, 149865986816, 150371164416, 150871290240, 151366364288, 151856386560, 152341357056, 152821275776,
  153296142720, 153765957888, 154230721280, 154690432896, 155145092736, 155594700800, 156039257088, 156478761600, 156913214336, 157342615296,
  157766964480, 158186261888, 158600507520, 159009701376, 159413843456, 159812933760, 160206972288, 160595959040, 160979894016, 161358777216,
  161732608640, 162101388288, 162465116160, 162823792256, 163177416576, 163525989120, 163869509888, 164207978880, 164541396096, 164869761536,
  165193075200, 165511337088, 165824547200, 166132705536, 166435812096, 166733866880, 167026869888, 167314821120, 167597720576, 167875568256,
  168148364160, 168416108288, 168678800640, 168936441216, 169189030016, 169436567040, 169679052288, 169916485760, 170148867456, 170376197376,
  170598475520, 170815701888, 171027876480, 171234999296, 171437070336, 171634089600, 171826057088, 172012972800, 172194836736, 172371648896,
  172543409280, 172710117888, 172871774720, 173028379776, 173179933056, 173326434560, 173467884288, 173604282240, 173735628416, 173861922816,
  173983165440, 174099356288, 174210495360, 174316582656, 174417618176, 174513601920, 174604533888, 174690414080, 174771242496, 174847019136,
  174917744000, 174983417088, 175044038400, 175099607936, 175150125696, 175195591680, 175236005888, 175271368320, 175301678976, 175326937856,
  175347144960, 175362300288, 175372403840, 175377455616, 175377455616, 175372403840, 175362300288, 175347144960, 175326937856, 175301678976,
  175271368320, 175236005888, 175195591680, 175150125696, 175099607936, 175044038400, 174983417088, 174917744000, 174847019136, 174771242496,
  174690414080, 174604533888, 174513601920, 174417618176, 174316582656, 174210495360, 174099356288, 173983165440, 173861922816, 173735628416,
  173604282240, 173467884288, 173326434560, 173179933056, 173028379776, 172871774720, 172710117888, 172543409280, 172371648896, 172194836736,
  172012972800, 171826057088, 171634089600, 171437070336, 171234999296, 171027876480, 170815701888, 170598475520, 170376197376, 170148867456,
  169916485760, 169679052288, 169436567040, 169189030016, 168936441216, 168678800640, 168416108288, 168148364160, 167875568256, 167597720576,
  167314821120, 167026869888, 166733866880, 166435812096, 166132705536, 165824547200, 165511337088, 165193075200, 164869761536, 164541396096,
  164207978880, 163869509888, 163525989120, 163177416576, 162823792256, 162465116160, 162101388288, 161732608640, 161358777216, 160979894016,
  160595959040, 160206972288, 159812933760, 159413843456, 159009701376, 158600507520, 158186261888, 157766964480, 157342615296, 156913214336,
  156478761600, 156039257088, 155594700800, 155145092736, 154690432896, 154230721280, 153765957888, 153296142720, 152821275776, 152341357056,
  151856386560, 151366364288, 150871290240, 150371164416, 149865986816, 149355757440, 148840476288, 148320143360, 147794758656, 147264322176,
  146728833920, 146188293888, 145642702080, 145092058496, 144536363136, 143975616000, 143409817088, 142838966400, 142263063936, 141682109696,
  141096103680, 140505045888, 139908936320, 139307774976, 138701561856, 138090296960, 137473980288, 136852611840, 136226191616, 135594719616,
  134958195840, 134316620288, 133669992960, 133018313856, 132361582976, 131699800320, 131032965888, 130361079680, 129684141696, 129002151936,
  128315110400, 127623017088, 126925872000, 126223675136, 125516426496, 124804126080, 124086773888, 123364369920, 122636914176, 121904406656,
  121166847360, 120424236288, 119676573440, 118923858816, 118166092416, 117403274240, 116635404288, 115862482560, 115084509056, 114301483776,
  113513406720, 112720277888, 111922097280, 111118864896, 110310580736, 109497244800, 108678857088, 107855417600, 107026926336, 106193383296,
  105354788480, 104511141888, 103662443520, 102808693376, 101949891456, 101086037760, 100217132288, 99343175040, 98464166016, 97580105216,
  96690992640, 95796828288, 94897612160, 93993344256, 93084024576, 92169653120, 91250229888, 90325754880, 89396228096, 88461649536,
  87522019200, 86577337088, 85627603200, 84672817536, 83712980096, 82748090880, 81778149888, 80803157120, 79823112576, 78838016256,
  77847868160, 76852668288, 75852416640, 74847113216, 73836758016, 72821351040, 71800892288, 70775381760, 69744819456, 68709205376,
  67668539520, 66622821888, 65572052480, 64516231296, 63455358336, 62389433600, 61318457088, 60242428800, 59161348736, 58075216896,
  56984033280, 55887797888, 54786510720, 53680171776, 52568781056, 51452338560, 50330844288, 49204298240, 48072700416, 46936050816,
  45794349440, 44647596288, 43495791360, 42338934656, 41177026176, 40010065920, 38838053888, 37660990080, 36478874496, 35291707136,
  34099488000, 32902217088, 31699894400, 30492519936, 29280093696, 28062615680, 26840085888, 25612504320, 24379870976, 23142185856,
  21899448960, 20651660288, 19398819840, 18140927616, 16877983616, 15609987840, 14336940288, 13058840960, 11775689856, 10487486976,
  9194232320, 7895925888, 6592567680, 5284157696, 3970695936, 2652182400, 1328617088, 0]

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
[0, 190314813, 379910340, 568786580, 756943531, 944381190, 1131099552, 1317098612, 1502378362, 1686938794,
  1870779898, 2053901661, 2236304070, 2417987110, 2598950764, 2779195015, 2958719844, 3137525232, 3315611159, 3492977603,
  3669624543, 3845551958, 4020759825, 4195248121, 4369016825, 4542065914, 4714395365, 4886005156, 5056895265, 5227065671,
  5396516353, 5565247290, 5733258462, 5900549850, 6067121435, 6232973199, 6398105126, 6562517199, 6726209403, 6889181725,
  7051434151, 7212966669, 7373779269, 7533871941, 7693244677, 7851897470, 8009830314, 8167043205, 8323536140, 8479309117,
  8634362136, 8788695198, 8942308305, 9095201462, 9247374674, 9398827948, 9549561293, 9699574719, 9848868237, 9997441861,
  10145295606, 10292429488, 10438843524, 10584537733, 10729512136, 10873766755, 11017301613, 11160116735, 11302212146, 11443587874,
  11584243946, 11724180393, 11863397244, 12001894532, 12139672289, 12276730548, 12413069344, 12548688713, 12683588690, 12817769312,
  12951230617, 13083972643, 13215995428, 13347299012, 13477883434, 13607748733, 13736894949, 13865322123, 13993030294, 14120019502,
  14246289786, 14371841186, 14496673741, 14620787489, 14744182468, 14866858715, 14988816267, 15110055158, 15230575423, 15350377095,
  15469460205, 15587824783, 15705470857, 15822398454, 15938607599, 16054098314, 16168870619, 16282924532, 16396260068, 16508877239,
  16620776054, 16731956519, 16842418637, 16952162406, 17061187822, 17169494876, 17277083555, 17383953841, 17490105711, 17595539137,
  17700254086, 17804250520, 17907528393, 18010087655, 18111928248, 18213050107, 18313453160, 18413137327, 18512102519, 18610348640,
  18707875583, 18804683232, 18900771461, 18996140133, 19090789099, 19184718198, 19277927254, 19370416080, 19462184471, 19553232207,
  19643559049, 19733164778, 19822049191, 19910212104, 19997653348, 20084372771, 20170370236, 20255645627, 20340198839, 20424029781,
  20507138377, 20589524565, 20671188296, 20752129535, 20832348260, 20911844461, 20990618140, 21068669310, 21145997997, 21222604236,
  21298488075, 21373649570, 21448088787, 21521805802, 21594800701, 21667073577, 21738624532, 21809453676, 21879561126, 21948947007,
  22017611451, 22085554597, 22152776589, 22219277577, 22285057717, 22350117171, 22414456103, 22478074685, 22540973090, 22603151496,
  22664610085, 22725349046, 22785368582, 22844668896, 22903250192, 22961112676, 23018256554, 23074682032, 23130389317, 23185378613,
  23239650130, 23293204076, 23346040657, 23398160076, 23449562534, 23500248229, 23550217356, 23599470106, 23648006666, 23695827219,
  23742931943, 23789321012, 23834994594, 23879952851, 23924195939, 23967724009, 24010537206, 24052635669, 24094019529, 24134688909,
  24174643922, 24213884672, 24252411255, 24290223756, 24327322248, 24363706795, 24399377448, 24434334248, 24468577221, 24502106383,
  24534921733, 24567023260, 24598410939, 24629084726, 24659044564, 24688290379, 24716822078, 24744639554, 24771742678, 24798131306,
  24823805271, 24848764387, 24873008448, 24896537224, 24919350463, 24941447890, 24962829205, 24983494082, 25003442169, 25022673087,
  25041186427, 25058981751, 25076058592, 25092416449, 25108054789, 25122973042, 25137170602, 25150646824, 25163401023, 25175432473,
  25186740403, 25197323995, 25207182384, 25216314653, 25224719832, 25232396891, 25239344742, 25245562231, 25251048135, 25255801158,
  25259819926, 25263102980, 25265648768, 25267455639, 25268521833, 25268845467, 25268424525, 25267256837, 25265340059, 25262671637,
  25259253693, 25255088395, 25250177791, 25244523768, 25238128258, 25230993157, 25223121044, 25214513138, 25205171264, 25195097212,
  25184292735, 25172759546, 25160499324, 25147513708, 25133804301, 25119372623, 25104220201, 25088348526, 25071759051, 25054453190,
  25036432320, 25017697731, 24998250725, 24978092564, 24957224473, 24935647637, 24913363153, 24890372129, 24866675634, 24842274698,
  24817170311, 24791363424, 24764854947, 24737645751, 24709736613, 24681128322, 24651821626, 24621817233, 24591115809, 24559717978,
  24527624997, 24494838639, 24461359268, 24427187320, 24392323072, 24356766756, 24320518677, 24283578976, 24245947748, 24207625773,
  24168613047, 24128909518, 24088515086, 24047429603, 24005652871, 23963184642, 23920024750, 23876172844, 23831628520, 23786391323,
  23740460880, 23693836625, 23646517937, 23598504280, 23549794917, 23500389494, 23450287299, 23399487409, 23347988839, 23295790539,
  23242891395, 23189290386, 23134986262, 23079977704, 23024263321, 22967841650, 22910711325, 22852870729, 22794318168, 22735051865,
  22675070226, 22614371443, 22552953220, 22490813591, 22427950401, 22364361226, 22300043859, 22234995649, 22169214236, 22102696707,
  22035440333, 21967442187, 21898699202, 21829208214, 21758965895, 21687968748, 21616213157, 21543695351, 21470411402, 21396357227,
  21321528528, 21245921007, 21169529975, 21092350534, 21014377566, 20935605716, 20856029377, 20775642680, 20694439465, 20612413270,
  20529557304, 20445864509, 20361327329, 20275937789, 20189687462, 20102567419, 20014568179, 19925679654, 19835891076, 19745190947,
  19653566849, 19561005375, 19467491975, 19373010753, 19277544222, 19181072941, 19083575065, 18985025685, 18885395103, 18785288873,
  18684714917, 18583659856, 18482104706, 18380057408, 18277515081, 18174568421, 18071043127, 17967019486, 17862494485, 17757465072,
  17651928151, 17545880585, 17439319191, 17332240744, 17224636068, 17116507751, 17007852424, 16898666671, 16788947024, 16678689964,
  16567885728, 16456536889, 16344639765, 16232190632, 16119185680, 16005614588, 15891479915, 15776777697, 15661503879, 15545654352,
  15429224940, 15312211401, 15194609418, 15076407677, 14957608652, 14838207804, 14718200514, 14597582082, 14476347727, 14354580355,
  14232348344, 14109470356, 13985956003, 13861785006, 13736951864, 13611466365, 13485307421, 13358469239, 13231040935, 13102921317,
  12974104204, 12844583320, 12714352227, 12583404370, 12451733071, 12319348629, 12186226880, 12052360703, 11917742782, 11782383672,
  11646257692, 11509357053, 11371692463, 11233236984, 11094039809, 10954054078, 10813251537, 10671623180, 10529159729, 10385851688,
  10241710167, 10096704255, 9950823670, 9804057872, 9656395980, 9507849306, 9358383836, 9207987713, 9056648749, 8904388686,
  8751178374, 8596952430, 8441751402, 8285548818, 8128307563, 7970053496, 7810726457, 7650361870, 7488885340, 7326318067,
  7162631261, 6997804098, 6831820668, 6664656698, 6496286711, 6326691809, 6155848358, 5983731859, 5810318587, 5635576231,
  5459500755, 5282036828, 5103152621, 4922814576, 4740986958, 4557631574, 4372708643, 4186174610, 3997984050, 3808087624,
  3616443886, 3422980972, 3227637084, 3030345193, 2831031777, 2629616147, 2426009877, 2220114407, 2011824176, 1801008089,
  1587525181, 1371213350, 1151883010, 929311640, 703227580, 473299052, 239105589, 0]

private def eVec130 : List Nat :=
[0, 8700100, 17372366, 26016558, 34632439, 43219774, 51778328, 60307870, 68808169, 77278997,
  85720127, 94131335, 102512396, 110863090, 119183196, 127472497, 135730777, 143957821, 152153418, 160317356,
  168449427, 176549425, 184617143, 192652379, 200654932, 208624603, 216561194, 224464509, 232334356, 240170541,
  247972877, 255741174, 263475247, 271174913, 278839988, 286470293, 294065651, 301625884, 309150818, 316640282,
  324094105, 331512118, 338894156, 346240054, 353549649, 360822781, 368059292, 375259025, 382421825, 389547539,
  396636018, 403687112, 410700675, 417676561, 424614628, 431514735, 438376743, 445200515, 451985916, 458732813,
  465441074, 472110571, 478741176, 485332763, 491885209, 498398393, 504872194, 511306496, 517701181, 524056137,
  530371252, 536646414, 542881515, 549076450, 555231114, 561345404, 567419219, 573452459, 579445029, 585396833,
  591307777, 597177769, 603006720, 608794542, 614541148, 620246454, 625910377, 631532837, 637113754, 642653052,
  648150654, 653606486, 659020478, 664392557, 669722656, 675010708, 680256648, 685460411, 690621937, 695741165,
  700818036, 705852495, 710844485, 715793954, 720700849, 725565120, 730386719, 735165599, 739901714, 744595021,
  749245477, 753853042, 758417676, 762939343, 767418006, 771853631, 776246185, 780595636, 784901955, 789165113,
  793385084, 797561842, 801695363, 805785625, 809832606, 813836288, 817796651, 821713680, 825587359, 829417673,
  833204612, 836948162, 840648315, 844305063, 847918397, 851488313, 855014806, 858497873, 861937512, 865333723,
  868686506, 871995866, 875261807, 878484339, 881663472, 884799219, 887891597, 890940622, 893946315, 896908699,
  899827799, 902703640, 905536253, 908325668, 911071919, 913775041, 916435071, 919052048, 921626013, 924157010,
  926645084, 929090282, 931492651, 933852244, 936169111, 938443306, 940674887, 942863909, 945010431, 947114515,
  949176222, 951195616, 953172762, 955107727, 957000580, 958851389, 960660226, 962427163, 964152275, 965835635,
  967477322, 969077412, 970635985, 972153121, 973628901, 975063408, 976456727, 977808941, 979120138, 980390404,
  981619828, 982808499, 983956509, 985063947, 986130907, 987157483, 988143768, 989089858, 989995849, 990861838,
  991687924, 992474206, 993220782, 993927755, 994595224, 995223292, 995812063, 996361639, 996872126, 997343627,
  997776250, 998170101, 998525286, 998841913, 999120092, 999359930, 999561539, 999725026, 999850505, 999938085,
  999987880, 1000000000, 999974559, 999911671, 999811450, 999674009, 999499463, 999287928, 999039519, 998754353,
  998432546, 998074214, 997679475, 997248446, 996781246, 996277992, 995738804, 995163799, 994553097, 993906818,
  993225082, 992508007, 991755716, 990968327, 990145962, 989288742, 988396787, 987470220, 986509161, 985513733,
  984484057, 983420255, 982322450, 981190764, 980025319, 978826237, 977593643, 976327657, 975028404, 973696006,
  972330587, 970932268, 969501174, 968037428, 966541153, 965012472, 963451509, 961858387, 960233229, 958576159,
  956887422, 955167262, 953415921, 951633637, 949820651, 947977196, 946103509, 944199821, 942266364, 940303366,
  938311054, 936289654, 934239390, 932160484, 930053156, 927917624, 925754107, 923562818, 921343972, 919097780,
  916824453, 914524200, 912197228, 909843742, 907463946, 905058043, 902626233, 900168717, 897685690, 895177351,
  892643892, 890085509, 887502392, 884894731, 882262716, 879606534, 876926370, 874222410, 871494835, 868743829,
  865969571, 863172239, 860352012, 857509066, 854643575, 851755713, 848845652, 845913562, 842959613, 839983974,
  836986810, 833968288, 830928572, 827867825, 824786209, 821683884, 818561010, 815417744, 812254243, 809070664,
  805867161, 802643886, 799400992, 796138630, 792856950, 789556100, 786236227, 782897479, 779539999, 776163933,
  772769424, 769356612, 765925639, 762476645, 759009768, 755525146, 752022915, 748503211, 744966169, 741411920,
  737840599, 734252336, 730647261, 727025504, 723387194, 719732457, 716061419, 712374207, 708670945, 704951756,
  701216763, 697466086, 693699848, 689918167, 686121163, 682308953, 678481654, 674639382, 670782253, 666910381,
  663023878, 659122859, 655207433, 651277713, 647333808, 643375828, 639403879, 635418071, 631418510, 627405300,
  623378548, 619338358, 615284832, 611218074, 607138186, 603045267, 598939419, 594820741, 590689332, 586545289,
  582388710, 578219692, 574038329, 569844717, 565638950, 561421121, 557191324, 552949651, 548696193, 544442735,
  540189277, 535935819, 531682361, 527428903, 523175445, 518921987, 514668529, 510415071, 506161613, 501908155,
  497654697, 493401239, 489147781, 484894323, 480640865, 476387407, 472133949, 467880490, 463627031, 459373572,
  455120113, 450866654, 446613195, 442359736, 438106277, 433852818, 429599359, 425345900, 421092441, 416838982,
  412585523, 408332064, 404078605, 399825146, 395571687, 391318228, 387064769, 382811310, 378557851, 374304392,
  370050933, 365797474, 361544015, 357290556, 353037097, 348783638, 344530179, 340276720, 336023261, 331769802,
  327516343, 323262884, 319009425, 314755966, 310502507, 306249048, 301995589, 297742130, 293488671, 289235212,
  284981753, 280728294, 276474835, 272221376, 267967917, 263714458, 259460999, 255207540, 250954081, 246700622,
  242447163, 238193704, 233940245, 229686786, 225433327, 221179868, 216926409, 212672950, 208419491, 204166032,
  199912573, 195659114, 191405655, 187152196, 182898737, 178645278, 174391819, 170138360, 165884901, 161631442,
  157377983, 153124524, 148871065, 144617606, 140364147, 136110688, 131857229, 127603770, 123350311, 119096852,
  114843393, 110589934, 106336475, 102083016, 97829557, 93576098, 89322639, 85069180, 80815721, 76562262,
  72308803, 68055344, 63801885, 59548426, 55294967, 51041508, 46788049, 42534590, 38281131, 34027672,
  29774213, 25520754, 21267295, 17013836, 12760377, 8506918, 4253459, 0]

private def u130 : List Nat :=
[0, 190314814, 379910341, 568786581, 756943532, 944381191, 1131099553, 1317098613, 1502378363, 1686938795,
  1870779899, 2053901662, 2236304071, 2417987111, 2598950765, 2779195016, 2958719845, 3137525234, 3315611161, 3492977605,
  3669624545, 3845551960, 4020759827, 4195248123, 4369016827, 4542065916, 4714395367, 4886005158, 5056895267, 5227065673,
  5396516355, 5565247292, 5733258464, 5900549852, 6067121437, 6232973202, 6398105129, 6562517202, 6726209406, 6889181728,
  7051434154, 7212966672, 7373779272, 7533871944, 7693244680, 7851897473, 8009830317, 8167043208, 8323536143, 8479309120,
  8634362139, 8788695201, 8942308308, 9095201465, 9247374677, 9398827952, 9549561297, 9699574723, 9848868241, 9997441865,
  10145295610, 10292429492, 10438843528, 10584537737, 10729512140, 10873766759, 11017301617, 11160116739, 11302212150, 11443587878,
  11584243950, 11724180397, 11863397248, 12001894536, 12139672293, 12276730552, 12413069348, 12548688718, 12683588695, 12817769317,
  12951230622, 13083972648, 13215995433, 13347299017, 13477883439, 13607748738, 13736894954, 13865322128, 13993030299, 14120019507,
  14246289791, 14371841191, 14496673746, 14620787494, 14744182473, 14866858720, 14988816272, 15110055163, 15230575428, 15350377100,
  15469460210, 15587824788, 15705470862, 15822398460, 15938607605, 16054098320, 16168870625, 16282924538, 16396260074, 16508877245,
  16620776060, 16731956525, 16842418643, 16952162412, 17061187828, 17169494882, 17277083561, 17383953847, 17490105717, 17595539143,
  17700254092, 17804250526, 17907528399, 18010087661, 18111928254, 18213050113, 18313453166, 18413137333, 18512102525, 18610348646,
  18707875589, 18804683238, 18900771467, 18996140139, 19090789105, 19184718204, 19277927260, 19370416087, 19462184478, 19553232214,
  19643559056, 19733164785, 19822049198, 19910212111, 19997653355, 20084372778, 20170370243, 20255645634, 20340198846, 20424029788,
  20507138384, 20589524572, 20671188303, 20752129542, 20832348267, 20911844468, 20990618147, 21068669317, 21145998004, 21222604243,
  21298488082, 21373649577, 21448088794, 21521805809, 21594800708, 21667073584, 21738624539, 21809453683, 21879561133, 21948947014,
  22017611458, 22085554604, 22152776596, 22219277584, 22285057724, 22350117178, 22414456110, 22478074692, 22540973097, 22603151503,
  22664610092, 22725349053, 22785368589, 22844668903, 22903250199, 22961112683, 23018256561, 23074682039, 23130389324, 23185378620,
  23239650137, 23293204083, 23346040664, 23398160083, 23449562541, 23500248236, 23550217363, 23599470113, 23648006673, 23695827226,
  23742931950, 23789321019, 23834994601, 23879952858, 23924195946, 23967724016, 24010537213, 24052635676, 24094019536, 24134688916,
  24174643929, 24213884679, 24252411262, 24290223763, 24327322255, 24363706802, 24399377455, 24434334255, 24468577228, 24502106390,
  24534921740, 24567023267, 24598410946, 24629084733, 24659044571, 24688290386, 24716822085, 24744639561, 24771742685, 24798131313,
  24823805278, 24848764394, 24873008455, 24896537231, 24919350470, 24941447897, 24962829212, 24983494089, 25003442176, 25022673094,
  25041186434, 25058981758, 25076058599, 25092416456, 25108054796, 25122973049, 25137170609, 25150646831, 25163401030, 25175432480,
  25186740410, 25197324002, 25207182391, 25216314660, 25224719839, 25232396898, 25239344749, 25245562238, 25251048142, 25255801165,
  25259819933, 25263102987, 25265648775, 25267455646, 25268521840, 25268845474, 25268424532, 25267256844, 25265340066, 25262671644,
  25259253700, 25255088402, 25250177798, 25244523775, 25238128265, 25230993164, 25223121051, 25214513145, 25205171271, 25195097219,
  25184292742, 25172759553, 25160499331, 25147513715, 25133804308, 25119372630, 25104220208, 25088348533, 25071759058, 25054453197,
  25036432327, 25017697738, 24998250732, 24978092571, 24957224480, 24935647644, 24913363160, 24890372136, 24866675641, 24842274705,
  24817170318, 24791363431, 24764854954, 24737645758, 24709736620, 24681128329, 24651821633, 24621817240, 24591115816, 24559717985,
  24527625004, 24494838646, 24461359275, 24427187327, 24392323078, 24356766762, 24320518683, 24283578982, 24245947754, 24207625779,
  24168613053, 24128909524, 24088515092, 24047429609, 24005652877, 23963184648, 23920024756, 23876172850, 23831628526, 23786391329,
  23740460886, 23693836631, 23646517943, 23598504286, 23549794923, 23500389500, 23450287305, 23399487415, 23347988845, 23295790545,
  23242891401, 23189290392, 23134986268, 23079977710, 23024263327, 22967841656, 22910711331, 22852870735, 22794318174, 22735051871,
  22675070232, 22614371449, 22552953226, 22490813597, 22427950407, 22364361232, 22300043865, 22234995654, 22169214241, 22102696712,
  22035440338, 21967442192, 21898699207, 21829208219, 21758965900, 21687968753, 21616213162, 21543695356, 21470411407, 21396357232,
  21321528533, 21245921012, 21169529980, 21092350539, 21014377571, 20935605721, 20856029382, 20775642685, 20694439470, 20612413275,
  20529557309, 20445864514, 20361327334, 20275937794, 20189687467, 20102567424, 20014568184, 19925679659, 19835891081, 19745190952,
  19653566854, 19561005380, 19467491980, 19373010757, 19277544226, 19181072945, 19083575069, 18985025689, 18885395107, 18785288877,
  18684714921, 18583659860, 18482104710, 18380057412, 18277515085, 18174568425, 18071043131, 17967019490, 17862494489, 17757465076,
  17651928155, 17545880589, 17439319195, 17332240748, 17224636072, 17116507755, 17007852428, 16898666675, 16788947028, 16678689968,
  16567885732, 16456536893, 16344639769, 16232190636, 16119185684, 16005614592, 15891479919, 15776777700, 15661503882, 15545654355,
  15429224943, 15312211404, 15194609421, 15076407680, 14957608655, 14838207807, 14718200517, 14597582085, 14476347730, 14354580358,
  14232348347, 14109470359, 13985956006, 13861785009, 13736951867, 13611466368, 13485307424, 13358469242, 13231040938, 13102921320,
  12974104207, 12844583323, 12714352230, 12583404373, 12451733074, 12319348632, 12186226883, 12052360706, 11917742785, 11782383675,
  11646257694, 11509357055, 11371692465, 11233236986, 11094039811, 10954054080, 10813251539, 10671623182, 10529159731, 10385851690,
  10241710169, 10096704257, 9950823672, 9804057874, 9656395982, 9507849308, 9358383838, 9207987715, 9056648751, 8904388688,
  8751178376, 8596952432, 8441751404, 8285548820, 8128307565, 7970053498, 7810726459, 7650361872, 7488885342, 7326318069,
  7162631263, 6997804100, 6831820670, 6664656700, 6496286712, 6326691810, 6155848359, 5983731860, 5810318588, 5635576232,
  5459500756, 5282036829, 5103152622, 4922814577, 4740986959, 4557631575, 4372708644, 4186174611, 3997984051, 3808087625,
  3616443887, 3422980973, 3227637085, 3030345194, 2831031778, 2629616148, 2426009878, 2220114408, 2011824177, 1801008090,
  1587525182, 1371213351, 1151883011, 929311641, 703227581, 473299053, 239105590, 0]

private def c170_out : List Nat :=
[0, 160560571, 320516604, 479868004, 638614671, 796756502, 954293391, 1111225225, 1267551889, 1423273262,
  1578389218, 1732899626, 1886804349, 2040103245, 2192796166, 2344882956, 2496363453, 2647237488, 2797504883, 2947165452,
  3096218999, 3244665339, 3392504297, 3539735708, 3686359421, 3832375293, 3977783191, 4122582989, 4266774572, 4410357831,
  4553332666, 4695698986, 4837456707, 4978605753, 5119146056, 5259077555, 5398400196, 5537113932, 5675218724, 5812714539,
  5949601350, 6085879138, 6221547890, 6356607597, 6491058259, 6624899880, 6758132473, 6890756054, 7022770646, 7154176276,
  7284972978, 7415160789, 7544739752, 7673709915, 7802071329, 7929824050, 8056968139, 8183503661, 8309430685, 8434749283,
  8559459531, 8683561510, 8807055303, 8929940998, 9052218685, 9173888456, 9294950408, 9415404642, 9535251260, 9654490366,
  9773122066, 9891146469, 10008563687, 10125373832, 10241577019, 10357173365, 10472162987, 10586546006, 10700322542, 10813492717,
  10926056654, 11038014478, 11149366313, 11260112284, 11370252517, 11479787138, 11588716274, 11697040051, 11804758595, 11911872032,
  12018380487, 12124284086, 12229582954, 12334277214, 12438366989, 12541852401, 12644733570, 12747010615, 12848683654, 12949752803,
  13050218176, 13150079888, 13249338058, 13347992802, 13446044232, 13543492459, 13640337590, 13736579729, 13832218975, 13927255425,
  14021689174, 14115520314, 14208748932, 14301375110, 14393398926, 14484820452, 14575639757, 14665856903, 14755471949, 14844484946,
  14932895940, 15020704973, 15107912078, 15194517285, 15280520615, 15365922084, 15450721702, 15534919473, 15618515394, 15701509453,
  15783901630, 15865691898, 15946880222, 16027466558, 16107450852, 16186833043, 16265613059, 16343790819, 16421366233, 16498339200,
  16574709608, 16650477336, 16725642252, 16800204211, 16874163058, 16947518624, 17020270728, 17092419178, 17163963766, 17234904272,
  17305240461, 17374972085, 17444098880, 17512620566, 17580536849, 17647847416, 17714551939, 17780650072, 17846141450, 17911025689,
  17975302387, 18038971121, 18102031447, 18164482900, 18226324992, 18287557212, 18348179024, 18408189867, 18467589152, 18526376264,
  18584550558, 18642111359, 18699057961, 18755389623, 18811105570, 18866204990, 18920687032, 18974550802, 19027795364, 19080419733,
  19132422876, 19183803705, 19234561073, 19284693771, 19334200521, 19383079970, 19431330679, 19478951115, 19525939636, 19572294469,
  19618017061, 19663108839, 19707571574, 19751407187, 19794617033, 19837202447, 19879164722, 19920505157, 19961225031, 20001325607,
  20040808127, 20079673790, 20117923802, 20155559350, 20192581603, 20228991711, 20264790779, 20299979866, 20334560067, 20368532511,
  20401898201, 20434658093, 20466813234, 20498364625, 20529313276, 20559660318, 20589406666, 20618553187, 20647100758, 20675050293,
  20702402631, 20729158590, 20755318970, 20780884551, 20805856094, 20830234370, 20854020131, 20877214078, 20899816893, 20921829270,
  20943251882, 20964085445, 20984330591, 21003987838, 21023057748, 21041540861, 21059438249, 21076749951, 21093476479, 21109618324,
  21125175956, 21140149824, 21154540356, 21168347959, 21181573018, 21194215862, 21206276833, 21217756252, 21228654417, 21238971605,
  21248708069, 21257864005, 21266439621, 21274435104, 21281850617, 21288686299, 21294942228, 21300618497, 21305715175, 21310232306,
  21314169910, 21317527982, 21320306493, 21322505388, 21324124546, 21325163861, 21325623201, 21325502407, 21324801295, 21323519652,
  21321657754, 21319216279, 21316194834, 21312593084, 21308410576, 21303646829, 21298301422, 21292373811, 21285863423, 21278770211,
  21271093534, 21262832718, 21253987056, 21244555807, 21234538197, 21223933415, 21212740717, 21200959221, 21188588007, 21175626119,
  21162072668, 21147926619, 21133186897, 21117852497, 21101922261, 21085395326, 21068270560, 21050546671, 21032222322, 21013296128,
  20993766656, 20973632549, 20952892273, 20931544245, 20909586828, 20887018331, 20863837140, 20840041448, 20815629391, 20790599044,
  20764948620, 20738676172, 20711779379, 20684256172, 20656104339, 20627321462, 20597905290, 20567853230, 20537162914, 20505831548,
  20473856481, 20441234907, 20407963915, 20374040516, 20339461596, 20304223909, 20268324118, 20231758765, 20194524268, 20156616927,
  20118032873, 20078768236, 20038818842, 19998180355, 19956848267, 19914817885, 19872084318, 19828642471, 19784487021, 19739612408,
  19694012816, 19647682216, 19600614192, 19552802002, 19504238548, 19454916340, 19404827455, 19353963496, 19302315533, 19249874067,
  19196628878, 19142568976, 19087682476, 19031956443, 18975376700, 18917927542, 18859591385, 18800348232, 18740174018, 18679612003,
  18618660447, 18557379189, 18495795475, 18433814883, 18371435611, 18308651571, 18245465187, 18181874600, 18117877929, 18053473275,
  17988654329, 17923423543, 17857778957, 17791718588, 17725240435, 17658337953, 17591004511, 17523247153, 17455073005, 17386461456,
  17317405647, 17247922125, 17178003999, 17107653807, 17036893240, 16965686522, 16894026509, 16821915693, 16749361501, 16676351728,
  16602883944, 16528955681, 16454564461, 16379707764, 16304388144, 16228603053, 16152344737, 16075610540, 15998403050, 15920719578,
  15842568045, 15763935068, 15684801661, 15605175762, 15525054488, 15444528531, 15363423588, 15281819943, 15199714580, 15117104444,
  15033986436, 14950357415, 14866214196, 14781553550, 14696366298, 14610655025, 14524416358, 14437646878, 14350343113, 14262501541,
  14174112395, 14085178244, 13995695403, 13905660143, 13815068652, 13723910603, 13632188552, 13539898531, 13447036479, 13353598284,
  13259579767, 13164976679, 13069784700, 12973992510, 12877602579, 12780610363, 12683011238, 12584800499, 12485973359, 12386612719,
  12286786952, 12186314713, 12085205610, 11983439357, 11881010448, 11777928664, 11674172911, 11569737389, 11464711208, 11358993169,
  11252577084, 11145456670, 11037625482, 10929076957, 10819804409, 10709818129, 10599093945, 10487624728, 10375403153, 10262439766,
  10148708878, 10034202689, 9918931897, 9802869555, 9686064846, 9568470899, 9450059449, 9330821478, 9210747697, 9089828598,
  8968075278, 8845456812, 8721962907, 8597583007, 8472306217, 8346143834, 8219061828, 8091048327, 7962091126, 7832211949,
  7701381627, 7569534759, 7436711873, 7302886476, 7168021431, 7032142575, 6895189723, 6757198275, 6618093810, 6477897500,
  6336580526, 6194122033, 6050506080, 5905708359, 5759703357, 5612472138, 5463991027, 5314235481, 5163181730, 5010797413,
  4857078441, 4701969426, 4545438479, 4387451974, 4227974107, 4066966604, 3904389601, 3740199450, 3574350623, 3406793668,
  3237487014, 3066358656, 2893346637, 2718383751, 2541396271, 2362303271, 2181016050, 1997435721, 1811456333, 1622946315,
  1431764104, 1237746830, 1040703885, 840411315, 636595312, 428920515, 216959296, 0]

private def c171_out : List Nat :=
[0, 158905209, 317212892, 474922969, 632035355, 788549960, 944466689, 1099785443, 1254506118, 1408628604,
  1562152784, 1715078538, 1867405736, 2019134244, 2170263920, 2320794614, 2470726169, 2620058417, 2768791183, 2916924301,
  3064457613, 3211390972, 3357724244, 3503457303, 3648590032, 3793122321, 3937054068, 4080385179, 4223115569, 4365245160,
  4506773880, 4647701666, 4788028461, 4927754216, 5066878888, 5205402441, 5343324845, 5480646076, 5617366117, 5753484958,
  5889002592, 6023919020, 6158234248, 6291948288, 6425061158, 6557572881, 6689483485, 6820793003, 6951501473, 7081608937,
  7211115442, 7340021039, 7468325783, 7596029733, 7723132953, 7849635509, 7975537473, 8100838918, 8225539922, 8349640565,
  8473140932, 8596041111, 8718341192, 8840041267, 8961141432, 9081641787, 9201542432, 9320843470, 9439545005, 9557647144,
  9675149996, 9792053671, 9908358281, 10024063939, 10139170760, 10253678859, 10367588354, 10480899362, 10593612002, 10705726393,
  10817242655, 10928160908, 11038481272, 11148203868, 11257328816, 11365856237, 11473786250, 11581118976, 11687854533, 11793993039,
  11899534612, 12004479369, 12108827425, 12212578894, 12315733889, 12418292521, 12520254900, 12621621133, 12722391326, 12822565586,
  12922144022, 13021126741, 13119513848, 13217305444, 13314501626, 13411102488, 13507108121, 13602518611, 13697334044, 13791554502,
  13885180061, 13978210794, 14070646769, 14162488047, 14253734687, 14344386741, 14434444255, 14523907272, 14612775827, 14701049950,
  14788729665, 14875814989, 14962305933, 15048202502, 15133504695, 15218212505, 15302325918, 15385844910, 15468769451, 15551099502,
  15632835016, 15713975938, 15794522204, 15874473741, 15953830465, 16032592285, 16110759098, 16188330792, 16265307245, 16341688324,
  16417473885, 16492663773, 16567257820, 16641255847, 16714657662, 16787463061, 16859671825, 16931283724, 17002298512, 17072715930,
  17142535702, 17211757539, 17280381135, 17348406167, 17415832297, 17482659167, 17548886403, 17614513611, 17679540379, 17743966273,
  17807790841, 17871013607, 17933634075, 17995651724, 18057066009, 18117876359, 18178082178, 18237682842, 18296677698, 18355066063,
  18412847223, 18470020431, 18526584904, 18582539824, 18637884332, 18692617529, 18746738473, 18800246175, 18853139596, 18905417644,
  18957079169, 19008122960, 19058547735, 19108352140, 19157534735, 19206093988, 19254028258, 19301335775, 19348017947, 19394076162,
  19439511792, 19484326549, 19528522295, 19572100329, 19615061933, 19657408344, 19699140806, 19740260547, 19780768774, 19820666678,
  19859955406, 19898636111, 19936709929, 19974177978, 20011041357, 20047301120, 20082958278, 20118013875, 20152468992, 20186324582,
  20219581554, 20252240907, 20284303594, 20315770578, 20346642942, 20376921555, 20406607239, 20435700824, 20464203180, 20492115100,
  20519437359, 20546170712, 20572315896, 20597873628, 20622844637, 20647229632, 20671029272, 20694244197, 20716875059, 20738922490,
  20760387165, 20781269676, 20801570501, 20821290162, 20840429160, 20858988525, 20876968260, 20894368839, 20911190714, 20927434318,
  20943100063, 20958188339, 20972699516, 20986633944, 20999991915, 21012773737, 21024979694, 21036610050, 21047665046, 21058144902,
  21068049780, 21077379854, 21086135277, 21094316180, 21101922669, 21108954790, 21115412604, 21121296148, 21126605434, 21131340452,
  21135501167, 21139087518, 21142099421, 21144536725, 21146399294, 21147686968, 21148399559, 21148536853, 21148098610, 21147085076,
  21145496896, 21143333649, 21140594974, 21137280393, 21133389398, 21128921543, 21123876259, 21118252948, 21112051537, 21105271359,
  21097911718, 21089971883, 21081451091, 21072348544, 21062663410, 21052394922, 21041542176, 21030104232, 21018080113, 21005468908,
  20992269563, 20978480983, 20964102142, 20949131863, 20933569264, 20917413193, 20900662340, 20883315349, 20865370819, 20846827302,
  20827683421, 20807937628, 20787588323, 20766633855, 20745072517, 20722902680, 20700122524, 20676730171, 20652723682, 20628101257,
  20602860936, 20577000387, 20550517530, 20523410142, 20495675794, 20467312225, 20438316833, 20408687240, 20378420646, 20347514391,
  20315965661, 20283771539, 20250929030, 20217435014, 20183286242, 20148479372, 20113010943, 20076877370, 20040074952, 20002599819,
  19964448100, 19925615623, 19886098053, 19845890885, 19804989430, 19763388803, 19721083915, 19678069450, 19634339858, 19589889332,
  19544711855, 19498801026, 19452150118, 19404752050, 19356599352, 19307684123, 19257997992, 19207532056, 19156276847, 19104222180,
  19051357105, 18997669781, 18943147322, 18887775609, 18831539003, 18774419996, 18716398682, 18657451109, 18598117466, 18538396022,
  18478285037, 18417844350, 18357101207, 18295961187, 18234422487, 18172479018, 18110133205, 18047383189, 17984227090, 17920663007,
  17856684633, 17792294419, 17727490404, 17662270607, 17596633026, 17530571115, 17464078245, 17397161458, 17329827881, 17262056903,
  17193841665, 17125198714, 17056121159, 16986611539, 16916691543, 16846325396, 16775505954, 16704235709, 16632522088, 16560352886,
  16487725673, 16414637981, 16341087332, 16267071206, 16192592158, 16117647638, 16042229893, 15966336267, 15889969348, 15813126448,
  15735815486, 15658023081, 15579730245, 15500944918, 15421664215, 15341978830, 15261714459, 15180951385, 15099686593, 15017917028,
  14935639591, 14852851141, 14769548493, 14685728418, 14601381737, 14516511035, 14431112940, 14345184031, 14258720838, 14171719837,
  14084171262, 13996077683, 13907435414, 13818240726, 13728489806, 13638172329, 13547290850, 13455841400, 13363819919, 13271222296,
  13178044350, 13084281833, 12989930425, 12894978807, 12799429447, 12703277802, 12606519248, 12509149080, 12411162511, 12312642442,
  12213657246, 12114025579, 12013757047, 11912831365, 11811243027, 11709001815, 11606086633, 11502491682, 11398306072, 11293428604,
  11187853090, 11081573247, 10974582630, 10866874676, 10758442700, 10649296991, 10539413379, 10428784734, 10317403730, 10205280914,
  10092390597, 9978724979, 9864294759, 9749072989, 9633108851, 9516355476, 9398784597, 9280387197, 9161153988, 9041075460,
  8920162711, 8798384817, 8675731483, 8552192154, 8427755936, 8302434125, 8176192691, 8049019762, 7920903132, 7791864526,
  7661874776, 7530868479, 7398886164, 7265901338, 7131876864, 6996838579, 6860726299, 6723575423, 6585311529, 6445955791,
  6305479388, 6163861467, 6021086085, 5877128935, 5731964504, 5585573856, 5437933316, 5289018342, 5138805162, 4987261416,
  4834383015, 4680114572, 4524424196, 4367278263, 4208640967, 4048474036, 3886737604, 3723388024, 3558379768, 3391663385,
  3223197302, 3052909515, 2880738068, 2706615753, 2530468844, 2352216415, 2171769765, 1989030007, 1803891191, 1616221744,
  1425880104, 1232703402, 1036501028, 837049030, 634073598, 427239372, 216118724, 0]

private def c172_m0 : List Nat :=
[0, 157303098, 314014674, 470134649, 625662939, 780599454, 934944099, 1088696772, 1241857365, 1394425764,
  1546401846, 1697785481, 1848576532, 1998774852, 2148380285, 2297392684, 2445811911, 2593637836, 2740870337, 2887509303,
  3033554634, 3179006238, 3323864031, 3468127935, 3611797880, 3754873804, 3897355651, 4039243373, 4180536928, 4321236280,
  4461341401, 4600852268, 4739768865, 4878091182, 5015819214, 5152952963, 5289492436, 5425437645, 5560788607, 5695545345,
  5829707887, 5963276266, 6096250521, 6228630695, 6360416837, 6491608998, 6622207234, 6752211606, 6881622178, 7010439019,
  7138662200, 7266291797, 7393327888, 7519770555, 7645619884, 7770875963, 7895538884, 8019608741, 8143085631, 8265969654,
  8388260912, 8509959509, 8631065552, 8751579152, 8871500420, 8990829468, 9109566410, 9227711362, 9345264441, 9462225766,
  9578595457, 9694373635, 9809560422, 9924155940, 10038160313, 10151573665, 10264396121, 10376627805, 10488268843, 10599319359,
  10709779479, 10819649327, 10928929027, 11037618704, 11145718480, 11253228479, 11360148822, 11466479630, 11572221023, 11677373119,
  11781936035, 11885909887, 11989294789, 12092090852, 12194298187, 12295916902, 12396947103, 12497388896, 12597242390, 12696507692,
  12795184905, 12893274129, 12990775460, 13087688991, 13184014811, 13279753004, 13374903654, 13469466840, 13563442636, 13656831112,
  13749632333, 13841846358, 13933473241, 14024513032, 14114965774, 14204831505, 14294110257, 14382802056, 14470906921, 14558424866,
  14645355898, 14731700016, 14817457216, 14902627485, 14987210803, 15071207143, 15154616470, 15237438739, 15319673898, 15401321887,
  15482382636, 15562856066, 15642742089, 15722040607, 15800751513, 15878874688, 15956410004, 16033357322, 16109716493, 16185487355,
  16260669735, 16335263447, 16409268294, 16482684065, 16555510536, 16627747470, 16699394616, 16770451707, 16840918463, 16910794588,
  16980079769, 17048773679, 17116875973, 17184386288, 17251304243, 17317629439, 17383361457, 17448499859, 17513044187, 17576993960,
  17640348675, 17703107807, 17765270806, 17826837097, 17887806078, 17948177121, 18007949568, 18067122732, 18125695895, 18183668306,
  18241039179, 18297807692, 18353972984, 18409534153, 18464490255, 18518840299, 18572583244, 18625717998, 18678243410, 18730158269,
  18781461294, 18832151132, 18882226346, 18931685407, 18980526678, 19028748394, 19076351923, 19123338615, 19169709801, 19215466794,
  19260611249, 19305144968, 19349069195, 19392385156, 19435094033, 19477197017, 19518695281, 19559589979, 19599882249, 19639573184,
  19678663887, 19717155441, 19755048912, 19792345348, 19829045753, 19865151088, 19900662347, 19935580561, 19969906635, 20003641428,
  20036785892, 20069340932, 20101307463, 20132686520, 20163478926, 20193685455, 20223306893, 20252344064, 20280797716, 20308668578,
  20335957362, 20362664760, 20388791447, 20414338107, 20439305406, 20463693961, 20487504370, 20510737243, 20533393170, 20555472784,
  20576976637, 20597905166, 20618258854, 20638038162, 20657244077, 20675876567, 20693936066, 20711422988, 20728337727, 20744680658,
  20760452133, 20775652486, 20790282029, 20804341019, 20817829726, 20830748400, 20843097269, 20854876539, 20866086396, 20876726966,
  20886798390, 20896300787, 20905234254, 20913598865, 20921394633, 20928621586, 20935279729, 20941369043, 20946889486, 20951840991,
  20956223468, 20960036800, 20963280808, 20965955326, 20968060163, 20969595103, 20970559903, 20970954295, 20970778493, 20970033108,
  20968717692, 20966831858, 20964375101, 20961346887, 20957746744, 20953574078, 20948828265, 20943509204, 20937616205, 20931148547,
  20924105475, 20916486203, 20908289910, 20899515742, 20890162908, 20880230483, 20869717505, 20858622975, 20846945961, 20834685388,
  20821840141, 20808409174, 20794391290, 20779785585, 20764590888, 20748805871, 20732429160, 20715459337, 20697894934, 20679734559,
  20660976647, 20641619582, 20621661696, 20601101268, 20579936652, 20558166014, 20535787462, 20512799044, 20489198945, 20464985192,
  20440155442, 20414707602, 20388639437, 20361948509, 20334632545, 20306688934, 20278115287, 20248908797, 20219066794, 20188586458,
  20157464863, 20125699008, 20093285768, 20060221888, 20026504022, 19992128705, 19957092350, 19921391252, 19885021540, 19847979342,
  19810260486, 19771860639, 19732775298, 19692999778, 19652529198, 19611358474, 19569482298, 19526895128, 19483591166, 19439564408,
  19394808464, 19349316622, 19303081819, 19256096603, 19208353095, 19159842948, 19110557286, 19060486670, 19009620951, 18957949216,
  18905459667, 18852139469, 18797974557, 18742949358, 18687046438, 18630245980, 18572524143, 18514417941, 18455925670, 18397045598,
  18337775985, 18278176670, 18218274898, 18157976249, 18097278920, 18036176822, 17974672381, 17912763737, 17850449009, 17787726298,
  17724589295, 17661040452, 17597077809, 17532699383, 17467903173, 17402682634, 17337031135, 17270955720, 17204463515, 17137533908,
  17070160041, 17002358462, 16934122278, 16865454029, 16796375405, 16726850630, 16656872560, 16586443687, 16515571438, 16444243608,
  16372457767, 16300211446, 16227502169, 16154327415, 16080689738, 16006586590, 15932010217, 15856957963, 15781432416, 15705430887,
  15628961297, 15552010263, 15474558799, 15396614843, 15318175512, 15239331498, 15159908498, 15079986796, 14999563376, 14918635182,
  14837199117, 14755252039, 14672790763, 14589812060, 14506306751, 14422277420, 14337720696, 14252633159, 14167011337, 14080851707,
  13994144504, 13906892296, 13819091398, 13730738081, 13641828533, 13552352427, 13462312319, 13371704241, 13280524132, 13188767880,
  13096431305, 13003510160, 12910000124, 12815889877, 12721181888, 12625871614, 12529954432, 12433425636, 12336280439, 12238601742,
  12140457918, 12041667622, 11942240462, 11842156152, 11741409186, 11640009345, 11537935535, 11435181956, 11331837718, 11227801622,
  11123067480, 11017629009, 10911479764, 10804613182, 10697022577, 10588718240, 10479675999, 10369888725, 10259349093, 10148067649,
  10036018704, 9923194458, 9809605609, 9695225210, 9580102444, 9464190440, 9347460933, 9229904905, 9111513067, 8992275911,
  8872204534, 8751268011, 8629456048, 8506758091, 8383163244, 8258682804, 8133282741, 8006951183, 7879675925, 7751478691,
  7622330312, 7492165387, 7361024444, 7228880990, 7095697888, 6961500975, 6826230066, 6689920561, 6552498038, 6413983671,
  6274348640, 6133572090, 5991638080, 5848522302, 5704199243, 5558649967, 5411850799, 5263777196, 5114405388, 4963703014,
  4811665985, 4658238913, 4503389908, 4347085346, 4189289421, 4029963861, 3869068801, 3706560593, 3542393709, 3376518697,
  3208893985, 3039447570, 2868117494, 2694836551, 2519531013, 2342119956, 2162514677, 1980616291, 1796318846, 1609490771,
  1419990503, 1227655172, 1032294170, 833683543, 631549483, 425556629, 215277353, 0]

private def c172_out : List Nat :=
[0, 157302134, 314012750, 470131769, 625659107, 780594675, 934938377, 1088690111, 1241849770, 1394417238,
  1546392394, 1697775108, 1848565242, 1998762649, 2148367174, 2297378669, 2445796996, 2593622025, 2740853635, 2887491715,
  3033536165, 3178986892, 3323843812, 3468106848, 3611775929, 3754850994, 3897331987, 4039218859, 4180511568, 4321210080,
  4461314365, 4600824401, 4739740172, 4878061667, 5015788882, 5152921818, 5289460483, 5425404888, 5560755052, 5695510996,
  5829672749, 5963240344, 6096213820, 6228593220, 6360378592, 6491569988, 6622167464, 6752171081, 6881580903, 7010396998,
  7138619438, 7266248299, 7393283659, 7519725600, 7645574208, 7770829571, 7895491780, 8019560930, 8143037118, 8265920444,
  8388211010, 8509908921, 8631014282, 8751527205, 8871447800, 8990776180, 9109512460, 9227656754, 9345209181, 9462169859,
  9578538908, 9694316448, 9809502602, 9924097493, 10038101244, 10151513979, 10264335822, 10376566899, 10488207334, 10599257253,
  10709716780, 10819586040, 10928865158, 11037554257, 11145653461, 11253162892, 11360082672, 11466412922, 11572153762, 11677305310,
  11781867683, 11885840997, 11989225366, 12092020901, 12194227713, 12295845910, 12396875597, 12497316882, 12597169873, 12696434677,
  12795111397, 12893200133, 12990700981, 13087614034, 13183939380, 13279677105, 13374827291, 13469390018, 13563365361, 13656753389,
  13749554166, 13841767752, 13933394202, 14024433564, 14114885882, 14204751194, 14294029532, 14382720921, 14470825382, 14558342927,
  14645273564, 14731617292, 14817374107, 14902543996, 14987126939, 15071122909, 15154531870, 15237353778, 15319588582, 15401236220,
  15482296623, 15562769712, 15642655399, 15721953586, 15800664165, 15878787018, 15956322017, 16033269022, 16109627885, 16185398444,
  16260580526, 16335173945, 16409178504, 16482593992, 16555420184, 16627656844, 16699303720, 16770360546, 16840827042, 16910702911,
  16979987842, 17048681506, 17116783559, 17184293637, 17251211360, 17317536329, 17383268125, 17448406310, 17512950424, 17576899988,
  17640254500, 17703013433, 17765176237, 17826742338, 17887711134, 17948081996, 18007854267, 18067027259, 18125600255, 18183572503,
  18240943218, 18297711577, 18353876720, 18409437745, 18464393707, 18518743615, 18572486429, 18625621056, 18678146346, 18730061087,
  18781363999, 18832053728, 18882128838, 18931587799, 18980428975, 19028650601, 19076254044, 19123240653, 19169611761, 19215368681,
  19260513067, 19305046721, 19348970887, 19392286791, 19434995616, 19477098552, 19518596772, 19559491430, 19599783664, 19639474568,
  19678565243, 19717056773, 19754950224, 19792246644, 19828947038, 19865052365, 19900563620, 19935481834, 19969807911, 20003542712,
  20036687187, 20069242242, 20101208792, 20132587872, 20163380304, 20193586863, 20223208335, 20252245543, 20280699236, 20308570143,
  20335858975, 20362566425, 20388693167, 20414239885, 20439207246, 20463595867, 20487406345, 20510639290, 20533295293, 20555374987,
  20576878923, 20597807539, 20618161317, 20637940718, 20657146730, 20675779319, 20693838920, 20711325948, 20728240797, 20744583840,
  20760355431, 20775555903, 20790185568, 20804244683, 20817733519, 20830652325, 20843001329, 20854780737, 20865990734, 20876631448,
  20886703019, 20896205566, 20905139186, 20913503953, 20921299879, 20928526994, 20935185302, 20941274784, 20946795397, 20951747076,
  20956129729, 20959943240, 20963187429, 20965862131, 20967967155, 20969502285, 20970467278, 20970861865, 20970686261, 20969941077,
  20968625865, 20966740237, 20964283689, 20961255687, 20957655758, 20953483309, 20948737716, 20943418877, 20937526103, 20931058672,
  20924015830, 20916396790, 20908200732, 20899426801, 20890074207, 20880142024, 20869629291, 20858535008, 20846858244, 20834597923,
  20821752930, 20808322219, 20794304594, 20779699150, 20764504717, 20748719966, 20732343524, 20715373971, 20697809841, 20679649741,
  20660892106, 20641535320, 20621577716, 20601017572, 20579853242, 20558082893, 20535704632, 20512716507, 20489116703, 20464903247,
  20440073796, 20414626258, 20388558397, 20361867775, 20334552119, 20306608818, 20278035483, 20248829306, 20218987619, 20188507601,
  20157386326, 20125620793, 20093207877, 20060144323, 20026426784, 19992051796, 19957015772, 19921315007, 19884945631, 19847903771,
  19810185255, 19771785750, 19732700752, 19692925577, 19652455344, 19611284968, 19569409142, 19526822324, 19483518716, 19439492313,
  19394736726, 19349245244, 19303010802, 19256025949, 19208282806, 19159773025, 19110487731, 19060417485, 19009552137, 18957880775,
  18905391601, 18852071779, 18797907245, 18742882426, 18686979888, 18630179813, 18572458361, 18514352544, 18455860657, 18396980969,
  18337711740, 18278112809, 18218211422, 18157913158, 18097216214, 18036114501, 17974610444, 17912702184, 17850387841, 17787665514,
  17724528896, 17660980438, 17597018179, 17532640138, 17467844313, 17402624158, 17336973044, 17270898013, 17204406192, 17137476970,
  17070103488, 17002302294, 16934066495, 16865398631, 16796320392, 16726796002, 16656818316, 16586389827, 16515517962, 16444190517,
  16372405061, 16300159125, 16227450232, 16154275862, 16080638570, 16006535807, 15931959819, 15856907950, 15781382787, 15705381643,
  15628912437, 15551961788, 15474510708, 15396567137, 15318128190, 15239284561, 15159861946, 15079940628, 14999517593, 14918589784,
  14837154104, 14755207411, 14672746520, 14589768201, 14506263277, 14422234331, 14337677992, 14252590839, 14166969402, 14080810157,
  13994103339, 13906851516, 13819051003, 13730698071, 13641788908, 13552313187, 13462273464, 13371665770, 13280486046, 13188730179,
  13096393989, 13003473228, 12909963576, 12815853714, 12721146110, 12625836221, 12529919423, 12433391011, 12336246198, 12238567886,
  12140424446, 12041634535, 11942207759, 11842123834, 11741377253, 11639977797, 11537904372, 11435151178, 11331807325, 11227771613,
  11123037856, 11017599769, 10911450908, 10804584710, 10696994490, 10588690537, 10479648681, 10369861792, 10259322545, 10148041486,
  10035992925, 9923169063, 9809580599, 9695200585, 9580078203, 9464166584, 9347437461, 9229881818, 9111490365, 8992253593,
  8872182600, 8751246462, 8629434884, 8506737311, 8383142849, 8258662794, 8133263116, 8006931943, 7879657070, 7751460221,
  7622312227, 7492147687, 7361007129, 7228864059, 7095681342, 6961484813, 6826214289, 6689905169, 6552483031, 6413969049,
  6274334402, 6133558237, 5991624612, 5848509219, 5704186544, 5558637653, 5411838870, 5263765652, 5114394228, 4963692239,
  4811655595, 4658228908, 4503380288, 4347076111, 4189280571, 4029955396, 3869060721, 3706552898, 3542386399, 3376511772,
  3208887445, 3039441414, 2868111723, 2694831164, 2519526011, 2342115338, 2162510444, 1980612443, 1796315383, 1609487692,
  1419987809, 1227652863, 1032292246, 833682004, 631548328, 425555859, 215276968, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 527 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 397 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 95036106 95772820 1000000 tailC_130_1024 397 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 256147173160 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    256147173160 * 736714 ^ 80 ≤ 7 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 7 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 527, (runPrimalTours 527 130 1024 80 (gsInitList180 527)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 527) (b := 130) (epsP := 1024) (s_sub_b := 397) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 95036106) (bp := 95772820) (p := 736714) (q := 1000000)
    (D := 1000000000) (A := 256147173160) (B := 7) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 527 170 44000 6 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 357) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 527 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 356) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 527 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 355) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 527 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 355) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 527 172 44000 24 c171_out = c172_out := by
  have ha0 : runPrimalTours 527 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 527 172 44000 24 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 527 172 44000 t c171_out) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 527 172 44000 14 10 c171_out).trans
        ((congrArg (runPrimalTours 527 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 527 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 527 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 157302130 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 527 W14_D_FIN W14_EPS_172 (runCone 527 w14OuterCone c172_out) = 157302130 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 157302130 D24 (1086324 * 1086324) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 527 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 527 527 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 527 527 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 527, (gsSchedUQ24_180 527 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 527 w14OuterStages = (runPrimalTours 527 172 W14_EPS_172 24 (runPrimalTours 527 171 W14_EPS_172 2 (runPrimalTours 527 170 W14_EPS_172 6 (runPrimalTours 527 130 W14_EPS_PRE 80 (gsInitList180 527))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 527 w14OuterStages = (runPrimalTours 527 172 44000 24 (runPrimalTours 527 171 44000 2 (runPrimalTours 527 170 44000 6 (runPrimalTours 527 130 1024 80 (gsInitList180 527))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 527, (runPrimalTours 527 170 44000 6 (runPrimalTours 527 130 1024 80 (gsInitList180 527))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  have h2 : ∀ r ≤ 527, (runPrimalTours 527 171 44000 2 (runPrimalTours 527 170 44000 6 (runPrimalTours 527 130 1024 80 (gsInitList180 527)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 527 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 527) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 527) (le_refl 527)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 527) (le_refl 527)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 157302130 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 527 W14_D_FIN W14_EPS_172
            (runCone 527 w14OuterCone (gsSchedUQ24_180 527 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 527 W14_D_FIN W14_EPS_172 (runCone 527 w14OuterCone c172_out) := hmono_n
      _ = 157302130 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((157302130 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1086324 * 1086324 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
