import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 536` Hermite Multiplier (`gamma = 1174895 / 10000 = 117.489500`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x4 -> 171x5 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `159932109` (`gamma_exact = 117.489418 <= 117.489500`).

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
def W14_GAMMA_NUM : Nat := 1174895
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 4 W14_EPS_172
  , .primal 171 5 W14_EPS_172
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
[0, 1351350080, 2697648384, 4038894912, 5375089664, 6706232640, 8032323840, 9353363264, 10669350912, 11980286784,
  13286170880, 14587003200, 15882783744, 17173512512, 18459189504, 19739814720, 21015388160, 22285909824, 23551379712, 24811797824,
  26067164160, 27317478720, 28562741504, 29802952512, 31038111744, 32268219200, 33493274880, 34713278784, 35928230912, 37138131264,
  38342979840, 39542776640, 40737521664, 41927214912, 43111856384, 44291446080, 45465984000, 46635470144, 47799904512, 48959287104,
  50113617920, 51262896960, 52407124224, 53546299712, 54680423424, 55809495360, 56933515520, 58052483904, 59166400512, 60275265344,
  61379078400, 62477839680, 63571549184, 64660206912, 65743812864, 66822367040, 67895869440, 68964320064, 70027718912, 71086065984,
  72139361280, 73187604800, 74230796544, 75268936512, 76302024704, 77330061120, 78353045760, 79370978624, 80383859712, 81391689024,
  82394466560, 83392192320, 84384866304, 85372488512, 86355058944, 87332577600, 88305044480, 89272459584, 90234822912, 91192134464,
  92144394240, 93091602240, 94033758464, 94970862912, 95902915584, 96829916480, 97751865600, 98668762944, 99580608512, 100487402304,
  101389144320, 102285834560, 103177473024, 104064059712, 104945594624, 105822077760, 106693509120, 107559888704, 108421216512, 109277492544,
  110128716800, 110974889280, 111816009984, 112652078912, 113483096064, 114309061440, 115129975040, 115945836864, 116756646912, 117562405184,
  118363111680, 119158766400, 119949369344, 120734920512, 121515419904, 122290867520, 123061263360, 123826607424, 124586899712, 125342140224,
  126092328960, 126837465920, 127577551104, 128312584512, 129042566144, 129767496000, 130487374080, 131202200384, 131911974912, 132616697664,
  133316368640, 134010987840, 134700555264, 135385070912, 136064534784, 136738946880, 137408307200, 138072615744, 138731872512, 139386077504,
  140035230720, 140679332160, 141318381824, 141952379712, 142581325824, 143205220160, 143824062720, 144437853504, 145046592512, 145650279744,
  146248915200, 146842498880, 147431030784, 148014510912, 148592939264, 149166315840, 149734640640, 150297913664, 150856134912, 151409304384,
  151957422080, 152500488000, 153038502144, 153571464512, 154099375104, 154622233920, 155140040960, 155652796224, 156160499712, 156663151424,
  157160751360, 157653299520, 158140795904, 158623240512, 159100633344, 159572974400, 160040263680, 160502501184, 160959686912, 161411820864,
  161858903040, 162300933440, 162737912064, 163169838912, 163596713984, 164018537280, 164435308800, 164847028544, 165253696512, 165655312704,
  166051877120, 166443389760, 166829850624, 167211259712, 167587617024, 167958922560, 168325176320, 168686378304, 169042528512, 169393626944,
  169739673600, 170080668480, 170416611584, 170747502912, 171073342464, 171394130240, 171709866240, 172020550464, 172326182912, 172626763584,
  172922292480, 173212769600, 173498194944, 173778568512, 174053890304, 174324160320, 174589378560, 174849545024, 175104659712, 175354722624,
  175599733760, 175839693120, 176074600704, 176304456512, 176529260544, 176749012800, 176963713280, 177173361984, 177377958912, 177577504064,
  177771997440, 177961439040, 178145828864, 178325166912, 178499453184, 178668687680, 178832870400, 178992001344, 179146080512, 179295107904,
  179439083520, 179578007360, 179711879424, 179840699712, 179964468224, 180083184960, 180196849920, 180305463104, 180409024512, 180507534144,
  180600992000, 180689398080, 180772752384, 180851054912, 180924305664, 180992504640, 181055651840, 181113747264, 181166790912, 181214782784,
  181257722880, 181295611200, 181328447744, 181356232512, 181378965504, 181396646720, 181409276160, 181416853824, 181419379712, 181416853824,
  181409276160, 181396646720, 181378965504, 181356232512, 181328447744, 181295611200, 181257722880, 181214782784, 181166790912, 181113747264,
  181055651840, 180992504640, 180924305664, 180851054912, 180772752384, 180689398080, 180600992000, 180507534144, 180409024512, 180305463104,
  180196849920, 180083184960, 179964468224, 179840699712, 179711879424, 179578007360, 179439083520, 179295107904, 179146080512, 178992001344,
  178832870400, 178668687680, 178499453184, 178325166912, 178145828864, 177961439040, 177771997440, 177577504064, 177377958912, 177173361984,
  176963713280, 176749012800, 176529260544, 176304456512, 176074600704, 175839693120, 175599733760, 175354722624, 175104659712, 174849545024,
  174589378560, 174324160320, 174053890304, 173778568512, 173498194944, 173212769600, 172922292480, 172626763584, 172326182912, 172020550464,
  171709866240, 171394130240, 171073342464, 170747502912, 170416611584, 170080668480, 169739673600, 169393626944, 169042528512, 168686378304,
  168325176320, 167958922560, 167587617024, 167211259712, 166829850624, 166443389760, 166051877120, 165655312704, 165253696512, 164847028544,
  164435308800, 164018537280, 163596713984, 163169838912, 162737912064, 162300933440, 161858903040, 161411820864, 160959686912, 160502501184,
  160040263680, 159572974400, 159100633344, 158623240512, 158140795904, 157653299520, 157160751360, 156663151424, 156160499712, 155652796224,
  155140040960, 154622233920, 154099375104, 153571464512, 153038502144, 152500488000, 151957422080, 151409304384, 150856134912, 150297913664,
  149734640640, 149166315840, 148592939264, 148014510912, 147431030784, 146842498880, 146248915200, 145650279744, 145046592512, 144437853504,
  143824062720, 143205220160, 142581325824, 141952379712, 141318381824, 140679332160, 140035230720, 139386077504, 138731872512, 138072615744,
  137408307200, 136738946880, 136064534784, 135385070912, 134700555264, 134010987840, 133316368640, 132616697664, 131911974912, 131202200384,
  130487374080, 129767496000, 129042566144, 128312584512, 127577551104, 126837465920, 126092328960, 125342140224, 124586899712, 123826607424,
  123061263360, 122290867520, 121515419904, 120734920512, 119949369344, 119158766400, 118363111680, 117562405184, 116756646912, 115945836864,
  115129975040, 114309061440, 113483096064, 112652078912, 111816009984, 110974889280, 110128716800, 109277492544, 108421216512, 107559888704,
  106693509120, 105822077760, 104945594624, 104064059712, 103177473024, 102285834560, 101389144320, 100487402304, 99580608512, 98668762944,
  97751865600, 96829916480, 95902915584, 94970862912, 94033758464, 93091602240, 92144394240, 91192134464, 90234822912, 89272459584,
  88305044480, 87332577600, 86355058944, 85372488512, 84384866304, 83392192320, 82394466560, 81391689024, 80383859712, 79370978624,
  78353045760, 77330061120, 76302024704, 75268936512, 74230796544, 73187604800, 72139361280, 71086065984, 70027718912, 68964320064,
  67895869440, 66822367040, 65743812864, 64660206912, 63571549184, 62477839680, 61379078400, 60275265344, 59166400512, 58052483904,
  56933515520, 55809495360, 54680423424, 53546299712, 52407124224, 51262896960, 50113617920, 48959287104, 47799904512, 46635470144,
  45465984000, 44291446080, 43111856384, 41927214912, 40737521664, 39542776640, 38342979840, 37138131264, 35928230912, 34713278784,
  33493274880, 32268219200, 31038111744, 29802952512, 28562741504, 27317478720, 26067164160, 24811797824, 23551379712, 22285909824,
  21015388160, 19739814720, 18459189504, 17173512512, 15882783744, 14587003200, 13286170880, 11980286784, 10669350912, 9353363264,
  8032323840, 6706232640, 5375089664, 4038894912, 2697648384, 1351350080, 0]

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
[0, 193532504, 386345696, 578439581, 769814164, 960469449, 1150405441, 1339622142, 1528119554, 1715897680,
  1902956520, 2089296074, 2274916341, 2459817319, 2643999005, 2827461394, 3010204481, 3192228259, 3373532718, 3554117849,
  3733983640, 3913130076, 4091557143, 4269264825, 4446253103, 4622521960, 4798071375, 4972901329, 5147011800, 5320402768,
  5493074210, 5665026104, 5836258428, 6006771159, 6176564275, 6345637753, 6513991571, 6681625708, 6848540141, 7014734850,
  7180209814, 7344965013, 7509000428, 7672316040, 7834911831, 7996787785, 8157943885, 8318380116, 8478096465, 8637092918,
  8795369464, 8952926091, 9109762791, 9265879554, 9421276374, 9575953246, 9729910164, 9883147126, 10035664130, 10187461176,
  10338538265, 10488895399, 10638532583, 10787449822, 10935647123, 11083124495, 11229881948, 11375919494, 11521237146, 11665834918,
  11809712827, 11952870890, 12095309127, 12237027557, 12378026203, 12518305088, 12657864237, 12796703675, 12934823430, 13072223530,
  13208904004, 13344864883, 13480106198, 13614627982, 13748430269, 13881513093, 14013876489, 14145520493, 14276445143, 14406650475,
  14536136528, 14664903341, 14792950952, 14920279401, 15046888727, 15172778971, 15297950172, 15422402370, 15546135605, 15669149917,
  15791445344, 15913021926, 16033879701, 16154018708, 16273438983, 16392140562, 16510123481, 16627387773, 16743933472, 16859760609,
  16974869214, 17089259316, 17202930941, 17315884113, 17428118855, 17539635187, 17650433127, 17760512690, 17869873888, 17978516730,
  18086441222, 18193647367, 18300135164, 18405904608, 18510955689, 18615288395, 18718902708, 18821798605, 18923976058, 19025435035,
  19126175496, 19226197397, 19325500686, 19424085306, 19521951192, 19619098272, 19715526466, 19811235685, 19906225833, 20000496803,
  20094048480, 20186880737, 20278993436, 20370386429, 20461059555, 20551012639, 20640245492, 20728757910, 20816549673, 20903620543,
  20989970299, 21075598739, 21160505679, 21244690950, 21328154400, 21410895892, 21492915311, 21574212550, 21654787520, 21734640143,
  21813770358, 21892178116, 21969863382, 22046826134, 22123066362, 22198584068, 22273379265, 22347451979, 22420802246, 22493430112,
  22565335634, 22636518878, 22706979921, 22776718847, 22845735750, 22914030732, 22981603903, 23048455380, 23114585289, 23179993761,
  23244680934, 23308646953, 23371891968, 23434416136, 23496219617, 23557302577, 23617665186, 23677307618, 23736230051, 23794432667,
  23851915656, 23908679219, 23964723560, 24020048883, 24074655394, 24128543299, 24181712805, 24234164117, 24285897440, 24336912984,
  24387210957, 24436791565, 24485655011, 24533801497, 24581231220, 24627944374, 24673941151, 24719221738, 24763786318, 24807635070,
  24850768166, 24893185775, 24934888059, 24975875175, 25016147272, 25055704496, 25094546986, 25132674873, 25170088280, 25206787320,
  25242772098, 25278042708, 25312599236, 25346441756, 25379570330, 25411985010, 25443685837, 25474672838, 25504946027, 25534505405,
  25563350960, 25591482666, 25618900480, 25645604345, 25671594187, 25696869914, 25721431417, 25745278569, 25768411224, 25790829216,
  25812532360, 25833520448, 25853793251, 25873350517, 25892191971, 25910317313, 25927726217, 25944418331, 25960393276, 25975650643,
  25990189995, 26004010863, 26017112747, 26029495114, 26041157394, 26052098981, 26062319230, 26071817457, 26080592934, 26088644891,
  26095972510, 26102574926, 26108451223, 26113600429, 26118021515, 26121713393, 26124674909, 26126904840, 26128401890, 26129164685,
  26129191766, 26128481581, 26127032480, 26124842701, 26121910362, 26118233447, 26113809787, 26108637037, 26102712642, 26096038725,
  26088617454, 26080450878, 26071540882, 26061889399, 26051498325, 26040370239, 26028506360, 26015908513, 26002578489, 25988518039,
  25973728878, 25958212683, 25941971094, 25925005714, 25907318063, 25888909669, 25869782021, 25849936573, 25829374739, 25808097896,
  25786107334, 25763404355, 25739990221, 25715866157, 25691033348, 25665492891, 25639245894, 25612293426, 25584636517, 25556276157,
  25527213297, 25497448848, 25466983679, 25435818568, 25403954304, 25371391635, 25338131270, 25304173873, 25269520069, 25234171115,
  25198128784, 25161393440, 25123965519, 25085845298, 25047033009, 25007528957, 24967333283, 24926446082, 24884868134, 24842599435,
  24799639933, 24755989528, 24711648072, 24666615367, 24620891165, 24574475300, 24527367421, 24479567125, 24431073955, 24381887539,
  24332007311, 24281432650, 24230163020, 24178197684, 24125536288, 24072178120, 24018122257, 23963367714, 23907913441, 23851758324,
  23794901342, 23737341246, 23679076715, 23620106359, 23560428715, 23500042417, 23438945849, 23377137315, 23314615039, 23251377427,
  23187422671, 23122748475, 23057352873, 22991233710, 22924388562, 22856815223, 22788511040, 22719473654, 22649700152, 22579187806,
  22507933687, 22435934729, 22363187768, 22289689476, 22215436356, 22140424792, 22064651014, 21988111092, 21910800944, 21832716272,
  21753852778, 21674205774, 21593770360, 21512541419, 21430513596, 21347681284, 21264038614, 21179579426, 21094297258, 21008185319,
  20921236551, 20833443398, 20744797885, 20655291585, 20564915569, 20473660356, 20381515858, 20288471307, 20194515205, 20099635134,
  20003817687, 19907048314, 19809311119, 19710588615, 19610861361, 19510107513, 19408302160, 19305415605, 19202053402, 19098223473,
  18993912439, 18889101316, 18783798045, 18677999745, 18571797112, 18465015845, 18357736231, 18249955257, 18141669871, 18032876977,
  17923573438, 17813756071, 17703421651, 17592561002, 17481176712, 17369265413, 17256823687, 17143848067, 17030335034, 16916274825,
  16801670013, 16686516917, 16570811811, 16454550887, 16337723822, 16220333177, 16102374986, 15983845195, 15864739695, 15745054311,
  15624784799, 15503926843, 15382469130, 15260414132, 15137757311, 15014494048, 14890619643, 14766129315, 14641105970, 14515617986,
  14389484025, 14262713699, 14135286729, 14007197615, 13878456143, 13749041226, 13618947071, 13488262794, 13356887203, 13224814117,
  13092037260, 12958550194, 12824346364, 12689419093, 12553778678, 12417400956, 12280278806, 12142404912, 12003789829, 11864407876,
  11724251264, 11583330701, 11441619249, 11299166101, 11155924398, 11011865884, 10866981554, 10721262130, 10574698116, 10427300622,
  10279038737, 10129902179, 9979880408, 9828962543, 9677159896, 9524438453, 9370786357, 9216191420, 9060675384, 8904209099,
  8746727182, 8588270181, 8428811624, 8268314396, 8106804356, 7944221344, 7780600784, 7615868281, 7450045036, 7283102257,
  7115019121, 6945779718, 6775359775, 6603733815, 6430882941, 6256783518, 6081411046, 5904741801, 5726743472, 5547412023,
  5366692123, 5184551943, 5000957925, 4815874335, 4629262978, 4441084074, 4251294068, 4059847535, 3866695136, 3671795425,
  3475076538, 3276476677, 3075928813, 2873359424, 2668687821, 2461825579, 2252674136, 2041127932, 1827055872, 1610316991,
  1390749187, 1168162874, 942335531, 712995498, 479810997, 242361561, 0]

private def eVec130 : List Nat :=
[0, 8502775, 16979278, 25429279, 33852554, 42248877, 50618025, 58959777, 67273914, 75560218,
  83818472, 92048460, 100249971, 108422793, 116566716, 124681530, 132767031, 140823013, 148849271, 156845606,
  164811816, 172747703, 180653071, 188527723, 196371468, 204184112, 211965465, 219715340, 227433549, 235119908,
  242774233, 250396342, 257986057, 265543198, 273067590, 280559058, 288017429, 295442533, 302834199, 310192261,
  317516553, 324806911, 332063173, 339285178, 346472769, 353625788, 360744080, 367827493, 374875875, 381889076,
  388866950, 395809349, 402716131, 409587152, 416422273, 423221354, 429984259, 436710853, 443401002, 450054576,
  456671444, 463251479, 469794555, 476300547, 482769333, 489200793, 495594807, 501951259, 508270034, 514551017,
  520794097, 526999164, 533166111, 539294830, 545385217, 551437169, 557450586, 563425366, 569361414, 575258633,
  581116928, 586936209, 592716382, 598457361, 604159057, 609821384, 615444260, 621027601, 626571328, 632075361,
  637539623, 642964038, 648348534, 653693037, 658997477, 664261786, 669485896, 674669740, 679813257, 684916382,
  689979055, 695001217, 699982810, 704923778, 709824067, 714683624, 719502397, 724280336, 729017394, 733713524,
  738368680, 742982819, 747555898, 752087877, 756578716, 761028379, 765436828, 769804028, 774129948, 778414554,
  782657816, 786859705, 791020194, 795139256, 799216867, 803253003, 807247643, 811200765, 815112350, 818982381,
  822810841, 826597715, 830342989, 834046650, 837708687, 841329090, 844907851, 848444962, 851940418, 855394212,
  858806343, 862176807, 865505603, 868792732, 872038195, 875241995, 878404135, 881524620, 884603458, 887640654,
  890636219, 893590164, 896502505, 899373257, 902202440, 904990074, 907736182, 910440790, 913103925, 915725616,
  918305894, 920844792, 923342347, 925798594, 928213573, 930587325, 932919892, 935211319, 937461651, 939670938,
  941839227, 943966572, 946053024, 948098638, 950103470, 952067578, 953991020, 955873858, 957716154, 959517971,
  961279375, 963000431, 964681208, 966321774, 967922200, 969482557, 971002920, 972483361, 973923957, 975324784,
  976685920, 978007444, 979289436, 980531977, 981735150, 982899038, 984023726, 985109299, 986155843, 987163446,
  988132197, 989062184, 989953498, 990806231, 991620474, 992396320, 993133864, 993833199, 994494422, 995117628,
  995702914, 996250379, 996760120, 997232237, 997666830, 998064000, 998423847, 998746474, 999031984, 999280479,
  999492063, 999666841, 999804918, 999906399, 999971391, 1000000000, 999992333, 999948498, 999868603, 999752757,
  999601068, 999413647, 999190603, 998932046, 998638088, 998308840, 997944413, 997544919, 997110471, 996641181,
  996137162, 995598528, 995025392, 994417868, 993776070, 993100113, 992390112, 991646181, 990868436, 990056992,
  989211966, 988333473, 987421628, 986476549, 985498353, 984487155, 983443072, 982366222, 981256722, 980114689,
  978940240, 977733494, 976494567, 975223577, 973920643, 972585882, 971219412, 969821351, 968391818, 966930930,
  965438806, 963915564, 962361322, 960776199, 959160314, 957513783, 955836726, 954129261, 952391506, 950623695,
  948826058, 946998825, 945142224, 943256480, 941341818, 939398460, 937426627, 935426538, 933398410, 931342459,
  929258899, 927147942, 925009800, 922844680, 920652792, 918434340, 916189529, 913918561, 911621639, 909298961,
  906950726, 904577130, 902178369, 899754636, 897306122, 894833020, 892335517, 889813801, 887268060, 884698477,
  882105236, 879488519, 876848507, 874185378, 871499311, 868790482, 866059066, 863305236, 860529166, 857731027,
  854910987, 852069217, 849205881, 846321148, 843415181, 840488143, 837540197, 834571503, 831582221, 828572510,
  825542527, 822492427, 819422365, 816332495, 813222969, 810093939, 806945554, 803777963, 800591314, 797385755,
  794161429, 790918481, 787657056, 784377294, 781079337, 777763325, 774429396, 771077690, 767708341, 764321487,
  760917261, 757495798, 754057229, 750601687, 747129302, 743640204, 740134520, 736612380, 733073909, 729519233,
  725948476, 722361763, 718759216, 715140957, 711507106, 707857784, 704193110, 700513202, 696818176, 693108150,
  689383238, 685643556, 681889216, 678120332, 674337015, 670539376, 666727526, 662901574, 659061628, 655207797,
  651340186, 647458902, 643564050, 639655734, 635734058, 631799125, 627851037, 623889894, 619915798, 615928848,
  611929142, 607916779, 603891857, 599854472, 595804719, 591742694, 587668492, 583582205, 579483928, 575373752,
  571251768, 567118068, 562972741, 558815878, 554647566, 550467895, 546276950, 542074820, 537872690, 533670560,
  529468430, 525266300, 521064170, 516862040, 512659910, 508457780, 504255650, 500053520, 495851390, 491649260,
  487447130, 483245000, 479042870, 474840740, 470638610, 466436480, 462234350, 458032220, 453830090, 449627960,
  445425830, 441223700, 437021570, 432819440, 428617310, 424415180, 420213050, 416010920, 411808790, 407606660,
  403404530, 399202400, 395000270, 390798140, 386596010, 382393880, 378191750, 373989620, 369787490, 365585360,
  361383230, 357181100, 352978970, 348776840, 344574710, 340372580, 336170450, 331968320, 327766190, 323564060,
  319361930, 315159800, 310957670, 306755540, 302553410, 298351280, 294149150, 289947020, 285744890, 281542760,
  277340630, 273138500, 268936370, 264734240, 260532110, 256329980, 252127850, 247925720, 243723590, 239521460,
  235319330, 231117200, 226915070, 222712940, 218510810, 214308680, 210106550, 205904419, 201702288, 197500157,
  193298026, 189095895, 184893764, 180691633, 176489502, 172287371, 168085240, 163883109, 159680978, 155478847,
  151276716, 147074585, 142872454, 138670323, 134468192, 130266061, 126063930, 121861799, 117659668, 113457537,
  109255406, 105053275, 100851144, 96649013, 92446882, 88244751, 84042620, 79840489, 75638358, 71436227,
  67234096, 63031965, 58829834, 54627703, 50425572, 46223441, 42021310, 37819179, 33617048, 29414917,
  25212786, 21010655, 16808524, 12606393, 8404262, 4202131, 0]

private def u130 : List Nat :=
[0, 193532505, 386345697, 578439582, 769814165, 960469450, 1150405442, 1339622143, 1528119556, 1715897682,
  1902956522, 2089296076, 2274916343, 2459817321, 2643999007, 2827461396, 3010204483, 3192228262, 3373532721, 3554117852,
  3733983643, 3913130079, 4091557146, 4269264828, 4446253106, 4622521964, 4798071379, 4972901333, 5147011804, 5320402772,
  5493074214, 5665026108, 5836258432, 6006771163, 6176564280, 6345637758, 6513991576, 6681625713, 6848540146, 7014734855,
  7180209819, 7344965018, 7509000433, 7672316046, 7834911837, 7996787791, 8157943891, 8318380122, 8478096471, 8637092924,
  8795369470, 8952926097, 9109762798, 9265879561, 9421276381, 9575953253, 9729910171, 9883147133, 10035664137, 10187461183,
  10338538272, 10488895406, 10638532591, 10787449830, 10935647131, 11083124503, 11229881956, 11375919502, 11521237154, 11665834926,
  11809712835, 11952870898, 12095309135, 12237027566, 12378026212, 12518305097, 12657864246, 12796703684, 12934823439, 13072223539,
  13208904013, 13344864892, 13480106207, 13614627991, 13748430279, 13881513103, 14013876499, 14145520503, 14276445153, 14406650485,
  14536136538, 14664903351, 14792950962, 14920279411, 15046888737, 15172778981, 15297950183, 15422402381, 15546135616, 15669149928,
  15791445355, 15913021937, 16033879712, 16154018719, 16273438994, 16392140573, 16510123492, 16627387784, 16743933483, 16859760621,
  16974869226, 17089259328, 17202930953, 17315884125, 17428118867, 17539635199, 17650433139, 17760512702, 17869873900, 17978516742,
  18086441234, 18193647379, 18300135176, 18405904620, 18510955701, 18615288408, 18718902721, 18821798618, 18923976071, 19025435048,
  19126175509, 19226197410, 19325500699, 19424085319, 19521951205, 19619098285, 19715526479, 19811235698, 19906225846, 20000496816,
  20094048493, 20186880750, 20278993449, 20370386443, 20461059569, 20551012653, 20640245506, 20728757924, 20816549687, 20903620557,
  20989970313, 21075598753, 21160505693, 21244690964, 21328154414, 21410895906, 21492915325, 21574212564, 21654787534, 21734640157,
  21813770372, 21892178130, 21969863396, 22046826148, 22123066376, 22198584082, 22273379279, 22347451994, 22420802261, 22493430127,
  22565335649, 22636518893, 22706979936, 22776718862, 22845735765, 22914030747, 22981603918, 23048455395, 23114585304, 23179993776,
  23244680949, 23308646968, 23371891983, 23434416151, 23496219632, 23557302592, 23617665201, 23677307633, 23736230066, 23794432682,
  23851915671, 23908679234, 23964723575, 24020048898, 24074655409, 24128543314, 24181712820, 24234164132, 24285897455, 24336912999,
  24387210972, 24436791580, 24485655026, 24533801512, 24581231235, 24627944389, 24673941166, 24719221753, 24763786333, 24807635085,
  24850768181, 24893185790, 24934888074, 24975875190, 25016147287, 25055704511, 25094547001, 25132674888, 25170088295, 25206787335,
  25242772113, 25278042723, 25312599251, 25346441771, 25379570345, 25411985025, 25443685852, 25474672853, 25504946042, 25534505420,
  25563350975, 25591482681, 25618900495, 25645604360, 25671594202, 25696869929, 25721431432, 25745278584, 25768411239, 25790829231,
  25812532375, 25833520463, 25853793266, 25873350532, 25892191986, 25910317328, 25927726232, 25944418346, 25960393291, 25975650658,
  25990190010, 26004010878, 26017112762, 26029495129, 26041157409, 26052098996, 26062319245, 26071817472, 26080592949, 26088644906,
  26095972525, 26102574941, 26108451238, 26113600444, 26118021530, 26121713408, 26124674924, 26126904855, 26128401905, 26129164700,
  26129191781, 26128481596, 26127032495, 26124842716, 26121910377, 26118233462, 26113809802, 26108637052, 26102712657, 26096038740,
  26088617469, 26080450893, 26071540897, 26061889414, 26051498340, 26040370254, 26028506375, 26015908528, 26002578504, 25988518053,
  25973728892, 25958212697, 25941971108, 25925005728, 25907318077, 25888909683, 25869782035, 25849936587, 25829374753, 25808097910,
  25786107348, 25763404369, 25739990235, 25715866171, 25691033362, 25665492905, 25639245908, 25612293440, 25584636531, 25556276171,
  25527213311, 25497448862, 25466983693, 25435818582, 25403954318, 25371391649, 25338131283, 25304173886, 25269520082, 25234171128,
  25198128797, 25161393453, 25123965532, 25085845311, 25047033022, 25007528970, 24967333296, 24926446095, 24884868147, 24842599448,
  24799639946, 24755989541, 24711648085, 24666615380, 24620891178, 24574475313, 24527367434, 24479567138, 24431073968, 24381887551,
  24332007323, 24281432662, 24230163032, 24178197696, 24125536300, 24072178132, 24018122269, 23963367726, 23907913453, 23851758336,
  23794901354, 23737341258, 23679076727, 23620106371, 23560428727, 23500042429, 23438945861, 23377137327, 23314615050, 23251377438,
  23187422682, 23122748486, 23057352884, 22991233721, 22924388573, 22856815234, 22788511051, 22719473665, 22649700163, 22579187817,
  22507933698, 22435934740, 22363187779, 22289689487, 22215436367, 22140424803, 22064651025, 21988111102, 21910800954, 21832716282,
  21753852788, 21674205784, 21593770370, 21512541429, 21430513606, 21347681294, 21264038624, 21179579436, 21094297268, 21008185329,
  20921236561, 20833443408, 20744797895, 20655291594, 20564915578, 20473660365, 20381515867, 20288471316, 20194515214, 20099635143,
  20003817696, 19907048323, 19809311128, 19710588624, 19610861370, 19510107522, 19408302169, 19305415614, 19202053411, 19098223482,
  18993912447, 18889101324, 18783798053, 18677999753, 18571797120, 18465015853, 18357736239, 18249955265, 18141669879, 18032876985,
  17923573446, 17813756079, 17703421659, 17592561010, 17481176720, 17369265420, 17256823694, 17143848074, 17030335041, 16916274832,
  16801670020, 16686516924, 16570811818, 16454550894, 16337723829, 16220333184, 16102374993, 15983845202, 15864739702, 15745054318,
  15624784806, 15503926849, 15382469136, 15260414138, 15137757317, 15014494054, 14890619649, 14766129321, 14641105976, 14515617992,
  14389484031, 14262713705, 14135286735, 14007197621, 13878456149, 13749041232, 13618947077, 13488262799, 13356887208, 13224814122,
  13092037265, 12958550199, 12824346369, 12689419098, 12553778683, 12417400961, 12280278811, 12142404917, 12003789834, 11864407881,
  11724251269, 11583330706, 11441619254, 11299166105, 11155924402, 11011865888, 10866981558, 10721262134, 10574698120, 10427300626,
  10279038741, 10129902183, 9979880412, 9828962547, 9677159900, 9524438457, 9370786361, 9216191424, 9060675388, 8904209102,
  8746727185, 8588270184, 8428811627, 8268314399, 8106804359, 7944221347, 7780600787, 7615868284, 7450045039, 7283102260,
  7115019124, 6945779721, 6775359778, 6603733818, 6430882944, 6256783520, 6081411048, 5904741803, 5726743474, 5547412025,
  5366692125, 5184551945, 5000957927, 4815874337, 4629262980, 4441084076, 4251294070, 4059847537, 3866695138, 3671795427,
  3475076540, 3276476678, 3075928814, 2873359425, 2668687822, 2461825580, 2252674137, 2041127933, 1827055873, 1610316992,
  1390749188, 1168162875, 942335532, 712995499, 479810998, 242361562, 0]

private def c170_out : List Nat :=
[0, 167444504, 334268077, 500470560, 666051792, 831011612, 995349855, 1159066356, 1322160947, 1484633458,
  1646483716, 1807711546, 1968316770, 2128299207, 2287658674, 2446394984, 2604507945, 2761997364, 2918863042, 3075104777,
  3230722362, 3385715585, 3540084230, 3693828074, 3846946889, 3999440441, 4151308490, 4302550787, 4453167077, 4603157095,
  4752520589, 4901257317, 5049367051, 5196849576, 5343704688, 5489932193, 5635531907, 5780503656, 5924847276, 6068562613,
  6211649521, 6354107865, 6495937518, 6637138362, 6777710287, 6917653193, 7056966988, 7195651587, 7333706914, 7471132901,
  7607929488, 7744096621, 7879634254, 8014542348, 8148820872, 8282469803, 8415489124, 8547878824, 8679638900, 8810769353,
  8941270193, 9071141433, 9200383093, 9328995199, 9456977781, 9584330875, 9711054523, 9837148772, 9962613672, 10087449280,
  10211655656, 10335232865, 10458180977, 10580500066, 10702190209, 10823251487, 10943683987, 11063487799, 11182663014, 11301209727,
  11419128037, 11536418045, 11653079856, 11769113577, 11884519317, 11999297188, 12113447305, 12226969783, 12339864741, 12452132299,
  12563772578, 12674785702, 12785171795, 12894930983, 13004063393, 13112569152, 13220448389, 13327701233, 13434327814, 13540328262,
  13645702706, 13750451277, 13854574105, 13958071319, 14060943049, 14163189424, 14264810571, 14365806617, 14466177689, 14565923911,
  14665045410, 14763542316, 14861414758, 14958662862, 15055286751, 15151286547, 15246662368, 15341414330, 15435542544, 15529047123,
  15621928175, 15714185805, 15805820112, 15896831193, 15987219140, 16076984040, 16166125976, 16254645027, 16342541265, 16429814758,
  16516465569, 16602493754, 16687899365, 16772682448, 16856843041, 16940381179, 17023296890, 17105590196, 17187261110, 17268309640,
  17348735783, 17428539531, 17507720867, 17586279766, 17664216193, 17741530104, 17818221448, 17894290163, 17969736177, 18044559408,
  18118759765, 18192337147, 18265291439, 18337622516, 18409330242, 18480414467, 18550875031, 18620711758, 18689924462, 18758512940,
  18826476977, 18893816342, 18960530790, 19026620060, 19092083875, 19156921941, 19221133946, 19284719561, 19347678438, 19410010209,
  19471714488, 19532790868, 19593238920, 19653058192, 19712248211, 19770808478, 19828738469, 19886037633, 19942705393, 19998741142,
  20054144244, 20108914030, 20163049799, 20216550815, 20269416305, 20321645457, 20373237418, 20424191290, 20474506129, 20524180941,
  20573214679, 20621606237, 20669354446, 20716458070, 20762915795, 20808726224, 20853887866, 20898399120, 20942258255, 20985466825,
  21028026366, 21069938756, 21111206023, 21151829627, 21191811010, 21231151568, 21269852703, 21307915800, 21345342223, 21382133317,
  21418290382, 21453814726, 21488707636, 21522970380, 21556604208, 21589610324, 21621989885, 21653744082, 21684874143, 21715381166,
  21745266203, 21774530396, 21803174841, 21831200643, 21858609026, 21885400997, 21911577517, 21937139553, 21962088112, 21986424123,
  22010148495, 22033262118, 22055765860, 22077660571, 22098947111, 22119626319, 22139698983, 22159165873, 22178027767, 22196285425,
  22213939647, 22230991152, 22247440540, 22263288457, 22278535527, 22293182904, 22307230709, 22320679536, 22333529957, 22345782523,
  22357437763, 22368496185, 22378958275, 22388824497, 22398095258, 22406770979, 22414852057, 22422338868, 22429231765, 22435531078,
  22441237077, 22446350047, 22450870249, 22454797920, 22458133273, 22460876460, 22463027647, 22464586974, 22465554559, 22465930493,
  22465714843, 22464907651, 22463508932, 22461518634, 22458936722, 22455763133, 22451997777, 22447640537, 22442691269, 22437150318,
  22431018428, 22424295272, 22416980582, 22409073972, 22400575026, 22391483388, 22381798579, 22371520091, 22360647941, 22349181551,
  22337120311, 22324463577, 22311210671, 22297360880, 22282913456, 22267867716, 22252222839, 22235977967, 22219132204, 22201684720,
  22183634541, 22164980651, 22145722104, 22125857800, 22105386936, 22084308437, 22062621069, 22040323551, 22017414556, 21993892709,
  21969756707, 21945005074, 21919636282, 21893648749, 21867040839, 21839810992, 21811957457, 21783478423, 21754372018, 21724636510,
  21694270004, 21663270232, 21631635178, 21599362682, 21566450378, 21532896065, 21498697203, 21463851474, 21428356136, 21392208587,
  21355406072, 21317945729, 21279824618, 21241039675, 21201587704, 21161465415, 21120669398, 21079196120, 21037041929, 20994203003,
  20950675519, 20906455350, 20861538207, 20815919628, 20769594966, 20722559376, 20674807808, 20626334985, 20577135392, 20527203257,
  20476532596, 20425117038, 20372949884, 20320024080, 20266332179, 20211866302, 20156618094, 20100578669, 20043738569, 19986087617,
  19927614865, 19868308469, 19808155536, 19747141930, 19685251987, 19622468163, 19558770503, 19494134981, 19429111658, 19363698794,
  19297956228, 19231911206, 19165469307, 19098628728, 19031383380, 18963735688, 18895683793, 18827225815, 18758359853, 18689079600,
  18619387507, 18549281613, 18478759937, 18407820477, 18336456687, 18264661938, 18192443272, 18119807816, 18046734959, 17973217842,
  17899273012, 17824893578, 17750082079, 17674860205, 17599192179, 17523070858, 17446498734, 17369483234, 17292012153, 17214083062,
  17135693491, 17056840963, 16977522958, 16897742031, 16817495633, 16736776010, 16655580506, 16573911708, 16491766929, 16409154088,
  16326059804, 16242465089, 16158377883, 16073795301, 15988808037, 15903241787, 15817176834, 15730610164, 15643538720, 15555959404,
  15467869076, 15379264550, 15290142596, 15200494037, 15110321456, 15019621482, 14928390694, 14836625622, 14744322742, 14651472289,
  14558076831, 14464132683, 14369636116, 14274583317, 14178963961, 14082780603, 13986029274, 13888705915, 13790806413, 13692326588,
  13593262192, 13493608905, 13393355408, 13292504169, 13191050645, 13088990212, 12986318165, 12883029717, 12779207770, 12674920695,
  12569987149, 12464416738, 12358189178, 12251298962, 12143755871, 12035538811, 11926641982, 11817154494, 11706975147, 11596097755,
  11484516033, 11372223537, 11259213704, 11145479849, 11031032261, 10915846770, 10799916246, 10683233364, 10565808669, 10447616473,
  10328648976, 10208916877, 10088393228, 9967127211, 9845071957, 9722199199, 9598499921, 9473964833, 9348584426, 9222369798,
  9095290025, 8967334812, 8838493604, 8708755507, 8578131817, 8446588504, 8314113696, 8180695188, 8046354703, 7911063074,
  7774754899, 7637470706, 7499184001, 7359857648, 7219517484, 7078103325, 6935650570, 6792084797, 6647427180, 6501648898,
  6354729098, 6206651838, 6057392810, 5906926500, 5755233974, 5602291556, 5448074703, 5292559644, 5135714020, 4977533741,
  4817963419, 4656971164, 4494523352, 4330584177, 4165115367, 3998077057, 3829425599, 3659115465, 3487097203, 3313329241,
  3137739575, 2960266249, 2780842055, 2599393267, 2415838959, 2230090430, 2042048794, 1851608099, 1658636773, 1462993255,
  1264514674, 1063010422, 858256545, 649979234, 437843130, 221420603, 0]

private def c171_out : List Nat :=
[0, 161109329, 321623081, 481541213, 640863681, 799590437, 957721430, 1115256604, 1272195901, 1428539259,
  1584286611, 1739437886, 1893993010, 2047951903, 2201314480, 2354080653, 2506250326, 2657823400, 2808799768, 2959179319,
  3108961934, 3258147488, 3406735849, 3554726876, 3702120421, 3848916328, 3995114430, 4140714569, 4285716598, 4430120377,
  4573925778, 4717132684, 4859740986, 5001750584, 5143161385, 5283973304, 5424186264, 5563800195, 5702815035, 5841230729,
  5979047228, 6116264490, 6252882481, 6388901173, 6524320544, 6659140579, 6793361267, 6926982606, 7060004598, 7192427251,
  7324250578, 7455474598, 7586099336, 7716124822, 7845551092, 7974378185, 8102606146, 8230235025, 8357264876, 8483695756,
  8609527728, 8734760857, 8859395214, 8983430872, 9106867908, 9229706403, 9351946441, 9473588109, 9594631497, 9715076699,
  9834923812, 9954172935, 10072824170, 10190877620, 10308333394, 10425191600, 10541452349, 10657115754, 10772181929, 10886650990,
  11000523055, 11113798243, 11226476675, 11338558472, 11450043756, 11560932651, 11671225282, 11780921773, 11890022250, 11998526839,
  12106435665, 12213748855, 12320466535, 12426588831, 12532115868, 12637047772, 12741384667, 12845126677, 12948273925, 13050826533,
  13152784623, 13254148314, 13354917725, 13455092972, 13554674170, 13653661433, 13752054873, 13849854598, 13947060719, 14043673349,
  14139692598, 14235118574, 14329951380, 14424191117, 14517837882, 14610891768, 14703352864, 14795221258, 14886497035, 14977180273,
  15067271047, 15156769426, 15245675475, 15333989253, 15421710814, 15508840207, 15595377475, 15681322655, 15766675778, 15851436869,
  15935605947, 16019183024, 16102168106, 16184561193, 16266362278, 16347571347, 16428188377, 16508213339, 16587646194, 16666486896,
  16744735390, 16822391612, 16899455488, 16975926936, 17051805863, 17127092167, 17201785736, 17275886447, 17349394166, 17422308750,
  17494630042, 17566357874, 17637492066, 17708032426, 17777978748, 17847330813, 17916088390, 17984251231, 18051819076, 18118791649,
  18185168658, 18250949796, 18316134740, 18380723149, 18444714665, 18508108911, 18570905492, 18633103994, 18694703981, 18755704999,
  18816106572, 18875908200, 18935109360, 18993709505, 19051708063, 19109104436, 19165897996, 19222088089, 19277674029, 19332655100,
  19387030552, 19440799600, 19493961423, 19546515160, 19598459909, 19649794726, 19700518618, 19750630544, 19800129408, 19849014059,
  19897283281, 19944935791, 19991970230, 20038385157, 20084179035, 20129350222, 20173896943, 20217820593, 20261122547, 20303804163,
  20345867141, 20387313329, 20428144014, 20468360464, 20507963904, 20546955565, 20585336662, 20623108390, 20660271927, 20696828407,
  20732778971, 20768124743, 20802866829, 20837006315, 20870544244, 20903481614, 20935819457, 20967558843, 20998700713, 21029245963,
  21059195581, 21088550509, 21117311698, 21145480220, 21173056932, 21200042644, 21226438176, 21252244386, 21277462057, 21302091951,
  21326134814, 21349591370, 21372462327, 21394748401, 21416450292, 21437568648, 21458104098, 21478057284, 21497428827, 21516219391,
  21534429558, 21552059796, 21569110617, 21585582512, 21601476499, 21616792573, 21631531197, 21645692813, 21659277844, 21672286692,
  21684719738, 21696577342, 21707859844, 21718567527, 21728700688, 21738259603, 21747244525, 21755655687, 21763493300, 21770757515,
  21777448498, 21783566393, 21789111320, 21794083378, 21798482603, 21802309047, 21805562738, 21808243680, 21810351854, 21811887215,
  21812849695, 21813239200, 21813055570, 21812298662, 21810968306, 21809064306, 21806586441, 21803534461, 21799908605, 21795709508,
  21790936742, 21785589937, 21779668607, 21773172237, 21766100372, 21758452436, 21750227822, 21741426449, 21732047643, 21722090699,
  21711554880, 21700439414, 21688743495, 21676466285, 21663607008, 21650164753, 21636138573, 21621527483, 21606330565, 21590546756,
  21574174955, 21557214129, 21539663094, 21521520960, 21502786568, 21483458601, 21463535696, 21443016446, 21421899394, 21400183157,
  21377866180, 21354946857, 21331423529, 21307294483, 21282558083, 21257212502, 21231255856, 21204686199, 21177501724, 21149700465,
  21121280084, 21092238494, 21062573464, 21032282561, 21001363517, 20969813724, 20937630797, 20904811929, 20871354454, 20837255554,
  20802512304, 20767121703, 20731080626, 20694385817, 20657033928, 20619021492, 20580344919, 20541000501, 20500984363, 20460292628,
  20418921118, 20376865492, 20334121240, 20290683667, 20246547882, 20201708790, 20156161070, 20109899167, 20062917267, 20015209350,
  19966769007, 19917589507, 19867663763, 19816984300, 19765543212, 19713332122, 19660342122, 19606563738, 19551986782, 19496600296,
  19440392435, 19383350309, 19325459793, 19266705243, 19207069146, 19146531591, 19085068620, 19023219580, 18960982739, 18898356357,
  18835400273, 18772141733, 18708486316, 18644432218, 18579973352, 18515112142, 18449846729, 18384175232, 18318095752, 18251601981,
  18184696370, 18117376958, 18049641764, 17981488785, 17912911477, 17843903210, 17774471026, 17704622052, 17634335677, 17563605042,
  17492446694, 17420853742, 17348828725, 17276393332, 17203511788, 17130176949, 17056391307, 16982162289, 16907477690, 16832335080,
  16756731991, 16680665945, 16604134422, 16527139977, 16449680060, 16371746918, 16293337895, 16214455579, 16135097281, 16055270922,
  15974963119, 15894154886, 15812854161, 15731058061, 15648857279, 15566077511, 15482799040, 15399018851, 15314733889, 15229941055,
  15144637208, 15058819163, 14972483691, 14885621613, 14798235514, 14710322022, 14621877716, 14532899125, 14443382727, 14353318755,
  14262709779, 14171552113, 14079842028, 13987575711, 13894742837, 13801345961, 13707381114, 13612844236, 13517731215, 13422037872,
  13325759958, 13228893153, 13131426138, 13033361381, 12934694339, 12835420388, 12735534823, 12635032857, 12533997391, 12432496798,
  12330349733, 12227565804, 12124124725, 12020020990, 11915264380, 11809833801, 11703723453, 11597022446, 11489629581, 11381538670,
  11272743430, 11163237416, 11053014065, 10942066692, 10830405586, 10718006577, 10604862534, 10490966133, 10376327920, 10260922206,
  10144741191, 10027795574, 9910058406, 9791578871, 9672310099, 9552223823, 9431311026, 9309562419, 9186968494, 9063540348,
  8939247057, 8814078326, 8688023600, 8561071985, 8433234776, 8304477945, 8174789619, 8044157592, 7912603589, 7780098441,
  7646576747, 7512079035, 7376578812, 7240038941, 7102485259, 6963857582, 6824191309, 6683412018, 6541540883, 6398549083,
  6254415764, 6109124985, 5962652438, 5814972610, 5666066565, 5515910628, 5364480257, 5211751680, 5057692537, 4902298739,
  4745514899, 4587309126, 4427647795, 4266495102, 4103812773, 3939560944, 3773695967, 3606172314, 3436940534, 3265959054,
  3093155870, 2918469026, 2741831314, 2563169008, 2382401182, 2199439135, 2014183980, 1826529766, 1636344922, 1443487885,
  1247795785, 1049078014, 847110619, 641619790, 432270167, 218634122, 0]

private def c172_m0 : List Nat :=
[0, 159933067, 319275117, 478026110, 636186002, 793754745, 950732288, 1107118576, 1262913548, 1418117141,
  1572729285, 1726749907, 1880178928, 2033016264, 2185261825, 2336915516, 2487977235, 2638446874, 2788324319, 2937609447,
  3086302129, 3234402226, 3381909593, 3528824073, 3675145519, 3820873792, 3966008763, 4110550311, 4254498324, 4397852702,
  4540613353, 4682780192, 4824353143, 4965332135, 5105717106, 5245508000, 5384704769, 5523307371, 5661315770, 5798729938,
  5935549853, 6071775498, 6207406863, 6342443943, 6476886740, 6610735260, 6743989516, 6876649526, 7008715312, 7140186902,
  7271064329, 7401347632, 7531036855, 7660132045, 7788633254, 7916540539, 8043853960, 8170573581, 8296699471, 8422231701,
  8547170347, 8671515487, 8795267204, 8918425583, 9040990712, 9162962683, 9284341590, 9405127530, 9525320603, 9644920911,
  9763928559, 9882343653, 10000166304, 10117396622, 10234034721, 10350080714, 10465534717, 10580396847, 10694667224, 10808345967,
  10921433197, 11033929036, 11145833606, 11257147032, 11367869437, 11478000945, 11587541682, 11696491773, 11804851342, 11912620515,
  12019799416, 12126388170, 12232386900, 12337795730, 12442614783, 12546844180, 12650484042, 12753534489, 12855995639, 12957867610,
  13059150517, 13159844474, 13259949592, 13359465982, 13458393752, 13556733008, 13654483856, 13751646406, 13848220764, 13944207033,
  14039605314, 14134415702, 14228638290, 14322273166, 14415320416, 14507780123, 14599652366, 14690937220, 14781634754, 14871745033,
  14961268116, 15050204058, 15138552907, 15226314708, 15313489498, 15400077309, 15486078167, 15571492091, 15656319095, 15740559186,
  15824212364, 15907278623, 15989757952, 16071650330, 16152955731, 16233674118, 16313805448, 16393349668, 16472306718, 16550676528,
  16628459020, 16705654105, 16782261685, 16858281652, 16933713889, 17008558267, 17082814647, 17156482880, 17229562805, 17302054248,
  17373957024, 17445270934, 17515995769, 17586131304, 17655677302, 17724633512, 17792999667, 17860775487, 17927960676, 17994554922,
  18060557897, 18125969256, 18190788636, 18255015656, 18318649918, 18381691002, 18444138470, 18505991864, 18567250703, 18627914485,
  18687982684, 18747454750, 18806330108, 18864608156, 18922288266, 18979369780, 19035852012, 19091734243, 19147015722, 19201695663,
  19255773244, 19309247605, 19362117843, 19414383014, 19466042127, 19517094142, 19567537965, 19617372447, 19666596375, 19715208470,
  19763207378, 19810591663, 19857359794, 19903510136, 19949040923, 19993953523, 20038249286, 20081929543, 20124995608, 20167449135,
  20209291926, 20250525225, 20291150258, 20331168208, 20370580265, 20409387602, 20447591374, 20485192717, 20522192726, 20558592502,
  20594393129, 20629595674, 20664201184, 20698210664, 20731625073, 20764445406, 20796672694, 20828307843, 20859351711, 20889805250,
  20919669365, 20948944971, 20977633104, 21005734585, 21033250190, 21060180704, 21086526951, 21112289679, 21137469618, 21162067479,
  21186083954, 21209519717, 21232375454, 21254651830, 21276349462, 21297468948, 21318010898, 21337975902, 21357364594, 21376177525,
  21394415133, 21412077899, 21429166286, 21445681280, 21461622848, 21476991425, 21491787426, 21506011244, 21519663254, 21532743809,
  21545253242, 21557191865, 21568559935, 21579357722, 21589585476, 21599243425, 21608331776, 21616850713, 21624800363, 21632180868,
  21638992346, 21645234894, 21650908586, 21656013435, 21660549469, 21664516693, 21667915089, 21670744614, 21673005201, 21674696759,
  21675819173, 21676372263, 21676355863, 21675769782, 21674613804, 21672887687, 21670591161, 21667724441, 21664288138, 21660281805,
  21655705054, 21650557380, 21644838250, 21638547190, 21631683607, 21624246878, 21616236901, 21607652986, 21598494412, 21588760424,
  21578450236, 21567563027, 21556097943, 21544054194, 21531430854, 21518226961, 21504441516, 21490073587, 21475122099, 21459585937,
  21443464055, 21426755256, 21409458636, 21391573025, 21373097093, 21354029468, 21334368730, 21314113413, 21293262124, 21271813298,
  21249765319, 21227116519, 21203865177, 21180009647, 21155548096, 21130478631, 21104799300, 21078508288, 21051603622, 21024082959,
  20995944206, 20967185128, 20937803287, 20907796410, 20877161886, 20845897327, 20813999924, 20781467008, 20748295759, 20714483252,
  20680026485, 20644922333, 20609167541, 20572758763, 20535692534, 20497965267, 20459573257, 20420512633, 20380779523, 20340369756,
  20299278998, 20257502746, 20215036314, 20171874822, 20128013187, 20083446100, 20038168019, 19992173146, 19945455477, 19898008622,
  19849825869, 19800900155, 19751224028, 19700789610, 19649588552, 19597611979, 19544850453, 19491293824, 19436931178, 19381750719,
  19325739611, 19268883789, 19211167680, 19152573850, 19093082482, 19032669735, 18971872623, 18910689442, 18849118460, 18787157937,
  18724867712, 18662275031, 18599285472, 18535897233, 18472104226, 18407908875, 18343309321, 18278303683, 18212890062, 18147062149,
  18080822396, 18014168843, 17947099507, 17879612387, 17811700938, 17743358529, 17674592204, 17605409089, 17535788573, 17465723797,
  17395231308, 17324304215, 17252945056, 17181175522, 17108959837, 17036290857, 16963171074, 16889607915, 16815589175, 16741112424,
  16666175194, 16590775007, 16514909343, 16438580756, 16361786698, 16284519415, 16206776251, 16128559794, 16049867355, 15970706855,
  15891064911, 15810922537, 15730287671, 15649157430, 15567622506, 15485508596, 15402895984, 15319781654, 15236162551, 15152035576,
  15067397588, 14982245402, 14896575789, 14810379570, 14723659330, 14636411696, 14548633249, 14460320517, 14371469978, 14282071865,
  14192128747, 14101636939, 14010592712, 13918992254, 13826825238, 13734094220, 13640795232, 13546924213, 13452477051, 13357449567,
  13261837512, 13165636566, 13068835409, 12971436511, 12873435328, 12774827236, 12675607530, 12575771423, 12475401816, 12374567082,
  12273085876, 12170967806, 12068192586, 11964754710, 11860663959, 11755899239, 11650454750, 11544419602, 11437692596, 11330267544,
  11222138163, 11113298008, 11003740516, 10893459001, 10782463754, 10670730603, 10558252419, 10445021877, 10331049523, 10216309668,
  10100794512, 9984514753, 9867443444, 9749629768, 9631026854, 9511606437, 9391359499, 9270276751, 9148348685, 9025586398,
  8901958965, 8777456093, 8652067226, 8525781469, 8398610119, 8270519146, 8141496678, 8011530510, 7880642366, 7748803077,
  7615947242, 7482115389, 7347281025, 7211407013, 7074519190, 6936557371, 6797556956, 6657443524, 6516238247, 6373912306,
  6230444846, 6085819926, 5940013238, 5792999269, 5644759083, 5495269005, 5344504492, 5192441774, 5039048490, 4884320551,
  4728202569, 4570662655, 4411667183, 4251180349, 4089163879, 3925577909, 3760378791, 3593520997, 3424955075, 3254639454,
  3082502129, 2908481143, 2732509290, 2554512842, 2374410875, 2192114687, 2007525391, 1820537036, 1631018051, 1438826873,
  1243800632, 1045748720, 844447183, 639622213, 430938449, 217968263, 0]

private def c172_out : List Nat :=
[0, 159932116, 319273219, 478023269, 636182222, 793750031, 950726643, 1107112004, 1262906054, 1418108728,
  1572719958, 1726739669, 1880167784, 2033004218, 2185248881, 2336901678, 2487962508, 2638431262, 2788307826, 2937592077,
  3086283886, 3234383115, 3381889618, 3528803238, 3675123829, 3820851252, 3965985377, 4110526083, 4254473258, 4397826803,
  4540586625, 4682752640, 4824324771, 4965302948, 5105687108, 5245477196, 5384673163, 5523274968, 5661282575, 5798695955,
  5935515086, 6071739952, 6207370542, 6342406852, 6476848883, 6610696643, 6743950143, 6876609402, 7008674441, 7140145289,
  7271021979, 7401304550, 7530993045, 7660087512, 7788588002, 7916494573, 8043807285, 8170526202, 8296651392, 8422182927,
  8547120882, 8671465337, 8795216373, 8918374076, 9040938534, 9162909838, 9284288083, 9405073366, 9525265787, 9644865448,
  9763872453, 9882286909, 10000108926, 10117338616, 10233976091, 10350021465, 10465474854, 10580336375, 10694606147, 10808284290,
  10921370925, 11033866174, 11145770159, 11257083004, 11367804833, 11477935771, 11587475942, 11696425471, 11804784484, 11912553105,
  12019731459, 12126319671, 12232317864, 12337726162, 12442544687, 12546773561, 12650412905, 12753462839, 12855923481, 12957794948,
  13059077356, 13159770819, 13259875448, 13359391354, 13458318645, 13556657426, 13654407804, 13751569889, 13848143787, 13944129601,
  14039527431, 14134337372, 14228559518, 14322193958, 14415240776, 14507700056, 14599571877, 14690856313, 14781553434, 14871663305,
  14961185985, 15050121528, 15138469983, 15226231395, 15313405800, 15399993231, 15485993714, 15571407268, 15656233907, 15740473637,
  15824126459, 15907192367, 15989671349, 16071563385, 16152868448, 16233586502, 16313717503, 16393261400, 16472218131, 16550587627,
  16628369809, 16705564589, 16782171869, 16858191541, 16933623487, 17008467578, 17082723676, 17156391632, 17229471284, 17301962459,
  17373864971, 17445178622, 17515903202, 17586038487, 17655584240, 17724540209, 17792906128, 17860681717, 17927866679, 17994460703,
  18060463460, 18125874605, 18190693776, 18254920592, 18318554653, 18381595542, 18444042819, 18505896026, 18567154683, 18627818287,
  18687886312, 18747358209, 18806233402, 18864511290, 18922191244, 18979272607, 19035754692, 19091636780, 19146918120, 19201597927,
  19255675379, 19309149614, 19362019731, 19414284785, 19465943785, 19516995692, 19567439412, 19617273794, 19666497627, 19715109631,
  19763108452, 19810492654, 19857260707, 19903410975, 19948941692, 19993854227, 20038149928, 20081830128, 20124896140, 20167349617,
  20209192363, 20250425621, 20291050617, 20331068534, 20370480562, 20409287874, 20447491624, 20485092950, 20522092945, 20558492711,
  20594293332, 20629495875, 20664101387, 20698110872, 20731525290, 20764345636, 20796572941, 20828208110, 20859252002, 20889705569,
  20919569716, 20948845357, 20977533529, 21005635052, 21033150703, 21060081266, 21086427566, 21112190350, 21137370348, 21161968272,
  21185984813, 21209420646, 21232276456, 21254552908, 21276250620, 21297370189, 21317912226, 21337877320, 21357266105, 21376079132,
  21394316839, 21411979708, 21429068200, 21445583303, 21461524983, 21476893676, 21491689795, 21505913735, 21519565869, 21532646551,
  21545156114, 21557094870, 21568463076, 21579261003, 21589488900, 21599146995, 21608235494, 21616754582, 21624704387, 21632085049,
  21638896687, 21645139398, 21650813255, 21655918272, 21660454477, 21664421875, 21667820448, 21670650152, 21672910921, 21674602665,
  21675725267, 21676278547, 21676262340, 21675676455, 21674520676, 21672794760, 21670498438, 21667631925, 21664195831, 21660189710,
  21655613173, 21650465715, 21644746804, 21638455966, 21631592607, 21624156104, 21616146356, 21607562672, 21598404332, 21588670581,
  21578360632, 21567473665, 21556008824, 21543965321, 21531342229, 21518138586, 21504353394, 21489985720, 21475034489, 21459498587,
  21443376967, 21426668432, 21409372079, 21391486736, 21373011075, 21353943723, 21334283261, 21314028222, 21293177213, 21271728668,
  21249680973, 21227032459, 21203781405, 21179926166, 21155464907, 21130395736, 21104716701, 21078425988, 21051521622, 21024001262,
  20995862814, 20967104043, 20937722511, 20907715945, 20877081734, 20845817489, 20813920403, 20781387806, 20748216878, 20714404693,
  20679948250, 20644844424, 20609089960, 20572681512, 20535615615, 20497888681, 20459497007, 20420436721, 20380703951, 20340294525,
  20299204110, 20257428202, 20214962117, 20171800974, 20127939689, 20083372953, 20038095225, 19992100707, 19945383394, 19897936898,
  19849754506, 19800829154, 19751153391, 19700719338, 19649518647, 19597542443, 19544781287, 19491225029, 19436862757, 19381682673,
  19325671941, 19268816497, 19211100768, 19152507320, 19093016335, 19032603973, 18971807246, 18910624449, 18849053851, 18787093712,
  18724803871, 18662211574, 18599222400, 18535834546, 18472041923, 18407846956, 18343247786, 18278242533, 18212829296, 18147001768,
  18080762400, 18014109231, 17947040280, 17879553545, 17811642480, 17743300456, 17674534515, 17605351784, 17535731652, 17465667260,
  17395175156, 17324248447, 17252889673, 17181120524, 17108905224, 17036236628, 16963117229, 16889554454, 16815536098, 16741059732,
  16666122886, 16590723083, 16514857803, 16438529601, 16361735928, 16284469030, 16206726251, 16128510178, 16049818124, 15970658008,
  15891016449, 15810874459, 15730239978, 15649110121, 15567575582, 15485462057, 15402849829, 15319735884, 15236117165, 15151990575,
  15067352972, 14982201171, 14896531942, 14810336108, 14723616252, 14636369003, 14548590940, 14460278593, 14371428438, 14282030710,
  14192087977, 14101596554, 14010552712, 13918952638, 13826786007, 13734055374, 13640756770, 13546886136, 13452439359, 13357412259,
  13261800588, 13165600026, 13068799254, 12971400740, 12873399941, 12774792233, 12675572911, 12575737188, 12475367966, 12374533616,
  12273052795, 12170935109, 12068160274, 11964722783, 11860632417, 11755868082, 11650423978, 11544389215, 11437662593, 11330237926,
  11222108929, 11113269158, 11003712050, 10893430920, 10782436057, 10670703291, 10558225492, 10444995335, 10331023366, 10216283895,
  10100769123, 9984489749, 9867418825, 9749605533, 9631003004, 9511582971, 9391336418, 9270254055, 9148326373, 9025564470,
  8901937422, 8777434934, 8652046451, 8525761079, 8398590114, 8270499526, 8141477443, 8011511660, 7880623901, 7748784997,
  7615929547, 7482098079, 7347264099, 7211390472, 7074503033, 6936541599, 6797541569, 6657428521, 6516223629, 6373898072,
  6230430997, 6085806462, 5940000159, 5792986574, 5644746773, 5495257080, 5344492952, 5192430618, 5039037719, 4884310165,
  4728192568, 4570653038, 4411657951, 4251171501, 4089155416, 3925569831, 3760371098, 3593513689, 3424948152, 3254632915,
  3082495974, 2908475373, 2732503904, 2554507841, 2374406258, 2192110454, 2007521543, 1820533573, 1631014972, 1438824179,
  1243798323, 1045746796, 844445644, 639621058, 430937679, 217967878, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 536 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 406 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 96028632 96773040 1000000 tailC_130_1024 406 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 263910982071 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    263910982071 * 744408 ^ 80 ≤ 15 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 15 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 536, (runPrimalTours 536 130 1024 80 (gsInitList180 536)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 536) (b := 130) (epsP := 1024) (s_sub_b := 406) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 96028632) (bp := 96773040) (p := 744408) (q := 1000000)
    (D := 1000000000) (A := 263910982071) (B := 15) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 536 170 44000 4 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 366) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 536 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 365) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 536 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 364) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 536 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 364) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 536 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 536 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 536 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 536 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 536 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 536 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 536 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 536 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 159932109 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 536 W14_D_FIN W14_EPS_172 (runCone 536 w14OuterCone c172_out) = 159932109 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 159932109 D24 (1174895 * 1174895) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 536 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 536 536 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 536 536 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 536, (gsSchedUQ24_180 536 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 536 w14OuterStages = (runPrimalTours 536 172 W14_EPS_172 23 (runPrimalTours 536 171 W14_EPS_172 5 (runPrimalTours 536 170 W14_EPS_172 4 (runPrimalTours 536 130 W14_EPS_PRE 80 (gsInitList180 536))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 536 w14OuterStages = (runPrimalTours 536 172 44000 23 (runPrimalTours 536 171 44000 5 (runPrimalTours 536 170 44000 4 (runPrimalTours 536 130 1024 80 (gsInitList180 536))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 536, (runPrimalTours 536 170 44000 4 (runPrimalTours 536 130 1024 80 (gsInitList180 536))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h_stage0_le r hr
  have h2 : ∀ r ≤ 536, (runPrimalTours 536 171 44000 5 (runPrimalTours 536 170 44000 4 (runPrimalTours 536 130 1024 80 (gsInitList180 536)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 536 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 536) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 536) (le_refl 536)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 536) (le_refl 536)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 159932109 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 536 W14_D_FIN W14_EPS_172
            (runCone 536 w14OuterCone (gsSchedUQ24_180 536 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 536 W14_D_FIN W14_EPS_172 (runCone 536 w14OuterCone c172_out) := hmono_n
      _ = 159932109 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((159932109 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1174895 * 1174895 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
