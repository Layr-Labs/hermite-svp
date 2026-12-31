import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 598` Hermite Multiplier (`gamma = 2017063 / 10000 = 201.706300`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x8 -> 171x3 -> 172x19` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `178067030` (`gamma_exact = 201.705968 <= 201.706300`).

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
def W14_GAMMA_NUM : Nat := 2017063
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 170 8 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 19 W14_EPS_172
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
[0, 1507955136, 3010858496, 4508710080, 6001509888, 7489257920, 8971954176, 10449598656, 11922191360, 13389732288,
  14852221440, 16309658816, 17762044416, 19209378240, 20651660288, 22088890560, 23521069056, 24948195776, 26370270720, 27787293888,
  29199265280, 30606184896, 32008052736, 33404868800, 34796633088, 36183345600, 37565006336, 38941615296, 40313172480, 41679677888,
  43041131520, 44397533376, 45748883456, 47095181760, 48436428288, 49772623040, 51103766016, 52429857216, 53750896640, 55066884288,
  56377820160, 57683704256, 58984536576, 60280317120, 61571045888, 62856722880, 64137348096, 65412921536, 66683443200, 67948913088,
  69209331200, 70464697536, 71715012096, 72960274880, 74200485888, 75435645120, 76665752576, 77890808256, 79110812160, 80325764288,
  81535664640, 82740513216, 83940310016, 85135055040, 86324748288, 87509389760, 88688979456, 89863517376, 91033003520, 92197437888,
  93356820480, 94511151296, 95660430336, 96804657600, 97943833088, 99077956800, 100207028736, 101331048896, 102450017280, 103563933888,
  104672798720, 105776611776, 106875373056, 107969082560, 109057740288, 110141346240, 111219900416, 112293402816, 113361853440, 114425252288,
  115483599360, 116536894656, 117585138176, 118628329920, 119666469888, 120699558080, 121727594496, 122750579136, 123768512000, 124781393088,
  125789222400, 126791999936, 127789725696, 128782399680, 129770021888, 130752592320, 131730110976, 132702577856, 133669992960, 134632356288,
  135589667840, 136541927616, 137489135616, 138431291840, 139368396288, 140300448960, 141227449856, 142149398976, 143066296320, 143978141888,
  144884935680, 145786677696, 146683367936, 147575006400, 148461593088, 149343128000, 150219611136, 151091042496, 151957422080, 152818749888,
  153675025920, 154526250176, 155372422656, 156213543360, 157049612288, 157880629440, 158706594816, 159527508416, 160343370240, 161154180288,
  161959938560, 162760645056, 163556299776, 164346902720, 165132453888, 165912953280, 166688400896, 167458796736, 168224140800, 168984433088,
  169739673600, 170489862336, 171234999296, 171975084480, 172710117888, 173440099520, 174165029376, 174884907456, 175599733760, 176309508288,
  177014231040, 177713902016, 178408521216, 179098088640, 179782604288, 180462068160, 181136480256, 181805840576, 182470149120, 183129405888,
  183783610880, 184432764096, 185076865536, 185715915200, 186349913088, 186978859200, 187602753536, 188221596096, 188835386880, 189444125888,
  190047813120, 190646448576, 191240032256, 191828564160, 192412044288, 192990472640, 193563849216, 194132174016, 194695447040, 195253668288,
  195806837760, 196354955456, 196898021376, 197436035520, 197968997888, 198496908480, 199019767296, 199537574336, 200050329600, 200558033088,
  201060684800, 201558284736, 202050832896, 202538329280, 203020773888, 203498166720, 203970507776, 204437797056, 204900034560, 205357220288,
  205809354240, 206256436416, 206698466816, 207135445440, 207567372288, 207994247360, 208416070656, 208832842176, 209244561920, 209651229888,
  210052846080, 210449410496, 210840923136, 211227384000, 211608793088, 211985150400, 212356455936, 212722709696, 213083911680, 213440061888,
  213791160320, 214137206976, 214478201856, 214814144960, 215145036288, 215470875840, 215791663616, 216107399616, 216418083840, 216723716288,
  217024296960, 217319825856, 217610302976, 217895728320, 218176101888, 218451423680, 218721693696, 218986911936, 219247078400, 219502193088,
  219752256000, 219997267136, 220237226496, 220472134080, 220701989888, 220926793920, 221146546176, 221361246656, 221570895360, 221775492288,
  221975037440, 222169530816, 222358972416, 222543362240, 222722700288, 222896986560, 223066221056, 223230403776, 223389534720, 223543613888,
  223692641280, 223836616896, 223975540736, 224109412800, 224238233088, 224362001600, 224480718336, 224594383296, 224702996480, 224806557888,
  224905067520, 224998525376, 225086931456, 225170285760, 225248588288, 225321839040, 225390038016, 225453185216, 225511280640, 225564324288,
  225612316160, 225655256256, 225693144576, 225725981120, 225753765888, 225776498880, 225794180096, 225806809536, 225814387200, 225816913088,
  225814387200, 225806809536, 225794180096, 225776498880, 225753765888, 225725981120, 225693144576, 225655256256, 225612316160, 225564324288,
  225511280640, 225453185216, 225390038016, 225321839040, 225248588288, 225170285760, 225086931456, 224998525376, 224905067520, 224806557888,
  224702996480, 224594383296, 224480718336, 224362001600, 224238233088, 224109412800, 223975540736, 223836616896, 223692641280, 223543613888,
  223389534720, 223230403776, 223066221056, 222896986560, 222722700288, 222543362240, 222358972416, 222169530816, 221975037440, 221775492288,
  221570895360, 221361246656, 221146546176, 220926793920, 220701989888, 220472134080, 220237226496, 219997267136, 219752256000, 219502193088,
  219247078400, 218986911936, 218721693696, 218451423680, 218176101888, 217895728320, 217610302976, 217319825856, 217024296960, 216723716288,
  216418083840, 216107399616, 215791663616, 215470875840, 215145036288, 214814144960, 214478201856, 214137206976, 213791160320, 213440061888,
  213083911680, 212722709696, 212356455936, 211985150400, 211608793088, 211227384000, 210840923136, 210449410496, 210052846080, 209651229888,
  209244561920, 208832842176, 208416070656, 207994247360, 207567372288, 207135445440, 206698466816, 206256436416, 205809354240, 205357220288,
  204900034560, 204437797056, 203970507776, 203498166720, 203020773888, 202538329280, 202050832896, 201558284736, 201060684800, 200558033088,
  200050329600, 199537574336, 199019767296, 198496908480, 197968997888, 197436035520, 196898021376, 196354955456, 195806837760, 195253668288,
  194695447040, 194132174016, 193563849216, 192990472640, 192412044288, 191828564160, 191240032256, 190646448576, 190047813120, 189444125888,
  188835386880, 188221596096, 187602753536, 186978859200, 186349913088, 185715915200, 185076865536, 184432764096, 183783610880, 183129405888,
  182470149120, 181805840576, 181136480256, 180462068160, 179782604288, 179098088640, 178408521216, 177713902016, 177014231040, 176309508288,
  175599733760, 174884907456, 174165029376, 173440099520, 172710117888, 171975084480, 171234999296, 170489862336, 169739673600, 168984433088,
  168224140800, 167458796736, 166688400896, 165912953280, 165132453888, 164346902720, 163556299776, 162760645056, 161959938560, 161154180288,
  160343370240, 159527508416, 158706594816, 157880629440, 157049612288, 156213543360, 155372422656, 154526250176, 153675025920, 152818749888,
  151957422080, 151091042496, 150219611136, 149343128000, 148461593088, 147575006400, 146683367936, 145786677696, 144884935680, 143978141888,
  143066296320, 142149398976, 141227449856, 140300448960, 139368396288, 138431291840, 137489135616, 136541927616, 135589667840, 134632356288,
  133669992960, 132702577856, 131730110976, 130752592320, 129770021888, 128782399680, 127789725696, 126791999936, 125789222400, 124781393088,
  123768512000, 122750579136, 121727594496, 120699558080, 119666469888, 118628329920, 117585138176, 116536894656, 115483599360, 114425252288,
  113361853440, 112293402816, 111219900416, 110141346240, 109057740288, 107969082560, 106875373056, 105776611776, 104672798720, 103563933888,
  102450017280, 101331048896, 100207028736, 99077956800, 97943833088, 96804657600, 95660430336, 94511151296, 93356820480, 92197437888,
  91033003520, 89863517376, 88688979456, 87509389760, 86324748288, 85135055040, 83940310016, 82740513216, 81535664640, 80325764288,
  79110812160, 77890808256, 76665752576, 75435645120, 74200485888, 72960274880, 71715012096, 70464697536, 69209331200, 67948913088,
  66683443200, 65412921536, 64137348096, 62856722880, 61571045888, 60280317120, 58984536576, 57683704256, 56377820160, 55066884288,
  53750896640, 52429857216, 51103766016, 49772623040, 48436428288, 47095181760, 45748883456, 44397533376, 43041131520, 41679677888,
  40313172480, 38941615296, 37565006336, 36183345600, 34796633088, 33404868800, 32008052736, 30606184896, 29199265280, 27787293888,
  26370270720, 24948195776, 23521069056, 22088890560, 20651660288, 19209378240, 17762044416, 16309658816, 14852221440, 13389732288,
  11922191360, 10449598656, 8971954176, 7489257920, 6001509888, 4508710080, 3010858496, 1507955136, 0]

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
[0, 215726620, 430733673, 645021156, 858589068, 1071437406, 1283566169, 1494975355, 1705664962, 1915634989,
  2124885436, 2333416301, 2541227584, 2748319285, 2954691403, 3160343939, 3365276893, 3569490266, 3772984058, 3975758271,
  4177812906, 4379147965, 4579763450, 4779659363, 4978835707, 5177292485, 5375029700, 5572047355, 5768345453, 5963923999,
  6158782997, 6352922451, 6546342367, 6739042749, 6931023602, 7122284933, 7312826746, 7502649048, 7691751846, 7880135145,
  8067798953, 8254743276, 8440968121, 8626473496, 8811259408, 8995325865, 9178672874, 9361300444, 9543208582, 9724397296,
  9904866594, 10084616484, 10263646975, 10441958074, 10619549790, 10796422130, 10972575103, 11148008716, 11322722976, 11496717891,
  11669993468, 11842549715, 12014386637, 12185504241, 12355902533, 12525581518, 12694541201, 12862781586, 13030302677, 13197104477,
  13363186989, 13528550214, 13693194154, 13857118808, 14020324175, 14182810253, 14344577039, 14505624528, 14665952715, 14825561592,
  14984451151, 15142621382, 15300072272, 15456803808, 15612815975, 15768108756, 15922682134, 16076536090, 16229670605, 16382085658,
  16533781229, 16684757296, 16835013837, 16984550831, 17133368254, 17281466085, 17428844300, 17575502878, 17721441796, 17866661032,
  18011160565, 18154940374, 18298000438, 18440340737, 18581961251, 18722861963, 18863042854, 19002503907, 19141245107, 19279266438,
  19416567886, 19553149439, 19689011084, 19824152811, 19958574610, 20092276473, 20225258393, 20357520364, 20489062382, 20619884444,
  20749986548, 20879368694, 21008030882, 21135973116, 21263195399, 21389697737, 21515480138, 21640542609, 21764885161, 21888507806,
  22011410557, 22133593429, 22255056437, 22375799600, 22495822936, 22615126466, 22733710212, 22851574197, 22968718445, 23085142983,
  23200847837, 23315833036, 23430098609, 23543644587, 23656471002, 23768577886, 23879965272, 23990633195, 24100581691, 24209810795,
  24318320544, 24426110976, 24533182129, 24639534041, 24745166752, 24850080300, 24954274726, 25057750069, 25160506369, 25262543667,
  25363862001, 25464461412, 25564341939, 25663503621, 25761946496, 25859670602, 25956675976, 26052962655, 26148530673, 26243380065,
  26337510864, 26430923101, 26523616806, 26615592007, 26706848731, 26797387003, 26887206845, 26976308277, 27064691317, 27152355979,
  27239302276, 27325530218, 27411039810, 27495831055, 27579903951, 27663258494, 27745894675, 27827812481, 27909011893, 27989492889,
  28069255442, 28148299518, 28226625079, 28304232079, 28381120468, 28457290188, 28532741174, 28607473353, 28681486646, 28754780965,
  28827356212, 28899212282, 28970349058, 29040766414, 29110464213, 29179442306, 29247700531, 29315238714, 29382056666, 29448154184,
  29513531047, 29578187016, 29642121871, 29705335411, 29767827451, 29829597822, 29890646372, 29950972964, 30010577482, 30069459821,
  30127619890, 30185057613, 30241772928, 30297765786, 30353036152, 30407584004, 30461409332, 30514512137, 30566892434, 30618550248,
  30669485614, 30719698579, 30769189200, 30817957544, 30866003686, 30913327711, 30959929713, 31005809795, 31050968066, 31095404643,
  31139119651, 31182113222, 31224385494, 31265936612, 31306766727, 31346875994, 31386264574, 31424932633, 31462880341, 31500107873,
  31536615406, 31572403122, 31607471210, 31641819873, 31675449313, 31708359736, 31740551347, 31772024352, 31802778957, 31832815368,
  31862133791, 31890734435, 31918617508, 31945783216, 31972231762, 31997963347, 32022978169, 32047276423, 32070858299, 32093723986,
  32115873666, 32137307517, 32158025713, 32178028422, 32197315806, 32215888021, 32233745217, 32250887540, 32267315130, 32283028117,
  32298026624, 32312310764, 32325880641, 32338736351, 32350877978, 32362305597, 32373019271, 32383019051, 32392304977, 32400877077,
  32408735365, 32415879842, 32422310496, 32428027302, 32433030216, 32437319181, 32440894122, 32443754948, 32445901550, 32447333801,
  32448051556, 32448054648, 32447342891, 32445916078, 32443773980, 32440916346, 32437342900, 32433053342, 32428047346, 32422324560,
  32415884604, 32408727071, 32400851522, 32392257490, 32382944474, 32372911940, 32362159319, 32350686005, 32338491354, 32325574680,
  32311935257, 32297572313, 32282485032, 32266672548, 32250133944, 32232868249, 32214874435, 32196151412, 32176698027, 32156513058,
  32135595208, 32113943103, 32091555283, 32068430198, 32044566196, 32019961516, 31994614277, 31968522462, 31941683901, 31914096250,
  31885756954, 31856668137, 31826831966, 31796250489, 31764925593, 31732859210, 31700053236, 31666510250, 31632231470, 31597218723,
  31561473798, 31524998447, 31487794385, 31449863289, 31411206800, 31371826520, 31331723969, 31290900674, 31249358126, 31207097777,
  31164121042, 31120429298, 31076023836, 31030905957, 30985076923, 30938537958, 30891290248, 30843334890, 30794672992, 30745305624,
  30695233815, 30644458555, 30592980795, 30540801445, 30487921376, 30434341364, 30380062199, 30325084630, 30269409364, 30213037067,
  30155968363, 30098204509, 30039747277, 29980597033, 29920754212, 29860219091, 29798991901, 29737072948, 29674462373, 29611160271,
  29547167423, 29482483824, 29417109422, 29351044117, 29284287761, 29216840156, 29148701054, 29079870289, 29010347510, 28940132313,
  28869224242, 28797622926, 28725327798, 28652338236, 28578653706, 28504273469, 28429197172, 28353424104, 28276953341, 28199783897,
  28121914723, 28043344705, 27964072823, 27884097826, 27803418395, 27722033139, 27639940594, 27557139396, 27473627927, 27389404493,
  27304467317, 27218814804, 27132445148, 27045356052, 26957545550, 26869011487, 26779751439, 26689763199, 26599044115, 26507591829,
  26415403426, 26322476179, 26228807160, 26134393302, 26039231440, 25943318248, 25846650228, 25749223763, 25651035084, 25552080261,
  25452355213, 25351855640, 25250577246, 25148515341, 25045665027, 24942021185, 24837578461, 24732331249, 24626273678, 24519399589,
  24411702521, 24303175682, 24193812014, 24083603960, 23972543547, 23860622347, 23747831431, 23634161318, 23519601920, 23404142468,
  23287771465, 23170476493, 23052244146, 22933059873, 22812907777, 22691770373, 22569628218, 22446459469, 22322239216, 22196937761,
  22071160658, 21944915829, 21818189895, 21690963871, 21563245700, 21435032500, 21306414967, 21177218800, 21047524285, 20917328411,
  20786628124, 20655420330, 20523701890, 20391469623, 20258720302, 20125444753, 19991645562, 19857319362, 19722462735, 19587072215,
  19451144281, 19314669172, 19177649460, 19040081463, 18901961456, 18763285631, 18624043666, 18484238120, 18343865029, 18202920337,
  18061399936, 17919299651, 17776615239, 17633342383, 17489469769, 17344999870, 17199928149, 17054249986, 16907960681, 16761055453,
  16613617208, 16465714324, 16317165462, 16167980235, 16018138364, 15867634349, 15716477977, 15564648160, 15412139104, 15259039927,
  15105249435, 14950761448, 14795569690, 14639667724, 14483048994, 14325706822, 14167651506, 14008858884, 13849321834, 13689033040,
  13528003056, 13366206203, 13203634691, 13040299227, 12876172874, 12711304825, 12545648221, 12379174807, 12211875577, 12043741253,
  11874762339, 11704949945, 11534273159, 11362721701, 11190285029, 11016952264, 10842734717, 10667598373, 10491531377, 10314521540,
  10136590604, 9957709419, 9777812602, 9596940701, 9415067244, 9232155115, 9048230175, 8863232263, 8677196803, 8490049399,
  8301811253, 8112453573, 7921955536, 7730301233, 7537466390, 7343425530, 7148159755, 6951645431, 6753858059, 6554773913,
  6354360684, 6152614334, 5949479533, 5744924453, 5538915534, 5331417043, 5122390785, 4911796981, 4699592075, 4485730642,
  4270163343, 4052848732, 3833714945, 3612700183, 3389737419, 3164753130, 2937666627, 2708389484, 2476823141, 2242862036,
  2006375075, 1767221294, 1525238589, 1280237376, 1031995133, 780240200, 524640798, 264776462, 0]

private def eVec130 : List Nat :=
[0, 7346584, 14675016, 21985131, 29276760, 36549739, 43803904, 51039089, 58255133, 65451874,
  72629151, 79786804, 86924675, 94042605, 101140437, 108218017, 115275188, 122311797, 129327691, 136322717,
  143296725, 150249564, 157181087, 164091143, 170979587, 177846272, 184691054, 191513787, 198314329, 205092538,
  211848273, 218581394, 225291760, 231979236, 238643682, 245284964, 251902945, 258497493, 265068473, 271615755,
  278139206, 284638696, 291114098, 297565282, 303992121, 310394490, 316772264, 323125319, 329453531, 335756778,
  342034941, 348287898, 354515532, 360717723, 366894355, 373045313, 379170482, 385269746, 391342995, 397390116,
  403410997, 409405531, 415373606, 421315117, 427229956, 433118017, 438979196, 444813388, 450620492, 456400406,
  462153028, 467878259, 473576001, 479246156, 484888626, 490503317, 496090134, 501648983, 507179771, 512682406,
  518156799, 523602859, 529020498, 534409627, 539770161, 545102013, 550405099, 555679335, 560924639, 566140929,
  571328124, 576486145, 581614913, 586714351, 591784383, 596824933, 601835926, 606817290, 611768953, 616690843,
  621582890, 626445025, 631277180, 636079289, 640851285, 645593104, 650304682, 654985957, 659636866, 664257350,
  668847349, 673406805, 677935660, 682433859, 686901345, 691338066, 695743967, 700118998, 704463107, 708776244,
  713058361, 717309410, 721529344, 725718118, 729875688, 734002009, 738097039, 742160738, 746193064, 750193979,
  754163443, 758101421, 762007875, 765882771, 769726075, 773537752, 777317773, 781066104, 784782717, 788467582,
  792120671, 795741958, 799331415, 802889019, 806414745, 809908570, 813370472, 816800431, 820198425, 823564436,
  826898446, 830200437, 833470394, 836708300, 839914142, 843087907, 846229581, 849339154, 852416615, 855461953,
  858475162, 861456231, 864405156, 867321929, 870206546, 873059003, 875879296, 878667422, 881423381, 884147171,
  886838793, 889498248, 892125538, 894720666, 897283634, 899814449, 902313115, 904779637, 907214024, 909616284,
  911986423, 914324453, 916630383, 918904225, 921145989, 923355690, 925533339, 927678952, 929792543, 931874128,
  933923724, 935941347, 937927016, 939880750, 941802567, 943692488, 945550534, 947376727, 949171088, 950933641,
  952664410, 954363419, 956030693, 957666258, 959270141, 960842368, 962382968, 963891969, 965369399, 966815290,
  968229671, 969612574, 970964030, 972284074, 973572741, 974830067, 976056090, 977250850, 978414386, 979546740,
  980647955, 981718074, 982757144, 983765209, 984742318, 985688518, 986603860, 987488394, 988342172, 989165247,
  989957671, 990719500, 991450790, 992151597, 992821978, 993461993, 994071700, 994651161, 995200435, 995719585,
  996208674, 996667765, 997096923, 997496213, 997865701, 998205454, 998515539, 998796024, 999046979, 999268472,
  999460575, 999623358, 999756892, 999861251, 999936506, 999982731, 1000000000, 999988388, 999947970, 999878822,
  999781019, 999654640, 999499760, 999316458, 999104812, 998864902, 998596805, 998300602, 997976373, 997624199,
  997244160, 996836338, 996400814, 995937672, 995446993, 994928860, 994383357, 993810567, 993210574, 992583463,
  991929318, 991248223, 990540264, 989805527, 989044098, 988256061, 987441504, 986600513, 985733174, 984839576,
  983919804, 982973947, 982002091, 981004325, 979980737, 978931415, 977856447, 976755922, 975629928, 974478555,
  973301890, 972100024, 970873045, 969621043, 968344108, 967042328, 965715793, 964364594, 962988820, 961588561,
  960163906, 958714946, 957241772, 955744472, 954223138, 952677859, 951108726, 949515829, 947899259, 946259105,
  944595458, 942908409, 941198048, 939464464, 937707749, 935927993, 934125286, 932299719, 930451380, 928580362,
  926686753, 924770645, 922832127, 920871289, 918888220, 916883012, 914855754, 912806535, 910735446, 908642575,
  906528013, 904391926, 902234479, 900055838, 897856165, 895635621, 893394368, 891132565, 888850370, 886547939,
  884225429, 881882994, 879520786, 877138959, 874737663, 872317047, 869877262, 867418453, 864940767, 862444350,
  859929345, 857395896, 854844144, 852274230, 849686295, 847080476, 844456910, 841815736, 839157088, 836481100,
  833787906, 831077638, 828350427, 825606405, 822845700, 820068440, 817274753, 814464766, 811638603, 808796389,
  805938247, 803064301, 800174671, 797269479, 794348843, 791412883, 788461717, 785495462, 782514233, 779518146,
  776507315, 773481854, 770441875, 767387489, 764318809, 761235942, 758139000, 755028089, 751903318, 748764793,
  745612620, 742446904, 739267748, 736075257, 732869533, 729650678, 726418792, 723173977, 719916331, 716645953,
  713362941, 710067392, 706759403, 703439070, 700106487, 696761748, 693404948, 690036178, 686655531, 683263099,
  679858972, 676443239, 673015991, 669577316, 666127301, 662666034, 659193602, 655710090, 652215583, 648710167,
  645193925, 641666940, 638129295, 634581072, 631022352, 627453217, 623873746, 620284018, 616684113, 613074109,
  609454084, 605824114, 602184277, 598534647, 594875301, 591206313, 587527758, 583839708, 580142237, 576435418,
  572719322, 568994021, 565259585, 561516085, 557763591, 554002171, 550231894, 546452829, 542665043, 538868604,
  535063576, 531250028, 527428024, 523597629, 519758909, 515911926, 512056745, 508193428, 504322038, 500442638,
  496563238, 492683838, 488804438, 484925038, 481045638, 477166238, 473286838, 469407438, 465528038, 461648638,
  457769238, 453889838, 450010438, 446131038, 442251638, 438372238, 434492838, 430613438, 426734038, 422854638,
  418975238, 415095838, 411216438, 407337038, 403457638, 399578238, 395698838, 391819438, 387940038, 384060638,
  380181238, 376301838, 372422438, 368543038, 364663638, 360784238, 356904838, 353025438, 349146038, 345266638,
  341387238, 337507838, 333628438, 329749038, 325869638, 321990238, 318110838, 314231438, 310352038, 306472638,
  302593238, 298713838, 294834438, 290955038, 287075638, 283196238, 279316838, 275437438, 271558038, 267678638,
  263799238, 259919838, 256040438, 252161038, 248281638, 244402238, 240522838, 236643438, 232764038, 228884638,
  225005238, 221125838, 217246438, 213367038, 209487638, 205608238, 201728838, 197849438, 193970038, 190090638,
  186211238, 182331838, 178452438, 174573038, 170693638, 166814238, 162934838, 159055438, 155176038, 151296638,
  147417238, 143537837, 139658436, 135779035, 131899634, 128020233, 124140832, 120261431, 116382030, 112502629,
  108623228, 104743827, 100864426, 96985025, 93105624, 89226223, 85346822, 81467421, 77588020, 73708619,
  69829218, 65949817, 62070416, 58191015, 54311614, 50432213, 46552812, 42673411, 38794010, 34914609,
  31035208, 27155807, 23276406, 19397005, 15517604, 11638203, 7758802, 3879401, 0]

private def u130 : List Nat :=
[0, 215726621, 430733674, 645021157, 858589069, 1071437407, 1283566170, 1494975356, 1705664964, 1915634991,
  2124885438, 2333416303, 2541227586, 2748319287, 2954691405, 3160343941, 3365276896, 3569490269, 3772984061, 3975758274,
  4177812909, 4379147968, 4579763453, 4779659366, 4978835711, 5177292489, 5375029704, 5572047359, 5768345457, 5963924003,
  6158783001, 6352922455, 6546342372, 6739042754, 6931023607, 7122284938, 7312826751, 7502649053, 7691751851, 7880135150,
  8067798959, 8254743282, 8440968127, 8626473502, 8811259414, 8995325871, 9178672880, 9361300450, 9543208588, 9724397303,
  9904866601, 10084616491, 10263646982, 10441958081, 10619549797, 10796422137, 10972575110, 11148008723, 11322722984, 11496717899,
  11669993476, 11842549723, 12014386645, 12185504249, 12355902541, 12525581526, 12694541209, 12862781595, 13030302686, 13197104486,
  13363186998, 13528550223, 13693194163, 13857118817, 14020324184, 14182810262, 14344577048, 14505624538, 14665952725, 14825561602,
  14984451161, 15142621392, 15300072282, 15456803818, 15612815985, 15768108766, 15922682144, 16076536101, 16229670616, 16382085669,
  16533781240, 16684757307, 16835013848, 16984550842, 17133368265, 17281466096, 17428844311, 17575502889, 17721441808, 17866661044,
  18011160577, 18154940386, 18298000450, 18440340749, 18581961263, 18722861975, 18863042866, 19002503919, 19141245119, 19279266450,
  19416567899, 19553149452, 19689011097, 19824152824, 19958574623, 20092276486, 20225258406, 20357520377, 20489062395, 20619884457,
  20749986561, 20879368707, 21008030895, 21135973130, 21263195413, 21389697751, 21515480152, 21640542623, 21764885175, 21888507820,
  22011410571, 22133593443, 22255056451, 22375799614, 22495822950, 22615126480, 22733710226, 22851574212, 22968718460, 23085142998,
  23200847852, 23315833051, 23430098624, 23543644602, 23656471017, 23768577901, 23879965287, 23990633210, 24100581706, 24209810810,
  24318320559, 24426110991, 24533182145, 24639534057, 24745166768, 24850080316, 24954274742, 25057750085, 25160506385, 25262543683,
  25363862017, 25464461428, 25564341955, 25663503637, 25761946512, 25859670618, 25956675992, 26052962671, 26148530689, 26243380081,
  26337510880, 26430923118, 26523616823, 26615592024, 26706848748, 26797387020, 26887206862, 26976308294, 27064691334, 27152355996,
  27239302293, 27325530235, 27411039827, 27495831072, 27579903968, 27663258511, 27745894692, 27827812498, 27909011910, 27989492906,
  28069255459, 28148299535, 28226625096, 28304232096, 28381120485, 28457290205, 28532741192, 28607473371, 28681486664, 28754780983,
  28827356230, 28899212300, 28970349076, 29040766432, 29110464231, 29179442324, 29247700549, 29315238732, 29382056684, 29448154202,
  29513531065, 29578187034, 29642121889, 29705335429, 29767827469, 29829597840, 29890646390, 29950972982, 30010577500, 30069459839,
  30127619908, 30185057631, 30241772946, 30297765804, 30353036170, 30407584022, 30461409350, 30514512155, 30566892452, 30618550266,
  30669485632, 30719698597, 30769189218, 30817957562, 30866003704, 30913327729, 30959929731, 31005809813, 31050968084, 31095404661,
  31139119669, 31182113240, 31224385512, 31265936630, 31306766745, 31346876012, 31386264592, 31424932651, 31462880359, 31500107891,
  31536615424, 31572403140, 31607471228, 31641819891, 31675449331, 31708359754, 31740551365, 31772024370, 31802778975, 31832815386,
  31862133809, 31890734453, 31918617526, 31945783234, 31972231780, 31997963365, 32022978187, 32047276441, 32070858317, 32093724004,
  32115873684, 32137307535, 32158025731, 32178028440, 32197315824, 32215888039, 32233745235, 32250887558, 32267315148, 32283028135,
  32298026642, 32312310782, 32325880659, 32338736369, 32350877996, 32362305615, 32373019289, 32383019069, 32392304995, 32400877095,
  32408735383, 32415879860, 32422310514, 32428027320, 32433030234, 32437319199, 32440894140, 32443754966, 32445901568, 32447333819,
  32448051574, 32448054666, 32447342909, 32445916096, 32443773998, 32440916364, 32437342918, 32433053360, 32428047364, 32422324578,
  32415884622, 32408727089, 32400851540, 32392257508, 32382944492, 32372911958, 32362159337, 32350686023, 32338491372, 32325574698,
  32311935275, 32297572330, 32282485049, 32266672565, 32250133961, 32232868266, 32214874452, 32196151429, 32176698044, 32156513075,
  32135595225, 32113943120, 32091555300, 32068430215, 32044566213, 32019961533, 31994614294, 31968522479, 31941683918, 31914096267,
  31885756971, 31856668154, 31826831983, 31796250506, 31764925610, 31732859227, 31700053253, 31666510267, 31632231486, 31597218739,
  31561473814, 31524998463, 31487794401, 31449863305, 31411206816, 31371826536, 31331723985, 31290900690, 31249358142, 31207097793,
  31164121058, 31120429314, 31076023852, 31030905973, 30985076939, 30938537974, 30891290264, 30843334906, 30794673008, 30745305640,
  30695233831, 30644458570, 30592980810, 30540801460, 30487921391, 30434341379, 30380062214, 30325084645, 30269409379, 30213037082,
  30155968378, 30098204524, 30039747292, 29980597048, 29920754227, 29860219106, 29798991916, 29737072963, 29674462388, 29611160286,
  29547167437, 29482483838, 29417109436, 29351044131, 29284287775, 29216840170, 29148701068, 29079870303, 29010347524, 28940132327,
  28869224256, 28797622940, 28725327812, 28652338250, 28578653720, 28504273483, 28429197186, 28353424118, 28276953354, 28199783910,
  28121914736, 28043344718, 27964072836, 27884097839, 27803418408, 27722033152, 27639940607, 27557139409, 27473627940, 27389404506,
  27304467330, 27218814817, 27132445161, 27045356065, 26957545562, 26869011499, 26779751451, 26689763211, 26599044127, 26507591841,
  26415403438, 26322476191, 26228807172, 26134393314, 26039231452, 25943318260, 25846650240, 25749223775, 25651035096, 25552080273,
  25452355224, 25351855651, 25250577257, 25148515352, 25045665038, 24942021196, 24837578472, 24732331260, 24626273689, 24519399600,
  24411702532, 24303175693, 24193812025, 24083603971, 23972543558, 23860622357, 23747831441, 23634161328, 23519601930, 23404142478,
  23287771475, 23170476503, 23052244156, 22933059883, 22812907787, 22691770383, 22569628228, 22446459479, 22322239226, 22196937771,
  22071160667, 21944915838, 21818189904, 21690963880, 21563245709, 21435032509, 21306414976, 21177218809, 21047524294, 20917328420,
  20786628133, 20655420339, 20523701899, 20391469632, 20258720310, 20125444761, 19991645570, 19857319370, 19722462743, 19587072223,
  19451144289, 19314669180, 19177649468, 19040081471, 18901961464, 18763285639, 18624043674, 18484238128, 18343865036, 18202920344,
  18061399943, 17919299658, 17776615246, 17633342390, 17489469776, 17344999877, 17199928156, 17054249993, 16907960688, 16761055460,
  16613617215, 16465714331, 16317165469, 16167980241, 16018138370, 15867634355, 15716477983, 15564648166, 15412139110, 15259039933,
  15105249441, 14950761454, 14795569696, 14639667730, 14483049000, 14325706828, 14167651512, 14008858889, 13849321839, 13689033045,
  13528003061, 13366206208, 13203634696, 13040299232, 12876172879, 12711304830, 12545648226, 12379174812, 12211875582, 12043741258,
  11874762344, 11704949949, 11534273163, 11362721705, 11190285033, 11016952268, 10842734721, 10667598377, 10491531381, 10314521544,
  10136590608, 9957709423, 9777812606, 9596940705, 9415067248, 9232155119, 9048230178, 8863232266, 8677196806, 8490049402,
  8301811256, 8112453576, 7921955539, 7730301236, 7537466393, 7343425533, 7148159758, 6951645434, 6753858062, 6554773916,
  6354360686, 6152614336, 5949479535, 5744924455, 5538915536, 5331417045, 5122390787, 4911796983, 4699592077, 4485730644,
  4270163345, 4052848734, 3833714947, 3612700185, 3389737420, 3164753131, 2937666628, 2708389485, 2476823142, 2242862037,
  2006375076, 1767221295, 1525238590, 1280237377, 1031995134, 780240201, 524640799, 264776463, 0]

private def c170_out : List Nat :=
[0, 181425959, 362248910, 542468836, 722085722, 901099553, 1079510314, 1257317993, 1434522576, 1611124052,
  1787122410, 1962517639, 2137309730, 2311498674, 2485084462, 2658067086, 2830446540, 3002222816, 3173395908, 3343965811,
  3513932519, 3683296027, 3852056331, 4020213427, 4187767311, 4354717979, 4521065427, 4686809653, 4851950653, 5016488424,
  5180422963, 5343754267, 5506482334, 5668607160, 5830128742, 5991047076, 6151362159, 6311073987, 6470182556, 6628687861,
  6786589897, 6943888659, 7100584140, 7256676333, 7412165231, 7567050826, 7721333109, 7875012070, 8028087698, 8180559981,
  8332428906, 8483694459, 8634356624, 8784415385, 8933870724, 9082722621, 9230971055, 9378616004, 9525657442, 9672095343,
  9817929679, 9963160420, 10107787533, 10251810983, 10395230733, 10538046744, 10680258973, 10821867376, 10962871905, 11103272509,
  11243069134, 11382261723, 11520850216, 11658834549, 11796214654, 11932990459, 12069161889, 12204728863, 12339691297, 12474049102,
  12607802183, 12740950441, 12873493772, 13005432064, 13136765201, 13267493060, 13397615512, 13527132419, 13656043637, 13784349013,
  13912048386, 14039141585, 14165628449, 14291508826, 14416782576, 14541449570, 14665509689, 14788962821, 14911808864, 15034047724,
  15155679315, 15276703558, 15397120383, 15516929727, 15636131534, 15754725757, 15872712354, 15990091292, 16106862544, 16223026089,
  16338581913, 16453530008, 16567870374, 16681603015, 16794727941, 16907245169, 17019154721, 17130456626, 17241150918, 17351237636,
  17460716825, 17569588533, 17677852814, 17785509727, 17892559335, 17999001704, 18104836906, 18210065016, 18314686114, 18418700282,
  18522107607, 18624908180, 18727102094, 18828689446, 18929670337, 19030044870, 19129813151, 19228975289, 19327531397, 19425481589,
  19522825981, 19619564692, 19715697841, 19811225552, 19906147948, 20000465155, 20094177301, 20187284514, 20279786925, 20371684664,
  20462977864, 20553666658, 20643751179, 20733231562, 20822107941, 20910380451, 20998049228, 21085114406, 21171576121, 21257434507,
  21342689699, 21427341830, 21511391034, 21594837443, 21677681189, 21759922402, 21841561211, 21922597743, 22003032125, 22082864481,
  22162094934, 22240723605, 22318750616, 22396176091, 22473000153, 22549222920, 22624844509, 22699865032, 22774284599, 22848103315,
  22921321282, 22993938601, 23065955368, 23137371675, 23208187609, 23278403253, 23348018684, 23417033974, 23485449191, 23553264397,
  23620479647, 23687094992, 23753110477, 23818526140, 23883342013, 23947558121, 24011174484, 24074191115, 24136608021, 24198425201,
  24259642647, 24320260342, 24380278262, 24439696373, 24498514635, 24556732996, 24614351397, 24671369769, 24727788033, 24783606100,
  24838823871, 24893441237, 24947458078, 25000874264, 25053689651, 25105904085, 25157517399, 25208529414, 25258939937, 25308748763,
  25357955673, 25406560432, 25454562793, 25501962493, 25548759253, 25594952778, 25640542757, 25685528862, 25729910747, 25773688048,
  25816860381, 25859427343, 25901388512, 25942743443, 25983491672, 26023632711, 26063166048, 26102091146, 26140407444, 26178114353,
  26215211257, 26251697511, 26287572439, 26322835334, 26357485454, 26391522024, 26424944230, 26457751220, 26489942100, 26521515932,
  26552471730, 26582808459, 26612525030, 26641620296, 26670093045, 26697941998, 26725165800, 26751763011, 26777732096, 26803071412,
  26827779183, 26851856844, 26875305809, 26898127837, 26920324837, 26941898151, 26962849103, 26983178972, 27002889045, 27021980591,
  27040454859, 27058313080, 27075556441, 27092186136, 27108203341, 27123609213, 27138404891, 27152591468, 27166169991, 27179141544,
  27191507246, 27203268087, 27214425013, 27224979059, 27234931216, 27244282482, 27253033979, 27261186609, 27268741229, 27275698706,
  27282059943, 27287825768, 27292996989, 27297574396, 27301558757, 27304950824, 27307751357, 27309961098, 27311580738, 27312610950,
  27313052416, 27312905800, 27312171808, 27310851063, 27308944073, 27306451389, 27303373542, 27299711595, 27295465577, 27290635990,
  27285223316, 27279228016, 27272650529, 27265491274, 27257750648, 27249429028, 27240526733, 27231044097, 27220981431, 27210339025,
  27199117146, 27187316039, 27174935891, 27161976901, 27148439247, 27134323084, 27119628542, 27104355691, 27088504615, 27072075374,
  27055068005, 27037482519, 27019318903, 27000577120, 26981257106, 26961358732, 26940881884, 26919826422, 26898192179, 26875978962,
  26853186552, 26829815216, 26805865625, 26781337377, 26756230129, 26730543422, 26704276767, 26677429735, 26650001775, 26621992305,
  26593401272, 26564228027, 26534471889, 26504132143, 26473208041, 26441698801, 26409603606, 26376921705, 26343652208, 26309794189,
  26275346684, 26240308797, 26204679486, 26168457670, 26131642336, 26094232320, 26056226752, 26017624494, 25978424246, 25938624664,
  25898224357, 25857221887, 25815615888, 25773404821, 25730587096, 25687161070, 25643125045, 25598477400, 25553216323, 25507339944,
  25460846330, 25413733689, 25366000067, 25317643138, 25268660827, 25219050915, 25168810978, 25117938759, 25066431660, 25014287306,
  24961502898, 24908075779, 24854003137, 24799282054, 24743909537, 24687882465, 24631197587, 24573851560, 24515840921, 24457162082,
  24397811338, 24337784814, 24277078634, 24215688619, 24153610428, 24090839547, 24027371277, 23963200723, 23898322784, 23832732132,
  23766423202, 23699390172, 23631627009, 23563127291, 23493884271, 23423890846, 23353139521, 23281622368, 23209330985, 23136256437,
  23062389219, 22987719108, 22912235108, 22835925330, 22758776833, 22680775436, 22601905429, 22522149223, 22441486817, 22359894141,
  22277913664, 22195543646, 22112843926, 22029841749, 21946442695, 21862644961, 21778442458, 21693837612, 21608828563, 21523413430,
  21437590313, 21351352905, 21264703657, 21177640609, 21090161778, 21002265163, 20913944219, 20825192315, 20736016495, 20646423885,
  20556393873, 20465919601, 20375017617, 20283681028, 20191912374, 20099733345, 20007108165, 19914029690, 19820500411, 19726527757,
  19632099522, 19537213276, 19441866550, 19346056867, 19249781708, 19153043626, 19055840073, 18958163295, 18860010636, 18761384684,
  18662282750, 18562712755, 18462661316, 18362109446, 18261065085, 18159525349, 18057580930, 17955057525, 17852035417, 17748511592,
  17644482993, 17539946523, 17434899040, 17329337359, 17223258250, 17116652536, 17009522800, 16901865671, 16793677728, 16684955501,
  16575695466, 16465887858, 16355535245, 16244633942, 16133180220, 16021170267, 15908593756, 15795453243, 15681744759, 15567464245,
  15452607588, 15337170608, 15221149058, 15104538616, 14987327964, 14869519570, 14751108891, 14632091303, 14512462101, 14392216499,
  14271437397, 14150193168, 14028302467, 13905774901, 13782590186, 13658742815, 13534242569, 13409068354, 13283214370, 13156769727,
  13029633226, 12901798679, 12773259802, 12644010152, 12514043164, 12383352154, 12251947411, 12119804765, 11986917086, 11853277049,
  11718895200, 11583745849, 11447821197, 11311131943, 11173651139, 11035427967, 10896415558, 10756585645, 10615929212, 10474436969,
  10332099408, 10188927626, 10044890698, 9899978330, 9754179967, 9607484715, 9459903870, 9311403402, 9161971439, 9011595776,
  8860298137, 8708049353, 8554784023, 8400542675, 8245298815, 8089015308, 7931717989, 7773346675, 7613936765, 7453413837,
  7291799065, 7129063628, 6965186673, 6800152258, 6633936075, 6466512611, 6297862930, 6127963357, 5956789349, 5784317136,
  5610514357, 5435376923, 5258849446, 5080900036, 4901495069, 4720598739, 4538172774, 4354177309, 4168568696, 3981301407,
  3792325990, 3601600873, 3409054053, 3214623572, 3018242223, 2819836280, 2619324817, 2416619133, 2211620342, 2004222492,
  1794294011, 1581693338, 1366257602, 1147796195, 926085163, 700850698, 471757439, 238377758, 0]

private def c171_out : List Nat :=
[0, 179616116, 358635448, 537058001, 714883780, 892112792, 1068745042, 1244780538, 1420219286, 1595061295,
  1769306573, 1942955129, 2116006972, 2288462111, 2460320556, 2631582318, 2802247407, 2972315833, 3141787607, 3310662741,
  3478941245, 3646623131, 3813708410, 3980197093, 4146089192, 4311384718, 4476083682, 4640186095, 4803691968, 4966601312,
  5128914137, 5290630453, 5451750269, 5612273595, 5772200440, 5931530812, 6090264719, 6248402168, 6405943166, 6562887718,
  6719235829, 6874987503, 7030142743, 7184701551, 7338663928, 7492029875, 7644799390, 7796972471, 7948549114, 8099529314,
  8249913064, 8399700356, 8548891180, 8697485525, 8845483378, 8992884723, 9139689543, 9285897818, 9431509528, 9576524648,
  9720943153, 9864765014, 10007990199, 10150618675, 10292650405, 10434085350, 10574923467, 10715164709, 10854809028, 10993856370,
  11132306679, 11270159895, 11407415953, 11544074785, 11680136317, 11815600473, 11950467169, 12084736319, 12218407830, 12351481604,
  12483957537, 12615835519, 12747115433, 12877797157, 13007880559, 13137365502, 13266251840, 13394539417, 13522228070, 13649317643,
  13775807990, 13901698973, 14026990467, 14151682356, 14275774534, 14399266902, 14522159370, 14644451855, 14766144282, 14887236584,
  15007728700, 15127620576, 15246912167, 15365603434, 15483694344, 15601184871, 15718074995, 15834364704, 15950053990, 16065142851,
  16179631293, 16293519326, 16406806965, 16519494231, 16631581152, 16743067760, 16853954093, 16964240193, 17073926107, 17183011888,
  17291497591, 17399383276, 17506669009, 17613354857, 17719440893, 17824927192, 17929813835, 18034100904, 18137788486, 18240876670,
  18343365549, 18445255220, 18546545782, 18647237336, 18747329986, 18846823838, 18945719003, 19044015593, 19141713720, 19238813500,
  19335315050, 19431218488, 19526523934, 19621231510, 19715341340, 19808853547, 19901768256, 19994085593, 20085805685, 20176928660,
  20267454646, 20357383771, 20446716163, 20535451951, 20623591264, 20711134231, 20798080979, 20884431636, 20970186329, 21055345185,
  21139908330, 21223875888, 21307247983, 21390024737, 21472206272, 21553792706, 21634784158, 21715180743, 21794982575, 21874189766,
  21952802429, 22030820680, 22108244632, 22185074394, 22261310073, 22336951772, 22411999591, 22486453626, 22560313968, 22633580708,
  22706253932, 22778333722, 22849820156, 22920713305, 22991013236, 23060720011, 23129833688, 23198354317, 23266281944, 23333616608,
  23400358344, 23466507179, 23532063134, 23597026224, 23661396458, 23725173837, 23788358358, 23850950010, 23912948773, 23974354619,
  24035167512, 24095387409, 24155014257, 24214047995, 24272488552, 24330335848, 24387589793, 24444250287, 24500317221, 24555790474,
  24610669915, 24664955404, 24718646786, 24771743896, 24824246557, 24876154578, 24927467757, 24978185877, 25028308709, 25077836009,
  25126767518, 25175102963, 25222842055, 25269984490, 25316529947, 25362478087, 25407828555, 25452580976, 25496734959, 25540290091,
  25583245939, 25625602052, 25667357955, 25708513152, 25749067122, 25789019322, 25828369181, 25867116103, 25905259464, 25942798611,
  25979732861, 26016061501, 26051783783, 26086898924, 26121406106, 26155304471, 26188593119, 26221271108, 26253337448, 26284791100,
  26315630972, 26345855914, 26375464713, 26404456088, 26432828683, 26460581058, 26487711680, 26514218909, 26540100972, 26565359268,
  26589995177, 26614010061, 26637405623, 26660183716, 26682345631, 26703892639, 26724825969, 26745146857, 26764856520, 26783956159,
  26802446955, 26820330045, 26837606575, 26854277672, 26870344446, 26885807987, 26900669341, 26914929510, 26928589531, 26941650475,
  26954113288, 26965978870, 26977248213, 26987922261, 26998001969, 27007488413, 27016382454, 27024684904, 27032396587, 27039518365,
  27046051024, 27051995330, 27057352031, 27062121856, 27066305515, 27069903729, 27072917199, 27075346577, 27077192496, 27078455601,
  27079136516, 27079235909, 27078754364, 27077692353, 27076050390, 27073828970, 27071029115, 27067650821, 27063694555, 27059160763,
  27054049870, 27048362281, 27042098381, 27035258532, 27027843077, 27019852302, 27011286507, 27002145971, 26992430951, 26982141681,
  26971278375, 26959841188, 26947830288, 26935245822, 26922087913, 26908356663, 26894052110, 26879174310, 26863723293, 26847699065,
  26831101610, 26813930887, 26796186829, 26777869345, 26758978279, 26739513489, 26719474808, 26698862044, 26677674976, 26655913359,
  26633577433, 26610667836, 26587184142, 26563125984, 26538492879, 26513284314, 26487499836, 26461138872, 26434200817, 26406685593,
  26378592529, 26349920921, 26320670034, 26290839099, 26260427314, 26229433841, 26197857908, 26165698605, 26132954988, 26099626074,
  26065710947, 26031208547, 25996117775, 25960437600, 25924166840, 25887304607, 25849849745, 25811800939, 25773156828, 25733916006,
  25694077020, 25653638489, 25612598859, 25570956527, 25528709835, 25485857073, 25442396607, 25398326612, 25353645205, 25308350443,
  25262440522, 25215913476, 25168766970, 25120998919, 25072607094, 25023589064, 24973942562, 24923664983, 24872753943, 24821206638,
  24769020404, 24716192424, 24662719775, 24608599458, 24553828350, 24498403196, 24442320651, 24385577249, 24328169403, 24270093406,
  24211345385, 24151921464, 24091817467, 24031029056, 23969551721, 23907380770, 23844511313, 23780938257, 23716656283, 23651659837,
  23585943108, 23519500076, 23452324335, 23384409155, 23315747451, 23246331749, 23176154145, 23105206263, 23033479198, 22960963477,
  22887648913, 22813524550, 22738578545, 22662798009, 22586168819, 22508675332, 22430300037, 22351023024, 22270820338, 22190231582,
  22109255025, 22027888927, 21946193127, 21864194871, 21781799738, 21699005924, 21615807342, 21532206416, 21448201287, 21363790074,
  21278970878, 21193737391, 21108092064, 21022032936, 20935558026, 20848665332, 20761348308, 20673600325, 20585428425, 20496839735,
  20407813644, 20318343293, 20228445229, 20138112561, 20047347828, 19956172719, 19864551459, 19772476904, 19679951546, 19586982812,
  19493558497, 19399676171, 19305333366, 19210527604, 19115256365, 19019522204, 18923322571, 18826649713, 18729500974, 18631878942,
  18533780928, 18435214853, 18336167334, 18236619385, 18136578944, 18036043128, 17935102630, 17833583146, 17731564959, 17629045054,
  17526020376, 17422487826, 17318444263, 17213886502, 17108811314, 17003209520, 16897083705, 16790430497, 16683246475, 16575528168,
  16467272054, 16358468366, 16249119674, 16139222292, 16028772491, 15917766458, 15806193868, 15694057276, 15581352713, 15468076119,
  15354223382, 15239790323, 15124772693, 15009166172, 14892959441, 14776154968, 14658748210, 14540734543, 14422109262, 14302867580,
  14183092398, 14062852089, 13941965308, 13820441663, 13698260868, 13575417417, 13451921092, 13327750797, 13202900733, 13077460010,
  12951327429, 12824496802, 12696961846, 12568716116, 12439753049, 12310065960, 12179665138, 12048526413, 11916642654, 11784006537,
  11650628608, 11516483178, 11381562447, 11245877114, 11109400230, 10972180979, 10834172491, 10695346499, 10555693986, 10415205663,
  10273872022, 10131704160, 9988671153, 9844762706, 9699968264, 9554276933, 9407700008, 9260203461, 9111775419, 8962403676,
  8812109957, 8660865093, 8508603683, 8355366255, 8201126316, 8045846729, 7889553331, 7732185938, 7573779949, 7414260942,
  7253650091, 7091918575, 6929045540, 6765015045, 6599802782, 6433383238, 6265737477, 6096841824, 5926671737, 5755203444,
  5582404585, 5408271071, 5232747515, 5055802026, 4877400979, 4697508570, 4516086525, 4333094980, 4148490287, 3962226918,
  3774255422, 3584534226, 3392991326, 3199564766, 3004187338, 2806785316, 2607277774, 2405576011, 2201581140, 1995187210,
  1786262650, 1574665897, 1360234081, 1142776594, 922069483, 697838938, 469749599, 237373838, 0]

private def c172_m0 : List Nat :=
[0, 178072064, 355552434, 532441133, 708738183, 884443608, 1059557431, 1234079676, 1408010367, 1581349529,
  1754097187, 1926253365, 2097818088, 2268791382, 2439173272, 2608963783, 2778162941, 2946770771, 3114787298, 3282212548,
  3449046546, 3615289317, 3780940886, 3946001278, 4110470517, 4274348627, 4437635632, 4600331555, 4762436419, 4923950247,
  5084873061, 5245204882, 5404945730, 5564095626, 5722654589, 5880622637, 6037999788, 6194786058, 6350981464, 6506586020,
  6661599739, 6816022634, 6969854717, 7123095997, 7275746483, 7427806182, 7579275099, 7730153239, 7880440604, 8030137195,
  8179243011, 8327758048, 8475682302, 8623015765, 8769758429, 8915910281, 9061471308, 9206441494, 9350820819, 9494609262,
  9637806798, 9780413400, 9922429038, 10063853678, 10204687283, 10344929813, 10484581224, 10623641469, 10762110496, 10899988249,
  11037274669, 11173969691, 11310073247, 11445585263, 11580505659, 11714834352, 11848571252, 11981716264, 12114269286, 12246230210,
  12377598921, 12508375297, 12638559209, 12768150518, 12897149078, 13025554733, 13153367336, 13280586748, 13407212839, 13533245488,
  13658684584, 13783530027, 13907781725, 14031439592, 14154503552, 14276973535, 14398849479, 14520131327, 14640819032, 14760912551,
  14880411849, 14999316897, 15117627673, 15235344161, 15352466350, 15468994236, 15584927820, 15700267109, 15815012116, 15929162858,
  16042719357, 16155681642, 16268049746, 16379823707, 16491003569, 16601589380, 16711581191, 16820979059, 16929783045, 17037993213,
  17145609631, 17252632371, 17359061508, 17464897121, 17570139292, 17674788106, 17778843652, 17882306021, 17985175308, 18087451609,
  18189135025, 18290225658, 18390723612, 18490628993, 18589941913, 18688662482, 18786790813, 18884327020, 18981271219, 19077623527,
  19173384063, 19268552947, 19363130299, 19457116242, 19550510899, 19643314393, 19735526848, 19827148388, 19918179139, 20008619225,
  20098468771, 20187727903, 20276396745, 20364475422, 20451964057, 20538862774, 20625171695, 20710890943, 20796020638, 20880560900,
  20964511847, 21047873597, 21130646265, 21212829965, 21294424809, 21375430907, 21455848367, 21535677295, 21614917798, 21693569985,
  21771633962, 21849109833, 21925997697, 22002297651, 22078009787, 22153134195, 22227670959, 22301620162, 22374981884, 22447756199,
  22519943177, 22591542882, 22662555374, 22732980708, 22802818932, 22872070090, 22940734220, 23008811354, 23076301518, 23143204731,
  23209521007, 23275250353, 23340392768, 23404948248, 23468916780, 23532298345, 23595092915, 23657300455, 23718920921, 23779954261,
  23840400414, 23900259310, 23959530871, 24018215008, 24076311624, 24133820611, 24190741851, 24247075215, 24302820565, 24357977752,
  24412546613, 24466526976, 24519918656, 24572721454, 24624935160, 24676559550, 24727594387, 24778039420, 24827894382, 24877158993,
  24925832957, 24973915962, 25021407680, 25068307765, 25114615856, 25160331571, 25205454512, 25249984259, 25293920375, 25337262400,
  25380009855, 25422162237, 25463719021, 25504679656, 25545043567, 25584810153, 25623978786, 25662548808, 25700519532, 25737890239,
  25774660179, 25810828566, 25846394578, 25881357354, 25915715993, 25949469549, 25982617032, 26015157402, 26047089566, 26078412373,
  26109124612, 26139225003, 26168712192, 26197584742, 26225841124, 26253479702, 26280498711, 26306899518, 26332683473, 26357851908,
  26382406136, 26406347812, 26429678739, 26452400159, 26474513299, 26496019342, 26516919478, 26537214880, 26556906703, 26575996084,
  26594484117, 26612371904, 26629660529, 26646351058, 26662444539, 26677941977, 26692844331, 26707152596, 26720867804, 26733990859,
  26746522621, 26758464041, 26769816024, 26780579486, 26790755462, 26800344774, 26809348197, 26817766517, 26825600558, 26832851068,
  26839518776, 26845604394, 26851108615, 26856032112, 26860375571, 26864139657, 26867324988, 26869932162, 26871961788, 26873414457,
  26874290802, 26874591374, 26874316612, 26873466997, 26872042992, 26870045583, 26867474738, 26864330891, 26860614456, 26856325828,
  26851465381, 26846033468, 26840030422, 26833456556, 26826312126, 26818597404, 26810312638, 26801458057, 26792033867, 26782040253,
  26771477342, 26760345276, 26748644173, 26736374130, 26723535221, 26710127459, 26696150873, 26681605467, 26666491223, 26650808098,
  26634556026, 26617734916, 26600344653, 26582385056, 26563855959, 26544757173, 26525088480, 26504849639, 26484040380, 26462660918,
  26440711864, 26418192771, 26395103251, 26371442799, 26347210882, 26322407027, 26297030640, 26271081098, 26244558299, 26217461554,
  26189790141, 26161543306, 26132720263, 26103320191, 26073342235, 26042785605, 26011649376, 25979932586, 25947634236, 25914753394,
  25881288985, 25847239894, 25812605075, 25777383331, 25741573759, 25705175188, 25668186289, 25630605688, 25592431967, 25553663659,
  25514299372, 25474337540, 25433776547, 25392614726, 25350850356, 25308481791, 25265507197, 25221924682, 25177732294, 25132928218,
  25087510480, 25041476738, 24994824899, 24947552729, 24899657789, 24851137806, 24801990169, 24752212489, 24701801959, 24650755910,
  24599071521, 24546745866, 24493775945, 24440158633, 24385890674, 24330968722, 24275389313, 24219148859, 24162243656, 24104669833,
  24046423518, 23987500539, 23927896563, 23867607086, 23806627424, 23744952696, 23682577818, 23619497482, 23555706146, 23491198012,
  23425967076, 23360006948, 23293310916, 23225871917, 23157682499, 23088734784, 23019020424, 22948530543, 22877255703, 22805185754,
  22732309783, 22658615993, 22584091548, 22508722384, 22432492928, 22355385746, 22277381020, 22198454909, 22119144434, 22039447889,
  21959363543, 21878889656, 21798086067, 21716980022, 21635477100, 21553575498, 21471269127, 21388560412, 21305447494, 21221928493,
  21138001508, 21053660232, 20968907116, 20883740199, 20798157500, 20712157017, 20625732204, 20538876432, 20451596743, 20363900264,
  20275766384, 20187188244, 20098182391, 20008741934, 19918869412, 19828586514, 19737857465, 19646675121, 19555041974, 19462965451,
  19370433347, 19277443232, 19183992638, 19090079087, 18995700059, 18900858109, 18805550687, 18709770040, 18613513512, 18516783691,
  18419577889, 18321904025, 18223748718, 18125092980, 18025944751, 17926301146, 17826252859, 17725625586, 17624499610, 17522871916,
  17420739449, 17318099110, 17214947758, 17111282208, 17007099231, 16902389649, 16797156045, 16691395048, 16585103237, 16478277142,
  16370913239, 16263001763, 16154545282, 16045540111, 15935982521, 15825868699, 15715188320, 15603943939, 15492131587, 15379747205,
  15266786680, 15153245832, 15039120413, 14924406103, 14809091583, 14693179321, 14576664774, 14459543318, 14341810248, 14223460777,
  14104577806, 13985229708, 13865235139, 13744603705, 13623315121, 13501363882, 13378759768, 13255481685, 13131523832, 13006975321,
  12881734951, 12755796535, 12629153790, 12501800271, 12373729415, 12244934537, 12115425926, 11985179412, 11854187865, 11722443960,
  11589958242, 11456705023, 11322676503, 11187883381, 11052298709, 10915971669, 10778855392, 10640921611, 10502161310, 10362565199,
  10222123769, 10080848118, 9938707322, 9795691086, 9651788855, 9506989735, 9361305022, 9214700686, 9067164855, 8918685323,
  8769283815, 8618931163, 8467561964, 8315216747, 8161869019, 8007481643, 7852080456, 7695605274, 7538091496, 7379464700,
  7219746060, 7058906755, 6896925932, 6733787649, 6569467598, 6403940265, 6237186716, 6069183275, 5899905399, 5729329317,
  5557422670, 5384181367, 5209550022, 5033496744, 4855987909, 4676987711, 4496457878, 4314358544, 4130646063, 3945274905,
  3758195620, 3569366635, 3378715946, 3186181597, 2991696380, 2795186569, 2596571238, 2395761686, 2192659027, 1987157309,
  1779124960, 1568420418, 1354880814, 1138315538, 918500638, 695162304, 467965176, 236481626, 0]

private def c172_out : List Nat :=
[0, 178067489, 355543299, 532427453, 708719974, 884420885, 1059530210, 1234047973, 1407974198, 1581308909,
  1754052131, 1926203890, 2097764210, 2268733117, 2439110636, 2608896792, 2778091611, 2946695119, 3114707341, 3282128302,
  3448958027, 3615196542, 3780843872, 3945900041, 4110365074, 4274238995, 4437521828, 4600213596, 4762314323, 4923824031,
  5084742742, 5245070477, 5404807257, 5563953102, 5722508031, 5880472063, 6037845216, 6194627506, 6350818949, 6506419560,
  6661429352, 6815848338, 6969676530, 7122913937, 7275560568, 7427616430, 7579081529, 7729955869, 7880239453, 8029932281,
  8179034352, 8327545663, 8475466209, 8622795983, 8769534976, 8915683177, 9061240571, 9206207142, 9350582872, 9494367738,
  9637561717, 9780164781, 9922176900, 10063598040, 10204428164, 10344667232, 10484315201, 10623372022, 10761837645, 10899712013,
  11036995067, 11173686743, 11309786972, 11445295680, 11580212789, 11714538214, 11848271866, 11981413649, 12113963462, 12245921197,
  12377286739, 12508059965, 12638240747, 12767828946, 12896824416, 13025227000, 13153036552, 13280252933, 13406876014, 13532905673,
  13658341799, 13783184291, 13907433058, 14031088015, 14154149085, 14276616198, 14398489292, 14519768311, 14640453206, 14760543936,
  14880040465, 14998942765, 15117250813, 15234964593, 15352084095, 15468609314, 15584540251, 15699876914, 15814619315, 15928767471,
  16042321405, 16155281145, 16267646724, 16379418181, 16490595559, 16601178906, 16711168274, 16820563720, 16929365303, 17037573089,
  17145187145, 17252207544, 17358634360, 17464467672, 17569707563, 17674354118, 17778407425, 17881867576, 17984734664, 18087008788,
  18188690047, 18289778543, 18390274381, 18490177666, 18589488510, 18688207024, 18786333320, 18883867512, 18980809716, 19077160050,
  19172918632, 19268085582, 19362661021, 19456645071, 19550037855, 19642839496, 19735050118, 19826669846, 19917698805, 20008137119,
  20097984914, 20187242314, 20275909445, 20363986430, 20451473394, 20538370460, 20624677751, 20710395388, 20795523492, 20880062183,
  20964011579, 21047371798, 21130142955, 21212325164, 21293918537, 21374923184, 21455339213, 21535166730, 21614405841, 21693056656,
  21771119281, 21848593819, 21925480370, 22001779031, 22077489894, 22152613047, 22227148576, 22301096564, 22374457090, 22447230229,
  22519416050, 22591014618, 22662025993, 22732450228, 22802287373, 22871537471, 22940200561, 23008276674, 23075765836, 23142668066,
  23208983378, 23274711779, 23339853269, 23404407843, 23468375488, 23531756185, 23594549906, 23656756615, 23718376269, 23779408816,
  23839854195, 23899712336, 23958983160, 24017666579, 24075762496, 24133270802, 24190191380, 24246524101, 24302268826, 24357425406,
  24411993680, 24465973474, 24519364603, 24572166868, 24624380060, 24676003954, 24727038313, 24777482886, 24827337407, 24876601595,
  24925275154, 24973357772, 25020849121, 25067748855, 25114056612, 25159772012, 25204894655, 25249424123, 25293359977, 25336701758,
  25379448987, 25421601160, 25463157752, 25504118214, 25544481969, 25584248417, 25623416929, 25661986847, 25699957484, 25737328122,
  25774098010, 25810266363, 25845832358, 25880795134, 25915153790, 25948907380, 25982054914, 26014595352, 26046527601, 26077850510,
  26108562867, 26138663393, 26168150734, 26197023453, 26225280021, 26252918801, 26279938029, 26306339072, 26332123279, 26357291982,
  26381846495, 26405788472, 26429119715, 26451841468, 26473954957, 26495461364, 26516361880, 26536657678, 26556349912, 26575439720,
  26593928195, 26611816439, 26629105536, 26645796552, 26661890535, 26677388490, 26692291376, 26706600188, 26720315957, 26733439587,
  26745971939, 26757913963, 26769266565, 26780030660, 26790207283, 26799797256, 26808801354, 26817220363, 26825055106, 26832306332,
  26838974770, 26845061132, 26850566110, 26855490378, 26859834620, 26863599503, 26866785644, 26869393641, 26871424103, 26872877621,
  26873754828, 26874056275, 26873782401, 26872933687, 26871510594, 26869514110, 26866944202, 26863801304, 26860085831, 26855798177,
  26850938716, 26845507802, 26839505767, 26832932923, 26825789528, 26818075852, 26809792144, 26800938632, 26791515523, 26781523002,
  26770961195, 26759830244, 26748130268, 26735861363, 26723023603, 26709617001, 26695641586, 26681097362, 26665984311, 26650302390,
  26634051533, 26617231648, 26599842621, 26581884270, 26563356431, 26544258912, 26524591497, 26504353944, 26483545984, 26462167831,
  26440220096, 26417702332, 26394614151, 26370955048, 26346724490, 26321922004, 26296546996, 26270598843, 26244077443, 26216982106,
  26189312111, 26161066704, 26132245098, 26102846472, 26072869972, 26042314807, 26011180052, 25979464745, 25947167888, 25914288548,
  25880825650, 25846778079, 25812144789, 25776924583, 25741116557, 25704719541, 25667732206, 25630153178, 25591981038, 25553214320,
  25513851631, 25473891406, 25433332029, 25392171832, 25350409094, 25308042169, 25265069224, 25221488366, 25177297643, 25132495240,
  25087079183, 25041047131, 24994396990, 24947126525, 24899233298, 24850715035, 24801569127, 24751793184, 24701384398, 24650340100,
  24598657470, 24546333582, 24493365435, 24439749905, 24385483735, 24330563580, 24274985975, 24218747332, 24161843948, 24104271951,
  24046027469, 23987106330, 23927504201, 23867216579, 23806238778, 23744565918, 23682192915, 23619114461, 23555325013, 23490818775,
  23425589741, 23359631522, 23292937406, 23225500330, 23157312842, 23088367063, 23018654645, 22948166713, 22876893828, 22804825841,
  22731951838, 22658260023, 22583737559, 22508370382, 22432142919, 22355037736, 22277035015, 22198110916, 22118802452, 22039107919,
  21959025585, 21878553710, 21797752133, 21716648100, 21635147189, 21553247598, 21470943239, 21388236536, 21305125630, 21221608640,
  21137683667, 21053344402, 20968593297, 20883428392, 20797847704, 20711849232, 20625426431, 20538572671, 20451294994, 20363600527,
  20275468659, 20186892531, 20097888690, 20008450245, 19918579734, 19828298848, 19737571811, 19646391479, 19554760344, 19462685833,
  19370155741, 19277167638, 19183719056, 19089807517, 18995430501, 18900590562, 18805285152, 18709506517, 18613252001, 18516524192,
  18419320401, 18321648549, 18223495253, 18124841527, 18025695309, 17926053716, 17826007440, 17725382178, 17624258214, 17522632532,
  17420502077, 17317863750, 17214714410, 17111050872, 17006869907, 16902162336, 16796930744, 16691171759, 16584881960, 16478057876,
  16370695985, 16262786520, 16154332050, 16045328891, 15935773312, 15825661502, 15714983134, 15603740764, 15491930424, 15379548053,
  15266589539, 15153050703, 15038927296, 14924214998, 14808902490, 14692992240, 14576479705, 14459360261, 14341629203, 14223281744,
  14104400785, 13985054699, 13865062141, 13744432719, 13623146147, 13501196919, 13378594816, 13255318744, 13131362903, 13006816403,
  12881578045, 12755641641, 12629000908, 12501649401, 12373580557, 12244787690, 12115281091, 11985036589, 11854047053, 11722305159,
  11589821453, 11456570246, 11322543738, 11187752627, 11052169966, 10915844938, 10778730673, 10640798904, 10502040614, 10362446514,
  10222007096, 10080733457, 9938594673, 9795580449, 9651680230, 9506883121, 9361200419, 9214598095, 9067064275, 8918586755,
  8769187259, 8618836618, 8467469431, 8315126226, 8161780510, 8007395146, 7851995971, 7695522800, 7538011033, 7379386249,
  7219669620, 7058832327, 6896853515, 6733717243, 6569399203, 6403873882, 6237122344, 6069120914, 5899845049, 5729270979,
  5557366343, 5384127052, 5209497718, 5033446452, 4855939628, 4676941442, 4496413620, 4314316298, 4130605828, 3945236682,
  3758159409, 3569332436, 3378683759, 3186151422, 2991668217, 2795160418, 2596547099, 2395739559, 2192638911, 1987139204,
  1779108867, 1568406337, 1354868744, 1138305480, 918492591, 695156269, 467961153, 236479615, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 598 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 468 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 101868591 102658270 1000000 tailC_130_1024 468 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 320456347256 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    320456347256 * 789679 ^ 100 ≤ 18 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 18 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 598, (runPrimalTours 598 130 1024 100 (gsInitList180 598)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 598) (b := 130) (epsP := 1024) (s_sub_b := 468) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 101868591) (bp := 102658270) (p := 789679) (q := 1000000)
    (D := 1000000000) (A := 320456347256) (B := 18) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 598 170 44000 8 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 428) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 598 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 427) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 598 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 426) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 598 172 44000 5 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 426) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 598 172 44000 19 c171_out = c172_out := by
  have ha0 : runPrimalTours 598 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 598 172 44000 19 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 598 172 44000 t c171_out) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 598 172 44000 14 5 c171_out).trans
        ((congrArg (runPrimalTours 598 172 44000 5) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 598 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 598 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 178067030 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 598 W14_D_FIN W14_EPS_172 (runCone 598 w14OuterCone c172_out) = 178067030 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 178067030 D24 (2017063 * 2017063) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 598 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 598 598 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 598 598 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 598, (gsSchedUQ24_180 598 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 598 w14OuterStages = (runPrimalTours 598 172 W14_EPS_172 19 (runPrimalTours 598 171 W14_EPS_172 3 (runPrimalTours 598 170 W14_EPS_172 8 (runPrimalTours 598 130 W14_EPS_PRE 100 (gsInitList180 598))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 598 w14OuterStages = (runPrimalTours 598 172 44000 19 (runPrimalTours 598 171 44000 3 (runPrimalTours 598 170 44000 8 (runPrimalTours 598 130 1024 100 (gsInitList180 598))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 598, (runPrimalTours 598 170 44000 8 (runPrimalTours 598 130 1024 100 (gsInitList180 598))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h_stage0_le r hr
  have h2 : ∀ r ≤ 598, (runPrimalTours 598 171 44000 3 (runPrimalTours 598 170 44000 8 (runPrimalTours 598 130 1024 100 (gsInitList180 598)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 598 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 598) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 598) (le_refl 598)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 598) (le_refl 598)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 178067030 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 598 W14_D_FIN W14_EPS_172
            (runCone 598 w14OuterCone (gsSchedUQ24_180 598 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 598 W14_D_FIN W14_EPS_172 (runCone 598 w14OuterCone c172_out) := hmono_n
      _ = 178067030 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((178067030 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2017063 * 2017063 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
