import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 566` Hermite Multiplier (`gamma = 1525489 / 10000 = 152.548900`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x3 -> 170x5 -> 171x1 -> 172x22` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `168694392` (`gamma_exact = 152.548817 <= 152.548900`).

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
def W14_GAMMA_NUM : Nat := 1525489
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 5 W14_EPS_172
  , .primal 171 1 W14_EPS_172
  , .primal 172 22 W14_EPS_172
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
[0, 1427126720, 2849201664, 4266224832, 5678196224, 7085115840, 8486983680, 9883799744, 11275564032, 12662276544,
  14043937280, 15420546240, 16792103424, 18158608832, 19520062464, 20876464320, 22227814400, 23574112704, 24915359232, 26251553984,
  27582696960, 28908788160, 30229827584, 31545815232, 32856751104, 34162635200, 35463467520, 36759248064, 38049976832, 39335653824,
  40616279040, 41891852480, 43162374144, 44427844032, 45688262144, 46943628480, 48193943040, 49439205824, 50679416832, 51914576064,
  53144683520, 54369739200, 55589743104, 56804695232, 58014595584, 59219444160, 60419240960, 61613985984, 62803679232, 63988320704,
  65167910400, 66342448320, 67511934464, 68676368832, 69835751424, 70990082240, 72139361280, 73283588544, 74422764032, 75556887744,
  76685959680, 77809979840, 78928948224, 80042864832, 81151729664, 82255542720, 83354304000, 84448013504, 85536671232, 86620277184,
  87698831360, 88772333760, 89840784384, 90904183232, 91962530304, 93015825600, 94064069120, 95107260864, 96145400832, 97178489024,
  98206525440, 99229510080, 100247442944, 101260324032, 102268153344, 103270930880, 104268656640, 105261330624, 106248952832, 107231523264,
  108209041920, 109181508800, 110148923904, 111111287232, 112068598784, 113020858560, 113968066560, 114910222784, 115847327232, 116779379904,
  117706380800, 118628329920, 119545227264, 120457072832, 121363866624, 122265608640, 123162298880, 124053937344, 124940524032, 125822058944,
  126698542080, 127569973440, 128436353024, 129297680832, 130153956864, 131005181120, 131851353600, 132692474304, 133528543232, 134359560384,
  135185525760, 136006439360, 136822301184, 137633111232, 138438869504, 139239576000, 140035230720, 140825833664, 141611384832, 142391884224,
  143167331840, 143937727680, 144703071744, 145463364032, 146218604544, 146968793280, 147713930240, 148454015424, 149189048832, 149919030464,
  150643960320, 151363838400, 152078664704, 152788439232, 153493161984, 154192832960, 154887452160, 155577019584, 156261535232, 156940999104,
  157615411200, 158284771520, 158949080064, 159608336832, 160262541824, 160911695040, 161555796480, 162194846144, 162828844032, 163457790144,
  164081684480, 164700527040, 165314317824, 165923056832, 166526744064, 167125379520, 167718963200, 168307495104, 168890975232, 169469403584,
  170042780160, 170611104960, 171174377984, 171732599232, 172285768704, 172833886400, 173376952320, 173914966464, 174447928832, 174975839424,
  175498698240, 176016505280, 176529260544, 177036964032, 177539615744, 178037215680, 178529763840, 179017260224, 179499704832, 179977097664,
  180449438720, 180916728000, 181378965504, 181836151232, 182288285184, 182735367360, 183177397760, 183614376384, 184046303232, 184473178304,
  184895001600, 185311773120, 185723492864, 186130160832, 186531777024, 186928341440, 187319854080, 187706314944, 188087724032, 188464081344,
  188835386880, 189201640640, 189562842624, 189918992832, 190270091264, 190616137920, 190957132800, 191293075904, 191623967232, 191949806784,
  192270594560, 192586330560, 192897014784, 193202647232, 193503227904, 193798756800, 194089233920, 194374659264, 194655032832, 194930354624,
  195200624640, 195465842880, 195726009344, 195981124032, 196231186944, 196476198080, 196716157440, 196951065024, 197180920832, 197405724864,
  197625477120, 197840177600, 198049826304, 198254423232, 198453968384, 198648461760, 198837903360, 199022293184, 199201631232, 199375917504,
  199545152000, 199709334720, 199868465664, 200022544832, 200171572224, 200315547840, 200454471680, 200588343744, 200717164032, 200840932544,
  200959649280, 201073314240, 201181927424, 201285488832, 201383998464, 201477456320, 201565862400, 201649216704, 201727519232, 201800769984,
  201868968960, 201932116160, 201990211584, 202043255232, 202091247104, 202134187200, 202172075520, 202204912064, 202232696832, 202255429824,
  202273111040, 202285740480, 202293318144, 202295844032, 202293318144, 202285740480, 202273111040, 202255429824, 202232696832, 202204912064,
  202172075520, 202134187200, 202091247104, 202043255232, 201990211584, 201932116160, 201868968960, 201800769984, 201727519232, 201649216704,
  201565862400, 201477456320, 201383998464, 201285488832, 201181927424, 201073314240, 200959649280, 200840932544, 200717164032, 200588343744,
  200454471680, 200315547840, 200171572224, 200022544832, 199868465664, 199709334720, 199545152000, 199375917504, 199201631232, 199022293184,
  198837903360, 198648461760, 198453968384, 198254423232, 198049826304, 197840177600, 197625477120, 197405724864, 197180920832, 196951065024,
  196716157440, 196476198080, 196231186944, 195981124032, 195726009344, 195465842880, 195200624640, 194930354624, 194655032832, 194374659264,
  194089233920, 193798756800, 193503227904, 193202647232, 192897014784, 192586330560, 192270594560, 191949806784, 191623967232, 191293075904,
  190957132800, 190616137920, 190270091264, 189918992832, 189562842624, 189201640640, 188835386880, 188464081344, 188087724032, 187706314944,
  187319854080, 186928341440, 186531777024, 186130160832, 185723492864, 185311773120, 184895001600, 184473178304, 184046303232, 183614376384,
  183177397760, 182735367360, 182288285184, 181836151232, 181378965504, 180916728000, 180449438720, 179977097664, 179499704832, 179017260224,
  178529763840, 178037215680, 177539615744, 177036964032, 176529260544, 176016505280, 175498698240, 174975839424, 174447928832, 173914966464,
  173376952320, 172833886400, 172285768704, 171732599232, 171174377984, 170611104960, 170042780160, 169469403584, 168890975232, 168307495104,
  167718963200, 167125379520, 166526744064, 165923056832, 165314317824, 164700527040, 164081684480, 163457790144, 162828844032, 162194846144,
  161555796480, 160911695040, 160262541824, 159608336832, 158949080064, 158284771520, 157615411200, 156940999104, 156261535232, 155577019584,
  154887452160, 154192832960, 153493161984, 152788439232, 152078664704, 151363838400, 150643960320, 149919030464, 149189048832, 148454015424,
  147713930240, 146968793280, 146218604544, 145463364032, 144703071744, 143937727680, 143167331840, 142391884224, 141611384832, 140825833664,
  140035230720, 139239576000, 138438869504, 137633111232, 136822301184, 136006439360, 135185525760, 134359560384, 133528543232, 132692474304,
  131851353600, 131005181120, 130153956864, 129297680832, 128436353024, 127569973440, 126698542080, 125822058944, 124940524032, 124053937344,
  123162298880, 122265608640, 121363866624, 120457072832, 119545227264, 118628329920, 117706380800, 116779379904, 115847327232, 114910222784,
  113968066560, 113020858560, 112068598784, 111111287232, 110148923904, 109181508800, 108209041920, 107231523264, 106248952832, 105261330624,
  104268656640, 103270930880, 102268153344, 101260324032, 100247442944, 99229510080, 98206525440, 97178489024, 96145400832, 95107260864,
  94064069120, 93015825600, 91962530304, 90904183232, 89840784384, 88772333760, 87698831360, 86620277184, 85536671232, 84448013504,
  83354304000, 82255542720, 81151729664, 80042864832, 78928948224, 77809979840, 76685959680, 75556887744, 74422764032, 73283588544,
  72139361280, 70990082240, 69835751424, 68676368832, 67511934464, 66342448320, 65167910400, 63988320704, 62803679232, 61613985984,
  60419240960, 59219444160, 58014595584, 56804695232, 55589743104, 54369739200, 53144683520, 51914576064, 50679416832, 49439205824,
  48193943040, 46943628480, 45688262144, 44427844032, 43162374144, 41891852480, 40616279040, 39335653824, 38049976832, 36759248064,
  35463467520, 34162635200, 32856751104, 31545815232, 30229827584, 28908788160, 27582696960, 26251553984, 24915359232, 23574112704,
  22227814400, 20876464320, 19520062464, 18158608832, 16792103424, 15420546240, 14043937280, 12662276544, 11275564032, 9883799744,
  8486983680, 7085115840, 5678196224, 4266224832, 2849201664, 1427126720, 0]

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
[0, 204266358, 407813187, 610640493, 812748282, 1014136560, 1214805333, 1414754608, 1613984392, 1812494691,
  2010285512, 2207356863, 2403708751, 2599341184, 2794254169, 2988447714, 3181921828, 3374676518, 3566711792, 3758027658,
  3948624125, 4138501200, 4327658892, 4516097208, 4703816156, 4890815745, 5077095981, 5262656872, 5447498425, 5631620647,
  5815023545, 5997707125, 6179671393, 6360916354, 6541442013, 6721248374, 6900335441, 7078703217, 7256351705, 7433280906,
  7609490821, 7784981451, 7959752794, 8133804848, 8307137609, 8479751074, 8651645237, 8822820090, 8993275625, 9163011831,
  9332028697, 9500326209, 9667904352, 9834763109, 10000902463, 10166322395, 10331022886, 10495003915, 10658265462, 10820807505,
  10982630022, 11143732991, 11304116390, 11463780196, 11622724387, 11780948941, 11938453835, 12095239047, 12251304556, 12406650341,
  12561276381, 12715182656, 12868369146, 13020835834, 13172582701, 13323609730, 13473916906, 13623504213, 13772371637, 13920519166,
  14067946787, 14214654490, 14360642265, 14505910104, 14650458000, 14794285947, 14937393941, 15079781979, 15221450059, 15362398181,
  15502626345, 15642134555, 15780922814, 15918991128, 16056339504, 16192967951, 16328876479, 16464065100, 16598533827, 16732282675,
  16865311659, 16997620798, 17129210110, 17260079616, 17390229338, 17519659299, 17648369523, 17776360037, 17903630867, 18030182042,
  18156013591, 18281125545, 18405517936, 18529190796, 18652144158, 18774378057, 18895892528, 19016687608, 19136763333, 19256119741,
  19374756870, 19492674758, 19609873445, 19726352969, 19842113371, 19957154690, 20071476966, 20185080239, 20297964549, 20410129936,
  20521576439, 20632304097, 20742312948, 20851603030, 20960174380, 21068027035, 21175161029, 21281576397, 21387273171, 21492251384,
  21596511065, 21700052242, 21802874942, 21904979190, 22006365008, 22107032416, 22206981431, 22306212069, 22404724342, 22502518259,
  22599593827, 22695951047, 22791589919, 22886510438, 22980712595, 23074196376, 23166961764, 23259008736, 23350337265, 23440947317,
  23530838853, 23620011829, 23708466194, 23796201890, 23883218852, 23969517007, 24055096276, 24139956571, 24224097794, 24307519840,
  24390222592, 24472205924, 24553469699, 24634013768, 24713837969, 24792942128, 24871326056, 24948989550, 25025932389, 25102154334,
  25177655165, 25252434681, 25326492697, 25399829044, 25472443570, 25544336138, 25615506632, 25685954947, 25755680992, 25824684691,
  25892965982, 25960524816, 26027361158, 26093474986, 26158866290, 26223535071, 26287481344, 26350705134, 26413206476, 26474985417,
  26536042014, 26596376334, 26655988452, 26714878453, 26773046431, 26830492489, 26887216735, 26943219288, 26998500272, 27053059819,
  27106898067, 27160015161, 27212411252, 27264086495, 27315041051, 27365275086, 27414788770, 27463582277, 27511655786, 27559009478,
  27605643542, 27651558181, 27696753597, 27741229996, 27784987583, 27828026564, 27870347145, 27911949532, 27952833931, 27993000551,
  28032449600, 28071181284, 28109195806, 28146493367, 28183074165, 28218938394, 28254086246, 28288517909, 28322233565, 28355233392,
  28387517564, 28419086249, 28449939609, 28480077800, 28509500972, 28538209271, 28566202836, 28593481799, 28620046282, 28645896398,
  28671032251, 28695453937, 28719161540, 28742155135, 28764434785, 28786000541, 28806852443, 28826990519, 28846414783, 28865125236,
  28883121866, 28900404648, 28916973538, 28932828479, 28947969396, 28962396198, 28976108776, 28989107003, 29001390734, 29012959802,
  29023814021, 29033953184, 29043377062, 29052085404, 29060077934, 29067354351, 29073914331, 29079757521, 29084883541, 29089291984,
  29092982411, 29095954355, 29098207315, 29099740757, 29100554112, 29100646774, 29100018099, 29098667401, 29096593954, 29093796986,
  29090275681, 29086029173, 29081056545, 29075356826, 29068928988, 29061771941, 29053884532, 29045265538, 29035913664, 29025827535,
  29015005691, 29003446582, 28991148556, 28978109852, 28964328589, 28949802750, 28934530165, 28918508490, 28901735170, 28884212329,
  28865942134, 28846926633, 28827167712, 28806667305, 28785427307, 28763450297, 28740737493, 28717290722, 28693111773, 28668202398,
  28642564312, 28616199192, 28589108679, 28561294375, 28532757799, 28503500480, 28473523908, 28442829535, 28411418776, 28379293008,
  28346453522, 28312901619, 28278638561, 28243665572, 28207983838, 28171594456, 28134498534, 28096697142, 28058191309, 28018982025,
  27979070241, 27938456867, 27897142774, 27855128738, 27812415549, 27769003956, 27724894666, 27680088345, 27634585617, 27588387738,
  27541496482, 27493912214, 27445635369, 27396666224, 27347005010, 27296652033, 27245607434, 27193871308, 27141444436, 27088326813,
  27034518387, 26980019058, 26924828678, 26868947049, 26812373923, 26755109134, 26697152330, 26638503109, 26579161014, 26519125674,
  26458396522, 26396972936, 26334854382, 26272040121, 26208529800, 26144322708, 26079417921, 26013814453, 25947511255, 25880507213,
  25812801307, 25744392286, 25675278831, 25605459551, 25534932982, 25463697759, 25391752266, 25319094807, 25245723607, 25171637070,
  25096833390, 25021310270, 24945065744, 24868097657, 24790403584, 24711981320, 24632828212, 24552941901, 24472319474, 24390958203,
  24308855159, 24226007277, 24142411391, 24058064175, 23972962131, 23887101642, 23800478939, 23713090092, 23624931020, 23535997423,
  23446285005, 23355789076, 23264504738, 23172426872, 23079550124, 22985868888, 22891377293, 22796069180, 22699938088, 22602977225,
  22505179533, 22406537455, 22307043018, 22206687793, 22105462852, 22003358715, 21900365293, 21796471817, 21691666790, 21585937794,
  21479271423, 21371653126, 21263067006, 21153495578, 21042919399, 20931316626, 20818662349, 20704926870, 20590715742, 20476036889,
  20360876931, 20245216883, 20129064687, 20012417463, 19895365905, 19777735714, 19659607175, 19540977277, 19421842966, 19302201148,
  19182048684, 19061382393, 18940199048, 18818489475, 18696256260, 18573496036, 18450205385, 18326380841, 18202018883, 18077109750,
  17951656014, 17825653993, 17699099962, 17571990113, 17444314124, 17316074554, 17187267439, 17057888723, 16927934298, 16797399989,
  16666281552, 16534574672, 16402268034, 16269364111, 16135858365, 16001746178, 15867022849, 15731683597, 15595811328, 15459474420,
  15322491534, 15184872283, 15046596388, 14907658349, 14768067953, 14627804112, 14486861032, 14345327831, 14203103315, 14060181304,
  13916555522, 13772219532, 13627166778, 13481390582, 13334901242, 13187674596, 13039703522, 12890980704, 12741516696, 12591285819,
  12440280282, 12288510794, 12135950417, 11982648344, 11828557716, 11673650278, 11517917023, 11361348675, 11203935737, 11045689319,
  10886578509, 10726593027, 10565722331, 10403955542, 10241303971, 10077733603, 9913232583, 9747788722, 9581423762, 9414108552,
  9245777711, 9076471786, 8906164304, 8734818151, 8562459187, 8389027251, 8214557767, 8038976339, 7862304169, 7684512465,
  7505580404, 7325492077, 7144223210, 6961748325, 6778048526, 6593100178, 6406878782, 6219360612, 6030513359, 5840332985,
  5648764160, 5455775055, 5261332112, 5065399597, 4867939315, 4668911487, 4468272557, 4265977100, 4061975777, 3856227141,
  3648659330, 3439210544, 3227813755, 3014395442, 2798874915, 2581163748, 2361163381, 2138768252, 1913847267, 1686259462,
  1455842733, 1222407496, 985731229, 745542272, 501508846, 253210486, 0]

private def eVec130 : List Nat :=
[0, 7902783, 15783718, 23642611, 31479267, 39293492, 47085096, 54853888, 62599679, 70322280,
  78021505, 85697168, 93349087, 100977077, 108580956, 116160546, 123715666, 131246140, 138751790, 146232441,
  153687919, 161118053, 168522669, 175901599, 183254674, 190581725, 197882588, 205157096, 212405087, 219626397,
  226820867, 233988335, 241128644, 248241636, 255327156, 262385049, 269415161, 276417340, 283391436, 290337300,
  297254782, 304143736, 311004016, 317835479, 324637980, 331411379, 338155534, 344870307, 351555559, 358211154,
  364836956, 371432831, 377998647, 384534272, 391039576, 397514430, 403958705, 410372277, 416755020, 423106811,
  429427526, 435717047, 441975252, 448202023, 454397245, 460560801, 466692578, 472792462, 478860342, 484896109,
  490899654, 496870869, 502809649, 508715890, 514589488, 520430342, 526238351, 532013417, 537755442, 543464331,
  549139987, 554782319, 560391234, 565966642, 571508453, 577016581, 582490938, 587931439, 593338002, 598710544,
  604048983, 609353242, 614623241, 619858904, 625060156, 630226923, 635359132, 640456712, 645519593, 650547708,
  655540988, 660499368, 665422784, 670311172, 675164472, 679982622, 684765564, 689513239, 694225592, 698902568,
  703544112, 708150173, 712720699, 717255640, 721754949, 726218577, 730646479, 735038611, 739394928, 743715389,
  747999953, 752248581, 756461233, 760637874, 764778468, 768882979, 772951374, 776983622, 780979692, 784939553,
  788863178, 792750539, 796601610, 800416367, 804194785, 807936842, 811642518, 815311791, 818944642, 822541055,
  826101011, 829624497, 833111496, 836561997, 839975986, 843353453, 846694387, 849998781, 853266625, 856497914,
  859692642, 862850804, 865972396, 869057417, 872105865, 875117740, 878093042, 881031773, 883933935, 886799534,
  889628572, 892421057, 895176994, 897896393, 900579260, 903225606, 905835443, 908408780, 910945631, 913446010,
  915909930, 918337407, 920728458, 923083099, 925401348, 927683226, 929928750, 932137943, 934310826, 936447421,
  938547752, 940611847, 942639732, 944631436, 946586992, 948506432, 950389791, 952237105, 954048410, 955823748,
  957563158, 959266683, 960934366, 962566253, 964162390, 965722825, 967247608, 968736790, 970190422, 971608559,
  972991254, 974338563, 975650544, 976927256, 978168757, 979375108, 980546372, 981682611, 982783890, 983850273,
  984881828, 985878620, 986840720, 987768195, 988661117, 989519556, 990343586, 991133278, 991888708, 992609950,
  993297079, 993950174, 994569311, 995154569, 995706026, 996223764, 996707862, 997158402, 997575466, 997959138,
  998309500, 998626638, 998910636, 999161580, 999379556, 999564651, 999716953, 999836550, 999923530, 999977984,
  1000000000, 999989669, 999947083, 999872332, 999765509, 999626705, 999456015, 999253530, 999019346, 998753556,
  998456255, 998127539, 997767502, 997376240, 996953851, 996500430, 996016074, 995500881, 994954949, 994378375,
  993771258, 993133696, 992465788, 991767634, 991039333, 990280985, 989492689, 988674546, 987826656, 986949120,
  986042038, 985105512, 984139644, 983144534, 982120283, 981066995, 979984771, 978873712, 977733922, 976565502,
  975368555, 974143183, 972889490, 971607578, 970297550, 968959509, 967593559, 966199801, 964778340, 963329279,
  961852721, 960348769, 958817527, 957259099, 955673587, 954061095, 952421727, 950755586, 949062776, 947343400,
  945597562, 943825365, 942026912, 940202307, 938351654, 936475055, 934572613, 932644433, 930690617, 928711362,
  926706865, 924677318, 922622915, 920543848, 918440305, 916312476, 914160546, 911984702, 909785127, 907562003,
  905315513, 903045835, 900753149, 898437630, 896099455, 893738799, 891355833, 888950729, 886523658, 884074790,
  881604290, 879112327, 876599064, 874064666, 871509296, 868933114, 866336281, 863718955, 861081295, 858423457,
  855745595, 853047865, 850330418, 847593407, 844836981, 842061291, 839266485, 836452708, 833620109, 830768830,
  827899017, 825010811, 822104354, 819179786, 816237247, 813276875, 810298806, 807303179, 804290126, 801259783,
  798212282, 795147755, 792066334, 788968148, 785853326, 782721997, 779574286, 776410321, 773230226, 770034125,
  766822141, 763594397, 760351014, 757092112, 753817810, 750528228, 747223482, 743903689, 740568965, 737219424,
  733855181, 730476349, 727083041, 723675366, 720253436, 716817361, 713367249, 709903209, 706425347, 702933770,
  699428583, 695909891, 692377798, 688832407, 685273820, 681702139, 678117464, 674519896, 670909533, 667286475,
  663650818, 660002659, 656342096, 652669222, 648984134, 645286924, 641577687, 637856514, 634123497, 630378728,
  626622297, 622854293, 619074806, 615283924, 611481735, 607668325, 603843782, 600008190, 596161634, 592304199,
  588435969, 584557026, 580667454, 576767333, 572856745, 568935771, 565004490, 561062982, 557111324, 553149597,
  549177876, 545196239, 541204761, 537203520, 533192589, 529172044, 525141957, 521102404, 517062851, 513023298,
  508983745, 504944192, 500904639, 496865086, 492825533, 488785980, 484746427, 480706874, 476667321, 472627768,
  468588215, 464548662, 460509109, 456469556, 452430003, 448390450, 444350897, 440311344, 436271791, 432232238,
  428192685, 424153132, 420113579, 416074026, 412034473, 407994920, 403955367, 399915814, 395876261, 391836708,
  387797155, 383757602, 379718049, 375678496, 371638943, 367599390, 363559837, 359520284, 355480731, 351441178,
  347401625, 343362072, 339322519, 335282966, 331243413, 327203860, 323164307, 319124754, 315085201, 311045648,
  307006095, 302966542, 298926989, 294887436, 290847883, 286808330, 282768777, 278729224, 274689671, 270650118,
  266610564, 262571010, 258531456, 254491902, 250452348, 246412794, 242373240, 238333686, 234294132, 230254578,
  226215024, 222175470, 218135916, 214096362, 210056808, 206017254, 201977700, 197938146, 193898592, 189859038,
  185819484, 181779930, 177740376, 173700822, 169661268, 165621714, 161582160, 157542606, 153503052, 149463498,
  145423944, 141384390, 137344836, 133305282, 129265728, 125226174, 121186620, 117147066, 113107512, 109067958,
  105028404, 100988850, 96949296, 92909742, 88870188, 84830634, 80791080, 76751526, 72711972, 68672418,
  64632864, 60593310, 56553756, 52514202, 48474648, 44435094, 40395540, 36355986, 32316432, 28276878,
  24237324, 20197770, 16158216, 12118662, 8079108, 4039554, 0]

private def u130 : List Nat :=
[0, 204266359, 407813188, 610640494, 812748283, 1014136561, 1214805334, 1414754609, 1613984393, 1812494692,
  2010285513, 2207356864, 2403708752, 2599341185, 2794254170, 2988447715, 3181921829, 3374676519, 3566711793, 3758027659,
  3948624126, 4138501201, 4327658893, 4516097209, 4703816157, 4890815746, 5077095982, 5262656873, 5447498426, 5631620648,
  5815023546, 5997707126, 6179671394, 6360916355, 6541442014, 6721248375, 6900335442, 7078703218, 7256351706, 7433280907,
  7609490822, 7784981452, 7959752795, 8133804849, 8307137610, 8479751075, 8651645238, 8822820091, 8993275626, 9163011832,
  9332028698, 9500326210, 9667904353, 9834763110, 10000902464, 10166322396, 10331022887, 10495003916, 10658265463, 10820807506,
  10982630023, 11143732992, 11304116391, 11463780197, 11622724388, 11780948942, 11938453836, 12095239048, 12251304557, 12406650342,
  12561276382, 12715182657, 12868369147, 13020835835, 13172582702, 13323609731, 13473916907, 13623504214, 13772371638, 13920519167,
  14067946788, 14214654491, 14360642266, 14505910105, 14650458001, 14794285948, 14937393942, 15079781980, 15221450060, 15362398182,
  15502626346, 15642134556, 15780922815, 15918991129, 16056339505, 16192967952, 16328876480, 16464065101, 16598533828, 16732282676,
  16865311660, 16997620799, 17129210111, 17260079617, 17390229339, 17519659300, 17648369524, 17776360038, 17903630868, 18030182043,
  18156013592, 18281125546, 18405517937, 18529190797, 18652144159, 18774378058, 18895892529, 19016687609, 19136763334, 19256119742,
  19374756871, 19492674759, 19609873446, 19726352970, 19842113372, 19957154691, 20071476967, 20185080240, 20297964550, 20410129937,
  20521576440, 20632304098, 20742312949, 20851603031, 20960174381, 21068027036, 21175161030, 21281576398, 21387273172, 21492251385,
  21596511066, 21700052243, 21802874943, 21904979191, 22006365009, 22107032417, 22206981432, 22306212070, 22404724343, 22502518260,
  22599593828, 22695951048, 22791589920, 22886510439, 22980712596, 23074196377, 23166961765, 23259008737, 23350337266, 23440947318,
  23530838854, 23620011830, 23708466195, 23796201891, 23883218853, 23969517008, 24055096277, 24139956572, 24224097795, 24307519841,
  24390222593, 24472205925, 24553469700, 24634013769, 24713837970, 24792942129, 24871326057, 24948989551, 25025932390, 25102154335,
  25177655166, 25252434682, 25326492698, 25399829045, 25472443571, 25544336139, 25615506633, 25685954948, 25755680993, 25824684692,
  25892965983, 25960524817, 26027361159, 26093474987, 26158866291, 26223535072, 26287481345, 26350705135, 26413206477, 26474985418,
  26536042015, 26596376335, 26655988453, 26714878454, 26773046432, 26830492490, 26887216736, 26943219289, 26998500273, 27053059820,
  27106898068, 27160015162, 27212411253, 27264086496, 27315041052, 27365275087, 27414788771, 27463582278, 27511655787, 27559009479,
  27605643543, 27651558182, 27696753598, 27741229997, 27784987584, 27828026565, 27870347146, 27911949533, 27952833932, 27993000552,
  28032449601, 28071181285, 28109195807, 28146493368, 28183074166, 28218938395, 28254086247, 28288517910, 28322233566, 28355233393,
  28387517565, 28419086250, 28449939610, 28480077801, 28509500973, 28538209272, 28566202837, 28593481800, 28620046283, 28645896399,
  28671032252, 28695453938, 28719161541, 28742155136, 28764434786, 28786000542, 28806852444, 28826990520, 28846414784, 28865125237,
  28883121867, 28900404649, 28916973539, 28932828480, 28947969397, 28962396199, 28976108777, 28989107004, 29001390735, 29012959803,
  29023814022, 29033953185, 29043377063, 29052085405, 29060077935, 29067354352, 29073914332, 29079757522, 29084883542, 29089291985,
  29092982412, 29095954356, 29098207316, 29099740758, 29100554113, 29100646775, 29100018100, 29098667402, 29096593955, 29093796987,
  29090275682, 29086029174, 29081056546, 29075356827, 29068928989, 29061771942, 29053884533, 29045265539, 29035913665, 29025827536,
  29015005692, 29003446583, 28991148557, 28978109853, 28964328590, 28949802751, 28934530166, 28918508491, 28901735171, 28884212330,
  28865942135, 28846926634, 28827167713, 28806667306, 28785427308, 28763450298, 28740737494, 28717290723, 28693111774, 28668202399,
  28642564313, 28616199193, 28589108680, 28561294376, 28532757800, 28503500481, 28473523909, 28442829536, 28411418777, 28379293009,
  28346453523, 28312901620, 28278638562, 28243665573, 28207983839, 28171594457, 28134498535, 28096697143, 28058191310, 28018982026,
  27979070242, 27938456868, 27897142775, 27855128739, 27812415550, 27769003957, 27724894667, 27680088346, 27634585618, 27588387739,
  27541496483, 27493912215, 27445635370, 27396666225, 27347005011, 27296652034, 27245607435, 27193871309, 27141444437, 27088326814,
  27034518388, 26980019059, 26924828679, 26868947050, 26812373924, 26755109135, 26697152331, 26638503110, 26579161015, 26519125675,
  26458396523, 26396972937, 26334854383, 26272040122, 26208529801, 26144322709, 26079417922, 26013814454, 25947511256, 25880507214,
  25812801308, 25744392287, 25675278832, 25605459552, 25534932983, 25463697760, 25391752267, 25319094808, 25245723608, 25171637071,
  25096833391, 25021310271, 24945065745, 24868097658, 24790403585, 24711981321, 24632828213, 24552941902, 24472319475, 24390958204,
  24308855160, 24226007278, 24142411392, 24058064176, 23972962132, 23887101643, 23800478940, 23713090093, 23624931021, 23535997424,
  23446285006, 23355789077, 23264504739, 23172426873, 23079550125, 22985868889, 22891377294, 22796069181, 22699938089, 22602977226,
  22505179534, 22406537456, 22307043019, 22206687794, 22105462853, 22003358716, 21900365294, 21796471818, 21691666791, 21585937795,
  21479271424, 21371653127, 21263067007, 21153495579, 21042919400, 20931316627, 20818662350, 20704926871, 20590715743, 20476036890,
  20360876932, 20245216884, 20129064688, 20012417464, 19895365906, 19777735715, 19659607176, 19540977278, 19421842967, 19302201149,
  19182048685, 19061382394, 18940199049, 18818489476, 18696256261, 18573496037, 18450205386, 18326380842, 18202018884, 18077109751,
  17951656015, 17825653994, 17699099963, 17571990114, 17444314125, 17316074555, 17187267440, 17057888724, 16927934299, 16797399990,
  16666281553, 16534574673, 16402268035, 16269364112, 16135858366, 16001746179, 15867022850, 15731683598, 15595811329, 15459474421,
  15322491535, 15184872284, 15046596389, 14907658350, 14768067954, 14627804113, 14486861033, 14345327832, 14203103316, 14060181305,
  13916555523, 13772219533, 13627166779, 13481390583, 13334901243, 13187674597, 13039703523, 12890980705, 12741516697, 12591285820,
  12440280283, 12288510795, 12135950418, 11982648345, 11828557717, 11673650279, 11517917024, 11361348676, 11203935738, 11045689320,
  10886578510, 10726593028, 10565722332, 10403955543, 10241303972, 10077733604, 9913232584, 9747788723, 9581423763, 9414108553,
  9245777712, 9076471787, 8906164305, 8734818152, 8562459188, 8389027252, 8214557768, 8038976340, 7862304170, 7684512466,
  7505580405, 7325492078, 7144223211, 6961748326, 6778048527, 6593100179, 6406878783, 6219360613, 6030513360, 5840332986,
  5648764161, 5455775056, 5261332113, 5065399598, 4867939316, 4668911488, 4468272558, 4265977101, 4061975778, 3856227142,
  3648659331, 3439210545, 3227813756, 3014395443, 2798874916, 2581163749, 2361163382, 2138768253, 1913847268, 1686259463,
  1455842734, 1222407497, 985731230, 745542273, 501508847, 253210487, 0]

private def c169_out : List Nat :=
[0, 182713441, 364791012, 546232449, 727037489, 907205870, 1086737330, 1265631609, 1443888447, 1621507586,
  1798488767, 1974831734, 2150536230, 2325601999, 2500028786, 2673816336, 2846964395, 3019472710, 3191341026, 3362569091,
  3533156653, 3703103458, 3872409254, 4041073789, 4209096811, 4376478067, 4543217304, 4709314270, 4874768711, 5039580374,
  5203749005, 5367274350, 5530156153, 5692394158, 5853988109, 6014937747, 6175242814, 6334903050, 6493918193, 6652287981,
  6810012149, 6967090431, 7123522559, 7279308263, 7434447271, 7588939309, 7742784100, 7895981365, 8048530821, 8200432183,
  8351685162, 8502289466, 8652244799, 8801550861, 8950207347, 9098213949, 9245570353, 9392276240, 9538331285, 9683735156,
  9828487516, 9972588020, 10116036314, 10258832059, 10400974931, 10542464621, 10683300833, 10823483284, 10963011702, 11101885828,
  11240105415, 11377670227, 11514580040, 11650834640, 11786433825, 11921377403, 12055665194, 12189297027, 12322272742, 12454592188,
  12586255226, 12717261724, 12847611561, 12977304625, 13106340813, 13234720031, 13362442194, 13489507226, 13615915060, 13741665637,
  13866758905, 13991194822, 14114973352, 14238094466, 14360558144, 14482364371, 14603513141, 14724004453, 14843838314, 14963014737,
  15081533741, 15199395351, 15316599599, 15433146522, 15549036164, 15664268573, 15778843803, 15892761912, 16006022967, 16118627037,
  16230574195, 16341864519, 16452498092, 16562475000, 16671795334, 16780459188, 16888466661, 16995817855, 17102512875, 17208551829,
  17313934829, 17418661989, 17522733427, 17626149262, 17728909617, 17831014616, 17932464385, 18033259053, 18133398750, 18232883608,
  18331713760, 18429889341, 18527410487, 18624277334, 18720490020, 18816048683, 18910953462, 19005204495, 19098801922, 19191745881,
  19284036511, 19375673951, 19466658342, 19556989829, 19646668557, 19735694670, 19824068309, 19911789613, 19998858720, 20085275765,
  20171040881, 20256154202, 20340615858, 20424425976, 20507584680, 20590092090, 20671948323, 20753153492, 20833707706, 20913611069,
  20992863682, 21071465641, 21149417037, 21226717955, 21303368477, 21379368678, 21454718628, 21529418393, 21603468033, 21676867602,
  21749617147, 21821716707, 21893166315, 21963965996, 22034115768, 22103615641, 22172465616, 22240665686, 22308215835, 22375116039,
  22441366263, 22506966462, 22571916584, 22636216565, 22699866331, 22762865795, 22825214860, 22886913417, 22947961345, 23008358509,
  23068104763, 23127199946, 23185643884, 23243436388, 23300577255, 23357066265, 23412903184, 23468087760, 23522619724, 23576498789,
  23629724651, 23682296986, 23734215450, 23785479680, 23836089290, 23886043874, 23935343000, 23983986214, 24031973037, 24079302961,
  24125975454, 24171989952, 24217345863, 24262042563, 24306079395, 24349455667, 24392170649, 24434223573, 24475613629, 24516339963,
  24556401674, 24595797811, 24634527368, 24672589283, 24709982428, 24746705608, 24782757550, 24818136897, 24852842197, 24886871887,
  24920224273, 24952901057, 24984904286, 25016236156, 25046898291, 25076892295, 25106219727, 25134882149, 25162881106, 25190218120,
  25216894693, 25242912283, 25268272351, 25292976340, 25317025672, 25340421748, 25363165923, 25385259504, 25406703832, 25427500283,
  25447650103, 25467154489, 25486014729, 25504232063, 25521807739, 25538743125, 25555039370, 25570697573, 25585718843, 25600104325,
  25613855085, 25626972169, 25639456601, 25651309386, 25662531507, 25673123957, 25683087707, 25692423677, 25701132766, 25709215882,
  25716673914, 25723507790, 25729718355, 25735306336, 25740272502, 25744617602, 25748342917, 25751448687, 25753935628, 25755804433,
  25757055772, 25757690294, 25757708625, 25757111369, 25755899106, 25754072359, 25751631664, 25748577533, 25744910455, 25740630895,
  25735739295, 25730236036, 25724121513, 25717396097, 25710060133, 25702113942, 25693557783, 25684391928, 25674616624, 25664232092,
  25653238528, 25641636102, 25629424958, 25616605213, 25603176917, 25589140133, 25574494899, 25559241223, 25543379087, 25526908443,
  25509829736, 25492143811, 25473850436, 25454949437, 25435440521, 25415323364, 25394597702, 25373263147, 25351319281, 25328766213,
  25305603454, 25281830482, 25257446740, 25232451636, 25206844543, 25180624798, 25153791803, 25126344820, 25098283074, 25069605750,
  25040312102, 25010401235, 24979872214, 24948724172, 24916956089, 24884567240, 24851556629, 24817923097, 24783665440, 24748782405,
  24713272691, 24677135070, 24640368137, 24602970437, 24564940459, 24526276638, 24486977484, 24447041314, 24406466387, 24365250897,
  24323393180, 24280891408, 24237743376, 24193947134, 24149500585, 24104401425, 24058647517, 24012236380, 23965165757, 23917432965,
  23869035462, 23819970549, 23770235421, 23719827195, 23668742862, 23616979278, 23564533206, 23511401289, 23457580045, 23403065870,
  23347854992, 23291943636, 23235327721, 23178003003, 23119965063, 23061209296, 23001730899, 22941524861, 22880585942, 22818908665,
  22756487290, 22693315868, 22629388057, 22564697188, 22499236231, 22432997764, 22365973928, 22298156388, 22229536271, 22160104130,
  22089849796, 22018762322, 21946829863, 21874039515, 21800377126, 21725827007, 21650371578, 21573990832, 21496660670, 21418940967,
  21340891562, 21262539701, 21183790963, 21104643544, 21025091357, 20945136826, 20864778092, 20784013274, 20702840473, 20621253381,
  20539254449, 20456841716, 20374013201, 20290766901, 20207096272, 20122994684, 20038469179, 19953526884, 19868147188, 19782323232,
  19696071563, 19609385290, 19522266952, 19434738238, 19346763373, 19258335213, 19169456250, 19080133911, 18990355991, 18900120060,
  18809423650, 18718264283, 18626639439, 18534551673, 18441998435, 18348971972, 18255469628, 18161493991, 18067042372, 17972122692,
  17876721568, 17780820014, 17684425968, 17587536547, 17490242443, 17392369354, 17293997562, 17195124052, 17095745769, 16995859614,
  16895462446, 16794551080, 16693122287, 16591166888, 16488687468, 16385680655, 16282143028, 16178071116, 16073461397, 15968304104,
  15862601807, 15756350820, 15649547413, 15542187775, 15434261580, 15325771382, 15216713214, 15107083015, 14996876673, 14886090009,
  14774718774, 14662758648, 14550198312, 14437040234, 14323279871, 14208912599, 14093933713, 13978338426, 13862209639, 13745615725,
  13628375339, 13510498089, 13391963689, 13272766633, 13152916702, 13032392802, 12911189133, 12789394805, 12666908619, 12543724387,
  12419835826, 12295236491, 12169919819, 12043879125, 11917124698, 11789632368, 11661395004, 11532405282, 11402673748, 11272174713,
  11140900377, 11008861439, 10876030950, 10742458094, 10608096001, 10472916404, 10336910286, 10200068358, 10062381112, 9923859645,
  9784473033, 9644210981, 9503062934, 9361017998, 9218087468, 9074237316, 8929455669, 8783730321, 8637082997, 8489484528,
  8340869513, 8191278480, 8040684936, 7889051744, 7736404741, 7582683743, 7427924149, 7272051537, 7115087081, 6957001960,
  6797775320, 6637391220, 6475825352, 6313052203, 6149052837, 5983803579, 5817279887, 5649457989, 5480305525, 5309818406,
  5137941245, 4964642151, 4789887499, 4613641485, 4435865835, 4256520685, 4075562387, 3892945413, 3708620312, 3522545511,
  3334649006, 3144868841, 2953137808, 2759382181, 2563521034, 2365465666, 2165117190, 1962369655, 1757091490, 1549141132,
  1338355711, 1124544619, 907483903, 686899753, 462456809, 233727443, 0]

private def c170_out : List Nat :=
[0, 171412222, 342223504, 512433841, 682043229, 851051663, 1019459138, 1187265649, 1354471190, 1521075755,
  1687079337, 1852481928, 2017283519, 2181484102, 2345083666, 2508082200, 2670479693, 2832276131, 2993471501, 3154065787,
  3314058973, 3473451040, 3632241970, 3790431741, 3948020331, 4105007716, 4261393870, 4417178765, 4572362372, 4726944658,
  4880925590, 5034305131, 5187083243, 5339259884, 5490835011, 5641808577, 5792180533, 5941950827, 6091119403, 6239686202,
  6387651162, 6535014217, 6681775297, 6827934329, 6973491235, 7118445933, 7262798337, 7406548356, 7549695893, 7692240847,
  7834183112, 7975522574, 8116259115, 8256392610, 8395922927, 8534849926, 8673173461, 8810893378, 8948009512, 9084521691,
  9220429751, 9355733538, 9490432909, 9624527733, 9758017888, 9890903261, 10023183746, 10154859246, 10285929673, 10416394945,
  10546254990, 10675509741, 10804159141, 10932203138, 11059641689, 11186474756, 11312702310, 11438324327, 11563340790, 11687751688,
  11811557017, 11934756778, 12057350979, 12179339632, 12300722757, 12421500379, 12541672529, 12661239242, 12780200559, 12898556526,
  13016307193, 13133452614, 13249992850, 13365927963, 13481258021, 13595983096, 13710103263, 13823618602, 13936529195, 14048835129,
  14160536494, 14271633383, 14382125893, 14492014124, 14601298177, 14709978156, 14818054172, 14925526334, 15032394754, 15138659547,
  15244320828, 15349378717, 15453833333, 15557684798, 15660933235, 15763578768, 15865621524, 15967061629, 16067899211, 16168134399,
  16267767323, 16366798112, 16465226897, 16563053808, 16660278976, 16756902532, 16852924606, 16948345329, 17043164830, 17137383239,
  17231000685, 17324017295, 17416433197, 17508248516, 17599463377, 17690077904, 17780092217, 17869506437, 17958320682, 18046535067,
  18134149710, 18221164732, 18307580249, 18393396377, 18478613226, 18563230905, 18647249518, 18730669166, 18813489947, 18895711956,
  18977335285, 19058360021, 19138786246, 19218614038, 19297843470, 19376474610, 19454507520, 19531942257, 19608778872, 19685017411,
  19760657914, 19835700414, 19910144938, 19983991507, 20057240135, 20129890832, 20201943599, 20273398430, 20344255313, 20414514226,
  20484175139, 20553238014, 20621702806, 20689569459, 20756837908, 20823508078, 20889579887, 20955053241, 21019928036, 21084204157,
  21147881480, 21210959870, 21273439178, 21335319245, 21396599900, 21457280958, 21517362222, 21576843481, 21635724512, 21694005075,
  21751684918, 21808763773, 21865241356, 21921117367, 21976391491, 22031063394, 22085132725, 22138599115, 22191462176, 22243721500,
  22295376659, 22346427205, 22396872668, 22446712554, 22495946347, 22544573506, 22592593465, 22640005629, 22686809378, 22733004061,
  22778588998, 22823563477, 22867926751, 22911678040, 22954816526, 22997341351, 23039251617, 23080546380, 23121224650, 23161285387,
  23200727497, 23239549828, 23277751164, 23315330221, 23352285638, 23388615971, 23424319680, 23459395117, 23493840502, 23527657260,
  23560846797, 23593410864, 23625351360, 23656669619, 23687366956, 23717444643, 23746903958, 23775746160, 23803972491, 23831584174,
  23858582388, 23884968318, 23910743132, 23935907979, 23960463990, 23984412250, 24007753798, 24030489711, 24052621099, 24074148945,
  24095074186, 24115397850, 24135120920, 24154244387, 24172769365, 24190696749, 24208027389, 24224762142, 24240901906, 24256447501,
  24271399728, 24285759369, 24299527186, 24312703922, 24325290331, 24337287148, 24348695057, 24359514723, 24369746822, 24379392011,
  24388450989, 24396924372, 24404812661, 24412116400, 24418836115, 24424972860, 24430526658, 24435498005, 24439887377, 24443695227,
  24446921988, 24449568073, 24451633872, 24453119756, 24454026038, 24454353045, 24454101082, 24453270432, 24451861357, 24449874096,
  24447308828, 24444165748, 24440445027, 24436146814, 24431271233, 24425818348, 24419788237, 24413180955, 24405996532, 24398234974,
  24389896262, 24380980353, 24371487177, 24361416600, 24350768502, 24339542738, 24327739135, 24315357495, 24302397592, 24288859689,
  24274744451, 24260051470, 24244780399, 24228930773, 24212502097, 24195493937, 24177905737, 24159736910, 24140987398, 24121656546,
  24101743668, 24081248044, 24060168922, 24038505514, 24016256998, 23993422618, 23970001479, 23945992650, 23921395162, 23896208115,
  23870430462, 23844061116, 23817099061, 23789543126, 23761392438, 23732645854, 23703302069, 23673359735, 23642817456, 23611673789,
  23579927364, 23547576637, 23514620014, 23481055847, 23446882434, 23412098149, 23376701177, 23340689641, 23304061606, 23266815275,
  23228948690, 23190459520, 23151345686, 23111604965, 23071234929, 23030233316, 22988597524, 22946325174, 22903413464, 22859859731,
  22815661160, 22770814830, 22725317742, 22679166773, 22632358667, 22584890077, 22536757536, 22487957452, 22438486116, 22388339650,
  22337514174, 22286005505, 22233809298, 22180921035, 22127336014, 22073049336, 22018055896, 21962350363, 21905927168, 21848780485,
  21790904278, 21732292121, 21672937264, 21612832600, 21551970630, 21490343423, 21427942574, 21364759144, 21300783625, 21236005790,
  21170414640, 21103998282, 21036743773, 20968636927, 20899662032, 20829801495, 20759035312, 20687339409, 20615255705, 20542782460,
  20469979513, 20396874110, 20323371830, 20249470870, 20175165141, 20100457068, 20025344792, 19949826433, 19873900090, 19797559456,
  19720806982, 19643640707, 19566058650, 19488058809, 19409634638, 19330779508, 19251500461, 19171804624, 19091671386, 19011093888,
  18930088677, 18848648862, 18766776982, 18684494726, 18601766319, 18518584617, 18434952112, 18350876231, 18266344769, 18181355296,
  18095905344, 18009992435, 17923614049, 17836772741, 17749465961, 17661685956, 17573430070, 17484700891, 17395495731, 17305822509,
  17215667844, 17125012748, 17033865161, 16942222198, 16850174553, 16757547922, 16664422588, 16570795536, 16476663711, 16382024014,
  16286873304, 16191208396, 16095026061, 15998317120, 15901084158, 15803323803, 15705032634, 15606207181, 15506843920, 15406933085,
  15306477246, 15205472717, 15103915769, 15001802589, 14899122852, 14795879113, 14692067403, 14587683662, 14482723778, 14377183572,
  14271058795, 14164345127, 14057031249, 13949119629, 13840605724, 13731484910, 13621752482, 13511403653, 13400521324, 13289173868,
  13177179941, 13064549149, 12951261207, 12837310609, 12722707137, 12607429695, 12491472484, 12374924614, 12257684886, 12139747112,
  12021105009, 11901752132, 11781681918, 11660887682, 11539379713, 11417133841, 11294142936, 11170399672, 11045914596, 10920662019,
  10794634141, 10667841661, 10540257631, 10411931233, 10282815598, 10152882459, 10022122799, 9890527330, 9758086542, 9624811533,
  9490671379, 9355655785, 9219754196, 9082955718, 8945271647, 8806667953, 8667132764, 8526653874, 8385253008, 8242900997,
  8099532440, 7955187865, 7809840779, 7663454045, 7516053500, 7367578960, 7218065824, 7067439670, 6915721672, 6762883009,
  6608902828, 6453765186, 6297445776, 6139919085, 5981166177, 5821163377, 5659886143, 5497310703, 5333404697, 5168164036,
  5001533333, 4833480697, 4663972504, 4492972948, 4320443757, 4146345065, 3970633225, 3793262709, 3614184066, 3433355723,
  3250705676, 3066171969, 2879687394, 2691178225, 2500563536, 2307754626, 2112652608, 1915151532, 1715119825, 1512415925,
  1306876963, 1098312329, 886498071, 671160379, 451963893, 228480985, 0]

private def c171_out : List Nat :=
[0, 170699425, 340800986, 510304683, 679210513, 847518473, 1015228561, 1182340773, 1348855106, 1514771554,
  1680090113, 1844810776, 2008933536, 2172458386, 2335385317, 2497714319, 2659445381, 2820578491, 2981113635, 3141050799,
  3300389967, 3459131122, 3617274244, 3774819313, 3931766306, 4088115199, 4243865966, 4399018579, 4553573007, 4707529218,
  4860887178, 5013646849, 5165808191, 5317371162, 5468335717, 5618701807, 5768469382, 5917638387, 6066208765, 6214180455,
  6361553392, 6508327507, 6654502729, 6800078980, 6945056180, 7089434243, 7233213079, 7376392593, 7518972685, 7660953248,
  7802334171, 7943115336, 8083296619, 8222877889, 8361859008, 8500239830, 8638020201, 8775199959, 8911778931, 9047756954,
  9183133875, 9317909551, 9452083852, 9585656656, 9718627849, 9850997325, 9982764987, 10113930746, 10244494520, 10374456235,
  10503815824, 10632573228, 10760728395, 10888281279, 11015231842, 11141580053, 11267325886, 11392469321, 11517010347, 11640948957,
  11764285149, 11887018929, 12009150307, 12130679299, 12251605929, 12371930224, 12491652217, 12610771945, 12729289451, 12847204782,
  12964517990, 13081229130, 13197338263, 13312845452, 13427750765, 13542054274, 13655756054, 13768856184, 13881354747, 13993251828,
  14104547517, 14215241906, 14325335090, 14434827166, 14543718234, 14652008399, 14759697767, 14866786445, 14973274542, 15079162170,
  15184449442, 15289136473, 15393223380, 15496710281, 15599597295, 15701884543, 15803572146, 15904660227, 16005148910, 16105038318,
  16204328576, 16303019809, 16401112141, 16498605698, 16595500605, 16691796987, 16787494969, 16882594674, 16977096227, 17070999750,
  17164305365, 17257013193, 17349123355, 17440635968, 17531551150, 17621869017, 17711589682, 17800713258, 17889239854, 17977169582,
  18064502556, 18151238887, 18237378683, 18322922050, 18407869089, 18492219899, 18575974574, 18659133205, 18741695882, 18823662691,
  18905033712, 18985809022, 19065988692, 19145572788, 19224561372, 19302954500, 19380752223, 19457954586, 19534561628, 19610573383,
  19685989878, 19760811135, 19835037168, 19908667984, 19981703587, 20054143972, 20125989128, 20197239036, 20267893668, 20337952988,
  20407416953, 20476285510, 20544558599, 20612236148, 20679318077, 20745804298, 20811694710, 20876989205, 20941687661, 21005789949,
  21069295928, 21132205444, 21194518332, 21256234415, 21317353504, 21377875396, 21437799874, 21497126710, 21555855660, 21613986465,
  21671518853, 21728452535, 21784787207, 21840522547, 21895658218, 21950193864, 22004129111, 22057463567, 22110196820, 22162328437,
  22213857965, 22264784931, 22315108837, 22364829164, 22413945366, 22462456872, 22510363086, 22557663384, 22604357112, 22650443586,
  22695922091, 22740791879, 22785052166, 22828702131, 22871740915, 22914167618, 22955981294, 22997180952, 23037765550, 23077733994,
  23117085130, 23155817743, 23193930548, 23231422186, 23268291212, 23304536089, 23340155170, 23375146678, 23409512015, 23443252565,
  23476370054, 23508866356, 23540742784, 23572000630, 23602641145, 23632665587, 23662075194, 23690871187, 23719054769, 23746627098,
  23773589341, 23799942645, 23825688140, 23850826937, 23875360103, 23899288659, 23922613662, 23945336204, 23967457250, 23988977719,
  24009898623, 24030220926, 24049945603, 24069073748, 24087606240, 24105543913, 24122887608, 24139638206, 24155796511, 24171363309,
  24186339366, 24200725429, 24214522226, 24227730496, 24240350959, 24252384284, 24263831123, 24274692137, 24284967969, 24294659303,
  24303766743, 24312290776, 24320231934, 24327590729, 24334368200, 24340564360, 24346179693, 24351214661, 24355669706, 24359545250,
  24362841693, 24365559414, 24367698772, 24369260070, 24370243624, 24370649728, 24370478655, 24369730656, 24368405960, 24366504736,
  24364027170, 24360973423, 24357343633, 24353137917, 24348356330, 24342998941, 24337065795, 24330556915, 24323472298, 24315811917,
  24307575721, 24298763634, 24289375513, 24279411231, 24268870635, 24257753547, 24246059761, 24233789045, 24220941653, 24207518237,
  24193518385, 24178941744, 24163787844, 24148056186, 24131746330, 24114857716, 24097389753, 24079342376, 24060714927, 24041506715,
  24021717019, 24001345082, 23980390114, 23958851291, 23936727853, 23914018903, 23890723509, 23866840701, 23842369575, 23817309084,
  23791658141, 23765415727, 23738580672, 23711152100, 23683128867, 23654509669, 23625293159, 23595477941, 23565062574, 23534045689,
  23502425744, 23470201146, 23437370249, 23403931355, 23369882840, 23335222891, 23299949637, 23264061145, 23227555622, 23190431113,
  23152685294, 23114316091, 23075321286, 23035698458, 22995445351, 22954559370, 22913038142, 22870878874, 22828078912, 22784635448,
  22740545571, 22695806292, 22650414497, 22604366943, 22557660293, 22510291093, 22462255764, 22413550609, 22364171765, 22314115367,
  22263377248, 22211953079, 22159838360, 22107028408, 22053518344, 21999303083, 21944377316, 21888735497, 21832371826, 21775280291,
  21717454496, 21658887719, 21599572885, 21539502528, 21478668754, 21417063196, 21354676957, 21291500572, 21227523864, 21162735886,
  21097124802, 21030677733, 20963380563, 20895217659, 20826171518, 20756222238, 20685345872, 20614083436, 20542433199, 20470393421,
  20398023941, 20325352005, 20252283192, 20178815699, 20104943437, 20030668831, 19955990022, 19880905130, 19805412254, 19729505087,
  19653186080, 19576453272, 19499304682, 19421738308, 19343747604, 19265325941, 19186480361, 19107217991, 19027518220, 18947374189,
  18866802446, 18785796098, 18704357685, 18622508897, 18540213958, 18457465723, 18374266685, 18290624271, 18206526277, 18121970272,
  18036953787, 17951474345, 17865529426, 17779121585, 17692248273, 17604901736, 17517079318, 17428783607, 17340011914, 17250772159,
  17161050961, 17070829332, 16980115212, 16888905716, 16797291538, 16705098374, 16612406507, 16519212923, 16425514565, 16331308336,
  16236591094, 16141359654, 16045610786, 15949335313, 15852535818, 15755208930, 15657351228, 15558959242, 15460029448, 15360552081,
  15260529709, 15159958647, 15058835166, 14957155454, 14854909184, 14752098912, 14648720669, 14544770396, 14440243980, 14335137241,
  14229445931, 14123165730, 14016285319, 13908807166, 13800726728, 13692039381, 13582740420, 13472825058, 13362376197, 13251462208,
  13139901748, 13027704423, 12914849949, 12801332819, 12687162814, 12572318840, 12456795097, 12340680695, 12223874434, 12106370128,
  11988161492, 11869242082, 11749605335, 11629244566, 11508170064, 11386357659, 11263800221, 11140490425, 11016438817, 10891619707,
  10766025296, 10639666283, 10512515720, 10384622789, 10255940621, 10126440949, 9996114757, 9864952755, 9732945434, 9600103892,
  9466397205, 9331815078, 9196346956, 9059981945, 8922731341, 8784561114, 8645459392, 8505413970, 8364446572, 8222528029,
  8079592940, 7935681833, 7790768214, 7644814948, 7497847870, 7349806797, 7200727128, 7050534441, 6899249910, 6746844714,
  6593298000, 6438593826, 6282707884, 6125614660, 5967295220, 5807725888, 5646882121, 5484740148, 5321267610, 5156460417,
  4990263181, 4822644012, 4653569286, 4483003197, 4310907473, 4137242249, 3961963877, 3785026829, 3606381653, 3425986777,
  3243770198, 3059669958, 2873618850, 2685543148, 2495361926, 2302986483, 2108317933, 1911250324, 1711652084, 1509381652,
  1304276157, 1096144991, 884764200, 669859975, 451096957, 228047517, 0]

private def c172_m0 : List Nat :=
[0, 168697809, 336804693, 504320669, 671245755, 837579968, 1003323324, 1168475837, 1333037521, 1497008388,
  1660388450, 1823177716, 1985376195, 2146983895, 2308000821, 2468426977, 2628262365, 2787506986, 2946160839, 3104223921,
  3261696227, 3418577750, 3574868480, 3730568406, 3885677514, 4040195788, 4194123209, 4347459755, 4500205402, 4652360122,
  4803923885, 4954896657, 5105278402, 5255069079, 5404268645, 5552877051, 5700894247, 5848320176, 5995154779, 6141397992,
  6287049746, 6432109967, 6576578576, 6720455489, 6863740616, 7006433862, 7148535126, 7290044299, 7430961266, 7571285906,
  7711018088, 7850157675, 7988704520, 8126658467, 8264019369, 8400787088, 8536961493, 8672542464, 8807529889, 8941923668,
  9075723708, 9208929926, 9341542244, 9473560592, 9604984907, 9735815135, 9866051226, 9995693139, 10124740838, 10253194294,
  10381053485, 10508318395, 10634989014, 10761065337, 10886547365, 11011435105, 11135728570, 11259427777, 11382532749, 11505043513,
  11626960103, 11748282558, 11869010921, 11989145239, 12108685565, 12227631955, 12345984470, 12463743174, 12580908135, 12697479425,
  12813457119, 12928841296, 13043632038, 13157829430, 13271433561, 13384444522, 13496862408, 13608687315, 13719919344, 13830558597,
  13940605178, 14050059193, 14158920754, 14267189971, 14374866956, 14481951824, 14588444691, 14694345674, 14799654892, 14904372464,
  15008498512, 15112033157, 15214976523, 15317328732, 15419089909, 15520260178, 15620839664, 15720828493, 15820226789, 15919034677,
  16017252282, 16114879728, 16211917139, 16308364639, 16404222350, 16499490394, 16594168892, 16688257963, 16781757726, 16874668298,
  16966989795, 17058722331, 17149866017, 17240420964, 17330387279, 17419765069, 17508554440, 17596755502, 17684368360, 17771393118,
  17857829876, 17943678730, 18028939773, 18113613094, 18197698777, 18281196906, 18364107560, 18446430814, 18528166737, 18609315394,
  18689876844, 18769851141, 18849238335, 18928038469, 19006251582, 19083877705, 19160916864, 19237369078, 19313234361, 19388512720,
  19463204155, 19537308661, 19610826225, 19683756828, 19756100443, 19827857033, 19899026555, 19969608957, 20039604178, 20109012149,
  20177832790, 20246066013, 20313711721, 20380769806, 20447240150, 20513122624, 20578417090, 20643123398, 20707241387, 20770770884,
  20833711703, 20896063646, 20957826503, 21019000050, 21079584050, 21139578251, 21198982387, 21257796178, 21316019327, 21373651523,
  21430692438, 21487141726, 21542999025, 21598263954, 21652936114, 21707015087, 21760500434, 21813391696, 21865688393, 21917390023,
  21968496060, 22019005954, 22068919130, 22118234986, 22166952894, 22215072196, 22262592205, 22309512204, 22355831441, 22401549130,
  22446664449, 22491176538, 22535084495, 22578387375, 22621084187, 22663173891, 22704655394, 22745527546, 22785789135, 22825438881,
  22864475430, 22902897346, 22940703099, 22977891053, 23014459443, 23050409637, 23085742984, 23120460815, 23154564445, 23188055528,
  23220935866, 23253206703, 23284869265, 23315924734, 23346374301, 23376219139, 23405460403, 23434099230, 23462136714, 23489573956,
  23516412041, 23542652034, 23568294984, 23593341895, 23617793727, 23641651475, 23664916170, 23687588717, 23709669975, 23731160896,
  23752062385, 23772375357, 23792100847, 23811239678, 23829792624, 23847760471, 23865144043, 23881944088, 23898161336, 23913796499,
  23928850268, 23943323318, 23957216333, 23970529980, 23983264876, 23995421618, 24007000817, 24018003063, 24028428989, 24038279146,
  24047553973, 24056253951, 24064379543, 24071931734, 24078910493, 24085316254, 24091149431, 24096410419, 24101099591, 24105217301,
  24108763882, 24111739647, 24114144852, 24115979768, 24117244644, 24117939708, 24118065167, 24117621206, 24116607951, 24115025544,
  24112874104, 24110153728, 24106864489, 24103006401, 24098579492, 24093583767, 24088019207, 24081885769, 24075183388, 24067911972,
  24060071406, 24051661509, 24042682116, 24033133037, 24023014055, 24012324927, 24001065385, 23989235643, 23976836312, 23963866945,
  23950327154, 23936216434, 23921534252, 23906280135, 23890453490, 23874053693, 23857080642, 23839533647, 23821411988, 23802714910,
  23783441626, 23763591316, 23743163125, 23722156264, 23700569806, 23678402790, 23655654217, 23632323155, 23608408529, 23583909223,
  23558824192, 23533152239, 23506892460, 23480043685, 23452604585, 23424573786, 23395949869, 23366731368, 23336916890, 23306504870,
  23275493692, 23243881689, 23211667139, 23178848397, 23145423628, 23111390941, 23076748383, 23041494140, 23005626238, 22969142334,
  22932040336, 22894318008, 22855972913, 22817002777, 22777404990, 22737177163, 22696316488, 22654820296, 22612685766, 22569909974,
  22526489917, 22482422471, 22437704381, 22392332300, 22346302764, 22299612186, 22252256861, 22204232918, 22155536485, 22106163391,
  22056109302, 22005369715, 21953939944, 21901815109, 21848990126, 21795459687, 21741218250, 21686260018, 21630578986, 21574168764,
  21517022641, 21459133552, 21400494047, 21341096247, 21280931803, 21219991841, 21158266922, 21095746896, 21032420850, 20968276987,
  20903302471, 20837483238, 20770803714, 20703246466, 20634791676, 20565415503, 20495654966, 20425508359, 20354973951, 20284050002,
  20212796351, 20141240244, 20069287260, 19996935596, 19924179163, 19851020386, 19777457406, 19703488343, 19629111296, 19554319958,
  19479116780, 19403499801, 19327467040, 19251016495, 19174141620, 19096835786, 19019106035, 18940959494, 18862375552, 18783347350,
  18703891435, 18624000916, 18543678332, 18462945373, 18381766262, 18300133856, 18218050647, 18135524062, 18052541896, 17969101720,
  17885201064, 17800837451, 17716008361, 17630716349, 17544958865, 17458728156, 17372021566, 17284841683, 17197185819, 17109061893,
  17020456524, 16931350724, 16841752433, 16751658766, 16661160417, 16570083082, 16478507044, 16386429288, 16293846759, 16200756358,
  16107154944, 16013039332, 15918406293, 15823246649, 15727562983, 15631351924, 15534610051, 15437333894, 15339519929, 15241158391,
  15142251848, 15042796615, 14942788963, 14842225079, 14741094638, 14639400195, 14537137781, 14434303337, 14330892750, 14226901840,
  14122326359, 14017161987, 13911397405, 13805035081, 13698070472, 13590498954, 13482315822, 13373516289, 13264183257, 13154385097,
  13043940466, 12932858970, 12821120324, 12708719023, 12595664847, 12481936702, 12367528788, 12252530215, 12136839783, 12020451305,
  11903358498, 11785554917, 11667033999, 11547789059, 11427830386, 11307133810, 11185692201, 11063498234, 10940562454, 10816859173,
  10692380591, 10567137407, 10441102673, 10314325571, 10186759232, 10058375389, 9929165026, 9799118853, 9668227361, 9536501648,
  9403910790, 9270444492, 9136092199, 9000843017, 8864708242, 8727653844, 8589667951, 8450738357, 8310886787, 8170084073,
  8028264812, 7885469534, 7741671744, 7596834306, 7450983057, 7304057813, 7156093973, 7007017115, 6856848413, 6705559046,
  6553128161, 6399539816, 6244769703, 6088792308, 5931588697, 5773135194, 5613407256, 5452381112, 5290024403, 5126333039,
  4961251632, 4794748292, 4626789395, 4457339135, 4286359240, 4113809845, 3939647302, 3763826082, 3586296735, 3407017688,
  3225916937, 3042932526, 2857997247, 2671037374, 2481971981, 2290712367, 2097159646, 1901207866, 1702725455, 1501570852,
  1297581186, 1090565848, 880300886, 666512490, 448865300, 226931688, 0]

private def c172_out : List Nat :=
[0, 168694453, 336797992, 504310637, 671232404, 837563311, 1003303373, 1168452605, 1333011021, 1496978633,
  1660355453, 1823141490, 1985336753, 2146941250, 2307954986, 2468377965, 2628210190, 2787451661, 2946102378, 3104162337,
  3261631534, 3418509961, 3574797609, 3730494467, 3885600521, 4040115754, 4194040148, 4347373681, 4500116329, 4652268064,
  4803828856, 4954798671, 5105177473, 5254965222, 5404161873, 5552767380, 5700781690, 5848204748, 5995036495, 6141276866,
  6286925792, 6431983200, 6576449010, 6720323139, 6863605497, 7006295989, 7148394513, 7289900961, 7430815219, 7571137164,
  7710866667, 7850003589, 7988547784, 8126499097, 8263857380, 8400622494, 8536794310, 8672372707, 8807357573, 8941748808,
  9075546320, 9208750025, 9341359845, 9473375711, 9604797560, 9735625336, 9865858991, 9995498483, 10124543777, 10252994844,
  10380851662, 10508114214, 10634782490, 10760856486, 10886336203, 11011221648, 11135512833, 11259209776, 11382312500, 11504821032,
  11626735405, 11748055659, 11868781837, 11988913986, 12108452159, 12227396412, 12345746805, 12463503403, 12580666274, 12697235489,
  12813211124, 12928593258, 13043381973, 13157577355, 13271179491, 13384188473, 13496604396, 13608427356, 13719657454, 13830294792,
  13940339474, 14049791606, 14158651299, 14266918665, 14374593815, 14481676864, 14588167927, 14694067122, 14799374568, 14904090384,
  15008214692, 15111747614, 15214689272, 15317039789, 15418799290, 15519967899, 15620545741, 15720532941, 15819929624, 15918735915,
  16016951939, 16114577820, 16211613682, 16308059649, 16403915843, 16499182385, 16593859397, 16687946998, 16781445307, 16874354441,
  16966674516, 17058405645, 17149547940, 17240101511, 17330066467, 17419442913, 17508230956, 17596430705, 17684042267, 17771065744,
  17857501237, 17943348841, 18028608650, 18113280752, 18197365232, 18280862174, 18363771656, 18446093753, 18527828535, 18608976066,
  18689536406, 18769509609, 18848895724, 18927694795, 19005906859, 19083531948, 19160570089, 19237021301, 19312885597, 19388162984,
  19462853462, 19536957026, 19610473664, 19683403356, 19755746075, 19827501784, 19898670440, 19969251991, 20039246377, 20108653527,
  20177473363, 20245705796, 20313350728, 20380408052, 20446877650, 20512759393, 20578053143, 20642758750, 20706876053, 20770404878,
  20833345041, 20895696342, 20957458572, 21018631506, 21079214908, 21139208526, 21198612094, 21257425331, 21315647941, 21373279612,
  21430320016, 21486768808, 21542625626, 21597890088, 21652561795, 21706640329, 21760125251, 21813016103, 21865312405, 21917013654,
  21968119324, 22018628865, 22068541702, 22117857233, 22166574830, 22214693836, 22262213563, 22309133293, 22355452275, 22401169724,
  22446284817, 22490796693, 22534704451, 22578007146, 22620703787, 22662793333, 22704274692, 22745146714, 22785408186, 22825057829,
  22864094289, 22902516129, 22940321820, 22977509725, 23014078080, 23050028252, 23085361590, 23120079426, 23154183074, 23187674187,
  23220554569, 23252825463, 23284488094, 23315543646, 23345993308, 23375838254, 23405079638, 23433718598, 23461756227, 23489193627,
  23516031881, 23542272056, 23567915200, 23592962317, 23617414367, 23641272345, 23664537282, 23687210082, 23709291605, 23730782802,
  23751684579, 23771997850, 23791723651, 23810862804, 23829416084, 23847384276, 23864768204, 23881568617, 23897786244, 23913421796,
  23928475965, 23942949426, 23956842863, 23970156943, 23982892282, 23995049478, 24006629141, 24017631862, 24028058273, 24037908926,
  24047184259, 24055884753, 24064010871, 24071563599, 24078542904, 24084949221, 24090782965, 24096044529, 24100734288, 24104852594,
  24108399781, 24111376161, 24113781991, 24115617541, 24116883061, 24117578778, 24117704900, 24117261611, 24116249038, 24114667322,
  24112516582, 24109796914, 24106508393, 24102651032, 24098224858, 24093229877, 24087666070, 24081533395, 24074831785, 24067561149,
  24059721371, 24051312271, 24042333684, 24032785418, 24022667258, 24011978961, 24000720258, 23988891363, 23976492888, 23963524385,
  23949985466, 23935875626, 23921194332, 23905941111, 23890115370, 23873716485, 23856744354, 23839198287, 23821077563, 23802381428,
  23783109095, 23763259744, 23742832520, 23721826632, 23700241156, 23678075129, 23655327552, 23631997494, 23608083878, 23583585591,
  23558501586, 23532830666, 23506571927, 23479724199, 23452286153, 23424256415, 23395633566, 23366416140, 23336602744, 23306191813,
  23275181731, 23243570830, 23211357389, 23178539763, 23145116117, 23111084559, 23076443137, 23041190036, 23005323283, 22968840535,
  22931739699, 22894018540, 22855674620, 22816705665, 22777109066, 22736882433, 22696022958, 22654527972, 22612394655, 22569620081,
  22526201249, 22482135034, 22437418180, 22392047342, 22346019055, 22299329731, 22251975666, 22203952989, 22155257828, 22105886011,
  22055833205, 22005094907, 21953666431, 21901542897, 21848719220, 21795190093, 21740949974, 21685993065, 21630313361, 21573904473,
  21516759689, 21458871945, 21400233790, 21340837345, 21280674262, 21219735666, 21158012117, 21095493467, 21032168802, 20968026325,
  20903053200, 20837235363, 20770557241, 20703001400, 20634548021, 20565173265, 20495414144, 20425268954, 20354735963, 20283813431,
  20212561197, 20141006507, 20069054939, 19996704691, 19923949675, 19850792315, 19777230752, 19703263105, 19628887475, 19554097553,
  19478895791, 19403280229, 19327248884, 19250799755, 19173926297, 19096621880, 19018893546, 18940748422, 18862165897, 18783139112,
  18703684614, 18623795512, 18543474344, 18462742801, 18381565107, 18299934118, 18217852326, 18135327158, 18052346409, 17968907649,
  17885008410, 17800646214, 17715818541, 17630527945, 17544771878, 17458542586, 17371837413, 17284658947, 17197004499, 17108881990,
  17020278037, 16931173654, 16841576779, 16751484529, 16660987596, 16569911677, 16478337056, 16386260717, 16293679605, 16200590621,
  16106990624, 16012876429, 15918244807, 15823086579, 15727404330, 15631194688, 15534454232, 15437179491, 15339366943, 15241006821,
  15142101694, 15042647878, 14942641642, 14842079175, 14740950150, 14639257123, 14536996126, 14434163098, 14330753927, 14226764434,
  14122190370, 14017027415, 13911264249, 13804903342, 13697940150, 13590370049, 13482188334, 13373390218, 13264058602, 13154261859,
  13043818644, 12932738565, 12821001336, 12708601451, 12595548691, 12481821962, 12367415464, 12252418307, 12136729292, 12020342231,
  11903250841, 11785448677, 11666929176, 11547685652, 11427728396, 11307033237, 11185593044, 11063400493, 10940466130, 10816764266,
  10692287101, 10567045333, 10441012015, 10314236330, 10186671408, 10058288982, 9929080035, 9799035278, 9668145203, 9536420907,
  9403831466, 9270366585, 9136015709, 9000767943, 8864634584, 8727581602, 8589597125, 8450668948, 8310818795, 8170017497,
  8028199653, 7885405791, 7741609418, 7596773397, 7450923565, 7303999737, 7156037313, 7006961872, 6856794586, 6705506636,
  6553077167, 6399490238, 6244721541, 6088745563, 5931543368, 5773091281, 5613364759, 5452340032, 5289984739, 5126294791,
  4961214800, 4794712877, 4626755396, 4457306553, 4286328074, 4113780095, 3939618968, 3763799165, 3586271235, 3406993605,
  3225894271, 3042911277, 2857977415, 2671018959, 2481954983, 2290696786, 2097145481, 1901195117, 1702714123, 1501560936,
  1297572686, 1090558765, 880295219, 666508240, 448862467, 226930272, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 566 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 436 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 99056391 99824270 1000000 tailC_130_1024 436 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 290605406934 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    290605406934 * 767879 ^ 100 ≤ 1 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 566, (runPrimalTours 566 130 1024 100 (gsInitList180 566)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 566) (b := 130) (epsP := 1024) (s_sub_b := 436) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 99056391) (bp := 99824270) (p := 767879) (q := 1000000)
    (D := 1000000000) (A := 290605406934) (B := 1) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 566 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 397) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 566 170 44000 5 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 396) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 566 171 44000 1 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 395) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 566 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 394) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 566 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 394) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 566 172 44000 22 c171_out = c172_out := by
  have ha0 : runPrimalTours 566 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 566 172 44000 22 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 566 172 44000 t c171_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 566 172 44000 14 8 c171_out).trans
        ((congrArg (runPrimalTours 566 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 566 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 566 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 168694392 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 566 W14_D_FIN W14_EPS_172 (runCone 566 w14OuterCone c172_out) = 168694392 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 168694392 D24 (1525489 * 1525489) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 566 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 566 566 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 566 566 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 566, (gsSchedUQ24_180 566 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 566 w14OuterStages = (runPrimalTours 566 172 W14_EPS_172 22 (runPrimalTours 566 171 W14_EPS_172 1 (runPrimalTours 566 170 W14_EPS_172 5 (runPrimalTours 566 169 W14_EPS_172 3 (runPrimalTours 566 130 W14_EPS_PRE 100 (gsInitList180 566)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 566 w14OuterStages = (runPrimalTours 566 172 44000 22 (runPrimalTours 566 171 44000 1 (runPrimalTours 566 170 44000 5 (runPrimalTours 566 169 44000 3 (runPrimalTours 566 130 1024 100 (gsInitList180 566)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 566, (runPrimalTours 566 169 44000 3 (runPrimalTours 566 130 1024 100 (gsInitList180 566))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 566, (runPrimalTours 566 170 44000 5 (runPrimalTours 566 169 44000 3 (runPrimalTours 566 130 1024 100 (gsInitList180 566)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr
  have h3 : ∀ r ≤ 566, (runPrimalTours 566 171 44000 1 (runPrimalTours 566 170 44000 5 (runPrimalTours 566 169 44000 3 (runPrimalTours 566 130 1024 100 (gsInitList180 566))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 566 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 566) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 566) (le_refl 566)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 566) (le_refl 566)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 168694392 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 566 W14_D_FIN W14_EPS_172
            (runCone 566 w14OuterCone (gsSchedUQ24_180 566 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 566 W14_D_FIN W14_EPS_172 (runCone 566 w14OuterCone c172_out) := hmono_n
      _ = 168694392 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((168694392 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1525489 * 1525489 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
