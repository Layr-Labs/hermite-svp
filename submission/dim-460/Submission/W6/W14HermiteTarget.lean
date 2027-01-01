import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 460` Hermite Multiplier (`gamma = 604112 / 10000 = 60.411200`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x23` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `137612547` (`gamma_exact = 60.411138 <= 60.411200`).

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
def W14_GAMMA_NUM : Nat := 604112
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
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
[0, 1159382592, 2313713408, 3462992448, 4607219712, 5746395200, 6880518912, 8009590848, 9133611008, 10252579392,
  11366496000, 12475360832, 13579173888, 14677935168, 15771644672, 16860302400, 17943908352, 19022462528, 20095964928, 21164415552,
  22227814400, 23286161472, 24339456768, 25387700288, 26430892032, 27469032000, 28502120192, 29530156608, 30553141248, 31571074112,
  32583955200, 33591784512, 34594562048, 35592287808, 36584961792, 37572584000, 38555154432, 39532673088, 40505139968, 41472555072,
  42434918400, 43392229952, 44344489728, 45291697728, 46233853952, 47170958400, 48103011072, 49030011968, 49951961088, 50868858432,
  51780704000, 52687497792, 53589239808, 54485930048, 55377568512, 56264155200, 57145690112, 58022173248, 58893604608, 59759984192,
  60621312000, 61477588032, 62328812288, 63174984768, 64016105472, 64852174400, 65683191552, 66509156928, 67330070528, 68145932352,
  68956742400, 69762500672, 70563207168, 71358861888, 72149464832, 72935016000, 73715515392, 74490963008, 75261358848, 76026702912,
  76786995200, 77542235712, 78292424448, 79037561408, 79777646592, 80512680000, 81242661632, 81967591488, 82687469568, 83402295872,
  84112070400, 84816793152, 85516464128, 86211083328, 86900650752, 87585166400, 88264630272, 88939042368, 89608402688, 90272711232,
  90931968000, 91586172992, 92235326208, 92879427648, 93518477312, 94152475200, 94781421312, 95405315648, 96024158208, 96637948992,
  97246688000, 97850375232, 98449010688, 99042594368, 99631126272, 100214606400, 100793034752, 101366411328, 101934736128, 102498009152,
  103056230400, 103609399872, 104157517568, 104700583488, 105238597632, 105771560000, 106299470592, 106822329408, 107340136448, 107852891712,
  108360595200, 108863246912, 109360846848, 109853395008, 110340891392, 110823336000, 111300728832, 111773069888, 112240359168, 112702596672,
  113159782400, 113611916352, 114058998528, 114501028928, 114938007552, 115369934400, 115796809472, 116218632768, 116635404288, 117047124032,
  117453792000, 117855408192, 118251972608, 118643485248, 119029946112, 119411355200, 119787712512, 120159018048, 120525271808, 120886473792,
  121242624000, 121593722432, 121939769088, 122280763968, 122616707072, 122947598400, 123273437952, 123594225728, 123909961728, 124220645952,
  124526278400, 124826859072, 125122387968, 125412865088, 125698290432, 125978664000, 126253985792, 126524255808, 126789474048, 127049640512,
  127304755200, 127554818112, 127799829248, 128039788608, 128274696192, 128504552000, 128729356032, 128949108288, 129163808768, 129373457472,
  129578054400, 129777599552, 129972092928, 130161534528, 130345924352, 130525262400, 130699548672, 130868783168, 131032965888, 131192096832,
  131346176000, 131495203392, 131639179008, 131778102848, 131911974912, 132040795200, 132164563712, 132283280448, 132396945408, 132505558592,
  132609120000, 132707629632, 132801087488, 132889493568, 132972847872, 133051150400, 133124401152, 133192600128, 133255747328, 133313842752,
  133366886400, 133414878272, 133457818368, 133495706688, 133528543232, 133556328000, 133579060992, 133596742208, 133609371648, 133616949312,
  133619475200, 133616949312, 133609371648, 133596742208, 133579060992, 133556328000, 133528543232, 133495706688, 133457818368, 133414878272,
  133366886400, 133313842752, 133255747328, 133192600128, 133124401152, 133051150400, 132972847872, 132889493568, 132801087488, 132707629632,
  132609120000, 132505558592, 132396945408, 132283280448, 132164563712, 132040795200, 131911974912, 131778102848, 131639179008, 131495203392,
  131346176000, 131192096832, 131032965888, 130868783168, 130699548672, 130525262400, 130345924352, 130161534528, 129972092928, 129777599552,
  129578054400, 129373457472, 129163808768, 128949108288, 128729356032, 128504552000, 128274696192, 128039788608, 127799829248, 127554818112,
  127304755200, 127049640512, 126789474048, 126524255808, 126253985792, 125978664000, 125698290432, 125412865088, 125122387968, 124826859072,
  124526278400, 124220645952, 123909961728, 123594225728, 123273437952, 122947598400, 122616707072, 122280763968, 121939769088, 121593722432,
  121242624000, 120886473792, 120525271808, 120159018048, 119787712512, 119411355200, 119029946112, 118643485248, 118251972608, 117855408192,
  117453792000, 117047124032, 116635404288, 116218632768, 115796809472, 115369934400, 114938007552, 114501028928, 114058998528, 113611916352,
  113159782400, 112702596672, 112240359168, 111773069888, 111300728832, 110823336000, 110340891392, 109853395008, 109360846848, 108863246912,
  108360595200, 107852891712, 107340136448, 106822329408, 106299470592, 105771560000, 105238597632, 104700583488, 104157517568, 103609399872,
  103056230400, 102498009152, 101934736128, 101366411328, 100793034752, 100214606400, 99631126272, 99042594368, 98449010688, 97850375232,
  97246688000, 96637948992, 96024158208, 95405315648, 94781421312, 94152475200, 93518477312, 92879427648, 92235326208, 91586172992,
  90931968000, 90272711232, 89608402688, 88939042368, 88264630272, 87585166400, 86900650752, 86211083328, 85516464128, 84816793152,
  84112070400, 83402295872, 82687469568, 81967591488, 81242661632, 80512680000, 79777646592, 79037561408, 78292424448, 77542235712,
  76786995200, 76026702912, 75261358848, 74490963008, 73715515392, 72935016000, 72149464832, 71358861888, 70563207168, 69762500672,
  68956742400, 68145932352, 67330070528, 66509156928, 65683191552, 64852174400, 64016105472, 63174984768, 62328812288, 61477588032,
  60621312000, 59759984192, 58893604608, 58022173248, 57145690112, 56264155200, 55377568512, 54485930048, 53589239808, 52687497792,
  51780704000, 50868858432, 49951961088, 49030011968, 48103011072, 47170958400, 46233853952, 45291697728, 44344489728, 43392229952,
  42434918400, 41472555072, 40505139968, 39532673088, 38555154432, 37572584000, 36584961792, 35592287808, 34594562048, 33591784512,
  32583955200, 31571074112, 30553141248, 29530156608, 28502120192, 27469032000, 26430892032, 25387700288, 24339456768, 23286161472,
  22227814400, 21164415552, 20095964928, 19022462528, 17943908352, 16860302400, 15771644672, 14677935168, 13579173888, 12475360832,
  11366496000, 10252579392, 9133611008, 8009590848, 6880518912, 5746395200, 4607219712, 3462992448, 2313713408, 1159382592,
  0]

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
[0, 166356535, 331993386, 496910582, 661108152, 824586127, 987344538, 1149383418, 1310702801, 1471302721,
  1631183213, 1790344314, 1948786060, 2106508489, 2263511638, 2419795547, 2575360254, 2730205799, 2884332222, 3037739562,
  3190427859, 3342397153, 3493647484, 3644178892, 3793991416, 3943085094, 4091459966, 4239116069, 4386053440, 4532272115,
  4677772130, 4822553519, 4966616314, 5109960547, 5252586248, 5394493446, 5535682167, 5676152435, 5815904273, 5954937701,
  6093252737, 6230849396, 6367727690, 6503887628, 6639329216, 6774052457, 6908057350, 7041343890, 7173912068, 7305761870,
  7436893279, 7567306272, 7697000821, 7825976894, 7954234451, 8081773448, 8208593833, 8334695549, 8460078531, 8584742707,
  8708687997, 8831914313, 8954421557, 9076209623, 9197278396, 9317627749, 9437257545, 9556167634, 9674357856, 9791828036,
  9908577985, 10024607499, 10139916358, 10254504324, 10368371176, 10481516712, 10593940748, 10705643116, 10816623662, 10926882250,
  11036418765, 11145233101, 11253325167, 11360694887, 11467342198, 11573267053, 11678469416, 11782949264, 11886706588, 11989741390,
  12092053684, 12193643494, 12294510857, 12394655819, 12494078437, 12592778778, 12690756917, 12788012939, 12884546938, 12980359016,
  13075449283, 13169817857, 13263464862, 13356390430, 13448594699, 13540077814, 13630839925, 13720881189, 13810201766, 13898801822,
  13986681527, 14073841055, 14160280584, 14246000296, 14331000381, 14415281040, 14498842477, 14581684897, 14663808505, 14745213506,
  14825900108, 14905868516, 14985118936, 15063651577, 15141466646, 15218564350, 15294944893, 15370608475, 15445555294, 15519785544,
  15593299417, 15666097100, 15738178777, 15809544625, 15880194818, 15950129524, 16019348904, 16087853116, 16155642309, 16222716629,
  16289076215, 16354721198, 16419651701, 16483867837, 16547369711, 16610157417, 16672231041, 16733590657, 16794236328, 16854168105,
  16913386028, 16971890125, 17029680410, 17086756884, 17143119535, 17198768337, 17253703248, 17307924209, 17361431147, 17414223970,
  17466302569, 17517666817, 17568316568, 17618251656, 17667471896, 17715977080, 17763766979, 17810841341, 17857199891, 17902842329,
  17947768329, 17991977540, 18035469581, 18078244044, 18120300492, 18161638456, 18202257437, 18242156900, 18281336276, 18319794959,
  18357532304, 18394547627, 18430840200, 18466409253, 18501253968, 18535373480, 18568766873, 18601433175, 18633371358, 18664580332,
  18695058944, 18724805971, 18753820117, 18782100008, 18809644185, 18836451096, 18862519091, 18887846408, 18912431166, 18936271347,
  18959364783, 18981709129, 19003301830, 19024145009, 19044240835, 19063591355, 19082198455, 19100064068, 19117190090, 19133579100,
  19149232317, 19164151567, 19178338639, 19191795285, 19204523220, 19216524121, 19227799628, 19238351344, 19248180789, 19257289491,
  19265678940, 19273350588, 19280305850, 19286546103, 19292072638, 19296886755, 19300989718, 19304382750, 19307067037, 19309043676,
  19310313775, 19310878403, 19310738590, 19309895327, 19308349563, 19306102210, 19303154137, 19299506122, 19295158954, 19290113382,
  19284370113, 19277929813, 19270793105, 19262961247, 19254436012, 19245217764, 19235306940, 19224703815, 19213408622, 19201421666,
  19188743088, 19175372983, 19161312131, 19146560528, 19131118122, 19114984814, 19098160454, 19080644845, 19062437740, 19043538971,
  19023948188, 19003664988, 18982688914, 18961019594, 18938656463, 18915598898, 18891846364, 18867398124, 18842253824, 18816412752,
  18789873985, 18762636538, 18734699361, 18706061340, 18676721454, 18646678454, 18615931019, 18584477760, 18552317212, 18519448010,
  18485868538, 18451577100, 18416571921, 18380851405, 18344413745, 18307256646, 18269378140, 18230776073, 18191448021, 18151391778,
  18110604691, 18069084401, 18026827995, 17983832745, 17940095722, 17895613861, 17850383996, 17804402800, 17757666776, 17710172308,
  17661915626, 17612892800, 17563099748, 17512532172, 17461185775, 17409055867, 17356137550, 17302425705, 17247914978, 17192599762,
  17136474188, 17079532096, 17021767024, 16963172181, 16903740509, 16843464452, 16782336035, 16720346831, 16657487911, 16593749794,
  16529122392, 16463594937, 16397155931, 16329792956, 16261492606, 16192240330, 16122020231, 16050814823, 15978604665, 15905367913,
  15831079656, 15755710198, 15679865091, 15603552258, 15526758320, 15449464293, 15371678118, 15293396914, 15214711377, 15135447206,
  15055684688, 14975420810, 14894652520, 14813376723, 14731590280, 14649290010, 14566472686, 14483129133, 14399261939, 14314867736,
  14229943106, 14144484582, 14058488645, 13971945532, 13884857816, 13797221816, 13709033806, 13620289978, 13530980009, 13441106460,
  13350665366, 13259652671, 13168064267, 13075895979, 12983143563, 12889802704, 12795862087, 12701324185, 12606184460, 12510438293,
  12414080985, 12317107753, 12219601504, 12121630616, 12023013751, 11923760521, 11823850647, 11723278629, 11622054254, 11520156434,
  11417579375, 11314412194, 11210553699, 11105997709, 11000737948, 10894767979, 10788081245, 10680671070, 10572547751, 10463687125,
  10354082071, 10243725273, 10132627286, 10020762430, 9908122914, 9794719447, 9680525091, 9565589039, 9449864432, 9333323014,
  9215955780, 9097753452, 8978706534, 8858826136, 8738081347, 8616461886, 8493957211, 8370556443, 8246270892, 8121066545,
  7994931546, 7867853706, 7739854766, 7610905577, 7480940756, 7350000852, 7218059391, 7085079259, 6951086315, 6816020399,
  6679916935, 6542701528, 6404395379, 6264969696, 6124403656, 5982681350, 5839778504, 5695669640, 5550335862, 5403753535,
  5255898159, 5106746010, 4956264777, 4804450424, 4651247620, 4496624536, 4340547614, 4182981120, 4023886859, 3863225051,
  3700952142, 3537022705, 3371387403, 3204004788, 3034802998, 2863720233, 2690689465, 2515637173, 2338482667, 2159137521,
  1977503174, 1793474066, 1606919102, 1417697318, 1225646610, 1030577393, 832267147, 630444210, 424776805, 214844465,
  0]

private def eVec130 : List Nat :=
[0, 10492929, 20941407, 31345099, 41703672, 52016796, 62284146, 72505402, 82680244, 92808360,
  102889438, 112923171, 122909257, 132847396, 142737293, 152578654, 162371193, 172114623, 181808663, 191453036,
  201047468, 210591688, 220085430, 229528429, 238920426, 248261165, 257550393, 266787860, 275973322, 285106535,
  294187260, 303215263, 312190312, 321112177, 329980634, 338795462, 347556441, 356263357, 364915998, 373514157,
  382057628, 390546209, 398979703, 407357914, 415680651, 423947724, 432158950, 440314145, 448413132, 456455733,
  464441777, 472371095, 480243520, 488058889, 495817043, 503517824, 511161078, 518746655, 526274408, 533744190,
  541155861, 548509283, 555804318, 563040835, 570218703, 577337796, 584397989, 591399162, 598341196, 605223975,
  612047388, 618811323, 625515675, 632160338, 638745214, 645270209, 651735233, 658140202, 664485037, 670769664,
  676994012, 683158017, 689261617, 695304757, 701287384, 707209452, 713070918, 718871742, 724611890, 730291332,
  735910041, 741467995, 746965175, 752401566, 757777159, 763091945, 768345922, 773539090, 778671452, 783743017,
  788753795, 793703801, 798593052, 803421569, 808189377, 812896504, 817542979, 822128838, 826654116, 831118854,
  835523095, 839866884, 844150271, 848373306, 852536044, 856638543, 860680861, 864663062, 868585210, 872447373,
  876249620, 879992025, 883674662, 887297609, 890860945, 894364753, 897809116, 901194122, 904519858, 907786416,
  910993888, 914142370, 917231959, 920262753, 923234854, 926148364, 929003389, 931800035, 934538411, 937218626,
  939840794, 942405027, 944911441, 947360153, 949751282, 952084948, 954361273, 956580380, 958742394, 960847443,
  962895652, 964887152, 966822073, 968700546, 970522706, 972288687, 973998624, 975652654, 977250916, 978793549,
  980280693, 981712491, 983089085, 984410618, 985677237, 986889086, 988046312, 989149065, 990197492, 991191743,
  992131969, 993018322, 993850953, 994630018, 995355668, 996028061, 996647350, 997213694, 997727248, 998188170,
  998596621, 998952758, 999256741, 999508732, 999708891, 999857381, 999954363, 1000000000, 999994456, 999937896,
  999830482, 999672381, 999463758, 999204779, 998895610, 998536418, 998127370, 997668633, 997160376, 996602767,
  995995974, 995340167, 994635514, 993882392, 993081173, 992232227, 991335922, 990392621, 989402686, 988366476,
  987284347, 986156653, 984983742, 983765964, 982503664, 981197184, 979846863, 978453040, 977016048, 975536220,
  974013885, 972449371, 970843001, 969195098, 967505982, 965775968, 964005372, 962194506, 960343680, 958453201,
  956523374, 954554502, 952546886, 950500822, 948416607, 946294535, 944134896, 941937980, 939704074, 937433461,
  935126424, 932783244, 930404199, 927989563, 925539612, 923054617, 920534847, 917980570, 915392051, 912769554,
  910113339, 907423668, 904700796, 901944979, 899156471, 896335522, 893482384, 890597303, 887680524, 884732292,
  881752850, 878742435, 875701288, 872629645, 869527739, 866395804, 863234071, 860042769, 856822126, 853572366,
  850293715, 846986394, 843650624, 840286624, 836894611, 833474800, 830027406, 826552639, 823050712, 819521833,
  815966209, 812384046, 808775548, 805140918, 801480356, 797794062, 794082235, 790345070, 786582763, 782795506,
  778983492, 775146912, 771285953, 767400804, 763491651, 759558679, 755602070, 751622006, 747618668, 743592236,
  739542885, 735470794, 731376136, 727259086, 723119815, 718958495, 714775295, 710570384, 706343928, 702096093,
  697827044, 693536944, 689225954, 684894236, 680541949, 676169251, 671776299, 667363249, 662930255, 658477472,
  654005051, 649513143, 645001898, 640471465, 635921991, 631353623, 626766507, 622160786, 617536604, 612894102,
  608233422, 603554704, 598875986, 594197268, 589518550, 584839832, 580161114, 575482396, 570803678, 566124960,
  561446242, 556767524, 552088806, 547410088, 542731370, 538052652, 533373934, 528695216, 524016498, 519337780,
  514659062, 509980344, 505301626, 500622908, 495944190, 491265472, 486586754, 481908036, 477229318, 472550600,
  467871882, 463193164, 458514446, 453835728, 449157010, 444478292, 439799574, 435120856, 430442138, 425763420,
  421084702, 416405984, 411727266, 407048548, 402369830, 397691112, 393012394, 388333676, 383654958, 378976239,
  374297520, 369618801, 364940082, 360261363, 355582644, 350903925, 346225206, 341546487, 336867768, 332189049,
  327510330, 322831611, 318152892, 313474173, 308795454, 304116735, 299438016, 294759297, 290080578, 285401859,
  280723140, 276044421, 271365702, 266686983, 262008264, 257329545, 252650826, 247972107, 243293388, 238614669,
  233935950, 229257231, 224578512, 219899793, 215221074, 210542355, 205863636, 201184917, 196506198, 191827479,
  187148760, 182470041, 177791322, 173112603, 168433884, 163755165, 159076446, 154397727, 149719008, 145040289,
  140361570, 135682851, 131004132, 126325413, 121646694, 116967975, 112289256, 107610537, 102931818, 98253099,
  93574380, 88895661, 84216942, 79538223, 74859504, 70180785, 65502066, 60823347, 56144628, 51465909,
  46787190, 42108471, 37429752, 32751033, 28072314, 23393595, 18714876, 14036157, 9357438, 4678719,
  0]

private def u130 : List Nat :=
[0, 166356536, 331993387, 496910583, 661108153, 824586128, 987344539, 1149383419, 1310702802, 1471302722,
  1631183214, 1790344315, 1948786061, 2106508490, 2263511639, 2419795549, 2575360256, 2730205801, 2884332224, 3037739564,
  3190427861, 3342397155, 3493647486, 3644178894, 3793991418, 3943085096, 4091459968, 4239116071, 4386053442, 4532272117,
  4677772133, 4822553522, 4966616317, 5109960550, 5252586251, 5394493449, 5535682170, 5676152438, 5815904276, 5954937704,
  6093252740, 6230849399, 6367727693, 6503887631, 6639329219, 6774052460, 6908057354, 7041343894, 7173912072, 7305761874,
  7436893283, 7567306276, 7697000825, 7825976898, 7954234455, 8081773452, 8208593837, 8334695553, 8460078535, 8584742711,
  8708688001, 8831914317, 8954421561, 9076209627, 9197278400, 9317627754, 9437257550, 9556167639, 9674357861, 9791828041,
  9908577990, 10024607504, 10139916363, 10254504329, 10368371181, 10481516717, 10593940753, 10705643121, 10816623667, 10926882255,
  11036418770, 11145233106, 11253325172, 11360694892, 11467342203, 11573267058, 11678469421, 11782949270, 11886706594, 11989741396,
  12092053690, 12193643500, 12294510863, 12394655825, 12494078443, 12592778784, 12690756923, 12788012945, 12884546944, 12980359022,
  13075449289, 13169817863, 13263464868, 13356390436, 13448594705, 13540077820, 13630839931, 13720881195, 13810201772, 13898801828,
  13986681533, 14073841061, 14160280590, 14246000302, 14331000387, 14415281046, 14498842484, 14581684904, 14663808512, 14745213513,
  14825900115, 14905868523, 14985118943, 15063651584, 15141466653, 15218564357, 15294944900, 15370608482, 15445555301, 15519785551,
  15593299424, 15666097107, 15738178784, 15809544632, 15880194825, 15950129531, 16019348911, 16087853123, 16155642316, 16222716636,
  16289076222, 16354721205, 16419651708, 16483867844, 16547369718, 16610157424, 16672231048, 16733590664, 16794236335, 16854168112,
  16913386035, 16971890132, 17029680417, 17086756891, 17143119542, 17198768344, 17253703255, 17307924216, 17361431154, 17414223977,
  17466302576, 17517666824, 17568316575, 17618251663, 17667471903, 17715977087, 17763766986, 17810841348, 17857199898, 17902842336,
  17947768336, 17991977547, 18035469588, 18078244051, 18120300499, 18161638463, 18202257444, 18242156907, 18281336283, 18319794966,
  18357532311, 18394547634, 18430840207, 18466409260, 18501253975, 18535373487, 18568766880, 18601433182, 18633371365, 18664580339,
  18695058951, 18724805978, 18753820124, 18782100015, 18809644192, 18836451103, 18862519098, 18887846415, 18912431173, 18936271354,
  18959364790, 18981709136, 19003301837, 19024145016, 19044240842, 19063591362, 19082198462, 19100064075, 19117190097, 19133579107,
  19149232324, 19164151574, 19178338646, 19191795292, 19204523227, 19216524128, 19227799635, 19238351351, 19248180796, 19257289498,
  19265678947, 19273350595, 19280305857, 19286546110, 19292072645, 19296886762, 19300989725, 19304382757, 19307067044, 19309043683,
  19310313782, 19310878410, 19310738597, 19309895334, 19308349570, 19306102217, 19303154144, 19299506129, 19295158961, 19290113389,
  19284370120, 19277929820, 19270793112, 19262961254, 19254436019, 19245217771, 19235306947, 19224703822, 19213408629, 19201421673,
  19188743095, 19175372990, 19161312138, 19146560535, 19131118129, 19114984821, 19098160461, 19080644852, 19062437747, 19043538978,
  19023948195, 19003664995, 18982688921, 18961019601, 18938656470, 18915598905, 18891846371, 18867398131, 18842253830, 18816412758,
  18789873991, 18762636544, 18734699367, 18706061346, 18676721460, 18646678460, 18615931025, 18584477766, 18552317218, 18519448016,
  18485868544, 18451577106, 18416571927, 18380851411, 18344413751, 18307256652, 18269378146, 18230776079, 18191448027, 18151391784,
  18110604697, 18069084407, 18026828001, 17983832751, 17940095728, 17895613867, 17850384002, 17804402806, 17757666782, 17710172314,
  17661915632, 17612892806, 17563099754, 17512532178, 17461185781, 17409055873, 17356137556, 17302425710, 17247914983, 17192599767,
  17136474193, 17079532101, 17021767029, 16963172186, 16903740514, 16843464457, 16782336040, 16720346836, 16657487916, 16593749799,
  16529122397, 16463594942, 16397155936, 16329792961, 16261492611, 16192240335, 16122020236, 16050814828, 15978604670, 15905367918,
  15831079661, 15755710203, 15679865096, 15603552263, 15526758325, 15449464298, 15371678123, 15293396919, 15214711381, 15135447210,
  15055684692, 14975420814, 14894652524, 14813376727, 14731590284, 14649290014, 14566472690, 14483129137, 14399261943, 14314867740,
  14229943110, 14144484586, 14058488649, 13971945536, 13884857820, 13797221820, 13709033810, 13620289982, 13530980013, 13441106464,
  13350665370, 13259652675, 13168064271, 13075895983, 12983143567, 12889802708, 12795862091, 12701324189, 12606184464, 12510438296,
  12414080988, 12317107756, 12219601507, 12121630619, 12023013754, 11923760524, 11823850650, 11723278632, 11622054257, 11520156437,
  11417579378, 11314412197, 11210553702, 11105997712, 11000737951, 10894767982, 10788081248, 10680671073, 10572547754, 10463687128,
  10354082074, 10243725276, 10132627289, 10020762433, 9908122917, 9794719450, 9680525094, 9565589042, 9449864435, 9333323016,
  9215955782, 9097753454, 8978706536, 8858826138, 8738081349, 8616461888, 8493957213, 8370556445, 8246270894, 8121066547,
  7994931548, 7867853708, 7739854768, 7610905579, 7480940758, 7350000854, 7218059393, 7085079261, 6951086317, 6816020401,
  6679916937, 6542701530, 6404395381, 6264969698, 6124403658, 5982681352, 5839778506, 5695669642, 5550335864, 5403753537,
  5255898160, 5106746011, 4956264778, 4804450425, 4651247621, 4496624537, 4340547615, 4182981121, 4023886860, 3863225052,
  3700952143, 3537022706, 3371387404, 3204004789, 3034802999, 2863720234, 2690689466, 2515637174, 2338482668, 2159137522,
  1977503175, 1793474067, 1606919103, 1417697319, 1225646611, 1030577394, 832267148, 630444211, 424776806, 214844466,
  0]

private def c172_m0 : List Nat :=
[0, 137614566, 274637371, 411068536, 546908181, 682156428, 816813400, 950879220, 1084354013, 1217237902,
  1349531013, 1481233471, 1612345400, 1742866925, 1872798172, 2002139264, 2130890326, 2259051480, 2386622850, 2513604557,
  2639996722, 2765799464, 2891012902, 3015637154, 3139672334, 3263118557, 3385975934, 3508244576, 3629924590, 3751016082,
  3871519159, 3991433931, 4110760503, 4229498979, 4347649458, 4465212037, 4582186808, 4698573861, 4814373279, 4929585147,
  5044209543, 5158246542, 5271696214, 5384558623, 5496833829, 5608521885, 5719622841, 5830136741, 5940063622, 6049403517,
  6158156451, 6266322444, 6373901509, 6480893653, 6587298876, 6693117172, 6798348530, 6902992930, 7007050344, 7110520737,
  7213404064, 7315700274, 7417409306, 7518531091, 7619065549, 7719012592, 7818372122, 7917144032, 8015328204, 8112924509,
  8209932808, 8306352952, 8402184780, 8497428118, 8592082781, 8686148571, 8779625277, 8872512675, 8964810529, 9056518586,
  9147636581, 9238164233, 9328101246, 9417447308, 9506202091, 9594365250, 9681936422, 9768915227, 9855301265, 9941094118,
  10026293347, 10110898493, 10194909077, 10278324596, 10361144524, 10443368311, 10524995382, 10606025135, 10686456942, 10766290146,
  10845524059, 10924157963, 11002191107, 11079622706, 11156451937, 11232677939, 11308299811, 11383316608, 11457727339, 11531530964,
  11604726390, 11677312467, 11749287982, 11820651656, 11891402136, 11961537984, 12031057671, 12099959561, 12168241889, 12235906022,
  12302953310, 12369385084, 12435202658, 12500407687, 12565001973, 12628986759, 12692363272, 12755132694, 12817296216, 12878855010,
  12939810232, 13000163018, 13059914462, 13119065667, 13177617716, 13235571675, 13292928592, 13349689472, 13405855274, 13461426994,
  13516405662, 13570792183, 13624587418, 13677792317, 13730407785, 13782434737, 13833874210, 13884727024, 13934993955, 13984675789,
  14033773349, 14082287384, 14130218623, 14177567778, 14224335541, 14270522586, 14316129598, 14361157243, 14405606138, 14449476881,
  14492770082, 14535486331, 14577626262, 14619190426, 14660179260, 14700593247, 14740432849, 14779699052, 14818391824, 14856511599,
  14894058792, 14931033796, 14967436986, 15003268716, 15038529318, 15073219104, 15107338332, 15140887272, 15173866173, 15206275264,
  15238114751, 15269384819, 15300085595, 15330217220, 15359779813, 15388773470, 15417198266, 15445054214, 15472341342, 15499059655,
  15525209134, 15550789737, 15575801397, 15600244024, 15624117502, 15647421650, 15670156303, 15692321271, 15713916337, 15734941259,
  15755395767, 15775280077, 15794594799, 15813339486, 15831513750, 15849117086, 15866148961, 15882608902, 15898496316, 15913810579,
  15928551589, 15942718657, 15956311061, 15969328047, 15981768828, 15993632584, 16004918460, 16015625667, 16025753278, 16035300332,
  16044265830, 16052648840, 16060448287, 16067663055, 16074292099, 16080334222, 16085788520, 16090653822, 16094928800, 16098612081,
  16101702245, 16104197826, 16106097430, 16107399493, 16108102399, 16108204481, 16107704017, 16106599361, 16104888680, 16102570081,
  16099641612, 16096101459, 16091947647, 16087177835, 16081789929, 16075781695, 16069150694, 16061894653, 16054010962, 16045497232,
  16036350654, 16026568560, 16016148129, 16005086436, 15993380480, 15981027136, 15968023148, 15954365170, 15940049738, 15925073264,
  15909432044, 15893122207, 15876139881, 15858480894, 15840140913, 15821115434, 15801399773, 15780989049, 15759878178, 15738061851,
  15715534527, 15692290408, 15668323490, 15643627383, 15618195375, 15592020403, 15565095015, 15537411332, 15508961006, 15479735163,
  15449724363, 15418918457, 15387306532, 15354876790, 15321616396, 15287511286, 15252545885, 15216702761, 15179962096, 15142300049,
  15104253637, 15065821156, 15027000874, 14987791051, 14948251526, 14908409545, 14868170686, 14827533147, 14786490839, 14745046188,
  14703197334, 14660942396, 14618279475, 14575202262, 14531713209, 14487810356, 14443491720, 14398755300, 14353594551, 14308002842,
  14261987217, 14215554802, 14168684985, 14121370908, 14073629119, 14025452726, 13976844267, 13927825433, 13878360448, 13828442168,
  13778073085, 13727260626, 13675992586, 13624266535, 13572080005, 13519430518, 13466315554, 13412737667, 13358694309, 13304177726,
  13249185262, 13193719505, 13137777766, 13081367966, 13024476722, 12967085048, 12909200882, 12850821341, 12792037117, 12732673907,
  12672811995, 12612448365, 12551579961, 12490203686, 12428316398, 12365914912, 12302995999, 12239550480, 12175580939, 12111084005,
  12046056258, 11980494226, 11914394386, 11847746973, 11780554555, 11712813447, 11644519920, 11575670162, 11506253846, 11436273528,
  11365725240, 11294604921, 11222908459, 11150631674, 11077770319, 11004320073, 10930269616, 10855621417, 10780370933, 10704513541,
  10628044535, 10550959128, 10473340221, 10395256187, 10316525681, 10237158311, 10157133791, 10076446615, 9995106564, 9913092544,
  9830398755, 9747114307, 9663138001, 9578463649, 9493084968, 9406995513, 9320188721, 9232657906, 9144413359, 9055430908,
  8965703424, 8875223582, 8784001928, 8692012773, 8599248317, 8505719258, 8411398649, 8316335673, 8220483459, 8123813742,
  8026317504, 7927985456, 7828808090, 7728796503, 7627919770, 7526167597, 7423529430, 7319994373, 7215573723, 7110233450,
  7003961682, 6896746214, 6788608770, 6679520181, 6569415046, 6458333893, 6346250229, 6233126917, 6118989794, 6003778675,
  5887528960, 5770166227, 5651711650, 5532136409, 5411419649, 5289545429, 5166489441, 5042226172, 4916736686, 4789997308,
  4661983495, 4532671477, 4402028893, 4270051654, 4136684372, 4001895157, 3865650385, 3727914250, 3588648480, 3447813210,
  3305364792, 3161257698, 3015442476, 2867877554, 2718490929, 2567220643, 2413999490, 2258753742, 2101402475, 1941856987,
  1780018391, 1615780736, 1449012451, 1279571973, 1107296432, 931995220, 753444383, 571370113, 385437049, 195217563,
  0]

private def c172_out : List Nat :=
[0, 137612550, 274633351, 411062523, 546900187, 682146464, 816801478, 950865352, 1084338210, 1217220177,
  1349511377, 1481211935, 1612321977, 1742841627, 1872771010, 2002110251, 2130859473, 2259018800, 2386588354, 2513568257,
  2639958630, 2765759593, 2890971264, 3015593761, 3139627198, 3263071690, 3385927349, 3508194284, 3629872604, 3750962415,
  3871463823, 3991376937, 4110701864, 4229438707, 4347587566, 4465148537, 4582121713, 4698507183, 4814305031, 4929515341,
  5044138192, 5158173658, 5271621809, 5384482709, 5496756419, 5608442992, 5719542477, 5830054919, 5939980354, 6049318815,
  6158070328, 6266234912, 6373812581, 6480803341, 6587207193, 6693024131, 6798254143, 6902897210, 7006953303, 7110422387,
  7213304419, 7315599346, 7417307108, 7518427635, 7618960848, 7718906658, 7818264968, 7917035670, 8015218646, 8112813768,
  8209820897, 8306239884, 8402070566, 8497312771, 8591966314, 8686030996, 8779506607, 8872392923, 8964689706, 9056396706,
  9147513656, 9238040275, 9327976268, 9417321322, 9506075110, 9594237286, 9681807488, 9768785335, 9855170427, 9940962346,
  10026160654, 10110764892, 10194774580, 10278189215, 10361008271, 10443231199, 10524857423, 10605886342, 10686317327, 10766149721,
  10845382837, 10924015956, 11002048328, 11079479166, 11156307649, 11232532915, 11308154063, 11383170149, 11457580181, 11531383119,
  11604577870, 11677163284, 11749138148, 11820501184, 11891251037, 11961386270, 12030905354, 12099806653, 12168088402, 12235751968,
  12302798701, 12369229932, 12435046975, 12500251484, 12564845262, 12628829552, 12692205580, 12754974528, 12817137587, 12878695930,
  12939650712, 13000003069, 13059754096, 13118904894, 13177456547, 13235410121, 13292766665, 13349527182, 13405692632, 13461264010,
  13516242347, 13570628548, 13624423472, 13677628071, 13730243249, 13782269922, 13833709125, 13884561680, 13934828363, 13984509958,
  14033607289, 14082121105, 14130052135, 14177401091, 14224168664, 14270355529, 14315962371, 14360989855, 14405438599, 14449309201,
  14492602270, 14535318396, 14577458213, 14619022272, 14660011011, 14700424912, 14740264437, 14779530572, 14818223285, 14856343010,
  14893890161, 14930865133, 14967268300, 15003100015, 15038360611, 15073050400, 15107169639, 15140718598, 15173697527, 15206106654,
  15237946186, 15269216307, 15299917144, 15330048838, 15359611509, 15388605252, 15417030142, 15444886192, 15472173430, 15498891861,
  15525041466, 15550622203, 15575634005, 15600076781, 15623950416, 15647254729, 15669989555, 15692154703, 15713749956, 15734775073,
  15755229784, 15775114303, 15794429242, 15813174154, 15831348649, 15848952224, 15865984345, 15882444539, 15898332213, 15913646743,
  15928388027, 15942555376, 15956148068, 15969165349, 15981606433, 15993470498, 16004756690, 16015464219, 16025592160, 16035139550,
  16044105390, 16052488749, 16060288551, 16067503681, 16074133094, 16080175592, 16085630272, 16090495962, 16094771334, 16098455015,
  16101545586, 16104041580, 16105941604, 16107244092, 16107947430, 16108049949, 16107549928, 16106445722, 16104735496, 16102417358,
  16099489356, 16095949676, 16091796343, 16087027016, 16081639601, 16075631863, 16069001364, 16061745831, 16053862653, 16045349442,
  16036203389, 16026421825, 16016001930, 16004940778, 15993235368, 15980882576, 15967879145, 15954221730, 15939906866, 15924930966,
  15909290325, 15892981072, 15875999335, 15858340942, 15840001560, 15820976686, 15801261634, 15780851524, 15759741272, 15737925570,
  15715398875, 15692155391, 15668189112, 15643493649, 15618062290, 15591887971, 15564963241, 15537280221, 15508830563, 15479605392,
  15449595269, 15418790045, 15387178806, 15354749756, 15321490058, 15287385648, 15252420952, 15216578537, 15179838585, 15142177256,
  15104131562, 15065699799, 15026880235, 14987671130, 14948132323, 14908291060, 14868052919, 14827416098, 14786374509, 14744930576,
  14703082440, 14660828220, 14618166017, 14575089522, 14531601187, 14487699052, 14443381134, 14398645432, 14353485401, 14307894410,
  14261879503, 14215447806, 14168578708, 14121265350, 14073524279, 14025348604, 13976740863, 13927722747, 13878258480, 13828340918,
  13777972553, 13727160812, 13675893490, 13624168157, 13571982345, 13519333576, 13466219330, 13412642161, 13358599521, 13304083656,
  13249091910, 13193626871, 13137685850, 13081276768, 13024386242, 12966995286, 12909111838, 12850733015, 12791949509, 12732587017,
  12672725823, 12612362911, 12551495226, 12490119669, 12428233099, 12365832331, 12302914136, 12239469335, 12175500513, 12111004297,
  12045977268, 11980415954, 11914316833, 11847670138, 11780478438, 11712738048, 11644445239, 11575596199, 11506180601, 11436201001,
  11365653431, 11294533830, 11222838086, 11150562020, 11077701383, 11004251855, 10930202116, 10855554636, 10780304871, 10704448197,
  10627979909, 10550895220, 10473277031, 10395193715, 10316463927, 10237097275, 10157073473, 10076387015, 9995047682, 9913034380,
  9830341309, 9747057579, 9663081991, 9578408357, 9493030394, 9406941657, 9320135583, 9232605486, 9144361657, 9055379924,
  8965653158, 8875174034, 8783953098, 8691964661, 8599200923, 8505672582, 8411352691, 8316290433, 8220438937, 8123769938,
  8026274418, 7927943088, 7828766440, 7728755571, 7627879556, 7526128102, 7423490653, 7319956314, 7215536382, 7110196827,
  7003925777, 6896711027, 6788574301, 6679486430, 6569382013, 6458301578, 6346218632, 6233096038, 6118959633, 6003749232,
  5887500235, 5770138221, 5651684362, 5532109839, 5411393797, 5289520295, 5166465025, 5042202474, 4916713706, 4789975046,
  4661961951, 4532650651, 4402008785, 4270032264, 4136665700, 4001877204, 3865633150, 3727897734, 3588632682, 3447798130,
  3305350430, 3161244054, 3015429550, 2867865347, 2718479440, 2567209872, 2413989437, 2258744408, 2101393859, 1941849089,
  1780011211, 1615774274, 1449006707, 1279566947, 1107292124, 931991630, 753441511, 571367959, 385435613, 195216845,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 460 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 330 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 86155230 86823100 1000000 tailC_130_1024 330 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 201879644194 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    201879644194 * 667870 ^ 60 ≤ 7 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 7 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 460, (runPrimalTours 460 130 1024 60 (gsInitList180 460)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 460) (b := 130) (epsP := 1024) (s_sub_b := 330) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 86155230) (bp := 86823100) (p := 667870) (q := 1000000)
    (D := 1000000000) (A := 201879644194) (B := 7) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 460 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 288) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 460 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 288) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 460 172 44000 23 u130 = c172_out := by
  have ha0 : runPrimalTours 460 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 460 172 44000 23 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 460 172 44000 t u130) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 460 172 44000 14 9 u130).trans
        ((congrArg (runPrimalTours 460 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 460 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 460 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 137612547 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 460 W14_D_FIN W14_EPS_172 (runCone 460 w14OuterCone c172_out) = 137612547 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 137612547 D24 (604112 * 604112) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 460 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 460 460 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 460 460 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 460, (gsSchedUQ24_180 460 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 460 w14OuterStages = (runPrimalTours 460 172 W14_EPS_172 23 (runPrimalTours 460 130 W14_EPS_PRE 60 (gsInitList180 460))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 460 w14OuterStages = (runPrimalTours 460 172 44000 23 (runPrimalTours 460 130 1024 60 (gsInitList180 460))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 460 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 460) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 460) (le_refl 460)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 460) (le_refl 460)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 137612547 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 460 W14_D_FIN W14_EPS_172
            (runCone 460 w14OuterCone (gsSchedUQ24_180 460 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 460 W14_D_FIN W14_EPS_172 (runCone 460 w14OuterCone c172_out) := hmono_n
      _ = 137612547 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((137612547 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((604112 * 604112 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
