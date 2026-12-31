import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 548` Hermite Multiplier (`gamma = 1304223 / 10000 = 130.422300`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 169x4 -> 170x3 -> 171x2 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `163435985` (`gamma_exact = 130.421552 <= 130.422300`).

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
def W14_GAMMA_NUM : Nat := 1304223
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 169 4 W14_EPS_172
  , .primal 170 3 W14_EPS_172
  , .primal 171 2 W14_EPS_172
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
[0, 1381660736, 2758269696, 4129826880, 5496332288, 6857785920, 8214187776, 9565537856, 10911836160, 12253082688,
  13589277440, 14920420416, 16246511616, 17567551040, 18883538688, 20194474560, 21500358656, 22801190976, 24096971520, 25387700288,
  26673377280, 27954002496, 29229575936, 30500097600, 31765567488, 33025985600, 34281351936, 35531666496, 36776929280, 38017140288,
  39252299520, 40482406976, 41707462656, 42927466560, 44142418688, 45352319040, 46557167616, 47756964416, 48951709440, 50141402688,
  51326044160, 52505633856, 53680171776, 54849657920, 56014092288, 57173474880, 58327805696, 59477084736, 60621312000, 61760487488,
  62894611200, 64023683136, 65147703296, 66266671680, 67380588288, 68489453120, 69593266176, 70692027456, 71785736960, 72874394688,
  73958000640, 75036554816, 76110057216, 77178507840, 78241906688, 79300253760, 80353549056, 81401792576, 82444984320, 83483124288,
  84516212480, 85544248896, 86567233536, 87585166400, 88598047488, 89605876800, 90608654336, 91606380096, 92599054080, 93586676288,
  94569246720, 95546765376, 96519232256, 97486647360, 98449010688, 99406322240, 100358582016, 101305790016, 102247946240, 103185050688,
  104117103360, 105044104256, 105966053376, 106882950720, 107794796288, 108701590080, 109603332096, 110500022336, 111391660800, 112278247488,
  113159782400, 114036265536, 114907696896, 115774076480, 116635404288, 117491680320, 118342904576, 119189077056, 120030197760, 120866266688,
  121697283840, 122523249216, 123344162816, 124160024640, 124970834688, 125776592960, 126577299456, 127372954176, 128163557120, 128949108288,
  129729607680, 130505055296, 131275451136, 132040795200, 132801087488, 133556328000, 134306516736, 135051653696, 135791738880, 136526772288,
  137256753920, 137981683776, 138701561856, 139416388160, 140126162688, 140830885440, 141530556416, 142225175616, 142914743040, 143599258688,
  144278722560, 144953134656, 145622494976, 146286803520, 146946060288, 147600265280, 148249418496, 148893519936, 149532569600, 150166567488,
  150795513600, 151419407936, 152038250496, 152652041280, 153260780288, 153864467520, 154463102976, 155056686656, 155645218560, 156228698688,
  156807127040, 157380503616, 157948828416, 158512101440, 159070322688, 159623492160, 160171609856, 160714675776, 161252689920, 161785652288,
  162313562880, 162836421696, 163354228736, 163866984000, 164374687488, 164877339200, 165374939136, 165867487296, 166354983680, 166837428288,
  167314821120, 167787162176, 168254451456, 168716688960, 169173874688, 169626008640, 170073090816, 170515121216, 170952099840, 171384026688,
  171810901760, 172232725056, 172649496576, 173061216320, 173467884288, 173869500480, 174266064896, 174657577536, 175044038400, 175425447488,
  175801804800, 176173110336, 176539364096, 176900566080, 177256716288, 177607814720, 177953861376, 178294856256, 178630799360, 178961690688,
  179287530240, 179608318016, 179924054016, 180234738240, 180540370688, 180840951360, 181136480256, 181426957376, 181712382720, 181992756288,
  182268078080, 182538348096, 182803566336, 183063732800, 183318847488, 183568910400, 183813921536, 184053880896, 184288788480, 184518644288,
  184743448320, 184963200576, 185177901056, 185387549760, 185592146688, 185791691840, 185986185216, 186175626816, 186360016640, 186539354688,
  186713640960, 186882875456, 187047058176, 187206189120, 187360268288, 187509295680, 187653271296, 187792195136, 187926067200, 188054887488,
  188178656000, 188297372736, 188411037696, 188519650880, 188623212288, 188721721920, 188815179776, 188903585856, 188986940160, 189065242688,
  189138493440, 189206692416, 189269839616, 189327935040, 189380978688, 189428970560, 189471910656, 189509798976, 189542635520, 189570420288,
  189593153280, 189610834496, 189623463936, 189631041600, 189633567488, 189631041600, 189623463936, 189610834496, 189593153280, 189570420288,
  189542635520, 189509798976, 189471910656, 189428970560, 189380978688, 189327935040, 189269839616, 189206692416, 189138493440, 189065242688,
  188986940160, 188903585856, 188815179776, 188721721920, 188623212288, 188519650880, 188411037696, 188297372736, 188178656000, 188054887488,
  187926067200, 187792195136, 187653271296, 187509295680, 187360268288, 187206189120, 187047058176, 186882875456, 186713640960, 186539354688,
  186360016640, 186175626816, 185986185216, 185791691840, 185592146688, 185387549760, 185177901056, 184963200576, 184743448320, 184518644288,
  184288788480, 184053880896, 183813921536, 183568910400, 183318847488, 183063732800, 182803566336, 182538348096, 182268078080, 181992756288,
  181712382720, 181426957376, 181136480256, 180840951360, 180540370688, 180234738240, 179924054016, 179608318016, 179287530240, 178961690688,
  178630799360, 178294856256, 177953861376, 177607814720, 177256716288, 176900566080, 176539364096, 176173110336, 175801804800, 175425447488,
  175044038400, 174657577536, 174266064896, 173869500480, 173467884288, 173061216320, 172649496576, 172232725056, 171810901760, 171384026688,
  170952099840, 170515121216, 170073090816, 169626008640, 169173874688, 168716688960, 168254451456, 167787162176, 167314821120, 166837428288,
  166354983680, 165867487296, 165374939136, 164877339200, 164374687488, 163866984000, 163354228736, 162836421696, 162313562880, 161785652288,
  161252689920, 160714675776, 160171609856, 159623492160, 159070322688, 158512101440, 157948828416, 157380503616, 156807127040, 156228698688,
  155645218560, 155056686656, 154463102976, 153864467520, 153260780288, 152652041280, 152038250496, 151419407936, 150795513600, 150166567488,
  149532569600, 148893519936, 148249418496, 147600265280, 146946060288, 146286803520, 145622494976, 144953134656, 144278722560, 143599258688,
  142914743040, 142225175616, 141530556416, 140830885440, 140126162688, 139416388160, 138701561856, 137981683776, 137256753920, 136526772288,
  135791738880, 135051653696, 134306516736, 133556328000, 132801087488, 132040795200, 131275451136, 130505055296, 129729607680, 128949108288,
  128163557120, 127372954176, 126577299456, 125776592960, 124970834688, 124160024640, 123344162816, 122523249216, 121697283840, 120866266688,
  120030197760, 119189077056, 118342904576, 117491680320, 116635404288, 115774076480, 114907696896, 114036265536, 113159782400, 112278247488,
  111391660800, 110500022336, 109603332096, 108701590080, 107794796288, 106882950720, 105966053376, 105044104256, 104117103360, 103185050688,
  102247946240, 101305790016, 100358582016, 99406322240, 98449010688, 97486647360, 96519232256, 95546765376, 94569246720, 93586676288,
  92599054080, 91606380096, 90608654336, 89605876800, 88598047488, 87585166400, 86567233536, 85544248896, 84516212480, 83483124288,
  82444984320, 81401792576, 80353549056, 79300253760, 78241906688, 77178507840, 76110057216, 75036554816, 73958000640, 72874394688,
  71785736960, 70692027456, 69593266176, 68489453120, 67380588288, 66266671680, 65147703296, 64023683136, 62894611200, 61760487488,
  60621312000, 59477084736, 58327805696, 57173474880, 56014092288, 54849657920, 53680171776, 52505633856, 51326044160, 50141402688,
  48951709440, 47756964416, 46557167616, 45352319040, 44142418688, 42927466560, 41707462656, 40482406976, 39252299520, 38017140288,
  36776929280, 35531666496, 34281351936, 33025985600, 31765567488, 30500097600, 29229575936, 27954002496, 26673377280, 25387700288,
  24096971520, 22801190976, 21500358656, 20194474560, 18883538688, 17567551040, 16246511616, 14920420416, 13589277440, 12253082688,
  10911836160, 9565537856, 8214187776, 6857785920, 5496332288, 4129826880, 2758269696, 1381660736, 0]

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
[0, 197824465, 394929530, 591315203, 786981493, 981928407, 1176155954, 1369664141, 1562452975, 1754522464,
  1945872616, 2136503437, 2326414933, 2515607111, 2704079977, 2891833536, 3078867793, 3265182752, 3450778417, 3635654791,
  3819811877, 4003249676, 4185968190, 4367967418, 4549247359, 4729808011, 4909649371, 5088771434, 5267174195, 5444857646,
  5621821779, 5798066584, 5973592048, 6148398158, 6322484899, 6495852254, 6668500206, 6840428736, 7011637825, 7182127453,
  7351897598, 7520948239, 7689279355, 7856890923, 8023782920, 8189955325, 8355408114, 8520141266, 8684154758, 8847448568,
  9010022675, 9171877058, 9333011696, 9493426569, 9653121658, 9812096944, 9970352409, 10127888036, 10284703810, 10440799715,
  10596175737, 10750831864, 10904768083, 11057984384, 11210480757, 11362257194, 11513313688, 11663650233, 11813266825, 11962163461,
  12110340139, 12257796859, 12404533622, 12550550430, 12695847287, 12840424199, 12984281174, 13127418220, 13269835347, 13411532566,
  13552509891, 13692767337, 13832304919, 13971122656, 14109220566, 14246598670, 14383256990, 14519195549, 14654414372, 14788913484,
  14922692913, 15055752686, 15188092834, 15319713386, 15450614375, 15580795833, 15710257793, 15839000290, 15967023360, 16094327038,
  16220911361, 16346776367, 16471922094, 16596348580, 16720055865, 16843043988, 16965312988, 17086862905, 17207693780, 17327805652,
  17447198561, 17565872546, 17683827647, 17801063903, 17917581352, 18033380032, 18148459980, 18262821233, 18376463825, 18489387791,
  18601593164, 18713079975, 18823848254, 18933898029, 19043229327, 19151842173, 19259736589, 19366912595, 19473370209, 19579109445,
  19684130316, 19788432832, 19892016998, 19994882817, 20097030287, 20198459404, 20299170159, 20399162539, 20498436525, 20596992095,
  20694829222, 20791947872, 20888348007, 20984029581, 21078992544, 21173236838, 21266762398, 21359569152, 21451657019, 21543025912,
  21633675734, 21723606378, 21812817728, 21901309658, 21989082031, 22076134698, 22162467497, 22248080254, 22332972781, 22417144873,
  22500596310, 22583326853, 22665336282, 22746624396, 22827191010, 22907035955, 22986159079, 23064560245, 23142239337, 23219196250,
  23295430893, 23370943190, 23445733079, 23519800511, 23593145451, 23665767877, 23737667779, 23808845159, 23879300030, 23949032418,
  24018042358, 24086329897, 24153895093, 24220738011, 24286858727, 24352257327, 24416933904, 24480888560, 24544121405, 24606632556,
  24668422138, 24729490283, 24789837129, 24849462821, 24908367510, 24966551351, 25024014505, 25080757138, 25136779420, 25192081526,
  25246663633, 25300525923, 25353668585, 25406091822, 25457795836, 25508780833, 25559047018, 25608594597, 25657423776, 25705534762,
  25752927759, 25799602977, 25845560624, 25890800906, 25935324026, 25979130185, 26022219581, 26064592409, 26106248860, 26147189121,
  26187413375, 26226921800, 26265714570, 26303791853, 26341153811, 26377800600, 26413732370, 26448949267, 26483451431, 26517238992,
  26550312073, 26582670787, 26614315238, 26645245522, 26675461723, 26704963916, 26733752164, 26761826518, 26789187018, 26815833692,
  26841766554, 26866985605, 26891490833, 26915282213, 26938359701, 26960723240, 26982372755, 27003308155, 27023529332, 27043036157,
  27061828486, 27079906152, 27097268969, 27113916730, 27129849206, 27145066146, 27159567274, 27173352290, 27186420868, 27198772656,
  27210407274, 27221324315, 27231523340, 27241003882, 27249765440, 27257807480, 27265129433, 27271730693, 27277610616, 27282768516,
  27287203667, 27290915298, 27293902591, 27296164681, 27297700651, 27298509530, 27298590290, 27297941842, 27296563031, 27294452636,
  27291609360, 27288031829, 27283718584, 27278668073, 27272878645, 27266348539, 27259075874, 27251058633, 27242294646, 27232781569,
  27222516848, 27211502605, 27199741008, 27187234105, 27173983783, 27159991974, 27145260574, 27129792162, 27113587956, 27096649783,
  27078979432, 27060578655, 27041449167, 27021592645, 27001010730, 26979705024, 26957677047, 26934928326, 26911460352, 26887274577,
  26862372417, 26836755247, 26810424359, 26783381054, 26755626594, 26727162203, 26697989067, 26668108283, 26637520959, 26606228165,
  26574230930, 26541530244, 26508127058, 26474022282, 26439216787, 26403711349, 26367506758, 26330603763, 26293003071, 26254705348,
  26215711218, 26176021938, 26135639280, 26094563610, 26052795363, 26010334816, 25967182200, 25923337821, 25878801820, 25833574293,
  25787656019, 25741046994, 25693747166, 25645756435, 25597074653, 25547701622, 25497637094, 25446880903, 25395432698, 25343292075,
  25290458578, 25236931836, 25182711282, 25127796294, 25072186338, 25015880675, 24958878952, 24901180458, 24842784269, 24783689399,
  24723894799, 24663399355, 24602202047, 24540301624, 24477696767, 24414386085, 24350368114, 24285641490, 24220204595, 24154055735,
  24087193133, 24019615194, 23951320112, 23882305590, 23812569662, 23742110173, 23670924699, 23599011033, 23526366524, 23452988812,
  23378874983, 23304022310, 23228427865, 23152088581, 23075001294, 22997162676, 22918569230, 22839217339, 22759103234, 22678222985,
  22596572511, 22514147512, 22430943692, 22346956361, 22262180621, 22176611353, 22090243203, 22003070565, 21915087568, 21826288053,
  21736665559, 21646213294, 21554924200, 21462790720, 21369804881, 21275958255, 21181241913, 21085646374, 20989161550, 20891776672,
  20793480243, 20694259845, 20594102072, 20492992373, 20390914852, 20287852022, 20183784441, 20078690266, 19972544587, 19865317706,
  19757615177, 19649444922, 19540793562, 19431642112, 19321998515, 19211859889, 19101316930, 18990195337, 18878575396, 18766454096,
  18653828384, 18540695164, 18427051298, 18312893605, 18198218858, 18083017883, 17967293267, 17851041641, 17734259589, 17616943643,
  17499090283, 17380689748, 17261744610, 17142251187, 17022205754, 16901604503, 16780437112, 16658706140, 16536407623, 16413537505,
  16290091678, 16166065967, 16041456129, 15916257847, 15790459807, 15664064483, 15537067336, 15409463747, 15281249016, 15152418362,
  15023054691, 14893226381, 14762752093, 14631641440, 14499874143, 14367444702, 14234362904, 14100607661, 13966173179, 13831148576,
  13695432658, 13559019246, 13421902062, 13284074670, 13145530514, 13006262916, 12866282174, 12725564126, 12584101650, 12441887430,
  12298932020, 12155209741, 12010712803, 11865451913, 11719400134, 11572606659, 11425024629, 11276625789, 11127401133, 10977341383,
  10826437043, 10674699223, 10522097012, 10368620128, 10214258031, 10058999840, 9902856867, 9745795097, 9587802675, 9428867412,
  9269011050, 9108204439, 8946382196, 8783584869, 8619785986, 8454948432, 8289098066, 8122174728, 7954213842, 7785141012,
  7614977440, 7443694334, 7271270872, 7097691143, 6922930874, 6746964588, 6569773387, 6391333637, 6211620839, 6030611267,
  5848272612, 5664600836, 5479540609, 5293060103, 5105125758, 4915701841, 4724750157, 4532230927, 4338100595, 4142313736,
  3944821011, 3745580974, 3544521761, 3341581573, 3136693383, 2929783668, 2720771739, 2509569170, 2296077401, 2080190870,
  1861778483, 1640699276, 1416791145, 1189864506, 959696837, 726016478, 488491650, 246701888, 0]

private def eVec130 : List Nat :=
[0, 8252608, 16480845, 24684498, 32863354, 41017201, 49145831, 57249035, 65326607, 73378340,
  81404033, 89403481, 97376485, 105322846, 113242365, 121134846, 129000094, 136837916, 144648120, 152430515,
  160184913, 167911127, 175608969, 183278256, 190918805, 198530433, 206112962, 213666212, 221190006, 228684170,
  236148527, 243582907, 250987137, 258361048, 265704472, 273017242, 280299193, 287550161, 294769984, 301958501,
  309115554, 316240984, 323334637, 330396357, 337425991, 344423390, 351388402, 358320880, 365220677, 372087649,
  378921651, 385722544, 392490185, 399224438, 405925165, 412592231, 419225502, 425824847, 432390135, 438921237,
  445418026, 451880377, 458308165, 464701269, 471059568, 477382944, 483671277, 489924454, 496142359, 502324881,
  508471908, 514583332, 520659044, 526698938, 532702911, 538670859, 544602682, 550498279, 556357553, 562180407,
  567966747, 573716479, 579429512, 585105756, 590745123, 596347525, 601912878, 607441098, 612932103, 618385811,
  623802145, 629181027, 634522381, 639826133, 645092210, 650320540, 655511054, 660663685, 665778364, 670855027,
  675893611, 680894052, 685856292, 690780269, 695665928, 700513210, 705322063, 710092432, 714824266, 719517513,
  724172127, 728788058, 733365261, 737903691, 742403305, 746864061, 751285919, 755668839, 760012785, 764317720,
  768583608, 772810417, 776998114, 781146668, 785256051, 789326233, 793357189, 797348892, 801301318, 805214445,
  809088250, 812922715, 816717818, 820473544, 824189875, 827866796, 831504294, 835102354, 838660967, 842180121,
  845659808, 849100019, 852500749, 855861990, 859183740, 862465995, 865708753, 868912014, 872075777, 875200043,
  878284817, 881330101, 884335900, 887302221, 890229070, 893116455, 895964385, 898772872, 901541925, 904271559,
  906961785, 909612619, 912224077, 914796178, 917328942, 919822393, 922276555, 924691454, 927067120, 929403582,
  931700873, 933959027, 936178080, 938358070, 940499036, 942601019, 944664062, 946688209, 948673507, 950620003,
  952527747, 954396788, 956227181, 958018977, 959772233, 961487004, 963163350, 964801329, 966401003, 967962434,
  969485684, 970970819, 972417904, 973827008, 975198198, 976531544, 977827117, 979084989, 980305233, 981487923,
  982633134, 983740943, 984811428, 985844666, 986840737, 987799721, 988721701, 989606757, 990454974, 991266436,
  992041227, 992779433, 993481142, 994146440, 994775417, 995368160, 995924761, 996445310, 996929899, 997378619,
  997791563, 998168826, 998510501, 998816683, 999087468, 999322952, 999523232, 999688406, 999818570, 999913825,
  999974268, 1000000000, 999991121, 999947731, 999869932, 999757826, 999611514, 999431099, 999216684, 998968373,
  998686270, 998370479, 998021104, 997638252, 997222026, 996772534, 996289880, 995774173, 995225518, 994644023,
  994029795, 993382942, 992703572, 991991793, 991247714, 990471444, 989663091, 988822764, 987950574, 987046631,
  986111042, 985143920, 984145374, 983115515, 982054453, 980962298, 979839163, 978685157, 977500392, 976284979,
  975039030, 973762656, 972455968, 971119078, 969752098, 968355140, 966928315, 965471735, 963985513, 962469760,
  960924588, 959350110, 957746437, 956113681, 954451955, 952761370, 951042039, 949294073, 947517586, 945712687,
  943879490, 942018213, 940129070, 938212278, 936268047, 934296590, 932298115, 930272832, 928220944, 926142659,
  924038178, 921907703, 919751434, 917569569, 915362305, 913129839, 910872362, 908590069, 906283150, 903951793,
  901596188, 899216521, 896812976, 894385738, 891934989, 889460909, 886963679, 884443476, 881900476, 879334856,
  876746789, 874136448, 871504004, 868849627, 866173487, 863475750, 860756582, 858016149, 855254614, 852472139,
  849668885, 846845012, 844000680, 841136044, 838251262, 835346488, 832421877, 829477580, 826513749, 823530535,
  820528086, 817506550, 814466075, 811406806, 808328887, 805232463, 802117674, 798984664, 795833571, 792664535,
  789477694, 786273185, 783051143, 779811704, 776555002, 773281169, 769990337, 766682637, 763358198, 760017149,
  756659619, 753285734, 749895619, 746489400, 743067200, 739629142, 736175349, 732705941, 729221039, 725720761,
  722205226, 718674551, 715128853, 711568248, 707992849, 704402771, 700798127, 697179029, 693545587, 689897913,
  686236116, 682560304, 678870585, 675167066, 671449853, 667719053, 663974768, 660217103, 656446161, 652662044,
  648864854, 645054690, 641231653, 637395841, 633547354, 629686288, 625812740, 621926806, 618028582, 614118162,
  610195640, 606261108, 602314660, 598356387, 594386380, 590404730, 586411525, 582406854, 578390807, 574363470,
  570324930, 566275273, 562214586, 558142952, 554060456, 549967182, 545863212, 541748629, 537623514, 533487949,
  529352384, 525216819, 521081254, 516945689, 512810124, 508674559, 504538994, 500403429, 496267864, 492132299,
  487996734, 483861169, 479725604, 475590039, 471454474, 467318909, 463183344, 459047779, 454912214, 450776649,
  446641084, 442505519, 438369954, 434234389, 430098824, 425963259, 421827694, 417692129, 413556564, 409420999,
  405285434, 401149869, 397014304, 392878739, 388743174, 384607609, 380472044, 376336479, 372200914, 368065349,
  363929784, 359794219, 355658654, 351523089, 347387524, 343251959, 339116394, 334980829, 330845264, 326709699,
  322574134, 318438569, 314303004, 310167439, 306031874, 301896309, 297760744, 293625179, 289489614, 285354049,
  281218484, 277082919, 272947354, 268811789, 264676224, 260540658, 256405092, 252269526, 248133960, 243998394,
  239862828, 235727262, 231591696, 227456130, 223320564, 219184998, 215049432, 210913866, 206778300, 202642734,
  198507168, 194371602, 190236036, 186100470, 181964904, 177829338, 173693772, 169558206, 165422640, 161287074,
  157151508, 153015942, 148880376, 144744810, 140609244, 136473678, 132338112, 128202546, 124066980, 119931414,
  115795848, 111660282, 107524716, 103389150, 99253584, 95118018, 90982452, 86846886, 82711320, 78575754,
  74440188, 70304622, 66169056, 62033490, 57897924, 53762358, 49626792, 45491226, 41355660, 37220094,
  33084528, 28948962, 24813396, 20677830, 16542264, 12406698, 8271132, 4135566, 0]

private def u130 : List Nat :=
[0, 197824466, 394929531, 591315205, 786981495, 981928409, 1176155957, 1369664144, 1562452978, 1754522468,
  1945872620, 2136503441, 2326414938, 2515607116, 2704079982, 2891833542, 3078867799, 3265182759, 3450778424, 3635654798,
  3819811885, 4003249684, 4185968198, 4367967427, 4549247368, 4729808020, 4909649381, 5088771444, 5267174205, 5444857657,
  5621821790, 5798066595, 5973592060, 6148398170, 6322484911, 6495852267, 6668500219, 6840428749, 7011637838, 7182127467,
  7351897612, 7520948253, 7689279370, 7856890938, 8023782935, 8189955341, 8355408130, 8520141282, 8684154775, 8847448585,
  9010022692, 9171877075, 9333011714, 9493426587, 9653121676, 9812096963, 9970352428, 10127888055, 10284703830, 10440799735,
  10596175757, 10750831884, 10904768104, 11057984405, 11210480778, 11362257216, 11513313710, 11663650255, 11813266847, 11962163484,
  12110340162, 12257796882, 12404533645, 12550550454, 12695847311, 12840424223, 12984281198, 13127418245, 13269835372, 13411532591,
  13552509916, 13692767363, 13832304945, 13971122682, 14109220592, 14246598697, 14383257017, 14519195576, 14654414399, 14788913512,
  14922692941, 15055752714, 15188092862, 15319713415, 15450614404, 15580795862, 15710257822, 15839000320, 15967023390, 16094327068,
  16220911391, 16346776397, 16471922125, 16596348611, 16720055896, 16843044019, 16965313020, 17086862937, 17207693812, 17327805684,
  17447198593, 17565872579, 17683827680, 17801063936, 17917581385, 18033380065, 18148460014, 18262821267, 18376463859, 18489387825,
  18601593198, 18713080010, 18823848289, 18933898064, 19043229362, 19151842208, 19259736624, 19366912631, 19473370245, 19579109481,
  19684130352, 19788432868, 19892017034, 19994882854, 20097030324, 20198459441, 20299170196, 20399162576, 20498436562, 20596992133,
  20694829260, 20791947910, 20888348045, 20984029619, 21078992582, 21173236876, 21266762437, 21359569191, 21451657058, 21543025951,
  21633675773, 21723606417, 21812817767, 21901309698, 21989082071, 22076134738, 22162467537, 22248080294, 22332972821, 22417144913,
  22500596350, 22583326894, 22665336323, 22746624437, 22827191051, 22907035996, 22986159120, 23064560286, 23142239378, 23219196291,
  23295430934, 23370943232, 23445733121, 23519800553, 23593145493, 23665767919, 23737667821, 23808845201, 23879300072, 23949032460,
  24018042400, 24086329939, 24153895136, 24220738054, 24286858770, 24352257370, 24416933947, 24480888603, 24544121448, 24606632599,
  24668422181, 24729490326, 24789837172, 24849462864, 24908367553, 24966551394, 25024014549, 25080757182, 25136779464, 25192081570,
  25246663677, 25300525967, 25353668629, 25406091866, 25457795880, 25508780877, 25559047062, 25608594641, 25657423820, 25705534806,
  25752927803, 25799603021, 25845560668, 25890800950, 25935324070, 25979130229, 26022219625, 26064592453, 26106248904, 26147189165,
  26187413419, 26226921844, 26265714614, 26303791897, 26341153855, 26377800644, 26413732414, 26448949311, 26483451475, 26517239036,
  26550312117, 26582670831, 26614315282, 26645245566, 26675461767, 26704963960, 26733752208, 26761826562, 26789187062, 26815833736,
  26841766598, 26866985649, 26891490877, 26915282257, 26938359745, 26960723284, 26982372799, 27003308199, 27023529376, 27043036201,
  27061828530, 27079906196, 27097269013, 27113916774, 27129849250, 27145066190, 27159567318, 27173352334, 27186420912, 27198772700,
  27210407318, 27221324359, 27231523384, 27241003926, 27249765484, 27257807524, 27265129477, 27271730737, 27277610660, 27282768559,
  27287203710, 27290915341, 27293902634, 27296164724, 27297700694, 27298509573, 27298590333, 27297941885, 27296563074, 27294452679,
  27291609403, 27288031872, 27283718627, 27278668116, 27272878687, 27266348581, 27259075916, 27251058675, 27242294688, 27232781611,
  27222516890, 27211502647, 27199741050, 27187234147, 27173983825, 27159992016, 27145260616, 27129792203, 27113587997, 27096649824,
  27078979473, 27060578696, 27041449208, 27021592686, 27001010771, 26979705065, 26957677088, 26934928366, 26911460392, 26887274617,
  26862372457, 26836755287, 26810424399, 26783381094, 26755626634, 26727162243, 26697989107, 26668108322, 26637520998, 26606228204,
  26574230969, 26541530283, 26508127097, 26474022321, 26439216826, 26403711387, 26367506796, 26330603801, 26293003109, 26254705386,
  26215711256, 26176021976, 26135639318, 26094563648, 26052795400, 26010334853, 25967182237, 25923337858, 25878801857, 25833574330,
  25787656056, 25741047030, 25693747202, 25645756471, 25597074689, 25547701658, 25497637130, 25446880939, 25395432734, 25343292110,
  25290458613, 25236931871, 25182711317, 25127796329, 25072186373, 25015880710, 24958878986, 24901180492, 24842784303, 24783689433,
  24723894833, 24663399389, 24602202080, 24540301657, 24477696800, 24414386118, 24350368147, 24285641523, 24220204628, 24154055767,
  24087193165, 24019615226, 23951320144, 23882305622, 23812569694, 23742110204, 23670924730, 23599011064, 23526366555, 23452988843,
  23378875014, 23304022341, 23228427895, 23152088611, 23075001324, 22997162706, 22918569260, 22839217369, 22759103263, 22678223014,
  22596572540, 22514147541, 22430943721, 22346956390, 22262180649, 22176611381, 22090243231, 22003070593, 21915087596, 21826288081,
  21736665586, 21646213321, 21554924227, 21462790747, 21369804908, 21275958281, 21181241939, 21085646400, 20989161576, 20891776698,
  20793480269, 20694259870, 20594102097, 20492992398, 20390914877, 20287852047, 20183784466, 20078690290, 19972544611, 19865317730,
  19757615201, 19649444946, 19540793585, 19431642135, 19321998538, 19211859912, 19101316953, 18990195360, 18878575418, 18766454118,
  18653828406, 18540695186, 18427051320, 18312893626, 18198218879, 18083017904, 17967293288, 17851041662, 17734259610, 17616943663,
  17499090303, 17380689768, 17261744630, 17142251207, 17022205773, 16901604522, 16780437131, 16658706159, 16536407642, 16413537524,
  16290091696, 16166065985, 16041456147, 15916257865, 15790459825, 15664064500, 15537067353, 15409463764, 15281249033, 15152418379,
  15023054708, 14893226397, 14762752109, 14631641456, 14499874159, 14367444718, 14234362919, 14100607676, 13966173194, 13831148591,
  13695432673, 13559019261, 13421902076, 13284074684, 13145530528, 13006262930, 12866282188, 12725564139, 12584101663, 12441887443,
  12298932033, 12155209754, 12010712816, 11865451925, 11719400146, 11572606671, 11425024641, 11276625801, 11127401144, 10977341394,
  10826437054, 10674699234, 10522097023, 10368620139, 10214258041, 10058999850, 9902856877, 9745795107, 9587802685, 9428867421,
  9269011059, 9108204448, 8946382205, 8783584878, 8619785995, 8454948440, 8289098074, 8122174736, 7954213850, 7785141020,
  7614977447, 7443694341, 7271270879, 7097691150, 6922930881, 6746964595, 6569773393, 6391333643, 6211620845, 6030611273,
  5848272618, 5664600841, 5479540614, 5293060108, 5105125763, 4915701846, 4724750162, 4532230931, 4338100599, 4142313740,
  3944821015, 3745580978, 3544521764, 3341581576, 3136693386, 2929783671, 2720771742, 2509569173, 2296077403, 2080190872,
  1861778485, 1640699278, 1416791147, 1189864507, 959696838, 726016479, 488491651, 246701889, 0]

private def c169_out : List Nat :=
[0, 172275181, 343926019, 514952374, 685354108, 855131082, 1024283156, 1192810190, 1360712044, 1527988578,
  1694639649, 1860665116, 2026064836, 2190838664, 2354986456, 2518508066, 2681403347, 2843672150, 3005314325, 3166329721,
  3326718184, 3486479559, 3645613689, 3804120414, 3961999573, 4119251002, 4275874535, 4431870002, 4587237230, 4741976045,
  4896086267, 5049567714, 5202420200, 5354643535, 5506237525, 5657201970, 5807536667, 5957241407, 6106315976, 6254760153,
  6402573712, 6549756420, 6696308036, 6842228312, 6987516990, 7132173825, 7276198585, 7419591052, 7562351020, 7704478291,
  7845972680, 7986834011, 8127062119, 8266656847, 8405618050, 8543945591, 8681639342, 8818699186, 8955125013, 9090916724,
  9226074226, 9360597436, 9494486280, 9627740690, 9760360608, 9892345982, 10023696768, 10154412930, 10284494440, 10413941276,
  10542753426, 10670930882, 10798473644, 10925381717, 11051655114, 11177293853, 11302297959, 11426667461, 11550402395, 11673502803,
  11795968730, 11917800228, 12038997354, 12159560170, 12279488741, 12398783140, 12517443442, 12635469726, 12752862077, 12869620582,
  12985745336, 13101236433, 13216093973, 13330318059, 13443908796, 13556866293, 13669190661, 13780882016, 13891940475, 14002366157,
  14112159185, 14221319683, 14329847777, 14437743596, 14545007270, 14651638931, 14757638712, 14863006747, 14967743172, 15071848124,
  15175321740, 15278164158, 15380375516, 15481955954, 15582905611, 15683224627, 15782913141, 15881971292, 15980399219, 16078197061,
  16175364954, 16271903036, 16367811442, 16463090307, 16557739767, 16651759963, 16745151033, 16837913113, 16930046337, 17021550836,
  17112426739, 17202674171, 17292293255, 17381284112, 17469646861, 17557381617, 17644488490, 17730967586, 17816819007, 17902042851,
  17986639211, 18070608176, 18153949828, 18236664245, 18318751500, 18400211660, 18481044786, 18561250933, 18640830151, 18719782484,
  18798107971, 18875806642, 18952878521, 19029323625, 19105141962, 19180333533, 19254898330, 19328836337, 19402147530, 19474831874,
  19546889327, 19618319837, 19689123340, 19759299765, 19828849028, 19897771037, 19966065687, 20033732862, 20100772433, 20167184260,
  20232968190, 20298124057, 20362651681, 20426550869, 20489821413, 20552463091, 20614475665, 20675858881, 20736612469, 20796736142,
  20856229596, 20915092509, 20973324539, 21030925325, 21087894487, 21144231624, 21199936313, 21255008108, 21309446541, 21363251118,
  21416421320, 21468956602, 21520856390, 21572120081, 21622747043, 21672736611, 21722088087, 21770800738, 21818873793, 21866306442,
  21913097833, 21959247070, 22004753209, 22049615257, 22093832166, 22137402829, 22180326075, 22222600665, 22264225283, 22305198528,
  22345518902, 22385184799, 22424194480, 22462549522, 22500251848, 22537303530, 22573706070, 22609460950, 22644569608, 22679033486,
  22712854008, 22746032578, 22778570580, 22810469354, 22841730244, 22872354577, 22902343659, 22931698777, 22960421171, 22988512035,
  23015972598, 23042804123, 23069007744, 23094584548, 23119535712, 23143862367, 23167565652, 23190646827, 23213106934, 23234946965,
  23256167921, 23276770843, 23296756691, 23316126407, 23334880912, 23353021107, 23370547872, 23387462098, 23403764655, 23419456363,
  23434538020, 23449010435, 23462874397, 23476130736, 23488780199, 23500823416, 23512261060, 23523093783, 23533322770, 23542948168,
  23551970597, 23560390656, 23568208923, 23575425953, 23582042280, 23588058417, 23593474852, 23598292019, 23602510362, 23606130305,
  23609152247, 23611576565, 23613403613, 23614633685, 23615267089, 23615304109, 23614745005, 23613590013, 23611839306, 23609493072,
  23606551474, 23603014650, 23598882713, 23594155751, 23588833825, 23582916972, 23576405160, 23569298373, 23561596567, 23553299672,
  23544407590, 23534920196, 23524837856, 23514161337, 23502890331, 23491024586, 23478563733, 23465507373, 23451855166, 23437606650,
  23422761331, 23407319245, 23391279830, 23374642489, 23357406593, 23339571478, 23321136445, 23302100760, 23282463754, 23262224618,
  23241382507, 23219936537, 23197885892, 23175229608, 23151966681, 23128096177, 23103617007, 23078528380, 23052829232, 23026518339,
  22999594429, 22972056184, 22943902238, 22915131297, 22885741893, 22855732506, 22825101561, 22793847429, 22761968558, 22729463203,
  22696329559, 22662565759, 22628170077, 22593140624, 22557475134, 22521171596, 22484227854, 22446641544, 22408410469, 22369532089,
  22330004089, 22289823727, 22248988403, 22207495361, 22165341738, 22122524594, 22079040862, 22034887344, 21990060746, 21944557656,
  21898374535, 21851507726, 21803953401, 21755707730, 21706766580, 21657125652, 21606780473, 21555726387, 21503958537, 21451471859,
  21398261062, 21344320615, 21289644729, 21234227402, 21178062243, 21121142530, 21063461185, 21005010734, 20945783270, 20885770406,
  20824963222, 20763352222, 20700927188, 20637677125, 20573590139, 20508653280, 20442852347, 20376171605, 20308593426, 20240097758,
  20170660454, 20100833609, 20030677062, 19960218059, 19889362179, 19818107619, 19746448290, 19674386617, 19601920741, 19529048782,
  19455768839, 19382074605, 19307968531, 19233448656, 19158512999, 19083159558, 19007381787, 18931173057, 18854540410, 18777490973,
  18700004135, 18622073037, 18543714227, 18464920812, 18385695332, 18306059477, 18225977471, 18145442169, 18064456064, 17983026583,
  17901141522, 17818798450, 17735994898, 17652728389, 17568996403, 17484801495, 17400141116, 17315007512, 17229398027, 17143315249,
  17056756489, 16969729667, 16882221402, 16794212706, 16705711519, 16616714957, 16527313712, 16437333481, 16346854547, 16255873896,
  16164388471, 16072395175, 15979890866, 15886872359, 15793336424, 15699273884, 15604687322, 15509573367, 15413928598, 15317749545,
  15221032684, 15123768250, 15025958811, 14927600682, 14828690134, 14729223355, 14629190018, 14528592679, 14427427369, 14325690029,
  14223376546, 14120482740, 14017004363, 13912937095, 13808269617, 13703004397, 13597136892, 13490662478, 13383576450, 13275874021,
  13167638093, 13058937037, 12949589510, 12839605118, 12728963577, 12617659380, 12505702308, 12393071267, 12279760457, 12165858988,
  12051265660, 11935974287, 11819978584, 11703272107, 11585848293, 11467700457, 11348838888, 11229239416, 11108894911, 10987798048,
  10865959373, 10743353196, 10619971718, 10495825638, 10370888008, 10245208010, 10118738775, 9991452036, 9863338777, 9734389708,
  9604595320, 9473966711, 9342472957, 9210103763, 9076848574, 8942696496, 8807658825, 8671701531, 8534812742, 8396980253,
  8258225788, 8118520178, 7977798022, 7836099848, 7693399162, 7549658829, 7404904684, 7259076544, 7112209808, 6964230054,
  6815158456, 6664966193, 6513632412, 6361141171, 6207468162, 6052587871, 5896481364, 5739124965, 5580494131, 5420565091,
  5259305486, 5096711226, 4932726923, 4767320687, 4600458894, 4432105738, 4262222947, 4090770656, 3917705217, 3742981102,
  3566548859, 3388366916, 3208363270, 3026475963, 2842637788, 2656775019, 2468806730, 2278644220, 2086188603, 1891333927,
  1693948620, 1493891121, 1290998559, 1085080326, 875912468, 663221176, 446671091, 225834584, 0]

private def c170_out : List Nat :=
[0, 166556953, 332511237, 497862819, 662611663, 826757733, 990300991, 1153241398, 1315578913, 1477313493,
  1638445093, 1798973667, 1958899166, 2118221539, 2276940733, 2435056692, 2592569358, 2749478671, 2905784567, 3061486980,
  3216585841, 3371081077, 3524972613, 3678260369, 3830944262, 3983024205, 4134500108, 4285371875, 4435639408, 4585302602,
  4734361348, 4882815533, 5030665037, 5177909735, 5324549497, 5470584184, 5616013654, 5760837755, 5905056328, 6048669207,
  6191676217, 6334077174, 6475871902, 6617060237, 6757642024, 6897617122, 7036985399, 7175746731, 7313901002, 7451448106,
  7588387944, 7724720426, 7860445469, 7995562998, 8130072946, 8263975254, 8397269869, 8529956745, 8662035845, 8793507137,
  8924370595, 9054626202, 9184273945, 9313313819, 9441745823, 9569569964, 9696786254, 9823394711, 9949395360, 10074788230,
  10199573355, 10323750775, 10447320535, 10570282683, 10692637273, 10814384363, 10935524015, 11056056296, 11175981276, 11295299030,
  11414009635, 11532113174, 11649609732, 11766499398, 11882782264, 11998458426, 12113527981, 12227991031, 12341847681, 12455098038,
  12567742210, 12679780308, 12791212445, 12902038737, 13012259301, 13121874255, 13230883720, 13339287818, 13447086673, 13554280408,
  13660869150, 13766853025, 13872232161, 13977006685, 14081176726, 14184742413, 14287703875, 14390061241, 14491814641, 14592964203,
  14693510057, 14793452330, 14892791151, 14991526646, 15089658942, 15187188163, 15284114434, 15380437877, 15476158614, 15571276764,
  15665792445, 15759705773, 15853016865, 15945725841, 16037832819, 16129337914, 16220241237, 16310542897, 16400242998, 16489341643,
  16577838928, 16665734951, 16753029804, 16839723575, 16925816347, 17011308199, 17096199205, 17180489433, 17264178948, 17347267807,
  17429756063, 17511643764, 17592930950, 17673617657, 17753703913, 17833189741, 17912075157, 17990360171, 18068044788, 18145129003,
  18221612806, 18297496177, 18372779089, 18447461506, 18521543384, 18595024670, 18667905302, 18740185208, 18811864307, 18882942508,
  18953419710, 19023295800, 19092570657, 19161244149, 19229316130, 19296786443, 19363654920, 19429921380, 19495585628, 19560647457,
  19625106646, 19688962959, 19752216147, 19814865944, 19876912071, 19938354231, 19999192112, 20059425384, 20119053699, 20178076691,
  20236493976, 20294305150, 20351509788, 20408107446, 20464097658, 20519479934, 20574253761, 20628418602, 20681973894, 20734919048,
  20787253446, 20838976442, 20890087359, 20940585490, 20990470092, 21039740389, 21088395567, 21136434772, 21183857110, 21230661642,
  21276847382, 21322413294, 21367358289, 21411681218, 21455380870, 21498455966, 21540905149, 21582726979, 21623919921, 21664482332,
  21704412436, 21743711671, 21782381457, 21820423557, 21857839884, 21894631784, 21930800585, 21966347572, 22001274036, 22035581249,
  22069270465, 22102342920, 22134799804, 22166642316, 22197871636, 22228488925, 22258495325, 22287891934, 22316679804, 22344860023,
  22372433712, 22399401867, 22425765437, 22451525461, 22476682934, 22501238858, 22525194358, 22548550342, 22571307670, 22593467211,
  22615029874, 22635996489, 22656367869, 22676144807, 22695328076, 22713918430, 22731916633, 22749323431, 22766139519, 22782365572,
  22798002278, 22813050303, 22827510356, 22841383064, 22854668939, 22867368535, 22879482387, 22891011561, 22901956089, 22912316478,
  22922093212, 22931286755, 22939897550, 22947926019, 22955372563, 22962237561, 22968521336, 22974224225, 22979346543, 22983888582,
  22987850613, 22991232884, 22994035584, 22996258917, 22997903063, 22998968180, 22999454402, 22999361801, 22998690465, 22997440456,
  22995611814, 22993204554, 22990218665, 22986654113, 22982510837, 22977788711, 22972487624, 22966607439, 22960147992, 22953109093,
  22945490524, 22937292557, 22928515864, 22919160047, 22909224766, 22898709564, 22887613954, 22875937511, 22863679686, 22850839900,
  22837418103, 22823413648, 22808825856, 22793654016, 22777897382, 22761555175, 22744626580, 22727110848, 22709007092, 22690314389,
  22671031778, 22651158364, 22630693109, 22609634933, 22587982827, 22565735627, 22542892468, 22519452213, 22495413565, 22470775182,
  22445535676, 22419693610, 22393247621, 22366196173, 22338537678, 22310270495, 22281392928, 22251903359, 22221799978, 22191080916,
  22159744244, 22127788171, 22095210747, 22062009646, 22028182796, 21993727980, 21958642777, 21922924931, 21886571847, 21849581151,
  21811950047, 21773675880, 21734755840, 21695187011, 21654966402, 21614090894, 21572557239, 21530362095, 21487502000, 21443973370,
  21399772500, 21354895519, 21309338552, 21263097422, 21216167790, 21168545143, 21120224786, 21071201824, 21021471159, 20971027464,
  20919865176, 20867978475, 20815361330, 20762007321, 20707909703, 20653061374, 20597454841, 20541082178, 20483934985, 20426004329,
  20367280706, 20307753895, 20247412902, 20186245839, 20124239767, 20061380506, 19997652349, 19933037709, 19867516585, 19801064910,
  19734225434, 19666996417, 19599437698, 19531576523, 19463318470, 19394661737, 19325600236, 19256136391, 19186268343, 19115994211,
  19045312096, 18974215690, 18902707443, 18830785396, 18758447566, 18685691952, 18612512009, 18538901107, 18464866288, 18390414679,
  18315525669, 18240192399, 18164431416, 18088235829, 18011608177, 17934570149, 17857085970, 17779148496, 17700760219, 17621928566,
  17542641332, 17462896087, 17382690363, 17302021682, 17220887524, 17139290443, 17057227891, 16974692114, 16891680456, 16808195505,
  16724234572, 16639805578, 16554895140, 16469484272, 16383580912, 16297182177, 16210378759, 16122996355, 16035115249, 15946732425,
  15857844828, 15768449359, 15678542877, 15588122197, 15497184090, 15405719377, 15313730643, 15221214516, 15128167575, 15034586349,
  14940467316, 14845800709, 14750589097, 14654828796, 14558516075, 14461647123, 14364211613, 14266212101, 14167644619, 14068505106,
  13968789450, 13868493472, 13767612923, 13666143483, 13564073833, 13461406441, 13358136764, 13254260178, 13149771978, 13044667377,
  12939029276, 12832926048, 12726176348, 12618789784, 12510746070, 12402039700, 12292680455, 12182647241, 12071934258, 11960630616,
  11848635116, 11735941570, 11622543695, 11508435046, 11393609060, 11278059051, 11161795310, 11044793666, 10927046988, 10808547952,
  10689307104, 10569298755, 10448515105, 10326966853, 10204627050, 10081544880, 9957673473, 9832984562, 9707469130, 9581117888,
  9453921328, 9325890547, 9196994621, 9067223255, 8936565894, 8805011643, 8672571799, 8539212333, 8404921372, 8269686710,
  8133530072, 7996422289, 7858297960, 7719197613, 7579094755, 7437952249, 7295795932, 7152565620, 7008296711, 6862914785,
  6716441015, 6568846580, 6420110626, 6270217212, 6119142030, 5966859567, 5813350887, 5658592315, 5502559309, 5345228097,
  5186566319, 5026569886, 4865183410, 4702375002, 4538111036, 4372355708, 4205070744, 4036216280, 3865748668, 3693622380,
  3519787965, 3344203850, 3166798031, 2987508552, 2806268205, 2623003264, 2437632803, 2250068121, 2060210331, 1867953482,
  1673166003, 1475706331, 1275411596, 1072091190, 865521159, 655427695, 441475437, 223236757, 0]

private def c171_out : List Nat :=
[0, 165081009, 329565246, 493452691, 656743325, 819437124, 981534065, 1143034121, 1303937265, 1464243466,
  1623952691, 1783064906, 1941580074, 2099498154, 2256819105, 2413542881, 2569669434, 2725198713, 2880130663, 3034465227,
  3188202343, 3341341947, 3493883970, 3645828340, 3797174980, 3947923809, 4098074742, 4247627688, 4396582552, 4544939233,
  4692697625, 4839857617, 4986419091, 5132381922, 5277745979, 5422511124, 5566677212, 5710244088, 5853211590, 5995579545,
  6137347791, 6278516174, 6419084551, 6559052791, 6698420772, 6837188380, 6975355509, 7112922060, 7249887944, 7386253078,
  7522017387, 7657180803, 7791743266, 7925704722, 8059065126, 8191824437, 8323982623, 8455539656, 8586495516, 8716850190,
  8846603669, 8975755950, 9104307037, 9232256938, 9359605668, 9486353248, 9612499705, 9738045068, 9862989374, 9987332663,
  10111074979, 10234216373, 10356756898, 10478696611, 10600035574, 10720773853, 10840911518, 10960448641, 11079385299, 11197721572,
  11315457543, 11432593299, 11549128930, 11665064527, 11780400186, 11895136004, 12009272084, 12122808528, 12235745441, 12348082929,
  12459821102, 12570960069, 12681499943, 12791440838, 12900782869, 13009526153, 13117670808, 13225216952, 13332164705, 13438514187,
  13544265519, 13649418823, 13753974221, 13857931834, 13961291785, 14064054197, 14166219191, 14267786888, 14368757410, 14469130878,
  14568907411, 14668087128, 14766670148, 14864656587, 14962046561, 15058840185, 15155037570, 15250638828, 15345644068, 15440053397,
  15533866923, 15627084757, 15719707007, 15811733779, 15903165175, 15994001294, 16084242231, 16173888078, 16262938923, 16351394852,
  16439255949, 16526522291, 16613193952, 16699271000, 16784753499, 16869641507, 16953935079, 17037634262, 17120739098, 17203249625,
  17285165873, 17366487867, 17447215625, 17527349160, 17606888477, 17685833576, 17764184451, 17841941087, 17919103463, 17995671550,
  18071645309, 18147024694, 18221809651, 18296000116, 18369596017, 18442597271, 18515003788, 18586815466, 18658032193, 18728653847,
  18798680297, 18868111399, 18936946999, 19005186930, 19072831013, 19139879057, 19206330858, 19272186198, 19337444848, 19402106562,
  19466171081, 19529638130, 19592507421, 19654778648, 19716451489, 19777525605, 19838000641, 19897876221, 19957151953, 20015827424,
  20073902202, 20131375835, 20188247847, 20244517742, 20300185000, 20355249077, 20409709402, 20463565379, 20516816384, 20569461765,
  20621500839, 20672932892, 20723757178, 20773972914, 20823579281, 20872575422, 20920960439, 20968733388, 21015893281, 21062439080,
  21108369693, 21153683970, 21198380699, 21242458600, 21285916318, 21328752414, 21370965356, 21412553503, 21453515085, 21493851509,
  21533564162, 21572654415, 21611123979, 21648974715, 21686207921, 21722824877, 21758826819, 21794214991, 21828990619, 21863154910,
  21896709054, 21929654195, 21961991487, 21993722064, 22024847043, 22055367523, 22085284557, 22114599153, 22143312356, 22171425245,
  22198938773, 22225853847, 22252171466, 22277892581, 22303018155, 22327549270, 22351486793, 22374831545, 22397584357, 22419746097,
  22441317557, 22462299511, 22482692713, 22502497899, 22521715786, 22540347101, 22558392552, 22575852798, 22592728478, 22609020243,
  22624728724, 22639854595, 22654398448, 22668360759, 22681742050, 22694542821, 22706764101, 22718405892, 22729468667, 22739952878,
  22749858957, 22759187314, 22767938340, 22776112403, 22783709852, 22790730979, 22797176091, 22803045471, 22808339382, 22813058065,
  22817201739, 22820770565, 22823764716, 22826184345, 22828029581, 22829300530, 22829997238, 22830119764, 22829668145, 22828642393,
  22827042496, 22824868418, 22822120099, 22818797452, 22814900327, 22810428587, 22805382070, 22799760589, 22793563929, 22786791849,
  22779444595, 22771522810, 22763026073, 22753954022, 22744306179, 22734082035, 22723281143, 22711902934, 22699946809, 22687412694,
  22674299922, 22660607796, 22646335585, 22631482524, 22616047815, 22600030626, 22583430189, 22566245600, 22548475917, 22530120163,
  22511177427, 22491646653, 22471526746, 22450816680, 22429515277, 22407621655, 22385134660, 22362052983, 22338375267, 22314100110,
  22289226063, 22263751749, 22237675620, 22210996075, 22183711462, 22155820074, 22127320281, 22098210263, 22068488141, 22038151975,
  22007199965, 21975630151, 21943440200, 21910628031, 21877191420, 21843127940, 21808435327, 21773110980, 21737152519, 21700557144,
  21663322195, 21625444858, 21586922214, 21547751268, 21507928901, 21467451861, 21426316807, 21384520277, 21342058687, 21298928334,
  21255125348, 21210645857, 21165485689, 21119640508, 21073105809, 21025876903, 20977948904, 20929316721, 20879975040, 20829918309,
  20779140721, 20727636260, 20675398523, 20622420782, 20568695957, 20514216577, 20458974741, 20402962076, 20346169680, 20288588084,
  20230207103, 20171015786, 20111002292, 20050153735, 19988455995, 19925893433, 19862448540, 19798101410, 19732828090, 19667168700,
  19601121509, 19534684777, 19467918343, 19400849453, 19333383686, 19265519239, 19197250023, 19128578463, 19059502700, 18990020854,
  18920131024, 18849826903, 18779110942, 18707981180, 18636435636, 18564472308, 18492084650, 18419266033, 18346023499, 18272364175,
  18198267450, 18123726465, 18048757767, 17973354465, 17897519098, 17821273355, 17744581461, 17667436272, 17589840280, 17511800912,
  17433305963, 17354353003, 17274939564, 17195063168, 17114721295, 17033916500, 16952646233, 16870902741, 16788683368, 16705990702,
  16622822055, 16539185346, 16455067194, 16370448611, 16285337537, 16199731087, 16113719955, 16027129837, 15940041016, 15852450477,
  15764355165, 15675751981, 15586637784, 15497009389, 15406863567, 15316191139, 15224994690, 15133270848, 15041016192, 14948227252,
  14854900504, 14761026182, 14666606856, 14571638840, 14476118405, 14380041738, 14283398514, 14186191288, 14088416091, 13990068864,
  13891145494, 13791641801, 13691553537, 13590876382, 13489599017, 13387723910, 13285246518, 13182162217, 13078466302, 12974153986,
  12869308170, 12763997227, 12658039813, 12551445534, 12444194105, 12336280021, 12227713062, 12118472134, 12008551436, 11898040080,
  11786836865, 11674935604, 11562330014, 11449013650, 11334979949, 11220222226, 11104750770, 10988541411, 10871587019, 10753880269,
  10635431706, 10516215642, 10396224277, 10275468310, 10153920793, 10031630908, 9908551786, 9784655160, 9659932014, 9534373058,
  9407968783, 9280730287, 9152626646, 9023647565, 8893782489, 8763020524, 8631372966, 8498805785, 8365307109, 8230864732,
  8095500379, 7959184882, 7821852838, 7683544776, 7544234203, 7403883982, 7262519950, 7120081923, 6976605300, 6832015659,
  6686334174, 6539532024, 6391588356, 6242487227, 6092204331, 5940714153, 5787997758, 5634031472, 5478790751, 5322251824,
  5164382332, 5005178184, 4844583994, 4682567871, 4519096191, 4354133148, 4187640470, 4019578291, 3849902964, 3678568961,
  3505526831, 3330735001, 3154121467, 2975624273, 2795176211, 2612703555, 2428125379, 2241352982, 2052287477, 1860822914,
  1666827720, 1470160333, 1270657884, 1068129763, 862352018, 653050839, 439890866, 222444471, 0]

private def c172_m0 : List Nat :=
[0, 163437763, 326284757, 488540974, 650206406, 811281040, 971764863, 1131657859, 1290960009, 1449671291,
  1607791680, 1765321150, 1922259670, 2078607206, 2234363722, 2389529177, 2544103527, 2698086725, 2851478720, 3004279455,
  3156488871, 3308106904, 3459133485, 3609568540, 3759411991, 3908663753, 4057323737, 4205391847, 4352867982, 4499752033,
  4646043886, 4791743418, 4936850500, 5081364994, 5225286754, 5368615623, 5511351455, 5653494111, 5795043461, 5935999383,
  6076361767, 6216130512, 6355305526, 6493886725, 6631874031, 6769267375, 6906066694, 7042271932, 7177883041, 7312899979,
  7447322711, 7581151208, 7714385448, 7847025414, 7979071096, 8110522490, 8241379596, 8371642422, 8501310980, 8630385288,
  8758865368, 8886751248, 9014042962, 9140740548, 9266844049, 9392353514, 9517268994, 9641590546, 9765318230, 9888452110,
  10010992255, 10132938736, 10254291629, 10375051013, 10495216969, 10614789583, 10733768944, 10852155142, 10969948272, 11087148432,
  11203755721, 11319770241, 11435192097, 11550021395, 11664258246, 11777902761, 11890955052, 12003415233, 12115283420, 12226559731,
  12337244284, 12447337199, 12556838597, 12665748600, 12774067331, 12881794913, 12988931471, 13095477128, 13201432010, 13306796242,
  13411569948, 13515753254, 13619346284, 13722349163, 13824762015, 13926584963, 14027818129, 14128461636, 14228515604, 14327980153,
  14426855401, 14525141466, 14622838463, 14719946506, 14816465707, 14912396176, 15007738021, 15102491348, 15196656263, 15290232876,
  15383221293, 15475621618, 15567433950, 15658658385, 15749295016, 15839343932, 15928805218, 16017678957, 16105965228, 16193664106,
  16280775661, 16367299957, 16453237053, 16538587004, 16623349859, 16707525661, 16791114449, 16874116254, 16956531102, 17038359013,
  17119600000, 17200254070, 17280321223, 17359801454, 17438694750, 17517001092, 17594720453, 17671852796, 17748398078, 17824356247,
  17899727242, 17974510994, 18048707423, 18122316442, 18195337952, 18267771846, 18339618006, 18410876303, 18481546599, 18551628744,
  18621122577, 18690027924, 18758344600, 18826072408, 18893211136, 18959760561, 19025720445, 19091090537, 19155870571, 19220060267,
  19283659328, 19346667443, 19409084283, 19470909503, 19532142741, 19592783615, 19652831727, 19712286658, 19771147970, 19829415204,
  19887087879, 19944165494, 20000647522, 20056533414, 20111822594, 20166514461, 20220608386, 20274103712, 20326999752, 20379295788,
  20430991068, 20482084807, 20532576183, 20582464335, 20631748361, 20680427316, 20728500210, 20775966002, 20822823600, 20869071853,
  20914709549, 20959735408, 21004148077, 21047946119, 21091128004, 21133692096, 21175636631, 21216962975, 21257672479, 21297766473,
  21337246272, 21376113530, 21414370049, 21452017073, 21489055828, 21525487496, 21561313268, 21596534317, 21631151797, 21665166846,
  21698580558, 21731394034, 21763608358, 21795224596, 21826243797, 21856666964, 21886495058, 21915729073, 21944370040, 21972418864,
  21999876405, 22026743614, 22053021397, 22078710668, 22103812463, 22128327603, 22152256864, 22175601031, 22198360928, 22220537304,
  22242130888, 22263142391, 22283572506, 22303421906, 22322691277, 22341381284, 22359492545, 22377025658, 22393981232, 22410359858,
  22426162168, 22441388715, 22456039936, 22470116313, 22483618308, 22496546908, 22508902080, 22520684258, 22531893857, 22542531271,
  22552596874, 22562091020, 22571014041, 22579366250, 22587147904, 22594359273, 22601000607, 22607072133, 22612574058, 22617506567,
  22621869787, 22625663859, 22628888903, 22631545014, 22633632267, 22635150675, 22636100266, 22636481045, 22636292993, 22635536068,
  22634210203, 22632315307, 22629851265, 22626817896, 22623215035, 22619042492, 22614300050, 22608987466, 22603104471, 22596651280,
  22589628504, 22582035696, 22573872468, 22565138315, 22555832704, 22545955161, 22535505093, 22524481877, 22512885411, 22500715005,
  22487969938, 22474649456, 22460752772, 22446279065, 22431227481, 22415597229, 22399387384, 22382596985, 22365225032, 22347270594,
  22328732594, 22309609919, 22289901522, 22269606206, 22248723068, 22227250936, 22205188482, 22182534333, 22159287070, 22135445226,
  22111007408, 22085972051, 22060337539, 22034102205, 22007264327, 21979822260, 21951774170, 21923118164, 21893852290, 21863974734,
  21833483522, 21802376312, 21770651010, 21738305382, 21705336989, 21671743559, 21637522480, 21602671364, 21567187403, 21531067928,
  21494310118, 21456911048, 21418867717, 21380176999, 21340835640, 21300840293, 21260187494, 21218873655, 21176895072, 21134247874,
  21090928189, 21046931844, 21002254507, 20956891675, 20910838662, 20864090588, 20816642368, 20768488695, 20719624026, 20670042565,
  20619738306, 20568704860, 20516935515, 20464423207, 20411160485, 20357139470, 20302351814, 20246788642, 20190440515, 20133297284,
  20075348035, 20016580972, 19956983258, 19896540829, 19835238112, 19773057673, 19709979694, 19645980335, 19581596612, 19516826819,
  19451669225, 19386122090, 19320245253, 19254065960, 19187489790, 19120514940, 19053135321, 18985353358, 18917167192, 18848574943,
  18779574710, 18710160186, 18640333822, 18570093657, 18499437710, 18428363979, 18356865918, 18284936898, 18212583961, 18139814234,
  18066607106, 17992955718, 17918876617, 17844362912, 17769417142, 17694060996, 17618258699, 17542003107, 17465296712, 17388146941,
  17310541589, 17232478226, 17153954384, 17074967585, 16995515309, 16915600111, 16835219441, 16754365546, 16673035770, 16591232701,
  16508953651, 16426206539, 16342977984, 16259248998, 16175027521, 16090310668, 16005189133, 15919488612, 15833289388, 15746588446,
  15659382731, 15571669144, 15483444544, 15394705746, 15305449521, 15215666690, 15125359838, 15034525593, 14943160534, 14851261191,
  14758824040, 14665839315, 14572309586, 14478231167, 14383600329, 14288413259, 14192659632, 14096342003, 13999456403, 13901998772,
  13803964998, 13705350902, 13606152235, 13506364677, 13405976909, 13304991399, 13203403604, 13101208900, 12998402582, 12894979863,
  12791023644, 12686602298, 12581534481, 12475829799, 12369467967, 12262443479, 12154766117, 12046414785, 11937383684, 11827761924,
  11717448306, 11606436642, 11494720649, 11382293882, 11269149778, 11155281652, 11040699793, 10925380031, 10809315236, 10692498082,
  10574939116, 10456612649, 10337510881, 10217644511, 10096986591, 9975586303, 9853396778, 9730389749, 9606556199, 9481886840,
  9356372162, 9230023263, 9102809219, 8974719735, 8845744256, 8715871888, 8585113927, 8453436343, 8320827264, 8187274484,
  8052799728, 7917373827, 7780931380, 7643512915, 7505091939, 7365631315, 7225156880, 7083608450, 6941021424, 6797321380,
  6652529492, 6506616939, 6359562868, 6211351336, 6061958036, 5911357455, 5759530657, 5606453967, 5452102843, 5296453513,
  5139473617, 4981159066, 4821454473, 4660327947, 4497745864, 4333672418, 4168069337, 4000896755, 3832111025, 3661666619,
  3489514086, 3315611853, 3139887916, 2962280319, 2782721854, 2601138795, 2417450216, 2231567416, 2043391508, 1852816542,
  1659710945, 1463933155, 1265320303, 1063681779, 858793631, 650382049, 438111673, 221554875, 0]

private def c172_out : List Nat :=
[0, 163436001, 326281239, 488535708, 650199398, 811272298, 971754394, 1131645670, 1290946107, 1449655683,
  1607774374, 1765302153, 1922238989, 2078584849, 2234339696, 2389503490, 2544076187, 2698057739, 2851448095, 3004247199,
  3156454992, 3308071409, 3459096382, 3609529837, 3759371695, 3908621872, 4057280278, 4205346818, 4352821391, 4499703888,
  4645994195, 4791692189, 4936797741, 5081310713, 5225230958, 5368558321, 5511292654, 5653433819, 5794981686, 5935936134,
  6076297052, 6216064339, 6355237904, 6493817661, 6631803534, 6769195453, 6905993355, 7042197185, 7177806894, 7312822441,
  7447243790, 7581070912, 7714303785, 7846942392, 7978986724, 8110436776, 8241292549, 8371554050, 8501221292, 8630294292,
  8758773073, 8886657662, 9013948093, 9140644405, 9266746641, 9392254849, 9517169081, 9641489393, 9765215845, 9888348503,
  10010887434, 10132832710, 10254184406, 10374942601, 10495107378, 10614678821, 10733657019, 10852042064, 10969834049, 11087033072,
  11203639233, 11319652634, 11435073379, 11549901575, 11664137333, 11777780763, 11890831978, 12003291092, 12115158221, 12226433482,
  12337116994, 12447208877, 12556709251, 12665618239, 12773935964, 12881662548, 12988798116, 13095342793, 13201296703, 13306659972,
  13411432724, 13515615084, 13619207177, 13722209128, 13824621060, 13926443097, 14027675361, 14128317974, 14228371057, 14327834729,
  14426709110, 14524994316, 14622690463, 14719797664, 14816316032, 14912245676, 15007586705, 15102339225, 15196503342, 15290079165,
  15383066801, 15475466353, 15567277921, 15658501601, 15749137485, 15839185663, 15928646219, 16017519237, 16105804796, 16193502970,
  16280613829, 16367137437, 16453073854, 16538423134, 16623185327, 16707360476, 16790948619, 16873949787, 16956364007, 17038191298,
  17119431674, 17200085141, 17280151700, 17359631345, 17438524064, 17516829837, 17594548637, 17671680428, 17748225166, 17824182799,
  17899553267, 17974336500, 18048532419, 18122140935, 18195161951, 18267595359, 18339441041, 18410698869, 18481368704, 18551450396,
  18620943784, 18689848695, 18758164943, 18825892330, 18893030646, 18959579667, 19025539156, 19090908861, 19155688516, 19219877840,
  19283476538, 19346484297, 19408900790, 19470725671, 19531958577, 19592599128, 19652646925, 19712101549, 19770962561, 19829229503,
  19886901895, 19943979234, 20000460995, 20056346627, 20111635555, 20166327178, 20220420867, 20273915965, 20326811784, 20379107607,
  20430802682, 20481896224, 20532387410, 20582275380, 20631559232, 20680238021, 20728310756, 20775776397, 20822633851, 20868881968,
  20914519535, 20959545273, 21003957829, 21047755765, 21090937552, 21133501554, 21175446005, 21216772274, 21257481709, 21297575642,
  21337055387, 21375922598, 21414179078, 21451826070, 21488864800, 21525296450, 21561122211, 21596343256, 21630960740, 21664975799,
  21698389528, 21731203028, 21763417383, 21795033659, 21826052904, 21856476122, 21886304273, 21915538352, 21944179390, 21972228292,
  21999685917, 22026553217, 22052831097, 22078520471, 22103622375, 22128137631, 22152067014, 22175411310, 22198171342, 22220347859,
  22241941590, 22262953246, 22283383520, 22303233086, 22322502628, 22341192813, 22359304257, 22376837559, 22393793328, 22410172154,
  22425974671, 22441201430, 22455852869, 22469929470, 22483431695, 22496360530, 22508715942, 22520498367, 22531708218, 22542345890,
  22552411756, 22561906170, 22570829465, 22579181953, 22586963891, 22594175550, 22600817179, 22606889005, 22612391236, 22617324056,
  22621687592, 22625481985, 22628707355, 22631363797, 22633451386, 22634970135, 22635920072, 22636301202, 22636113506, 22635356942,
  22634031443, 22632136918, 22629673251, 22626640262, 22623037786, 22618865632, 22614123584, 22608811399, 22602928808, 22596476026,
  22589453663, 22581861273, 22573698467, 22564964740, 22555659560, 22545782452, 22535332824, 22524310052, 22512714034, 22500544081,
  22487799471, 22474479450, 22460583232, 22446109995, 22431058885, 22415429112, 22399219750, 22382429838, 22365058376, 22347104433,
  22328566933, 22309444761, 22289736871, 22269442067, 22248559444, 22227087832, 22205025902, 22182372280, 22159125548, 22135284239,
  22110846960, 22085812146, 22060178181, 22033943397, 22007106073, 21979664564, 21951617035, 21922961594, 21893696289, 21863819306,
  21833328670, 21802222040, 21770497322, 21738152281, 21705184479, 21671591643, 21637371162, 21602520647, 21567037290, 21530918423,
  21494161225, 21456762770, 21418720057, 21380029961, 21340689227, 21300694508, 21260042340, 21218729136, 21176751191, 21134104634,
  21090785593, 21046789896, 21002113210, 20956751032, 20910698676, 20863951262, 20816503706, 20768350700, 20719486701, 20669905913,
  20619602330, 20568569563, 20516800900, 20464289277, 20411027243, 20357006919, 20302219957, 20246657482, 20190310055, 20133167527,
  20075218984, 20016452629, 19956855626, 19896413912, 19835111912, 19772932193, 19709854937, 19645856304, 19581473306, 19516704238,
  19451547369, 19386000959, 19320124847, 19253946279, 19187370834, 19120396709, 19053017815, 18985236577, 18917051136, 18848459612,
  18779460104, 18710046305, 18640220666, 18569981226, 18499326004, 18428252998, 18356755662, 18284827367, 18212475156, 18139706154,
  18066499751, 17992849088, 17918770713, 17844257733, 17769312688, 17693957268, 17618155697, 17541900831, 17465195161, 17388046115,
  17310441489, 17232378852, 17153855735, 17074869661, 16995418110, 16915503637, 16835123693, 16754270524, 16672941474, 16591139131,
  16508860806, 16426114419, 16342886589, 16259158328, 16174937576, 16090221449, 16005100639, 15919400843, 15833202344, 15746502128,
  15659297138, 15571584277, 15483360403, 15394622331, 15305366831, 15215584726, 15125278599, 15034445079, 14943080745, 14851182127,
  14758745701, 14665761702, 14572232698, 14478155004, 14383524891, 14288338547, 14192585645, 14096268741, 13999383866, 13901926961,
  13803893913, 13705280542, 13606082601, 13506295768, 13405908725, 13304923940, 13203336870, 13101142891, 12998337298, 12894915305,
  12790959812, 12686539191, 12581472099, 12475768142, 12369407036, 12262383274, 12154706637, 12046356031, 11937325656, 11827704622,
  11717391729, 11606380791, 11494665523, 11382239482, 11269096103, 11155228702, 11040647568, 10925328531, 10809264461, 10692448033,
  10574889793, 10456564051, 10337463008, 10217597363, 10096940168, 9975540605, 9853351805, 9730345501, 9606512677, 9481844043,
  9356330090, 9229981916, 9102768597, 8974679838, 8845705084, 8715833441, 8585076205, 8453399346, 8320790992, 8187238938,
  8052764908, 7917339733, 7780898012, 7643480273, 7505060022, 7365600124, 7225126414, 7083578709, 6940992408, 6797293089,
  6652501926, 6506590098, 6359536752, 6211325946, 6061933372, 5911333516, 5759507444, 5606431480, 5452081081, 5296432476,
  5139453306, 4981139481, 4821435613, 4660309812, 4497728454, 4333655733, 4168053377, 4000881521, 3832096517, 3661652837,
  3489501029, 3315599521, 3139876310, 2962269438, 2782711698, 2601129364, 2417441510, 2231559435, 2043384253, 1852810012,
  1659705140, 1463928076, 1265315949, 1063678151, 858790728, 650379871, 438110221, 221554149, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 548 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 418 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 97289478 98043660 1000000 tailC_130_1024 418 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 274438576969 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    274438576969 * 754182 ^ 80 ≤ 44 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 44 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 548, (runPrimalTours 548 130 1024 80 (gsInitList180 548)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 548) (b := 130) (epsP := 1024) (s_sub_b := 418) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 97289478) (bp := 98043660) (p := 754182) (q := 1000000)
    (D := 1000000000) (A := 274438576969) (B := 44) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 548 169 44000 4 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 379) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 548 170 44000 3 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 378) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 548 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 377) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 548 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 376) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 548 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 376) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 548 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 548 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 548 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 548 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 548 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 548 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 548 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 548 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 163435985 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 548 W14_D_FIN W14_EPS_172 (runCone 548 w14OuterCone c172_out) = 163435985 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 163435985 D24 (1304223 * 1304223) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 548 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 548 548 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 548 548 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 548, (gsSchedUQ24_180 548 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 548 w14OuterStages = (runPrimalTours 548 172 W14_EPS_172 23 (runPrimalTours 548 171 W14_EPS_172 2 (runPrimalTours 548 170 W14_EPS_172 3 (runPrimalTours 548 169 W14_EPS_172 4 (runPrimalTours 548 130 W14_EPS_PRE 80 (gsInitList180 548)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 548 w14OuterStages = (runPrimalTours 548 172 44000 23 (runPrimalTours 548 171 44000 2 (runPrimalTours 548 170 44000 3 (runPrimalTours 548 169 44000 4 (runPrimalTours 548 130 1024 80 (gsInitList180 548)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 548, (runPrimalTours 548 169 44000 4 (runPrimalTours 548 130 1024 80 (gsInitList180 548))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h_stage0_le r hr
  have h2 : ∀ r ≤ 548, (runPrimalTours 548 170 44000 3 (runPrimalTours 548 169 44000 4 (runPrimalTours 548 130 1024 80 (gsInitList180 548)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  have h3 : ∀ r ≤ 548, (runPrimalTours 548 171 44000 2 (runPrimalTours 548 170 44000 3 (runPrimalTours 548 169 44000 4 (runPrimalTours 548 130 1024 80 (gsInitList180 548))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 548 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 548) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 548) (le_refl 548)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 548) (le_refl 548)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 163435985 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 548 W14_D_FIN W14_EPS_172
            (runCone 548 w14OuterCone (gsSchedUQ24_180 548 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 548 W14_D_FIN W14_EPS_172 (runCone 548 w14OuterCone c172_out) := hmono_n
      _ = 163435985 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((163435985 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1304223 * 1304223 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
