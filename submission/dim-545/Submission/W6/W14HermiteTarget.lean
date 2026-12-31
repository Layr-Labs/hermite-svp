import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 545` Hermite Multiplier (`gamma = 1270615 / 10000 = 127.061500`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 169x4 -> 170x3 -> 171x2 -> 172x23` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `162560070` (`gamma_exact = 127.061042 <= 127.061500`).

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
def W14_GAMMA_NUM : Nat := 1270615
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
[0, 1374083072, 2743114368, 4107093888, 5466021632, 6819897600, 8168721792, 9512494208, 10851214848, 12184883712,
  13513500800, 14837066112, 16155579648, 17469041408, 18777451392, 20080809600, 21379116032, 22672370688, 23960573568, 25243724672,
  26521824000, 27794871552, 29062867328, 30325811328, 31583703552, 32836544000, 34084332672, 35327069568, 36564754688, 37797388032,
  39024969600, 40247499392, 41464977408, 42677403648, 43884778112, 45087100800, 46284371712, 47476590848, 48663758208, 49845873792,
  51022937600, 52194949632, 53361909888, 54523818368, 55680675072, 56832480000, 57979233152, 59120934528, 60257584128, 61389181952,
  62515728000, 63637222272, 64753664768, 65865055488, 66971394432, 68072681600, 69168916992, 70260100608, 71346232448, 72427312512,
  73503340800, 74574317312, 75640242048, 76701115008, 77756936192, 78807705600, 79853423232, 80894089088, 81929703168, 82960265472,
  83985776000, 85006234752, 86021641728, 87031996928, 88037300352, 89037552000, 90032751872, 91022899968, 92007996288, 92988040832,
  93963033600, 94932974592, 95897863808, 96857701248, 97812486912, 98762220800, 99706902912, 100646533248, 101581111808, 102510638592,
  103435113600, 104354536832, 105268908288, 106178227968, 107082495872, 107981712000, 108875876352, 109764988928, 110649049728, 111528058752,
  112402016000, 113270921472, 114134775168, 114993577088, 115847327232, 116696025600, 117539672192, 118378267008, 119211810048, 120040301312,
  120863740800, 121682128512, 122495464448, 123303748608, 124106980992, 124905161600, 125698290432, 126486367488, 127269392768, 128047366272,
  128820288000, 129588157952, 130350976128, 131108742528, 131861457152, 132609120000, 133351731072, 134089290368, 134821797888, 135549253632,
  136271657600, 136989009792, 137701310208, 138408558848, 139110755712, 139807900800, 140499994112, 141187035648, 141869025408, 142545963392,
  143217849600, 143884684032, 144546466688, 145203197568, 145854876672, 146501504000, 147143079552, 147779603328, 148411075328, 149037495552,
  149658864000, 150275180672, 150886445568, 151492658688, 152093820032, 152689929600, 153280987392, 153866993408, 154447947648, 155023850112,
  155594700800, 156160499712, 156721246848, 157276942208, 157827585792, 158373177600, 158913717632, 159449205888, 159979642368, 160505027072,
  161025360000, 161540641152, 162050870528, 162556048128, 163056173952, 163551248000, 164041270272, 164526240768, 165006159488, 165481026432,
  165950841600, 166415604992, 166875316608, 167329976448, 167779584512, 168224140800, 168663645312, 169098098048, 169527499008, 169951848192,
  170371145600, 170785391232, 171194585088, 171598727168, 171997817472, 172391856000, 172780842752, 173164777728, 173543660928, 173917492352,
  174286272000, 174649999872, 175008675968, 175362300288, 175710872832, 176054393600, 176392862592, 176726279808, 177054645248, 177377958912,
  177696220800, 178009430912, 178317589248, 178620695808, 178918750592, 179211753600, 179499704832, 179782604288, 180060451968, 180333247872,
  180600992000, 180863684352, 181121324928, 181373913728, 181621450752, 181863936000, 182101369472, 182333751168, 182561081088, 182783359232,
  183000585600, 183212760192, 183419883008, 183621954048, 183818973312, 184010940800, 184197856512, 184379720448, 184556532608, 184728292992,
  184895001600, 185056658432, 185213263488, 185364816768, 185511318272, 185652768000, 185789165952, 185920512128, 186046806528, 186168049152,
  186284240000, 186395379072, 186501466368, 186602501888, 186698485632, 186789417600, 186875297792, 186956126208, 187031902848, 187102627712,
  187168300800, 187228922112, 187284491648, 187335009408, 187380475392, 187420889600, 187456252032, 187486562688, 187511821568, 187532028672,
  187547184000, 187557287552, 187562339328, 187562339328, 187557287552, 187547184000, 187532028672, 187511821568, 187486562688, 187456252032,
  187420889600, 187380475392, 187335009408, 187284491648, 187228922112, 187168300800, 187102627712, 187031902848, 186956126208, 186875297792,
  186789417600, 186698485632, 186602501888, 186501466368, 186395379072, 186284240000, 186168049152, 186046806528, 185920512128, 185789165952,
  185652768000, 185511318272, 185364816768, 185213263488, 185056658432, 184895001600, 184728292992, 184556532608, 184379720448, 184197856512,
  184010940800, 183818973312, 183621954048, 183419883008, 183212760192, 183000585600, 182783359232, 182561081088, 182333751168, 182101369472,
  181863936000, 181621450752, 181373913728, 181121324928, 180863684352, 180600992000, 180333247872, 180060451968, 179782604288, 179499704832,
  179211753600, 178918750592, 178620695808, 178317589248, 178009430912, 177696220800, 177377958912, 177054645248, 176726279808, 176392862592,
  176054393600, 175710872832, 175362300288, 175008675968, 174649999872, 174286272000, 173917492352, 173543660928, 173164777728, 172780842752,
  172391856000, 171997817472, 171598727168, 171194585088, 170785391232, 170371145600, 169951848192, 169527499008, 169098098048, 168663645312,
  168224140800, 167779584512, 167329976448, 166875316608, 166415604992, 165950841600, 165481026432, 165006159488, 164526240768, 164041270272,
  163551248000, 163056173952, 162556048128, 162050870528, 161540641152, 161025360000, 160505027072, 159979642368, 159449205888, 158913717632,
  158373177600, 157827585792, 157276942208, 156721246848, 156160499712, 155594700800, 155023850112, 154447947648, 153866993408, 153280987392,
  152689929600, 152093820032, 151492658688, 150886445568, 150275180672, 149658864000, 149037495552, 148411075328, 147779603328, 147143079552,
  146501504000, 145854876672, 145203197568, 144546466688, 143884684032, 143217849600, 142545963392, 141869025408, 141187035648, 140499994112,
  139807900800, 139110755712, 138408558848, 137701310208, 136989009792, 136271657600, 135549253632, 134821797888, 134089290368, 133351731072,
  132609120000, 131861457152, 131108742528, 130350976128, 129588157952, 128820288000, 128047366272, 127269392768, 126486367488, 125698290432,
  124905161600, 124106980992, 123303748608, 122495464448, 121682128512, 120863740800, 120040301312, 119211810048, 118378267008, 117539672192,
  116696025600, 115847327232, 114993577088, 114134775168, 113270921472, 112402016000, 111528058752, 110649049728, 109764988928, 108875876352,
  107981712000, 107082495872, 106178227968, 105268908288, 104354536832, 103435113600, 102510638592, 101581111808, 100646533248, 99706902912,
  98762220800, 97812486912, 96857701248, 95897863808, 94932974592, 93963033600, 92988040832, 92007996288, 91022899968, 90032751872,
  89037552000, 88037300352, 87031996928, 86021641728, 85006234752, 83985776000, 82960265472, 81929703168, 80894089088, 79853423232,
  78807705600, 77756936192, 76701115008, 75640242048, 74574317312, 73503340800, 72427312512, 71346232448, 70260100608, 69168916992,
  68072681600, 66971394432, 65865055488, 64753664768, 63637222272, 62515728000, 61389181952, 60257584128, 59120934528, 57979233152,
  56832480000, 55680675072, 54523818368, 53361909888, 52194949632, 51022937600, 49845873792, 48663758208, 47476590848, 46284371712,
  45087100800, 43884778112, 42677403648, 41464977408, 40247499392, 39024969600, 37797388032, 36564754688, 35327069568, 34084332672,
  32836544000, 31583703552, 30325811328, 29062867328, 27794871552, 26521824000, 25243724672, 23960573568, 22672370688, 21379116032,
  20080809600, 18777451392, 17469041408, 16155579648, 14837066112, 13513500800, 12184883712, 10851214848, 9512494208, 8168721792,
  6819897600, 5466021632, 4107093888, 2743114368, 1374083072, 0]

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
[0, 196751272, 392783168, 588095697, 782688866, 976562682, 1169717153, 1362152287, 1553868090, 1744864568,
  1935141728, 2124699576, 2313538117, 2501657356, 2689057297, 2875737944, 3061699300, 3246941368, 3431464149, 3615267645,
  3798351855, 3980716778, 4162362412, 4343288754, 4523495799, 4702983542, 4881751975, 5059801090, 5237130877, 5413741323,
  5589632415, 5764804138, 5939256475, 6112989409, 6286002921, 6458296992, 6629871602, 6800726729, 6970862352, 7140278450,
  7308975000, 7476951979, 7644209366, 7810747137, 7976565271, 8141663745, 8306042537, 8469701626, 8632640991, 8794860611,
  8956360466, 9117140537, 9277200805, 9436541252, 9595161861, 9753062617, 9910243504, 10066704508, 10222445617, 10377466818,
  10531768101, 10685349456, 10838210875, 10990352351, 11141773878, 11292475452, 11442457070, 11591718730, 11740260432, 11888082177,
  12035183967, 12181565806, 12327227700, 12472169657, 12616391685, 12759893794, 12902675995, 13044738302, 13186080730, 13326703294,
  13466606013, 13605788905, 13744251991, 13881995293, 14019018834, 14155322639, 14290906733, 14425771144, 14559915899, 14693341029,
  14826046563, 14958032534, 15089298974, 15219845916, 15349673395, 15478781447, 15607170107, 15734839412, 15861789400, 15988020109,
  16113531577, 16238323844, 16362396949, 16485750931, 16608385830, 16730301687, 16851498541, 16971976432, 17091735399, 17210775482,
  17329096720, 17446699151, 17563582813, 17679747743, 17795193978, 17909921552, 18023930500, 18137220855, 18249792648, 18361645909,
  18472780666, 18583196946, 18692894774, 18801874172, 18910135160, 19017677756, 19124501974, 19230607827, 19335995325, 19440664473,
  19544615274, 19647847726, 19750361825, 19852157562, 19953234924, 20053593892, 20153234445, 20252156554, 20350360186, 20447845303,
  20544611859, 20640659804, 20735989080, 20830599622, 20924491358, 21017664207, 21110118082, 21201852886, 21292868512, 21383164844,
  21472741756, 21561599111, 21649736760, 21737154541, 21823852280, 21909829789, 21995086863, 22079623282, 22163438807, 22246533218,
  22328906314, 22410557910, 22491487837, 22571695943, 22651182091, 22729946165, 22807988060, 22885307685, 22961904964, 23037779835,
  23112932249, 23187362171, 23261069579, 23334054463, 23406316825, 23477856678, 23548674048, 23618768970, 23688141492, 23756791670,
  23824719570, 23891925268, 23958408850, 24024170409, 24089210047, 24153527874, 24217124007, 24279998571, 24342151698, 24403583526,
  24464294200, 24524283871, 24583552694, 24642100830, 24699928445, 24757035709, 24813422797, 24869089886, 24924037158, 24978264802,
  25031773021, 25084562017, 25136631996, 25187983163, 25238615724, 25288529885, 25337725853, 25386203832, 25433964032, 25481006661,
  25527331925, 25572940027, 25617831168, 25662005546, 25705463356, 25748204789, 25790230032, 25831539268, 25872132675, 25912010427,
  25951172692, 25989619632, 26027351403, 26064368155, 26100670034, 26136257180, 26171129723, 26205287786, 26238731482, 26271460915,
  26303476181, 26334777364, 26365364539, 26395237769, 26424397105, 26452842587, 26480574243, 26507592087, 26533896120, 26559486330,
  26584362692, 26608525162, 26631973683, 26654708180, 26676728562, 26698034721, 26718626528, 26738503839, 26757666487, 26776114286,
  26793847029, 26810864487, 26827166409, 26842752519, 26857622517, 26871776077, 26885212847, 26897932448, 26909934471, 26921218478,
  26931784002, 26941630542, 26950757564, 26959164499, 26966850741, 26973815646, 26980058528, 26985578661, 26990375274, 26994447549,
  26997794621, 27000415573, 27002309434, 27003475176, 27003911710, 27003617881, 27002592468, 27000834174, 26998341625, 26995113362,
  26991147833, 26986443387, 26980998264, 26974810581, 26967878322, 26960199317, 26951771222, 26942591483, 26932662222, 26921985607,
  26910563686, 26898398346, 26885491519, 26871845101, 26857461671, 26842342447, 26826489256, 26809903887, 26792588092, 26774543586,
  26755772047, 26736275114, 26716054390, 26695111395, 26673447656, 26651064664, 26627963871, 26604146693, 26579614505, 26554368599,
  26528410276, 26501740798, 26474361390, 26446273236, 26417477434, 26387975092, 26357767280, 26326855027, 26295239323, 26262921119,
  26229901325, 26196180812, 26161760356, 26126640747, 26090822734, 26054307024, 26017094283, 25979185135, 25940580837, 25901283161,
  25861292473, 25820609208, 25779233643, 25737166009, 25694406612, 25650955593, 25606813048, 25561979756, 25516455713, 25470240867,
  25423335118, 25375738318, 25327450269, 25278470723, 25228799514, 25178436291, 25127380650, 25075632135, 25023190375, 24970054803,
  24916224797, 24861699823, 24806479142, 24750562401, 24693948889, 24636637682, 24578627794, 24519918176, 24460507714, 24400395388,
  24339579947, 24278060072, 24215834372, 24152901383, 24089259741, 24024907828, 23959843950, 23894066330, 23827573373, 23760363273,
  23692433733, 23623782787, 23554408280, 23484307788, 23413479104, 23341919577, 23269626847, 23196598000, 23122830309, 23048320846,
  22973066544, 22897064239, 22820310603, 22742802139, 22664535230, 22585506107, 22505710840, 22425145348, 22343805331, 22261686493,
  22178784144, 22095093386, 22010609100, 21925325933, 21839238277, 21752340262, 21664625729, 21576088217, 21486720934, 21396516822,
  21305468324, 21213567467, 21120805823, 21027174463, 20932663906, 20837264064, 20740964169, 20643752722, 20545617306, 20446544515,
  20346519798, 20245527259, 20143549411, 20040566812, 19936557619, 19831496922, 19725355023, 19618737476, 19511652203, 19404085825,
  19296019357, 19187460742, 19078407098, 18968949121, 18858912510, 18748377551, 18637341233, 18525800503, 18413752265, 18301193381,
  18188120670, 18074530905, 17960414912, 17845775278, 17730608634, 17614911564, 17498680600, 17381912222, 17264596669, 17146736513,
  17028328072, 16909367621, 16789851352, 16669768943, 16549122953, 16427909418, 16306124282, 16183763437, 16060822708, 15937297852,
  15813184552, 15688471494, 15563161152, 15437248987, 15310730380, 15183600631, 15055854959, 14927576270, 14798832942, 14669443636,
  14539417965, 14408735650, 14277391191, 14145394375, 14012724114, 13879374614, 13745434993, 13610804057, 13475475627, 13339443426,
  13202701016, 13065241842, 12927059226, 12788163466, 12648530400, 12508152906, 12367023668, 12225153240, 12082515943, 11939103987,
  11794928080, 11649961283, 11504252790, 11357755742, 11210441884, 11062302210, 10913327442, 10763508084, 10612855246, 10461338017,
  10308946115, 10155669000, 10001495791, 9846437800, 9690461012, 9533553572, 9375703291, 9216931911, 9057210282, 8896473021,
  8734760676, 8572046775, 8408294203, 8243528819, 8077690463, 7910814559, 7742826711, 7573748121, 7403549997, 7232211517,
  7059716770, 6886041483, 6711160179, 6535053960, 6357699192, 6179071376, 5999146787, 5817893114, 5635306321, 5451331077,
  5265935553, 5079086190, 4890747255, 4700880553, 4509446305, 4316400955, 4121699078, 3925291335, 3727136280, 3527162049,
  3325306843, 3121503635, 2915678902, 2707751955, 2497634368, 2285227581, 2070426032, 1853098627, 1633104402, 1410281253,
  1184439596, 955356909, 722761532, 486321686, 245616906, 0]

private def eVec130 : List Nat :=
[0, 8313817, 16602806, 24866749, 33105431, 41318637, 49506154, 57667772, 65803280, 73912469,
  81995135, 90051070, 98080071, 106081936, 114056464, 122003457, 129922716, 137814044, 145677249, 153512135,
  161318512, 169096190, 176844980, 184564694, 192255148, 199916157, 207547538, 215149111, 222720696, 230262115,
  237773192, 245253751, 252703620, 260122625, 267510598, 274867369, 282192772, 289486639, 296748809, 303979118,
  311177405, 318343511, 325477279, 332578553, 339647179, 346683004, 353685876, 360655647, 367592169, 374495295,
  381364882, 388200786, 395002867, 401770985, 408505001, 415204781, 421870190, 428501094, 435097363, 441658867,
  448185478, 454677071, 461133521, 467554705, 473940502, 480290792, 486605458, 492884384, 499127455, 505334558,
  511505583, 517640420, 523738960, 529801099, 535826731, 541815753, 547768065, 553683567, 559562161, 565403750,
  571208240, 576975538, 582705553, 588398195, 594053375, 599671007, 605251007, 610793290, 616297775, 621764382,
  627193033, 632583650, 637936158, 643250484, 648526554, 653764298, 658963648, 664124535, 669246894, 674330660,
  679375770, 684382162, 689349777, 694278556, 699168442, 704019381, 708831317, 713604199, 718337975, 723032596,
  727688014, 732304183, 736881057, 741418593, 745916748, 750375481, 754794754, 759174527, 763514765, 767815433,
  772076496, 776297922, 780479681, 784621741, 788724076, 792786658, 796809461, 800792461, 804735635, 808638962,
  812502421, 816325993, 820109660, 823853406, 827557216, 831221075, 834844972, 838428894, 841972831, 845476775,
  848940717, 852364651, 855748573, 859092477, 862396361, 865660223, 868884063, 872067881, 875211678, 878315459,
  881379226, 884402986, 887386744, 890330508, 893234286, 896098088, 898921924, 901705808, 904449750, 907153767,
  909817875, 912442094, 915026445, 917570952, 920075639, 922540534, 924965667, 927351068, 929696771, 932002810,
  934269222, 936496046, 938683322, 940831091, 942939398, 945008287, 947037807, 949028004, 950978930, 952890636,
  954763175, 956596602, 958390973, 960146346, 961862780, 963540336, 965179074, 966779059, 968340355, 969863028,
  971347145, 972792774, 974199985, 975568849, 976899437, 978191822, 979446080, 980662285, 981840514, 982980845,
  984083355, 985148125, 986175236, 987164768, 988116806, 989031431, 989908729, 990748786, 991551687, 992317519,
  993046371, 993738332, 994393491, 995011939, 995593767, 996139068, 996647933, 997120457, 997556734, 997956859,
  998320927, 998649035, 998941280, 999197759, 999418570, 999603813, 999753587, 999867992, 999947128, 999991097,
  1000000000, 999973939, 999913017, 999817338, 999687003, 999522119, 999322789, 999089119, 998821213, 998519177,
  998183119, 997813143, 997409358, 996971871, 996500788, 995996219, 995458272, 994887055, 994282677, 993645247,
  992974875, 992271672, 991535746, 990767208, 989966168, 989132739, 988267029, 987369152, 986439217, 985477337,
  984483623, 983458188, 982401143, 981312601, 980192675, 979041475, 977859116, 976645711, 975401371, 974126210,
  972820341, 971483877, 970116932, 968719619, 967292051, 965834341, 964346603, 962828951, 961281498, 959704357,
  958097643, 956461468, 954795947, 953101193, 951377319, 949624439, 947842667, 946032116, 944193007, 942325561,
  940429994, 938506524, 936555365, 934576731, 932570831, 930537877, 928478076, 926391635, 924278758, 922139649,
  919974511, 917783542, 915566942, 913324908, 911057636, 908765319, 906448151, 904106322, 901740022, 899349440,
  896934762, 894496174, 892033859, 889548000, 887038778, 884506374, 881950964, 879372726, 876771837, 874148469,
  871502796, 868834990, 866145220, 863433656, 860700465, 857945814, 855169868, 852372791, 849554744, 846715890,
  843856388, 840976398, 838076077, 835155581, 832215065, 829254684, 826274590, 823274935, 820255870, 817217543,
  814160104, 811083698, 807988472, 804874570, 801742137, 798591314, 795422244, 792235067, 789029921, 785806945,
  782566277, 779308052, 776032405, 772739471, 769429382, 766102271, 762758268, 759397503, 756020105, 752626203,
  749215922, 745789390, 742346731, 738888069, 735413527, 731923227, 728417291, 724895839, 721358991, 717806863,
  714239576, 710657243, 707059983, 703447909, 699821135, 696179775, 692523940, 688853742, 685169291, 681470698,
  677758071, 674031517, 670291144, 666537059, 662769366, 658988170, 655193576, 651385687, 647564603, 643730428,
  639883262, 636023204, 632150355, 628264811, 624366672, 620456033, 616532992, 612597643, 608650080, 604690399,
  600718692, 596735052, 592739571, 588732338, 584713446, 580682984, 576641040, 572587704, 568523062, 564447202,
  560360209, 556262170, 552153170, 548033292, 543902621, 539761240, 535609231, 531457222, 527305213, 523153204,
  519001195, 514849186, 510697177, 506545168, 502393159, 498241150, 494089141, 489937132, 485785123, 481633114,
  477481105, 473329096, 469177087, 465025078, 460873069, 456721060, 452569051, 448417042, 444265033, 440113024,
  435961015, 431809006, 427656997, 423504988, 419352979, 415200970, 411048961, 406896952, 402744943, 398592934,
  394440925, 390288916, 386136907, 381984898, 377832889, 373680880, 369528871, 365376862, 361224853, 357072844,
  352920835, 348768826, 344616817, 340464808, 336312799, 332160790, 328008781, 323856772, 319704763, 315552754,
  311400745, 307248736, 303096727, 298944718, 294792709, 290640700, 286488690, 282336680, 278184670, 274032660,
  269880650, 265728640, 261576630, 257424620, 253272610, 249120600, 244968590, 240816580, 236664570, 232512560,
  228360550, 224208540, 220056530, 215904520, 211752510, 207600500, 203448490, 199296480, 195144470, 190992460,
  186840450, 182688440, 178536430, 174384420, 170232410, 166080400, 161928390, 157776380, 153624370, 149472360,
  145320350, 141168340, 137016330, 132864320, 128712310, 124560300, 120408290, 116256280, 112104270, 107952260,
  103800250, 99648240, 95496230, 91344220, 87192210, 83040200, 78888190, 74736180, 70584170, 66432160,
  62280150, 58128140, 53976130, 49824120, 45672110, 41520100, 37368090, 33216080, 29064070, 24912060,
  20760050, 16608040, 12456030, 8304020, 4152010, 0]

private def u130 : List Nat :=
[0, 196751273, 392783169, 588095698, 782688868, 976562684, 1169717155, 1362152289, 1553868093, 1744864571,
  1935141731, 2124699580, 2313538121, 2501657360, 2689057301, 2875737949, 3061699305, 3246941373, 3431464154, 3615267651,
  3798351861, 3980716784, 4162362419, 4343288761, 4523495806, 4702983549, 4881751983, 5059801098, 5237130885, 5413741331,
  5589632424, 5764804147, 5939256484, 6112989418, 6286002931, 6458297002, 6629871612, 6800726739, 6970862363, 7140278461,
  7308975011, 7476951990, 7644209378, 7810747149, 7976565283, 8141663757, 8306042550, 8469701639, 8632641004, 8794860624,
  8956360479, 9117140551, 9277200819, 9436541266, 9595161875, 9753062632, 9910243519, 10066704523, 10222445632, 10377466834,
  10531768117, 10685349472, 10838210891, 10990352367, 11141773895, 11292475469, 11442457087, 11591718747, 11740260449, 11888082195,
  12035183985, 12181565824, 12327227718, 12472169676, 12616391704, 12759893813, 12902676014, 13044738321, 13186080750, 13326703314,
  13466606033, 13605788925, 13744252011, 13881995314, 14019018855, 14155322660, 14290906754, 14425771165, 14559915920, 14693341051,
  14826046585, 14958032556, 15089298996, 15219845938, 15349673418, 15478781470, 15607170130, 15734839435, 15861789423, 15988020132,
  16113531601, 16238323868, 16362396973, 16485750955, 16608385854, 16730301711, 16851498566, 16971976457, 17091735424, 17210775507,
  17329096745, 17446699176, 17563582839, 17679747769, 17795194004, 17909921578, 18023930526, 18137220881, 18249792674, 18361645936,
  18472780693, 18583196973, 18692894801, 18801874199, 18910135187, 19017677783, 19124502002, 19230607855, 19335995353, 19440664501,
  19544615302, 19647847754, 19750361853, 19852157591, 19953234953, 20053593921, 20153234474, 20252156583, 20350360215, 20447845332,
  20544611888, 20640659833, 20735989110, 20830599652, 20924491388, 21017664237, 21110118112, 21201852916, 21292868542, 21383164874,
  21472741786, 21561599142, 21649736791, 21737154572, 21823852311, 21909829820, 21995086894, 22079623313, 22163438838, 22246533249,
  22328906345, 22410557942, 22491487869, 22571695975, 22651182123, 22729946197, 22807988092, 22885307717, 22961904996, 23037779867,
  23112932281, 23187362203, 23261069611, 23334054495, 23406316858, 23477856711, 23548674081, 23618769003, 23688141525, 23756791703,
  23824719603, 23891925301, 23958408883, 24024170442, 24089210080, 24153527907, 24217124040, 24279998604, 24342151731, 24403583559,
  24464294234, 24524283905, 24583552728, 24642100864, 24699928479, 24757035743, 24813422831, 24869089920, 24924037192, 24978264836,
  25031773055, 25084562051, 25136632030, 25187983197, 25238615758, 25288529919, 25337725887, 25386203866, 25433964066, 25481006695,
  25527331959, 25572940061, 25617831202, 25662005580, 25705463390, 25748204823, 25790230066, 25831539302, 25872132709, 25912010461,
  25951172726, 25989619666, 26027351437, 26064368189, 26100670068, 26136257214, 26171129757, 26205287820, 26238731516, 26271460949,
  26303476215, 26334777398, 26365364573, 26395237803, 26424397139, 26452842621, 26480574277, 26507592121, 26533896154, 26559486364,
  26584362726, 26608525196, 26631973717, 26654708214, 26676728596, 26698034755, 26718626562, 26738503873, 26757666521, 26776114320,
  26793847063, 26810864521, 26827166443, 26842752553, 26857622551, 26871776111, 26885212881, 26897932482, 26909934505, 26921218512,
  26931784036, 26941630576, 26950757598, 26959164533, 26966850775, 26973815680, 26980058562, 26985578695, 26990375308, 26994447583,
  26997794655, 27000415607, 27002309467, 27003475209, 27003911743, 27003617914, 27002592501, 27000834207, 26998341658, 26995113395,
  26991147866, 26986443420, 26980998297, 26974810614, 26967878355, 26960199350, 26951771255, 26942591516, 26932662255, 26921985640,
  26910563718, 26898398378, 26885491551, 26871845133, 26857461703, 26842342479, 26826489288, 26809903919, 26792588124, 26774543618,
  26755772079, 26736275146, 26716054422, 26695111427, 26673447687, 26651064695, 26627963902, 26604146724, 26579614536, 26554368630,
  26528410307, 26501740829, 26474361421, 26446273267, 26417477465, 26387975123, 26357767310, 26326855057, 26295239353, 26262921149,
  26229901355, 26196180842, 26161760386, 26126640777, 26090822764, 26054307054, 26017094313, 25979185164, 25940580866, 25901283190,
  25861292502, 25820609237, 25779233672, 25737166038, 25694406641, 25650955622, 25606813077, 25561979784, 25516455741, 25470240895,
  25423335146, 25375738346, 25327450297, 25278470751, 25228799542, 25178436319, 25127380678, 25075632162, 25023190402, 24970054830,
  24916224824, 24861699850, 24806479169, 24750562428, 24693948916, 24636637709, 24578627820, 24519918202, 24460507740, 24400395414,
  24339579973, 24278060098, 24215834398, 24152901409, 24089259767, 24024907853, 23959843975, 23894066355, 23827573398, 23760363298,
  23692433758, 23623782812, 23554408305, 23484307812, 23413479128, 23341919601, 23269626871, 23196598024, 23122830333, 23048320870,
  22973066568, 22897064262, 22820310626, 22742802162, 22664535253, 22585506130, 22505710863, 22425145371, 22343805354, 22261686515,
  22178784166, 22095093408, 22010609122, 21925325955, 21839238299, 21752340284, 21664625750, 21576088238, 21486720955, 21396516843,
  21305468345, 21213567488, 21120805844, 21027174484, 20932663926, 20837264084, 20740964189, 20643752742, 20545617326, 20446544535,
  20346519818, 20245527278, 20143549430, 20040566831, 19936557638, 19831496941, 19725355042, 19618737495, 19511652221, 19404085843,
  19296019375, 19187460760, 19078407116, 18968949139, 18858912528, 18748377568, 18637341250, 18525800520, 18413752282, 18301193398,
  18188120687, 18074530922, 17960414928, 17845775294, 17730608650, 17614911580, 17498680616, 17381912238, 17264596685, 17146736528,
  17028328087, 16909367636, 16789851367, 16669768958, 16549122968, 16427909433, 16306124296, 16183763451, 16060822722, 15937297866,
  15813184566, 15688471508, 15563161166, 15437249000, 15310730393, 15183600644, 15055854972, 14927576283, 14798832955, 14669443649,
  14539417977, 14408735662, 14277391203, 14145394387, 14012724126, 13879374626, 13745435005, 13610804069, 13475475638, 13339443437,
  13202701027, 13065241853, 12927059237, 12788163477, 12648530411, 12508152916, 12367023678, 12225153250, 12082515953, 11939103997,
  11794928090, 11649961293, 11504252799, 11357755751, 11210441893, 11062302219, 10913327451, 10763508093, 10612855255, 10461338025,
  10308946123, 10155669008, 10001495799, 9846437808, 9690461020, 9533553580, 9375703298, 9216931918, 9057210289, 8896473028,
  8734760683, 8572046782, 8408294210, 8243528825, 8077690469, 7910814565, 7742826717, 7573748127, 7403550003, 7232211523,
  7059716775, 6886041488, 6711160184, 6535053965, 6357699197, 6179071381, 5999146792, 5817893118, 5635306325, 5451331081,
  5265935557, 5079086194, 4890747259, 4700880557, 4509446308, 4316400958, 4121699081, 3925291338, 3727136283, 3527162052,
  3325306846, 3121503637, 2915678904, 2707751957, 2497634370, 2285227583, 2070426034, 1853098629, 1633104403, 1410281254,
  1184439597, 955356910, 722761533, 486321687, 245616907, 0]

private def c169_out : List Nat :=
[0, 171227286, 341830539, 511809619, 681164384, 849894693, 1018000403, 1185481372, 1352337456, 1518568511,
  1684174392, 1849154952, 2013510044, 2177239520, 2340343229, 2502821020, 2664672741, 2825898236, 2986497349, 3146469921,
  3305815792, 3464534799, 3622626776, 3780091556, 3936928967, 4093138836, 4248720986, 4403675237, 4558001405, 4711699303,
  4864768739, 5017209518, 5169021439, 5320204297, 5470757882, 5620681977, 5769976362, 5918640808, 6066675080, 6214078937,
  6360852129, 6506994397, 6652505494, 6797385187, 6941633257, 7085249495, 7228233703, 7370585694, 7512305291, 7653392327,
  7793846644, 7933668094, 8072856540, 8211411853, 8349333913, 8486622610, 8623277842, 8759299516, 8894687546, 9029441857,
  9163562380, 9297049054, 9429901827, 9562120653, 9693705495, 9824656322, 9954973112, 10084655850, 10213704528, 10342119143,
  10469899700, 10597046209, 10723558687, 10849437157, 10974681647, 11099292192, 11223268830, 11346611607, 11469320573, 11591395782,
  11712837295, 11833645176, 11953819495, 12073360327, 12192267749, 12310541844, 12428182697, 12545190402, 12661565052, 12777306745,
  12892415581, 13006891665, 13120735103, 13233946006, 13346524487, 13458470662, 13569784649, 13680466568, 13790516542, 13899934696,
  14008721157, 14116876053, 14224399514, 14331291672, 14437552659, 14543182610, 14648181659, 14752549942, 14856287596, 14959394758,
  15061871565, 15163718154, 15264934664, 15365521233, 15465477998, 15564805096, 15663502664, 15761570837, 15859009751, 15955819540,
  16052000336, 16147552275, 16242475495, 16336770133, 16430436323, 16523474198, 16615883887, 16707665517, 16798819212, 16889345093,
  16979243280, 17068513889, 17157157034, 17245172823, 17332561362, 17419322750, 17505457084, 17590964455, 17675844949, 17760098648,
  17843725629, 17926725962, 18009099713, 18090846941, 18171967700, 18252462037, 18332329996, 18411571613, 18490186917, 18568175931,
  18645538669, 18722275138, 18798385338, 18873869259, 18948726884, 19022958186, 19096563130, 19169541671, 19241893756, 19313619320,
  19384718288, 19455190577, 19525036093, 19594254729, 19662846366, 19730810876, 19798148116, 19864857932, 19930940155, 19996394605,
  20061221087, 20125419391, 20188989293, 20251930554, 20314242919, 20375926116, 20436979857, 20497403835, 20557197727, 20616361190,
  20674893862, 20732795360, 20790065282, 20846703203, 20902708677, 20958081233, 21012820376, 21066925585, 21120396313, 21173231986,
  21225431999, 21276995718, 21327922477, 21378211576, 21427862280, 21476873817, 21525245376, 21572976103, 21620065101, 21666511424,
  21712314077, 21757472011, 21801984118, 21845849226, 21889066093, 21931633402, 21973549750, 22014813639, 22055423461, 22095377474,
  22134677254, 22173324722, 22211321947, 22248670429, 22285371647, 22321427036, 22356838037, 22391606072, 22425732541, 22459218827,
  22492066267, 22524276204, 22555849962, 22586788844, 22617094136, 22646767075, 22675808853, 22704220697, 22732003867, 22759159496,
  22785688668, 22811592559, 22836872297, 22861529019, 22885563983, 22908978228, 22931772745, 22953948533, 22975506630, 22996447996,
  23016773569, 23036484269, 23055580994, 23074064623, 23091936044, 23109196126, 23125845686, 23141885521, 23157316438, 23172139224,
  23186354708, 23199963634, 23212966630, 23225364368, 23237157497, 23248347201, 23258933624, 23268917385, 23278299082, 23287079290,
  23295258563, 23302837433, 23309816410, 23316195982, 23321976580, 23327158647, 23331742605, 23335728851, 23339117761, 23341909687,
  23344104922, 23345703771, 23346706516, 23347113416, 23346924706, 23346140557, 23344761155, 23342786662, 23340217214, 23337052923,
  23333293874, 23328940128, 23323991719, 23318448615, 23312310797, 23305578220, 23298250813, 23290328476, 23281811082, 23272698996,
  23262992984, 23252692735, 23241797997, 23230308399, 23218223540, 23205543079, 23192266552, 23178393464, 23163923850, 23148857146,
  23133192755, 23116930045, 23100068352, 23082606974, 23064545176, 23045882288, 23026617500, 23006749965, 22986278798, 22965203181,
  22943522149, 22921234698, 22898339891, 22874836638, 22850724147, 22826001353, 22800667029, 22774719904, 22748158658, 22720981923,
  22693188404, 22664776632, 22635745086, 22606092190, 22575816313, 22544915902, 22513389210, 22481234432, 22448449700, 22415033286,
  22380983300, 22346297476, 22310973800, 22275010115, 22238404057, 22201153427, 22163255684, 22124708512, 22085509168, 22045655051,
  22005143403, 21963971361, 21922135983, 21879634202, 21836462817, 21792618535, 21748097942, 21702897498, 21657013544, 21610442252,
  21563179792, 21515222028, 21466564660, 21417203216, 21367133037, 21316349265, 21264846836, 21212620458, 21159664599, 21105973468,
  21051541063, 20996360991, 20940426530, 20883730600, 20826265727, 20768024003, 20708997040, 20649175916, 20588551135, 20527112478,
  20464848949, 20401748654, 20337798640, 20272984707, 20207291118, 20140700245, 20073192034, 20004742338, 19935903101, 19866734162,
  19797262767, 19727394495, 19657127543, 19586455822, 19515381757, 19443903489, 19372019138, 19299726803, 19227020177, 19153901711,
  19080369444, 19006421395, 18932055562, 18857265399, 18782044277, 18706399238, 18630337409, 18553838179, 18476894689, 18399523486,
  18321717679, 18243479807, 18164831560, 18085737161, 18006189467, 17926190970, 17845749097, 17764851643, 17683496178, 17601680234,
  17519401333, 17436656955, 17353449655, 17269776883, 17185630886, 17101009008, 17015913837, 16930342685, 16844303471, 16757782814,
  16670761726, 16583248147, 16495239192, 16406825555, 16317832932, 16228341606, 16138348562, 16047850745, 15956845056, 15865328354,
  15773297454, 15680749127, 15587674195, 15494075241, 15399948894, 15305291733, 15210100288, 15114371035, 15018094209, 14921272378,
  14823901857, 14725978917, 14627499745, 14528454016, 14428844285, 14328666583, 14227916851, 14126590976, 14024684778, 13922194009,
  13819114349, 13715434479, 13611156867, 13506276970, 13400790164, 13294691744, 13187976923, 13080728603, 12973015155, 12864655236,
  12755658452, 12646004518, 12535687929, 12424718465, 12313075032, 12200751829, 12087837968, 11974232248, 11859928482, 11744920387,
  11629201518, 11512765312, 11395605084, 11277731123, 11159119259, 11039762362, 10919653107, 10798802039, 10677183470, 10554789600,
  10431631128, 10307681106, 10182988716, 10057507089, 9931207958, 9804082307, 9676120846, 9547314066, 9417673065, 9287166919,
  9155785333, 9023517752, 8890353282, 8756303219, 8621333533, 8485432352, 8348587470, 8210820612, 8072102610, 7932368061,
  7791657495, 7649944417, 7507191691, 7363425154, 7218584622, 7072705494, 6925713348, 6777629358, 6628424703, 6478078530,
  6326574897, 6173889496, 6019996813, 5864877914, 5708509123, 5550865897, 5391924465, 5231652468, 5070045815, 4907049120,
  4742630492, 4576756307, 4409390759, 4240495576, 4070030893, 3897953062, 3724216554, 3548771919, 3371577584, 3192561545,
  3011661846, 2828811279, 2643936118, 2456955437, 2267780535, 2076312526, 1882445458, 1686047759, 1486977868, 1285072914,
  1080142288, 871962038, 660258354, 444695876, 224846976, 0]

private def c170_out : List Nat :=
[0, 165606180, 330609881, 495011065, 658809693, 822005724, 984599115, 1146589822, 1307977798, 1468762994,
  1628945360, 1788524842, 1947501385, 2105874931, 2263645420, 2420812788, 2577376968, 2733337892, 2888695487, 3043449677,
  3197600383, 3351147522, 3504091007, 3656430748, 3808166649, 3959298611, 4109826530, 4259750297, 4409069798, 4557784914,
  4705895520, 4853401485, 5000302671, 5146598935, 5292290125, 5437376083, 5581856642, 5725731627, 5869000854, 6011664147,
  6153721341, 6295172283, 6436016830, 6576254850, 6715886220, 6854910823, 6993328553, 7131139311, 7268343006, 7404939556,
  7540928886, 7676310928, 7811085622, 7945252916, 8078812764, 8211765128, 8344109975, 8475847281, 8606977027, 8737499201,
  8867413796, 8996720813, 9125420257, 9253512139, 9380996479, 9507873300, 9634142631, 9759804507, 9884858966, 10009306053,
  10133145816, 10256378309, 10379003589, 10501021718, 10622432763, 10743236793, 10863433882, 10983024109, 11102007554, 11220384303,
  11338154444, 11455318070, 11571875275, 11687826157, 11803170816, 11917909358, 12032041888, 12145568515, 12258489349, 12370804503,
  12482514092, 12593618232, 12704117042, 12814010642, 12923299154, 13031982700, 13140061404, 13247535392, 13354404789, 13460669723,
  13566330321, 13671386711, 13775839022, 13879687382, 13982931920, 14085572765, 14187610045, 14289043888, 14389874422, 14490101775,
  14589726073, 14688747442, 14787166006, 14884981889, 14982195212, 15078806097, 15174814662, 15270221025, 15365025302, 15459227608,
  15552828064, 15645826787, 15738223890, 15830019485, 15921213680, 16011806579, 16101798283, 16191188890, 16279978495, 16368167190,
  16455755063, 16542742196, 16629128668, 16714914551, 16800099914, 16884684820, 16968669327, 17052053487, 17134837346, 17217020945,
  17298604318, 17379587494, 17459970494, 17539753334, 17618936024, 17697518567, 17775500959, 17852883189, 17929665236, 18005847072,
  18081428661, 18156409958, 18230790910, 18304571454, 18377751517, 18450331018, 18522309865, 18593687956, 18664465178, 18734641410,
  18804216518, 18873190356, 18941562767, 19009333582, 19076502618, 19143069681, 19209034562, 19274397041, 19339156881, 19403313831,
  19466867626, 19529817986, 19592164613, 19653907194, 19715045399, 19775578879, 19835507268, 19894830181, 19953547213, 20011657939,
  20069161914, 20126058671, 20182347720, 20238028547, 20293100615, 20347563360, 20401416191, 20454658491, 20507289613, 20559308880,
  20610715583, 20661508979, 20711688291, 20761252705, 20810201366, 20858533380, 20906247806, 20953343658, 20999819900, 21045675441,
  21090909133, 21135519764, 21179506053, 21222866644, 21265600096, 21307704873, 21349179331, 21390021693, 21430233397, 21469815861,
  21508770847, 21547100267, 21584805466, 21621887771, 21658348464, 21694188836, 21729410158, 21764013683, 21798000645, 21831372234,
  21864129647, 21896274062, 21927806640, 21958728522, 21989040805, 22018744539, 22047840811, 22076330742, 22104215325, 22131495509,
  22158172332, 22184246788, 22209719878, 22234592726, 22258866238, 22282541273, 22305618700, 22328099426, 22349984281, 22371274076,
  22391969603, 22412071634, 22431580922, 22450498231, 22468824305, 22486559838, 22503705505, 22520261991, 22536229962, 22551610127,
  22566403112, 22580609427, 22594229625, 22607264241, 22619714339, 22631579951, 22642861582, 22653559715, 22663674814, 22673207321,
  22682157657, 22690526222, 22698313394, 22705519496, 22712144863, 22718189809, 22723654626, 22728539583, 22732844928, 22736570849,
  22739717549, 22742285207, 22744273980, 22745684001, 22746515342, 22746768089, 22746442305, 22745538028, 22744055272, 22741994026,
  22739354254, 22736135895, 22732338822, 22727962923, 22723008061, 22717474070, 22711360760, 22704667912, 22697395798, 22689545088,
  22681115384, 22672106345, 22662517513, 22652348401, 22641598582, 22630267507, 22618354597, 22605859800, 22592782469, 22579121924,
  22564877453, 22550048310, 22534633715, 22518632852, 22502044972, 22484869187, 22467104572, 22448750166, 22429805075, 22410268258,
  22390138636, 22369415198, 22348096781, 22326182518, 22303671271, 22280561743, 22256852591, 22232542427, 22207629813, 22182113386,
  22155991608, 22129262891, 22101925593, 22073978018, 22045418547, 22016245370, 21986456617, 21956050358, 21925024802, 21893377998,
  21861107619, 21828211593, 21794687703, 21760533526, 21725746807, 21690324949, 21654265578, 21617565897, 21580223251, 21542234829,
  21503597715, 21464308916, 21424365315, 21383763661, 21342500612, 21300572707, 21257976360, 21214707866, 21170763352, 21126138944,
  21080830464, 21034833573, 20988143757, 20940756320, 20892666368, 20843868800, 20794358290, 20744129275, 20693175934, 20641492235,
  20589071758, 20535907757, 20481993130, 20427320383, 20371881590, 20315668350, 20258671730, 20200882226, 20142289616, 20082882905,
  20022650205, 19961578577, 19899653840, 19836860287, 19773180329, 19708593966, 19643077130, 19577172493, 19510878315, 19444254435,
  19377328099, 19310004885, 19242282991, 19174156329, 19105627323, 19036694114, 18967354821, 18897607545, 18827445977, 18756872569,
  18685885361, 18614482370, 18542661595, 18470416491, 18397740428, 18324640448, 18251123678, 18177169507, 18102771076, 18027944932,
  17952684184, 17876991370, 17800888181, 17724338841, 17647336206, 17569882768, 17491985954, 17413633559, 17334823153, 17255552268,
  17175818426, 17095619107, 17014956865, 16933829152, 16852228214, 16770151395, 16687601283, 16604575189, 16521081034, 16437105435,
  16352629406, 16267660885, 16182196989, 16096328410, 16009880845, 15922934578, 15835486593, 15747533835, 15659073205, 15570101562,
  15480615721, 15390612453, 15300082579, 15209028684, 15117447396, 15025335294, 14932688907, 14839504713, 14745772945, 14651496172,
  14556670709, 14461292827, 14365358714, 14268858043, 14171793370, 14074160727, 13975956053, 13877175236, 13777814097, 13677868387,
  13577333786, 13476198974, 13374466421, 13272131583, 13169189836, 13065636475, 12961466713, 12856763451, 12751595062, 12645780201,
  12539328476, 12432219601, 12324448070, 12216023664, 12106925289, 11997147145, 11886778342, 11775717681, 11663958974, 11551495938,
  11438322128, 11324430981, 11209815811, 11094486909, 10978420104, 10861608265, 10744044068, 10625738059, 10506664549, 10386815738,
  10266202324, 10144797360, 10022650029, 9899713460, 9775959388, 9651378795, 9525962392, 9399700671, 9272604729, 9144643642,
  9015807115, 8886084593, 8755465181, 8623960176, 8491535548, 8358179425, 8223879602, 8088657803, 7952484859, 7815295369,
  7677129861, 7537961842, 7397754175, 7256532697, 7114237223, 6970903153, 6826456066, 6680917134, 6534257538, 6386456423,
  6237497848, 6087357505, 5936009881, 5783436040, 5629612307, 5474514139, 5318117766, 5160390827, 5001329233, 4840877596,
  4679004027, 4515674900, 4350854411, 4184504286, 4016584661, 3847051888, 3675860439, 3502960863, 3328311587, 3151840607,
  2973485967, 2793180459, 2610850357, 2426414735, 2239784892, 2050861941, 1859539931, 1665687291, 1469162458, 1269802562,
  1067416995, 861781803, 652623178, 439605759, 222301918, 0]

private def c171_out : List Nat :=
[0, 164165126, 327733577, 490705329, 653080356, 814858629, 976040119, 1136624793, 1296612616, 1456003552,
  1614797560, 1772994598, 1930594621, 2087597581, 2244003427, 2399812105, 2555023557, 2709637722, 2863654535, 3017073928,
  3169895828, 3322120158, 3473746838, 3624775782, 3775206900, 3925040096, 4074275270, 4222912316, 4370951123, 4518391572,
  4665233539, 4811476893, 4957121496, 5102167202, 5246613858, 5390461300, 5533709356, 5676357864, 5818406670, 5959855631,
  6100704616, 6240953502, 6380602176, 6519650531, 6658098470, 6795945902, 6933192744, 7069838922, 7205884367, 7341329020,
  7476172826, 7610415740, 7744057722, 7877098738, 8009538762, 8141377773, 8272615757, 8403252706, 8533288617, 8662723493,
  8791557343, 8919790181, 9047422028, 9174452910, 9300882858, 9426711907, 9551940097, 9676567474, 9800594086, 9924019987,
  10046845235, 10169069891, 10290694021, 10411717693, 10532140981, 10651963961, 10771186713, 10889809320, 11007831869, 11125254449,
  11242077152, 11358300073, 11473923309, 11588946962, 11703371135, 11817195932, 11930421460, 12043047827, 12155075143, 12266503520,
  12377333073, 12487563916, 12597196165, 12706229938, 12814665354, 12922502532, 13029741592, 13136382655, 13242425842, 13347871275,
  13452719076, 13556969366, 13660622268, 13763677903, 13866136393, 13967997859, 14069262420, 14169930197, 14270001308, 14369475871,
  14468354003, 14566635819, 14664321434, 14761410959, 14857904505, 14953802181, 15049104093, 15143810350, 15237921062, 15331436337,
  15424356281, 15516680995, 15608410578, 15699545125, 15790084727, 15880029472, 15969379447, 16058134734, 16146295410, 16233861549,
  16320833219, 16407210484, 16492993401, 16578182024, 16662776401, 16746776574, 16830182579, 16912994447, 16995212202, 17076835862,
  17157865439, 17238300939, 17318142361, 17397389698, 17476042936, 17554102053, 17631567019, 17708437796, 17784714337, 17860396588,
  17935484485, 18009977955, 18083876915, 18157181274, 18229890930, 18302005771, 18373525675, 18444450510, 18514780132, 18584514386,
  18653653105, 18722196110, 18790143210, 18857494200, 18924248862, 18990406966, 19055968266, 19120932503, 19185299402, 19249068674,
  19312240012, 19374813095, 19436787584, 19498163122, 19558939334, 19619115827, 19678692188, 19737667985, 19796042764, 19853816051,
  19910987348, 19967556135, 20023521867, 20078883974, 20133641859, 20187794898, 20241342438, 20294283796, 20346618258, 20398345077,
  20449463470, 20499972618, 20549871663, 20599159706, 20647835805, 20695898970, 20743348163, 20790182291, 20836400204, 20882000690,
  20926982469, 20971344185, 21015084399, 21058201578, 21100694082, 21142560140, 21183801157, 21224418521, 21264413601, 21303788109,
  21342543904, 21380682284, 21418204527, 21455111870, 21491405556, 21527086810, 21562156838, 21596616829, 21630467928, 21663711287,
  21696348041, 21728379305, 21759806177, 21790629710, 21820850912, 21850470826, 21879490531, 21907910979, 21935733077, 21962957823,
  21989586168, 22015619074, 22041057622, 22065902680, 22090155067, 22113815613, 22136885186, 22159364577, 22181254560, 22202555889,
  22223269299, 22243395505, 22262935235, 22281889196, 22300258047, 22318042426, 22335242983, 22351860349, 22367895197, 22383348119,
  22398219591, 22412510133, 22426220245, 22439350956, 22451902267, 22463874651, 22475268559, 22486084422, 22496322650, 22505983633,
  22515067740, 22523575319, 22531506661, 22538862072, 22545641835, 22551846213, 22557475446, 22562529752, 22567009292, 22570914239,
  22574244745, 22577000939, 22579182926, 22580790752, 22581824475, 22582284132, 22582169734, 22581481269, 22580218701, 22578381968,
  22575970984, 22572985598, 22569425673, 22565291046, 22560581530, 22555296909, 22549436942, 22543001874, 22535992348, 22528407943,
  22520248296, 22511512928, 22502201331, 22492313057, 22481847536, 22470804170, 22459182883, 22446983009, 22434203849, 22420844672,
  22406904714, 22392383176, 22377279224, 22361592091, 22345320872, 22328464626, 22311022375, 22292993207, 22274376066, 22255169857,
  22235373553, 22214985976, 22194006242, 22172433199, 22150265536, 22127501897, 22104140879, 22080181032, 22055620980, 22030459173,
  22004694011, 21978323841, 21951346956, 21923761725, 21895566328, 21866758886, 21837337459, 21807300246, 21776645286, 21745370247,
  21713473047, 21680951462, 21647803064, 21614025589, 21579616436, 21544573225, 21508893155, 21472573565, 21435611642, 21398004466,
  21359749042, 21320842250, 21281280839, 21241061466, 21200180670, 21158634866, 21116420351, 21073533255, 21029969705, 20985725529,
  20940796391, 20895177786, 20848865023, 20801853217, 20754137278, 20705711889, 20656571500, 20606710303, 20556122281, 20504801031,
  20452739825, 20399931582, 20346368831, 20292043671, 20236947730, 20181072104, 20124407324, 20066943205, 20008668796, 19949572255,
  19889640696, 19828859999, 19767214524, 19704686763, 19641256809, 19576900709, 19512158539, 19447028568, 19381509056, 19315659842,
  19249508172, 19182959625, 19116012397, 19048660401, 18980906061, 18912747518, 18844182892, 18775210282, 18705823381, 18636024640,
  18565812098, 18495183774, 18424137666, 18352667228, 18280765831, 18208440517, 18135698413, 18062518908, 17988895143, 17914843665,
  17840357583, 17765439436, 17690110913, 17614336239, 17538108270, 17461429498, 17384307350, 17306729621, 17228693881, 17150197662,
  17071238486, 16991813833, 16911926258, 16831573211, 16750746939, 16669444786, 16587669340, 16505417912, 16422698423, 16339497490,
  16255796127, 16171602272, 16086913042, 16001819130, 15916146232, 15829974631, 15743301312, 15656123220, 15568437256, 15480240279,
  15391529104, 15302300502, 15212545294, 15122266065, 15031459443, 14940122007, 14848250287, 14755840759, 14662883657, 14569381551,
  14475330755, 14380727540, 14285568093, 14189842089, 14093552083, 13996694106, 13899264098, 13801257947, 13702671474, 13603500430,
  13503740495, 13403380350, 13302422463, 13200862291, 13098695210, 12995916515, 12892521419, 12788592823, 12684199100, 12579158906,
  12473481847, 12367147638, 12260150773, 12152501034, 12044177325, 11935173847, 11825579710, 11715293715, 11604309674, 11492621304,
  11380222160, 11267105679, 11153265176, 11038710940, 10923418801, 10807381628, 10690592097, 10573060754, 10454761910, 10335687765,
  10215849018, 10095218721, 9973846056, 9851684154, 9728704748, 9604898821, 9480257084, 9354770029, 9228448753, 9101262332,
  8973200471, 8844252615, 8714407870, 8583677531, 8452027570, 8319446114, 8185920957, 8051473824, 7916075546, 7779660722,
  7642269880, 7503876527, 7364443526, 7223996714, 7082475907, 6939916504, 6796244083, 6651479818, 6505594888, 6358568440,
  6210384531, 6061018854, 5910445896, 5758646721, 5605597654, 5451274153, 5295652446, 5138700173, 4980413245, 4820736275,
  4659637372, 4497082912, 4333037089, 4167461631, 4000316672, 3831558565, 3661141782, 3489016872, 3315142262, 3139445948,
  2961865974, 2782335132, 2600779696, 2417118740, 2231263563, 2043115278, 1852567935, 1659489961, 1463739794, 1265154565,
  1063543664, 858683139, 650299180, 438056427, 221527252, 0]

private def c172_m0 : List Nat :=
[0, 162561679, 324532562, 485912634, 646701880, 806900280, 966507813, 1125524454, 1283950176, 1441784949,
  1599028739, 1755681509, 1911743219, 2067213826, 2222093281, 2376381533, 2530078527, 2683184203, 2835698496, 2987621338,
  3138952655, 3289692368, 3439840393, 3589396640, 3738361014, 3886733414, 4034513731, 4181701850, 4328297650, 4474301000,
  4619711763, 4764529792, 4908754932, 5052387035, 5195425963, 5337871585, 5479723781, 5620982439, 5761647459, 5901718749,
  6041196224, 6180079808, 6318369430, 6456065028, 6593166546, 6729673936, 6865587156, 7000906170, 7135630950, 7269761473,
  7403297723, 7536239690, 7668587369, 7800340762, 7931499876, 8062064723, 8192035320, 8321411690, 8450193861, 8578381866,
  8705975744, 8832975538, 8959381296, 9085193070, 9210410917, 9335034897, 9459065074, 9582501517, 9705344297, 9827593489,
  9949249173, 10070311430, 10190780346, 10310656009, 10429938511, 10548627945, 10666724409, 10784228004, 10901138831, 11017456994,
  11133182600, 11248315760, 11362856584, 11476805185, 11590161677, 11702926176, 11815098799, 11926679665, 12037668894, 12148066607,
  12257872926, 12367087974, 12475711874, 12583744750, 12691186726, 12798037928, 12904298480, 13009968508, 13115048136, 13219537489,
  13323436692, 13426745868, 13529465141, 13631594633, 13733134466, 13834084761, 13934445638, 14034217215, 14133399610, 14231992938,
  14329997312, 14427412845, 14524239647, 14620477826, 14716127487, 14811188737, 14905661686, 14999546440, 15092843102, 15185551772,
  15277672546, 15369205517, 15460150774, 15550508401, 15640278482, 15729461096, 15818056318, 15906064217, 15993484858, 16080318300,
  16166564597, 16252223799, 16337295949, 16421781086, 16505679240, 16588990438, 16671714700, 16753852039, 16835402462, 16916365968,
  16996742553, 17076532204, 17155734902, 17234350619, 17312379319, 17389820959, 17466675487, 17542942841, 17618622953, 17693715743,
  17768221123, 17842138995, 17915469252, 17988211775, 18060366436, 18131933097, 18202911608, 18273301807, 18343103521, 18412316565,
  18480940741, 18548975839, 18616421634, 18683277889, 18749544353, 18815220760, 18880306829, 18944802264, 19008706753, 19072019968,
  19134741564, 19196871178, 19258408430, 19319352920, 19379704230, 19439461921, 19498625535, 19557194591, 19615168587, 19672546997,
  19729329271, 19785514835, 19841103086, 19896093396, 19950485108, 20004277534, 20057469957, 20110061625, 20162051752, 20213439517,
  20264224058, 20314404474, 20363979820, 20412949105, 20461311289, 20509065279, 20556209925, 20602744015, 20648666269, 20693975333,
  20738669771, 20782748053, 20826208543, 20869049476, 20911272219, 20952878122, 20993868516, 21034244716, 21074008375, 21113161296,
  21151704723, 21189639881, 21226967953, 21263690130, 21299807584, 21335321470, 21370232925, 21404543043, 21438252926, 21471363658,
  21503876305, 21535791915, 21567111492, 21597835996, 21627966422, 21657503801, 21686449037, 21714802991, 21742566613, 21769740809,
  21796326494, 21822324703, 21847736259, 21872561936, 21896802520, 21920458834, 21943531627, 21966021629, 21987929550, 22009256084,
  22030001904, 22050167695, 22069754123, 22088761805, 22107191339, 22125043335, 22142318383, 22159017117, 22175140087, 22190687732,
  22205660534, 22220058954, 22233883979, 22247135577, 22259814182, 22271920208, 22283454050, 22294416082, 22304806657, 22314626108,
  22323874747, 22332552831, 22340660630, 22348198394, 22355166352, 22361564709, 22367393651, 22372653304, 22377343810, 22381465287,
  22385017832, 22388001519, 22390416362, 22392262388, 22393539602, 22394247986, 22394387497, 22393958069, 22392959611, 22391392007,
  22389255077, 22386548655, 22383272551, 22379426548, 22375010404, 22370023850, 22364467100, 22358340766, 22351644400, 22344377614,
  22336539903, 22328130734, 22319149634, 22309596010, 22299469238, 22288769216, 22277495255, 22265646633, 22253222596, 22240222357,
  22226645096, 22212489958, 22197756153, 22182442756, 22166548804, 22150073299, 22133015309, 22115373758, 22097147532, 22078335584,
  22058936718, 22038950030, 22018374349, 21997208346, 21975450648, 21953099836, 21930154444, 21906613078, 21882474173, 21857736114,
  21832397233, 21806455809, 21779910196, 21752758560, 21724999008, 21696629589, 21667648488, 21638053731, 21607842976, 21577014130,
  21545564958, 21513493022, 21480796048, 21447471427, 21413516769, 21378929265, 21343706248, 21307844896, 21271342285, 21234195413,
  21196401155, 21157956255, 21118857368, 21079101029, 21038683650, 20997601528, 20955850791, 20913427567, 20870327684, 20826546809,
  20782080439, 20736923888, 20691072276, 20644520519, 20597263309, 20549295104, 20500610106, 20451202311, 20401065329, 20350192448,
  20298576605, 20246210348, 20193085799, 20139194609, 20084527903, 20029076242, 19972829477, 19915776695, 19857906099, 19799204852,
  19739658891, 19679252641, 19617968670, 19555787159, 19492684269, 19429197014, 19365323689, 19301062563, 19236411896, 19171431527,
  19106148702, 19040469000, 18974390618, 18907907467, 18841021972, 18773732274, 18706036493, 18637932728, 18569414672, 18500484776,
  18431141079, 18361381600, 18291204337, 18220602744, 18149570192, 18078113723, 18006240464, 17933929804, 17861174884, 17787992251,
  17714375014, 17640325712, 17565866035, 17490960206, 17415601082, 17339791155, 17263537852, 17186828968, 17109662074, 17032034700,
  16953944369, 16875388561, 16796369831, 16716885630, 16636928204, 16556494897, 16475588296, 16394205714, 16312355070, 16230022983,
  16147190465, 16063865456, 15980045071, 15895820004, 15811015951, 15725713195, 15639908722, 15553599475, 15466782356, 15379454225,
  15291611896, 15203252139, 15114365777, 15024955393, 14935017616, 14844549025, 14753546150, 14662005467, 14569917211, 14477283950,
  14384101999, 14290367629, 14196077027, 14101219868, 14005798707, 13909809575, 13813248413, 13716111108, 13618393480, 13520091281,
  13421200191, 13321708891, 13221619849, 13120928522, 13019630286, 12917720436, 12815194185, 12712134435, 12608609557, 12504438208,
  12399629994, 12294164631, 12188036612, 12081255718, 11973800855, 11865666223, 11756940932, 11647523782, 11537408587, 11426589062,
  11315058763, 11202811127, 11089839469, 10976154078, 10861730784, 10746562457, 10630641772, 10513979274, 10396549275, 10278343975,
  10159374073, 10039612621, 9919108801, 9797815744, 9675705183, 9552768102, 9428995211, 9304377001, 9178924570, 9052606994,
  8925413978, 8797334967, 8668359067, 8538497574, 8407716458, 8276003847, 8143347536, 8009769248, 7875239816, 7739693838,
  7603171842, 7465647334, 7327083178, 7187505211, 7046853249, 6905162691, 6762359115, 6618463695, 6473447610, 6327290007,
  6179974944, 6031478113, 5881774000, 5730843671, 5578663450, 5425208794, 5270455932, 5114372505, 4956954423, 4798146298,
  4637916240, 4476230625, 4313053647, 4148347034, 3982070921, 3814181660, 3644633722, 3473377657, 3300371892, 3125544423,
  2948833294, 2770171297, 2589484706, 2406692595, 2221706263, 2034426824, 1844748326, 1652539197, 1457657876, 1259941492,
  1059199437, 855207757, 647692643, 436318736, 220658406, 0]

private def c172_out : List Nat :=
[0, 162560084, 324529377, 485907867, 646695536, 806892366, 966498336, 1125513420, 1283937592, 1441770821,
  1599013074, 1755664314, 1911724501, 2067193591, 2222071536, 2376358285, 2530053783, 2683157969, 2835670780, 2987592146,
  3138921994, 3289660245, 3439806815, 3589361615, 3738324549, 3886695515, 4034474406, 4181661106, 4328255494, 4474257439,
  4619666804, 4764483443, 4908707199, 5052337926, 5195375485, 5337819746, 5479670588, 5620927899, 5761591580, 5901661538,
  6041137689, 6180019956, 6318308269, 6456002565, 6593102789, 6729608892, 6865520832, 7000838574, 7135562090, 7269691356,
  7403226357, 7536167083, 7668513529, 7800265696, 7931423591, 8061987227, 8191956621, 8321331796, 8450112779, 8578299604,
  8705892310, 8832890940, 8959295542, 9085106167, 9210322873, 9334945719, 9458974771, 9582410096, 9705251766, 9827499856,
  9949154445, 10070215616, 10190683453, 10310558045, 10429839484, 10548527863, 10666623280, 10784125835, 10901035630, 11017352769,
  11133077359, 11248209511, 11362749335, 11476696944, 11590052452, 11702815975, 11814987630, 11926567536, 12037555813, 12147952582,
  12257757964, 12366972083, 12475595062, 12583627025, 12691068096, 12797918401, 12904178064, 13009847210, 13114925964, 13219414451,
  13323312796, 13426621122, 13529339553, 13631468211, 13733007218, 13833956695, 13934316762, 14034087537, 14133269137, 14231861678,
  14329865274, 14427280036, 14524106075, 14620343499, 14715992413, 14811052924, 14905525142, 14999409172, 15092705118, 15185413080,
  15277533154, 15369065433, 15460010005, 15550366956, 15640136368, 15729318321, 15817912890, 15905920144, 15993340147, 16080172959,
  16166418634, 16252077222, 16337148766, 16421633304, 16505530867, 16588841482, 16671565168, 16753701939, 16835251801, 16916214755,
  16996590795, 17076379909, 17155582077, 17234197272, 17312225458, 17389666591, 17466520619, 17542787482, 17618467110, 17693559424,
  17768064335, 17841981746, 17915311549, 17988053626, 18060207849, 18131774079, 18202752166, 18273141949, 18342943255, 18412155898,
  18480779681, 18548814392, 18616259808, 18683115692, 18749381792, 18815057842, 18880143562, 18944638655, 19008542809, 19071855697,
  19134576973, 19196706275, 19258243222, 19319187414, 19379538433, 19439295841, 19498459179, 19557027966, 19615001701, 19672379857,
  19729161884, 19785347208, 19840935226, 19895925310, 19950316803, 20004109018, 20057301236, 20109892707, 20161882644, 20213270226,
  20264054591, 20314234838, 20363810022, 20412779152, 20461141189, 20508895038, 20556039550, 20602573513, 20648495647, 20693804598,
  20738498930, 20782577112, 20826037509, 20868878356, 20911101020, 20952706851, 20993697180, 21034073321, 21073836928, 21112989804,
  21151533192, 21189468317, 21226796363, 21263518520, 21299635961, 21335149840, 21370061295, 21404371420, 21438081316, 21471192067,
  21503704739, 21535620380, 21566939994, 21597664541, 21627795016, 21657332450, 21686277748, 21714631769, 21742395465, 21769569740,
  21796155510, 21822153810, 21847565462, 21872391241, 21896631933, 21920288361, 21943361274, 21965851401, 21987759453, 22009086123,
  22029832085, 22049998023, 22069584604, 22088592444, 22107022142, 22124874307, 22142149530, 22158848443, 22174971598, 22190519433,
  22205492430, 22219891051, 22233716282, 22246968091, 22259646912, 22271753159, 22283287227, 22294249489, 22304640299, 22314459990,
  22323708874, 22332387208, 22340495263, 22348033288, 22355001511, 22361400138, 22367229354, 22372489286, 22377180076, 22381301842,
  22384854681, 22387838666, 22390253811, 22392100144, 22393377670, 22394086370, 22394226202, 22393797099, 22392798970, 22391231700,
  22389095108, 22386389029, 22383113272, 22379267620, 22374851831, 22369865637, 22364309251, 22358183285, 22351487291, 22344220881,
  22336383551, 22327974767, 22318994056, 22309440825, 22299314450, 22288614829, 22277341273, 22265493060, 22253069436, 22240069614,
  22226492774, 22212338061, 22197604685, 22182291720, 22166398204, 22149923139, 22132865592, 22115224488, 22096998713, 22078187220,
  22058788812, 22038802586, 22018227370, 21997061836, 21975304611, 21952954275, 21930009363, 21906468480, 21882330062, 21857592493,
  21832254106, 21806313179, 21779768066, 21752616934, 21724857890, 21696488982, 21667508395, 21637914156, 21607703922, 21576875600,
  21545426956, 21513355551, 21480659111, 21447335027, 21413380909, 21378793949, 21343571478, 21307710676, 21271208618, 21234062302,
  21196268603, 21157824266, 21118725944, 21078970173, 21038553366, 20997471818, 20955721658, 20913299014, 20870199714, 20826419425,
  20781953644, 20736797685, 20690946668, 20644395509, 20597138899, 20549171297, 20500486906, 20451079720, 20400943350, 20350071084,
  20298455858, 20246090221, 20192966294, 20139075729, 20084409651, 20028958621, 19972712489, 19915660343, 19857790385, 19799089779,
  19739544461, 19679138858, 19617855536, 19555674677, 19492572440, 19429085839, 19365213168, 19300952696, 19236302683, 19171322968,
  19106040797, 19040361749, 18974284021, 18907801524, 18840916683, 18773627639, 18705932512, 18637829401, 18569311999, 18500382757,
  18431039714, 18361280889, 18291104280, 18220503341, 18149471443, 18078015628, 18006143023, 17933833017, 17861078751, 17787896772,
  17714280189, 17640231541, 17565772518, 17490867343, 17415508873, 17339699600, 17263446951, 17186738721, 17109572481, 17031945761,
  16953856084, 16875300930, 16796282854, 16716799306, 16636842534, 16556409881, 16475503934, 16394122006, 16312272016, 16229940583,
  16147108719, 16063784364, 15979964633, 15895740220, 15810936821, 15725634719, 15639830900, 15553522307, 15466705842, 15379378364,
  15291536689, 15203177586, 15114291878, 15024882148, 14934945025, 14844477088, 14753474867, 14661934838, 14569847236, 14477214629,
  14384033332, 14290299616, 14196009668, 14101153163, 14005732656, 13909744178, 13813183670, 13716047019, 13618330045, 13520028500,
  13421138064, 13321647418, 13221559030, 13120868357, 13019570775, 12917661579, 12815135982, 12712076886, 12608552662, 12504381967,
  12399574407, 12294109698, 12187982333, 12081202093, 11973747884, 11865613906, 11756889269, 11647472773, 11537358231, 11426539360,
  11315009715, 11202762733, 11089791729, 10976106992, 10861684352, 10746516679, 10630596648, 10513934804, 10396505459, 10278300813,
  10159331565, 10039570767, 9919067601, 9797775198, 9675665291, 9552728864, 9428956627, 9304339071, 9178887294, 9052570372,
  8925378010, 8797299653, 8668324407, 8538463568, 8407683106, 8275971149, 8143315492, 8009737858, 7875209080, 7739663755,
  7603142413, 7465618559, 7327055057, 7187477744, 7046826436, 6905136532, 6762333610, 6618438844, 6473423413, 6327266464,
  6179952055, 6031455878, 5881752419, 5730822744, 5578643177, 5425189175, 5270436967, 5114354194, 4956936766, 4798129295,
  4637899891, 4476214930, 4313038606, 4148332647, 3982057188, 3814168581, 3644621297, 3473365886, 3300360775, 3125533960,
  2948823485, 2770162142, 2589476205, 2406684748, 2221699070, 2034420285, 1844742441, 1652533966, 1457653299, 1259937569,
  1059196168, 855205142, 647690682, 436317428, 220657752, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 545 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 415 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 96980652 97732440 1000000 tailC_130_1024 415 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 271787921032 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    271787921032 * 751788 ^ 80 ≤ 34 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 34 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 545, (runPrimalTours 545 130 1024 80 (gsInitList180 545)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 545) (b := 130) (epsP := 1024) (s_sub_b := 415) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 96980652) (bp := 97732440) (p := 751788) (q := 1000000)
    (D := 1000000000) (A := 271787921032) (B := 34) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 545 169 44000 4 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 376) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 545 170 44000 3 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 375) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 545 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 374) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 545 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 373) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 545 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 373) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 545 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 545 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 545 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 545 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 545 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 545 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 545 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 545 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 162560070 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 545 W14_D_FIN W14_EPS_172 (runCone 545 w14OuterCone c172_out) = 162560070 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 162560070 D24 (1270615 * 1270615) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 545 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 545 545 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 545 545 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 545, (gsSchedUQ24_180 545 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 545 w14OuterStages = (runPrimalTours 545 172 W14_EPS_172 23 (runPrimalTours 545 171 W14_EPS_172 2 (runPrimalTours 545 170 W14_EPS_172 3 (runPrimalTours 545 169 W14_EPS_172 4 (runPrimalTours 545 130 W14_EPS_PRE 80 (gsInitList180 545)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 545 w14OuterStages = (runPrimalTours 545 172 44000 23 (runPrimalTours 545 171 44000 2 (runPrimalTours 545 170 44000 3 (runPrimalTours 545 169 44000 4 (runPrimalTours 545 130 1024 80 (gsInitList180 545)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 545, (runPrimalTours 545 169 44000 4 (runPrimalTours 545 130 1024 80 (gsInitList180 545))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h_stage0_le r hr
  have h2 : ∀ r ≤ 545, (runPrimalTours 545 170 44000 3 (runPrimalTours 545 169 44000 4 (runPrimalTours 545 130 1024 80 (gsInitList180 545)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  have h3 : ∀ r ≤ 545, (runPrimalTours 545 171 44000 2 (runPrimalTours 545 170 44000 3 (runPrimalTours 545 169 44000 4 (runPrimalTours 545 130 1024 80 (gsInitList180 545))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 545 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 545) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 545) (le_refl 545)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 545) (le_refl 545)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 162560070 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 545 W14_D_FIN W14_EPS_172
            (runCone 545 w14OuterCone (gsSchedUQ24_180 545 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 545 W14_D_FIN W14_EPS_172 (runCone 545 w14OuterCone c172_out) := hmono_n
      _ = 162560070 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((162560070 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1270615 * 1270615 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
