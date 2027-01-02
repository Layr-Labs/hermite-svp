import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 962` Hermite Multiplier (`gamma = 50954363 / 10000 = 5095.436300`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x20 -> 171x7` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `286424006` (`gamma_exact = 5095.436256 <= 5095.436300`).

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
def W14_GAMMA_NUM : Nat := 50954363
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 20 W14_EPS_172
  , .primal 171 7 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨685, 172, W14_EPS_172⟩
  , ⟨514, 172, W14_EPS_172⟩
  , ⟨343, 172, W14_EPS_172⟩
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
[0, 2427378368, 4849704960, 7266979776, 9679202816, 12086374080, 14488493568, 16885561280, 19277577216, 21664541376,
  24046453760, 26423314368, 28795123200, 31161880256, 33523585536, 35880239040, 38231840768, 40578390720, 42919888896, 45256335296,
  47587729920, 49914072768, 52235363840, 54551603136, 56862790656, 59168926400, 61470010368, 63766042560, 66057022976, 68342951616,
  70623828480, 72899653568, 75170426880, 77436148416, 79696818176, 81952436160, 84203002368, 86448516800, 88688979456, 90924390336,
  93154749440, 95380056768, 97600312320, 99815516096, 102025668096, 104230768320, 106430816768, 108625813440, 110815758336, 113000651456,
  115180492800, 117355282368, 119525020160, 121689706176, 123849340416, 126003922880, 128153453568, 130297932480, 132437359616, 134571734976,
  136701058560, 138825330368, 140944550400, 143058718656, 145167835136, 147271899840, 149370912768, 151464873920, 153553783296, 155637640896,
  157716446720, 159790200768, 161858903040, 163922553536, 165981152256, 168034699200, 170083194368, 172126637760, 174165029376, 176198369216,
  178226657280, 180249893568, 182268078080, 184281210816, 186289291776, 188292320960, 190290298368, 192283224000, 194271097856, 196253919936,
  198231690240, 200204408768, 202172075520, 204134690496, 206092253696, 208044765120, 209992224768, 211934632640, 213871988736, 215804293056,
  217731545600, 219653746368, 221570895360, 223482992576, 225390038016, 227292031680, 229188973568, 231080863680, 232967702016, 234849488576,
  236726223360, 238597906368, 240464537600, 242326117056, 244182644736, 246034120640, 247880544768, 249721917120, 251558237696, 253389506496,
  255215723520, 257036888768, 258853002240, 260664063936, 262470073856, 264271032000, 266066938368, 267857792960, 269643595776, 271424346816,
  273200046080, 274970693568, 276736289280, 278496833216, 280252325376, 282002765760, 283748154368, 285488491200, 287223776256, 288954009536,
  290679191040, 292399320768, 294114398720, 295824424896, 297529399296, 299229321920, 300924192768, 302614011840, 304298779136, 305978494656,
  307653158400, 309322770368, 310987330560, 312646838976, 314301295616, 315950700480, 317595053568, 319234354880, 320868604416, 322497802176,
  324121948160, 325741042368, 327355084800, 328964075456, 330568014336, 332166901440, 333760736768, 335349520320, 336933252096, 338511932096,
  340085560320, 341654136768, 343217661440, 344776134336, 346329555456, 347877924800, 349421242368, 350959508160, 352492722176, 354020884416,
  355543994880, 357062053568, 358575060480, 360083015616, 361585918976, 363083770560, 364576570368, 366064318400, 367547014656, 369024659136,
  370497251840, 371964792768, 373427281920, 374884719296, 376337104896, 377784438720, 379226720768, 380663951040, 382096129536, 383523256256,
  384945331200, 386362354368, 387774325760, 389181245376, 390583113216, 391979929280, 393371693568, 394758406080, 396140066816, 397516675776,
  398888232960, 400254738368, 401616192000, 402972593856, 404323943936, 405670242240, 407011488768, 408347683520, 409678826496, 411004917696,
  412325957120, 413641944768, 414952880640, 416258764736, 417559597056, 418855377600, 420146106368, 421431783360, 422712408576, 423987982016,
  425258503680, 426523973568, 427784391680, 429039758016, 430290072576, 431535335360, 432775546368, 434010705600, 435240813056, 436465868736,
  437685872640, 438900824768, 440110725120, 441315573696, 442515370496, 443710115520, 444899808768, 446084450240, 447264039936, 448438577856,
  449608064000, 450772498368, 451931880960, 453086211776, 454235490816, 455379718080, 456518893568, 457653017280, 458782089216, 459906109376,
  461025077760, 462138994368, 463247859200, 464351672256, 465450433536, 466544143040, 467632800768, 468716406720, 469794960896, 470868463296,
  471936913920, 473000312768, 474058659840, 475111955136, 476160198656, 477203390400, 478241530368, 479274618560, 480302654976, 481325639616,
  482343572480, 483356453568, 484364282880, 485367060416, 486364786176, 487357460160, 488345082368, 489327652800, 490305171456, 491277638336,
  492245053440, 493207416768, 494164728320, 495116988096, 496064196096, 497006352320, 497943456768, 498875509440, 499802510336, 500724459456,
  501641356800, 502553202368, 503459996160, 504361738176, 505258428416, 506150066880, 507036653568, 507918188480, 508794671616, 509666102976,
  510532482560, 511393810368, 512250086400, 513101310656, 513947483136, 514788603840, 515624672768, 516455689920, 517281655296, 518102568896,
  518918430720, 519729240768, 520534999040, 521335705536, 522131360256, 522921963200, 523707514368, 524488013760, 525263461376, 526033857216,
  526799201280, 527559493568, 528314734080, 529064922816, 529810059776, 530550144960, 531285178368, 532015160000, 532740089856, 533459967936,
  534174794240, 534884568768, 535589291520, 536288962496, 536983581696, 537673149120, 538357664768, 539037128640, 539711540736, 540380901056,
  541045209600, 541704466368, 542358671360, 543007824576, 543651926016, 544290975680, 544924973568, 545553919680, 546177814016, 546796656576,
  547410447360, 548019186368, 548622873600, 549221509056, 549815092736, 550403624640, 550987104768, 551565533120, 552138909696, 552707234496,
  553270507520, 553828728768, 554381898240, 554930015936, 555473081856, 556011096000, 556544058368, 557071968960, 557594827776, 558112634816,
  558625390080, 559133093568, 559635745280, 560133345216, 560625893376, 561113389760, 561595834368, 562073227200, 562545568256, 563012857536,
  563475095040, 563932280768, 564384414720, 564831496896, 565273527296, 565710505920, 566142432768, 566569307840, 566991131136, 567407902656,
  567819622400, 568226290368, 568627906560, 569024470976, 569415983616, 569802444480, 570183853568, 570560210880, 570931516416, 571297770176,
  571658972160, 572015122368, 572366220800, 572712267456, 573053262336, 573389205440, 573720096768, 574045936320, 574366724096, 574682460096,
  574993144320, 575298776768, 575599357440, 575894886336, 576185363456, 576470788800, 576751162368, 577026484160, 577296754176, 577561972416,
  577822138880, 578077253568, 578327316480, 578572327616, 578812286976, 579047194560, 579277050368, 579501854400, 579721606656, 579936307136,
  580145955840, 580350552768, 580550097920, 580744591296, 580934032896, 581118422720, 581297760768, 581472047040, 581641281536, 581805464256,
  581964595200, 582118674368, 582267701760, 582411677376, 582550601216, 582684473280, 582813293568, 582937062080, 583055778816, 583169443776,
  583278056960, 583381618368, 583480128000, 583573585856, 583661991936, 583745346240, 583823648768, 583896899520, 583965098496, 584028245696,
  584086341120, 584139384768, 584187376640, 584230316736, 584268205056, 584301041600, 584328826368, 584351559360, 584369240576, 584381870016,
  584389447680, 584391973568, 584389447680, 584381870016, 584369240576, 584351559360, 584328826368, 584301041600, 584268205056, 584230316736,
  584187376640, 584139384768, 584086341120, 584028245696, 583965098496, 583896899520, 583823648768, 583745346240, 583661991936, 583573585856,
  583480128000, 583381618368, 583278056960, 583169443776, 583055778816, 582937062080, 582813293568, 582684473280, 582550601216, 582411677376,
  582267701760, 582118674368, 581964595200, 581805464256, 581641281536, 581472047040, 581297760768, 581118422720, 580934032896, 580744591296,
  580550097920, 580350552768, 580145955840, 579936307136, 579721606656, 579501854400, 579277050368, 579047194560, 578812286976, 578572327616,
  578327316480, 578077253568, 577822138880, 577561972416, 577296754176, 577026484160, 576751162368, 576470788800, 576185363456, 575894886336,
  575599357440, 575298776768, 574993144320, 574682460096, 574366724096, 574045936320, 573720096768, 573389205440, 573053262336, 572712267456,
  572366220800, 572015122368, 571658972160, 571297770176, 570931516416, 570560210880, 570183853568, 569802444480, 569415983616, 569024470976,
  568627906560, 568226290368, 567819622400, 567407902656, 566991131136, 566569307840, 566142432768, 565710505920, 565273527296, 564831496896,
  564384414720, 563932280768, 563475095040, 563012857536, 562545568256, 562073227200, 561595834368, 561113389760, 560625893376, 560133345216,
  559635745280, 559133093568, 558625390080, 558112634816, 557594827776, 557071968960, 556544058368, 556011096000, 555473081856, 554930015936,
  554381898240, 553828728768, 553270507520, 552707234496, 552138909696, 551565533120, 550987104768, 550403624640, 549815092736, 549221509056,
  548622873600, 548019186368, 547410447360, 546796656576, 546177814016, 545553919680, 544924973568, 544290975680, 543651926016, 543007824576,
  542358671360, 541704466368, 541045209600, 540380901056, 539711540736, 539037128640, 538357664768, 537673149120, 536983581696, 536288962496,
  535589291520, 534884568768, 534174794240, 533459967936, 532740089856, 532015160000, 531285178368, 530550144960, 529810059776, 529064922816,
  528314734080, 527559493568, 526799201280, 526033857216, 525263461376, 524488013760, 523707514368, 522921963200, 522131360256, 521335705536,
  520534999040, 519729240768, 518918430720, 518102568896, 517281655296, 516455689920, 515624672768, 514788603840, 513947483136, 513101310656,
  512250086400, 511393810368, 510532482560, 509666102976, 508794671616, 507918188480, 507036653568, 506150066880, 505258428416, 504361738176,
  503459996160, 502553202368, 501641356800, 500724459456, 499802510336, 498875509440, 497943456768, 497006352320, 496064196096, 495116988096,
  494164728320, 493207416768, 492245053440, 491277638336, 490305171456, 489327652800, 488345082368, 487357460160, 486364786176, 485367060416,
  484364282880, 483356453568, 482343572480, 481325639616, 480302654976, 479274618560, 478241530368, 477203390400, 476160198656, 475111955136,
  474058659840, 473000312768, 471936913920, 470868463296, 469794960896, 468716406720, 467632800768, 466544143040, 465450433536, 464351672256,
  463247859200, 462138994368, 461025077760, 459906109376, 458782089216, 457653017280, 456518893568, 455379718080, 454235490816, 453086211776,
  451931880960, 450772498368, 449608064000, 448438577856, 447264039936, 446084450240, 444899808768, 443710115520, 442515370496, 441315573696,
  440110725120, 438900824768, 437685872640, 436465868736, 435240813056, 434010705600, 432775546368, 431535335360, 430290072576, 429039758016,
  427784391680, 426523973568, 425258503680, 423987982016, 422712408576, 421431783360, 420146106368, 418855377600, 417559597056, 416258764736,
  414952880640, 413641944768, 412325957120, 411004917696, 409678826496, 408347683520, 407011488768, 405670242240, 404323943936, 402972593856,
  401616192000, 400254738368, 398888232960, 397516675776, 396140066816, 394758406080, 393371693568, 391979929280, 390583113216, 389181245376,
  387774325760, 386362354368, 384945331200, 383523256256, 382096129536, 380663951040, 379226720768, 377784438720, 376337104896, 374884719296,
  373427281920, 371964792768, 370497251840, 369024659136, 367547014656, 366064318400, 364576570368, 363083770560, 361585918976, 360083015616,
  358575060480, 357062053568, 355543994880, 354020884416, 352492722176, 350959508160, 349421242368, 347877924800, 346329555456, 344776134336,
  343217661440, 341654136768, 340085560320, 338511932096, 336933252096, 335349520320, 333760736768, 332166901440, 330568014336, 328964075456,
  327355084800, 325741042368, 324121948160, 322497802176, 320868604416, 319234354880, 317595053568, 315950700480, 314301295616, 312646838976,
  310987330560, 309322770368, 307653158400, 305978494656, 304298779136, 302614011840, 300924192768, 299229321920, 297529399296, 295824424896,
  294114398720, 292399320768, 290679191040, 288954009536, 287223776256, 285488491200, 283748154368, 282002765760, 280252325376, 278496833216,
  276736289280, 274970693568, 273200046080, 271424346816, 269643595776, 267857792960, 266066938368, 264271032000, 262470073856, 260664063936,
  258853002240, 257036888768, 255215723520, 253389506496, 251558237696, 249721917120, 247880544768, 246034120640, 244182644736, 242326117056,
  240464537600, 238597906368, 236726223360, 234849488576, 232967702016, 231080863680, 229188973568, 227292031680, 225390038016, 223482992576,
  221570895360, 219653746368, 217731545600, 215804293056, 213871988736, 211934632640, 209992224768, 208044765120, 206092253696, 204134690496,
  202172075520, 200204408768, 198231690240, 196253919936, 194271097856, 192283224000, 190290298368, 188292320960, 186289291776, 184281210816,
  182268078080, 180249893568, 178226657280, 176198369216, 174165029376, 172126637760, 170083194368, 168034699200, 165981152256, 163922553536,
  161858903040, 159790200768, 157716446720, 155637640896, 153553783296, 151464873920, 149370912768, 147271899840, 145167835136, 143058718656,
  140944550400, 138825330368, 136701058560, 134571734976, 132437359616, 130297932480, 128153453568, 126003922880, 123849340416, 121689706176,
  119525020160, 117355282368, 115180492800, 113000651456, 110815758336, 108625813440, 106430816768, 104230768320, 102025668096, 99815516096,
  97600312320, 95380056768, 93154749440, 90924390336, 88688979456, 86448516800, 84203002368, 81952436160, 79696818176, 77436148416,
  75170426880, 72899653568, 70623828480, 68342951616, 66057022976, 63766042560, 61470010368, 59168926400, 56862790656, 54551603136,
  52235363840, 49914072768, 47587729920, 45256335296, 42919888896, 40578390720, 38231840768, 35880239040, 33523585536, 31161880256,
  28795123200, 26423314368, 24046453760, 21664541376, 19277577216, 16885561280, 14488493568, 12086374080, 9679202816, 7266979776,
  4849704960, 2427378368, 0]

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

private def sStar130 : List Nat :=
[0, 346315290, 691911075, 1036787355, 1380944131, 1724381402, 2067099168, 2409097429, 2750376185, 3090935436,
  3430775182, 3769895423, 4108296159, 4445977390, 4782939116, 5119181337, 5454704053, 5789507264, 6123590970, 6456955171,
  6789599867, 7121525058, 7452730743, 7783216923, 8112983598, 8442030768, 8770358433, 9097966593, 9424855247, 9751024396,
  10076474040, 10401204179, 10725214812, 11048505940, 11371077563, 11692929680, 12014062292, 12334475399, 12654169000, 12973143096,
  13291397687, 13608932772, 13925748352, 14241844426, 14557220995, 14871878058, 15185815616, 15499033668, 15811532215, 16123311256,
  16434370792, 16744710822, 17054331347, 17363232366, 17671413880, 17978875888, 18285618391, 18591641388, 18896944880, 19201528866,
  19505393347, 19808538322, 20110963792, 20412669757, 20713656216, 21013923170, 21313470619, 21612298562, 21910407000, 22207795933,
  22504465361, 22800415283, 23095645700, 23390156612, 23683948019, 23977019921, 24269372318, 24561005210, 24851918597, 25142112479,
  25431586856, 25720341729, 26008377097, 26295692960, 26582289318, 26868166172, 27153323521, 27437761366, 27721479706, 28004478542,
  28286757873, 28568317700, 28849158023, 29129278841, 29408680155, 29687361965, 29965324271, 30242567072, 30519090369, 30794894162,
  31069978451, 31344343236, 31617988517, 31890914294, 32163120567, 32434607336, 32705374601, 32975422361, 33244750617, 33513359369,
  33781248617, 34048418361, 34314868601, 34580599337, 34845610569, 35109902296, 35373474519, 35636327238, 35898460452, 36159874162,
  36420568367, 36680543068, 36939798264, 37198333956, 37456150143, 37713246825, 37969624002, 38225281674, 38480219841, 38734438503,
  38987937660, 39240717312, 39492777458, 39744118099, 39994739234, 40244640864, 40493822988, 40742285606, 40990028718, 41237052324,
  41483356424, 41728941017, 41973806104, 42217951685, 42461377759, 42704084327, 42946071388, 43187338942, 43427886989, 43667715529,
  43906824562, 44145214088, 44382884107, 44619834619, 44856065623, 45091577120, 45326369109, 45560441591, 45793794566, 46026428033,
  46258341992, 46489536444, 46720011388, 46949766825, 47178802754, 47407119176, 47634716091, 47861593498, 48087751398, 48313189791,
  48537908676, 48761908054, 48985187925, 49207748289, 49429589147, 49650710498, 49871112342, 50090794680, 50309757512, 50528000838,
  50745524658, 50962328972, 51178413781, 51393779085, 51608424884, 51822351178, 52035557968, 52248045253, 52459813034, 52670861312,
  52881190086, 53090799357, 53299689125, 53507859390, 53715310153, 53922041413, 54128053172, 54333345429, 54537918184, 54741771438,
  54944905191, 55147319444, 55349014196, 55549989448, 55750245200, 55949781452, 56148598204, 56346695457, 56544073210, 56740731464,
  56936670218, 57131889473, 57326389229, 57520169486, 57713230244, 57905571503, 58097193263, 58288095524, 58478278285, 58667741547,
  58856485310, 59044509573, 59231814336, 59418399599, 59604265362, 59789411625, 59973838387, 60157545648, 60340533407, 60522801665,
  60704350421, 60885179674, 61065289425, 61244679672, 61423350416, 61601301656, 61778533391, 61955045621, 62130838346, 62305911565,
  62480265277, 62653899482, 62826814179, 62999009368, 63170485048, 63341241219, 63511277880, 63680595031, 63849192671, 64017070799,
  64184229415, 64350668519, 64516388110, 64681388187, 64845668750, 65009229798, 65172071331, 65334193349, 65495595851, 65656278836,
  65816242305, 65975486256, 66134010690, 66291815606, 66448901004, 66605266884, 66760913246, 66915840089, 67070047413, 67223535218,
  67376303505, 67528352273, 67679681522, 67830291252, 67980181464, 68129352158, 68277803334, 68425534992, 68572547133, 68718839757,
  68864412864, 69009266455, 69153400531, 69296815092, 69439510139, 69581485673, 69722741695, 69863278205, 70003095204, 70142192694,
  70280570675, 70418229148, 70555168115, 70691387577, 70826887535, 70961667990, 71095728944, 71229070398, 71361692353, 71493594811,
  71624777773, 71755241241, 71884985216, 72014009700, 72142314694, 72269900200, 72396766220, 72522912755, 72648339806, 72773047375,
  72897035464, 73020304074, 73142853206, 73264682862, 73385793043, 73506183750, 73625854984, 73744806747, 73863039039, 73980551861,
  74097345213, 74213419097, 74328773512, 74443408459, 74557323938, 74670519948, 74782996490, 74894753563, 75005791166, 75116109299,
  75225707960, 75334587149, 75442746864, 75550187104, 75656907867, 75762909152, 75868190957, 75972753279, 76076596117, 76179719468,
  76282123329, 76383807698, 76484772573, 76585017951, 76684543828, 76783350202, 76881437070, 76978804429, 77075452276, 77171380607,
  77266589419, 77361078709, 77454848474, 77547898710, 77640229415, 77731840584, 77822732215, 77912904304, 78002356848, 78091089845,
  78179103291, 78266397183, 78352971518, 78438826293, 78523961506, 78608377154, 78692073235, 78775049746, 78857306685, 78938844051,
  79019661841, 79099760054, 79179138689, 79257797744, 79335737218, 79412957111, 79489457422, 79565238150, 79640299296, 79714640860,
  79788262842, 79861165242, 79933348062, 80004811303, 80075554966, 80145579053, 80214883566, 80283468507, 80351333879, 80418479684,
  80484905926, 80550612608, 80615599734, 80679867308, 80743415334, 80806243816, 80868352759, 80929742168, 80990412049, 81050362407,
  81109593248, 81168104578, 81225896403, 81282968730, 81339321565, 81394954916, 81449868789, 81504063192, 81557538132, 81610293616,
  81662329653, 81713646250, 81764243415, 81814121156, 81863279482, 81911718400, 81959437918, 82006438045, 82052718788, 82098280156,
  82143122156, 82187244796, 82230648084, 82273332027, 82315296632, 82356541906, 82397067856, 82436874488, 82475961807, 82514329819,
  82551978529, 82588907942, 82625118061, 82660608889, 82695380429, 82729432682, 82762765649, 82795379330, 82827273724, 82858448829,
  82888904642, 82918641159, 82947658373, 82975956278, 83003534865, 83030394123, 83056534041, 83081954604, 83106655798, 83130637607,
  83153900013, 83176442997, 83198266540, 83219370621, 83239755220, 83259420315, 83278365884, 83296591905, 83314098356, 83330885214,
  83346952457, 83362300062, 83376928007, 83390836271, 83404024832, 83416493668, 83428242759, 83439272085, 83449581627, 83459171366,
  83468041284, 83476191365, 83483621592, 83490331951, 83496322427, 83501593007, 83506143680, 83509974434, 83513085261, 83515476152,
  83517147100, 83518098099, 83518329145, 83517840234, 83516631365, 83514702538, 83512053754, 83508685015, 83504596326, 83499787692,
  83494259120, 83488010619, 83481042199, 83473353872, 83464945651, 83455817550, 83445969586, 83435401776, 83424114140, 83412106698,
  83399379471, 83385932483, 83371765759, 83356879324, 83341273206, 83324947433, 83307902034, 83290137040, 83271652482, 83252448393,
  83232524807, 83211881758, 83190519281, 83168437412, 83145636189, 83122115648, 83097875828, 83072916768, 83047238506, 83020841082,
  82993724535, 82965888906, 82937334234, 82908060559, 82878067921, 82847356360, 82815925915, 82783776624, 82750908527, 82717321661,
  82683016063, 82647991769, 82612248815, 82575787234, 82538607060, 82500708324, 82462091056, 82422755285, 82382701037, 82341928336,
  82300437205, 82258227664, 82215299731, 82171653421, 82127288746, 82082205715, 82036404334, 81989884606, 81942646530, 81894690101,
  81846015310, 81796622143, 81746510583, 81695680607, 81644132187, 81591865291, 81538879879, 81485175907, 81430753323, 81375612070,
  81319752083, 81263173290, 81205875611, 81147858957, 81089123232, 81029668329, 80969494133, 80908600517, 80846987343, 80784654463,
  80721601716, 80657828927, 80593335907, 80528122452, 80462188342, 80395533339, 80328157222, 80260059789, 80191240856, 80121700254,
  80051437831, 79980453450, 79908746996, 79836318363, 79763167460, 79689294211, 79614698553, 79539380439, 79463339833, 79386576712,
  79309091067, 79230882900, 79151952225, 79072299066, 78991923460, 78910825453, 78829005102, 78746462474, 78663197644, 78579210697,
  78494501727, 78409070836, 78322918134, 78236043739, 78148447775, 78060130374, 77971091674, 77881331820, 77790850962, 77699649257,
  77607726865, 77515083952, 77421720688, 77327637247, 77232833807, 77137310550, 77041067666, 76944105356, 76846423824, 76748023274,
  76648903913, 76549065945, 76448509578, 76347235017, 76245242467, 76142532138, 76039104238, 75934958973, 75830096547, 75724517160,
  75618221010, 75511208291, 75403479195, 75295033909, 75185872617, 75075995496, 74965402720, 74854094456, 74742070867, 74629332110,
  74515878334, 74401709685, 74286826302, 74171228316, 74054915850, 73937889017, 73820147922, 73701692659, 73582523314, 73462639961,
  73342042663, 73220731471, 73098706425, 72975967553, 72852514869, 72728348374, 72603468056, 72477873889, 72351565831, 72224543823,
  72096807792, 71968357646, 71839193276, 71709314555, 71578721337, 71447413456, 71315390727, 71182652942, 71049199872, 70915031265,
  70780146846, 70644546315, 70508229346, 70371195588, 70233444660, 70094976154, 69955789633, 69815884628, 69675260640, 69533917134,
  69391853541, 69249069255, 69105563631, 68961335985, 68816385589, 68670711673, 68524313419, 68377189962, 68229340386, 68080763719,
  67931458932, 67781424937, 67630660580, 67479164638, 67326935815, 67173972737, 67020273945, 66865837887, 66710662913, 66554747261,
  66398089050, 66240686262, 66082536729, 65923638106, 65763987838, 65603588048, 65442440905, 65280548456, 65117912587, 64954535231,
  64790418284, 64625564325, 64459974573, 64293650854, 64126594957, 63958808634, 63790293600, 63621051532, 63451084070, 63280392817,
  63108979293, 62936845026, 62763991506, 62590420185, 62416132478, 62241129762, 62065413328, 61888984476, 61711844470, 61533994533,
  61355435851, 61176169521, 60996196651, 60815518310, 60634135528, 60452049295, 60269260562, 60085770240, 59901579198, 59716688214,
  59531098077, 59344809535, 59157823297, 58970140028, 58781760351, 58592685524, 58402917320, 58212456103, 58021302310, 57829456216,
  57636918054, 57443688129, 57249766582, 57055153508, 56859849687, 56663855115, 56467169740, 56269793463, 56071726134, 55872967556,
  55673517482, 55473375744, 55272541992, 55071015823, 54868796780, 54665884491, 54462278391, 54257977857, 54052982354, 53847291145,
  53640903876, 53433819835, 53226038099, 53017557683, 52808377537, 52598496547, 52387913692, 52176627723, 51964637319, 51751941090,
  51538537573, 51324425402, 51109602961, 50894068554, 50677820406, 50460856921, 50243176292, 50024776224, 49805654749, 49585809713,
  49365238692, 49143939480, 48921909424, 48699146165, 48475646790, 48251408571, 48026428579, 47800703748, 47574230914, 47347006749,
  47119027756, 46890290319, 46660790668, 46430524873, 46199488852, 45967678307, 45735088940, 45501716063, 45267554777, 45032599963,
  44796846267, 44560288082, 44322919539, 44084734478, 43845726437, 43605888625, 43365213984, 43123694958, 42881323572, 42638091399,
  42393989510, 42149008424, 41903138053, 41656367629, 41408685654, 41160079710, 40910536390, 40660041145, 40408578077, 40156129700,
  39902676573, 39648196852, 39392665626, 39136053199, 38878965123, 38621409321, 38363372414, 38104835418, 37845806274, 37586282101,
  37326353595, 37065846455, 36804840968, 36543334121, 36281322862, 36018804096, 35755774684, 35492231445, 35228171152, 34963584630,
  34698474467, 34432837295, 34166669696, 33899968203, 33632729297, 33364943215, 33096612530, 32827733561, 32558302582, 32288315785,
  32017762847, 31746646329, 31474962266, 31202706602, 30929875229, 30656463972, 30382468587, 30107884759, 29832701173, 29556920302,
  29280537608, 29003548472, 28725948195, 28447731994, 28168982776, 27889768919, 27609909085, 27329412886, 27048260043, 26766445056,
  26483977712, 26200836923, 25917016895, 25632606745, 25347505281, 25061706322, 24775203592, 24487990654, 24200060951, 23911407807,
  23622041519, 23331937924, 23041089901, 22749490134, 22457149178, 22164041353, 21870158868, 21575512432, 21280075107, 20983896086,
  20686928510, 20389144123, 20090533920, 19791088623, 19490798736, 19189675369, 18887687611, 18584825181, 18281077537, 17976433800,
  17670905280, 17364457964, 17057079996, 16748759187, 16439517278, 16129325120, 15818117330, 15505934457, 15192750027, 14878526926,
  14563291013, 14246982128, 13929635695, 13611177319, 13291628201, 12970959549, 12649150540, 12326185265, 12002039450, 11676687617,
  11350110870, 11022285574, 10693187229, 10362792111, 10031067909, 9698010587, 9363564814, 9027698761, 8690378870, 8351569407,
  8011232177, 7669327400, 7325811522, 6980639116, 6633760845, 6285135261, 5934690502, 5582364768, 5228091031, 4871795770,
  4513398295, 4152810180, 3789932864, 3424660787, 3056862854, 2686398101, 2313104424, 1936792238, 1557239023, 1174173117,
  787262743, 396087434, 0]

private def eVec130 : List Nat :=
[0, 4039459, 8075117, 12106934, 16134869, 20158883, 24178935, 28194985, 32206994, 36214921,
  40218727, 44218373, 48213818, 52205023, 56191949, 60174557, 64152807, 68126660, 72096076, 76061018,
  80021446, 83977322, 87928605, 91875259, 95817244, 99754522, 103687055, 107614803, 111537730, 115455797,
  119368965, 123277197, 127180456, 131078702, 134971900, 138860010, 142742996, 146620820, 150493444, 154360833,
  158222947, 162079751, 165931208, 169777280, 173617931, 177453124, 181282823, 185106991, 188925591, 192738588,
  196545946, 200347627, 204143596, 207933818, 211718256, 215496874, 219269638, 223036511, 226797458, 230552444,
  234301433, 238044391, 241781282, 245512071, 249236724, 252955206, 256667482, 260373517, 264073278, 267766729,
  271453837, 275134567, 278808885, 282476758, 286138152, 289793032, 293441366, 297083119, 300718258, 304346751,
  307968563, 311583661, 315192014, 318793586, 322388347, 325976262, 329557301, 333131429, 336698614, 340258825,
  343812030, 347358195, 350897289, 354429281, 357954138, 361471829, 364982322, 368485587, 371981590, 375470302,
  378951692, 382425727, 385892378, 389351613, 392803403, 396247715, 399684521, 403113789, 406535489, 409949591,
  413356066, 416754883, 420146012, 423529424, 426905089, 430272978, 433633061, 436985310, 440329694, 443666186,
  446994756, 450315375, 453628014, 456932646, 460229242, 463517773, 466798211, 470070528, 473334696, 476590687,
  479838474, 483078029, 486309323, 489532331, 492747024, 495953375, 499151358, 502340945, 505522110, 508694825,
  511859065, 515014802, 518162011, 521300665, 524430737, 527552203, 530665036, 533769210, 536864699, 539951479,
  543029523, 546098807, 549159304, 552210991, 555253842, 558287832, 561312937, 564329132, 567336393, 570334694,
  573324013, 576304324, 579275604, 582237829, 585190976, 588135020, 591069938, 593995707, 596912303, 599819704,
  602717885, 605606826, 608486501, 611356890, 614217969, 617069716, 619912109, 622745126, 625568743, 628382941,
  631187696, 633982987, 636768793, 639545091, 642311862, 645069083, 647816734, 650554793, 653283240, 656002054,
  658711215, 661410701, 664100494, 666780572, 669450915, 672111504, 674762319, 677403340, 680034547, 682655921,
  685267443, 687869093, 690460853, 693042703, 695614625, 698176600, 700728609, 703270634, 705802657, 708324659,
  710836622, 713338529, 715830361, 718312101, 720783731, 723245234, 725696593, 728137790, 730568809, 732989631,
  735400242, 737800623, 740190758, 742570631, 744940226, 747299526, 749648516, 751987179, 754315499, 756633462,
  758941050, 761238250, 763525046, 765801422, 768067363, 770322855, 772567883, 774802432, 777026488, 779240036,
  781443061, 783635551, 785817490, 787988866, 790149663, 792299869, 794439470, 796568453, 798686804, 800794510,
  802891558, 804977936, 807053631, 809118629, 811172920, 813216489, 815249325, 817271417, 819282751, 821283316,
  823273101, 825252094, 827220282, 829177656, 831124204, 833059915, 834984777, 836898780, 838801913, 840694167,
  842575529, 844445991, 846305541, 848154171, 849991869, 851818626, 853634432, 855439279, 857233156, 859016054,
  860787964, 862548878, 864298785, 866037678, 867765547, 869482385, 871188183, 872882932, 874566625, 876239253,
  877900809, 879551285, 881190673, 882818966, 884436157, 886042237, 887637201, 889221040, 890793749, 892355321,
  893905749, 895445026, 896973146, 898490103, 899995891, 901490504, 902973936, 904446181, 905907234, 907357089,
  908795742, 910223186, 911639417, 913044429, 914438219, 915820781, 917192110, 918552203, 919901055, 921238661,
  922565018, 923880122, 925183969, 926476555, 927757876, 929027930, 930286712, 931534221, 932770451, 933995402,
  935209069, 936411450, 937602543, 938782345, 939950854, 941108067, 942253983, 943388600, 944511915, 945623927,
  946724634, 947814036, 948892130, 949958916, 951014392, 952058557, 953091411, 954112952, 955123181, 956122097,
  957109699, 958085988, 959050962, 960004623, 960946970, 961878004, 962797724, 963706132, 964603228, 965489014,
  966363488, 967226654, 968078512, 968919063, 969748308, 970566250, 971372889, 972168227, 972952267, 973725011,
  974486460, 975236616, 975975482, 976703061, 977419355, 978124367, 978818100, 979500556, 980171739, 980831652,
  981480298, 982117681, 982743804, 983358671, 983962286, 984554653, 985135775, 985705658, 986264304, 986811719,
  987347908, 987872874, 988386622, 988889158, 989380487, 989860613, 990329542, 990787279, 991233830, 991669199,
  992093394, 992506420, 992908282, 993298987, 993678540, 994046949, 994404220, 994750358, 995085372, 995409266,
  995722049, 996023728, 996314309, 996593799, 996862206, 997119538, 997365801, 997601004, 997825154, 998038259,
  998240327, 998431367, 998611386, 998780392, 998938395, 999085402, 999221423, 999346466, 999460539, 999563653,
  999655815, 999737036, 999807324, 999866688, 999915139, 999952686, 999979339, 999995107, 1000000000, 999994029,
  999977203, 999949532, 999911028, 999861700, 999801559, 999730616, 999648881, 999556366, 999453080, 999339036,
  999214243, 999078715, 998932461, 998775494, 998607824, 998429464, 998240426, 998040720, 997830360, 997609357,
  997377724, 997135472, 996882615, 996619164, 996345133, 996060534, 995765380, 995459684, 995143458, 994816717,
  994479473, 994131740, 993773532, 993404861, 993025742, 992636189, 992236214, 991825834, 991405060, 990973909,
  990532394, 990080529, 989618330, 989145810, 988662985, 988169870, 987666479, 987152828, 986628932, 986094806,
  985550465, 984995925, 984431203, 983856312, 983271270, 982676092, 982070794, 981455392, 980829903, 980194342,
  979548727, 978893073, 978227398, 977551718, 976866049, 976170410, 975464816, 974749285, 974023834, 973288480,
  972543241, 971788133, 971023176, 970248386, 969463781, 968669378, 967865197, 967051254, 966227567, 965394156,
  964551038, 963698232, 962835755, 961963627, 961081866, 960190491, 959289520, 958378972, 957458866, 956529222,
  955590058, 954641393, 953683246, 952715638, 951738586, 950752111, 949756232, 948750969, 947736341, 946712368,
  945679070, 944636467, 943584578, 942523424, 941453024, 940373399, 939284569, 938186554, 937079375, 935963051,
  934837603, 933703053, 932559419, 931406724, 930244987, 929074229, 927894471, 926705735, 925508040, 924301407,
  923085858, 921861414, 920628096, 919385925, 918134922, 916875108, 915606505, 914329134, 913043016, 911748173,
  910444626, 909132397, 907811508, 906481979, 905143832, 903797090, 902441774, 901077906, 899705508, 898324603,
  896935213, 895537361, 894131069, 892716361, 891293260, 889861788, 888421970, 886973829, 885517388, 884052672,
  882579704, 881098509, 879609110, 878111531, 876605798, 875091935, 873569965, 872039915, 870501808, 868955671,
  867401526, 865839401, 864269319, 862691307, 861105389, 859511591, 857909939, 856300457, 854683173, 853058110,
  851425296, 849784755, 848136515, 846480600, 844817038, 843145853, 841467072, 839780722, 838086828, 836385416,
  834676514, 832960147, 831236342, 829505125, 827766522, 826020561, 824267267, 822506667, 820738788, 818963657,
  817181299, 815391742, 813595012, 811791136, 809980140, 808162052, 806336898, 804504704, 802665498, 800819306,
  798966154, 797106070, 795239081, 793365212, 791484492, 789596945, 787702600, 785801483, 783893620, 781979039,
  780057765, 778129827, 776195249, 774254060, 772306285, 770351951, 768391085, 766423713, 764449862, 762469558,
  760482828, 758489699, 756490196, 754484346, 752472176, 750453712, 748428980, 746398006, 744360818, 742317440,
  740267899, 738212222, 736150434, 734082561, 732008630, 729928667, 727842697, 725750746, 723652841, 721549006,
  719439269, 717323654, 715202187, 713074894, 710941800, 708802932, 706658314, 704507972, 702351931, 700190217,
  698022854, 695849869, 693671286, 691487131, 689297428, 687102203, 684901480, 682695284, 680483641, 678266575,
  676044110, 673816272, 671583085, 669344573, 667100762, 664851691, 662597401, 660337933, 658073325, 655803619,
  653528853, 651249065, 648964295, 646674581, 644379960, 642080471, 639776152, 637467038, 635153168, 632834577,
  630511302, 628183380, 625850845, 623513733, 621172080, 618825920, 616475288, 614120219, 611760746, 609396904,
  607028726, 604656245, 602279495, 599898508, 597513317, 595123954, 592730452, 590332842, 587931156, 585525425,
  583115680, 580701953, 578284273, 575862672, 573437179, 571007824, 568574637, 566137648, 563696885, 561252379,
  558804156, 556352247, 553896680, 551437482, 548974682, 546508307, 544038385, 541564943, 539088008, 536607607,
  534123767, 531636514, 529145874, 526651874, 524154539, 521653895, 519149967, 516642781, 514132362, 511618734,
  509101923, 506581952, 504058847, 501532630, 499003327, 496470961, 493935555, 491397133, 488855718, 486311332,
  483764000, 481213743, 478660585, 476104546, 473545651, 470983919, 468419374, 465852037, 463281929, 460709073,
  458133487, 455555195, 452974217, 450390573, 447804283, 445215369, 442623851, 440029748, 437433080, 434833867,
  432232129, 429627884, 427021154, 424411955, 421800308, 419186231, 416569744, 413950863, 411329609, 408705999,
  406080051, 403451784, 400821214, 398188360, 395553240, 392915871, 390276269, 387634454, 384990440, 382344245,
  379695887, 377045381, 374392745, 371737994, 369081145, 366422214, 363761216, 361098169, 358433088, 355765987,
  353096884, 350425793, 347752729, 345077709, 342402688, 339727667, 337052646, 334377625, 331702604, 329027583,
  326352562, 323677541, 321002520, 318327499, 315652478, 312977457, 310302436, 307627415, 304952394, 302277373,
  299602352, 296927331, 294252310, 291577289, 288902268, 286227247, 283552226, 280877205, 278202184, 275527163,
  272852142, 270177121, 267502100, 264827079, 262152058, 259477037, 256802016, 254126995, 251451974, 248776953,
  246101932, 243426911, 240751890, 238076869, 235401848, 232726827, 230051806, 227376785, 224701764, 222026743,
  219351722, 216676701, 214001680, 211326659, 208651638, 205976617, 203301596, 200626575, 197951554, 195276533,
  192601512, 189926491, 187251470, 184576449, 181901428, 179226407, 176551386, 173876365, 171201344, 168526323,
  165851302, 163176281, 160501260, 157826239, 155151218, 152476197, 149801176, 147126155, 144451134, 141776113,
  139101092, 136426071, 133751050, 131076029, 128401008, 125725987, 123050966, 120375945, 117700924, 115025903,
  112350882, 109675861, 107000840, 104325819, 101650798, 98975777, 96300756, 93625735, 90950714, 88275693,
  85600672, 82925651, 80250630, 77575609, 74900588, 72225567, 69550546, 66875525, 64200504, 61525483,
  58850462, 56175441, 53500420, 50825399, 48150378, 45475357, 42800336, 40125315, 37450294, 34775273,
  32100252, 29425231, 26750210, 24075189, 21400168, 18725147, 16050126, 13375105, 10700084, 8025063,
  5350042, 2675021, 0]

private def u130 : List Nat :=
[0, 346315291, 691911076, 1036787356, 1380944132, 1724381403, 2067099169, 2409097430, 2750376186, 3090935437,
  3430775183, 3769895424, 4108296160, 4445977391, 4782939117, 5119181338, 5454704054, 5789507265, 6123590971, 6456955172,
  6789599868, 7121525059, 7452730744, 7783216924, 8112983599, 8442030769, 8770358434, 9097966594, 9424855248, 9751024397,
  10076474041, 10401204180, 10725214813, 11048505941, 11371077564, 11692929681, 12014062293, 12334475400, 12654169001, 12973143097,
  13291397688, 13608932773, 13925748353, 14241844427, 14557220996, 14871878059, 15185815617, 15499033669, 15811532216, 16123311257,
  16434370793, 16744710823, 17054331348, 17363232367, 17671413881, 17978875889, 18285618392, 18591641389, 18896944881, 19201528867,
  19505393348, 19808538323, 20110963793, 20412669758, 20713656217, 21013923171, 21313470620, 21612298563, 21910407001, 22207795934,
  22504465362, 22800415284, 23095645701, 23390156613, 23683948020, 23977019922, 24269372319, 24561005211, 24851918598, 25142112480,
  25431586857, 25720341730, 26008377098, 26295692961, 26582289319, 26868166173, 27153323522, 27437761367, 27721479707, 28004478543,
  28286757874, 28568317701, 28849158024, 29129278842, 29408680156, 29687361966, 29965324272, 30242567073, 30519090370, 30794894163,
  31069978452, 31344343237, 31617988518, 31890914295, 32163120568, 32434607337, 32705374602, 32975422362, 33244750618, 33513359370,
  33781248618, 34048418362, 34314868602, 34580599338, 34845610570, 35109902297, 35373474520, 35636327239, 35898460453, 36159874163,
  36420568368, 36680543069, 36939798265, 37198333957, 37456150144, 37713246826, 37969624003, 38225281675, 38480219842, 38734438504,
  38987937661, 39240717313, 39492777459, 39744118100, 39994739235, 40244640865, 40493822989, 40742285608, 40990028720, 41237052326,
  41483356426, 41728941019, 41973806106, 42217951687, 42461377761, 42704084329, 42946071390, 43187338944, 43427886991, 43667715531,
  43906824564, 44145214090, 44382884109, 44619834621, 44856065625, 45091577122, 45326369111, 45560441593, 45793794568, 46026428035,
  46258341994, 46489536446, 46720011390, 46949766827, 47178802756, 47407119178, 47634716093, 47861593500, 48087751400, 48313189793,
  48537908678, 48761908056, 48985187927, 49207748291, 49429589149, 49650710500, 49871112344, 50090794682, 50309757514, 50528000840,
  50745524660, 50962328974, 51178413783, 51393779087, 51608424886, 51822351180, 52035557970, 52248045255, 52459813036, 52670861314,
  52881190088, 53090799359, 53299689127, 53507859392, 53715310155, 53922041415, 54128053174, 54333345431, 54537918186, 54741771440,
  54944905193, 55147319446, 55349014198, 55549989450, 55750245202, 55949781454, 56148598206, 56346695459, 56544073212, 56740731466,
  56936670220, 57131889475, 57326389231, 57520169488, 57713230246, 57905571505, 58097193265, 58288095526, 58478278287, 58667741549,
  58856485312, 59044509575, 59231814338, 59418399601, 59604265364, 59789411627, 59973838389, 60157545650, 60340533409, 60522801667,
  60704350423, 60885179676, 61065289427, 61244679674, 61423350418, 61601301658, 61778533393, 61955045623, 62130838348, 62305911567,
  62480265279, 62653899484, 62826814181, 62999009370, 63170485050, 63341241221, 63511277882, 63680595033, 63849192673, 64017070801,
  64184229417, 64350668521, 64516388112, 64681388189, 64845668752, 65009229800, 65172071333, 65334193351, 65495595853, 65656278838,
  65816242307, 65975486258, 66134010692, 66291815608, 66448901006, 66605266886, 66760913248, 66915840091, 67070047415, 67223535220,
  67376303507, 67528352275, 67679681524, 67830291254, 67980181466, 68129352160, 68277803336, 68425534994, 68572547135, 68718839759,
  68864412866, 69009266457, 69153400533, 69296815094, 69439510141, 69581485675, 69722741697, 69863278207, 70003095206, 70142192696,
  70280570677, 70418229150, 70555168117, 70691387579, 70826887537, 70961667992, 71095728946, 71229070400, 71361692355, 71493594813,
  71624777775, 71755241243, 71884985218, 72014009702, 72142314696, 72269900202, 72396766222, 72522912757, 72648339808, 72773047377,
  72897035466, 73020304076, 73142853208, 73264682864, 73385793045, 73506183752, 73625854986, 73744806749, 73863039041, 73980551863,
  74097345215, 74213419099, 74328773514, 74443408461, 74557323940, 74670519950, 74782996492, 74894753565, 75005791168, 75116109301,
  75225707962, 75334587151, 75442746866, 75550187106, 75656907869, 75762909154, 75868190959, 75972753281, 76076596119, 76179719470,
  76282123331, 76383807700, 76484772575, 76585017953, 76684543830, 76783350204, 76881437072, 76978804431, 77075452278, 77171380609,
  77266589421, 77361078711, 77454848476, 77547898712, 77640229417, 77731840586, 77822732217, 77912904306, 78002356850, 78091089847,
  78179103293, 78266397185, 78352971520, 78438826295, 78523961508, 78608377156, 78692073237, 78775049748, 78857306687, 78938844053,
  79019661843, 79099760056, 79179138691, 79257797746, 79335737220, 79412957113, 79489457424, 79565238152, 79640299298, 79714640862,
  79788262844, 79861165244, 79933348064, 80004811305, 80075554968, 80145579055, 80214883568, 80283468509, 80351333881, 80418479686,
  80484905928, 80550612610, 80615599736, 80679867310, 80743415336, 80806243818, 80868352761, 80929742170, 80990412051, 81050362409,
  81109593250, 81168104580, 81225896405, 81282968732, 81339321567, 81394954918, 81449868791, 81504063194, 81557538134, 81610293618,
  81662329655, 81713646252, 81764243417, 81814121158, 81863279484, 81911718402, 81959437920, 82006438047, 82052718790, 82098280158,
  82143122158, 82187244798, 82230648086, 82273332029, 82315296634, 82356541908, 82397067858, 82436874490, 82475961809, 82514329821,
  82551978531, 82588907944, 82625118063, 82660608891, 82695380431, 82729432684, 82762765651, 82795379332, 82827273726, 82858448831,
  82888904644, 82918641161, 82947658375, 82975956280, 83003534867, 83030394125, 83056534043, 83081954606, 83106655800, 83130637609,
  83153900015, 83176442999, 83198266542, 83219370623, 83239755222, 83259420317, 83278365886, 83296591907, 83314098358, 83330885216,
  83346952459, 83362300064, 83376928009, 83390836273, 83404024834, 83416493670, 83428242761, 83439272087, 83449581629, 83459171368,
  83468041286, 83476191367, 83483621594, 83490331953, 83496322429, 83501593009, 83506143682, 83509974436, 83513085263, 83515476154,
  83517147102, 83518098101, 83518329147, 83517840236, 83516631367, 83514702540, 83512053756, 83508685017, 83504596328, 83499787694,
  83494259122, 83488010621, 83481042201, 83473353874, 83464945653, 83455817552, 83445969588, 83435401778, 83424114142, 83412106700,
  83399379473, 83385932485, 83371765761, 83356879326, 83341273208, 83324947435, 83307902036, 83290137042, 83271652484, 83252448395,
  83232524809, 83211881760, 83190519283, 83168437414, 83145636191, 83122115650, 83097875830, 83072916770, 83047238508, 83020841084,
  82993724537, 82965888908, 82937334236, 82908060561, 82878067923, 82847356362, 82815925917, 82783776626, 82750908529, 82717321663,
  82683016065, 82647991771, 82612248817, 82575787236, 82538607062, 82500708326, 82462091058, 82422755287, 82382701039, 82341928338,
  82300437207, 82258227666, 82215299733, 82171653423, 82127288748, 82082205717, 82036404336, 81989884608, 81942646532, 81894690103,
  81846015312, 81796622145, 81746510585, 81695680609, 81644132189, 81591865293, 81538879881, 81485175909, 81430753325, 81375612072,
  81319752085, 81263173292, 81205875613, 81147858959, 81089123234, 81029668331, 80969494135, 80908600519, 80846987345, 80784654465,
  80721601718, 80657828929, 80593335909, 80528122454, 80462188344, 80395533341, 80328157224, 80260059791, 80191240858, 80121700256,
  80051437833, 79980453452, 79908746998, 79836318365, 79763167462, 79689294213, 79614698555, 79539380441, 79463339835, 79386576714,
  79309091069, 79230882902, 79151952227, 79072299068, 78991923462, 78910825455, 78829005104, 78746462476, 78663197646, 78579210699,
  78494501729, 78409070838, 78322918136, 78236043741, 78148447777, 78060130376, 77971091676, 77881331822, 77790850964, 77699649259,
  77607726867, 77515083954, 77421720690, 77327637249, 77232833809, 77137310552, 77041067668, 76944105358, 76846423826, 76748023276,
  76648903915, 76549065947, 76448509580, 76347235019, 76245242469, 76142532140, 76039104240, 75934958975, 75830096549, 75724517162,
  75618221012, 75511208293, 75403479197, 75295033911, 75185872619, 75075995498, 74965402722, 74854094458, 74742070869, 74629332112,
  74515878336, 74401709687, 74286826304, 74171228318, 74054915852, 73937889019, 73820147924, 73701692661, 73582523316, 73462639963,
  73342042665, 73220731473, 73098706427, 72975967555, 72852514871, 72728348376, 72603468058, 72477873891, 72351565833, 72224543825,
  72096807794, 71968357648, 71839193278, 71709314557, 71578721339, 71447413458, 71315390729, 71182652944, 71049199874, 70915031267,
  70780146848, 70644546317, 70508229348, 70371195590, 70233444662, 70094976156, 69955789635, 69815884630, 69675260642, 69533917136,
  69391853543, 69249069257, 69105563633, 68961335987, 68816385591, 68670711675, 68524313421, 68377189964, 68229340388, 68080763721,
  67931458934, 67781424939, 67630660582, 67479164640, 67326935817, 67173972739, 67020273947, 66865837889, 66710662915, 66554747263,
  66398089052, 66240686264, 66082536731, 65923638108, 65763987840, 65603588050, 65442440907, 65280548458, 65117912589, 64954535233,
  64790418286, 64625564327, 64459974575, 64293650856, 64126594959, 63958808636, 63790293602, 63621051534, 63451084072, 63280392819,
  63108979295, 62936845028, 62763991508, 62590420187, 62416132480, 62241129764, 62065413330, 61888984478, 61711844472, 61533994535,
  61355435853, 61176169523, 60996196653, 60815518312, 60634135530, 60452049297, 60269260564, 60085770242, 59901579200, 59716688216,
  59531098079, 59344809537, 59157823299, 58970140030, 58781760353, 58592685526, 58402917322, 58212456105, 58021302312, 57829456218,
  57636918056, 57443688131, 57249766584, 57055153510, 56859849689, 56663855117, 56467169742, 56269793465, 56071726136, 55872967558,
  55673517484, 55473375746, 55272541994, 55071015825, 54868796782, 54665884493, 54462278393, 54257977859, 54052982356, 53847291147,
  53640903878, 53433819837, 53226038101, 53017557685, 52808377538, 52598496548, 52387913693, 52176627724, 51964637320, 51751941091,
  51538537574, 51324425403, 51109602962, 50894068555, 50677820407, 50460856922, 50243176293, 50024776225, 49805654750, 49585809714,
  49365238693, 49143939481, 48921909425, 48699146166, 48475646791, 48251408572, 48026428580, 47800703749, 47574230915, 47347006750,
  47119027757, 46890290320, 46660790669, 46430524874, 46199488853, 45967678308, 45735088941, 45501716064, 45267554778, 45032599964,
  44796846268, 44560288083, 44322919540, 44084734479, 43845726438, 43605888626, 43365213985, 43123694959, 42881323573, 42638091400,
  42393989511, 42149008425, 41903138054, 41656367630, 41408685655, 41160079711, 40910536391, 40660041146, 40408578078, 40156129701,
  39902676574, 39648196853, 39392665627, 39136053200, 38878965124, 38621409322, 38363372415, 38104835419, 37845806275, 37586282102,
  37326353596, 37065846456, 36804840969, 36543334122, 36281322863, 36018804097, 35755774685, 35492231446, 35228171153, 34963584631,
  34698474468, 34432837296, 34166669697, 33899968204, 33632729298, 33364943216, 33096612531, 32827733562, 32558302583, 32288315786,
  32017762848, 31746646330, 31474962267, 31202706603, 30929875230, 30656463973, 30382468588, 30107884760, 29832701174, 29556920303,
  29280537609, 29003548473, 28725948196, 28447731995, 28168982777, 27889768920, 27609909086, 27329412887, 27048260044, 26766445057,
  26483977713, 26200836924, 25917016896, 25632606746, 25347505282, 25061706323, 24775203593, 24487990655, 24200060952, 23911407808,
  23622041520, 23331937925, 23041089902, 22749490135, 22457149179, 22164041354, 21870158869, 21575512433, 21280075108, 20983896087,
  20686928511, 20389144124, 20090533921, 19791088624, 19490798737, 19189675370, 18887687612, 18584825182, 18281077538, 17976433801,
  17670905281, 17364457965, 17057079997, 16748759188, 16439517279, 16129325121, 15818117331, 15505934458, 15192750028, 14878526927,
  14563291014, 14246982129, 13929635696, 13611177320, 13291628202, 12970959550, 12649150541, 12326185266, 12002039451, 11676687618,
  11350110871, 11022285575, 10693187230, 10362792112, 10031067910, 9698010588, 9363564815, 9027698762, 8690378871, 8351569408,
  8011232178, 7669327401, 7325811523, 6980639117, 6633760846, 6285135262, 5934690503, 5582364769, 5228091032, 4871795771,
  4513398296, 4152810181, 3789932865, 3424660788, 3056862855, 2686398102, 2313104425, 1936792239, 1557239024, 1174173118,
  787262744, 396087435, 0]

private def c170_m0 : List Nat :=
[0, 295043049, 589480244, 883311515, 1176536790, 1469155999, 1761169072, 2052575938, 2343376528, 2633570771,
  2923158598, 3212139940, 3500514727, 3788282890, 4075444359, 4361999067, 4647946944, 4933287923, 5218021935, 5502148912,
  5785668786, 6068581490, 6350886956, 6632585117, 6913675906, 7194159256, 7474035101, 7753303374, 8031964009, 8310016940,
  8587462101, 8864299426, 9140528851, 9416150309, 9691163736, 9965569067, 10239366238, 10512555184, 10785135841, 11057108145,
  11328472032, 11599227439, 11869374302, 12138912559, 12407842147, 12676163002, 12943875063, 13210978267, 13477472553, 13743357859,
  14008634123, 14273301284, 14537359281, 14800808053, 15063647539, 15325877679, 15587498413, 15848509682, 16108911425, 16368703583,
  16627886097, 16886458908, 17144421958, 17401775187, 17658518538, 17914651953, 18170175374, 18425088743, 18679392004, 18933085099,
  19186167971, 19438640564, 19690502822, 19941754689, 20192396109, 20442427026, 20691847386, 20940657133, 21188856212, 21436444569,
  21683422150, 21929788901, 22175544768, 22420689697, 22665223635, 22909146529, 23152458326, 23395158974, 23637248421, 23878726614,
  24119593502, 24359849033, 24599493156, 24838525820, 25076946974, 25314756567, 25551954549, 25788540870, 26024515480, 26259878330,
  26494629370, 26728768551, 26962295824, 27195211140, 27427514451, 27659205709, 27890284866, 28120751873, 28350606684, 28579849251,
  28808479526, 29036497463, 29263903015, 29490696135, 29716876777, 29942444895, 30167400443, 30391743375, 30615473646, 30838591210,
  31061096022, 31282988036, 31504267208, 31724933493, 31944986846, 32164427223, 32383254579, 32601468870, 32819070052, 33036058082,
  33252432915, 33468194508, 33683342818, 33897877801, 34111799414, 34325107614, 34537802359, 34749883605, 34961351311, 35172205434,
  35382445931, 35592072761, 35801085882, 36009485252, 36217270829, 36424442572, 36631000440, 36836944392, 37042274387, 37246990385,
  37451092345, 37654580227, 37857453990, 38059713595, 38261359002, 38462390171, 38662807063, 38862609639, 39061797860, 39260371688,
  39458331084, 39655676010, 39852406427, 40048522298, 40244023586, 40438910253, 40633182262, 40826839577, 41019882160, 41212309976,
  41404122988, 41595321161, 41785904459, 41975872847, 42165226290, 42353964754, 42542088204, 42729596606, 42916489926, 43102768130,
  43288431186, 43473479060, 43657911720, 43841729134, 44024931270, 44207518096, 44389489581, 44570845693, 44751586403, 44931711679,
  45111221492, 45290115813, 45468394612, 45646057860, 45823105528, 45999537588, 46175354012, 46350554773, 46525139844, 46699109197,
  46872462807, 47045200647, 47217322691, 47388828915, 47559719293, 47729993800, 47899652413, 48068695107, 48237121860, 48404932648,
  48572127448, 48738706238, 48904668996, 49070015701, 49234746331, 49398860866, 49562359285, 49725241568, 49887507696, 50049157649,
  50210191409, 50370608957, 50530410274, 50689595343, 50848164147, 51006116669, 51163452892, 51320172800, 51476276376, 51631763606,
  51786634474, 51940888965, 52094527065, 52247548759, 52399954034, 52551742876, 52702915272, 52853471209, 53003410675, 53152733658,
  53301440145, 53449530125, 53597003586, 53743860518, 53890100909, 54035724750, 54180732029, 54325122737, 54468896864, 54612054401,
  54754595338, 54896519666, 55037827375, 55178518458, 55318592905, 55458050708, 55596891859, 55735116349, 55872724171, 56009715316,
  56146089777, 56281847545, 56416988613, 56551512973, 56685420618, 56818711539, 56951385729, 57083443180, 57214883884, 57345707833,
  57475915019, 57605505434, 57734479069, 57862835916, 57990575966, 58117699210, 58244205639, 58370095243, 58495368012, 58620023935,
  58744063002, 58867485202, 58990290523, 59112478953, 59234050480, 59355005090, 59475342768, 59595063501, 59714167273, 59832654068,
  59950523870, 60067776663, 60184412430, 60300431153, 60415832816, 60530617401, 60644784891, 60758335269, 60871268516, 60983584615,
  61095283549, 61206365301, 61316829853, 61426677188, 61535907289, 61644520140, 61752515725, 61859894027, 61966655031, 62072798722,
  62178325086, 62283234108, 62387525774, 62491200071, 62594256987, 62696696509, 62798518626, 62899723327, 63000310602, 63100280441,
  63199632836, 63298367778, 63396485260, 63493985276, 63590867819, 63687132884, 63782780467, 63877810565, 63972223175, 64066018295,
  64159195924, 64251756062, 64343698710, 64435023869, 64525731542, 64615821732, 64705294444, 64794149683, 64882387456, 64970007769,
  65057010631, 65143396051, 65229164038, 65314314603, 65398847759, 65482763518, 65566061893, 65648742900, 65730806553, 65812252870,
  65893081867, 65973293563, 66052887978, 66131865131, 66210225044, 66287967738, 66365093236, 66441601562, 66517492740, 66592766796,
  66667423756, 66741463647, 66814886497, 66887692335, 66959881190, 67031453092, 67102408072, 67172746162, 67242467395, 67311571804,
  67380059422, 67447930284, 67515184426, 67581821884, 67647842694, 67713246893, 67778034519, 67842205611, 67905760207, 67968698347,
  68031020070, 68092725417, 68153814428, 68214287145, 68274143608, 68333383860, 68392007942, 68450015896, 68507407765, 68564183591,
  68620343417, 68675887285, 68730815238, 68785127319, 68838823570, 68891904033, 68944368751, 68996217766, 69047451121, 69098068856,
  69148071013, 69197457633, 69246228756, 69294384422, 69341924671, 69388849541, 69435159071, 69480853297, 69525932257, 69570395986,
  69614244518, 69657477888, 69700096128, 69742099270, 69783487344, 69824260379, 69864418403, 69903961442, 69942889521, 69981202663,
  70018900890, 70055984221, 70092452675, 70128306267, 70163545011, 70198168919, 70232178000, 70265572262, 70298351709, 70330516343,
  70362066164, 70393001168, 70423321348, 70453026695, 70482117197, 70510592837, 70538453596, 70565699450, 70592330372, 70618346331,
  70643747292, 70668533215, 70692704055, 70716259763, 70739200285, 70761525562, 70783235528, 70804330112, 70824809237, 70844672820,
  70863920770, 70882552989, 70900569372, 70917969805, 70934754165, 70950922321, 70966474149, 70981409537, 70995728382, 71009430594,
  71022516092, 71034984802, 71046836661, 71058071611, 71068689604, 71078690599, 71088074564, 71096841473, 71104991308, 71112524058,
  71119439719, 71125738294, 71131419793, 71136484232, 71140931634, 71144762028, 71147975449, 71150571938, 71152551542, 71153914313,
  71154660309, 71154789596, 71154302243, 71153198325, 71151477921, 71149141116, 71146188000, 71142618666, 71138433212, 71133631740,
  71128214356, 71122181170, 71115532297, 71108267854, 71100387962, 71091892746, 71082782333, 71073056856, 71062716449, 71051761249,
  71040191395, 71028007030, 71015208302, 71001795357, 70987768346, 70973127419, 70957872731, 70942004437, 70925522694, 70908427661,
  70890719498, 70872398367, 70853464430, 70833917851, 70813758794, 70792987425, 70771603909, 70749608413, 70727001103, 70703782146,
  70679951709, 70655509959, 70630457063, 70604793186, 70578518494, 70551633153, 70524137326, 70496031177, 70467314869, 70437988562,
  70408052417, 70377506591, 70346351242, 70314586524, 70282212590, 70249229591, 70215637679, 70181437009, 70146627733, 70111210000,
  70075183955, 70038549741, 70001307496, 69963457356, 69924999451, 69885933912, 69846260864, 69805980427, 69765092718, 69723597849,
  69681495925, 69638787047, 69595471311, 69551548807, 69507019619, 69461883826, 69416141501, 69369792710, 69322837513, 69275275963,
  69227108107, 69178333986, 69128953635, 69078967080, 69028374340, 68977175426, 68925370340, 68872959076, 68819941620, 68766317948,
  68712088027, 68657251814, 68601809257, 68545760294, 68489104852, 68431842848, 68373974188, 68315498768, 68256416471, 68196727168,
  68136430719, 68075526969, 68014015752, 67951896887, 67889170181, 67825835425, 67761892396, 67697340857, 67632180554, 67566411217,
  67500032560, 67433044279, 67365446053, 67297237542, 67228418387, 67158988210, 67088946612, 67018293174, 66947027454, 66875148989,
  66802657291, 66729551848, 66655832121, 66581497546, 66506547530, 66430981451, 66354798656, 66277998462, 66200580151, 66122542970,
  66043886129, 65964608799, 65884710108, 65804189141, 65723044935, 65641276477, 65558882701, 65475862482, 65392214632, 65307937893,
  65223030932, 65137492331, 65051320578, 64964514051, 64877070997, 64788992879, 64700281141, 64610937571, 64520964106, 64430362117,
  64339132956, 64247277931, 64154798357, 64061695531, 63967970730, 63873625212, 63778660192, 63683076891, 63586876512, 63490060240,
  63392629239, 63294584630, 63195927487, 63096658919, 62996780072, 62896291962, 62795195560, 62693491928, 62591182082, 62488267046,
  62384747966, 62280625771, 62175901342, 62070575570, 61964649384, 61858123636, 61750999159, 61643276765, 61534957249, 61426041385,
  61316529958, 61206423734, 61095723427, 60984429733, 60872543358, 60760064989, 60646995354, 60533335100, 60419084757, 60304244899,
  60188816080, 60072799385, 59956194865, 59839003044, 59721224426, 59602859494, 59483908709, 59364372511, 59244251319, 59123545531,
  59002255487, 58880381542, 58757924029, 58634883257, 58511259515, 58387053068, 58262264124, 58136892902, 58010939600, 57884404393,
  57757287432, 57629588806, 57501308619, 57372446951, 57243003857, 57112979369, 56982373493, 56851186210, 56719417476, 56587067181,
  56454135230, 56320621501, 56186525846, 56051848091, 55916588034, 55780745962, 55644322563, 55507317454, 55369730310, 55231560689,
  55092808119, 54953472190, 54813552368, 54673048089, 54531959317, 54390285420, 54248025734, 54105179562, 53961746172, 53817724799,
  53673114643, 53527914969, 53382124904, 53235743539, 53088769926, 52941203185, 52793042291, 52644286177, 52494933848, 52344984155,
  52194436244, 52043288992, 51891541116, 51739191286, 51586238128, 51432680217, 51278516204, 51123744565, 50968363725, 50812372056,
  50655767875, 50498549575, 50340715359, 50182263371, 50023191694, 49863498550, 49703181999, 49542239729, 49380669679, 49218469645,
  49055637217, 48892170152, 48728065865, 48563321995, 48397935757, 48231904507, 48065225447, 47897895673, 47729912205, 47561271935,
  47391971626, 47222007947, 47051377448, 46880076555, 46708101575, 46535448647, 46362113907, 46188093189, 46013382164, 45837976331,
  45661871004, 45485061300, 45307542129, 45129308176, 44950353889, 44770673457, 44590260860, 44409109688, 44227213205, 44044564320,
  43861155550, 43676978979, 43492026216, 43306288338, 43119755852, 42932418545, 42744265433, 42555284638, 42365463231, 42174787041,
  41983240370, 41790805640, 41597462860, 41403187971, 41208525282, 41013473052, 40818091120, 40622406731, 40426325465, 40229845519,
  40032960804, 39835673745, 39637982483, 39439885138, 39241379809, 39042460189, 38843128729, 38643383469, 38443222426, 38242643599,
  38041640443, 37840206327, 37638348295, 37436073473, 37233361249, 37030204765, 36826620569, 36622601768, 36418150902, 36213289661,
  36007982269, 35802221582, 35596010091, 35389355225, 35182244778, 34974676320, 34766647382, 34558155487, 34349198116, 34139777822,
  33929892057, 33719533067, 33508698196, 33297390032, 33085605886, 32873353679, 32660620028, 32447385946, 32233659373, 32019437425,
  31804810794, 31589605177, 31373900857, 31157694820, 30940984009, 30723765327, 30506035632, 30287791739, 30069030418, 29849742492,
  29629930544, 29409591203, 29188721048, 28967316609, 28745374362, 28522884542, 28299849717, 28076266202, 27852130268, 27627438103,
  27402179380, 27176356655, 26949965959, 26723003233, 26495464364, 26267345172, 26038641410, 25809348756, 25579455892, 25348965286,
  25117872395, 24886172595, 24653861181, 24420933367, 24187472053, 23953545612, 23718972699, 23483762921, 23247895994, 23011366411,
  22774183953, 22536327526, 22297791330, 22058664475, 21818845762, 21578329003, 21337107914, 21095176052, 20852526852, 20609153630,
  20365066675, 20120241817, 19874671926, 19628349677, 19381285616, 19133454053, 18884847189, 18635475723, 18385312707, 18134407323,
  17882712702, 17630200577, 17376861932, 17122687477, 16867667704, 16611813710, 16355094570, 16097499990, 15839019415, 15579641951,
  15319378894, 15058196214, 14796082039, 14533024164, 14269044313, 14004113317, 13738165775, 13471242215, 13203316143, 12934350424,
  12664370893, 12393317367, 12121225245, 11848020105, 11573723121, 11298305472, 11021746305, 10744029678, 10465131283, 10185025607,
  9903693714, 9621111929, 9337255709, 9052101284, 8765616293, 8477796647, 8188586958, 7897955336, 7605868157, 7312289615,
  7017181438, 6720503761, 6422212936, 6122263435, 5820605806, 5517198477, 5211969445, 4904856752, 4595793191, 4284705036,
  3971511361, 3656123465, 3338442462, 3018362400, 2695751707, 2370468822, 2042350874, 1711207255, 1376814011, 1038897334,
  697121863, 351059970, 0]

private def c170_out : List Nat :=
[0, 290514051, 580427825, 869741292, 1158454425, 1446567196, 1734079577, 2020991541, 2307303059, 2593014104,
  2878124648, 3162634663, 3446544122, 3729852998, 4012561263, 4294668890, 4576175851, 4857082120, 5137387669, 5417092471,
  5696196500, 5974699728, 6252602129, 6529903676, 6806604342, 7082704101, 7358202926, 7633100791, 7907397670, 8181093536,
  8454188364, 8726682127, 8998574799, 9269866354, 9540556767, 9810646011, 10080134062, 10349020893, 10617306479, 10884990795,
  11152073815, 11418555515, 11684435869, 11949714852, 12214392439, 12478468606, 12741943327, 13004816578, 13267088335, 13528758573,
  13789827268, 14050294396, 14310159932, 14569423853, 14828086135, 15086146754, 15343605686, 15600462907, 15856718395, 16112372125,
  16367424075, 16621874221, 16875722541, 17128969011, 17381613609, 17633656311, 17885097096, 18135935941, 18386172823, 18635807720,
  18884840610, 19133271471, 19381100281, 19628327019, 19874951662, 20120974189, 20366394579, 20611212810, 20855428861, 21099042711,
  21342054339, 21584463725, 21826270847, 22067475685, 22308078218, 22548078426, 22787476288, 23026271784, 23264464895, 23502055600,
  23739043879, 23975429713, 24211213082, 24446393966, 24680972347, 24914948204, 25148321519, 25381092272, 25613260445, 25844826018,
  26075788973, 26306149291, 26535906953, 26765061941, 26993614236, 27221563820, 27448910675, 27675654783, 27901796125, 28127334684,
  28352270441, 28576603378, 28800333478, 29023460723, 29245985095, 29467906576, 29689225149, 29909940797, 30130053501, 30349563244,
  30568470009, 30786773778, 31004474534, 31221572259, 31438066936, 31653958548, 31869247077, 32083932506, 32298014817, 32511493994,
  32724370018, 32936642873, 33148312541, 33359379005, 33569842248, 33779702252, 33988959000, 34197612475, 34405662659, 34613109536,
  34819953088, 35026193298, 35231830148, 35436863622, 35641293703, 35845120373, 36048343615, 36250963412, 36452979748, 36654392605,
  36855201966, 37055407815, 37255010134, 37454008907, 37652404117, 37850195748, 38047383782, 38243968204, 38439948996, 38635326143,
  38830099628, 39024269434, 39217835546, 39410797947, 39603156622, 39794911554, 39986062728, 40176610128, 40366553738, 40555893543,
  40744629528, 40932761677, 41120289975, 41307214407, 41493534958, 41679251613, 41864364358, 42048873179, 42232778061, 42416078990,
  42598775951, 42780868931, 42962357917, 43143242895, 43323523851, 43503200772, 43682273645, 43860742458, 44038607198, 44215867852,
  44392524408, 44568576854, 44744025178, 44918869368, 45093109413, 45266745302, 45439777023, 45612204566, 45784027920, 45955247075,
  46125862020, 46295872746, 46465279242, 46634081500, 46802279509, 46969873261, 47136862747, 47303247958, 47469028886, 47634205523,
  47798777860, 47962745890, 48126109606, 48288869000, 48451024065, 48612574795, 48773521183, 48933863222, 49093600907, 49252734232,
  49411263191, 49569187779, 49726507991, 49883223821, 50039335266, 50194842320, 50349744980, 50504043241, 50657737100, 50810826553,
  50963311596, 51115192227, 51266468442, 51417140239, 51567207615, 51716670567, 51865529094, 52013783193, 52161432862, 52308478100,
  52454918905, 52600755276, 52745987211, 52890614710, 53034637771, 53178056393, 53320870576, 53463080319, 53604685621, 53745686482,
  53886082901, 54025874878, 54165062413, 54303645505, 54441624154, 54578998360, 54715768123, 54851933442, 54987494317, 55122450747,
  55256802733, 55390550273, 55523693367, 55656232015, 55788166215, 55919495967, 56050221270, 56180342122, 56309858521, 56438770466,
  56567077955, 56694780986, 56821879556, 56948373662, 57074263301, 57199548469, 57324229162, 57448305376, 57571777106, 57694644346,
  57816907090, 57938565332, 58059619065, 58180068280, 58299912969, 58419153123, 58537788732, 58655819784, 58773246269, 58890068174,
  59006285486, 59121898192, 59236906278, 59351309730, 59465108534, 59578302675, 59690892138, 59802876908, 59914256970, 60025032308,
  60135202907, 60244768751, 60353729825, 60462086113, 60569837600, 60676984271, 60783526110, 60889463103, 60994795235, 61099522492,
  61203644859, 61307162322, 61410074869, 61512382486, 61614085160, 61715182879, 61815675631, 61915563405, 62014846191, 62113523978,
  62211596756, 62309064516, 62405927250, 62502184949, 62597837606, 62692885215, 62787327770, 62881165265, 62974397695, 63067025057,
  63159047347, 63250464563, 63341276703, 63431483766, 63521085752, 63610082661, 63698474495, 63786261255, 63873442944, 63960019566,
  64045991125, 64131357627, 64216119077, 64300275482, 64383826850, 64466773189, 64549114509, 64630850819, 64711982130, 64792508453,
  64872429801, 64951746187, 65030457625, 65108564130, 65186065717, 65262962402, 65339254202, 65414941135, 65490023219, 65564500474,
  65638372919, 65711640575, 65784303463, 65856361604, 65927815022, 65998663739, 66068907780, 66138547168, 66207581929, 66276012089,
  66343837673, 66411058709, 66477675224, 66543687246, 66609094803, 66673897924, 66738096639, 66801690977, 66864680969, 66927066645,
  66988848036, 67050025173, 67110598087, 67170566811, 67229931376, 67288691815, 67346848159, 67404400441, 67461348694, 67517692950,
  67573433241, 67628569600, 67683102059, 67737030651, 67790355407, 67843076359, 67895193539, 67946706978, 67997616707, 68047922757,
  68097625157, 68146723938, 68195219128, 68243110755, 68290398848, 68337083433, 68383164536, 68428642183, 68473516399, 68517787207,
  68561454629, 68604518687, 68646979401, 68688836790, 68730090872, 68770741663, 68810789178, 68850233430, 68889074431, 68927312191,
  68964946718, 69001978019, 69038406098, 69074230958, 69109452599, 69144071019, 69178086213, 69211498175, 69244306895, 69276512362,
  69308114560, 69339113472, 69369509077, 69399301351, 69428490267, 69457075794, 69485057898, 69512436541, 69539211680, 69565383270,
  69590951260, 69615915596, 69640276217, 69664033060, 69687186054, 69709735125, 69731680192, 69753021169, 69773757963, 69793890474,
  69813418596, 69832342215, 69850661210, 69868375452, 69885484801, 69901989109, 69917888238, 69933182057, 69947870447, 69961953302,
  69975430523, 69988302019, 70000567709, 70012227518, 70023281380, 70033729236, 70043571035, 70052806734, 70061436295, 70069459689,
  70076876894, 70083687893, 70089892678, 70095491245, 70100483597, 70104869744, 70108649701, 70111823489, 70114391135, 70116352671,
  70117708136, 70118457573, 70118601032, 70118138567, 70117070237, 70115396106, 70113116242, 70110230717, 70106739608, 70102642996,
  70097940965, 70092633604, 70086721005, 70080203264, 70073080480, 70065352756, 70057020197, 70048082913, 70038541016, 70028394621,
  70017643845, 70006288807, 69994329633, 69981766446, 69968599374, 69954828545, 69940454090, 69925476141, 69909894832, 69893710298,
  69876922677, 69859532106, 69841538725, 69822942673, 69803744092, 69783943123, 69763539908, 69742534589, 69720927309, 69698718211,
  69675907438, 69652495133, 69628481438, 69603866495, 69578650445, 69552833430, 69526415589, 69499397061, 69471777984, 69443558495,
  69414738729, 69385318820, 69355298900, 69324679099, 69293459546, 69261640366, 69229221687, 69196203639, 69162586349, 69128369941,
  69093554536, 69058140251, 69022127200, 68985515493, 68948305236, 68910496533, 68872089486, 68833084190, 68793480736, 68753279210,
  68712479693, 68671082261, 68629086984, 68586493928, 68543303151, 68499514707, 68455128643, 68410145001, 68364563815, 68318385113,
  68271608916, 68224235240, 68176264095, 68127695482, 68078529394, 68028765817, 67978404728, 67927446095, 67875889879, 67823736031,
  67770984492, 67717635194, 67663688060, 67609143002, 67553999923, 67498258713, 67441919254, 67384981416, 67327445056, 67269310021,
  67210576145, 67151243248, 67091311138, 67030779610, 66969648445, 66907917409, 66845586255, 66782654719, 66719122522, 66654989369,
  66590254949, 66524918933, 66458980975, 66392440710, 66325297753, 66257551702, 66189202132, 66120248600, 66050690639, 65980527760,
  65909759451, 65838385174, 65766404366, 65693816437, 65620620770, 65546816718, 65472403604, 65397380719, 65321747321, 65245502632,
  65168645837, 65091176082, 65013092471, 64934394065, 64855079876, 64775148866, 64694599945, 64613431963, 64531643707, 64449233895,
  64366201170, 64282544090, 64198261118, 64113350608, 64027810782, 63941643061, 63854848847, 63767429886, 63679388074, 63590724740,
  63501441194, 63411538704, 63321018545, 63229881972, 63138130222, 63045764514, 62952786022, 62859195929, 62764995398, 62670185574,
  62574767583, 62478742507, 62382111382, 62284875279, 62187035306, 62088592441, 61989547618, 61889901862, 61789656151, 61688811472,
  61587368936, 61485329434, 61382693811, 61279462923, 61175637663, 61071218847, 60966207272, 60860603717, 60754408941, 60647623683,
  60540248694, 60432284704, 60323732395, 60214592428, 60104865476, 59994552191, 59883653270, 59772169325, 59660100854, 59547448399,
  59434212480, 59320394149, 59205993427, 59091010805, 58975446756, 58859301730, 58742576157, 58625270446, 58507384985, 58388920141,
  58269876224, 58150253558, 58030052446, 57909273167, 57787915979, 57665981119, 57543468763, 57420379103, 57296712307, 57172468520,
  57047647864, 56922250400, 56796276203, 56669725325, 56542597794, 56414893612, 56286612757, 56157755184, 56028320820, 55898309528,
  55767721185, 55636555643, 55504812727, 55372492236, 55239593942, 55106118105, 54972065386, 54837435376, 54702227724, 54566441963,
  54430077595, 54293134184, 54155611171, 54017507967, 53878824511, 53739560145, 53599714181, 53459285897, 53318274538, 53176679313,
  53034499398, 52891734034, 52748382324, 52604443335, 52459916096, 52314799703, 52169093107, 52022795220, 51875905022, 51728421341,
  51580343301, 51431669756, 51282399400, 51132530882, 50982062803, 50830993719, 50679322257, 50527046872, 50374165966, 50220677890,
  50066580939, 49911873486, 49756553712, 49600619740, 49444069632, 49286901588, 49129113648, 48970703480, 48811669002, 48652007989,
  48491718011, 48330796805, 48169241766, 48007050513, 47844220241, 47680748287, 47516631833, 47351867955, 47186453654, 47020385803,
  46853661146, 46686276333, 46518227895, 46349512239, 46180125653, 46010064257, 45839324169, 45667901205, 45495791018, 45322989088,
  45149490712, 44975290988, 44800384810, 44624766844, 44448431520, 44271373010, 44093585276, 43915061892, 43735796104, 43555780804,
  43375008491, 43193471233, 43011160623, 42828067721, 42644183016, 42459496280, 42273996512, 42087671817, 41900509251, 41712494626,
  41523612228, 41333844463, 41143171325, 40951568740, 40759578354, 40567198427, 40374488798, 40181476712, 39988067749, 39794260106,
  39600047694, 39405432939, 39210413981, 39014988939, 38819155914, 38622908597, 38426249440, 38229176483, 38031687743, 37833781219,
  37635450366, 37436688553, 37237502824, 37037900305, 36837860384, 36637376203, 36436464310, 36235117812, 36033339249, 35831150311,
  35628515222, 35425426838, 35221887651, 35017905088, 34813466944, 34608570789, 34403214154, 34197394563, 33991109495, 33784361504,
  33577148042, 33369461355, 33161298787, 32952662926, 32743551083, 32533971179, 32323909831, 32113348053, 31902293783, 31690744138,
  31478789810, 31266256496, 31053224479, 30839690745, 30625652237, 30411105858, 30196048466, 29980476876, 29764387859, 29547772236,
  29330632591, 29112965553, 28894767702, 28676035566, 28456765622, 28236948105, 28016585583, 27795674371, 27574210740, 27352190878,
  27129604458, 26906454036, 26682735643, 26458445220, 26233578654, 26008131765, 25782100306, 25555479956, 25328259395, 25100441092,
  24872020504, 24642993008, 24413353898, 24183098387, 23952309376, 23721055238, 23489154628, 23256617154, 23023422530, 22789565250,
  22555055095, 22319870971, 22084007078, 21847552526, 21610406116, 21372561660, 21134012875, 20894753316, 20654776420, 20414075501,
  20172660850, 19930508295, 19687610707, 19443960761, 19199569003, 18954409744, 18708475184, 18461776021, 18214285308, 17966052228,
  17717029910, 17467190089, 17216523747, 16965021595, 16712674125, 16459492434, 16205445597, 15950523320, 15694715049, 15438009888,
  15180419134, 14921908757, 14662466885, 14402081313, 14140773765, 13878515072, 13615239833, 13350988576, 13085734807, 12819441391,
  12552134164, 12283752941, 12014333122, 11743800285, 11472175604, 11199430258, 10925543394, 10650499070, 10374272978, 10096839605,
  9818180015, 9538270533, 9257086616, 8974604494, 8690791806, 8405644463, 8119107077, 7831147758, 7541732882, 7250826643,
  6958390769, 6664385395, 6368766873, 6071489675, 5772504349, 5471769323, 5169212594, 4864772204, 4558380947, 4249965095,
  3939443724, 3626728131, 3311719431, 2994311672, 2674373283, 2351762701, 2026317056, 1697845740, 1366124799, 1030880425,
  691777257, 348387667, 0]

private def c171_out : List Nat :=
[0, 287801928, 575007972, 861618118, 1147632352, 1433050661, 1717873032, 2002099451, 2285729906, 2568764382,
  2851202867, 3133045347, 3414291809, 3694942240, 3974996627, 4254454956, 4533317215, 4811583390, 5089253468, 5366327437,
  5642805283, 5918686993, 6193972555, 6468661956, 6742755182, 7016252222, 7289153062, 7561457689, 7833166091, 8104278256,
  8374794170, 8644713821, 8914037197, 9182764285, 9450895073, 9718429548, 9985367699, 10251709512, 10517454976, 10782604078,
  11047156807, 11311113150, 11574473095, 11837236630, 12099403743, 12360974423, 12621948657, 12882326434, 13142107742, 13401292570,
  13659880906, 13917872738, 14175268055, 14432066845, 14688269098, 14943874801, 15198883944, 15453296516, 15707112505, 15960331900,
  16212954691, 16464980866, 16716410415, 16967243326, 17217479589, 17467119194, 17716162130, 17964608386, 18212457952, 18459710817,
  18706366971, 18952426404, 19197889106, 19442755067, 19687024276, 19930696724, 20173772400, 20416251295, 20658133399, 20899418702,
  21140107195, 21380198868, 21619693711, 21858591715, 22096892870, 22334597168, 22571704599, 22808215153, 23044128822, 23279445596,
  23514165466, 23748288424, 23981814460, 24214743565, 24447075731, 24678810949, 24909949210, 25140490505, 25370434826, 25599782163,
  25828532509, 26056685855, 26284242192, 26511201512, 26737563806, 26963329066, 27188497283, 27413068449, 27637042555, 27860419593,
  28083199555, 28305382432, 28526968216, 28747956898, 28968348470, 29188142923, 29407340249, 29625940440, 29843943486, 30061349380,
  30278158112, 30494369674, 30709984058, 30925001254, 31139421254, 31353244049, 31566469630, 31779097988, 31991129115, 32202563001,
  32413399638, 32623639016, 32833281126, 33042325959, 33250773506, 33458623758, 33665876706, 33872532340, 34078590651, 34284051630,
  34488915268, 34693181555, 34896850482, 35099922039, 35302396217, 35504273007, 35705552399, 35906234384, 36106318953, 36305806096,
  36504695803, 36702988065, 36900682873, 37097780218, 37294280090, 37490182480, 37685487378, 37880194776, 38074304664, 38267817033,
  38460731873, 38653049176, 38844768932, 39035891133, 39226415770, 39416342833, 39605672314, 39794404204, 39982538495, 40170075178,
  40357014244, 40543355685, 40729099493, 40914245659, 41098794176, 41282745035, 41466098228, 41648853748, 41831011587, 42012571737,
  42193534190, 42373898940, 42553665979, 42732835300, 42911406896, 43089380760, 43266756886, 43443535267, 43619715896, 43795298768,
  43970283876, 44144671214, 44318460777, 44491652559, 44664246554, 44836242757, 45007641163, 45178441767, 45348644564, 45518249550,
  45687256720, 45855666070, 46023477595, 46190691292, 46357307157, 46523325187, 46688745378, 46853567726, 47017792229, 47181418884,
  47344447689, 47506878640, 47668711736, 47829946974, 47990584353, 48150623871, 48310065526, 48468909317, 48627155242, 48784803301,
  48941853492, 49098305815, 49254160270, 49409416856, 49564075573, 49718136421, 49871599400, 50024464510, 50176731751, 50328401125,
  50479472631, 50629946271, 50779822046, 50929099956, 51077780003, 51225862188, 51373346513, 51520232979, 51666521588, 51812212341,
  51957305241, 52101800289, 52245697486, 52388996835, 52531698338, 52673801997, 52815307814, 52956215790, 53096525928, 53236238230,
  53375352698, 53513869334, 53651788140, 53789109118, 53925832269, 54061957595, 54197485098, 54332414779, 54466746639, 54600480680,
  54733616903, 54866155308, 54998095896, 55129438667, 55260183622, 55390330760, 55519880081, 55648831584, 55777185267, 55904941130,
  56032099170, 56158659385, 56284621773, 56409986330, 56534753052, 56658921936, 56782492976, 56905466167, 57027841502, 57149618975,
  57270798578, 57391380303, 57511364141, 57630750081, 57749538113, 57867728226, 57985320407, 58102314644, 58218710924, 58334509234,
  58449709560, 58564311888, 58678316203, 58791722490, 58904530735, 59016740923, 59128353038, 59239367065, 59349782989, 59459600795,
  59568820468, 59677441992, 59785465352, 59892890533, 59999717521, 60105946301, 60211576859, 60316609180, 60421043251, 60524879059,
  60628116590, 60730755832, 60832796772, 60934239399, 61035083701, 61135329667, 61234977287, 61334026551, 61432477450, 61530329974,
  61627584116, 61724239867, 61820297221, 61915756171, 62010616711, 62104878836, 62198542541, 62291607823, 62384074678, 62475943104,
  62567213099, 62657884661, 62747957791, 62837432488, 62926308754, 63014586591, 63102266001, 63189346987, 63275829553, 63361713704,
  63446999445, 63531686783, 63615775724, 63699266276, 63782158448, 63864452248, 63946147687, 64027244775, 64107743524, 64187643945,
  64266946052, 64345649858, 64423755377, 64501262624, 64578171614, 64654482364, 64730194891, 64805309212, 64879825346, 64953743311,
  65027063127, 65099784813, 65171908390, 65243433880, 65314361304, 65384690684, 65454422043, 65523555405, 65592090794, 65660028234,
  65727367749, 65794109365, 65860253108, 65925799004, 65990747079, 66055097361, 66118849876, 66182004652, 66244561717, 66306521098,
  66367882824, 66428646923, 66488813423, 66548382353, 66607353741, 66665727616, 66723504007, 66780682942, 66837264449, 66893248557,
  66948635294, 67003424687, 67057616764, 67111211553, 67164209080, 67216609373, 67268412457, 67319618358, 67370227101, 67420238710,
  67469653209, 67518470622, 67566690971, 67614314277, 67661340561, 67707769843, 67753602142, 67798837475, 67843475859, 67887517309,
  67930961839, 67973809462, 68016060190, 68057714032, 68098770997, 68139231092, 68179094321, 68218360688, 68257030194, 68295102838,
  68332578618, 68369457529, 68405739563, 68441424711, 68476512962, 68511004300, 68544898709, 68578196168, 68610896655, 68643000144,
  68674506605, 68705416007, 68735728313, 68765443484, 68794561477, 68823082244, 68851005735, 68878331893, 68905060659, 68931191969,
  68956725753, 68981661936, 69006000439, 69029741176, 69052884055, 69075428979, 69097375844, 69118724539, 69139474946, 69159626939,
  69179180384, 69198135138, 69216491048, 69234247971, 69251405772, 69267964326, 69283923517, 69299283242, 69314043405, 69328203919,
  69341764704, 69354725688, 69367086806, 69378848001, 69390009223, 69400570429, 69410531583, 69419892655, 69428653623, 69436814471,
  69444375188, 69451335771, 69457696222, 69463456548, 69468616764, 69473176888, 69477136945, 69480496965, 69483256983, 69485417041,
  69486977185, 69487937465, 69488297937, 69488058660, 69487219699, 69485781121, 69483742999, 69481105409, 69477868430, 69474032146,
  69469596644, 69464562015, 69458928351, 69452695750, 69445864311, 69438434137, 69430405334, 69421778011, 69412552277, 69402728245,
  69392306033, 69381285759, 69369667541, 69357451501, 69344637761, 69331226446, 69317217682, 69302611597, 69287408319, 69271607978,
  69255210704, 69238216629, 69220625885, 69202438604, 69183654920, 69164274966, 69144298876, 69123726783, 69102558821, 69080795123,
  69058435822, 69035481050, 69011930939, 68987785620, 68963045223, 68937709877, 68911779709, 68885254847, 68858135415, 68830421537,
  68802113334, 68773210927, 68743714433, 68713623968, 68682939648, 68651661593, 68619789919, 68587324739, 68554266164, 68520614299,
  68486369248, 68451531110, 68416099979, 68380075950, 68343459112, 68306249550, 68268447343, 68230052567, 68191065292, 68151485582,
  68111313497, 68070549090, 68029192410, 67987243499, 67944702394, 67901569124, 67857843713, 67813526178, 67768616530, 67723114773,
  67677020906, 67630334919, 67583056795, 67535186508, 67486724024, 67437669302, 67388022291, 67337782931, 67286951153, 67235526879,
  67183510020, 67130900479, 67077698148, 67023902907, 66969514627, 66914533169, 66858958380, 66802790096, 66746028141, 66688672327,
  66630722451, 66572178299, 66513039642, 66453306237, 66392977827, 66332054140, 66270534888, 66208419767, 66145708457, 66082400621,
  66018495904, 65953993933, 65888894315, 65823196640, 65756900476, 65690005372, 65622510853, 65554416424, 65485721566, 65416425734,
  65346528359, 65276028845, 65204926569, 65133220878, 65060911090, 64987996491, 64914476334, 64840349837, 64765616181, 64690274509,
  64614323921, 64537763475, 64460592182, 64382809002, 64304412843, 64225402555, 64145776926, 64065534674, 63984674444, 63903194796,
  63821094196, 63738371003, 63655023446, 63571052919, 63486460796, 63401248435, 63315417534, 63228969942, 63141906945, 63054229810,
  62965939761, 62877038030, 62787525830, 62697404356, 62606674786, 62515338252, 62423395896, 62330848841, 62237698192, 62143945035,
  62049590412, 61954635320, 61859080792, 61762927896, 61666177573, 61568830719, 61470888321, 61372351320, 61273220667, 61173497434,
  61073182477, 60972276605, 60870780638, 60768695434, 60666021774, 60562760421, 60458912119, 60354477594, 60249457551, 60143852708,
  60037663762, 59930891361, 59823536135, 59715598724, 59607079749, 59497979874, 59388299681, 59278039637, 59167200253, 59055782019,
  58943785955, 58831212053, 58718060776, 58604332567, 58490027848, 58375147020, 58259690464, 58143658539, 58027051585, 57909869884,
  57792113734, 57673783409, 57554879163, 57435401228, 57315349813, 57194725071, 57073527166, 56951756242, 56829412420, 56706495796,
  56583006408, 56458944306, 56334309519, 56209102050, 56083321879, 55956968961, 55830043227, 55702544583, 55574472870, 55445827943,
  55316609632, 55186817741, 55056452048, 54925512304, 54793998746, 54661912009, 54529251665, 54396017344, 54262208559, 54127824795,
  53992865596, 53857330386, 53721218558, 53584530030, 53447264129, 53309420149, 53170997351, 53031994964, 52892412183, 52752248167,
  52611502142, 52470173196, 52328260381, 52185762711, 52042679269, 51899008992, 51754750778, 51609903594, 51464466255, 51318437871,
  51171817283, 51024603173, 50876794179, 50728388892, 50579385856, 50429783687, 50279580830, 50128775679, 49977366574, 49825351802,
  49672729726, 49519498520, 49365656299, 49211201117, 49056131167, 48900444482, 48744138724, 48587211805, 48429661495, 48271485360,
  48112681131, 47953246201, 47793178184, 47632474274, 47471131804, 47309147955, 47146519802, 46983244344, 46819318455, 46654738879,
  46489502269, 46323605157, 46157043952, 45989814947, 45821914266, 45653338031, 45484082065, 45314142027, 45143513405, 44972191505,
  44800171435, 44627448101, 44454016181, 44279870119, 44105004103, 43929412110, 43753087733, 43576024239, 43398214542, 43219651166,
  43040326206, 42860231283, 42679357490, 42497695353, 42315234682, 42131964521, 41947873024, 41762947300, 41577173224, 41390535152,
  41203015571, 41014594569, 40825248189, 40635515740, 40445395490, 40254885699, 40064046206, 39872904257, 39681365430, 39489427923,
  39297085648, 39104341029, 38911192207, 38717637301, 38523674412, 38329297231, 38134508210, 37939305389, 37743686785, 37547650397,
  37351189680, 37154298003, 36956982410, 36759250027, 36561080242, 36362466198, 36163424441, 35963948080, 35764039653, 35563720851,
  35362955898, 35161737650, 34960068599, 34757956172, 34555388164, 34352362145, 34148875647, 33944926192, 33740511260, 33535633405,
  33330290079, 33124473528, 32918181096, 32711415371, 32504173664, 32296463896, 32088272684, 31879581042, 31670396908, 31460717399,
  31250633207, 31039970029, 30828808149, 30617144551, 30404976179, 30192299936, 29979112680, 29765411226, 29551192345, 29336446858,
  29121177350, 28905380448, 28689052733, 28472190733, 28254790925, 28036843544, 27818351158, 27599310082, 27379716587, 27159566861,
  26938850577, 26717570291, 26495722035, 26273301748, 26050305318, 25826728565, 25602567242, 25377817028, 25152466603, 24926518437,
  24699967986, 24472810626, 24245041652, 24016656277, 23787737402, 23558353400, 23328322926, 23097655588, 22866331100, 22634343956,
  22401703937, 22168389949, 21934396192, 21699811776, 21464535502, 21228561182, 20991882533, 20754493110, 20516386350, 20277555567,
  20038011052, 19797728633, 19556701181, 19314921371, 19072399749, 18829110626, 18585046202, 18340217175, 18094596598, 17848233654,
  17601081472, 17353111787, 17104315581, 16854683565, 16604206231, 16352894676, 16100717975, 15847665835, 15593727700, 15338892675,
  15083172057, 14826531816, 14568960080, 14310444644, 14051007232, 13790618675, 13529213572, 13266832451, 13003448819, 12739025539,
  12473588448, 12207077361, 11939527678, 11670864978, 11401110433, 11130235224, 10858218496, 10585044308, 10310688352, 10035125115,
  9758335661, 9480296315, 9200982534, 8920370548, 8638427996, 8355150789, 8070483539, 7784394356, 7496849616, 7207813513,
  6917247775, 6625112537, 6331364151, 6035957089, 5738841899, 5439977010, 5139290417, 4836720163, 4532199042, 4225653326,
  3917002091, 3606156635, 3293018071, 2977480448, 2659412195, 2338671749, 2015096240, 1688495060, 1358644255, 1025270017,
  688036985, 346517531, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 962 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 832 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117877362 118791140 1000000 tailC_130_1024 832 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 759355135530 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    759355135530 * 913778 ^ 300 ≤ 2 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 962, (runPrimalTours 962 130 1024 300 (gsInitList180 962)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 962) (b := 130) (epsP := 1024) (s_sub_b := 832) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117877362) (bp := 118791140) (p := 913778) (q := 1000000)
    (D := 1000000000) (A := 759355135530) (B := 2) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 962 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 792) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 962 170 44000 6 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 792) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 962 170 44000 20 u130 = c170_out := by
  have ha0 : runPrimalTours 962 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 962 170 44000 20 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 962 170 44000 t u130) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 962 170 44000 14 6 u130).trans
        ((congrArg (runPrimalTours 962 170 44000 6) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 962 171 44000 7 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 791) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 962 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 962 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 286424006 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 962 W14_D_FIN W14_EPS_172 (runCone 962 w14OuterCone c171_out) = 286424006 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 286424006 D24 (50954363 * 50954363) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 962 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 962 962 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 962 962 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 962, (gsSchedUQ24_180 962 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 962 w14OuterStages = (runPrimalTours 962 171 W14_EPS_172 7 (runPrimalTours 962 170 W14_EPS_172 20 (runPrimalTours 962 130 W14_EPS_PRE 300 (gsInitList180 962)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 962 w14OuterStages = (runPrimalTours 962 171 44000 7 (runPrimalTours 962 170 44000 20 (runPrimalTours 962 130 1024 300 (gsInitList180 962)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 962, (runPrimalTours 962 170 44000 20 (runPrimalTours 962 130 1024 300 (gsInitList180 962))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 962 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 962) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 962) (le_refl 962)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 962) (le_refl 962)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 286424006 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 962 W14_D_FIN W14_EPS_172
            (runCone 962 w14OuterCone (gsSchedUQ24_180 962 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 962 W14_D_FIN W14_EPS_172 (runCone 962 w14OuterCone c171_out) := hmono_n
      _ = 286424006 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((286424006 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((50954363 * 50954363 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
