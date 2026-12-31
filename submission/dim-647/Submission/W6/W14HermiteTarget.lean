import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 647` Hermite Multiplier (`gamma = 3098474 / 10000 = 309.847400`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x8 -> 171x4 -> 172x16` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `192470885` (`gamma_exact = 309.847229 <= 309.847400`).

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
def W14_GAMMA_NUM : Nat := 3098474
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 8 W14_EPS_172
  , .primal 171 4 W14_EPS_172
  , .primal 172 16 W14_EPS_172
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
[0, 1631723648, 3258395520, 4880015616, 6496583936, 8108100480, 9714565248, 11315978240, 12912339456, 14503648896,
  16089906560, 17671112448, 19247266560, 20818368896, 22384419456, 23945418240, 25501365248, 27052260480, 28598103936, 30138895616,
  31674635520, 33205323648, 34730960000, 36251544576, 37767077376, 39277558400, 40782987648, 42283365120, 43778690816, 45268964736,
  46754186880, 48234357248, 49709475840, 51179542656, 52644557696, 54104520960, 55559432448, 57009292160, 58454100096, 59893856256,
  61328560640, 62758213248, 64182814080, 65602363136, 67016860416, 68426305920, 69830699648, 71230041600, 72624331776, 74013570176,
  75397756800, 76776891648, 78150974720, 79520006016, 80883985536, 82242913280, 83596789248, 84945613440, 86289385856, 87628106496,
  88961775360, 90290392448, 91613957760, 92932471296, 94245933056, 95554343040, 96857701248, 98156007680, 99449262336, 100737465216,
  102020616320, 103298715648, 104571763200, 105839758976, 107102702976, 108360595200, 109613435648, 110861224320, 112103961216, 113341646336,
  114574279680, 115801861248, 117024391040, 118241869056, 119454295296, 120661669760, 121863992448, 123061263360, 124253482496, 125440649856,
  126622765440, 127799829248, 128971841280, 130138801536, 131300710016, 132457566720, 133609371648, 134756124800, 135897826176, 137034475776,
  138166073600, 139292619648, 140414113920, 141530556416, 142641947136, 143748286080, 144849573248, 145945808640, 147036992256, 148123124096,
  149204204160, 150280232448, 151351208960, 152417133696, 153478006656, 154533827840, 155584597248, 156630314880, 157670980736, 158706594816,
  159737157120, 160762667648, 161783126400, 162798533376, 163808888576, 164814192000, 165814443648, 166809643520, 167799791616, 168784887936,
  169764932480, 170739925248, 171709866240, 172674755456, 173634592896, 174589378560, 175539112448, 176483794560, 177423424896, 178358003456,
  179287530240, 180212005248, 181131428480, 182045799936, 182955119616, 183859387520, 184758603648, 185652768000, 186541880576, 187425941376,
  188304950400, 189178907648, 190047813120, 190911666816, 191770468736, 192624218880, 193472917248, 194316563840, 195155158656, 195988701696,
  196817192960, 197640632448, 198459020160, 199272356096, 200080640256, 200883872640, 201682053248, 202475182080, 203263259136, 204046284416,
  204824257920, 205597179648, 206365049600, 207127867776, 207885634176, 208638348800, 209386011648, 210128622720, 210866182016, 211598689536,
  212326145280, 213048549248, 213765901440, 214478201856, 215185450496, 215887647360, 216584792448, 217276885760, 217963927296, 218645917056,
  219322855040, 219994741248, 220661575680, 221323358336, 221980089216, 222631768320, 223278395648, 223919971200, 224556494976, 225187966976,
  225814387200, 226435755648, 227052072320, 227663337216, 228269550336, 228870711680, 229466821248, 230057879040, 230643885056, 231224839296,
  231800741760, 232371592448, 232937391360, 233498138496, 234053833856, 234604477440, 235150069248, 235690609280, 236226097536, 236756534016,
  237281918720, 237802251648, 238317532800, 238827762176, 239332939776, 239833065600, 240328139648, 240818161920, 241303132416, 241783051136,
  242257918080, 242727733248, 243192496640, 243652208256, 244106868096, 244556476160, 245001032448, 245440536960, 245874989696, 246304390656,
  246728739840, 247148037248, 247562282880, 247971476736, 248375618816, 248774709120, 249168747648, 249557734400, 249941669376, 250320552576,
  250694384000, 251063163648, 251426891520, 251785567616, 252139191936, 252487764480, 252831285248, 253169754240, 253503171456, 253831536896,
  254154850560, 254473112448, 254786322560, 255094480896, 255397587456, 255695642240, 255988645248, 256276596480, 256559495936, 256837343616,
  257110139520, 257377883648, 257640576000, 257898216576, 258150805376, 258398342400, 258640827648, 258878261120, 259110642816, 259337972736,
  259560250880, 259777477248, 259989651840, 260196774656, 260398845696, 260595864960, 260787832448, 260974748160, 261156612096, 261333424256,
  261505184640, 261671893248, 261833550080, 261990155136, 262141708416, 262288209920, 262429659648, 262566057600, 262697403776, 262823698176,
  262944940800, 263061131648, 263172270720, 263278358016, 263379393536, 263475377280, 263566309248, 263652189440, 263733017856, 263808794496,
  263879519360, 263945192448, 264005813760, 264061383296, 264111901056, 264157367040, 264197781248, 264233143680, 264263454336, 264288713216,
  264308920320, 264324075648, 264334179200, 264339230976, 264339230976, 264334179200, 264324075648, 264308920320, 264288713216, 264263454336,
  264233143680, 264197781248, 264157367040, 264111901056, 264061383296, 264005813760, 263945192448, 263879519360, 263808794496, 263733017856,
  263652189440, 263566309248, 263475377280, 263379393536, 263278358016, 263172270720, 263061131648, 262944940800, 262823698176, 262697403776,
  262566057600, 262429659648, 262288209920, 262141708416, 261990155136, 261833550080, 261671893248, 261505184640, 261333424256, 261156612096,
  260974748160, 260787832448, 260595864960, 260398845696, 260196774656, 259989651840, 259777477248, 259560250880, 259337972736, 259110642816,
  258878261120, 258640827648, 258398342400, 258150805376, 257898216576, 257640576000, 257377883648, 257110139520, 256837343616, 256559495936,
  256276596480, 255988645248, 255695642240, 255397587456, 255094480896, 254786322560, 254473112448, 254154850560, 253831536896, 253503171456,
  253169754240, 252831285248, 252487764480, 252139191936, 251785567616, 251426891520, 251063163648, 250694384000, 250320552576, 249941669376,
  249557734400, 249168747648, 248774709120, 248375618816, 247971476736, 247562282880, 247148037248, 246728739840, 246304390656, 245874989696,
  245440536960, 245001032448, 244556476160, 244106868096, 243652208256, 243192496640, 242727733248, 242257918080, 241783051136, 241303132416,
  240818161920, 240328139648, 239833065600, 239332939776, 238827762176, 238317532800, 237802251648, 237281918720, 236756534016, 236226097536,
  235690609280, 235150069248, 234604477440, 234053833856, 233498138496, 232937391360, 232371592448, 231800741760, 231224839296, 230643885056,
  230057879040, 229466821248, 228870711680, 228269550336, 227663337216, 227052072320, 226435755648, 225814387200, 225187966976, 224556494976,
  223919971200, 223278395648, 222631768320, 221980089216, 221323358336, 220661575680, 219994741248, 219322855040, 218645917056, 217963927296,
  217276885760, 216584792448, 215887647360, 215185450496, 214478201856, 213765901440, 213048549248, 212326145280, 211598689536, 210866182016,
  210128622720, 209386011648, 208638348800, 207885634176, 207127867776, 206365049600, 205597179648, 204824257920, 204046284416, 203263259136,
  202475182080, 201682053248, 200883872640, 200080640256, 199272356096, 198459020160, 197640632448, 196817192960, 195988701696, 195155158656,
  194316563840, 193472917248, 192624218880, 191770468736, 190911666816, 190047813120, 189178907648, 188304950400, 187425941376, 186541880576,
  185652768000, 184758603648, 183859387520, 182955119616, 182045799936, 181131428480, 180212005248, 179287530240, 178358003456, 177423424896,
  176483794560, 175539112448, 174589378560, 173634592896, 172674755456, 171709866240, 170739925248, 169764932480, 168784887936, 167799791616,
  166809643520, 165814443648, 164814192000, 163808888576, 162798533376, 161783126400, 160762667648, 159737157120, 158706594816, 157670980736,
  156630314880, 155584597248, 154533827840, 153478006656, 152417133696, 151351208960, 150280232448, 149204204160, 148123124096, 147036992256,
  145945808640, 144849573248, 143748286080, 142641947136, 141530556416, 140414113920, 139292619648, 138166073600, 137034475776, 135897826176,
  134756124800, 133609371648, 132457566720, 131300710016, 130138801536, 128971841280, 127799829248, 126622765440, 125440649856, 124253482496,
  123061263360, 121863992448, 120661669760, 119454295296, 118241869056, 117024391040, 115801861248, 114574279680, 113341646336, 112103961216,
  110861224320, 109613435648, 108360595200, 107102702976, 105839758976, 104571763200, 103298715648, 102020616320, 100737465216, 99449262336,
  98156007680, 96857701248, 95554343040, 94245933056, 92932471296, 91613957760, 90290392448, 88961775360, 87628106496, 86289385856,
  84945613440, 83596789248, 82242913280, 80883985536, 79520006016, 78150974720, 76776891648, 75397756800, 74013570176, 72624331776,
  71230041600, 69830699648, 68426305920, 67016860416, 65602363136, 64182814080, 62758213248, 61328560640, 59893856256, 58454100096,
  57009292160, 55559432448, 54104520960, 52644557696, 51179542656, 49709475840, 48234357248, 46754186880, 45268964736, 43778690816,
  42283365120, 40782987648, 39277558400, 37767077376, 36251544576, 34730960000, 33205323648, 31674635520, 30138895616, 28598103936,
  27052260480, 25501365248, 23945418240, 22384419456, 20818368896, 19247266560, 17671112448, 16089906560, 14503648896, 12912339456,
  11315978240, 9714565248, 8108100480, 6496583936, 4880015616, 3258395520, 1631723648, 0]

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
[0, 233282028, 465844585, 697687671, 928811287, 1159215434, 1388900112, 1617865321, 1846111062, 2073637335,
  2300444140, 2526531476, 2751899343, 2976547740, 3200476667, 3423686123, 3646176106, 3867946615, 4088997649, 4309329206,
  4528941285, 4747833884, 4966007000, 5183460632, 5400194777, 5616209432, 5831504596, 6046080265, 6259936437, 6473073109,
  6685490277, 6897187939, 7108166092, 7318424733, 7527963858, 7736783465, 7944883549, 8152264108, 8358925139, 8564866638,
  8770088601, 8974591026, 9178373909, 9381437248, 9583781039, 9785405279, 9986309965, 10186495094, 10385960663, 10584706670,
  10782733112, 10980039987, 11176627292, 11372495025, 11567643185, 11762071769, 11955780776, 12148770205, 12341040054, 12532590322,
  12723421009, 12913532114, 13102923636, 13291595576, 13479547934, 13666780710, 13853293904, 14039087518, 14224161553, 14408516010,
  14592150891, 14775066198, 14957261933, 15138738099, 15319494698, 15499531734, 15678849210, 15857447130, 16035325498, 16212484318,
  16388923594, 16564643331, 16739643535, 16913924210, 17087485362, 17260326997, 17432449121, 17603851740, 17774534861, 17944498490,
  18113742635, 18282267302, 18450072499, 18617158233, 18783524512, 18949171343, 19114098734, 19278306693, 19441795229, 19604564349,
  19766614061, 19927944373, 20088555294, 20248446831, 20407618993, 20566071787, 20723805221, 20880819303, 21037114040, 21192689439,
  21347545507, 21501682251, 21655099677, 21807797790, 21959776596, 22111036100, 22261576307, 22411397220, 22560498842, 22708881176,
  22856544223, 23003487984, 23149712459, 23295217647, 23440003546, 23584070153, 23727417464, 23870045472, 24011954171, 24153143552,
  24293613604, 24433364316, 24572395674, 24710707662, 24848300265, 24985173465, 25121327243, 25256761580, 25391476455, 25525471848,
  25658747737, 25791304100, 25923140915, 26054258160, 26184655812, 26314333849, 26443292248, 26571530988, 26699050046, 26825849401,
  26951929031, 27077288916, 27201929036, 27325849372, 27449049905, 27571530618, 27693291493, 27814332514, 27934653667, 28054254937,
  28173136311, 28291297778, 28408739326, 28525460947, 28641462632, 28756744374, 28871306167, 28985148007, 29098269890, 29210671815,
  29322353782, 29433315792, 29543557847, 29653079952, 29761882112, 29869964334, 29977326627, 30083969001, 30189891468, 30295094041,
  30399576734, 30503339564, 30606382548, 30708705706, 30810309058, 30911192625, 31011356431, 31110800501, 31209524861, 31307529537,
  31404814558, 31501379953, 31597225753, 31692351989, 31786758694, 31880445902, 31973413647, 32065661964, 32157190890, 32248000461,
  32338090715, 32427461689, 32516113423, 32604045955, 32691259325, 32777753573, 32863528738, 32948584860, 33032921979, 33116540135,
  33199439368, 33281619717, 33363081220, 33443823917, 33523847845, 33603153041, 33681739541, 33759607381, 33836756595, 33913187215,
  33988899273, 34063892799, 34138167822, 34211724368, 34284562461, 34356682124, 34428083377, 34498766238, 34568730722, 34637976841,
  34706504604, 34774314017, 34841405083, 34907777801, 34973432166, 35038368169, 35102585796, 35166085030, 35228865848, 35290928222,
  35352272120, 35412897502, 35472804324, 35531992534, 35590462075, 35648212882, 35705244883, 35761557998, 35817152139, 35872027208,
  35926183099, 35979619697, 36032336875, 36084334496, 36135612410, 36186170457, 36236008462, 36285126236, 36333523575, 36381200259,
  36428156050, 36474390727, 36519904088, 36564695949, 36608766142, 36652114513, 36694740926, 36736645266, 36777827427, 36818287318,
  36858024863, 36897039999, 36935332679, 36972902867, 37009750540, 37045875689, 37081278316, 37115958435, 37149916070, 37183151258,
  37215664045, 37247454488, 37278522654, 37308868618, 37338492465, 37367394289, 37395574192, 37423032284, 37449768683, 37475783513,
  37501076906, 37525649000, 37549499940, 37572629876, 37595038965, 37616727367, 37637695248, 37657942778, 37677470131, 37696277485,
  37714365022, 37731732932, 37748381416, 37764310678, 37779520923, 37794012356, 37807785182, 37820839609, 37833175842, 37844794087,
  37855694553, 37865877447, 37875342976, 37884091344, 37892122751, 37899437395, 37906035470, 37911917168, 37917082676, 37921532178,
  37925265851, 37928283869, 37930586400, 37932173605, 37933045642, 37933202660, 37932644805, 37931372216, 37929385024, 37926683352,
  37923267313, 37919137012, 37914292543, 37908733992, 37902461433, 37895474929, 37887774531, 37879360279, 37870232201, 37860390311,
  37849834610, 37838565086, 37826581713, 37813884449, 37800473235, 37786347998, 37771508646, 37755955070, 37739687143, 37722704719,
  37705007632, 37686595697, 37667468706, 37647626430, 37627068617, 37605794992, 37583805255, 37561099080, 37537676116, 37513535982,
  37488678270, 37463102543, 37436808332, 37409795138, 37382062426, 37353609627, 37324436135, 37294541305, 37263924453, 37232584851,
  37200521729, 37167734269, 37134221606, 37099982824, 37065016951, 37029322959, 36992899758, 36955746195, 36917861047, 36879243018,
  36839890734, 36799802736, 36758977472, 36717413292, 36675108434, 36632061017, 36588269023, 36543730284, 36498442455, 36452402981,
  36405613985, 36358077636, 36309795981, 36260770906, 36211004344, 36160498191, 36109255026, 36057276068, 36004563143, 35951118040,
  35896942511, 35842038271, 35786406997, 35730050329, 35672969870, 35615167140, 35556643667, 35497400941, 35437440414, 35376763501,
  35315371579, 35253265939, 35190447881, 35126918669, 35062679526, 34997731638, 34932076102, 34865714026, 34798646479, 34730874491,
  34662399053, 34593221114, 34523341586, 34452761338, 34381481148, 34309501805, 34236824058, 34163448614, 34089376139, 34014607256,
  33939143223, 33862985813, 33786135390, 33708592391, 33630357091, 33551429723, 33471810592, 33391499839, 33310497559, 33228804532,
  33146420754, 33063346173, 32979580690, 32895124155, 32809976371, 32724137091, 32637606147, 32550383189, 32462467814, 32373859565,
  32284558070, 32194562764, 32103873024, 32012488315, 31920407900, 31827631425, 31734158178, 31639987236, 31545117614, 31449548262,
  31353278066, 31256306005, 31158630830, 31060251220, 30961165785, 30861373062, 30760871685, 30659660038, 30557736425, 30455099071,
  30351746380, 30247676545, 30142887271, 30037376590, 29931142348, 29824182121, 29716493703, 29608074441, 29498921976, 29389033395,
  29278405970, 29167036772, 29054922736, 28942060696, 28828447325, 28714079126, 28598952483, 28483063626, 28366408625, 28248983398,
  28130783647, 28011805075, 27892042992, 27771492500, 27650148480, 27528005578, 27405058187, 27281300438, 27156726171, 27031328924,
  26905101906, 26778038059, 26650129827, 26521369235, 26391747856, 26261256761, 26129886469, 25997626892, 25864467262, 25730396081,
  25595400931, 25459468406, 25322583955, 25184731681, 25045894098, 24906051765, 24765182838, 24623262406, 24480260773, 24336783491,
  24192838483, 24048412370, 23903486168, 23758067818, 23612154439, 23465836727, 23318940381, 23171545688, 23023649635, 22875249170,
  22726341198, 22576922580, 22426990135, 22276540636, 22125564908, 21974065539, 21822039161, 21669482356, 21516391657, 21362763545,
  21208588257, 21053868366, 20898600191, 20742780006, 20586404003, 20429461859, 20271956135, 20113882866, 19955237996, 19796017417,
  19636216954, 19475832363, 19314859329, 19153286537, 18991116460, 18828344560, 18664966218, 18500976735, 18336371328, 18171232904,
  18005629841, 17839380801, 17672495396, 17504953347, 17336749154, 17167892604, 16998362609, 16828153375, 16657354019, 16485863349,
  16313675184, 16140783248, 15967181104, 15792862195, 15617819845, 15442064351, 15265571550, 15088334321, 14910345348, 14731615186,
  14552118155, 14371846464, 14190810822, 14008984291, 13826416064, 13643059282, 13458885689, 13273886280, 13088051777, 12901372684,
  12713860111, 12525483147, 12336231511, 12146094661, 11955061718, 11763143992, 11570307470, 11376540296, 11181830281, 10986199166,
  10789617802, 10592020806, 10393448727, 10193875091, 9993262784, 9791637665, 9588939574, 9385203935, 9180356353, 8974418029,
  8767360171, 8559161956, 8349807475, 8139272454, 7927531415, 7714565462, 7500350960, 7284863409, 7068079085, 6849965677,
  6630519149, 6409684170, 6187428911, 5963719814, 5738521145, 5511794709, 5283500726, 5053595642, 4822034030, 4588766553,
  4353751763, 4116917798, 3878202858, 3637539915, 3394855448, 3150068767, 2903091446, 2653824924, 2402163641, 2147976502,
  1891122543, 1631439660, 1368738268, 1102795847, 833340735, 560041155, 282476640, 0]

private def eVec130 : List Nat :=
[0, 6627545, 13241151, 19840683, 26426011, 32997000, 39553522, 46095444, 52622636, 59134969,
  65632315, 72114544, 78581530, 85033146, 91469264, 97889760, 104294509, 110683386, 117056267, 123413029,
  129753551, 136077709, 142385383, 148676453, 154950799, 161208301, 167448840, 173672300, 179878563, 186067512,
  192239032, 198393007, 204529322, 210647865, 216748521, 222831179, 228895726, 234942052, 240970045, 246979596,
  252970597, 258942937, 264896511, 270831210, 276746929, 282643561, 288521002, 294379148, 300217894, 306037139,
  311836779, 317616713, 323376841, 329117062, 334837278, 340537388, 346217296, 351876904, 357516116, 363134835,
  368732966, 374310416, 379867089, 385402894, 390917738, 396411529, 401884176, 407335590, 412765680, 418174358,
  423561536, 428927127, 434271044, 439593201, 444893513, 450171895, 455428265, 460662538, 465874632, 471064467,
  476231960, 481377033, 486499605, 491599597, 496676933, 501731535, 506763325, 511772229, 516758171, 521721076,
  526660872, 531577486, 536470844, 541340876, 546187511, 551010678, 555810309, 560586335, 565338688, 570067300,
  574772106, 579453040, 584110036, 588743030, 593351959, 597936760, 602497370, 607033729, 611545775, 616033449,
  620496691, 624935442, 629349645, 633739243, 638104179, 642444396, 646759842, 651050459, 655316196, 659557000,
  663772817, 667963597, 672129288, 676269841, 680385206, 684475333, 688540177, 692579687, 696593819, 700582527,
  704545763, 708483486, 712395649, 716282210, 720143127, 723978358, 727787861, 731571597, 735329524, 739061605,
  742767802, 746448076, 750102390, 753730710, 757332998, 760909221, 764459345, 767983335, 771481161, 774952790,
  778398191, 781817333, 785210188, 788576726, 791916919, 795230739, 798518161, 801779158, 805013706, 808221778,
  811403353, 814558406, 817686916, 820788860, 823864219, 826912972, 829935100, 832930584, 835899406, 838841549,
  841756997, 844645733, 847507743, 850343013, 853151528, 855933277, 858688246, 861416425, 864117802, 866792368,
  869440114, 872061029, 874655108, 877222342, 879762724, 882276250, 884762913, 887222710, 889655637, 892061689,
  894440866, 896793165, 899118585, 901417126, 903688787, 905933571, 908151478, 910342510, 912506671, 914643964,
  916754393, 918837963, 920894679, 922924548, 924927576, 926903771, 928853140, 930775693, 932671437, 934540385,
  936382544, 938197928, 939986547, 941748413, 943483541, 945191942, 946873631, 948528623, 950156933, 951758576,
  953333570, 954881930, 956403675, 957898823, 959367392, 960809401, 962224870, 963613820, 964976270, 966312244,
  967621761, 968904846, 970161520, 971391808, 972595733, 973773320, 974924593, 976049579, 977148303, 978220792,
  979267073, 980287173, 981281120, 982248944, 983190672, 984106334, 984995960, 985859581, 986697227, 987508929,
  988294719, 989054630, 989788694, 990496944, 991179413, 991836135, 992467146, 993072479, 993652169, 994206253,
  994734766, 995237746, 995715229, 996167256, 996593865, 996995098, 997370996, 997721601, 998046956, 998347107,
  998622096, 998871971, 999096778, 999296564, 999471376, 999621264, 999746277, 999846466, 999921880, 999972572,
  999998595, 1000000000, 999976842, 999929174, 999857051, 999760530, 999639665, 999494514, 999325133, 999131580,
  998913914, 998672193, 998406477, 998116825, 997803298, 997465956, 997104861, 996720075, 996311660, 995879678,
  995424193, 994945267, 994442966, 993917353, 993368493, 992796451, 992201293, 991583084, 990941891, 990277780,
  989590818, 988881073, 988148611, 987393501, 986615811, 985815609, 984992964, 984147944, 983280620, 982391061,
  981479336, 980545516, 979589670, 978611870, 977612185, 976590687, 975547447, 974482536, 973396025, 972287987,
  971158493, 970007616, 968835426, 967641997, 966427402, 965191712, 963935001, 962657341, 961358805, 960039467,
  958699400, 957338677, 955957371, 954555556, 953133306, 951690695, 950227796, 948744682, 947241429, 945718109,
  944174798, 942611568, 941028494, 939425651, 937803111, 936160951, 934499243, 932818063, 931117484, 929397580,
  927658426, 925900097, 924122666, 922326208, 920510797, 918676507, 916823413, 914951588, 913061107, 911152044,
  909224473, 907278469, 905314104, 903331454, 901330591, 899311591, 897274526, 895219471, 893146499, 891055683,
  888947098, 886820817, 884676912, 882515458, 880336528, 878140194, 875926530, 873695609, 871447503, 869182286,
  866900088, 864601041, 862285275, 859952916, 857604095, 855238936, 852857566, 850460109, 848046690, 845617430,
  843172452, 840711877, 838235825, 835744414, 833237763, 830715989, 828179208, 825627537, 823061089, 820479978,
  817884316, 815274217, 812649790, 810011147, 807358395, 804691645, 802011003, 799316577, 796608473, 793886795,
  791151648, 788403136, 785641362, 782866427, 780078433, 777277480, 774463668, 771637096, 768797862, 765946063,
  763081797, 760205158, 757316243, 754415145, 751501959, 748576776, 745639691, 742690793, 739730175, 736757925,
  733774134, 730778891, 727772283, 724754398, 721725323, 718685143, 715633944, 712571812, 709498829, 706415080,
  703320648, 700215613, 697100059, 693974066, 690837714, 687691083, 684534252, 681367299, 678190303, 675003340,
  671806488, 668599822, 665383417, 662157350, 658921693, 655676522, 652421908, 649157925, 645884645, 642602139,
  639310478, 636009732, 632699973, 629381268, 626053687, 622717297, 619372168, 616018365, 612655956, 609285007,
  605905583, 602517750, 599121573, 595717115, 592304440, 588883612, 585454693, 582017746, 578572831, 575120012,
  571659347, 568190898, 564714725, 561230887, 557739442, 554240450, 550733969, 547220055, 543698767, 540170161,
  536634293, 533091219, 529540995, 525983676, 522419315, 518847968, 515269688, 511684528, 508092542, 504493781,
  500888299, 497276146, 493657374, 490032033, 486400176, 482761850, 479117107, 475465996, 471808566, 468151136,
  464493706, 460836276, 457178846, 453521416, 449863986, 446206556, 442549126, 438891696, 435234266, 431576836,
  427919406, 424261976, 420604546, 416947116, 413289686, 409632256, 405974826, 402317396, 398659966, 395002536,
  391345106, 387687676, 384030246, 380372816, 376715386, 373057956, 369400526, 365743096, 362085666, 358428236,
  354770806, 351113376, 347455945, 343798514, 340141083, 336483652, 332826221, 329168790, 325511359, 321853928,
  318196497, 314539066, 310881635, 307224204, 303566773, 299909342, 296251911, 292594480, 288937049, 285279618,
  281622187, 277964756, 274307325, 270649894, 266992463, 263335032, 259677601, 256020170, 252362739, 248705308,
  245047877, 241390446, 237733015, 234075584, 230418153, 226760722, 223103291, 219445860, 215788429, 212130998,
  208473567, 204816136, 201158705, 197501274, 193843843, 190186412, 186528981, 182871550, 179214119, 175556688,
  171899257, 168241826, 164584395, 160926964, 157269533, 153612102, 149954671, 146297240, 142639809, 138982378,
  135324947, 131667516, 128010085, 124352654, 120695223, 117037792, 113380361, 109722930, 106065499, 102408068,
  98750637, 95093206, 91435775, 87778344, 84120913, 80463482, 76806051, 73148620, 69491189, 65833758,
  62176327, 58518896, 54861465, 51204034, 47546603, 43889172, 40231741, 36574310, 32916879, 29259448,
  25602017, 21944586, 18287155, 14629724, 10972293, 7314862, 3657431, 0]

private def u130 : List Nat :=
[0, 233282029, 465844586, 697687672, 928811288, 1159215435, 1388900113, 1617865322, 1846111063, 2073637336,
  2300444141, 2526531477, 2751899345, 2976547742, 3200476669, 3423686125, 3646176108, 3867946617, 4088997651, 4309329208,
  4528941287, 4747833886, 4966007002, 5183460634, 5400194780, 5616209435, 5831504599, 6046080268, 6259936440, 6473073112,
  6685490280, 6897187942, 7108166095, 7318424736, 7527963861, 7736783468, 7944883552, 8152264112, 8358925143, 8564866642,
  8770088605, 8974591030, 9178373913, 9381437252, 9583781043, 9785405283, 9986309969, 10186495098, 10385960667, 10584706674,
  10782733117, 10980039992, 11176627297, 11372495030, 11567643190, 11762071774, 11955780781, 12148770210, 12341040059, 12532590327,
  12723421014, 12913532119, 13102923641, 13291595582, 13479547940, 13666780716, 13853293910, 14039087524, 14224161559, 14408516016,
  14592150897, 14775066204, 14957261939, 15138738105, 15319494704, 15499531740, 15678849216, 15857447136, 16035325505, 16212484325,
  16388923601, 16564643338, 16739643542, 16913924217, 17087485369, 17260327004, 17432449128, 17603851747, 17774534868, 17944498497,
  18113742642, 18282267309, 18450072506, 18617158241, 18783524520, 18949171351, 19114098742, 19278306701, 19441795237, 19604564357,
  19766614069, 19927944381, 20088555302, 20248446839, 20407619001, 20566071795, 20723805229, 20880819311, 21037114048, 21192689448,
  21347545516, 21501682260, 21655099686, 21807797799, 21959776605, 22111036109, 22261576316, 22411397229, 22560498851, 22708881185,
  22856544232, 23003487993, 23149712468, 23295217656, 23440003555, 23584070162, 23727417473, 23870045482, 24011954181, 24153143562,
  24293613614, 24433364326, 24572395684, 24710707672, 24848300275, 24985173475, 25121327253, 25256761590, 25391476465, 25525471858,
  25658747747, 25791304110, 25923140925, 26054258170, 26184655822, 26314333859, 26443292258, 26571530998, 26699050057, 26825849412,
  26951929042, 27077288927, 27201929047, 27325849383, 27449049916, 27571530629, 27693291504, 27814332525, 27934653678, 28054254948,
  28173136322, 28291297789, 28408739337, 28525460958, 28641462643, 28756744385, 28871306178, 28985148018, 29098269901, 29210671826,
  29322353793, 29433315803, 29543557859, 29653079964, 29761882124, 29869964346, 29977326639, 30083969013, 30189891480, 30295094053,
  30399576746, 30503339576, 30606382560, 30708705718, 30810309070, 30911192637, 31011356443, 31110800513, 31209524873, 31307529549,
  31404814570, 31501379965, 31597225765, 31692352001, 31786758706, 31880445914, 31973413659, 32065661976, 32157190902, 32248000473,
  32338090727, 32427461701, 32516113435, 32604045967, 32691259338, 32777753586, 32863528751, 32948584873, 33032921992, 33116540148,
  33199439381, 33281619730, 33363081233, 33443823930, 33523847858, 33603153054, 33681739554, 33759607394, 33836756608, 33913187228,
  33988899286, 34063892812, 34138167835, 34211724381, 34284562474, 34356682137, 34428083390, 34498766251, 34568730735, 34637976854,
  34706504617, 34774314030, 34841405096, 34907777814, 34973432179, 35038368182, 35102585809, 35166085043, 35228865861, 35290928235,
  35352272133, 35412897515, 35472804337, 35531992547, 35590462088, 35648212895, 35705244896, 35761558011, 35817152152, 35872027221,
  35926183112, 35979619710, 36032336888, 36084334509, 36135612423, 36186170470, 36236008475, 36285126249, 36333523588, 36381200272,
  36428156063, 36474390740, 36519904101, 36564695962, 36608766155, 36652114526, 36694740939, 36736645279, 36777827440, 36818287331,
  36858024876, 36897040012, 36935332692, 36972902880, 37009750553, 37045875702, 37081278329, 37115958448, 37149916083, 37183151271,
  37215664058, 37247454501, 37278522667, 37308868631, 37338492478, 37367394302, 37395574205, 37423032297, 37449768696, 37475783526,
  37501076919, 37525649013, 37549499953, 37572629889, 37595038978, 37616727380, 37637695261, 37657942791, 37677470144, 37696277498,
  37714365035, 37731732945, 37748381429, 37764310691, 37779520936, 37794012369, 37807785195, 37820839622, 37833175855, 37844794100,
  37855694566, 37865877460, 37875342989, 37884091357, 37892122764, 37899437408, 37906035483, 37911917181, 37917082689, 37921532191,
  37925265864, 37928283882, 37930586413, 37932173618, 37933045655, 37933202673, 37932644818, 37931372229, 37929385037, 37926683365,
  37923267326, 37919137025, 37914292556, 37908734005, 37902461446, 37895474942, 37887774544, 37879360292, 37870232214, 37860390324,
  37849834623, 37838565099, 37826581726, 37813884462, 37800473248, 37786348011, 37771508659, 37755955083, 37739687156, 37722704732,
  37705007645, 37686595710, 37667468719, 37647626443, 37627068630, 37605795005, 37583805268, 37561099093, 37537676129, 37513535995,
  37488678283, 37463102556, 37436808345, 37409795150, 37382062438, 37353609639, 37324436147, 37294541317, 37263924465, 37232584863,
  37200521741, 37167734281, 37134221618, 37099982836, 37065016963, 37029322971, 36992899770, 36955746207, 36917861059, 36879243030,
  36839890746, 36799802748, 36758977484, 36717413304, 36675108446, 36632061029, 36588269035, 36543730296, 36498442467, 36452402993,
  36405613997, 36358077648, 36309795993, 36260770918, 36211004356, 36160498203, 36109255038, 36057276080, 36004563155, 35951118051,
  35896942522, 35842038282, 35786407008, 35730050340, 35672969881, 35615167151, 35556643678, 35497400952, 35437440425, 35376763512,
  35315371590, 35253265950, 35190447892, 35126918680, 35062679537, 34997731649, 34932076113, 34865714037, 34798646490, 34730874502,
  34662399064, 34593221125, 34523341597, 34452761349, 34381481159, 34309501816, 34236824069, 34163448625, 34089376149, 34014607266,
  33939143233, 33862985823, 33786135400, 33708592401, 33630357101, 33551429733, 33471810602, 33391499849, 33310497569, 33228804542,
  33146420764, 33063346183, 32979580700, 32895124165, 32809976381, 32724137101, 32637606157, 32550383199, 32462467824, 32373859575,
  32284558080, 32194562774, 32103873034, 32012488325, 31920407909, 31827631434, 31734158187, 31639987245, 31545117623, 31449548271,
  31353278075, 31256306014, 31158630839, 31060251229, 30961165794, 30861373071, 30760871694, 30659660047, 30557736434, 30455099080,
  30351746389, 30247676554, 30142887280, 30037376599, 29931142357, 29824182130, 29716493712, 29608074450, 29498921984, 29389033403,
  29278405978, 29167036780, 29054922744, 28942060704, 28828447333, 28714079134, 28598952491, 28483063634, 28366408633, 28248983406,
  28130783655, 28011805083, 27892043000, 27771492508, 27650148488, 27528005586, 27405058195, 27281300446, 27156726179, 27031328932,
  26905101913, 26778038066, 26650129834, 26521369242, 26391747863, 26261256768, 26129886476, 25997626899, 25864467269, 25730396088,
  25595400938, 25459468413, 25322583962, 25184731688, 25045894105, 24906051772, 24765182845, 24623262413, 24480260780, 24336783498,
  24192838490, 24048412376, 23903486174, 23758067824, 23612154445, 23465836733, 23318940387, 23171545694, 23023649641, 22875249176,
  22726341204, 22576922586, 22426990141, 22276540642, 22125564914, 21974065545, 21822039167, 21669482362, 21516391663, 21362763551,
  21208588263, 21053868372, 20898600196, 20742780011, 20586404008, 20429461864, 20271956140, 20113882871, 19955238001, 19796017422,
  19636216959, 19475832368, 19314859334, 19153286542, 18991116465, 18828344565, 18664966223, 18500976740, 18336371333, 18171232909,
  18005629846, 17839380806, 17672495401, 17504953351, 17336749158, 17167892608, 16998362613, 16828153379, 16657354023, 16485863353,
  16313675188, 16140783252, 15967181108, 15792862199, 15617819849, 15442064355, 15265571554, 15088334325, 14910345352, 14731615190,
  14552118159, 14371846468, 14190810826, 14008984295, 13826416067, 13643059285, 13458885692, 13273886283, 13088051780, 12901372687,
  12713860114, 12525483150, 12336231514, 12146094664, 11955061721, 11763143995, 11570307473, 11376540299, 11181830284, 10986199169,
  10789617805, 10592020809, 10393448730, 10193875094, 9993262787, 9791637667, 9588939576, 9385203937, 9180356355, 8974418031,
  8767360173, 8559161958, 8349807477, 8139272456, 7927531417, 7714565464, 7500350962, 7284863411, 7068079087, 6849965679,
  6630519151, 6409684172, 6187428913, 5963719816, 5738521147, 5511794711, 5283500727, 5053595643, 4822034031, 4588766554,
  4353751764, 4116917799, 3878202859, 3637539916, 3394855449, 3150068768, 2903091447, 2653824925, 2402163642, 2147976503,
  1891122544, 1631439661, 1368738269, 1102795848, 833340736, 560041156, 282476641, 0]

private def c170_out : List Nat :=
[0, 197270974, 393936037, 589995120, 785448156, 980295079, 1174535823, 1368170324, 1561198519, 1753620344,
  1945435738, 2136644641, 2327246992, 2517242733, 2706631806, 2895414154, 3083589721, 3271158453, 3458120296, 3644475198,
  3830223107, 4015363973, 4199897747, 4383824381, 4567143827, 4749856040, 4931960975, 5113458588, 5294348836, 5474631678,
  5654307073, 5833374983, 6011835369, 6189688194, 6366933422, 6543571018, 6719600948, 6895023180, 7069837682, 7244044424,
  7417643377, 7590634512, 7763017801, 7934793219, 8105960740, 8276520340, 8446471996, 8615815685, 8784551387, 8952679081,
  9120198748, 9287110369, 9453413927, 9619109406, 9784196790, 9948676064, 10112547215, 10275810229, 10438465095, 10600511801,
  10761950337, 10922780693, 11083002860, 11242616830, 11401622595, 11560020148, 11717809483, 11874990594, 12031563476, 12187528124,
  12342884534, 12497632702, 12651772625, 12805304299, 12958227723, 13110542893, 13262249808, 13413348465, 13563838863, 13713721000,
  13862994875, 14011660486, 14159717831, 14307166909, 14454007719, 14600240258, 14745864524, 14890880515, 15035288229, 15179087662,
  15322278811, 15464861672, 15606836240, 15748202510, 15888960476, 16029110132, 16168651470, 16307584482, 16445909159, 16583625491,
  16720733466, 16857233071, 16993124293, 17128407117, 17263081526, 17397147502, 17530605025, 17663454075, 17795694627, 17927326657,
  18058350138, 18188765041, 18318571335, 18447768986, 18576357958, 18704338213, 18831709709, 18958472403, 19084626248, 19210171194,
  19335107188, 19459434173, 19583152090, 19706260874, 19828760459, 19950650773, 20071931740, 20192603280, 20312665308, 20432117734,
  20550960464, 20669193397, 20786816427, 20903829443, 21020232326, 21136024951, 21251207186, 21365778892, 21479739920, 21593090115,
  21705829310, 21817957350, 21929474088, 22040379388, 22150673128, 22260355194, 22369425481, 22477883891, 22585730336, 22692964736,
  22799587019, 22905597120, 23010994983, 23115780559, 23219953806, 23323514689, 23426463182, 23528799264, 23630522921, 23731634146,
  23832132938, 23932019304, 24031293254, 24129954807, 24228003986, 24325440821, 24422265348, 24518477609, 24614077650, 24709065523,
  24803441285, 24897204997, 24990356726, 25082896542, 25174824521, 25266140741, 25356845286, 25446938244, 25536419706, 25625289766,
  25713548524, 25801196081, 25888232543, 25974658020, 26060472623, 26145676466, 26230269667, 26314252348, 26397624632, 26480386643,
  26562538509, 26644080360, 26725012326, 26805334541, 26885047140, 26964150259, 27042644037, 27120528612, 27197804125, 27274470717,
  27350528531, 27425977710, 27500818398, 27575050738, 27648674875, 27721690954, 27794099120, 27865899517, 27937092289, 28007677581,
  28077655536, 28147026297, 28215790007, 28283946806, 28351496836, 28418440234, 28484777139, 28550507686, 28615632011, 28680150245,
  28744062520, 28807368967, 28870069722, 28932164916, 28993654679, 29054539138, 29114818414, 29174492628, 29233561895, 29292026328,
  29349886037, 29407141129, 29463791706, 29519837866, 29575279702, 29630117301, 29684350746, 29737980115, 29791005480, 29843426907,
  29895244458, 29946458187, 29997068144, 30047074370, 30096476902, 30145275770, 30193470997, 30241062601, 30288050592, 30334434972,
  30380215735, 30425392867, 30469966346, 30513936141, 30557302212, 30600064509, 30642222974, 30683777539, 30724728126, 30765074647,
  30804817002, 30843955083, 30882488770, 30920417930, 30957742420, 30994462084, 31030576752, 31066086244, 31100990364, 31135288903,
  31168981639, 31202068334, 31234548736, 31266422577, 31297689573, 31328349423, 31358401810, 31387846399, 31416682835, 31444910747,
  31472529742, 31499539408, 31525939312, 31551728999, 31576907992, 31601475790, 31625431867, 31648775672, 31671506628, 31693624129,
  31715127540, 31736016195, 31756289398, 31775946420, 31794986494, 31813408818, 31831212550, 31848396806, 31864960659, 31880903134,
  31896223207, 31910919799, 31924991773, 31938437928, 31951256996, 31963447632, 31975008406, 31985937795, 31996234165, 32005895752,
  32014924008, 32023320368, 32031086609, 32038224658, 32044735876, 32050621606, 32055883145, 32060521799, 32064538854, 32067935578,
  32070713219, 32072872983, 32074416081, 32075343707, 32075657036, 32075357223, 32074445379, 32072922569, 32070789894, 32068048489,
  32064699362, 32060743475, 32056181880, 32051015585, 32045245604, 32038873075, 32031898918, 32024324006, 32016149220, 32007375481,
  31998003633, 31988034499, 31977468884, 31966307574, 31954551335, 31942200943, 31929257155, 31915720678, 31901592199, 31886872417,
  31871562010, 31855661698, 31839172120, 31822093799, 31804427300, 31786173170, 31767332484, 31747905287, 31727892096, 31707293406,
  31686109693, 31664341410, 31641988989, 31619052843, 31595533361, 31571430877, 31546745737, 31521478267, 31495628770, 31469197527,
  31442184796, 31414590777, 31386415683, 31357659705, 31328323010, 31298405742, 31267907984, 31236829832, 31205171360, 31172932616,
  31140113625, 31106714386, 31072734874, 31038175038, 31003034761, 30967313942, 30931012452, 30894130137, 30856666816, 30818622281,
  30779996812, 30740791091, 30701004728, 30660637393, 30619688637, 30578157983, 30536045013, 30493349188, 30450069937, 30406207219,
  30361760395, 30316728796, 30271111718, 30224908424, 30178118143, 30130740068, 30082773459, 30034217437, 29985071087, 29935333456,
  29885003658, 29834080662, 29782563397, 29730450861, 29677741899, 29624435652, 29570530992, 29516026630, 29460921231, 29405213415,
  29348901752, 29291984888, 29234461293, 29176329387, 29117587536, 29058234053, 28998267326, 28937685553, 28876486872, 28814669361,
  28752231236, 28689170554, 28625484997, 28561172499, 28496230851, 28430657638, 28364450612, 28297607184, 28230124987, 28162001232,
  28093233271, 28023818300, 27953753411, 27883035618, 27811661810, 27739628745, 27666933087, 27593571382, 27519540051, 27444835396,
  27369453551, 27293390649, 27216642520, 27139204829, 27061073071, 26982242556, 26902708397, 26822465500, 26741508545, 26659831975,
  26577429976, 26494296523, 26410425202, 26325809273, 26240441641, 26154314818, 26067420885, 25979751447, 25891297576, 25802049775,
  25711997828, 25621130747, 25529436650, 25436902603, 25343514432, 25249256435, 25154111030, 25058058222, 24961073949, 24863701875,
  24765940260, 24667848943, 24569455170, 24470664520, 24371475189, 24271881090, 24171884647, 24071484001, 23970677271, 23869462558,
  23767833554, 23665792710, 23563338065, 23460467638, 23357179427, 23253466886, 23149323386, 23044755969, 22939771762, 22834350154,
  22728484286, 22622190705, 22515462520, 22408302270, 22300731644, 22192714867, 22084244795, 21975323920, 21865959669, 21756139837,
  21645861994, 21535123672, 21423922393, 21312255637, 21200125959, 21087530809, 20974462434, 20860918178, 20746900629, 20632407098,
  20517445506, 20402002470, 20286059004, 20169623046, 20052691713, 19935355698, 19817440697, 19699026993, 19580111571, 19460691376,
  19340763309, 19220324229, 19099370951, 18977900246, 18855902935, 18733381603, 18610332878, 18486753339, 18362639516, 18237987885,
  18112788680, 17987044471, 17860751572, 17733906254, 17606504704, 17478536597, 17350004488, 17220904408, 17091232297, 16960984043,
  16830155467, 16698742320, 16566740282, 16434138034, 16300938044, 16167135769, 16032726585, 15897705787, 15762068588, 15625897889,
  15489262063, 15351979766, 15214060604, 15075484292, 14936245324, 14796353482, 14655787670, 14514542089, 14372705849, 14230177751,
  14086951607, 13943021134, 13798379887, 13653021303, 13506938697, 13360142358, 13212608116, 13064328840, 12915297206, 12765523760,
  12614982813, 12463666565, 12311585715, 12158713314, 12005098546, 11850694541, 11695473032, 11539425002, 11382541162, 11224812004,
  11066248625, 10906820101, 10746516137, 10585326178, 10423239330, 10260266888, 10096374824, 9931551265, 9765784005, 9599094769,
  9431454388, 9262797461, 9093164516, 8922529060, 8750853956, 8578165041, 8404402131, 8229600625, 8053686101, 7876679733,
  7698552700, 7519284149, 7338858137, 7157250357, 6974435296, 6790394018, 6605102848, 6418537244, 6230673434, 6041479058,
  5850950027, 5659030954, 5465689948, 5270893385, 5074605459, 4876787898, 4677400836, 4476400626, 4273741740, 4069374727,
  3863258014, 3655319597, 3445497520, 3233724575, 3019927036, 2804023977, 2585926697, 2365536309, 2142746863, 1917426786,
  1689434516, 1458607183, 1224754179, 987651551, 747025489, 502540633, 253769355, 0]

private def c171_out : List Nat :=
[0, 194289555, 387981766, 581076606, 773574047, 965474063, 1156776628, 1347481717, 1537589306, 1727099370,
  1916011887, 2104326834, 2292044189, 2479163931, 2665686041, 2851610499, 3036937287, 3221666387, 3405797782, 3589331455,
  3772267392, 3954605578, 4136345999, 4317488643, 4498033497, 4677980551, 4857329794, 5036081216, 5214234809, 5391790564,
  5568748475, 5745108535, 5920870739, 6096035083, 6270601562, 6444570174, 6617940916, 6790713787, 6962888786, 7134465913,
  7305445169, 7475826555, 7645610074, 7814795729, 7983383524, 8151373463, 8318765551, 8485559794, 8651756199, 8817354772,
  8982355521, 9146758455, 9310563583, 9473770914, 9636380458, 9798392226, 9959806230, 10120622481, 10280840991, 10440461773,
  10599484840, 10757910206, 10915737885, 11072967890, 11229600237, 11385634940, 11541072014, 11695911475, 11850153338, 12003797619,
  12156844333, 12309293496, 12461145124, 12612399232, 12763055837, 12913114954, 13062576598, 13211440785, 13359707530, 13507376847,
  13654448751, 13800923257, 13946800378, 14092080127, 14236762517, 14380847560, 14524335268, 14667225652, 14809518722, 14951214487,
  15092312956, 15232814136, 15372718034, 15512024655, 15650734004, 15788846084, 15926360898, 16063278445, 16199598726, 16335321737,
  16470447476, 16604975936, 16738907111, 16872240992, 17004977568, 17137116826, 17268658751, 17399603326, 17529950532, 17659700347,
  17788852747, 17917407706, 18045365193, 18172725176, 18299487620, 18425652487, 18551219735, 18676189319, 18800561190, 18924335296,
  19047511581, 19170089985, 19292070443, 19413452887, 19534237244, 19654423435, 19774011378, 19893000984, 20011392159, 20129184804,
  20246378813, 20362974073, 20478970466, 20594367865, 20709166137, 20823365139, 20936964721, 21049964722, 21162364991, 21274165386,
  21385365774, 21495966033, 21605966052, 21715365728, 21824164967, 21932363682, 22039961794, 22146959232, 22253355933, 22359151839,
  22464346902, 22568941079, 22672934335, 22776326640, 22879117973, 22981308318, 23082897665, 23183886011, 23284273358, 23384059715,
  23483245095, 23581829517, 23679813006, 23777195593, 23873977313, 23970158208, 24065738324, 24160717711, 24255096425, 24348874525,
  24442052075, 24534629142, 24626605799, 24717982120, 24808758185, 24898934077, 24988509883, 25077485692, 25165861596, 25253637692,
  25340814079, 25427390860, 25513368139, 25598746023, 25683524621, 25767704048, 25851284418, 25934265846, 26016648451, 26098432353,
  26179617674, 26260204536, 26340193064, 26419583385, 26498375625, 26576569912, 26654166375, 26731165143, 26807566347, 26883370118,
  26958576587, 27033185885, 27107198144, 27180613495, 27253432069, 27325653997, 27397279410, 27468308437, 27538741208, 27608577850,
  27677818491, 27746463258, 27814512275, 27881965666, 27948823553, 28015086056, 28080753294, 28145825383, 28210302437, 28274184572,
  28337471906, 28400164554, 28462262629, 28523766239, 28584675490, 28644990484, 28704711319, 28763838090, 28822370889, 28880309805,
  28937654922, 28994406320, 29050564073, 29106128250, 29161098915, 29215476127, 29269259940, 29322450402, 29375047555, 29427051434,
  29478462070, 29529279485, 29579503697, 29629134716, 29678172547, 29726617188, 29774468629, 29821726853, 29868391835, 29914463540,
  29959941927, 30004826946, 30049118537, 30092816631, 30135921150, 30178432007, 30220349103, 30261672331, 30302401572, 30342536698,
  30382077569, 30421024033, 30459375927, 30497133075, 30534295289, 30570862368, 30606834098, 30642210251, 30676990584, 30711174841,
  30744762751, 30777754026, 30810148364, 30841945445, 30873144933, 30903746474, 30933749696, 30963154208, 30991959599, 31020165439,
  31047771278, 31074776643, 31101181038, 31126983946, 31152184823, 31176783102, 31200778187, 31224169457, 31246956260, 31269137915,
  31290713709, 31311682897, 31332044698, 31351798295, 31370942831, 31389477408, 31407401085, 31424712874, 31441411738, 31457496586,
  31472966269, 31487819576, 31502055227, 31515671868, 31528668061, 31541042274, 31552792867, 31563918070, 31574419283, 31584297888,
  31593555247, 31602193065, 31610213196, 31617616932, 31624405545, 31630580266, 31636142332, 31641092963, 31645433359, 31649164702,
  31652288132, 31654804795, 31656715820, 31658022317, 31658725378, 31658826051, 31658325338, 31657224277, 31655523941, 31653225277,
  31650329186, 31646836660, 31642748646, 31638066099, 31632790097, 31626921501, 31620461125, 31613409794, 31605768371, 31597537642,
  31588718376, 31579311321, 31569317207, 31558736745, 31547570657, 31535819646, 31523484365, 31510565448, 31497063540, 31482979266,
  31468313296, 31453066215, 31437238495, 31420830652, 31403843182, 31386277107, 31368132425, 31349409604, 31330109090, 31310231310,
  31289776670, 31268745555, 31247138329, 31224955335, 31202196860, 31178863206, 31154954652, 31130471456, 31105413854, 31079782059,
  31053576228, 31026796530, 30999443113, 30971516101, 30943015595, 30913941637, 30884294281, 30854073559, 30823279479, 30791912025,
  30759971156, 30727456807, 30694368888, 30660707243, 30626471731, 30591662186, 30556278416, 30520320203, 30483787301, 30446679951,
  30408998792, 30370743399, 30331913406, 30292508331, 30252527661, 30211970944, 30170837607, 30129127048, 30086839188, 30043973356,
  30000528851, 29956504938, 29911900849, 29866715781, 29820948898, 29774599429, 29727666465, 29680149061, 29632046236, 29583357075,
  29534080519, 29484215468, 29433760893, 29382715613, 29331078740, 29278849119, 29226025435, 29172606329, 29118590395, 29063976180,
  29008762305, 28952947216, 28896529310, 28839506931, 28781878369, 28723641990, 28664795971, 28605338429, 28545267422, 28484581146,
  28423277636, 28361354557, 28298809825, 28235641213, 28171846289, 28107422787, 28042368102, 27976679852, 27910355233, 27843391582,
  27775786081, 27707535809, 27638637768, 27569088835, 27498885756, 27428025185, 27356503659, 27284317589, 27211463270, 27137936829,
  27063734392, 26988851782, 26913284662, 26837028523, 26760078673, 26682430223, 26604078081, 26525016927, 26445241209, 26364745116,
  26283522628, 26201567341, 26118872524, 26035431093, 25951235575, 25866278066, 25780550191, 25694043045, 25606747156, 25518652337,
  25429747633, 25340021201, 25249460153, 25158050366, 25065776198, 24972620138, 24878562276, 24783578658, 24688208971, 24592451483,
  24496304454, 24399827723, 24303048536, 24205872471, 24108297726, 24010318212, 23911936355, 23813150295, 23713958151, 23614358024,
  23514343605, 23413917346, 23313077287, 23211821445, 23110147819, 23008049864, 22905520949, 22802568118, 22699198497, 22595391474,
  22491140191, 22386461196, 22281347596, 22175801931, 22069845891, 21963443700, 21856588214, 21749281925, 21641532260, 21533327014,
  21424663757, 21315540021, 21205953328, 21095901158, 20985386065, 20874405501, 20762951712, 20651022042, 20538619079, 20425740134,
  20312393128, 20198564678, 20084235798, 19969414426, 19854097679, 19738376249, 19622075833, 19505276715, 19387975879, 19270170269,
  19151856788, 19033032294, 18913693602, 18793837483, 18673454758, 18552548011, 18431113871, 18309148918, 18186649680, 18063612634,
  17940028015, 17815898391, 17691220077, 17565989344, 17440202380, 17313848858, 17186931334, 17059445840, 16931388315, 16802754647,
  16673540656, 16543742095, 16413354643, 16282366980, 16150781575, 16018593885, 15885799287, 15752393075, 15618370462, 15483814349,
  15348793109, 15213125397, 15076820821, 14939859095, 14802234713, 14663957456, 14525006230, 14385375235, 14245153581, 14104240069,
  13962628511, 13820312624, 13677285963, 13533541965, 13389073944, 13243892191, 13097972534, 12951307844, 12803890796, 12655731936,
  12506805575, 12357103913, 12206637648, 12055379833, 11903379651, 11750590231, 11596983308, 11442549864, 11287280610, 11131166038,
  10974217245, 10816403306, 10657713927, 10498138554, 10337666291, 10176308435, 10014030956, 9850821982, 9686669308, 9521594658,
  9355568863, 9188526522, 9020508163, 8851487293, 8681426775, 8510352446, 8338204121, 8165017200, 7990717261, 7815325478,
  7638813031, 7461159065, 7282347639, 7102354445, 6921153970, 6738727278, 6555050694, 6370099675, 6183850451, 5996270661,
  5807356216, 5617051728, 5425325307, 5232143329, 5037469988, 4841267012, 4643494536, 4444108912, 4243064612, 4040312184,
  3835810056, 3629486225, 3421278733, 3211120374, 2998937420, 2784648947, 2568166253, 2349390451, 2128215590, 1904510099,
  1678132415, 1448919668, 1216681250, 981193207, 742181731, 499311461, 252154769, 0]

private def c172_m0 : List Nat :=
[0, 192482659, 384373211, 575671649, 766377966, 956492156, 1146014212, 1334944130, 1523281904, 1711027531,
  1898181007, 2084742329, 2270711495, 2456088504, 2640873355, 2825066048, 3008666583, 3191674962, 3374091186, 3555915258,
  3737147181, 3917786960, 4097834599, 4277290103, 4456153478, 4634424731, 4812103870, 4989190902, 5165685836, 5341588682,
  5516899450, 5691618151, 5865744796, 6039279397, 6212221967, 6384572520, 6556331069, 6727497629, 6898072215, 7068054843,
  7237445529, 7406244291, 7574451146, 7742066112, 7909089207, 8075520451, 8241359863, 8406607463, 8571263272, 8735327311,
  8898799602, 9061680167, 9223969028, 9385666207, 9546771728, 9707285615, 9867207891, 10026538581, 10185277708, 10343425298,
  10500981375, 10657945964, 10814319091, 10970100780, 11125291057, 11279889948, 11433897478, 11587313672, 11740138555, 11892372152,
  12044014489, 12195065590, 12345525480, 12495394184, 12644671725, 12793358127, 12941453413, 13088957607, 13235870731, 13382192806,
  13527923854, 13673063896, 13817612951, 13961571039, 14104938178, 14247714386, 14389899679, 14531494073, 14672497583, 14812910222,
  14952732003, 15091962937, 15230603034, 15368652302, 15506110749, 15642978380, 15779255199, 15914941209, 16050036410, 16184540801,
  16318454379, 16451777139, 16584509074, 16716650175, 16848200430, 16979159825, 17109528344, 17239305967, 17368492674, 17497088439,
  17625093235, 17752507032, 17879329797, 18005561492, 18131202077, 18256251509, 18380709739, 18504576716, 18627852385, 18750536686,
  18872629554, 18994130921, 19115040712, 19235358849, 19355085248, 19474219820, 19592762468, 19710713091, 19828071581, 19944837824,
  20061011697, 20176593070, 20291581806, 20405977757, 20519780768, 20632990692, 20745607391, 20857630734, 20969060600, 21079896878,
  21190139468, 21299788277, 21408843221, 21517304223, 21625171213, 21732444129, 21839122915, 21945207522, 22050697909, 22155594040,
  22259895886, 22363603425, 22466716641, 22569235524, 22671160069, 22772490277, 22873226156, 22973367718, 23072914980, 23171867965,
  23270226701, 23367991221, 23465161564, 23561737773, 23657719896, 23753107985, 23847902097, 23942102292, 24035708635, 24128721193,
  24221140039, 24312965248, 24404196899, 24494835073, 24584879857, 24674331339, 24763189610, 24851454764, 24939126899, 25026206115,
  25112692514, 25198586200, 25283887279, 25368595863, 25452712063, 25536235991, 25619167761, 25701507489, 25783255293, 25864411291,
  25944975603, 26024948351, 26104329656, 26183119641, 26261318430, 26338926147, 26415942916, 26492368863, 26568204112, 26643448788,
  26718103017, 26792166923, 26865640631, 26938524265, 27010817948, 27082521803, 27153635951, 27224160514, 27294095611, 27363441361,
  27432197882, 27500365288, 27567943694, 27634933212, 27701333952, 27767146022, 27832369528, 27897004576, 27961051277, 28024509736,
  28087380057, 28149662340, 28211356680, 28272463171, 28332981902, 28392912958, 28452256422, 28511012373, 28569180886, 28626762030,
  28683755871, 28740162468, 28795981875, 28851214141, 28905859311, 28959917422, 29013388506, 29066272589, 29118569691, 29170279825,
  29221402998, 29271939211, 29321888458, 29371250727, 29420025998, 29468214245, 29515815431, 29562829513, 29609256439, 29655096148,
  29700348571, 29745013629, 29789091233, 29832581286, 29875483681, 29917798299, 29959525012, 30000663682, 30041214159, 30081176282,
  30120549877, 30159334760, 30197530732, 30235137584, 30272155091, 30308583016, 30344421108, 30379669101, 30414326714, 30448393651,
  30481869601, 30514754236, 30547047210, 30578748161, 30609856709, 30640372454, 30670294978, 30699623843, 30728358590, 30756498739,
  30784043787, 30810993209, 30837346455, 30863102950, 30888262093, 30912823255, 30936785778, 30960148976, 30982912131, 31005074492,
  31026635273, 31047593652, 31067948768, 31087699720, 31106845563, 31125385306, 31143317910, 31160642281, 31177357269, 31193461663,
  31208954183, 31223833475, 31238098102, 31251746535, 31264777138, 31277188146, 31288980927, 31300156831, 31310717189, 31320663315,
  31329996864, 31338719638, 31346832882, 31354337821, 31361235638, 31367527524, 31373214652, 31378298177, 31382779236, 31386658923,
  31389938341, 31392618573, 31394700686, 31396185728, 31397074703, 31397368571, 31397068328, 31396175005, 31394689506, 31392612692,
  31389945514, 31386688877, 31382843697, 31378411009, 31373391635, 31367786351, 31361595942, 31354821232, 31347462970, 31339521886,
  31330998691, 31321894077, 31312208719, 31301943302, 31291098492, 31279674906, 31267673142, 31255093811, 31241937502, 31228204849,
  31213896404, 31199012605, 31183553934, 31167520853, 31150914349, 31133734389, 31115981408, 31097655820, 31078758020, 31059288382,
  31039247260, 31018634987, 30997451875, 30975698181, 30953374176, 30930480109, 30907016209, 30882982682, 30858379713, 30833207430,
  30807465974, 30781155463, 30754275995, 30726827643, 30698810422, 30670224359, 30641069459, 30611345704, 30581053052, 30550191436,
  30518760765, 30486760924, 30454191733, 30421053026, 30387344613, 30353066278, 30318217778, 30282798844, 30246809692, 30210250932,
  30173122117, 30135422859, 30097152654, 30058310968, 30018897329, 29978911143, 29938351787, 29897219159, 29855512570, 29813231298,
  29770374589, 29726941657, 29682931681, 29638343807, 29593177245, 29547431069, 29501104318, 29454195993, 29406705162, 29358630750,
  29309971642, 29260726792, 29210895003, 29160475372, 29109466728, 29057867743, 29005677043, 28952893209, 28899514775, 28845540348,
  28790968363, 28735797205, 28680025205, 28623650643, 28566671873, 28509087062, 28450894317, 28392091686, 28332677354, 28272649348,
  28212005326, 28150743195, 28088860720, 28026355463, 27963225150, 27899467172, 27835079139, 27770058244, 27704401817, 27638107039,
  27571170984, 27503590651, 27435362915, 27366484521, 27296952122, 27226762254, 27155911330, 27084395646, 27012211331, 26939354513,
  26865821019, 26791606517, 26716706504, 26641116295, 26564831009, 26487845562, 26410154646, 26331752720, 26252633986, 26172792439,
  26092221690, 26010915027, 25928865386, 25846065316, 25762506939, 25678181906, 25593081343, 25507195810, 25420515159, 25333028476,
  25244723964, 25155588787, 25065608881, 24974768673, 24883050729, 24790435232, 24696898341, 24602977085, 24508669760, 24413974634,
  24318889967, 24223475598, 24127758773, 24031645070, 23935132687, 23838215536, 23740896041, 23643172343, 23545042561, 23446504796,
  23347552740, 23248188843, 23148411146, 23048217666, 22947606402, 22846570809, 22745104257, 22643213788, 22540906529, 22438161869,
  22334972949, 22231356316, 22127305079, 22022821777, 21917928099, 21812588270, 21706795146, 21600551219, 21493863916, 21386721032,
  21279120137, 21171058763, 21062534432, 20953544624, 20844091893, 20734173691, 20623782264, 20512914956, 20401574355, 20289757772,
  20177473128, 20064707040, 19951440522, 19837681512, 19723427127, 19608768059, 19493530005, 19377793249, 19261554775, 19144811528,
  19027560409, 18909798277, 18791521947, 18672728190, 18553407827, 18433563443, 18313191666, 18192289075, 18070852199, 17948877516,
  17826355259, 17703287997, 17579672046, 17455503675, 17330779073, 17205487913, 17079632751, 16953209619, 16826214456, 16698643150,
  16570491522, 16441755323, 16312430233, 16182504933, 16051981891, 15920856564, 15789124328, 15656780478, 15523820227, 15390326476,
  15256367598, 15121762248, 14986520034, 14850620670, 14714058650, 14576843755, 14438954891, 14300386258, 14161226966, 14021375816,
  13880826620, 13739573095, 13597608796, 13454927160, 13311521501, 13167402110, 13022544816, 12876942488, 12730587802, 12583491304,
  12435627305, 12286988005, 12137584103, 11987388650, 11836450830, 11684723773, 11532179212, 11378808130, 11224601238, 11069549028,
  10913662597, 10756911021, 10599284005, 10440770994, 10281361093, 10121065599, 9959850483, 9797703872, 9634613560, 9470601272,
  9305637839, 9139657860, 8972701863, 8804743355, 8635745199, 8465733232, 8294647270, 8122522711, 7949285135, 7774955715,
  7599505630, 7422914026, 7245164962, 7066234130, 6886096017, 6704731687, 6522117465, 6338228809, 6153041947, 5966524519,
  5778672436, 5589430310, 5398766252, 5206646636, 5013035658, 4817895044, 4621184930, 4422861668, 4222879730, 4021189665,
  3817749900, 3612488431, 3405343302, 3196247305, 2985126714, 2771900603, 2556480271, 2338766831, 2118654332, 1896011203,
  1670695881, 1442545496, 1211369440, 976943759, 738994645, 497186737, 251092407, 0]

private def c172_out : List Nat :=
[0, 192475440, 384358794, 575650055, 766349215, 956456268, 1145971209, 1334894032, 1523224733, 1710963308,
  1898109753, 2084664066, 2270626245, 2455996288, 2640774195, 2824959965, 3008553600, 3191555100, 3373964468, 3555781706,
  3737006818, 3917639808, 4097680681, 4277129442, 4455986097, 4634250653, 4811923117, 4989003498, 5165491805, 5341388047,
  5516692234, 5691404378, 5865524490, 6039052582, 6211988666, 6384332757, 6556084868, 6727245014, 6897813211, 7067789474,
  7237173820, 7405966266, 7574166830, 7741775529, 7908792383, 8075217410, 8241050630, 8406292064, 8570941732, 8734999655,
  8898465855, 9061340354, 9223623175, 9385314340, 9546413873, 9706921797, 9866838136, 10026162914, 10184896156, 10343037887,
  10500588131, 10657546914, 10813914260, 10969690195, 11124874745, 11279467935, 11433469790, 11586880335, 11739699596, 11891927599,
  12043564368, 12194609928, 12345064304, 12494927520, 12644199601, 12792880570, 12940970451, 13088469266, 13235377038, 13381693789,
  13527419541, 13672554314, 13817098128, 13961051002, 14104412955, 14247184004, 14389364167, 14530953458, 14671951893, 14812359485,
  14952176247, 15091402190, 15230037324, 15368081657, 15505535197, 15642397950, 15778669919, 15914351107, 16049441514, 16183941140,
  16317849981, 16451168033, 16583895288, 16716031737, 16847577369, 16978532170, 17108896123, 17238669209, 17367851407, 17496442693,
  17624443039, 17751852414, 17878670785, 18004898116, 18130534366, 18255579491, 18380033444, 18503896173, 18627167622, 18749847732,
  18871936439, 18993433673, 19114339361, 19234653425, 19354375780, 19473506336, 19592044998, 19709991665, 19827346228, 19944108572,
  20060278576, 20175856109, 20290841034, 20405233205, 20519032465, 20632238667, 20744851673, 20856871353, 20968297585, 21079130259,
  21189369274, 21299014538, 21408065967, 21516523483, 21624387017, 21731656506, 21838331894, 21944413133, 22049900181, 22154793003,
  22259091570, 22362795860, 22465905856, 22568421548, 22670342932, 22771670009, 22872402786, 22972541275, 23072085494, 23171035465,
  23269391217, 23367152782, 23464320200, 23560893514, 23656872771, 23752258024, 23847049329, 23941246747, 24034850342, 24127860182,
  24220276339, 24312098888, 24403327908, 24493963481, 24584005693, 24673454632, 24762310389, 24850573059, 24938242739, 25025319529,
  25111803531, 25197694849, 25282993590, 25367699865, 25451813784, 25535335460, 25618265008, 25700602543, 25782348182, 25863502044,
  25944064250, 26024034920, 26103414176, 26182202141, 26260398938, 26338004692, 26415019527, 26491443568, 26567276940, 26642519768,
  26717172177, 26791234291, 26864706236, 26937588135, 27009880111, 27081582288, 27152694787, 27223217728, 27293151232, 27362495417,
  27431250401, 27499416299, 27566993224, 27633981289, 27700380604, 27766191277, 27831413414, 27896047121, 27960092508, 28023549681,
  28086418744, 28148699796, 28210392934, 28271498250, 28332015833, 28391945768, 28451288139, 28510043024, 28568210499, 28625790632,
  28682783489, 28739189129, 28795007606, 28850238970, 28904883264, 28958940526, 29012410788, 29065294076, 29117590410, 29169299803,
  29220422261, 29270957785, 29320906370, 29370268004, 29419042667, 29467230331, 29514830961, 29561844513, 29608270935, 29654110167,
  29699362139, 29744026772, 29788103977, 29831593657, 29874495705, 29916810002, 29958536420, 29999674820, 30040225053, 30080186957,
  30119560360, 30158345076, 30196540906, 30234147641, 30271165057, 30307592916, 30343430967, 30378678944, 30413336567, 30447403539,
  30480879549, 30513764268, 30546057352, 30577758437, 30608867144, 30639383073, 30669305805, 30698634902, 30727369906, 30755510336,
  30783055690, 30810005442, 30836359042, 30862115915, 30887275460, 30911837048, 30935800022, 30959163695, 30981927348, 31004090231,
  31025651558, 31046610506, 31066966215, 31086717784, 31105864268, 31124404675, 31142337966, 31159663048, 31176378770, 31192483921,
  31207977221, 31222857316, 31237122769, 31250772051, 31263803526, 31276215429, 31288009127, 31299185970, 31309747290, 31319694401,
  31329028957, 31337752760, 31345867054, 31353373065, 31360271976, 31366564978, 31372253243, 31377337926, 31381820164, 31385701052,
  31388981691, 31391663165, 31393746540, 31395232865, 31396123144, 31396418336, 31396119437, 31395227478, 31393743363, 31391667953,
  31389002198, 31385747004, 31381903286, 31377472080, 31372454207, 31366850443, 31360661573, 31353888422, 31346531737, 31338592249,
  31330070668, 31320967687, 31311283980, 31301020232, 31290177109, 31278755229, 31266755189, 31254177599, 31241023050, 31227292174,
  31212985524, 31198103537, 31182646695, 31166615460, 31150010819, 31132832740, 31115081657, 31096757984, 31077862116, 31058394426,
  31038355268, 31017744976, 30996563861, 30974812180, 30952490204, 30929598183, 30906136344, 30882104895, 30857504020, 30832333846,
  30806594514, 30780286144, 30753408832, 30725962651, 30697947616, 30669363754, 30640211071, 30610489548, 30580199142, 30549339787,
  30517911392, 30485913842, 30453346956, 30420210569, 30386504490, 30352228503, 30317382365, 30281965808, 30245979046, 30209422690,
  30172296294, 30134599468, 30096331709, 30057492483, 30018081317, 29978097618, 29937540762, 29896410647, 29854706584, 29812427852,
  29769573696, 29726143330, 29682135933, 29637550651, 29592386694, 29546643136, 29500319015, 29453413332, 29405925156, 29357853411,
  29309196983, 29259954825, 29210125741, 29159708827, 29108702912, 29057106667, 29004918720, 28952137651, 28898761993, 28844790354,
  28790221169, 28735052822, 28679283645, 28622911917, 28565935993, 28508354039, 28450164162, 28391364410, 28331952969, 28271927865,
  28211286756, 28150027548, 28088148007, 28025645695, 27962518338, 27898763326, 27834378270, 27769360362, 27703706934, 27637415165,
  27570482129, 27502904825, 27434680128, 27365804784, 27296275445, 27226088648, 27155240805, 27083728211, 27011546996, 26938693288,
  26865162914, 26790951542, 26716054668, 26640467607, 26564185479, 26487203200, 26409515462, 26331116722, 26252001184, 26172162842,
  26091595307, 26010291867, 25928245459, 25845448631, 25761893505, 25677571732, 25592474438, 25506592183, 25419914818, 25332431430,
  25244130222, 25154998358, 25065021774, 24974184896, 24882470291, 24789858141, 24696324605, 24602406705, 24508102735, 24413410964,
  24318329652, 24222918638, 24127205168, 24031094821, 23934585794, 23837671998, 23740355858, 23642635515, 23544509089, 23445974679,
  23347025978, 23247665437, 23147891095, 23047700971, 22947093063, 22846060825, 22744597628, 22642710514, 22540406610, 22437665305,
  22334479740, 22230866462, 22126818580, 22022338633, 21917448310, 21812111836, 21706322067, 21600081495, 21493397547, 21386258018,
  21278660478, 21170602459, 21062081483, 20953095030, 20843645655, 20733730808, 20623342736, 20512478783, 20401141537, 20289328309,
  20177047020, 20064284288, 19951021125, 19837265470, 19723014440, 19608358728, 19493124030, 19377390629, 19261155510, 19144415618,
  19027167854, 18909409077, 18791136102, 18672345700, 18553028692, 18433187663, 18312819241, 18191920005, 18070486485, 17948515157,
  17825996255, 17702932349, 17579319753, 17455154738, 17330433491, 17205145687, 17079293881, 16952874104, 16825882296, 16698314345,
  16570166072, 16441433228, 16312111493, 16182189548, 16051669861, 15920547889, 15788819008, 15656478513, 15523521617, 15390031221,
  15256075698, 15121473704, 14986234845, 14850338836, 14713780171, 14576568632, 14438683123, 14300117845, 14160961908, 14021114113,
  13880568272, 13739318102, 13597357158, 13454678877, 13311276574, 13167160538, 13022306599, 12876707626, 12730356295, 12583263152,
  12435402508, 12286766563, 12137366016, 11987173919, 11836239454, 11684515752, 11531974546, 11378606819, 11224403283, 11069354428,
  10913471352, 10756723131, 10599099470, 10440589814, 10281183269, 10120891131, 9959679370, 9797536114, 9634449157, 9470440224,
  9305480146, 9139503522, 8972550880, 8804595727, 8635600926, 8465592314, 8294509707, 8122388504, 7949154283, 7774828218,
  7599381488, 7422793240, 7245047531, 7066120054, 6885985296, 6704624321, 6522013454, 6338128153, 6152944646, 5966430573,
  5778581845, 5589343075, 5398682372, 5206566112, 5012958489, 4817821231, 4621114472, 4422794565, 4222815982, 4021129272,
  3817692862, 3612434748, 3405292974, 3196200332, 2985083096, 2771860340, 2556443363, 2338733278, 2118624135, 1895984361,
  1670672394, 1442525365, 1211352664, 976930339, 738984580, 497180027, 251089052, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 647 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 517 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 105491298 106309060 1000000 tailC_130_1024 517 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 368905663019 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    368905663019 * 817762 ^ 120 ≤ 13 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 13 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 647, (runPrimalTours 647 130 1024 120 (gsInitList180 647)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 647) (b := 130) (epsP := 1024) (s_sub_b := 517) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 105491298) (bp := 106309060) (p := 817762) (q := 1000000)
    (D := 1000000000) (A := 368905663019) (B := 13) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 647 170 44000 8 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 477) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 647 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 476) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 647 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 475) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 647 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 475) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 647 172 44000 16 c171_out = c172_out := by
  have ha0 : runPrimalTours 647 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 647 172 44000 16 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 647 172 44000 t c171_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 647 172 44000 14 2 c171_out).trans
        ((congrArg (runPrimalTours 647 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 647 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 647 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 192470885 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 647 W14_D_FIN W14_EPS_172 (runCone 647 w14OuterCone c172_out) = 192470885 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 192470885 D24 (3098474 * 3098474) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 647 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 647 647 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 647 647 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 647, (gsSchedUQ24_180 647 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 647 w14OuterStages = (runPrimalTours 647 172 W14_EPS_172 16 (runPrimalTours 647 171 W14_EPS_172 4 (runPrimalTours 647 170 W14_EPS_172 8 (runPrimalTours 647 130 W14_EPS_PRE 120 (gsInitList180 647))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 647 w14OuterStages = (runPrimalTours 647 172 44000 16 (runPrimalTours 647 171 44000 4 (runPrimalTours 647 170 44000 8 (runPrimalTours 647 130 1024 120 (gsInitList180 647))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 647, (runPrimalTours 647 170 44000 8 (runPrimalTours 647 130 1024 120 (gsInitList180 647))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h_stage0_le r hr
  have h2 : ∀ r ≤ 647, (runPrimalTours 647 171 44000 4 (runPrimalTours 647 170 44000 8 (runPrimalTours 647 130 1024 120 (gsInitList180 647)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 647 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 647) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 647) (le_refl 647)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 647) (le_refl 647)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 192470885 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 647 W14_D_FIN W14_EPS_172
            (runCone 647 w14OuterCone (gsSchedUQ24_180 647 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 647 W14_D_FIN W14_EPS_172 (runCone 647 w14OuterCone c172_out) := hmono_n
      _ = 192470885 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((192470885 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((3098474 * 3098474 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
